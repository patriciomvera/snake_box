import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s27196 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 57349) (lf 57349)) (node (lf 123705863954577) (lf 13691732044) (lf 123705863954577) (lf 123705863954577)) (node (lf 5302231115) (lf 950367285460631602) (lf 5302231115) (lf 5302231115)) (node (lf 16443547813) (lf 1062963868517138480) (lf 16443547813) (lf 16443547813))) (node (node (lf 22541666230281) (lf 3441009) (lf 22541666230281) (lf 22541666230281)) (node (lf 15637749927) (lf 950340894362599432) (lf 15637749927) (lf 15637749927)) (node (lf 53331750395977) (lf 7674512142180183867400) (lf 53331750395977) (lf 53331750395977)) (lf 130307497500845)) (node (node (lf 9961593097067841052682) (lf 16107724912) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 8929061901273753084066) (lf 1004417075643023374) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2023641) (lf 1098955282677366796) (lf 2023641) (lf 2023641)) (lf 2007157)) (node (node (lf 117110136283269) (lf 8855364976076177129488) (lf 117110136283269) (lf 117110136283269)) (node (lf 21475344432) (lf 1004407181514620964) (lf 21475344432) (lf 21475344432)) (node (lf 1040479) (lf 129753110380592) (lf 1040479) (lf 1040479)) (lf 141304291786976))) (node (node (node (lf 1597575) (lf 3227973) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 139651667968076) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114897932) (lf 140752455188542) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9076870068535266164902) (lf 1153035866567475262) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110510650499205) (lf 3441023) (lf 110510650499205) (lf 110510650499205)) (node (lf 129205167038635) (lf 936823495659749384) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858284177) (lf 8560027915313891016712) (lf 114912858284177) (lf 114912858284177)) (lf 140203907735783)) (node (node (lf 9346855575561) (lf 109964250415176) (lf 9346855575561) (lf 9346855575561)) (node (lf 11437512784544503578662) (lf 1004396185324437524) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510288921) (lf 140748226936846) (lf 6510288921) (lf 6510288921)) (lf 2023655)) (node (node (lf 10671546503) (lf 12080889886) (lf 10671546503) (lf 10671546503)) (node (lf 117111478853765) (lf 1004407181648838694) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709622460577) (lf 1062977066146562152) (lf 123709622460577) (lf 123709622460577)) (lf 3293449))) (node (node (node (lf 4630683653) (lf 3490127) (lf 4630683653) (lf 4630683653)) (node (lf 8412490009117514285188) (lf 954862088324022312) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8707800064226900869260) (lf 140752455336016) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789388489) (lf 1153052362060709992) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9597722763) (lf 918841536568459288) (lf 9597722763) (lf 9597722763)) (node (lf 16040419495) (lf 1004392886252634124) (lf 16040419495) (lf 16040419495)) (node (lf 8855378520966094717072) (lf 7674647250169005228040) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 62129856913457)) (node (node (lf 88520417992841) (lf 1080976073842098252) (lf 88520417992841) (lf 88520417992841)) (node (lf 1499317) (lf 122606553661476) (lf 1499317) (lf 1499317)) (node (lf 1007699) (lf 1044923084413141012) (lf 1007699) (lf 1007699)) (lf 2105577)) (node (node (lf 10268876937) (lf 116559507521576) (lf 10268876937) (lf 10268876937)) (node (lf 13893165191) (lf 950363986388828202) (lf 13893165191) (lf 13893165191)) (node (lf 1925349) (lf 1062939679261065252) (lf 1925349) (lf 1925349)) (lf 3408153))) (node (node (node (lf 2617368583) (lf 3162467) (lf 2617368583) (lf 2617368583)) (node (lf 1384489) (lf 927843790034157622) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125297862) (lf 140753864646772) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 15906726091)) (node (node (lf 95117487743115) (lf 1523875) (lf 95117487743115) (lf 95117487743115)) (node (lf 62125695639569) (lf 1098994316951322636) (lf 62125695639569) (lf 62125695639569)) (node (lf 9003002018649834406084) (lf 7010402336126691033100) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 141303419347177)) (node (node (lf 12013707411) (lf 837761899331649552) (lf 12013707411) (lf 12013707411)) (node (lf 4228309023) (lf 129756533358700) (lf 4228309023) (lf 4228309023)) (node (lf 1663131) (lf 801732003874881574) (lf 1663131) (lf 1663131)) (lf 14093884496544902398014)) (node (node (lf 10551960982613777399822) (lf 13423247432) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128106595147913) (lf 122608297689136) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852597349) (lf 1153035864956862502) (lf 7852597349) (lf 7852597349)) (lf 3162407)))) (node (node (node (node (lf 155655) (lf 3309875) (lf 155655) (lf 155655)) (node (lf 123156108132504) (lf 16107651184) (lf 123156108132504) (lf 123156108132504)) (node (lf 13893197963) (lf 1062965522482430002) (lf 13893197963) (lf 13893197963)) (node (lf 7047274535) (lf 1062977062656868400) (lf 7047274535) (lf 7047274535))) (node (node (lf 79790579942186610048679940) (lf 3539313) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447385737) (lf 950349690455752712) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750395921) (lf 765699906710355976) (lf 53331750395921) (lf 53331750395921)) (lf 1080994218401956012)) (node (node (lf 10671497359) (lf 107213927727134) (lf 10671497359) (lf 10671497359)) (node (lf 12148170901) (lf 1062972117136277518) (lf 12148170901) (lf 12148170901)) (node (lf 1728663) (lf 8560172032700990390284) (lf 1728663) (lf 1728663)) (lf 16443662549)) (node (node (lf 954862087049461892) (lf 12080840728) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1614019) (lf 1044957720103157796) (lf 1614019) (lf 1614019)) (node (lf 2089183) (lf 1044932980823097394) (lf 2089183) (lf 2089183)) (lf 3227907))) (node (node (node (lf 1335443) (lf 3375433) (lf 1335443) (lf 1335443)) (node (lf 10773348921001831055364) (lf 139651802185806) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 112713566560397) (lf 1062972120760156228) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282160193960349040680) (lf 1153035866970128452) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 110512261177481) (lf 1597475) (lf 110512261177481) (lf 110512261177481)) (node (lf 95119232770189) (lf 1062965519663857672) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556937) (lf 8560036922513145774088) (lf 123709085556937) (lf 123709085556937)) (lf 16175194319)) (node (node (lf 44531361898505) (lf 107214867447862) (lf 44531361898505) (lf 44531361898505)) (node (lf 12282388647) (lf 950363984912433172) (lf 12282388647) (lf 12282388647)) (node (lf 1777877) (lf 882783596853985294) (lf 1777877) (lf 1777877)) (lf 17114783975)) (node (node (lf 1253401) (lf 112160789856286) (lf 1253401) (lf 1253401)) (node (lf 7822338331541218279556) (lf 1044951123167608870) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8302034753247350751392) (lf 1071986464424575084) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3293453))) (node (node (node (lf 11074084997) (lf 3473749) (lf 11074084997) (lf 11074084997)) (node (lf 10846928731713944436742) (lf 8265060171711282511912) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1695823) (lf 1071984269629177960) (lf 1695823) (lf 1695823)) (lf 16175145161)) (node (node (lf 10403045515) (lf 11275624488) (lf 10403045515) (lf 10403045515)) (node (lf 12819161231) (lf 1004396184787566604) (lf 12819161231) (lf 12819161231)) (node (lf 696403) (lf 1153025967338799112) (lf 696403) (lf 696403)) (lf 62129722499121)) (node (node (lf 114908697043081) (lf 86871082516496) (lf 114908697043081) (lf 114908697043081)) (node (lf 12148088985) (lf 122606956314666) (lf 12148088985) (lf 12148088985)) (node (lf 1007643) (lf 1062930883168043028) (lf 1007643) (lf 1007643)) (lf 2056315)) (node (node (lf 7969714099905612644488) (lf 1474732) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 40136939708425) (lf 950373881993625642) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 1153025969217847332) (lf 1925351) (lf 1925351)) (lf 3522841))) (node (node (node (lf 11208302727) (lf 3178857) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663433) (lf 7600977402648716738632) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092016033906830) (lf 630578717843881992) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16040943787)) (node (node (lf 112709673787525) (lf 13690830883) (lf 112709673787525) (lf 112709673787525)) (node (lf 1378131176212152338) (lf 1004384090293698574) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 9003002017000365523092) (lf 747685508469276684) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9445818464107210014928)) (node (node (lf 7748434236364146507923) (lf 8855193839290336739344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819325111) (lf 134154579869812) (lf 12819325111) (lf 12819325111)) (node (lf 6510321749) (lf 1071947981517602854) (lf 6510321749) (lf 6510321749)) (lf 141304358985975)) (node (node (lf 105014166282395) (lf 15033860192) (lf 105014166282395) (lf 105014166282395)) (node (lf 128107668906181) (lf 122609505796144) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693605) (lf 140748897255466) (lf 7315693605) (lf 7315693605)) (lf 3326247)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 116561655005256) (lf 303139) (lf 303139)) (node (lf 59928820162629) (lf 1004417078864248894) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577798375) (lf 1071986461069115440) (lf 16577798375) (lf 16577798375))) (node (node (lf 79791760605869320014209028) (lf 3187075) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 163830118498314) (lf 950352988990685192) (lf 163830118498314) (lf 163830118498314)) (node (lf 62127843385361) (lf 1044923083607834632) (lf 62127843385361) (lf 62127843385361)) (lf 69826572574827)) (node (node (lf 113810124955787) (lf 900827138461597726) (lf 113810124955787) (lf 113810124955787)) (node (lf 12148056213) (lf 1099000914155307022) (lf 12148056213) (lf 12148056213)) (node (lf 2023623) (lf 1153055654421626892) (lf 2023623) (lf 2023623)) (lf 16443416757)) (node (node (lf 3691192343) (lf 112160387203096) (lf 3691192343) (lf 3691192343)) (node (lf 46734412161093) (lf 1098994318561935396) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 1062957274937262148) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293443))) (node (node (node (lf 872488965) (lf 3490121) (lf 872488965) (lf 872488965)) (node (lf 95119098552453) (lf 139653010145376) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912724033677) (lf 140751649931332) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282160193960214593576) (lf 1153049061915164752) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7379454313395251101828) (lf 878288798419763216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 95119165653132) (lf 1099000913752653832) (lf 95119165653132) (lf 95119165653132)) (node (lf 123709085556881) (lf 855758700152225800) (lf 123709085556881) (lf 123709085556881)) (lf 16040911055)) (node (node (lf 44533509398541) (lf 109964250529864) (lf 44533509398541) (lf 44533509398541)) (node (lf 16577454263) (lf 1044951121959649300) (lf 16577454263) (lf 16577454263)) (node (lf 15101272217) (lf 1153025967741452302) (lf 15101272217) (lf 15101272217)) (lf 17249001705)) (node (node (lf 1261056275853262856) (lf 139648580960286) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1630279) (lf 1071972720931880998) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 140753864228980) (lf 843877) (lf 843877)) (lf 3375377))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 12483723436) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 61028197556239) (lf 140753059438696) (lf 61028197556239) (lf 61028197556239)) (lf 8855486620552901755048)) (node (node (lf 7453250302387237781643) (lf 1409091) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 104465014505614) (lf 950367282910494732) (lf 104465014505614) (lf 104465014505614)) (node (lf 1728659) (lf 8707800026287440527368) (lf 1728659) (lf 1728659)) (lf 13577312605488242360368)) (node (node (lf 936828446616682632) (lf 100065222246416) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 100067639099544) (lf 122607493185586) (lf 100067639099544) (lf 100067639099544)) (node (lf 2056413) (lf 765702107344224292) (lf 2056413) (lf 2056413)) (lf 17114816699)) (node (node (lf 10671579283) (lf 13691617356) (lf 10671579283) (lf 10671579283)) (node (lf 57729796874249) (lf 1062965521945559082) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 1153049058962374692) (lf 1990891) (lf 1990891)) (lf 3490079))) (node (node (node (lf 13355835527) (lf 3178861) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128485) (lf 8855446071655795523656) (lf 57727649128485) (lf 57727649128485)) (node (lf 62127843434573) (lf 1152998479547695112) (lf 62127843434573) (lf 62127843434573)) (lf 7584194637)) (node (node (lf 918813498284261508) (lf 13826023502) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133602945179827) (lf 1004392886386851854) (lf 133602945179827) (lf 133602945179827)) (node (lf 778263) (lf 140748226920460) (lf 778263) (lf 778263)) (lf 1153054011731804368)) (node (node (lf 1243006692703223812) (lf 1144016569598197776) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 17114325179) (lf 950350791846445092) (lf 17114325179) (lf 17114325179)) (node (lf 761941) (lf 936842191719497770) (lf 761941) (lf 761941)) (lf 9445881521099734106334)) (node (node (lf 105014032031887) (lf 109963377180726) (lf 105014032031887) (lf 105014032031887)) (node (lf 128107668906121) (lf 129757338239024) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906709733) (lf 936846584397054000) (lf 15906709733) (lf 15906709733)) (lf 3244331)))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 113263388508236) (lf 1351843) (lf 1351843)) (node (lf 100344827939109294114947140) (lf 1071979319612260414) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911047) (lf 140753863868464) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187370119) (lf 3416479) (lf 110511187370119) (lf 110511187370119)) (node (lf 12550774955) (lf 950363984107126792) (lf 12550774955) (lf 12550774955)) (node (lf 132505178595533) (lf 140748226887688) (lf 132505178595533) (lf 132505178595533)) (lf 69826438291535)) (node (node (lf 13892706439) (lf 900827139132686376) (lf 13892706439) (lf 13892706439)) (node (lf 1098977826827436180) (lf 122606285127700) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510288981) (lf 882793497424855054) (lf 6510288981) (lf 6510288981)) (lf 8523800631)) (node (node (lf 10268893319) (lf 131951596797976) (lf 10268893319) (lf 10268893319)) (node (lf 97926681115943859833552900) (lf 1004396186532397094) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709890961569) (lf 1062963872007028816) (lf 123709890961569) (lf 123709890961569)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 3457357) (lf 1409392645) (lf 1409392645)) (node (lf 125906229502117) (lf 102266125402142) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886822541) (lf 1071979320820219984) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638257865) (lf 1153052360450097232) (lf 15638257865) (lf 15638257865))) (node (node (lf 1138699) (lf 878288798956634136) (lf 1138699) (lf 1138699)) (node (lf 1062944631225090188) (lf 950340894631034892) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178546321) (lf 1062924286098276360) (lf 132505178546321) (lf 132505178546321)) (lf 62129856946281)) (node (node (lf 10035389090457605734408) (lf 918844288233209928) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105015642742935) (lf 1071972719723921428) (lf 105015642742935) (lf 105015642742935)) (node (lf 761931) (lf 1153035863346249742) (lf 761931) (lf 761931)) (lf 17248985305)) (node (node (lf 88520954929289) (lf 12483625000) (lf 88520954929289) (lf 88520954929289)) (node (lf 13893181639) (lf 140752454991910) (lf 13893181639) (lf 13893181639)) (node (lf 942183) (lf 1153012775078117412) (lf 942183) (lf 942183)) (lf 3178773))) (node (node (node (lf 7231862348606289805445) (lf 3473761) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282290311) (lf 139650460385406) (lf 12282290311) (lf 12282290311)) (node (lf 100949364644900102929465358) (lf 140753327775852) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7449960491)) (node (node (lf 9887797105876965343236) (lf 12214255651) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130854635749518) (lf 1044957718492545036) (lf 130854635749518) (lf 130854635749518)) (node (lf 102762974726248130400632900) (lf 1153049057083326472) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 132507192107217)) (node (node (lf 1204243) (lf 116557896908816) (lf 1204243) (lf 1204243)) (node (lf 1126004372998078618) (lf 122608701145156) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1728715) (lf 1071946882005975076) (lf 1728715) (lf 1728715)) (lf 958573)) (node (node (lf 12550627467) (lf 16107536496) (lf 12550627467) (lf 12550627467)) (node (lf 114912455614661) (lf 1099000916034355242) (lf 114912455614661) (lf 114912455614661)) (node (lf 1597603) (lf 1062940778772693030) (lf 1597603) (lf 1597603)) (lf 3227941))) (node (node (node (lf 1122313) (lf 3211631) (lf 1122313) (lf 1122313)) (node (lf 10920940892388331913224) (lf 8265096221399022469198) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 44535523123217) (lf 7674485120582419595272) (lf 44535523123217) (lf 44535523123217)) (lf 130307900154029)) (node (node (lf 43432789794827) (lf 15033983072) (lf 43432789794827) (lf 43432789794827)) (node (lf 133603213631667) (lf 122605076348942) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038938879508502) (lf 882782497342357516) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16443662515)) (node (node (lf 117108257235091) (lf 7600977371862391160848) (lf 117108257235091) (lf 117108257235091)) (node (lf 140200551833759) (lf 116009482977316) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832804045) (lf 104464342564912) (lf 14832804045) (lf 14832804045)) (lf 9408965512754617893054)) (node (node (lf 8191210140627843072142) (lf 123157516910646) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8560262138234951729288) (lf 134155384815664) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443613413) (lf 1044942872669356080) (lf 16443613413) (lf 16443613413)) (lf 3178801))))) (node (node (node (node (node (lf 90117) (lf 3195187) (lf 90117) (lf 90117)) (node (lf 123705863905425) (lf 13825949774) (lf 123705863905425) (lf 123705863905425)) (node (lf 13893214411) (lf 1004410480989077554) (lf 13893214411) (lf 13893214411)) (node (lf 15369543845) (lf 1071971067906097200) (lf 15369543845) (lf 15369543845))) (node (node (lf 40133852274697) (lf 3457393) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447402121) (lf 1004384089891045384) (lf 128104447402121) (lf 128104447402121)) (node (lf 62127843418185) (lf 8559955857719852957704) (lf 62127843418185) (lf 62127843418185)) (lf 1080994218402152652)) (node (node (lf 87420906365067) (lf 17046986878) (lf 87420906365067) (lf 87420906365067)) (node (lf 8929043885775664726162) (lf 1044951121556996110) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777815) (lf 140746883989516) (lf 1777815) (lf 1777815)) (lf 7852679253)) (node (node (lf 810731505810817156) (lf 8855446040869469945872) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1597507) (lf 950367284521107492) (lf 1597507) (lf 1597507)) (node (lf 778271) (lf 130852622024752) (lf 778271) (lf 778271)) (lf 3187075))) (node (node (node (lf 1204363) (lf 3260741) (lf 1204363) (lf 1204363)) (node (lf 55528088969221) (lf 116562057658446) (lf 55528088969221) (lf 55528088969221)) (node (lf 114912724082885) (lf 950373883738456132) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908841) (lf 1153049060707205182) (lf 1908841) (lf 1908841))) (node (node (lf 110511187370117) (lf 3473791) (lf 110511187370117) (lf 110511187370117)) (node (lf 12550758539) (lf 1004417075240370184) (lf 12550758539) (lf 12550758539)) (node (lf 132506252353743) (lf 1153011673687425032) (lf 132506252353743) (lf 132506252353743)) (lf 16175194343)) (node (node (lf 26939175854093) (lf 112163273670732) (lf 26939175854093) (lf 26939175854093)) (node (lf 11437512784544503578646) (lf 116008409235476) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973286937) (lf 738668407435853838) (lf 5973286937) (lf 5973286937)) (lf 2023607)) (node (node (lf 12282224791) (lf 100066161770526) (lf 12282224791) (lf 12282224791)) (node (lf 125908377247941) (lf 950367284655325222) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345441441) (lf 1071984265401319528) (lf 141302345441441) (lf 141302345441441)) (lf 3178765))) (node (node (node (lf 4630814725) (lf 3539279) (lf 4630814725) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 927843789094633512) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8707854109071898132620) (lf 1062977069569114216) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638241481) (lf 1153052362329145452) (lf 15638241481) (lf 15638241481))) (node (node (lf 10403029131) (lf 1080971123154092056) (lf 10403029131) (lf 10403029131)) (node (lf 12819193999) (lf 950350790235832332) (lf 12819193999) (lf 12819193999)) (node (lf 8855446076609906966672) (lf 7231979435594699227144) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 62129856716849)) (node (node (lf 114908697059465) (lf 1144026468625399884) (lf 114908697059465) (lf 114908697059465)) (node (lf 12282306713) (lf 116009618112550) (lf 12282306713) (lf 12282306713)) (node (lf 679963) (lf 738671705970737172) (lf 679963) (lf 679963)) (lf 2105561)) (node (node (lf 14563877013) (lf 123156577386536) (lf 14563877013) (lf 14563877013)) (node (lf 15503777927) (lf 1004407181917274154) (lf 15503777927) (lf 15503777927)) (node (lf 1990885) (lf 1071946878650023972) (lf 1990885) (lf 1990885)) (lf 3424537))) (node (node (node (lf 4765048839) (lf 3195235) (lf 4765048839) (lf 4765048839)) (node (lf 26940786663461) (lf 1144016572148334646) (lf 26940786663461) (lf 26940786663461)) (node (lf 8191291231262545068174) (lf 140753864745076) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 15906726059)) (node (node (lf 112709673787531) (lf 1523779) (lf 112709673787531) (lf 112709673787531)) (node (lf 7583703057) (lf 1099000914021089292) (lf 7583703057) (lf 7583703057)) (node (lf 8117540287063797563540) (lf 7674485122781442850828) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 132507057856721)) (node (node (lf 10403111059) (lf 7527028265980833103888) (lf 10403111059) (lf 10403111059)) (node (lf 8523341879) (lf 129757338665068) (lf 8523341879) (lf 8523341879)) (node (lf 2056347) (lf 936839992696242214) (lf 2056347) (lf 2056347)) (lf 14093884496544365527102)) (node (node (lf 10551960982613777367054) (lf 13691682892) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 119311039013061) (lf 116011630624816) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258181) (lf 1153049059096592422) (lf 7047258181) (lf 7047258181)) (lf 3211559)))) (node (node (node (node (lf 548871) (lf 3359031) (lf 548871) (lf 548871)) (node (lf 123156108132496) (lf 17047175294) (lf 123156108132496) (lf 123156108132496)) (node (lf 15772246155) (lf 1071972721737187378) (lf 15772246155) (lf 15772246155)) (node (lf 7449927719) (lf 1071984262045827120) (lf 7449927719) (lf 7449927719))) (node (node (lf 79791760533807327459983364) (lf 3277173) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637749897) (lf 1004392885984198664) (lf 15637749897) (lf 15637749897)) (node (lf 62127843418129) (lf 87970057420808) (lf 62127843418129) (lf 62127843418129)) (lf 1067481769849749676)) (node (node (lf 113810124972175) (lf 819744752982736926) (lf 113810124972175) (lf 113810124972175)) (node (lf 16443154611) (lf 1071972719321268238) (lf 16443154611) (lf 16443154611)) (node (lf 1827015) (lf 1153035863212032012) (lf 1827015) (lf 1827015)) (lf 16443662517)) (node (node (lf 954862087250813060) (lf 100065759117336) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1630403) (lf 1062965521542905892) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 1062953976402378814) (lf 1826975) (lf 1826975)) (lf 3252619))) (node (node (node (lf 1597587) (lf 3408201) (lf 1597587) (lf 1597587)) (node (lf 10773348921001831055364) (lf 131955623329876) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130305886871693) (lf 1071972722945146948) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807456308923179341512744) (lf 8707908152260916215888) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 110512261243017) (lf 107213658325027) (lf 110512261243017) (lf 110512261243017)) (node (lf 130303739125925) (lf 1062972116733624328) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178579145) (lf 1153012773199069192) (lf 132505178579145) (lf 132505178579145)) (lf 17114718443)) (node (node (lf 44533509398543) (lf 900827140072210486) (lf 44533509398543) (lf 44533509398543)) (node (lf 12282388631) (lf 950367283447365652) (lf 12282388631) (lf 12282388631)) (node (lf 14564368537) (lf 936826793187737614) (lf 14564368537) (lf 14564368537)) (lf 17114783927)) (node (node (lf 1261021641035644936) (lf 113260301500446) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8412634141899923931268) (lf 1044957720237375526) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397716005191840) (lf 1099008062188847212) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3162383))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912192706764834) (lf 8265069178910537269288) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 44535523106831) (lf 1099005866588143720) (lf 44535523106831) (lf 44535523106831)) (lf 16175145129)) (node (node (lf 11476787339) (lf 13087604776) (lf 11476787339) (lf 11476787339)) (node (lf 16040583335) (lf 116007872364556) (lf 16040583335) (lf 16040583335)) (node (lf 1745107) (lf 7674728314962298044424) (lf 1745107) (lf 1745107)) (lf 62129454063665)) (node (node (lf 114909770817677) (lf 92368640737296) (lf 114909770817677) (lf 114909770817677)) (node (lf 1482921) (lf 14161281072) (lf 1482921) (lf 1482921)) (node (lf 1827037) (lf 140747420860436) (lf 1827037) (lf 1827037)) (lf 1040507)) (node (node (lf 1269787) (lf 12215222326) (lf 1269787) (lf 1269787)) (node (lf 57729796874309) (lf 1004417077522071594) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 7674728330355460833316) (lf 1990887) (lf 1990887)) (lf 3359007))) (node (node (node (lf 13355786375) (lf 3211625) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128487) (lf 8265060189303468556360) (lf 57727649128487) (lf 57727649128487)) (node (lf 1712209) (lf 7010393326728413020168) (lf 1712209) (lf 1712209)) (lf 15772246187)) (node (node (lf 112711552868493) (lf 13691543628) (lf 112711552868493) (lf 112711552868493)) (node (lf 1378164161762451490) (lf 116009215311886) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 729159) (lf 87970325856268) (lf 729159) (lf 729159)) (lf 1153054011731837160)) (node (node (lf 1220629) (lf 98967590404112) (lf 1220629) (lf 1220629)) (node (lf 105015911309471) (lf 134155385176180) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321741) (lf 1098969579281874982) (lf 6510321741) (lf 6510321741)) (lf 141304358985919)) (node (node (lf 88521357582479) (lf 16107602032) (lf 88521357582479) (lf 88521357582479)) (node (lf 128106595131529) (lf 127557509644336) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564549) (lf 7674728333653995716650) (lf 7852564549) (lf 7852564549)) (lf 3424553)))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 123158724870216) (lf 319523) (lf 319523)) (node (lf 44535388872717) (lf 1044951124778221630) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257863) (lf 1099008059235991600) (lf 15638257863) (lf 15638257863))) (node (node (lf 84122371432583) (lf 3219847) (lf 84122371432583) (lf 84122371432583)) (node (lf 163834346430498) (lf 1004396184519131144) (lf 163834346430498) (lf 163834346430498)) (node (lf 62128917192721) (lf 1062937482117349384) (lf 62128917192721) (lf 62128917192721)) (lf 69826572574823)) (node (node (lf 13892706443) (lf 918841536971112478) (lf 13892706443) (lf 13892706443)) (node (lf 16443154597) (lf 140751649488910) (lf 16443154597) (lf 16443154597)) (node (lf 1630359) (lf 720657313769357326) (lf 1630359) (lf 1630359)) (lf 1103514964915290292)) (node (node (lf 3691241495) (lf 113259898847256) (lf 3691241495) (lf 3691241495)) (node (lf 55530505183301) (lf 140751649669156) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457348696) (lf 1071964474192019524) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 3539273) (lf 1409359877) (lf 1409359877)) (node (lf 125905692598437) (lf 139654083887216) (lf 125905692598437) (lf 125905692598437)) (node (lf 130306155323533) (lf 1044951125986181200) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175145191) (lf 8781713142954398154832) (lf 16175145191) (lf 16175145191))) (node (node (lf 7379454317793297612932) (lf 107214867136528) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 129753983303844) (lf 140751649439752) (lf 129753983303844) (lf 129753983303844)) (node (lf 132505178579089) (lf 882780298319101960) (lf 132505178579089) (lf 132505178579089)) (lf 17114718415)) (node (node (lf 44533509398537) (lf 112163273785420) (lf 44533509398537) (lf 44533509398537)) (node (lf 12282290327) (lf 1044957719029415956) (lf 12282290327) (lf 12282290327)) (node (lf 1777865) (lf 7674728318260832927758) (lf 1777865) (lf 1777865)) (lf 2105591)) (node (node (lf 1261056275853246472) (lf 11544100904) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 5302198343) (lf 1071979318001647654) (lf 5302198343) (lf 5302198343)) (node (lf 876645) (lf 747687701318516772) (lf 876645) (lf 876645)) (lf 3440913))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (node (lf 12282306727) (lf 139650057732222) (lf 12282306727) (lf 12282306727)) (node (lf 61028197523471) (lf 1071986467847127148) (lf 61028197523471) (lf 61028197523471)) (lf 1925227)) (node (node (lf 1155085) (lf 1597612) (lf 1155085) (lf 1155085)) (node (lf 130854635782310) (lf 1004410478438940684) (lf 130854635782310) (lf 130854635782310)) (node (lf 1744981) (lf 8781587002582412951560) (lf 1744981) (lf 1744981)) (lf 13577312604388730732592)) (node (node (lf 936836693155233932) (lf 12483428368) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 105015911276715) (lf 116011228725310) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810587) (lf 90170691289124) (lf 1810587) (lf 1810587)) (lf 16846315707)) (node (node (lf 10671579275) (lf 13825835086) (lf 10671579275) (lf 10671579275)) (node (lf 99135754527527676485877828) (lf 1071972721200316458) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925315) (lf 1153055656032239652) (lf 1925315) (lf 1925315)) (lf 3522847))) (node (node (node (lf 11208417415) (lf 3244397) (lf 11208417415) (lf 11208417415)) (node (lf 57727112224777) (lf 8265069198701746569292) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523155985) (lf 720654014831771656) (lf 44535523155985) (lf 44535523155985)) (lf 13429734148749317144652)) (node (node (lf 918828891447050372) (lf 14228414548) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 102816485367955) (lf 950350790370050062) (lf 102816485367955) (lf 102816485367955)) (node (lf 974919) (lf 738667307924226060) (lf 974919) (lf 974919)) (lf 1153054011597586640)) (node (node (lf 1243039678052057092) (lf 7527172381168909221904) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 140200551866527) (lf 1004393987374891044) (lf 140200551866527) (lf 140200551866527)) (node (lf 761933) (lf 1044928582776586282) (lf 761933) (lf 761933)) (lf 9445881521099733975230)) (node (node (lf 8191075032088930599054) (lf 112162400469046) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8560262142083443769540) (lf 130856044576816) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443580645) (lf 1062947375842476080) (lf 16443580645) (lf 16443580645)) (lf 3260715)))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 116561923440716) (lf 1368227) (lf 1368227)) (node (lf 100344237589254090412032012) (lf 1099000917376532542) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911015) (lf 7674728344649111994430) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261111943) (lf 3359103) (lf 110512261111943) (lf 110512261111943)) (node (lf 11611234443) (lf 1004407179635572744) (lf 11611234443) (lf 11611234443)) (node (lf 114912858316945) (lf 6125057697579801018376) (lf 114912858316945) (lf 114912858316945)) (lf 13503521126143666995278)) (node (node (lf 13892837519) (lf 918841537642201128) (lf 13892837519) (lf 13892837519)) (node (lf 1499191) (lf 950349691261059092) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 936836692953399310) (lf 5973385289) (lf 5973385289)) (lf 7986798647)) (node (node (lf 12282175639) (lf 139648178307096) (lf 12282175639) (lf 12282175639)) (node (lf 117111747322053) (lf 122606686961702) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345474257) (lf 1071971071261786192) (lf 141302345474257) (lf 141302345474257)) (lf 3178761))) (node (node (node (lf 2483134469) (lf 3359055) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436549) (lf 1144008873956327454) (lf 125906229436549) (lf 125906229436549)) (node (lf 130306960629901) (lf 1098994321514725456) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638257833) (lf 1153055658985029712) (lf 15638257833) (lf 15638257833))) (node (node (lf 1006739467) (lf 107213927677976) (lf 1006739467) (lf 1006739467)) (node (lf 129753983254668) (lf 1004384090159480844) (lf 129753983254668) (lf 129753983254668)) (node (lf 132506252353681) (lf 1071931485487235080) (lf 132506252353681) (lf 132506252353681)) (lf 62129856946257)) (node (node (lf 79724190736521) (lf 927851487487967304) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 1098994317488193556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007709) (lf 747685509006147604) (lf 1007709) (lf 1007709)) (lf 2105589)) (node (node (lf 10268893321) (lf 109962437656616) (lf 10268893321) (lf 10268893321)) (node (lf 15503794375) (lf 116009885630506) (lf 15503794375) (lf 15503794375)) (node (lf 942187) (lf 882795691481890852) (lf 942187) (lf 942187)) (lf 3227925))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 15503646887) (lf 1080976072298594380) (lf 15503646887) (lf 15503646887)) (node (lf 100949364644900102929432590) (lf 1099009165123027054) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7181262891)) (node (node (lf 1207006482650996746) (lf 12215148598) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 1071961176328683662) (lf 1062965519932293132) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 102762089264516544363790356) (lf 1153055654153191432) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303419363561)) (node (node (lf 3422724115) (lf 123154966773776) (lf 3422724115) (lf 3422724115)) (node (lf 1126004372998013082) (lf 122609506451536) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056403) (lf 140748495519780) (lf 2056403) (lf 2056403)) (lf 1711434936395595868)) (node (node (lf 1302559) (lf 17047060606) (lf 1302559) (lf 1302559)) (node (lf 128106595147973) (lf 140751649718314) (lf 128106595147973) (lf 128106595147973)) (node (lf 8929278100447367282850) (lf 1098969576328527910) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260709))) (node (node (node (lf 22541666164743) (lf 3285391) (lf 22541666164743) (lf 22541666164743)) (node (lf 11342766245) (lf 8855446074954330406990) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192783) (lf 8559928836122088685576) (lf 62128917192783) (lf 62128917192783)) (lf 132507057823949)) (node (node (lf 43432789794823) (lf 16107044899) (lf 43432789794823) (lf 43432789794823)) (node (lf 133602945163411) (lf 950357387439915022) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777875) (lf 936825693676109836) (lf 1777875) (lf 1777875)) (lf 16577880243)) (node (node (lf 117110136283283) (lf 8265060158517142978576) (lf 117110136283283) (lf 117110136283283)) (node (lf 17114325151) (lf 122606552743972) (lf 17114325151) (lf 17114325151)) (node (lf 123160135106764) (lf 107762877497392) (lf 123160135106764) (lf 123160135106764)) (lf 17249067249)) (node (node (lf 8191210140077751713934) (lf 131953610063926) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560262142083443769480) (lf 17181597744) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676933) (lf 1062957271447273520) (lf 15906676933) (lf 15906676933)) (lf 3211569))))) (node (node (node (node (node (lf 155653) (lf 3227955) (lf 155653) (lf 155653)) (node (lf 88521290481808) (lf 14228602964) (lf 88521290481808) (lf 88521290481808)) (node (lf 15772262603) (lf 950373882530496562) (lf 15772262603) (lf 15772262603)) (node (lf 1892455) (lf 1098992666072973360) (lf 1892455) (lf 1892455))) (node (node (lf 40134926016521) (lf 3482023) (lf 40134926016521) (lf 40134926016521)) (node (lf 11342749833) (lf 116009215262728) (lf 11342749833) (lf 11342749833)) (node (lf 44535388905489) (lf 738678308946083848) (lf 44535388905489) (lf 44535388905489)) (lf 1080994218402152620)) (node (node (lf 9731956875) (lf 17047249022) (lf 9731956875) (lf 9731956875)) (node (lf 8929061901273685835922) (lf 1044957718626762766) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728711) (lf 8560145011103226118156) (lf 1728711) (lf 1728711)) (lf 7852564565)) (node (node (lf 954846693886673028) (lf 92369177608216) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 565315) (lf 950373881590972452) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 134151156957232) (lf 1843423) (lf 1843423)) (lf 3195139))) (node (node (node (lf 1335435) (lf 3293509) (lf 1335435) (lf 1335435)) (node (lf 1315073083908046852) (lf 123159127523406) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 130306155323595) (lf 1044951125180874820) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129454227497) (lf 1153052359242137662) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 92919001391241) (lf 3506559) (lf 92919001391241) (lf 92919001391241)) (node (lf 15772115115) (lf 1044951121154342920) (lf 15772115115) (lf 15772115115)) (node (lf 123709085573265) (lf 747672308155727880) (lf 123709085573265) (lf 123709085573265)) (lf 140203907735759)) (node (node (lf 44531361898509) (lf 131954482970736) (lf 44531361898509) (lf 44531361898509)) (node (lf 11437512784544503480342) (lf 122605479002132) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101272277) (lf 8560054940210190172174) (lf 15101272277) (lf 15101272277)) (lf 17114783987)) (node (node (lf 12282159239) (lf 12483543070) (lf 12282159239) (lf 12282159239)) (node (lf 117111747289221) (lf 950373881725190182) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345375905) (lf 1099005863165591656) (lf 141302345375905) (lf 141302345375905)) (lf 3195149))) (node (node (node (lf 9463472261) (lf 3375445) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 1080966176425508904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854107422429315212) (lf 1062977070374420584) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638241449) (lf 1153055660998295662) (lf 15638241449) (lf 15638241449))) (node (node (lf 11476770955) (lf 1144021517937393688) (lf 11476770955) (lf 11476770955)) (node (lf 16040583339) (lf 1004393985764278284) (lf 16040583339) (lf 16040583339)) (node (lf 8855446076609906933904) (lf 7674701293364533772296) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 62129722695761)) (node (node (lf 114909770817679) (lf 1144046259834699888) (lf 114909770817679) (lf 114909770817679)) (node (lf 1499305) (lf 122606687879206) (lf 1499305) (lf 1499305)) (node (lf 1007691) (lf 936830091722620948) (lf 1007691) (lf 1007691)) (lf 1908953)) (node (node (lf 10805780617) (lf 131952670539816) (lf 10805780617) (lf 10805780617)) (node (lf 8486430125394151096454) (lf 950367284923760682) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876163) (lf 1098968476816900132) (lf 1876163) (lf 1876163)) (lf 3473689))) (node (node (node (lf 9597689991) (lf 3228003) (lf 9597689991) (lf 9597689991)) (node (lf 22542605918217) (lf 1008919578711687246) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125297806) (lf 5239505895649074839560) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16846282987)) (node (node (lf 112711552835723) (lf 1597626) (lf 112711552835723) (lf 112711552835723)) (node (lf 1369155862660448272) (lf 140752454778892) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 9003002018649834406036) (lf 8559928838321111941132) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141303419347153)) (node (node (lf 12013723795) (lf 7600815242275805528080) (lf 12013723795) (lf 12013723795)) (node (lf 8523341855) (lf 130856044986478) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956932425629850) (lf 1044926383753330726) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884494345342271550)) (node (node (lf 88521357615255) (lf 13825900622) (lf 88521357615255) (lf 88521357615255)) (node (lf 128107132035269) (lf 122608700391472) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258149) (lf 1153055656166457382) (lf 7047258149) (lf 7047258149)) (lf 3227943)))) (node (node (node (node (lf 155659) (lf 3424567) (lf 155659) (lf 155659)) (node (lf 1008894837821472912) (lf 112163608428616) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8634004080183119200394) (lf 1098994319501459506) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 6912794663) (lf 1099005860212703280) (lf 6912794663) (lf 6912794663))) (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044928033423917192) (lf 950350789967396872) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62128917192777) (lf 882793497022201864) (lf 62128917192777) (lf 62128917192777)) (lf 1080994217999302828)) (node (node (lf 13892722831) (lf 878301993499017246) (lf 13892722831) (lf 13892722831)) (node (lf 134702322573477) (lf 1071979316391034894) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023647) (lf 8781695091172493295628) (lf 2023647) (lf 2023647)) (lf 16443547861)) (node (node (lf 1237015) (lf 12483493912) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 1071972720797663268) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 140750240350270) (lf 1843297) (lf 1843297)) (lf 3260675))) (node (node (node (lf 7158066364012550996100) (lf 3424585) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1315106069256880132) (lf 139652204838996) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 121510062301381) (lf 1098994320709419076) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282128667113555558440) (lf 8781695128555888640080) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 6198790635083801870468) (lf 10939924496) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130303739125901) (lf 1071979315988381704) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724066449) (lf 7674611221371986198536) (lf 114912724066449) (lf 114912724066449)) (lf 16040943823)) (node (node (lf 26939175837705) (lf 918841538581725238) (lf 26939175837705) (lf 26939175837705)) (node (lf 12819292327) (lf 1004410478975811604) (lf 12819292327) (lf 12819292327)) (node (lf 15101272265) (lf 1044913185855242254) (lf 15101272265) (lf 15101272265)) (lf 17249001717)) (node (node (lf 10330573011789929414664) (lf 116558836432926) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8412670170696942895236) (lf 1062965521677123622) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746397716005126304) (lf 140753327358060) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3244303))) (node (node (node (lf 10000375941) (lf 3424599) (lf 10000375941) (lf 10000375941)) (node (lf 10847144904496058220550) (lf 8855392010868080934952) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 61028331806735) (lf 1099005867393450088) (lf 61028331806735) (lf 61028331806735)) (lf 132506789159081)) (node (node (lf 13624270987) (lf 1409059) (lf 13624270987) (lf 13624270987)) (node (lf 16040386703) (lf 122604942131212) (lf 16040386703) (lf 16040386703)) (node (lf 1728707) (lf 8560172030501967134728) (lf 1728707) (lf 1728707)) (lf 13577312605488510992464)) (node (node (lf 114909770817673) (lf 11543904272) (lf 114909770817673) (lf 114909770817673)) (node (lf 1482905) (lf 14966587440) (lf 1482905) (lf 1482905)) (node (lf 1810643) (lf 1153055654958497812) (lf 1810643) (lf 1810643)) (lf 17114816755)) (node (node (lf 2080595987) (lf 1523884) (lf 2080595987) (lf 2080595987)) (node (lf 44535120437257) (lf 1044951123436044330) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892547) (lf 8560226089090658467876) (lf 1892547) (lf 1892547)) (lf 3440927))) (node (node (node (lf 10134610055) (lf 3309929) (lf 10134610055) (lf 10134610055)) (node (lf 57727112241161) (lf 8855355999663247949896) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523156041) (lf 7674476113383164837896) (lf 44535523156041) (lf 44535523156041)) (lf 9224444023324234301610)) (node (node (lf 112711552835717) (lf 13690830915) (lf 112711552835717) (lf 112711552835717)) (node (lf 1378164161560985618) (lf 122606285078542) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 974937) (lf 936836692819181580) (lf 974937) (lf 974937)) (lf 1085498367919587536)) (node (node (lf 46730922074131) (lf 102266662158352) (lf 46730922074131) (lf 46730922074131)) (node (lf 140200551866551) (lf 17181597856) (lf 140200551866551) (lf 140200551866551)) (node (lf 794717) (lf 140748629737510) (lf 794717) (lf 794717)) (lf 141304358953151)) (node (node (lf 105014166282391) (lf 17047126142) (lf 105014166282391) (lf 105014166282391)) (node (lf 119311039013001) (lf 127558314950704) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852564517) (lf 8560172049193664806954) (lf 7852564517) (lf 7852564517)) (lf 3162411)))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 131954818023496) (lf 352291) (lf 352291)) (node (lf 59928820162573) (lf 1062972120357503038) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257831) (lf 140753326932016) (lf 15638257831) (lf 15638257831))) (node (node (lf 92918464454791) (lf 3375485) (lf 92918464454791) (lf 92918464454791)) (node (lf 1342130965958639626) (lf 122604673695752) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 114912858317001) (lf 1071944681372106760) (lf 114912858317001) (lf 114912858317001)) (lf 69826572574799)) (node (node (lf 10671480967) (lf 1080971123556745246) (lf 10671480967) (lf 10671480967)) (node (lf 16443154581) (lf 140752454795278) (lf 16443154581) (lf 16443154581)) (node (lf 2023575) (lf 738678309348737038) (lf 2023575) (lf 2023575)) (lf 8523800691)) (node (node (lf 10268893331) (lf 116558433779736) (lf 10268893331) (lf 10268893331)) (node (lf 97926681079912863791333380) (lf 140752454975524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348688) (lf 140750643003460) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3449251))) (node (node (node (lf 2483101701) (lf 3375437) (lf 2483101701) (lf 2483101701)) (node (lf 99517145063557) (lf 837761900271173662) (lf 99517145063557) (lf 99517145063557)) (node (lf 130306960629957) (lf 1062965524495695952) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789404873) (lf 9003074071839315427408) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7379454317793767399558) (lf 1144021517400522768) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1062944631225090188) (lf 140752454746120) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353737) (lf 936823494652854280) (lf 132506252353737) (lf 132506252353737)) (lf 9372026984762366017742)) (node (node (lf 10035389073414974177288) (lf 131954483085424) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16577388711) (lf 1062965520469164052) (lf 16577388711) (lf 16577388711)) (node (lf 14564270233) (lf 8560226076996030562318) (lf 14564270233) (lf 14564270233)) (lf 2023657)) (node (node (lf 88520954929301) (lf 12080971816) (lf 88520954929301) (lf 88520954929301)) (node (lf 6912860231) (lf 1098994318696153126) (lf 6912860231) (lf 6912860231)) (node (lf 942181) (lf 7674593222366639472676) (lf 942181) (lf 942181)) (lf 3490065))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (node (lf 11342766215) (lf 112162669690956) (lf 11342766215) (lf 11342766215)) (node (lf 100949364644900102929465414) (lf 1099008065611399276) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7449976939)) (node (node (lf 1206973497100812292) (lf 1474723) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 130853293572238) (lf 950373879980359692) (lf 130853293572238) (lf 130853293572238)) (node (lf 64327403610181) (lf 9002947931467330224136) (lf 64327403610181) (lf 64327403610181)) (lf 132507192107241)) (node (node (lf 936836693155233928) (lf 109960827043856) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 855786745484361882) (lf 122608298491966) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056415) (lf 936838893184614436) (lf 2056415) (lf 2056415)) (lf 16846250171)) (node (node (lf 12550660251) (lf 14228488276) (lf 12550660251) (lf 12550660251)) (node (lf 99135164195684672269221896) (lf 1071979318270083114) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925283) (lf 936839987327270950) (lf 1925283) (lf 1925283)) (lf 3178789))) (node (node (node (lf 13356032135) (lf 3309933) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128457) (lf 8855365009061525962828) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750412361) (lf 639585917098639368) (lf 53331750412361) (lf 53331750412361)) (lf 132507057873101)) (node (node (lf 1171471) (lf 14228676692) (lf 1171471) (lf 1171471)) (node (lf 133603213615283) (lf 1004393985898496014) (lf 133603213615283) (lf 133603213615283)) (node (lf 581655) (lf 8560054939110678544396) (lf 581655) (lf 581655)) (lf 1990771)) (node (node (lf 1243039678253408260) (lf 8265042144118633463824) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12819292319) (lf 950352990869733412) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 140748898172970) (lf 15101305045) (lf 15101305045)) (lf 9445881521099197104318)) (node (node (lf 8191210140627843104918) (lf 113261912113206) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7969930299079227113608) (lf 130856849883184) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241477) (lf 140750239547440) (lf 15638241477) (lf 15638241477)) (lf 3309867)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 123158993305676) (lf 1400995) (lf 1400995)) (node (lf 100344827885064449117683724) (lf 140750239719486) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781927) (lf 8560172060188781084734) (lf 16577781927) (lf 16577781927))) (node (node (lf 84122371432581) (lf 3383707) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772000427) (lf 950367282642059272) (lf 15772000427) (lf 15772000427)) (node (lf 123709085573321) (lf 738665108900970504) (lf 123709085573321) (lf 123709085573321)) (lf 140203907735787)) (node (node (lf 7600770206283894702214) (lf 1144021519011135528) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34638307680295) (lf 950350790772703252) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385241) (lf 1044923084010487822) (lf 5973385241) (lf 5973385241)) (lf 2023667)) (node (node (lf 10671546515) (lf 92369580261406) (lf 10671546515) (lf 10671546515)) (node (lf 125907840344261) (lf 950357389050527782) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345474209) (lf 1098992669026058320) (lf 141302345474209) (lf 141302345474209)) (lf 3211529))) (node (node (node (lf 4630618117) (lf 3440975) (lf 4630618117) (lf 4630618117)) (node (lf 6641602578041397330052) (lf 837769596852682782) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8707854109071898132676) (lf 140751447679056) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108608430249) (lf 8781713156148537688168) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2885787659) (lf 878301993096364056) (lf 2885787659) (lf 2885787659)) (node (lf 12819194023) (lf 116009215295500) (lf 12819194023) (lf 12819194023)) (node (lf 8855446076609906966728) (lf 1098953083654111240) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 62129856946225)) (node (node (lf 88520417992845) (lf 1144024269602144328) (lf 88520417992845) (lf 88520417992845)) (node (lf 12282405033) (lf 140751649538068) (lf 12282405033) (lf 12282405033)) (node (lf 761883) (lf 87970862727188) (lf 761883) (lf 761883)) (lf 2007273)) (node (node (lf 88520954912905) (lf 112161460944936) (lf 88520954912905) (lf 88520954912905)) (node (lf 13490512007) (lf 122606955397162) (lf 13490512007) (lf 13490512007)) (node (lf 106994141370981130044981282) (lf 936838887815643172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277077))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1006706695) (lf 1006706695)) (node (lf 15503515783) (lf 109963646500936) (lf 15503515783) (lf 15503515783)) (node (lf 100949364644899552838074382) (lf 140753461166163) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16040960235)) (node (node (lf 1207006482449645572) (lf 12214362166) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 3288670225) (lf 1071972719187050508) (lf 3288670225) (lf 3288670225)) (node (lf 121510330671253) (lf 720654015100207116) (lf 121510330671253) (lf 121510330671253)) (lf 132507192074449)) (node (node (lf 10134659219) (lf 131951059927056) (lf 10134659219) (lf 10134659219)) (node (lf 1126002723126591642) (lf 127557510103144) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1728667) (lf 765703206855852070) (lf 1728667) (lf 1728667)) (lf 2089087)) (node (node (lf 10551960965571011592206) (lf 12215287862) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 110514274869385) (lf 116010422517808) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876069) (lf 140748628820006) (lf 1876069) (lf 1876069)) (lf 3309861))) (node (node (node (lf 22541666164741) (lf 3342703) (lf 22541666164741) (lf 22541666164741)) (node (lf 92919941079177) (lf 1004379691844468744) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750412305) (lf 1152999579059339272) (lf 53331750412305) (lf 53331750412305)) (lf 132507057823917)) (node (node (lf 9961376916589078724614) (lf 16107462768) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 133603213598867) (lf 1004400582968360974) (lf 133603213598867) (lf 133603213598867)) (node (lf 1827033) (lf 1062926485121531916) (lf 1827033) (lf 1827033)) (lf 16846315699)) (node (node (lf 117108257235077) (lf 8855355968876922372112) (lf 117108257235077) (lf 117108257235077)) (node (lf 1144019321196298398) (lf 950357388916310052) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 794719) (lf 114359947362352) (lf 794719) (lf 794719)) (lf 17249067233)) (node (node (lf 88521357598865) (lf 139650191573046) (lf 88521357598865) (lf 88521357598865)) (node (lf 8560262142083443753096) (lf 17181696048) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676901) (lf 140750642249776) (lf 15906676901) (lf 15906676901)) (lf 3244337))))) (node (node (node (node (node (lf 90119) (lf 3277107) (lf 90119) (lf 90119)) (node (lf 1008894837821472912) (lf 15033909344) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13758980235) (lf 1044951123972915250) (lf 13758980235) (lf 13758980235)) (node (lf 7449944167) (lf 140751447654448) (lf 7449944167) (lf 7449944167))) (node (node (lf 40134926082057) (lf 3506545) (lf 40134926082057) (lf 40134926082057)) (node (lf 15637749925) (lf 122606285029384) (lf 15637749925) (lf 15637749925)) (node (lf 62128917192781) (lf 747685508200841224) (lf 62128917192781) (lf 62128917192781)) (lf 8855504637150434525356)) (node (node (lf 9731956871) (lf 878294296917508126) (lf 9731956871) (lf 9731956871)) (node (lf 12148170917) (lf 1062965520066510862) (lf 12148170917) (lf 12148170917)) (node (lf 2023635) (lf 1153025967607234572) (lf 2023635) (lf 2023635)) (lf 1675403390463279188)) (node (node (lf 954862087250813074) (lf 11543969816) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 581699) (lf 1044951123033391140) (lf 581699) (lf 581699)) (node (lf 1827023) (lf 17181179952) (lf 1827023) (lf 1827023)) (lf 3219847))) (node (node (node (lf 1597579) (lf 3342661) (lf 1597579) (lf 1597579)) (node (lf 1315106069458231330) (lf 131955220676686) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 130305886871749) (lf 1062965523690389572) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129453998121) (lf 8707800059272789360708) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 110511187435657) (lf 3539327) (lf 110511187435657) (lf 110511187435657)) (node (lf 8633913990596238000266) (lf 1044957718224109576) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132505178595473) (lf 7674593206973476683784) (lf 132505178595473) (lf 132505178595473)) (lf 17114734831)) (node (node (lf 26939175854089) (lf 139651064365182) (lf 26939175854089) (lf 26939175854089)) (node (lf 12819292339) (lf 950357387842568212) (lf 12819292339) (lf 12819292339)) (node (lf 14564368585) (lf 855761998687109134) (lf 14564368585) (lf 14564368585)) (lf 16577880247)) (node (node (lf 6715326495144419672198) (lf 109961766567966) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8412670172896167502018) (lf 1004417077253636134) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9445746397716005191888) (lf 140753058922600) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3244301))) (node (node (node (lf 10000343173) (lf 3391829) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 1144016571208810536) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898083468) (lf 1071984268823871592) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 128108474212521)) (node (node (lf 13624254603) (lf 13087522846) (lf 13624254603) (lf 13624254603)) (node (lf 16040419471) (lf 950352989259120652) (lf 16040419471) (lf 16040419471)) (node (lf 8855446076609772716176) (lf 8560145008904202862600) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 62129722695729)) (node (node (lf 88520417976457) (lf 83572547584016) (lf 88520417976457) (lf 88520417976457)) (node (lf 1499289) (lf 116009886548010) (lf 1499289) (lf 1499289)) (node (lf 614427) (lf 1044916484390125588) (lf 614427) (lf 614427)) (lf 1153056760913527000)) (node (node (lf 119307817394313) (lf 139649252048936) (lf 119307817394313) (lf 119307817394313)) (node (lf 1646665) (lf 1004410480452206634) (lf 1646665) (lf 1646665)) (node (lf 1876131) (lf 140748494602276) (lf 1876131) (lf 1876131)) (lf 3490073))) (node (node (node (lf 10134560903) (lf 3309923) (lf 10134560903) (lf 10134560903)) (node (lf 57727112241189) (lf 1144027567533047886) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125265038) (lf 720652915320127496) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16040943819)) (node (node (lf 95117487743109) (lf 13423370312) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466419) (lf 950340894765252622) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 1152999579327774732) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 141303419314385)) (node (node (lf 12013756563) (lf 8264898028930557345808) (lf 12013756563) (lf 12013756563)) (node (lf 69823216672799) (lf 130856850292846) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810525) (lf 1062940782262845478) (lf 1810525) (lf 1810525)) (lf 115457101795695841518534718)) (node (node (lf 88521357615247) (lf 14228553812) (lf 88521357615247) (lf 88521357615247)) (node (lf 114912455598217) (lf 116012436029488) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693637) (lf 1098971775351783466) (lf 7315693637) (lf 7315693637)) (lf 3309863)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123156108083344) (lf 113263120072776) (lf 123156108083344) (lf 123156108083344)) (node (lf 1679437) (lf 140751649783858) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 140753058463792) (lf 16040927463) (lf 16040927463))) (node (node (lf 79791760605869320014209030) (lf 3449251) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1400875) (lf 1004393985495842824) (lf 1400875) (lf 1400875)) (node (lf 53331750363153) (lf 936836692550746120) (lf 53331750363153) (lf 53331750363153)) (lf 1957999)) (node (node (lf 10671480971) (lf 107214867251230) (lf 10671480971) (lf 10671480971)) (node (lf 134702322573461) (lf 1098994317085540366) (lf 134702322573461) (lf 134702322573461)) (node (lf 1826967) (lf 1153049057351761932) (lf 1826967) (lf 1826967)) (lf 16443547829)) (node (node (lf 2080579607) (lf 109961363914776) (lf 2080579607) (lf 2080579607)) (node (lf 1613893) (lf 1071979317867429924) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 936856485370658884) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3285391))) (node (node (node (lf 1089541) (lf 3457353) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 131956428636256) (lf 99517413531813) (lf 99517413531813)) (node (lf 130306155323589) (lf 1099000917779185732) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282160193960348811304) (lf 9003056057440805912656) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7379382255801213173892) (lf 13087408144) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739076749) (lf 1098994316682887176) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353741) (lf 8560054936911655288840) (lf 132506252353741) (lf 132506252353741)) (lf 17114718439)) (node (node (lf 44531361882121) (lf 1144021519950659638) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819292311) (lf 950373880517230612) (lf 12819292311) (lf 12819292311)) (node (lf 1843417) (lf 140747018207246) (lf 1843417) (lf 1843417)) (lf 2023669)) (node (node (lf 1261056275853262868) (lf 131951999451166) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 8412670172895966150788) (lf 1062972118746890278) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445746397715736690848) (lf 140753461575790) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3293455))) (node (node (node (lf 11074117765) (lf 3490135) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 100067639132214) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 43435743043599) (lf 140753059340392) (lf 43435743043599) (lf 43435743043599)) (lf 15638012073)) (node (node (lf 13624500363) (lf 1409187) (lf 13624500363) (lf 13624500363)) (node (lf 16040583311) (lf 950357387305697292) (lf 16040583311) (lf 16040583311)) (node (lf 1990867) (lf 8560226073697495678984) (lf 1990867) (lf 1990867)) (lf 13577312605488510795824)) (node (node (lf 720655664502898824) (lf 12080775184) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1384601) (lf 116010423418930) (lf 1384601) (lf 1384601)) (node (lf 1810635) (lf 747687708834709540) (lf 1810635) (lf 1810635)) (lf 17114816747)) (node (node (lf 2080595979) (lf 13423181896) (lf 2080595979) (lf 2080595979)) (node (lf 57729259970569) (lf 1044957720505810986) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892515) (lf 1153035864822644772) (lf 1892515) (lf 1892515)) (lf 3473695))) (node (node (node (lf 11208351879) (lf 3342697) (lf 11208351879) (lf 11208351879)) (node (lf 26940786647049) (lf 8265069196502723313736) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750412365) (lf 8559919828922833928200) (lf 53331750412365) (lf 53331750412365)) (lf 1941613)) (node (node (lf 774698310208405636) (lf 13691805772) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102816619602099) (lf 950349690858405902) (lf 102816619602099) (lf 102816619602099)) (node (lf 729111) (lf 1044923083876270092) (lf 729111) (lf 729111)) (lf 1153054011731837136)) (node (node (lf 46730922074117) (lf 837769595913158672) (lf 46730922074117) (lf 46730922074117)) (node (lf 12819325087) (lf 17181696160) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 93469226172458) (lf 6241820749) (lf 6241820749)) (lf 141304358887615)) (node (node (lf 105014166282383) (lf 12483739702) (lf 105014166282383) (lf 105014166282383)) (node (lf 128107132035209) (lf 129756532932656) (lf 128107132035209) (lf 128107132035209)) (node (lf 6778560549) (lf 1153055656434892842) (lf 6778560549) (lf 6778560549)) (lf 3195179)))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 139651399532616) (lf 417827) (lf 417827)) (node (lf 59928551661581) (lf 1071972722542493758) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577847527) (lf 140753461166128) (lf 16577847527) (lf 16577847527))) (node (node (lf 110510650499207) (lf 3391869) (lf 110510650499207) (lf 110510650499207)) (node (lf 1342130965958639626) (lf 950357387037261832) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 123709085573325) (lf 1098966279136378888) (lf 123709085573325) (lf 123709085573325)) (lf 69826438324303)) (node (node (lf 113810124955783) (lf 1144021518340046878) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702322458773) (lf 116009215361044) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002143725928598) (lf 87970460073998) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 7986896951)) (node (node (lf 10671562903) (lf 123155503644696) (lf 10671562903) (lf 10671562903)) (node (lf 97926681115941660810297348) (lf 950352991003951142) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457315920) (lf 1044949473497514064) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 3391821) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499013) (lf 98967590518814) (lf 99517413499013) (lf 99517413499013)) (node (lf 121509793800333) (lf 1062972121565462608) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789404841) (lf 1153051260938453072) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7379454317793767399556) (lf 13087473688) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 129753983303820) (lf 1004380791624548364) (lf 129753983303820) (lf 129753983303820)) (node (lf 123709085524113) (lf 1044909887320358920) (lf 123709085524113) (lf 123709085524113)) (lf 1974385)) (node (node (lf 10035389090457605750792) (lf 139651064479870) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105015642841255) (lf 1062972117538930708) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777817) (lf 8707800029585975410702) (lf 1777817) (lf 1777817)) (lf 17248985321)) (node (node (lf 84122774184073) (lf 100066832859176) (lf 84122774184073) (lf 84122774184073)) (node (lf 5302181895) (lf 140751649685542) (lf 5302181895) (lf 5302181895)) (node (lf 876647) (lf 8560036937906308562980) (lf 876647) (lf 876647)) (lf 3522833))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (node (lf 15503532199) (lf 116560716202068) (lf 15503532199) (lf 15503532199)) (node (lf 100948774286038799349235726) (lf 1099008066416705644) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7315742763)) (node (node (lf 9887797105876965343236) (lf 1597620) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130854635782286) (lf 1044951121422778380) (lf 130854635782286) (lf 130854635782286)) (node (lf 64327135043605) (lf 1153035862943596552) (lf 64327135043605) (lf 64327135043605)) (lf 141303419363565)) (node (node (lf 936836693155217544) (lf 113259361976336) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1126004372998078634) (lf 116011631378500) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1826971) (lf 1044925284241702948) (lf 1826971) (lf 1826971)) (lf 1144052310303654074)) (node (node (lf 12550627475) (lf 15033794656) (lf 12550627475) (lf 12550627475)) (node (lf 99135754527527676485877768) (lf 1098994318964588586) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990851) (lf 1044926379994775590) (lf 1990851) (lf 1990851)) (lf 3195173))) (node (node (node (lf 7305658333200028598407) (lf 3342701) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10920940892388331929608) (lf 8855446073854818779212) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 62127843434569) (lf 7010402333927667777544) (lf 62127843434569) (lf 62127843434569)) (lf 132507057873069)) (node (node (lf 43432789811215) (lf 15033720928) (lf 43432789811215) (lf 43432789811215)) (node (lf 133602810945683) (lf 950352989393338382) (lf 133602810945683) (lf 133602810945683)) (node (lf 974871) (lf 855760899175481356) (lf 974871) (lf 974871)) (lf 7852679219)) (node (node (lf 99516071190675) (lf 8855337954478412857360) (lf 99516071190675) (lf 99516071190675)) (node (lf 17114325175) (lf 1004396186398179364) (lf 17114325175) (lf 17114325175)) (node (lf 15101305037) (lf 97867272699952) (lf 15101305037) (lf 15101305037)) (lf 9445881518900173848766)) (node (node (lf 8191210140627843104910) (lf 116560447045686) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560226109437932765320) (lf 134154579509296) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241445) (lf 936856480001851440) (lf 15638241445) (lf 15638241445)) (lf 3326251)))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 131955086458956) (lf 1466531) (lf 1466531)) (node (lf 100344827939109294114947084) (lf 140751649882174) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15503777959) (lf 8560226103384309628990) (lf 15503777959) (lf 15503777959))) (node (node (lf 92918464454789) (lf 3408255) (lf 92918464454789) (lf 92918464454789)) (node (lf 102815948431499) (lf 950373879711924232) (lf 102815948431499) (lf 102815948431499)) (node (lf 132505178595529) (lf 7674584199774221926408) (lf 132505178595529) (lf 132505178595529)) (lf 16175194347)) (node (node (lf 1187857) (lf 107214598930486) (lf 1187857) (lf 1187857)) (node (lf 11437260579116744491030) (lf 950352989795991572) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510288969) (lf 1098966279539032078) (lf 6510288969) (lf 6510288969)) (lf 2089207)) (node (node (lf 12282159251) (lf 11544018974) (lf 12282159251) (lf 12282159251)) (node (lf 112713432342661) (lf 950363986120392742) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345441489) (lf 140751448309840) (lf 141302345441489) (lf 141302345441489)) (lf 3227913))) (node (node (node (lf 2483200005) (lf 3457359) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113757855906) (lf 1144016570537721886) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8117504253868195217548) (lf 140751650029648) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175145189) (lf 1153051262549065832) (lf 16175145189) (lf 16175145189))) (node (node (lf 2885804043) (lf 900827138058944536) (lf 2885804043) (lf 2885804043)) (node (lf 11476983951) (lf 122606285062156) (lf 11476983951) (lf 11476983951)) (node (lf 8265082710607389065360) (lf 140746615554056) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 62129856913489)) (node (node (lf 114908697059469) (lf 927853686511222860) (lf 114908697059469) (lf 114908697059469)) (node (lf 12282405017) (lf 116009483894820) (lf 12282405017) (lf 12282405017)) (node (lf 680011) (lf 882793497827508244) (lf 680011) (lf 680011)) (lf 2007257)) (node (node (lf 10805780629) (lf 113260972589096) (lf 10805780629) (lf 10805780629)) (node (lf 15503843527) (lf 950357389318963242) (lf 15503843527) (lf 15503843527)) (node (lf 1892581) (lf 1044925280483147812) (lf 1892581) (lf 1892581)) (lf 3375385))) (node (node (node (lf 2617319431) (lf 3539297) (lf 2617319431) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 131953879056496) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405666967695) (lf 140753462091886) (lf 131405666967695) (lf 131405666967695)) (lf 16846266603)) (node (node (lf 1207006482650996740) (lf 13087719478) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 7583703081) (lf 1071979316256817164) (lf 7583703081) (lf 7583703081)) (node (lf 134704470204565) (lf 639588116121894924) (lf 134704470204565) (lf 134704470204565)) (lf 141303419363537)) (node (node (lf 10403094675) (lf 139647641436176) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 127558315409512) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 91270202916902) (lf 2056395) (lf 2056395)) (lf 14093884496544902529118)) (node (node (lf 10551960982613777399830) (lf 1523892) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 114912455614601) (lf 122607492284464) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315726437) (lf 8560226090190170095654) (lf 7315726437) (lf 7315726437)) (lf 3326245))) (node (node (node (lf 40133852209157) (lf 3375473) (lf 40133852209157) (lf 40133852209157)) (node (lf 11342766217) (lf 1004380791356112904) (lf 11342766217) (lf 11342766217)) (node (lf 62127843434513) (lf 720657313366704136) (lf 62127843434513) (lf 62127843434513)) (lf 132507057627309)) (node (node (lf 9961593089371192508422) (lf 16107044931) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 6863008549520194945170) (lf 950363984509779982) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777863) (lf 1071933684510490636) (lf 1777863) (lf 1777863)) (lf 9224480056519836713138)) (node (node (lf 117110136316053) (lf 8265069165716397735952) (lf 117110136316053) (lf 117110136316053)) (node (lf 516145) (lf 950363985986175012) (lf 516145) (lf 516145)) (node (lf 778319) (lf 127554087092272) (lf 778319) (lf 778319)) (lf 17248952545)) (node (node (lf 123705863954585) (lf 13423296584) (lf 123705863954585) (lf 123705863954585)) (node (lf 1663051) (lf 950363986925699122) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 1044949469739221040) (lf 16443547845) (lf 16443547845)) (lf 3309873))))))
set_option maxRecDepth 524288 in
private def p27196 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa1c66786090f4a1e2c3c18869196a002c1578ece801732d4647837f198a08fc1308803195a329c1438ccf0c121e943c587830ff2002c10a8c6d017a0a543f787870fc621e41268e8d00b631e40f780c919a61b04172869b023e112408e40c9994e08fc1438ccf0c1209844018cad042a1e9463680bd052a1fbc3c387e31d1a31e465a837f01911e962238307196a21943d28e9090cb200c656865919a6329c11f8287199e18241308865198a0b3c63c8edf1d1921961bf8cb4888f329c11f8287199e18244018cad042a098466084470fde1e1c3f1824b1d1a0c7463c8cc510ca3304653823f04c2200c6568215050e333c30484470fde1e1c3f1824b063a33147468c79049a016c43c87ed0f061fe40058cb5059e334c36082e50d36047c2248ed10239111e653823f050e333c3048803195a098422347a5900632b410c86570cb2334466985fd0f4921961678ed8888f085414982910b76001c006824d088e0bb23d2c245059e013c4b5478b842a1f843f6824d000e0a5237ac8930f4903261678cc480171bd40648cc10016008c0098803194e32b410a823f04c208641438307199e091430485c304960c6c18146f58192330400580b90026200c656821504321f8c3c387ef052a195c66885fd060e0912064c0b9100632b410a80c90fc61e1c3f78290819302e476e800b0026200c6538cad042a08fc130821904960934746831d001231e466282cf19a6196414a87f10f1620141768ed50dee09143008cd48017329c11f8edb1006002c66080c90fe21e2c40287ef0f0e1f8c3f6878310d2329c6568215047e098465a824b049a3a3418e800918f2331414382cf199e334c36082ed0b6a18a2064c803195a0854758400b8172200c6538cad042a08fc1308edd0016334415b865701820a5463c87f10fca3a32005cedd047e08bc11980b90046200c6538cad042a098410c8a9f15463b7c125824d1d1a0c6c0058c7905fe0c0c064875306b6174437a86f905220b3c66a87f119a61e2c32c88650b7a17842f58ccf199610d4755864d0d053b7e4018cad042a1f8c3c387ef1d613b76653823f1db718241438cce9db31964669496b98da32d463c8151024625aa76bc1d706b1297e3318ec88f0b1e140074803847e200c66083071dae0a1c6678cb519a61b0476c82ab05321bb452f4ed99006330418389c89daf32d41628e908d0b17f43424803847e098413d8ca7050e333c30488030f061f847654ed183de323a401c8031daa3b444e44ed5847e09ec653821306260c4466a8c810dee3b4e0ad82ec9da321a411f827b194e0a1c667860904c232d41558ecf99a21b1c2ef8628900708fc130827b194e0a1c667860910061e1c3f18ecb8426092c126831d00c23314763c2c318f13ace30386c10c513a3e1c4887188720eba1ccc3850bd6135c1cc4435886a109c2b2423f9d6633543ac8cd10bfa3acc66a8871002a32d411f8ecb1d2108fe438805319023acc66a80571996135c017823f060e330410b8ec6847f0864747823e9d8f056c0b982ed0f72200644888009d1f3acc66a887100ae332c0298c810eb233441558cad09ae2a7c7478ec69d97086437a86f719820c1c19383028f9306c43ccc7990f9121c676588709d9b157c2214ecb9d9632047598cd5043217f4120824305560c1c6568cc1042a1bdc0ad82ed1d62201444687f090e33acc7648cd490c316f4438889110c13b2e7598cd504320c4412185fd1d931d646684ec79d4e2902762c2c918f13b0e1c483ae9d8301d428b488b8c1e1942411c87b11151e3e411878f11161c1a75fc7a511261fea747c2af18da00bc05e8215196a3ac43f682dd0f061e8c06a487784323a3a3c9c79310ed3af644887e09d77086402b860304851f963c587e49d73195c1494eb78d063ad632f86610ac93ace39d8cd69d633abc1498c6d0cae0abc6684eaf817a0a42403c78f100d3ab675187a29d570e2402b860307553aa61c480570c060eb2753c52909cd3a96109824a9d4722443f644478fc6224c4014441888e153c2204ea1880e110a74fc53507f53a760f782049d3721443d44e998f4e208644688209d2f086402b860304813a5644687d89d2717a401f822c9d230dfc6624e8f85fe0c0400a85c304891a362ba85250b511a2634485c10d193a3610a806104993a2e44e87ca9d13017c304824c9d0f033c2b240cd819a1592417c885105d3a162c2852d096e16a2650c26b04c63282741c5850a5e1dfc2d54e818b0a125c20184629cdb161c73643e987d20f6c28b4be597ca2f8c28b4e7f8c621ad273ec35d1cf71d543a985da8ccf39740fd83fd83a600b21fbc3fd09fe0fda332c38909be17fc1d746318cce19942b2462f8c6216c43174e7983a6034273bc89910a9106e200841a9083102423447978f2e2102278c4f709e21d8273ac5870772100c24a84629ce70a6416b4e7185320d6a737c585093a39b61dc84669cd70ee42c2849d08c539a62c284a90aee169a733c5890e561d443bc8e65858e0d6a731c7cb113a1efa730c76106af1f4442e88a486ab0d5c2b183549cbf181c32c869a9cbb06740e881fa9cb707540fa4e5981560fe272bc3611ca539562be85190ad2164a729c19303bd39462be84930a42165a727c5210b1d031e06180c70ac9393610a82929c9705841814e49842208a2723c04d01e1) (q (ReplayFast.packedGroup 6 0x3c362c581a303aa07ea785c4030ac93bf62be856d0e963bf2730ce6103bd329e2c58ca6875f0db41d747d983be1f641c0409d813a024c0164f0989920e4426c480b913a202a355c6ab1e0d212e44e884b09f13c1e39287290bb53c162a48cc09e07161425a852d0b4d206e40e881a9e03228c41fc885107d3bfe04181b09dcb160c1b38ee49dfb1d8466985929ccb399476c44e58b160dcc72d417f82fe1392656ce7b1959163e28f848d0b1d3bee0858e749df3133c2b24cad86d20d641ad82f919593bde247808302b13bd625384669de71d2c66044af8aee12bc2d34ef1810606b2772c74b1dca394a777c51f091e1642776c10d1ce93b2e44e889b1995216e084820e8f97204c40c889d10ba1f2c42d8ecb03bd28de2658a36993f327c0c7885f03be1f4e40e87d29dd715dc25885a8901b223c4064ee990ae1f0e44787c29dcf1c8438e85da94bf227452f4ee586ae3302771c8131032227442e87cb10b6077c29e85928f8f1f1c44d4ee18b160dbc72d4edf8b161ea61b787a899ab33543e54edd8e9e1d342ed4edb899e1d3437f4ea789963a9a76cc5890ea20dcc3bc4ed5899615e42724ed389961392270c39b09c13b4626584e09d9f217442d4e639cc606ba05bc58906f61a9c3bb40b5816a004405b47ef8c7e1fba3c3c60f0be21e1a765c4ef0b253b26384870d1d8f1aac35785da9d8b1c2c38785da9d731a9c3b84eb181ea399c22d81cb09ea0772748c2ef06b139de34e86a10bb5335644e885294bf16043e5889b14bd040e0e9810303e5334e4298ccf913a226a665c5810e320d8c3b04cc18b021c641b38760995b0a942ed4ca786d6068c72d4c9f8a42164a636c3b907f5225e44c8896908f211c415c89910552a8642388990f81297e0ef84f70ec1293e1b8877290f339dc44b47ef8e3e162431985db0e9e1a743b847e189961c3431885da8fa321743e847d98f961f1e44e88128f53065c72d440b83b2102c2b2468d8b0a1a32114c04304511e0e2bc839b09c5199604687e111221e6a223c61f0c3a145a1d7c7510e561dca153c8790df200ac2ed42958436187c22342938bd219ca125c85d0f8d056665a81591d21088e40087d482b3088c0ac8cac84470a4c0058c9f057a32d41318ca682b30a4c0058c9f0422056444687f1196a098c65382cb05921fba0acc223100a1f64149800b193e32d41388ccf02b233443ac878282b30564660800b193e08441258cd50dee08b400282ec8497002c64f8211049608b2111c80502b233040058c9f042216d41118ed31901088e0058c9f0bda33542f48cd10bde332c14982230b66084402a8665081e10e463680bd052a1fd442887a901b232d4149800b193e098c0918ec5194d0a4e0058c9f04220a9c65382bd05960b246568cd318f21f8c3f8888d0fb20a4a153c2a7195a002c64f82930b621f5463c8891059e0eba153c15919820b14669860b1d960a9c3f047ef99a631e43f1c659149d16c603082110fc609342d885b7044e25ac52747e384221f843f1889111261f543f782270b66293a529c06d0a2d293e05f8294946f15d4272496b9d461f5243cc21f06161be4181482590a2209243bcebd0fa921c6215843b0ac91bee21b856482cf0ef40164159843e002c64f8a9f154632d40ac826104c609c46538ccf0652185412f801d00ea01cc0b386fb06091fb61c284d7072d059e65a800b193e05641318ca704c20ca410f8271199e185412f806f18f201cc03a8021003a084454f8aa30df60c0c184830b1902335401f85ed0f1632b411682a50faa176c44885f10fda059c668478b842202fc14887f1111a1f6411646fb8df61d1428b415982b21e2c65a8159057a3a42432c0bf10c91e2e65682930faa22443f6878b017e31e41668cd310071964726478b8016219464f415982b20a9e44887d50527002c64f8211045633541498cd10bd2089a149c00b193e0844112824b8bf2002c64f802f008600fc01d8ccb190231b41c484df10e108ae10885ed044d05666538cb5043e002c64f821104960564184830b1902335414982a7045632b21d7ccd30c1619643c542a794be002c64f8211196a00fc11287d9111a1e9c1538c6d075e3a42153c0c5054e0ab476443af8016327c65a803f1d8e0c0605d812301a90a4e0058c9f042232d41498ca684971fb43f0800b193e084418d824b049216dc305800700c2334c63c8295058e32b20accca7196a087c0ac82ff0016327c108829390ee08ae3f687e105260a442db80070499059e0058c9f04223ae443b41598fda32d410f800b193e084400a802b02b2059c0b08c81007e200c43c83010b861bf437c8cd50bda08ac3ed887b0f7a3b240058c9f007e2a7c551817309a6135c6658435075d21e60058c9f04220a4c43b48038016327c3f687e1194e08442db824d000e01844018c7890ef32b41a98e9090cb08441484803996a002c64f821110060a44656480385863a423d2c6b70d05092e0058c9f04220c6c1948ca704c6092a3cac3e90ca11e1e36a86508f071cf466a444780ea097a11fc0550cc9002e11f827b001503260ec81d70059002e4018cad042a08fc1308cb51542329c1438ccf0c12111c17383070f4a0dfc66283270016293c43b836f06e20a4c51b8a530fde064c38c878706461f8c4068e8d0f2a1f340f1400b847e09844018cad194e) (ReplayFast.packedGroup 6 0x6c2152c2a506b53f8e33889d09e9f02047a74827845a209c3ef4fe19bfa135c6a54fdf8bf60eaa7eec3c50a2d3f6e07b884c89b3136441c84209fb3064c779cef30e3213e44504fd7878204647404fd58ea21de27e9c3b908c13f4638e86fe9f9f01441d44fcd8ac2110a7e5c3b31ea93f261d685fb08850456087811500593e861d98fa09f8f1aa443d4fc58e3e1dc27e0c58b0a2214147e04fc385f21bfa7e0c77903d215927dfc7191ee13ef632285da9f770e447134fb98c063b0a7dbc83f10b13ed62378f549f67151c0ee4fb18772130a7d7c51108d13eb641f88a30ec93eae02883aa9c971bf4725478d8b02064438c878d114a1d7a7d4c6a908c13e9e22a8f010ebd1f363e187cc9f4b127c7c34fa380ca02ba7d0c0f711093e7e0578f9d803a060a7cdc37b1f331d443b94f979142064427c4f95907e1f3a7c9c19d0a2d3e4620285da85e31c9c17886fe9f1f15143af4f8d8a921d827c5c2a306b53c167458ccf1ca73c1472948938a4a224a423c1d503f51e663cc88a6907b211c26c47cd8f9a20f44424f8986ce3df46604f878772118a7c2c407087d21361d984568c5318a4426886a9f07012c1d44f81880a15927bfc52f0efe16ba448c1a511213df645287d103c53dee297877f0b4d3de608684649eef3a2c42985929eeb1aa42324849815214cc3278f52907320e4424479788aa1b343cb88869ee706740164f718e961d827b7c6710d9d34fe1c88d3e9edb03440164f6b8bfe0eaa7b4c40308c13d9e2a384569ecb17947244f63833a05a27b0c7910b793d7e2fa83aa95432a840d64f5b80ae180c1224f558802115277aced11da606041d54eef82120daa771c64f07ed3ac62fa83a68f3b1e243d34785806605b404687850f393abe1dc83f29d273d6c21f4e89808e012c2714e6780d6145a1d1c3a31da132863998516913317e42fd87470a220fca449c5750b4d22460cf802c911f11c4338841908aa20ec41a488d86d23ac23f0c7090fc122162bf8f548afb15f477147cb8afa1f2a333c58b0ccd1fbe3bd87ee854f087c153487d86d2399a43dc5871de921be2be8eee845317bc114486784d23282431c26d1d11217610a8eae90a3084474941e18b060782124c2130491165e2be859685d7085c17542ed842e0bb2174c21705d10936109824c84a3084c1284291842a0a4214bc215052d0e561c28394872f0e141cb42278422089a116c2110459115e2bf845689b3132426c45958afa16523b0c5810ec107762c181dc83c7160c0f147638b021d8a3afc5810ebd1d9e2c0876688bb15fc22e445b8afe116a22ac57f08a911662bf8458844b0844112478d90ba1e323dac85d0f6920c642e88308f1322343c447bb911a1eea3cfc88d0f3d2136449884c8f0b224c3c247d791261f5a41cc885107113e644784f88fd7223c3f54837913220da408c81110f9213e408886e904f204441347af90a21eba3d0c8510f411ef643d87bc8f5722443d545bd90ce16f2426c8630b7913e642684f88f1b213c27c400f8f1a003a3c4c789001d093e3048213049d163e2be858e9e83064c0efc58303bd3c3629085918afa1642270c5270af213823b2c5810ec9395e2c18e569dd71614775489d8a6a22721ccc04107311f8e10a87e29083161c420424584320912121c21904850e9e1c483a6875b0e241d646ff899e1bfa0b4c4d102d1090610c8240847b086411e425f8436097a2d6c5850b5916ae2c285aa8b5316142d445a78b0a169a274c4cb09d1138e26584e289cf132c273440d871a10321d4c3890751030e0618e4687570e241d544638b0e118a2d7c5850b5d0f161c583c488cb161c23244618b0e1182233c58708cd11a62c384688ef316243bc47718b121dc23bac5890ee90c1610f83048607087c18142ff843e0bfa725c21f1c9507e62c581f883e7162c0f94e5b8b16396a0fac58b03e907de2c581f68ee716243b947778b121dda76dc52d1e810dae1b58f0c8e4b1c9476d4e698a5a39a272ec58b1cb93d760868e809eb7012c0594f5983460dd40fdc58b03f53d5e24386711c6d3d560ee854708ad3d4e1dc84a107f53d4620084189e9f0644727c5210afa06c47748e4e9e9b14847a48e549e97100c2214f498f92217a7a3c6490e8d3d1602280ac949f162438f8a4e8207162c0814f4389ae2fda7a0c5850aee12a42d4482b8b0a14cc3bf84b50b5d12be2c284ae88370ecc20d83d5105620da79fc5f70ca13cf638f877b1e771624527c751149d164e2be85929e73100c2bb849708793cde2c1818f03bd3cd61b18ccb0f8e0e02416c88f105922760cb81fd014e072244dc89d0b02226c3b04eb98b123ae2402c88d10093cce069841e905320ec4144f3181d200b226dc4c909b53cbe2c285ab0b4e3cb625d82048fb3160c3ec4f2b8d1e39b2794c87f0da13c9e1d983d69e4b0b7c1c04791801e21443c84c9f8b06327a791c5f10bb53c860c781ae9e3f02040d84e538b060d9c72943af8b120eba40ec10d1cd51ede40e87b68f671f0c3d9483b913a20ea0d9c60f0d6906ae0d984ef03551ea62c281ff0f513c763a38edb0fdd3c6e3e1881689c3132c270478389961e0a441c88511053c661b581a303aa162c72d885b03f53c5e40983809e2b0d1c1074f13893e39b20bfc4cb02fd3c461b681d51cce3c32730c5811cc13c3e0c0817b0059))) (q (q (ReplayFast.packedGroup 6 0x8943ee87df0f42213c54185e515a71b04303862a95072a0c5e78ab187ca2f2c361813305c92a0e1e38051052e02e4003808d0bbb047c07844df90062f1a187c05108720eac726823f95260fac5e740058bda17942f785b50b6617740178003000a00d401f84df052e1fc4402823f165a30bc18782ed180508fe21c83ab150608fc626909515612a0e54183eb16652aee10887fd0ff23a547518229044a089c0018035007e17742d985e50bda17a453e82ad052e137e5e38b2117b210e426f902494fb2cdc6224a4792c2432452386b714fa1ff474a8a65844a29941134a7d8b0a162c172811f157e299e1a6820c94cb17b457185e515b217bc5698035007e29f486c8aba948f2b94521c5890b0a1e024b0c961219242cc5668be114860acc5de8a470faa3af47518a6194c22fd416582cf173616c457c4a618cb21f8c14b8af9000e0b248688b9a948725845f08acd21920ab45f885e9044e1f5475e82c3057a0b1457c8b9b17ea0184868496f80d200b24b0c5570aaa0d7c7388960849301841244961964a432456682ad17e217a411387d51d7a25845cd896f063a2f7c185875917f125be75282490c1601845fa82c715f125861568bf105820afc5fa8af912c2094c2f482270fbe1e4c3ee87a10b12162c4b78a3d947e25c61b18a3c92df16245a68a4314c203dc4b7836712e129862c3858914ce0d9c5304a438caa17a42c38585023e051c0a58a9517d200d402e808d0d761134339848114c925862c390c3148625842268b4d02962fa2592d0c921662b341598bbd148e1f5475e8ea310062fd472682910b6e001c05f824d15f20b345cd4a478422142c286850f09fa08a4112822b17ca00fc5fc8439047e2c9251aca3506ca291a59bcaab166e315c61490d989be428286bc061049941be83787d4a1ab183c2c385890cba1b5435a50d38fca0932868c60b0499433e35b90a2a19b19e42ed50c9a1660d3486450cb81820472864c5850b1608245a050c7867e082285bc0610c120932524c34106f9259e2c38585149611cc52449658b0e16144b28967216e11ec33f8968a18b0c1c1ae50c38b0e162c51a80f7148543062c2858b041542ce85990bf8b0a162c85ec34d04112f0e1bf8bc2a17718ac3f4c84f0fd142e6032811ca16f161c2c2896712ca11bc4b150b58b0a162c10450b3957e0abc5b183130eb22daa858c03b04490c8629885aa863f0c8427b831ea15f14cc29b80b2836f06dc81340d7807a0e5474c80d6a15b0b9475f80d8a15714c41018eeaa1530ecc23a8456a14f046c1b55075808a04ec83a4a69890e29a2852c47108ee29aa534c47b091a29a2851c65d0d05423603381b7211942861f585f500960eb226cc51b09b1427e2f885f90e8d427628f84750b21426e28f8596a13311ec34a90970ebe13b427985911f6e115284bc8a3114a20fc767845509d6164284ac04b0bea0fac1d550939b52360c3638da281e70aa402780f29b670c1418c4ca59106216264dcca504e209ac13a8c9a994b36cc1398267194936ce6d98c9ca1230054078508f992235941328d56a11b011c059508b802200740c250898bfa0902843c4970b4d36ce1368db2a10b098c4d95083809a0622840c5750a4a16aa83fc45920fb14e42c847758eea1ddc3948edca0f715ac2c841178ad6121c2c84111822e0444016507980a241d283bc1271a4141d606080f0a0e7014c02b84e29fef3fdc2c950719c0e052c681506f9d46393280ed01d10a918de31b906d8d461bc2835c7bd02e515162a28454a0cf3b448338ed2a0d33b4c768816120cf01540c150658aa2154c1ad506385320aca280c6a70eee1dd428087290aa2138c76985ff1db9418672e906103f6199c2b083c108c5418628981a108c61026204802ca0bf119c23285130ac207ea3c1c5270f05417629383faa0b7013402884e2a0b3041c0a74e4b86b6392c1aa505784aa0b421fed04303f207dc0d083fca0ab3c1c3bb5053820a041c0165051813e02540164245809e0912827cedd0d571dcc3558774a047123c811504d8a42164a825ce07025a342a824c62b109e1f7a823c55f08793d060ea81f699ab33547a050458e323bf2821c1d1033a07d2820c71906453d8e0e88f62a07f0a6415b486d8f4221b281ec1d10ac9117e22f84c2a077011407850398802116281bc29906a940d62af8774a0671a543b2503183ae0c0a37ec6fd06053dce0d08f72a05b15dc816502f821207e2816c4b10b5940ae29684b50b5d13662b7839109b1398e0c98e631e8140a674a87a6a04f05740d3502580aa3b0a811c0831c9d408629d8592a03f184c3088516a03b20dc20f501b8e32062e0c58590848b17f41578244a03306440d744db8722136a80bc0bf0521405629e853b1cc1404e14c82b0a0230a641ae500f8542176a806c52d0b55402e1e78d94a0133374639812d1a2d401e24985948317226c4294187831600540c350058a6619241f95003809e03ba800c0cb00593ffe08d84688d0b198c3424ffd810e26ca7fdc4a30d521bc27fcc54f0b4d3fde78288529feb01a47a24ff380963b0a7f8c38d0ac93fbe353877699ab335472a4fed8c1e3b727f5c51503f5394e12c802c8be7183c2f985da8c8f203c40687d11142394a31ec63d0c8e176a7f4c5f91fcf19742ed4fe585de1d441ac4fb381ee3ecc22c47998f32) (ReplayFast.packedGroup 6 0x2dec54a827317d929be30a825e94d301a403282d4800b155c2aa829906ba0014183834d0b0a162c1048b4d168209c45b7874116bd299e2ab855506be39c45234a4b8536394a523c3410b6128fe30a8a3580d2097a4b8c657052d259e13a8a8a92cb00ec116496190ee2e6c54a826516f521de43b826304d22a2a43bca8f04de2dca432c44d1cbd208e2ab85551d21092601c82488ff300fc3c547078e0e1fe45b9827117551fe6135826317111c1e5bd8bed04ce2e6a22fc11f040d05ce1e384bc800b05cc22f800501a616242c582b105321c1c193837c8e0f16142c590bd061d181e2c2858b09fb0d24104417388be00142ab85550b1216140b990c1023e13f418a83590b622e045f090b118421f5c3fd82e50b6f1adc3c045b18b1616c41b289708b63162453185890b160d8451f44fd8b0a05cc2c590c689bf40a406a417382e62d4218ac5570aaa16242c5901106f905ce002845f168242c43ed88230f7a1f54400803b069605cc18a8b6b0bda1bdc2c485850b16270c4ce89c709be1c1c2b48ff705d5137e28c870682e72c640ad817302e214742c485850b16270c4ce89c70ad23fdc174445f8aae155411f830720210c3e5a6837f16a90a4e01085da84933a6c06a423f845e26e2115c5890b1628d2113c05f21a102e605f8296800b43248598961000a02e401a82250faa1f5c75e8ea30ff6089c11f82bb15be43541158ad8847f42cc8648961000a02e401a82250faa3af475187d70ff6089c15685890b0a08fc17286b704921e0462f423f823e049c11f82c705860c3a11fc5850b16299c576422780f2084415982b1044e0a4c26f90d5051a117c11f8127160a218c57a423f8cba43542c385890b0a0b9435b86b50c0a08fc43186cb174e10cc5a2814b0985117e86a80790b0e142c2c284fd0b620b9435b845f01d604f409f83fb16b629a48528a4a88bf259422f45b1823e04cc167845f0db20dfc608445f8b16161c060811d00b619742c485850d6a18141268ba70866117a26fcbb300be09342db8e4c85270a4c16682c9061f0dfc60c42938526219458642938b0e162432e861b0d6a1adc36c82e5024e04cc580422797aa43545e7886317320b2c5e140b9800a258486490b301720acc158830f17aa2ab414984df161a16c45d980450ff231242f282270c0e1f523fcc069050602c41f78c390256259226fc5870b1621da187c5870b1643541878bcf154e137c43b8b0489bf43542d88bab09be1fe4303cea310c90c3e2f282270faa3a8c1878a930c0e219453f460786fe0b3c54d430f8bca089c3eb87fb0b0e162c26f8607061e21de06089668c0f161c2c284330db20524261430f8bca089c3eb87fb061e0b943658bcb160216c45d344df8cba161c2c482cd0c361ad435b86d905ca0c3e08f830e8173001486480b9055a2b7c86a8ad90bca089c3ea8ebd045708ac1608ac4845718241268061058e2ada05cc00512c2432485982bb04561f5c3fd80b9023e0b9411587d51d7a09245568293828e2d9a124c6b70b0e162433482c10d6a0b1c302860f047e1b1c58490d7175d08fe5d590d7160902e61bf85890b160a6411587d50c0e0a4c75e82c306fa0b14586831b049100164b090c90b0e162c5238abb000a0ab406280b9047e137c08e82c300ca0dfc54d44dfa19225845238abb000a0ab405c823f0532137c1bf860689bf137c43b822a847f047c11f82e50d7a2aaa303c5890b0a162c14982bd06fa2d1419f820c852716142c58b5505262a6a26fc68f0b12162c123860b1d4a0b6418d837c845708441148225044e08ac01f85e50bd229f2187c5850b160c3c095829315d90c3e2c2858b16b60a4e0e2820c847f047c0a4823f05c902e61568abb017208fc172812702662c041bf82c3182108fe36186bd186d02e601a82250fbe1e4c3ee87a1104a0ab455d80b9078e181c11f8293023e04fc172808d0d7a017458442938b0e161426186b705ca049c2c2858b06fe0a4c3738a6716bd0a4e58a82c3184108fe20780eb086200d42c2858b04162d8c5ac85e9072902e62c385850b1602e420780eb098a1adc1058b630caa0a4a05cc5870b0a12fc53784bc800b43244b08a47157642cc15980050faa1f7475e8ea3104a1e8411f84df0bde010c05c830f15620f34571843315052b8e4018bca9563161c2c58395081e2a0c558811f024e04cc58080c1023a016c03790d1174d2ac6172808d0d86001c5e58aa38cb20a5a541c5870b0a12f45518a6f8d6e047c172430f80f2161c285858509fa0f1c1fa83f908661b8c261811f029604fc046805d15d902e626f80430bde2aec05c83c70c0e0c3a05cca6f072a2ac43618a83086603ac05c4ab194de161c2c282e5023e2a8c05c8479091e29ec33f8a729547161c2c28433097d02e62c3858b017129be2c385850b16103c54182e5023e12fc53780b997962a8c32c87e3052e2c0405c90b894df161c2c2848908e612145374a838b0e16142c586b70d8612f45e58aa30cb21f8c14b8b010172259e09d90b8861f137c1e38395081e200c5498bcf07de2f2c36182e509120a2c4b3423f800a014421c85fb07560f1c5418607047d00161128005044d08fe2fd805108720eac11f86590faa3a8c1874a83878e181c11f8659006a2a0c4b58224847f2f3c558823e8c0f179436086072092089a541c3c7006a)) (q (ReplayFast.packedGroup 6 0x314e35486ec98a31a3c7374c4d871e1c0455a4c49894a1a3261cc7910fcd30de0278ba6985f111c12f4bdf8b7e2f7a614cc2d082e3152610c4690dbe118a60dc0571f7130660418c98982b0c44608c05304850c8e323836706451a1e2e385d50d0d300e2928a371ed62922210c219043a0ac220ec41d0a7210825fcc10704aa0b525fac3e51ebd0c260b0830906052fc619482d097d317ec330868297cb17f41214be18cc61a0a5efc5c90d052f6664c90771b0d2f5612a828c979f03dc22b4bcb80ca02b25e3c25305a12f0e2e185d10d052ef62458d989773425c3b24bb388de41ea0d7c367035d2ebe0868e6c975704340a94ba78c02090a5d0c3c108d12e6e25386a91ef12e6614c82d2823304640164b958ac2118a5c7c6770bb5003e835800e94970b6452582d6971301e4727490d893e24325c0c3f91f620fda5bbc35506520b4a5b9c46508d20ee42634b6f8b121d44743835a92ef12044bb4b6b94861d82531c36114c52d8e5b18e1496cf0b7c4d941af832206bc73187bf0a92333c6604b639b0216947004b5b97de310c3608c5296b30e2c266851696a30384073802c80ef041c12c807696930bcc0ca816880ef0ef403b4b4587f60fd42fa8ec2966f019402280b092ff122c243847112fd23ce47988f5005920f646f88db0059024641e83d2811f023c0008090921b1aa47e9490b921624340164b3386de3d02596c10d09423e1a590c52d093a16a2588c1a306ea07e2582c69508e21b3a57ec4a50b5213fc28184630ac207ca26dc56f09b5173e2e7821b043a175435a82d295f3064c7c448998be2226257ac36d1fc92afe2c48abe95e31d2c66542298aee421a0dbc067036d03ce06280f2842308441144a498a4a2922574c2f50e49151634a85450ec5102623384650782102256fc58f091a216444186d2959b11d41d98454959301ac1ee83c4911f10042b9888e958b07540f94ac1880242a255fc4cd071614dc55bc71f0a2d248e491867112492ad629285751da12ab61c6838b094a04342314a8b895a2a2a543ce2b1bfe1af4716486799362a1c4338db704de32a254dc761152b13dc0ef493f8a6a0e241c5864d1cb124ee49f846f090224ea49fc93f08ea24e2545c3890716029c29a83f4950f326c65b8dbf04ca375a541c3890716401253fc52909c529f629b84cd07161c8c0cd851694cf1dec7e24a65a1461a0c32f877094c3122c7b74a59893e3aba524c57509c5291e31d8fbc948714ec2a48c9e92cf334c3b149618fa6229c3b1487780a217ec74748638d461a7c2ed45b1843e08741ae430f8cda176a002c34b000908ae10988628447088c17640ef80d202b2002c00513660d345238341069a03bc115830f0b0a162c2d88b9516821d04106814712cd16c613785b1008a01a40568147158916c62d88741156916c64b38a7c8aaf155c2aa85b0845708ac2ab8555060e16c61ac82bd06b903be18780ef008a013c4b085b081df00142d888770b6208ac18780050aae1554285850f0e821c1c10c8307062209041ac835d02d217142fe80c5058a0b0c0168a430dda01dc0a480ee948f42d45a64a398afa0e0243bcbb917fa098c134826b172a2ad458a8c508457162c2c48a49045609841878a4716aa42d40e28a9b10ee29945c04877800a013c18982410bfa299a27ec04f211108ae27e822b16a913f62c2858b09fa16c600289b2845716c419e822a9047051c105460792d642c2187c30f0b0a162c30390bd15d9181e5308877000a16242c58607067a29fc4118a5906ca28e253fcb5517022cb454d89b314cb09bc5f0460794c221dc00285570aaa162c532835b057e181c5418b548c0f00142c5860715062e045d0908517c129965308877000a16c45aa8b81165a2a6c5f0826f069626ca530c8770aae15542c2858b060e0d641a085b1217a2d5243bc30f0b0a162c43b830706220c4c5308ab715da2bf45748b11041200e40ad86f7035205c43dcc7b910020bb2530c877060e155c2aa85890b160d041be82c306b921de1878a61157e2adc5668ac110ee299416182cf0faa2b2456f8ea310052986545803b14fe2d3457c8b2d152a298413282c91735298611287d51d7a3a8c1618a61177929fe00285850b162a1c5768a7f09fa26ca549c6f705d929fe138826f04c62c1453f8b2115e92a1e1af8a9304de21dc5568ac5150d21de59682c910ed2a4e01d82250faa3af475182c3059e0b2442e8b4917322f54596822715252a2e5a08af116f60b0c16782c916ee2e3c5b9885d0fe21f945968a8b10ee089a596c5850b1607140a0820c861f42fc1874b2580762a3a590c32d147d2c662c485850c961e0258ac5f7051201241204a3f850628fa586c41513a12b960468aa78f421f72541c99f06c2272a187cb6f01ea2a0c0a78b4d000a155c2aa85890b160c3c1a583410e8226cc1be8ae5158a0af48624a83957e00145a68123129925962f6896485270a7414d8a830526097a4b3c967154e09bc5c4496784e2259a584c2d10c361ad2580c29b00592b965a2826b16bd2b8e30d825e95b300e41804ac584c22d041318271168a28fc5af4abb88021d2c84c4ab187de02c2533cc1b0eb23052002d0bf000a299c2c4858b06820df45aa4aad955a0cb45aa4aad968a098c5a041bf837e0822555c03b01762a3e26f822c9507173412e802c94fb) (ReplayFast.packedGroup 6 0x88c116430f899a133c2ac855b061d195e2fa83ac8173195c05c516588220f341ca51638a6216ba3c7c4d70f1e1fb25aac503066645625a9cb5516a6145a2dac7f11d2a20142da51618b921942894d1290485457e30a9158a2bb19fc220515b8e82361a8acc29504be01cc28b515785562c528aac12519d541ae2f5822d09ae41ac3ed4211806e0844046515381fe1ebc3fa515180260a6c120514f849a001c14b48438346210c2b181faa29b0dec359811b20bd452e29685a69dff148c77f41678a6a059c016809907e945260a18f8583a207ca3b3c4a50ecd016605385350af20e6c3c184ad00b20fd40bc816701c63e12191c719064505c60ad8170a28f09941378ddc9c871b043638e429f5b11c47d64aa78d2a44c2108caa7042145162b9901d880211bc338901d0b2908f65f282b70479450e02491418bee090a89fd13f1c1e1afc703513f8d861b04718513d885e0ada608c317182144ee02e80310242023289cc1c5015944de23e8fc28cd70dcc0ea87510b1219aa1ebc4ef09ea0f5a89ac1d50ea239920bfc52b02fd44ce27b889aa26320ec667845a86af0d943a5876306ae3cda389ca7f0e2544be01c80d4a25b0c4c5d3511b80d209f40594fdd888e3f72870c71906493abe24a8eaea1a315ac24485949f1f21fc443883b1d9e16542cb853909d61152780c15f03052bf624790d090871cac3bc445b88b611642798f8e8ecf042c57e82010a9e154c231851303e5117623e90e110a6446c42141e183c6078427a84f70a8e152422e8f010ecd432623e911320fe214c864512b8ea21dc2894c01500220c0c2e5825ea24f0f3c1ca512589763dfa891c52f0efa16aa890c36509e1447e32186391db913c66678e8b09e143260f181e109de4322870c83b1d16438283fc7cf20fe447641f84eb08b5210e2ca85970a72210a7e1c56d0b293d9e1b28bcf88fa298e7b38853179d0e8e3868529074528f65318a3c95fb080457e48998a6622625f4c7271f85109e2138be889b7146c26d4b3782762cda446c57f11190a4e10d82929fb316047ec4fa188f23e8220dc46d08351f863f084e09f5f3ebc3bb510f8eb232f287cc3650d2a1d9280ac19321f13e562499007202a165a5e7c0f708fa443c2cb853d0a7213ac0f08f95179d210e2778842a23714f42ca484381ee210c22c51198e3e442288bc71f222b1acc8844fb381ee11f4887859506be214c3bc8e8b10761a3c7d951059e0a441280ac4ef09da405252fc36514bd444e23e8f6689e307840f1854909e14446247909aa21f11f42ca8f6710a5443633f84ab0885442e31c907d87760fca437c47d01ee147c43783b310a641f441d8884a2130dc47ea4a958d4e299a44dc89b10251d967458ccf0ec61d942a48a94a0430d9440988190afa333c767902109e12b7e3138adea20f0adc5f282b0a20b214c2ca51038bf21c4a671cce3025a34aa880c6b321d515163b284f30a8943fe3a58762a1fb0a8c0684ff78f7e1f0c74588571fed2e862018ba0a1f73b3c3e88ff7a09a14f479b4e618a42063c1b387191fee290c29e8e60a1f31c6473047038a523b522dec7030e0a16f287bc0f715f13d9e41d8e8b01ee078c0f084f51ecd43d60c781e2a1e714842c950f18c8218d42ed50ef880e03427f8c4cd1fe143b62498596a1d70434874c49b21cf100c23250e585ba26ca785c5871e15438e1d284e2921b100c48641198226046286fc68f0d9d3ece86f847d1f65438607b8fb321bf13d422d50dd85c2021465b50db880612547e950d986e21aaa868c083026d41f63e78e8b107e214c83e84569df3176c73d8ef8a19314f42c850c783ba3ecc29e883b10a63c3283fc7cf1d1620fc429907ea1870efc28b4fad8d2a3eb47aa4f8b81923e2a795c4a11e5513a676984e90a4e3aaa860c5fb1d8542fe6ad82631ad9014e0298188a1733af412650b5891a165a859c3b32136214c41d8fb4a1530da47394b4986ca282a0bbc177169142961b0836513f9422614c82d09f13064c1b081e280b314d40be805894c70d945314ca5994a1b42177c2ef1f11089e11b82b0834b09a41134077812e069403b5087843e08741aa4bc781ea2f1a7e3c10d1f8d42162a8877287ab0ecc23683d4a0f70b5c83bc06f04bd416e2fd85f91da141262418d8e9087210c3e981dc9d73154475c5029895a0e6c21f4a5380e2294a64fc56d193d4096032802c9693075c5a44fc99f9210fa808c4311f9d3e2e7c5802ca00b0dc47374fef8966054a7f2c3ff15993f6e2f2822c9f7b28ac7dcc2df138116d617685b504593ec62f7822c9f130da481b4f87942211b45114c4da0b603c21d0c419189a1d6a02cc3a11d12416c83980589edf11b47e54f6b8736149c0b3809707e93d7e21185649e83125c2d44f338a6216a22c9c56d0b253a9635383769d231acc1bb4e8f89721bca743cd87193209bc6ad4e6f85324192335c66b0ac9398e6818cbf024234ba72fc36904a60b625b7c0f708022dba72cc72b06da3f52729c5fb074d39363f287a69c5b094c1464e2b85660ac43378f3299833aac66083aa96df078c7ca8dbe8cd71d445b7835b081b19ac2064dd78d1e3f526dfc47308ad36de24284011fb528de2928a3699a714b41dc849d07e9059e1c58166998317ec15947b18f6204da654c81707010dde39583770ef1315e39583771fdd)))) (q (q (q (ReplayFast.packedGroup 6 0x2a0e29088f108fa16348f9859110ae1f0c43781911dfe239a437c0190056009c010883c840f060c29991e10a4223c423e858d07120064015838b004e00848f9859110ae1f0c41e81912376232c32783f900f206c20c1c8e5089e163447880190056009c010811d23e6060c103818510de2a0c463852108fa16348f9859110a60e2400c802b004e008407b907f22263464689868f06be23cc48084d70d2a347c69089050e5a3f52437c8c7031e21bc4734a8389562a0a227c8e523ce113a545c6271e4d113e802858d11e200640158027004247cc22791f7120a20f41b387190e96062c28f8a8aa1330b5c14c891e889f113c4635005889e231c84c900483070e2400c802b0a5215e4768818314fd426646982ef11ad29fe2bc8a7ea00b16348f988f1003200ac013802123ee16544298e8b107a395c0e588d318bb0dc43a88589071a13347378564889f113c8c94a8b91ce148454588b6889f113c3a88ff1200a234a227d1ff11e2174c2e686b5120a16343c081fd23e60064015802700421d2c8fb88b71202165429086952132214c71c8c5d2262113c0a2878d06d620f28ffc38922ba234a55fcabf117a23148c08852a18f1c7c3bd8f9a826f020409b507f831e03dc23e907f218d47f61438c14a05f07f40cb837b205d23d61c488931c520e4447a502d840240b28aec4b301d64572421c379108547ee0418081123147e647885d30b9a1adc34a86b5098638e28fbc47508f6239c8f48900993f072c64f51f590a62eca8f9c56d11f147c61008eeaa3df1a5444751ed91de42ac4574abfa13a165445f846b08f62a0c461482f832e2afa3e2c0190056009c010883d11e622bc47788e70322147477f808307221f1441783d4a3d712d454144af8a5e1dfc25751e989722a0a805d00b1b4d479e1a088d6816f1c7c3bd80b694930e2400c802b14922ad40c1c71103052d66294872316b147963ac8418a3c70d8c8224ff18b1607547f851438512450a8f0c7230b16068c5ac45558ab6155428b51df8aee169a5c7c67d171d20462fc85da8fef20443fb51dd9d361ebc06c800101f917862f083cf0fd9476e297877d0e8d223e1d98391111d4766142912c9543146c55084daa3af0acc36a8866a3ab048c6334829a25a1d1a22bc3b3072210041ea882908ad474e2c984ed1ee147461a689c8a39f1a5427951cd8402464a8e5c19121c14726101894ca1c3020c2918ca9995206c278bc2e306c6151478b500d86822722770c3911bf93a160cb81fd1dc1191e0c9864721c1315e3bd8c56977b0d8c7828f1688b711fc22d4b218e2228da2a2cccf10761a5423f854488b70d9422d482b832e04240f9445b8d2a116c07b81e083ef075427283730a2a44d40fb459b939e20ac76d859b201a2c8474289d113a625341718f55103b1df44ed459b90561adc76d86890a9e27443388dad0b362ef44a68d9908e220744e9482b90562762892c20122493bc62918ef08f9b03dc23c83b3031e1f3477f4ff38bfe3fca7eecec11fb9024628d839108da0ecc0484f9f808e3e7a8e3c0c11c8d449e01b9126a38b008401581a716b13fb638f85b31fda1dca20dc3910835470e6a782711ac947061378d4ea37f080c89251bd83223bfa3d8c0810f6146ee29091b983223c7a7a7c4891e9d1f4e19983350fa5458e10191629e5b420479688929dd33ba480c51b788622fd28a9c0bf089a454c14b51b58f360222746c517066a30ba3f4c6090c561fa474647ed80821fb28d9c067037602b28d8c15b152546be26b8d90a35b14443a351ab878e02ba3e9c2591fb90f5e1eb8efe8f9f0d943b2445b8fa6229c3e7883f01ee1a5422d51a98a5a12747fc8fd2a34f0d943b28f16a34b13b40d851a382122c428d0c20f0416065c42350359ee6145a78ec71f1e3940a68148bee988f1af43638c46a0531d645fb4ef58aea14943888ab520523bd278dcf1b03553ebe81a8fae8e071c443814b818c9e2e028a4c0f52291467e00d80f0826f0b7409b519d8e3e1df47cd519b831a45228cccf0f1da5465e0cb914986de211a081c71102fd02760cb81fd0206452404e51958532453a8c9c109166532a63e18ca8a3231ed440c50298bea1d1a7b5c0e90ac2154c2568783205201640af8f0101c63dac78740e98ac2154c256839f01d210fa8c7c53307f5304621890788df31804608835520ca0c3437c8ebb0e2546363008c10a10b1c7c8429122a24f178c893514f83aa1d441b9835a9a6b182c32c914e98f334d463c83cf1a65462e2f88682a31314bc2d7518786f6046c3bc855f0ac611a428981faa30b04541619042a3070d8c1c088132303333c578517f82d628da8bec19703e545ee6758121191545e674c80dca2ef097c0dd8446a2eb17a454746118436087416a43e98c22407c1f491738a520eb20e9c1d303e5209e021882707293f462ed8e7b0e160bd47e85171850229ba562c19703fe2b127aac69508fe1d2c530887f09e720ec6678f5509e61d7a77ec5211df93d062bb8f40a2df121c2ca4e6583aa1d4438f8e64a2db1c7c3be8f3aa0433e042ed4f8d892e439a3f7c7ef0e9a299a3e5c81320421f2c66784ed1f1945ae28f848d0da6221c76790b49fd73fac3bc51698f221fd233dc67b0bb53a262ba8e891805459e07280ed0059216e0d185bb83ea216c0fd45b38e3e1dda111c5b30b76) (ReplayFast.packedGroup 6 0xecc134878480ff01fc47c418380fe23e40c188f1075e0edc0ff88b7149214bc8f08901095e081a1dbc52f23c2060c47883b7120a22bc78b88de876f467447243af83060ebc482877d06f642121d7c8e50eba22bc29791e111e2174c2e68edf075e1adc35a82e3003200847aa83b71db602bc34a82e308fe0e246c98c9507a622f445f8363079e151479443d381063c5c49543b79e2e24b21d7c3af1d0624021d7c5770aea240445b8207a3d61f120c5c6711b51060e0c1919311c9060e03f820111f103e629791f080ff060c227807f01f223940c590c71209062e47788e503aa23c4237856b0802076c08f858d120a1c7c76c875118ba1a3c7f8892321663e3c2bd859509a6214c42a883b106e40e47da8419083e0edc05d803d01fa1eb441083970bc61b3448040f991ca060c227807f11de23c4237856b080203e4103871917721c6407c846f0ad6047c34a83af01f20f4c28f83b308de15ac2bf85910316214c42b854110762b0427c80f523350f4e74288c323d222fa1d7c7190afe14840c885910316393c429885710be150440587c31036212c192901907020ecc1db81a5006609a433242079dde237a07cceef06c60d7c2378109124e1a3c84c407f830623bc4728183089e01fc48083af0e3e23c410391090d1e047c338846f1f1e1b34200856b0b2a215441b84190bc6407401e885310763ed41da903901f21b3c85982df0c5a21ac37a80d4875f23c410385d30b9a1ad41d78935128a11bc2b5859510a6448478280f513f642a449243af91e2081c237856b0b2a214c87c890487270da45bb4207921e244c4788393040e446448b4207840e24521c9c3930ba6173448a88f112261a3c35a85890e3e2a0c2378389071642cc7c789110d9a14cc31191c5014e0fe21c9c5d30b9a2454478891308de15ac48783af07261a3c35a876f0b1229f454188b91e1a3e3c42986cf1076242416f903905322f1c48343939cb20e4a1d7c915121e23c41d78393840e245a03fc44f030623c400c802b004e00848f4891f00fe244c48789110a3e2ecc429883b199e2b0407a8393121642a44844393925e2bc448b407f91e2060c22791e91276247c41788e5125e01fc4828183089e47a449d8393127224ac2b59104872747a449d909b10a63c14437407f925e47a435b84f10a42063c03f83d30b2e214c1c9912087a7250c49e8bb30766214c745883b110a0e4e07a8e5e80ff063c03f8943127a24742b588ba80ff063c29083830d321a5c1b28a430b2e43ec7fb885310aa215c452912114be20dc4168b6b01ea03ec07c845308a214f40e68715118a246c48c88ab09ea06c403f8f6107260f4a462c1b1010e42a449048bb810e393a278c92f23d20d1c45f88c521360d9442984f101ea42a445d482fa3d220bc4978937125224e449e856b12621652494d0b3125124de8f48936923f47a449d88f10d1e247c49bc9132166244248fd1e9123e24e4347893b125324a4499d09b12631f3c429491fa3d224ec478868f23d242cc473482f926624c428f8f6f107647d2227c18311e2009c01088af089e0474417893f123e1a3c49b845d121d24de34788f108fa24dc38f877b1f320d7c864891320723edc89b49378d1e23c423e845d1226245c493c74b0ebd247e48f8927121e245c497c71f0ef644aa493c927179d24a64998f3d1285249e1b089271252315c49b49279e7a249c854892e923f11f468c891f121d24fe23e80f71226243c79e89170e961d7c347891f923e24223afc56b0802425c279875f10a613b42c8491f853200640158027004242a416b890b06be3efc4528ecf226d20be2c684c30042009c08e88f1115e11f42e985c50d06247c417871f0ea224fc69b8a63122a25042b58fb294c711f45418a6308ba0d7c6eb4a838ce2244a49fc47d01ee244c48a910905c61a3c7c78a60905f17142e986830b1a130c0108027023a23c423e882f0f023d5c69c80f71229247e2e285d30d0624cc487893501ee19c469b483d86de18a68d08b32889f060c22744f58c52178c2ef8418889f17142e9844f0d06163426188f1115e11f427a8d990eb2367c39d8d9c89eb13d42c6820e905f25043c091f9128513d62e285d3089e1a0c2c684c30ada162c47888af08fa0e2400c8027105e29f43c08e291c6e165407888531a16333c20b893e889f23c445788e50ada11f4863859510a620ec22788570f86333c1c4838b127e20f455f852109ea24bc0c88f4f1dfe06c448e893d00f2192c460c53307f113d623e856d0b2a10044298ccf10760e241c585cd00421d2c57884f3123e1a3c14c836f05ae0b4c07a825f158236fc325892b09ea14cc5c483f8907b431c478847d0b9a00840cb9149158240e4347836f11822bc448f883d125524fe4a18af1125923062e68021124e24f441ec299127e097c169444f8b1623c4457847d0b1a006401091e106d629f429980f5097e02bc1a2815923f6230456088be840f15ac55d41838306113c4574183889e16340c18207041623c454180f710792a0e010844f004e081c08e88f111ca2bb453e883d1a262a0c7b3892e9a330d945314d138b1a1c7c3a891f31f652a0e41e88f108fa0d84531483d918e081e478882f120a14dc8f0847d003200ac0138021107a1d2c2c691f30b2a3b2c4294183916e081c22788e503061634541820f194d)) (q (ReplayFast.packedGroup 6 0xa5a127c2cb165109168d888070fe60a4211ac1a9049d05d67518970811f01241429138811b023c5ba808d062205d4046808f16ea15742ad84cb163e0c1c189835d17ae1d645e882af10ee295c26b8bc482eb2eec046808f16ea05d40088237009208d44d98a9104ea09a41bf8bcd172e2f041968a6e82eb132c2688175030a0912127c1411795091658f855d0a9a02345dd808f16ea156c2ac84cb060e0c4c1ae8bd7047a2f1460d8ea9048a42841f38285179a2f242218e970d9619fc50442458996023c5ba8b1f0aba2b1c0468307177e156c1ae831317ae08f45e28c1b081e1bdc0ad803917762a4409680df0f4e2014176423d89ae28120bacac7011a023c5ba81a902ea2c7c01c830706262efc5eb815b02e21bdc3dc4175811a023c1888b74811b1344267855b0aba02340ba835c811b2eec046837f178102365dd808f16ea023418d8245065a2e5c11e8049152209a44e48231136908f65638bbb011e2dd411e862f050a2f34548812d00620ad2122c27b1522023c5ba824517a2013c18d8bbb0c5e0cb45e68b9704ea1b1c2ef892300be182485d824e811b0234563827b1522023c5ba804f0c5e2f34316892314b918be14391408c5b132c28284fb07f20fec2188c1a84f7023c5ba824517a2023c5ba84fd0eb22f5a046c08f16ea034c0468a9100920a1411e408d811a2e5c0478b7504f62eec06989c9136a441c13a801114de2f32029c4cb09a2014a046c031177604b40698bbb04d201e40478b750996141427d862d011a306c7548f5b227a0fea046cbcd0c122eec134805f178a0f3c04690b90f3518b60478b75099617dc31682870e7a30545e28a4112562f5a316c08f16ea086426784cd0996306c7548f5b1d7618f433c82b6856b2eec134805f011e2dd4265824f0fce1e8404683c7079e3aa45e2417586060c9c1ad408f811e18bc58f408f925e023c0ba82b502822d1a315c04b21810ad60ba803f124e2f342f2822d0fba209404782b5178a1c541e58bc9029a2d1a15ac08f125215742ac84cd09a2012c15a8b97043601a45a88f6c82eb00fc4938bcd0bca08b40ba8bc50c5a2e5c15ac927179a1824133808f00961f7c42787d51d7a24a411084cb1776435c57b82b5075a0f1c1f3862b0d962f2215ac5c70bf6247415a462d811e012c13f8069125a02b2315c5e504ce18243154175925200fc4938bcd0bca08b43ee88250fb61ef43ea8ebd011e088426b8715078e05d4130827f172e182486b8af70c5a3e8c02282b08c5b023c13f8927044218b45a34175816a06a40ba462f811e011c48d422b878e02d2047cbbb152200d413789390fae1fec1158bc90266023c5e986c305c9023e548822b179200d413789390fbe213c3ee87a1011e2f342f286cb07a218ac490860915ee0b345cb408f952208ac5e48133006a09bc49c87dd0f42132c307808f124a086c00b8b9700be02341e383cd0cae2f12047ca9104562f2401a826f12721f743d088250c5e24a411084cb0a0a13ec5e882b50fda2f142fa8051011e0eb45a281a901d6083c5a3422b952208ac49a893a84572a44115893b924e2f32115c26f006a24e43ee87a112422bdc3ef884f0faa3af42f28ad317a60b341158b96926b24a4110892312760ad2317ca91177624d431749318be21b8c328462f806a09bc49c87df109e153427d8bc90b4e24c413786cb07a218ba49ac93517b524ee26583c7079e2f142178e52927339242f685e517ae1cf45e649378c1e249249ac5a5168d248e265892292631d045e6492f97ae1cec5ed492d838a2d1a494c929177524ae26b8b1e925315742ad84cf09a2249c5e6827113660d141a5830306ba2942493c74117b5249626784cd0be23f9a491c3c7079e0f445e290111791248602e81270119023e26580510cae46dc1e38bc90266023a48fc559099615347e483a89237246c5a3491d808a133426880c12049246e26584d1037a061248cceab231a3b4248ac1e3135d243e20a8c269217123c2498a6c9213146c7844907a242214a478c8f10916121c4ba48f192e6124c53548c58a9e1182461c39113c11f1e1c087c70ec522fe1e38fde917b15dc85148bb879e0e5a3e5c3650f9522e628a8b5491571d4486c48a9807e41aa442c03b22e921be1b99134812315bc048482f8a4a3a223f6c5e722c91a1615586848f8b1c7c8ed478f8efa42123b4c13f18211c562f587ec8deb012488d4699955a01fa27ec04923b1103615784fc819f033c20643a38af20e8a34bc61114950c8e0c983228ccb147c85a462d838a0a322cac75317d115fe143912c89f3014443b843920ba3f7a27ac57921c513c67f08e1889c7138c2788dbd04d63732278c26704c637fa271cddf1baa09c46da44518bd61e3a227c46f13010f4e6cc84171b1d0ede84983b70d7a1b046d043b79b021ae46bf43af81fa1eac3d14383878e0f1218bc6b3230d081e1bd86b302363ebc8c387691fd5062e075867f0966457437690a102a1060e298820481ef3b4418b84e280ff060c46391e711be239403f916d120a0d840c98af1114a1f44103807f11e2174c2e685c503c603dc8f688af081e46fc101868312021ad434a818a840f2bc4453881b114a1f4445087c306c2064c03f88f1070600640158027004222dc4548a491e6e23cc0f186470702150c0e7851d01ee03ec7ec90190362) (ReplayFast.packedGroup 6 0x275426b8c248547312c13dc7591885090606c8261000202341208313155e09441558759155109462658e9713aa135c54e42418b7e0984000808d043a1334268824081b30984000808d043a133426880d904a216fc30a8b3104ea2a04120c04900d22c0412042518002023406c8261043a133c2668251150209d459883130bee2cec2ed86630eb22cd2128c21d01a6156426684d10a9a0124034802d05460a6c8a88e970bfa00bc2228a5481b3087426784cd0996093c58d827104de2cc454082bf0c2a42845738b2b0176048c2f7822d0fba3a6c06c802f0cc63c8a004c001011a0b1c004417584c609ea047c73b06310026000808d00120c740478175049e000404680bb02460c043d38e9504a20b045b888851759094610e893704a2177c30d8b7104e22ea2128c25105690c760048175049e0004046808f06021e9c74a90b1056b0b045b8408f85822bca004c001011a05d4127821d0cd2002413182250fba3a6c162837f011d002657783010f4e1f940048b87052309ac85b4009926e00245c58759172105d6000808d058a05d2147ce9b101105d6000808d043a19a40ba82c705820a3c1bf8b9e851f0dfc57f8c13011e09ac72690b682eb133c266860f0bee176a047cb2915b22bfa017cb35082e2caa004c4cf099a17ca000c0010012023c1478175005e034c18382b113b21b7c5c9402f801205d4017808f017a0c1c171912f06fe1e8c5bf8ea3059e405c57741758012023c05e803b02ea0a4418582e3167617b454742918076087c05e830b052224dc171912f0f4e3a54428822d0bda3152148c30b007609443ee8e9b017a0a42128cfdb045a17b4625417582ea0884000808f051e034c15889d90db21b7c62c4175807602f42f481750459093e01d803916350926265850509f60ad2000c009043e023c05e80d30ab2133c266854d04a22cbc098824f0cba24dc59886cb0492103c21f85fb0bb6181430d8b1d04d60b9485687fd0002434a124c009043e023c128824f126e2cbc14780d30996141427d824908262cac15ad0c11ca6012c1fd4249965e087c49b8b310d96092452d86d71679093e59780d30a9a0a3c2ac82b7049e2cd2128c0d30a9a0a3c12882b70ab2110c4e88009056a0c1c18e43378826243a18ec039017a132c18e8131082610548978b8b184e310c3d390a11d2a2aa41378224863b132c6198c35170a221420b812d1846428454f42b581a615341478251056e156422189d100120c1c18582b5186a0bae3ac8c3a856b00e405e8131082a44bc5c587a71d2a3f6a128c009043e023c05e828f126e094461983070072034c1588b851fb630fc3ee86d71d362764148c2e3225d0946004808f017a00e409880d50f4e3a54069837f04a20a4436589d90dae3f6c1838b928523087c49b8c13060e2e1c112826305962ea2128c28f04930c1c1584009811e002405e828f01a6133c2668b2704923014098912f1d361ffc128865d05220ac411c82190bb624dc30d8c07173a1b2c13582e48523233c60789370dae301c36589d884a3301406985590a9a302415b824f88862c32124c009164e023c1bf8bff007202f4069824f225e1e9c3d18ea304a2302405c824884a3208414786d904a20a44256840f085e300415a8c07224e2a5c0a68b4e856b183c1a5893085230a3c1488c07126e0864158868685231f9474a82911fb62df2148c65d099e133410c85fd0bb6186c5ce826b216e0922128c65d099e13344a688ad056208bc11c89370bb6252c603861b04d62e72127c12304930b3c57d417582ea1f520d2c6d92145023e124824f001202f41288c0b164e2e7455180390fe21fd43f28e9b034a44bc1808a97169e047c57d8065011d09461838249849e02f4147824916362e345c9837f15462dfc3fa82d51d3644bc59f811f026207bc15a820a8493034c147824f0012094415884cb06160924148826304e209bc5da8ba9151a42844ea84d717450a4605e90b10faa3a8c1484251817a302c5ce8b7d1546098c303424f801202f41bf82490072093c6058bff169e2a8c3fa8e9b225e0c040968afb152e0714174424f80720dfc123828f01a6093c60b8b65066e0c1c18582b1171a316c4e585ed063e1e2c4078b0b0fa207bc7c4899e849f00e41bf80bd15461fc43fa8e951d3644bc18082dd21620c1c5bf82c915dd092600480bd164e2ce4551830706161fc458d8b3b1d2a259202dc5ed045900be1838b1a801300bc2ae855b051e0b9c1ae824900122c741bf824e805f1574069855b051e0b9c1ae824904a22b9c091855901a202f40048b1d05222c5c3fa87af1d362ce432c8b3d005e016c07e915303b62cbc2d290bc805f086c26684d1005a00bc18042518aba156c14782e706ba09240048b1d06fe0b245944249851e034c4e682b1045e26e405e82910fea08fe16e82488013156c2ae828f05ce0d7406980bd05221fd474d8009225e273416e823f0561002605e82910fe220143f28009063a091c1478b2904a22ce40d28a81162e071416a82e983de1822128c0bd05221fc440287e500120c6c316811f025a048c5408ae7162e071474e400985d20bac00485b904a118b614887f50f5e156c2ae828f05ce0d741678ae700c203f40ed837d0ede2cf2304c1410409177e26784cd1fd116d60f78208856b16945c2427b84d62e1a111c2230b6a))) (q (q (ReplayFast.packedGroup 6 0x21462a8855f087d213e1a6824e8a8b11f438c83630a8a40cc34a88531146447487648258d4e0d3433dc24f14cd19d633a867a902311a403f422781da089a402c47b22611ffe33c829d056d1ff638f87788ff7038c79847ed8a26211a3efc43105751f6e08d82d689cb139428a8f9a8f1b1aa48d4462d8c92029c31640f781ee1f6a29fc2bb0562416c5f040f79d5603da279cfa70a7e1e321d0c6950e9615cc338840109e620d444a83a08fbb148c0438a8a8fb741cc48c8ba709d11ef62bb8f0a8f7714bc2d347b9809e45023d0c55306b91e7657182d08f371d34169446187160e34230807e8f270bcc76b44a787160e3403f84a71f511e2e35186350de11dce27f91ac8e9f15bc484474d8d5201fc431433b84de383a17dc2fb06751ca685f8d8687fb04541fe441d89060e4420e47138266049c67146ff8d5e1ca488446fd990a099c64346d98aee3cca36bc02321211a1e4b4867112c51a161aa86fd06b519ce38f87728caf1c7c12787728cab0bd437f463d8a5e16a2316c5351ea5182e1b1901a8c1314cc38f877b1e8d181e2518f7e8be70c345d345ef8bde04ac0998c728bdf322c0948d168bdb17941398e488bbf15e478545b98a52145a1e9c5791e950cbe197851686a70f4c676433780fe413c35a4327894a3de2190c74d0e9e3b1c82a431d84360874169430180223e72174c67f01d6110a0bad18d02e90b9682d8682856b021c7a642a390f21d6a128c1ff0641093e3a889de847b0dec10242338c320f12116c99d03fe270a0fac19703fe07d20bacebb0c021c4a06cc23305620acc34080f0811f068c08481fa805f00241a789b3011e47242cd894d215646fc4e889d90ce2120c5b386270da621fc8c0802e811f023c06c81ff133d036606c916d069a294206cc08f069e439400489cd1dbe460c51d408f869e439400483610702204c782802f939a45b44ed4009a01a272a000c22d005e00040468009047a023a004c25101b200bc1278175044a1f7c427800906fe305c60985e51d6509463a0822c847b133c2688353064e0c12116c0d9005e093c0ba8001011a08943ee8e9b06022c4c1bf82c3183d05d60178b93005e00245c6822d170e1b0406c80d3047a05d415d89c50dca19fc5c28249137a104c5c1424187ce3e0a0bac23d005e00245c6822d170e1b0412780d90002023406985050a0e05d4577833d057e1884120423d805e00245c6822d170e1b0412780d9000202344d9817515de0dfc59f8b7f06920afc174828c82eb048c0ba422d847a00be1a5802f01b20024000808d13660aac1168c43188e0942116c00901b200bc000808d13660aac1168251899627044e286eb0ef61dfc4e389c306fe14648228341136d08b63638b5a82eb0c0475f82e482e32cd462a84d7184d00be0698171063a0364004822d02ea00bc12882a3184e132c14389c109ae0c4c62a42a3882e1af46154251938a08bc4ec422d81a605c418e8175066e08b461186e7186108b6069831d066e105c61a86e718b105d6069854d02e2156418e844501b226f411789d082e3000404682ab0cc6036410e84cf099a291c4d940d98012000404685050a0e098406c817104d208b40ba82b50556188458a8ab315021cec1288aae82eb05c40ba8263047b1d045c9422d82e209a413180d30ab2132c2a6822d02ea2a245c590a1088a2e0c20b82bb13a108b60b8826b04d20024000808d060e0c4c151822d155208d63ac8aae845b034c18e8049162a08b43a08c58845b084c1168b3916562c9c59d860b0caa0e142f3823d0dee2182116c21d099a134401c875918b630b42f3823d10ea0a6c74d802d060201945874171845a03640698559099615342dc817118363aa418e844317520f9c13a8a8c82e303642dc8bad045a2c7401c80091762098406985590a9a2e8c22285e7082e08f4439887510421eec74d8399176a0c3418080df13a22e74579812d046e05c45468235168516e611680d90012000404685050a0e0ad43108bb70dc21a12116c0d9163a00e40048bb1000202342658b7104e209bc5d48a8d21422e8c2f7822d0fbe1e4c11e8bad0cc616e42078413174a1b8c8c545b996e22c7401c85ef045a1f7441283990e7a2ed211ec6bd0caa105c33940d9847a03640048001011a16e42df86150bd200e42ad85070bda0af43bc85f30a12098415f855d057a07ec26784d104e22c0c60983010bbe1e9c1498e95009608b42f78c248bdb17b419685f386fe2dfa2f6c271065a0dfc60945e98bd209c41378aa48bd32a2413a8b868b7308f42ae80d304c20024000808d0ab6141c28482bf057a1de40fd834104be01a42dc85df0483133c2688299048236ca2efc9cb13b60d9c4cf45b996fe09bc54c4241843a133c266829d10220aea11ec001011a090406c8261047a0c4c15a821d099e13342dc85db22a2177c557829d04a1177e26684d1009225ba2dcc54d01a615642658603047211144ea89d11852135c20a427b8eb2312a11ec2b5043a133c2668275062608f42ed85f7054508f601c80d3047a312c18382bf063a30345878c2d042e056c05d805d06020e143ce423d81a609ec18e84cb082a135c4ea82a1047910563ac8c26863b1564265854d18363aa41f28442856b087426784cd0cc617f42ed424181b20984000808d0996185412082750626312c15182ab1d2e) (ReplayFast.packedGroup 6 0x146429089948a770d9429d4b998cfe03ac2598b2a9537186c37847cb859e1bb229dc8130f963a2c667853d0a762a6a5cbc991131e3bb44c94a5f9a9237ec26b8e1294bb1c7c52e870b14bd0bc638582f096df095c1464af386f61acc08d8fae8a372dbc5798085131d0f567588e530de5021e04383d48837146c20d4b918946181c2978649038a31b23e4c02f130d0f5629187c907a92a265448c70971b099c65542a7854e1d1a5b7c1a901022bca374ceb11ca61ba227bc3b31b6e2dbc41f84f711463dc25c5c62719052c2658482d6970f0cf44e54b83a32204e23cec96f0f3a00b25bfd01f07c20f123fdc7fb08812df66458d7f04e6354a3abc757086929962c28a6487fb410c1fe4b778d2a264a5bac36506c6268a5b9c2e31299252e16f82e312952a9e084814e8adf11fc553433186d2362a197c331065d106e2b7841a96e3322c6bd83cf1afd2dae2c087191f2e2bc217bc12b02623192097c12f19bd05a617b816895cb119c23284ff0a9e16a22f6c03504e60f4457285ec96cb0aac74b4b0186662c025adc44f13052d66034853722ed22ee01b88ba9183230425e4b5589fe144484f4b278d6601fc10e8b2690e71c7c4394b4f82ca0bfa5a3c0b5179614cc02583f2848701241214b3d833a3e124b8c38b071a25c248fc3eb0096194448f908d07d11fde0248b3c8d371fdc34d4b43838a3fd259ed0af105121963fb88649673051c81d4b35818a0aa480144c7878e131a57dc0671ccd1316024892107de13140588afb17412cc629485331d512cbe2a88ecc9657154c7e646fb832e07ea214c4290df5222e2fb888a9023175c1c68885102123c624888f095ff02f457f45b9899616e2594c14b0aa2169a593c2c5064103de29280f6963f0e4447341c7838e06e428b4b1d8036004c05943d39d560f4c7544b1b8b1640d249bcf7303f503be02480ee81bf24dc27f822881b7036c00180de962b141c2ad8770961b07bc1064b0b9d4634d2577c6150e8a2bba558c069008a05245584811871620421d5c3c7075521b61e7886c957f02f455f80dc95f7019457d492187de24824beca6912f90a0e034828312f90936134824c9607071410744df806a137c2f64ad393a211bc4e949218dba25da436c0370bc624844368ad296030cd428b4ab1a36602c41ef83ed1d1925f60228149156125ce4b9890b8912242a227c44f12f9035e05d812501ad2bfe01e917907292bee0a180b092ef183c1448f3e92e725cc243897681af0f2c20985e301ad25ce4be848d12e52bde2fd8faa90bb21743d14af39296261404189ba95df1cd48ac4aed8176048406a44bf878e12fa42ecea310b9114637b845095d301145e54ae794160d8c4f74ad9890625ea43dcb9b021a1aa443d854f09fe3cba563c9a9134e0e444d64ac19fc6276255fcead15452aee1348db88f3b0a6c3ce82d6956703ac7f7436786ce4052063c4cb018d2ab61d88fac953339ec54c44f388ee148c38c84f2874311c41d044f38d2a0ecc27945bb833a07442dd48058d2a2012552ce291f9e342a54fc2e7206d19d633a843c953b0bbc4fd4a99a01e0d6a417cf9f105d1d7e237875e8c8f0d9c323445180821142204c46108111e0e07187829177178c45d48658d7e219245cc509117125061c589408bdb00d42f646558ea619520bec52b02f92a5e02891b68d4b1a8434e86a500fe176a1f4c5bf07d12a568438f8a95231dec78e4a8f843a4612546d00922f6049c8ea40c7818e3132545c4470f3529b61b78a6c9513048c63e4a83849e3a92540c37b064129f62ca8a5c94db046c35484a320bd1e0e2598ea082cf101c3c1839b095605e40b344f5880213d24a0c5c50bae2502386cedd0ef11aae1c5838d10210c8619086aa8cf71dec38f870d0e221c2473b867a94d7080c6244a659ed6296245ec77d0e3e14bc84f88bc8e1b14a4386863f0e8d249e03f858716b10ba625982e8909b0a6449344f588da21320bec17d09e9298e1aa903106b5297e5748a5d910a442252dc4a302363fe47ba43178e3e0c5a3f6c36f02361fb42314a598a5e39a4254839b09c21c2439b907d1495295e294871123312956392888494a31a945334a4b89960e8c2bc8e7b20411c863908ee71cf63e02520cf0b0eaa39ec77390c28fc315e43f04a3b8e2245fa415c1fd10552606265905b1d6d25c6231807e84a319c4128496f843608741684969895a442a4b2c4bb22c521d643a85a888af146c236845692c70b9c191494580fe414a4a1c10720a62d4411b90128e3b1c8438e8b8e92831d341c68fff00fd24fe28185150e8d24ee324853314b124e630c8e7e873b24a42208443073a3e4249bc4971ed124d611790129263046c873492f83aa0dbc738492d8236465a42dc37510b524ae0ea836f0b7524a634090cc924f41ec5cc49258aee125c7a5492386f607e4821807f07f907e61bd8317023614540fc491b86f60b5a48ccd5f1afe09b4645490f85661ee415b49098322408a456c24f15292216359807f1d8d21e676e8fc490df1c7c43748758aa607ca439c5330e8d042e08590e8906712c48ef4251890e1b3a0fac2510aa607d2314c36323950dce33f86ec811f0dcc31440778346023c084807701d2199a3eec7dd010e1f263e488328c8319f432086f28d17226434540118022467a431c71f213e2992430cb730985)) (q (ReplayFast.packedGroup 6 0x42ac07c84af1066261c4cf89d90efa063c4ed874b0d2a43e44e6876306ae204c3df88a30a8e073c41f89c908b2115407d84eb0766273c53289d503f23c9480c8785036100be24f89d70a5e18244e981e101be1a2401789d90d3e1a5440e402f8d121a3c24f89d70c12274c017898703c2037c892877f1ef6267c7108893187a15444ea8fc5139a14744ed874b06d2272c57c84531fb11a2624f89d703c21a243bf8e211c7227347bd85530aa2037c892899f22da0b141b489db06ba258c4e5468983c227643448ac1139238041a58b668c5b223c4ea4609893e275c3e4849f13ae037c0f084a50c1214bc34f877d13b627643b3899f0c5a1f34345866f107a1a3c3b2887f0d9e2d9c1a589c8907b100c19380de8d17127c4eb81e101be12943b3899f0c122764297869f0efa276c31687cd1dd6148c492813d1f1a1a2c74047cd8a46037c297869f0efa276c4e88689158227243e689d516420d040b581af13951f361e384d30722389c7c18cd106963ff234fc8330d122b0471b4609893e275c06f87670f99078624f89d701be273430481e113a61a7c4ec87cda37e1dfc43d469f83c2274c24f89d7139a45b44ed8609133e11ac06f862d0906274485589870a46037c24f89d72156261c0f089d3139a45b44ed8609133e3d74875868b87621a3c1ab85431fb20022316c0df139e21245b3844ba34e1a3c5d741e1893e275c4e6916d13b61d2c304899f01be234c467862d13b211c423b90f90d2a27444e788130ec6299485588a513aa261c3e884c90a3a07842258fd9170e2d9c1c0462d88d6037c3bf84af13a211b44e786490de22e8434f868a8c13473406f449f939a127c30489db0c5a274c56987cd0a3214844ea8bd1130d1f3623a89cf0e96037c46988cf208a164c4e58853199e1d8c22680772242267a316c60913b6127c3e6862d208a0022316c0df0a42147c4c3862d139d1f3606f89d9090e12344e88eed139d182624f871f0c1244544e946098ea2234c467847508f6273c4ec8a670c121a8434e8ec513911ba606f847b090e12344e989d11df6273a24fc6e90a42165c42f881b093e276c1c089c9139a166e1a58b671e7a276224fc9c9093e0d344c3449f83f20cc6290904483f30d044e540df81be275c2cd894d03f2267c19889db093e1c8c4e58f0510a643448888fc313a2273c249890d13b1127e19889db01be275c0fc899f093e272c73086e9a3a2261a24fc6e9139e14cc2cd83b9139a07e406f820b0662276c4cf836506360da46c68b530f02066c35486491e26127c5c38b47231d1ba64e681f901be082c19889db133e0d944a689d70a3e123c88890451266214c4e5868f22420da407a8e5f21ca35e2198c59b0e3e44544e641f98b36046c06f883d1399037e2cd80df133e0cc44ed914d03f216945794331939a1d2c06f899f0b3629b485389d913962dcc79a40df81be207406f877f13b22dcc0ed859b06ca1d2c4e6852f005e081479a8f4113961a24560833081bf25342cd87cd0d52128c06f91a9112627444e789d5090a0e443748e288f9b25344ec8b730f9a122c24889d11cd2273a3e6c59b0f9a125c70347cd8d122b045b1459b929a2f5c4cf89d317a600bc4c382050f9a166a5ebcbd713b61d2c4a689c90682272c79a834b21c92f5e5e9919d13992f4e4e9894d13ae11f45eb89db1f86214c6678af1139a274c4a689d717a6267c4e581a3068e24aa5ebc94d13a6275c5e9899f011e27325e9c45d1ece2f3c34789db06c2272c72c89cc97a3274c467847d08ea2b4c4a68059139d2e1e5c389c895132a245434bcd99b209946f14ba3a27e385c72086cb1c711aee56c8dff1c121aec7054ad995b21b1435f8e1095b32e8c7004a87950e1b0c3648e3c95131b043658e3294e337e46a384d71c19260e0a6814112e241424bac90b05ad25ce290851f131d0dce2598372873b03ac2bc839c92d328242438a008b2b1c242ca4945873625a2485c10d128919d62ec867491e323c44b9897515b2260a478c90b11e229c42428a768f1305bc0b687888547398c5448127025a339a08bc6710546045a54cc38b07120fca17ece7b019200b41ac82fd15312f2e3a880c906b52f2629080811e9239425e2c025002e086410e842101e219fc1594bb78ac2154c21f82af08792df65be8bb7190a09d46ab4943821a01fc4a144e9862213a25e0cd3b04d6350255dcbc51782451c55d4bc79bea33240968d06978b2f04651826319552f0665f91471b8d1f7e21787de977f28843388a32977700741814bb984d6321a5dbcb7d04e209bc6484bb388f6124c4ab4bb1a0d23b5c8334ba9992e1d64649486f8a42063c7a4904c8ceb01fc08686749023197435a439d873613844b484ad0e120e7233ac5c51021023e437808e82cf12ac2bc839b09c2059c3848674974f1d044334ba58b1e12343138ca497471ae470145df8996177a5d0c6491d1d1c3612b82c10e192bbe23891ce956309fc558428185022bba0b3c38d02cd2d0e4b8906091e3047c47840f78aea03da57bc14716852bb60188aec90db09d443649698a6625a2077c27d01dd2ba609d8ae89173143c45c4a5988722bda4a0c5d9128129062c38a408e43141c39047dd8b0a296234bc5230fb905f6355869682cf05f40b3407786ea01da5cfc0bb23b9045608d807f02290a963aa82a4973b) (ReplayFast.packedGroup 6 0x23fc47d8bbd0c8e00bc782826914561efc51d81aa8ebb0d344f542ef80120bbc504402f831e1d2c28e8f050c8e3cd401787bf0eb903ae07580088ebb09a40d8473985de0022396c3632081023e3968a33135e40bc3be808f14111cb639689af1dbe28220e9c1d300591cb63ae89af03fe1e021cecebd1615006600c839c85fb006417e411980320462390c01922cd044600c81108e3b00643f041678032059a386c0190e190ff600c83fc8e3700643ce471780322992374c0190ee91b4600c8b1a8d9f006449b46ab803221e2352c019150119ee00c867a8d3f006438e4699803224a2345c0190fb91a2600c8a568ceb006439046678032292a316c019148101de00c80768c1b0064773432180320c82304c019171d176e00c8fec8bb3006476445d780323daa04ec0190139174e00c8f728b9b006454745c580322a422cdc0191155161e00c87ee8a3300647e84501803243c2275c019223d139e00c8ef8899b00645a844a78032224224fc019148d032600c80c889330064280449780323b1224ac0191e1d11f600c8cac88c300647834459803239ea229c0190ccd113e00c8e7c884300642ed402d803200b21dac01917950e360ca8516871700643fd4389878e1942066c0190a1e142403680c9019a00b21a9c0190a2e2c6c0f58e7886632f8c7a18b22864b0afc0a7431f864a0c7c198847308fa29da198cb5b064b25fc192847b08fe25ea192c97f12f2124c539431f94f6113c2448a74857303c40f042b788420022159c2b3001108ee0b68f88826b1544823407f80320874800402ba13e2212013c34113f50086290818f06c23fdc0d84019804201fc013849b0bb20064015890b12e1009e09a802704761e042e285d30d0623e48f9802100fe24044778905090e19c47ab874b1c2a128416f88e71196147c305834511bd08ee33a8020840f32e41e78dfa826b1a640104027894e008601088f9115e009c18f807f095e128c3bf88e711de121447a4021804e081c1928021057225044584021864a163415b80190042009c18f80af040e0ae409a8941041a30644884135840e148419285930572217c3db8027063e0adc4a0807f071a0e2c61080f50b1a006401080af071208344888083091e08ec77b8135191a244c372841719250c96192856d004e0c7c103893d116a020c4a0886f122d0c962c682b700320084013831f015e081c03f85d70bb217143bd8a510d4a1d4435585b3161a22cc60c88e6863f01fc1c4893a857314841b290fb148622943b1868f08c21aac23580f5120e165a103c2b7116d009e15b8027116d06b61e58cc6804f0adc1c480190056009c01088af035a05ac18f88f3040e14bc299820f015e239c0418c19191a1ce426b8c96840f22bc0d6816b12020c7c46b802b0042006401388f30a3a0adc10388f9041e0ae442b87c3064a231c0c78f1f0696232a192c0190bb2478446f816f12462412103c325115e06b40b5831f0056008400c802711e6081c15b833106a608141da88e486a723bc48083890ba617143418671235e36aa192c8af035a05ac480831f0056008400c802711e6081c15b807f0712174c2e28325066203c44778683091619c447283b5040a0d4c6c8849d163d0ed68f0919d11be460c4824331856e01fc00c802b0bb20e2c7a08e81022a0812192c8af1202008400c8207056e01fc1c488f9041e0ae4249885f10b21edc44188e5064a0cc434786d10c463abc05788e70e763062198c07f0d56436c07a8afd11cd0c9615b820f120201fc2e985c511de1a0c3388dad0f021cb488a431f871214a4273871111ad06b615b807f0712006401585cd0b8a00840d680ad1202232c04081ab0f86215c15c8a4919a60614473865117150ae647c91f30a42124c2c841ad856e01fc2c38019099a0e2c01082b900f202bc299864f153211ac24e88f923e614842c888570f8606b40c681910a2e1c8c46f42b9856e01fc1c480190056009c01089010572083c1028a490a5e334c8f0818511e6239c46f8083092206446408aa1092e23ba15cc2b700fe0e2400c802b004e008415c8a490a5e3d04669818511e623bc69f88e68573240415b807f07120e2c47c91f30a42401c42b87c32032237c18f88e70a660ae41fa431f803200ac0418ef118fe06344938184857312545c042b7869a235a14cc2990011093615b8008847701fc24c86a908c1081e45782e3120107e621991de83c30ae400441af8426085c18f416d80ba05b401984c903221e243c887ad0fce017440580ff035e212c19283b5049906be40487e70e2e1c6c176824d063d05be1b18330822f14642b4811681bf0d943a580de81f739d486d80f50d1e258487a40df8d2a0ecc3b183571146151c41f845480c72e9c55d402f8e961474264864716d606bc7728af900c618340b6816f039e30e486b4009805e037c4cf83610011037e8e88987005e0d7c06f88d3119e03ec4e583630322276c4e68751021247340ea8feb108e39744eb82070d1e1a9c0d0852113a6276437485971f1e215c3e181b100f20d6c54a82c113920d2c52e859b136608ec64d86d081f7037c77789cc805f18244e9849f13ae037c01784b7097612c44e789d913a203ec4ed877d0e3e27344e4912b1dea1a3c31640fb87421a54316402f893e275c297860913a6078406f811f11a6234446688cf005e))))) (q (q (q (ReplayFast.packedGroup 6 0x18343a38701092e1d6c44a87cf13410a9e2a985510b620a6423e860d054e1e8220dc4570246106a2a0c0f510310d9e2c085430a820d9a2c0c5811de520b6772854316d51e862a887a090570bdc12648198946203635484648a37047c28d47e78c2a2a6a33dcbad0eb22ed213dc55b0ab209ec33d47138aea3dea2f7c06500fd138627085ef19ba04c468b45ef82564552092c5ef1afa346c0938c8e80ef01dc00587130249060e2d381830b5904960928c748fb72624101894e85ef128c35487db0efe1192097c07702b2049417b8c7480ef01dc09747db8236043414c8607040a1e261a689de85f7032c10e807f094e0bea3c1cc871916098c642446588ce119427f8ff88ecb0304037802c8e5b03241ae471385ee1c4c005467b988a310c2b2466797d62fb42b242f78e260bda1e9c94507a6175c3334631934e26a456383d508db11b4714460b8bea247a059c3c70165177e6fe83cb1c0d122650d8959091211cc53c401b803601d43684129825a0352092c12b024a31a203bc12900ed04be6718133025d0e6601e917907310e761ce87d48b8b0cb41a845918c1e1854169458f8d521f6a270cd7d19da048c68d447b8cfa2a2c3044405890e11ec50c43d38e1213821d7c72b1cb2176453e42258cf617120c4c4cb0af2177c2b28fe513c9042e3e489dc81d339544f34035806a089203bc71319c6048467d40619c2638143628e0c8013002408183d3205a0184347810b080a15b403b84ad0f06163c4298ccf01d21a54505810906de1e22074ca2915e227d47778a0280ef002408183d3205a0184347810b080a15b4084840f00ee18c43c18d390a3e163c075885702a2381c89f882d05be0a2440c89be80ef002408183d3205a0184347810b080a15b40848219081e0f1c03b80e9031211ec34a89fd133603ac0c88b8902a1062651489f502de2e5a074c109043207f44158059113a2cf4074809d86220622030c10907a640b4030874b013a0ebc3b188a710360f4c8168109075e00240818f2513d208bc4e143af86c61cb4503409d8012040c07580610e96042410c840f013a11ac246847b0eca054c0fe8b9721e6214c6678af10ec60d7c5a18a0306d627d204ec21907a6002408180610c1615b43a58109023e076c20780eb0fce02745538fc310a6333c3b1837f197e41c4697805d01760ebc06d409d813a05344b991932346164457389668fcf047c0ed8e391a72342c703815102a62e7c4bb81fd0fce2034718460b8ada1d2c08484ad00ee03ac703815105be02a40538985136e1484305406187a600240818109023e076c20780eb11221ffc030489185be271c11789ec9033042408f81db1c0e342c0a88153173e01e40fe87e71e4e203637a82911bc104062b6858f21e6263c2c98019173901866818e171a5e036c05d87a30f56040407e844900c21ad430d8ddc901718343a3478593c2189c4da4783942e1a54507472d86d627e235dc631144a11dc5094631891a11ec507440594621a5451243d3801203e43c0418b92e6165a071c5d303e5025635d8a890d8e2a1a004c2190b1612cc084867f101622ac44880eb0eca180c0a8818b01c6260c04a80a90512174c26883d31d5200242bc863104660e2a0c5c109096603ac0a8889103fa202c30187650432162c0c58b1d1d5202cc2e9857900d60ba4202838b8c1a16e20c5c67f01d6093414d8109096603ac405839b031619fc12687651156086416286ce81c712cc10c801b0046038c3c1838b02a215e43964765809e01240a8472d81523aa2323c62108410dce18883071ec506ae450880d0e59040e17789fb14661c64081895d035627ac3238efd0ee906ae1b18365141227ec77789ae820706ac4fd81031466163408f837306ca28244d7875d9e2a329a1b9c373102620646678ecf23a50dce1c082dd0f0906ae4f58a33020605bc3ba4103946628bc3ae85750e960bbc4fd836315e227ac45088a5114e040c59087c30fa2206c504899902d606ac1c087650322049c48a42ef85de27aa004c3730011006600c80089167443400442fd85fa0022458cbb7001122be5e280088e431c8400442e985d200223efc7df001122ae5cc80088e371c6c004489195660022426c84d0011223e844800890f324d4004469f8d3e002234cc699001121be497800890bf250c004484b921e0022320c641001120f68ca80088fff1ffc0044227844e002206cc0d90011062e0c58008903b475c00446098c120022405d15d00111fee71580088fdf441c00447e1a07e00223eed06300111f3680980088f9342a400447b79cde00223d6d03700111e76660800882fb05f400444cd899a002218ac31500110a4e14980088f1339cc00446798cf20022157c2af001108c61188008846f08dc00442a985520022156c2ad001103b6076800885570aac004429d853a0022150c2a100110a6e14d800881cb0394004422f845e002233bc677001119fe33f800885770aec00446818d02002233ec67d001108e611c800885630ac400440e181c20022073c0e700110a7e14f80088ebb23fc47d8a2b14661d2c3ae899913d6282439c89fb005e26bc3b2c76500111e164e2833d13d51dd61a689988ecb0d044fd8ccb03222284406836f153e1cb229fc53f0011191e517875d13d628cc4ae89991412191c8e689ae8c8f0d2c4e28009153a) (q (ReplayFast.packedGroup 6 0x42e25b816713d627b407c89a1109226d416f844a81bf037c4f189ed15e2229c40d88a311061c6406c874b13d2059c4f580f913420d9457c8f2501ea26d4085894f08b60b8c5308c5113c9042e32784b7109202a44f28aad231d037e06c89ed0e9627a40b389eb01f2268446a8edb1dca2be44ef81cb01ea1a2c73a89e713ca00bc22d87da81b327b43a589e90b0a059c4f580f913420d9446a80df129e116c4f289df021615dc201816f13ba3c147728af91026072c07a8f251f1a06c414c89b50d621ab407280ed01b2139a0b7c0df01f227a4297816713d627b44d0894f08b627940858f41068e0812085c0df129e059c4f589e10922278c0b789dd13c2253c0858367868e26220b7c57302ce27ac33889ed0e9627a407c89a11e0a3b9441a88950a8e10643ad8241071e1c0455a89e68217059c4f582e301f226844f68365031e438206fc9e113d2059c4f580f9134227b408f80df0d1e1a544f2810d094a119c57283b10fb6148c1b3810b13bd037e4f089ed0e9627a40b389eb01f226841b287631146220c06f89892156278c33884830d9a0d3c3c240df93da1d2c07c89a106ca1d8c45287d11146220c45087c3113e20dc4f4816713d623540c7835721ea072c29e854713be03d40b789e301d606c44f2847701bd06c62bb852f1d02249428985050d0218b20b7c5230ce2120c3668419079e06c20b3c9df13da059c4f4821705e2278425789e3090a03e44d0877f06ca13dc4f282f70946224c4f388c307a9059e4f680f902de26244d0836506ea214c0b3856f01ea164c8e984ef1ef9059e72a89e70d1e1aa435189e50ada1d2c84e875f13c2059c4f1456f86ea214c0b7898901f239544f389a111aa164c7e1851f13c23c4c4f28f6708de253c02c89e286eb03e44d08f0522421f3c4ee80f50d1e1f220b7c0f913420d940d4816f13d2290c87d8e61114a27743b1868f21e6214c89081f581ea1f220b7c0f90efe3cb405a40f983ea27a407c816f131204248cb89de83eb15bc07cc94f13be18fc4f680f913d607d44ee81d506de21bc14c87490b1e392c3428ccb13ca005482188a51d9e44dc4f482f1095e07fc60180b481f303e44f48375131205be0fa89dd0c7e05bc4f6462981d6054207cc62903ea27743208675129e1d9c07c89e508e2278a33ac2e30ce91906297846b2312477c10089e30916253a314c64113ca1d9c4a782e306ea07d44ee86290ceb1df48c189ec8c530b8c4c489dd1c0e12744f08629239627b41af86568c8307d44ee856f129e3c5c4f6863f849e18c643789de8adf47344ef437593be07d44ee91971d0a0dbc49687a901ea253c4f289e90a8a39944f641f583ea27ac31889ed13be0dd44a782e3068e26241b580f5214e0d144f289b508fe15bc3d846319e22277a1baceef13bd07d60fa8a8313d907d61ba863113d20bc4257877f042e27840fa811f131202d4417808319920dfc65f4631834616341a3892b13bd16c62b5916e8b033c6c1c04549831e0d941c087d91026205c2a48ccf0f8646943b0447d896e029c8b1874107ed0d9e0c98366844b14a4112416788fa059a236c34708d9159e08390568a8704f48e3404380863ec2286c21b0ec9131613f8af688fb0d3446a447385121312236c27f16b111262868674883711dc34b4241872220d442291e50e9d02d617882170efe12bc2248241132202d4236841a816b02d4236c34b1311090617882170efe12bc2368473016a0d1423e8083090a18a465f8e0713ee090477040b5823e146c05a447d842e047c3bf834513e2361c1b182051bea0dbc4ff4473842e0bc4224846d08360d141a5847288370b744dd89bf0a36106c4e04473842e11b4224847d010611cc4fa841b13ed11f617889e088e706441b182171dfe1efc6678fbe88db085c178877f095e11b416e89bd0696278a236ca0d0106047c31489f3068a02d605a8cbe8893085c08f877f0c0e0e1c10243d5954a38a40698e5307a90e1e251811b10190bc610b811f0efe3c0c8158551070e112410282f110de280a224c38717220d344f243d5983607821c3c77f20563c0c2a984b5042e12bc1c381ff0e96112408f88af07aa11b42398a0088db11243c5864108fa0f5423989f321ee26a21eac11f1c0e071466b904b024e00448658d38870f1dfc78185512056085c08f820510de12bc3bf8217096a277c50084730696381c16e89b885e31dfc3c64217842e0e1c25a895505e2251c29184a312ae0ecc1ea895909922dac22b43d5842e0bc44a38387096a255425189570efe3cb41ea845792a20d044a743d58a460ecc1b18b6b183a0dbc4a94387842e3dec2a8838710de254a1c3c2171efe0814178c217054f0d344a742178a5e1dfc25791250976259479788930aa2154c43d82a7042e18cc8364217842e18fc33e86f2842f11b41b2874b05e21bbc3478763114620fc1c385430b62085a1c3ca1b144628447c38fca85e311b422b8217132a286c5118a111f0e148c1d98c3d13ce3f6430482f113ed085e23683d50a8611f42b38217005e0e1a236c63113550e1e4c9846d131d085e4f8846d13e900be28e882d06460e1c10b802e8acf26444d488e911da00bc4f94543940628041ea89ff08db0e4423644578b622382153c77f0a5e449425d89651e5e159c3c5864917421bc433788990d1e197415388e10e96) (ReplayFast.packedGroup 6 0x191432b82b3058a1aaa079c7c501ba02e43be871f0a5e1624079817106960a1c31d8645068a176c3558235093e45b4267872505fe097400e83c5058a08a410a42358cd21974159421590c60aca0b8c0f30f8a05c4427821482e303cc3e2821501e61f1406e80b90efa14bc2a885632246169c0b88551047a448a10ac0b90efa19cc06f87871116078e16282b282e316cc3c3888b05760acc16380c50d66130407686cf040903ce05c87c50c8618e406e877d0bb61aac162864f0a5e39a443182b3049a03be077830714a903768b688e0817322b405c877d0e3e12ec75c8f7a817302dc3be852f01ba02e453340dd8d421a7407980dd0dba3dfc095c34d0409037625780dd0f8903ce35086d50f8a22bc385860881df30dc3dc87c481bb0c4c24b8025002e087415c40b98aa20d34797409d80ca00b2046c947069a0162029c34d0031010600c8313060e01042658c1b043215742ad85590a9a014c33f84ab11660ba481482a906ba02743ac8c3b12a604cc0958235123a2c3a029c04100320c4c18386030996306c10c855d0ab61344029887708620aa4075872106ba40a4046809d986a254c099812b15522474583408d85d61b24081895d02662954534823480a700641178313060e027426580411836103c1cc875900a62c8c5f78acb17ba00e45b2808d017a037414791b080a70064189809d07321d64020822f060e132c60d8219099e000455c8adb159e10bc5b28699011a46c440387f310062b74307861b15ae2b0c029826b1389027602080570996134404e405380021b2c56a404180320c4400c831306ee05c4020827b02962da2020c17106ee03cc5fb8019055e315411c822f185a0e1459d8041009e014c10c850509f603bc1fc83f5155e0dd4183808d0aba156c268835d181a056c05c8b0f0a1a2ed4134868705c6291205cc215017e02e402e916881df05c4616837701e602345fb82af18aa179c59d8041078e086448e8b0f01721fc44108397072a104461d83ef18960d9c07781c503c505c61bb8171055e1d645f7417186ee05c4157841484f70864268850509f610741fa41718bd60ddc157827b0eb205c2079c05301e509ee1bb801900a60f1c10c85590996134415782a9045e08e420b891d083a25641ea8fa5088a0fbc13d834d01dd09ee04685050a0e09ec310830e84f71adc36f827b162511162ad8559099e132c282854d09f60fcc280866d0db6169c2448c3e883b025c26644178996141427d83f907ea0dd47de43d585ba0b8c526439995c200045fb437780320e641bb84cb140a15742ad830705560d721ccc01900a6132c1cc8a1b07aa2b6c0008bee87ab0f5420b875918590f563ac8ae0873300641bbc3d506ee0e6400c43d595c20e66000833086ef2ae426b8ad086eb1b7431a830e86cf30b462a85e718aa1b1c587827b8aba153433d827b04d61fa2029c36700a615642a68377088a132c267836722060f54155808d081e2af45ab8b69162e02f41cc43678ab215341bb84450432133c34c8367095212ac25683c70a0a13ec1a6863906ea0fe21eac367095a12a4105855b0c620d3410743778432134428284fb009e1c841bb809907f20d343174377855e0d9c25484ab095a0f1c28284fb041e0dd45b083f90eb22da439b8b6c86eb083c5ab840f0432132c268804908e606145ae8b170bc601041ca881f1d460dd41578b35123a2d8404680b915d50dd65ab840f0ab215342228abd05562bfc04643678ab2153421e82af087d09f613e82d486af2ddc4cd432b865228d217cc319003109763a2851706562d3a128c25d0c4106260c48bb303eb11fc51241e396ae2c5c26b8b68836311ac18f8e6d11e106265d9895a82df1b8c15d416788de3d42085c5211dd243ca080c56d121103e626d8839083900664ef801913d245b402c40198032253c02c80f91342277c08089dd06c22f3c88b89e48203093c3958377222a1a3c22e89e48033016400c88ad13d5006602c801913d203668b689de803301642c480d9020200644f189df10a63a2c0758059049e03e44d088d50d5e0a641b887e106aa0d6c34c81cb05f2395c4ee401993be01642c480d902022164441868f090e00644f3856910aa20dc128805911aa0b7c4da86b305320dc44f2856708020ed411887fa803301642c480d902022164441868f049e2354294801913c609444ef82df136a176414c8371069e41945d8401980b2162406c80f90202214c41d8e8b0d1e093c4d088d5074600644f081890396395c4ee83af13bd006646a80188203235472a86650b62279c4f089e30bae251438e40d981b2277a07dc24f01bf1df47e240d9a232016607c89a113da059c4f580d900b2278424686651266214c34789df1e0a44840fa89dc80b303e406c816713d627b44d08059129e3d9c4f289df0772037c4298f0522421f3c4ee80f50d1e11a41b4855f0ac203a614c835a81bf0d947ca405981b2037c42980e902ce27ac06c80df10a616c44f188d500b2040206fc0f902ce27ac4f689a1224243e43e780f51e56279206cc0df13ba0d9c06c89e902ce27ac4f680f91342042c22d89e5093a0b8c08f874b06ca06a407d820513c6122c6be410b81be277406c89ed0e9627a40b389eb01f226841b2894f06ce063c08589e50d2a277c3b18357114a072c1b482990fa20a940f180f51611))) (q (q (ReplayFast.packedGroup 6 0x620c5c9ff045a062c3bf908100a602d20c5c18b064608044aa874b00320d044f88f3505ba0d0e1a5802e864727fc4d380530316081408f8217142a11744f88bbd05be00bc1a589e0831727fc509818b13e21c641b1832306863bf44c74343845a2854509892d1d0a465c507895501ea1512191c18b13e20d8c4ff822d142a284c4d382090a763c941a7802e831727fc1168a151426062c4d38209068600bc16f8414831708b4853818a84830b7c017422d942609043bd8a17045a2782178c34113c1090600c8a4f1426285c116c34d068225cc8f189f083572bc40c881aa8317068c5078a151426062c429822d142e0de44ff81d510fa211a0c5ca1307ea0d1c0c5422d900a03d41b589fe805f26e4116802f1386148412089c70b26214c6678af108ce26da120c469137200bc4e189b705e22674120898506c21d441b88299193e0d6a178c241005e26e40ea885b03ee03cc1a84241869a26d20c9c1930a4228e207bc5250aea0cdc29f402f937211a4017802b138e1d2c4db8af10326228c452883f0fa203dc1a2877f05e226ec7d08af90a8226fa07bc02b01ed08b60298984805f00ac4e3899d01f226dc57888a111461f0c41f822d08b61d9c017422d933a271c2c684af068a0bc44de89bb237a26141168ac50c0e03d427a89be81f30d0400c40f7938e116c0178767133a043407b8e6b0abe15844dc801905320d7439c82e7064626da07bc45b005e090408684a5137203dc5d58203080103de22d80e701a627140178241137a26ec2418671021a12942c282990f3a03dc3ee80f9138215d42928c03156a29ac4c087111e0103e624186710722136407c8d331bd6372c38287f881ef26ec4de80f7081a3eec4e04401853205443f087cd0dea17f485182d484830434252857721563bb40758fd708063a4c314402f88b6271c3a589c5119226fc12084b10aee42ac31e8985040226744dc80190e7226dc279802f13761c5c4e04241938a26fc22d89c70e9626f42b98671074211c42008aef137227043df8835112a473412084190eb626744dd838f09aa135c23e8f211309116e22d84699372119e39c89b488bb1ce400c445b938e26dc5788363114e206c4e2894b0701113602280490575112e39d82f887870d2c45642518786094213fd07504fe0b52222c67f083a0aca001c5e51d6621a44358ea30fae2a8c0018f64884b0ca45dd825e883b0a644ef4417855a2cdc16a441586ca14ec1c044118cde0aea181c19b032a0c0a204c1991d810fd635d8a15144e11d451743d588d223021e2c5c122c101860308e2f0d8e38d21ccc1d506de0d6a1cbc19500590dde158843305650dd612e89ee86db4284381909486cf0a041a9c341065a0ca43d689de868b085c4e3421580560852057c045015e19347a243378b4e052c2d5431f86e2421c2cd4189928e083c527877b12ba256c52781f712920c7c4a88e590d1e0db429087511d22255c0c4859710a63a2c41d888d05322fc43d6431f831e14841b0857d07021dec4ae8233129509ee41e89528253141c13d4031817a00c4094431b886a430204ec04501820272180c8650fc5090e142824285ff1b246c342eb85d6390471f86bd1c1d00261048009041d0bae7218e150d721b1c70b42e98b8e1754341817085a332a48998380835b06b46628e1b079e387a0d6c1ad19860f4470e41ad879a06b215cc2671bb10a3e16084e284f71414267864684db282c38c831b15ce006477e834d131909763c48a09131a06445e4823d937208ce1a58018845317d43ca40898062022210ac21712bd08362e68b3c82eb130c0ba41f9803a13440ae8c2e82eb0c7c6cf41718432087415940f386e2421c3a887930dfe162439c886f05321eb41ad82f50aba4464442823902e2217c3e682d1099a0954079871f041214dc8ac41718ea221bc015820a8257083464c41198232102207dc44d0d3503be230877081bf09b46a740dd9ba236e41368ca281b30d2c127402b81de0374015855101be05c406c40b9937202044c6402b805603bc06e877d01720acc07d812b02e31c2c387888482570b1432b40fba2461df4079871f0eee037c1bd812b049d02e6077831301f603bc3be83130c02448c01580f301ba02e41268c37069e05d205cc601164d00ae05c877d0a5e05c401581f910c505c63be852f017208a4431402b8efa00ac1588171069a213c10a865682e31df4297817101ba448c38f909f01e605d63528204805700ac0b8c0b90aa222f406f402b81de0c4c155802b0efa14bc07980b92246169c0b8870920e6218c0ba8e69085e10941a78a7f040a448c06e871f0a5e16241a9824f060208cc7e041718efa14bc07784fd06261c7c84f80dd0172218c88186790b961aac19b82cf22da03cc3be82a312d900ae3be8b150a5e0374267871f005503ce29780b90efa20cc43180f305760acc0b885510ce6085616280de82e31df429791230296169a079c0ef06260362077c77d01ba1f14079852f017220cc43181710e3e1624077912b01be2c542a884eb109e448c2d3814b094a0aec2fb8651203e0634504898d137227fc20d8a0281df1df406e87c501e614bc05c883310c605c410a82b3049a17dc07742158f8a1df406e823d0bee085211ec52f01721df4079883310c60aec162878f165219ca10ac2c50bb505c61a582870c76) (ReplayFast.packedGroup 6 0x31e0bd89de8087175411a82b1009a00d448582d50086133403a80730b12013438f85b9030a0d348414043808608d4158804d0baa00d448582d508ca0acc33085d10b921704225807500e6031c29785850612113c3d0855d19420cda063c235056201342ea803512160b5415986610086030c2258255005e29a432f83990f0206fc74340c38cee0aca060c0eb0561010e1598677056201342328035046a17544ba837d0086162c48582d5001e1e042668a6904aa00bc4ef834d2116132c1b38ba302963a1a021c2350baa00d448582d5056214bc10084cd01c201d407185530aba0ad42d5403588ca0acc32f85d10b920ac401a80430dae00440608399060a031c13f804d08ae061406181ff22f909fe15889df06320d341a5873d04be3d1423740c78a4a031a060c2b10086004415985c908ca08d4060847505aa09fc12f439d891611fc50c40039afa366c6cb8d7100063552060c0c100320e741a58e87005d0e761588043002211942e4834b0e82097c23740c18562010c00885c908ca0814060846f03630d3c12f40c185620acc32f80350086081429880c710ee0302063c5850aea031a060c2b1008600442328235036203048b882d483630ac41598677040a010c008803508ca08d48b882d5023a334c1a783c4808719e41594035856619e415982b10cee1744232865f046a1b5c01a87810ffa0dc4182804308ea471c164846f0e6e0c644ef404385660ac433b85c9006a1e0432f82350ffa0dec1058011011a119433082d510c206c412f81251aaa35f46cd8d7104c228fc0018d96806b0acc33b808d0cc208d401a8861036234e47038d9f024e2c0c66b40358b920ac40088465006a097c15986770baa197c11a86530b8241e416486e9020605d41ce8399041636546ad8d7520de010a1cecae71bea38941a491710d82083c6d341758cbe1744095ca6313bd00d600c82b3056208d416a847505a617442ea85c91576182434c802f069216d40ba812b1576356c6ba8daf1ada0e7401a44758cf241d2232c23507270e4c13d433b99b20cec6e84457809a17442ea85c90182242c34c8e46880b36646cd86bd1af90bfe6cf82ff1b590fe60548729005d06b60d6841887eb0af43864207840e38221e9cdf7079e37fa1dcc3f903150ebe2028a1d08e228921d1c209029d0e1e255818a864b0c4c2744121996233dc0908d26844702fc11142ef857617e404d42c382a6138404642b58e661d0c36842a78dca1e0211dc2c30561085682c808c83a7242c046414f829e074a0efc325057e074e546808c839f1414265887707e5073628184a722bd06be25c818a83272cf40e9409b85762f84158407d8136062a03dc74b0a3a063c2b882df19520e043ec91a700f601f440a81cd039e1a443498791112e16f43ad402186c214742c18cd51caa064c87d810b0042073c429880f1d1606bc11d41898772062a046c08d12a503ce0798018811b02340c4802b12bd0626046821501b21d2c00c873912a23cd41a5894a83070dbc3d6408d8306257c4ad808d21e6214c6678af108ad060e153818912a505b6296818a8227452c0c540d9801e2572013c2c70561003e00789af020620f4504400f93d61dd408f80d9143e15cc47f88fb031e160c081802b145e413429088531d1628244f5802703be43d40e581cd039e2bd44fd810b0042064c019805d02da003a013c361004d036606c80e98056040a06cca0901b226bc41e810281b30364081858911fa282407483d3145503a65048a2f1caa214c74580e905de27ea074c1030ea2395c0e5837101d1036608989fb145e040c06c89af031628241c38a2b0306063c15a8019067a00ba1c3c8fd02060e8c1d74183868e2662089c103022644040c142f78a8e14e47bb8e56830728bc08180d9135e062c28f8a2707ea165c4298e8b1076395c2a38acc82271a3c0819119141100c642e803081e30bdc0784101842a04040c540f181e2060c15940f181e2060c41540f1895e128c1c3854f009e3dd408980f0870f128c7bd40f1821a03c20c1c47d0daa128c370847508ca060c0f7810d00a608120c1c387094611f437086d508ea060c2cc854f14b62e6c1024387869a060c2a8855305ee0d6c4ef4183894611f437085a709fe0e1c7e3818288fb1dfc7fd44758b5e16b427f88c488e7086c10c846f90ce0a34017446996fa00ba06fd08f04e6037a233c17108720ada22ec2f506a9116e29991728083132c0208ea882eb046c0ba444b805a032426690fc814f029c0c5441987ee062a20acda71b3e0f2c6ca441182ca057422540ab8156062a200cedb03150de62d28cd886eb3f4c0c5436b8aee18f21a2c6ff06e239644264101810a00ba06cc0b7107a2824015883d0202062c1a28a070ada0dac084837b0ffa158c0fd81a1049e210c817802b0b7603644b7802f0e36133456f823708210dae2b6868f174a08f21a2c83d05be08f2191c34b13bd03661bd80d90ff90bc612682b103bb17f434141018202077413dc34113bd0776080802b0eb90406015818b04f6077441e8a07131a04044f741dd84f600ac41e8a07104a0dd20c5c0530316285c0158a13131e43cc4298e8b13fe1d4438f85891e7644541b8886f0532269c1ad818f039615740ee87431cae03d44f887d3111d062e17889f115e2229c40d836303162854792822d8686)) (q (ReplayFast.packedGroup 6 0x62a054c0a903150f3631a818a878b18e40c543bd87c2062a1ddc3f103150cee1f5818a866f0fbc0c5432787c6062a18dc3ed0315025e04b818a813302640c540a38146062a185c52703150bf61de818a85f70eec0c542b58a66062a13fc8d50841094e39382fa84a3086c1fa421fa1e614840c88f4884072bc40c8879881bb03745e68273171907fe74386e716f907a6327818a83cf062c25b808c839f12d40c540a5814a02320dfc4a90315048e3a88fb3222a289a090c1210246049c0968ce0824731ac0918c7680ef01dc0a8c151011906c60e7818b0aba156c5f18be70796199a0d6c559008210f20c2c05701920c6a0afc3f70316057c0c283d3196906161e583d11965057e1fb815f031505d615f846e81ef079407b415f9bfe32dc1e68df882bb077c237413f98363aa42178e9e820310bc86040f783ce07a422940e39cd6062a063c49d0315030e101808c815f0b7c1a1407594162ef44f74003853a000a02cc22f13bd013678f87b3026d00d629a818a803b43141584011847219f4159400f8566003c33e88af00060064008834d0c1a146400e86330a5e1d1c18587a106aa0dbc797401d80320ac44578003069a183428c820f0c661a8c128804c80230064158800f056619fc008834d003a281c1078035009b0d2c0178f4516f900d604680af0dc6192c324818b0a36123c0ac401d8562003c00c82b30cfe00441a680f106960d040178f45003a219c40e86e305aa0b4c7bf81ef2195007615882b30cfe00447a2802f04be29bc3f384b502020cec6518271197d003e03a88e1001e007400182b30cfa01d402c82b114b2062c00c804d0de200d40a3841480b30064324878b0a66238402c4075801e0064159867d003a000c06186490f16146410d908708e601d41fc40c3801e0064159867d0cfe0074001818b0186146410f88eb210e1e8403a8f7b11ee12046cf40c385620acc3f386370d4600bc20b8aba80eb0ac4159813d028e01d430840c1a10e0bf203ac6d5059611ba02cc4971015013615986d50c6617c400c80050006125c2c3860d08421954267834105020b54169810906f900d635386a300060acc237847305960d0434f8609092e06b432a8ae6803b0ac40a482b3001e12e452c86e30316052c021400f80060acc158801d001e10cc0a58149096e462c07b818b1f9e010a007c2b101d6003c00182b10566462c01a8147004500d615980032316007400782b10566224c43b83f7031611bc5d1804d05960b3401781ad02aa094c100802b0a5e28f483285a6803b003c00182b1056603ac070918b0d060ba42fd801d1672052c09e846f07ee2e8c0c582cb009a00bc12a84cd1cba0d3c104401d8566000c15880eb0d0617ec8c5803502920074250804303150136313833a8087402c64c401d856203ac00182b323161a0c2fd8bdf003a00d40a4813f0d6a34846c38daf1932369c4368d94806b003c011cd871b3e1b2c6d3401d8566000c15880eb2316003c00e8ba30d66013200ec2b101d60acc00186830bf2462c0a4813f003a1acc43984bc803b17ec7e28b550abe0f52001c2b10b8217242ea8235006a008c00186ab0292052c3a0823308d1000e011823500860b5401a85c90baa17441598609001e0ac434c84650cc23de400e8147147e28d4130802b075e000a00ec235004617542e485c10d56010c01a8155046a0acc3308f790046246c16b82d50b9217542e88609001e0ac407080e70d321624232876d00b20ebc10481590a6e00740168255081200bc5f3826f1709007600e81b080b300ac01140438566008c32f8235056211d4021846f05921ff2021c5c90baa0ac401a810d027a04fc15985d10c12003c34c874123120132011c035046a1754158802300862fe42664043806a030c007805900460acc33082350ba217542e485c1056200bc02180750ca22cb434c84cd075e1e0453481591c0e09bc6e74075846a1e045d140438086161401780350186003c02c802308ca0acc32f8661046a175415884cd020e29a45d182d502aa167414a80730b461ccc8c78517031615742f486270ccd010e06180590046010c01a82350ba217542e485c105620acc328852f0d3213340738a69077a2d1451b8737112501661598677006a003c11a82b1027e0b540a4814b00461754266807500e6095401780590b0a12dc0c583c50c4e0cec2cf87330a2e17a45f54059805e1e0474340238566175400e80150cbe008c39682f300b101361d78d9e80470acc15885d50cee00d400780150046119411a80c10aa610ec07180c706fa28f416b813f027a0434026857510ee06b43a09188818f003c00a801d033a04240c981ff05aa052c3c091711745030626884650566197c33080c106fa162c81e40c185660ac433b803508ca08d416b813f027a04340848a3d001e18f4060804d8f020ebc7104043806a1194159865f046a1754158804d0086007401184d102be058439681bf01c6031c75a8005062a05d2071c5d508ea051c16b80e306f9031e2ea82b30b920ac4021843b030a152c0df801d009a197c0b0872d02ba134401a84650cc208d406383270a5e07fc1be8a3d05a60b5c83b813f027a3b8c0d691890e623f720ffc1090402064a0dfc5d505660ac4021815f09a2197c2c488710cc2159400e804d02c21cb401580c7818e15ea0c2c4dd10ed) (ReplayFast.packedGroup 6 0x98451a8ae30b96360c0fc8223060a00540b290af088d088e6a982991ade3f6c4b5880283f334f46a9803f1aee056c01087ad057a0b246b782231a2d070e10d8b4b169a09840e18b7d00d2011c1a98a35215e111c0fc81b7022a0da6599802083870d4c0e143658f5a00820e1cc150b7e0c4475d8295146a0d445b881c307710c5601082c901a109be3ac8d8081a3086c157814f00d228d402487ef0e5a03242af80d1005a05dc05680b302a60f7c0d78bde848709bc19a802106d20c5414a87a105960d14164821b074201a451a85bf0c3a090c15882b3008a1cb42ad8ab1008a01a410d846d215e02b405985c507ca038407586890c55090e034821b0092090c39680c90ab6157c1b2824d01a200b40bb80ad01661fdc0a981e7054d0d96558840d012b02541b243a1829e2df4027912d081a2ea413a8da506f71d646d0426f866a00841b48315147e09bc5428280861f15fc2068ba884df09bc19a8369059228fc0a7831505960c3c59f8280861f185410d85f7081a0c3c1b343658dda023a19ac35500410cce15d816f0be20e2217bc33506520cb4199855505ee2c042ae835900410bde2ab802084970f1408b41138cfe2cba03ac1bf0225008603a802113bd080e050809708a503a620183fa816f03a408d8b948107062408d83e50316012c5a1407580ea020c171802b14161d2c79a83a0816b092c41883d6815f0d2c1074075816e00ac50580b5140a0dec4ef8711156a01d41cd852304060bda03ac0b5140a14bc0158a0b010601d405785750b52277c0a386b7021502d60158a0b00ea020c297837b016e132428e83a306ca02a401782df0a92269410085a906d6153c50083b1016a27ba1d8c0830ce20dec0158a0b016e0b7c2a489a516d62bc41d888a30212118c4418b0514050d9603a83a309a6102c500857706d608040a38365087e110c02585fb07590d964d2802b1416020c1ff840314061a541d9847708aa20fc451836521fd102e03a840f0106120c1c883a309a60f0c4ef802b081608041a0837d147a386a205c3910746412404143c380960ea21d1c0830056282c0f383f307de28048f78a0286f701e403a80b7010200bc041802b14160b8c3a58f3513be0cf44f7407580ea277a05ac20102122c42041c08f0efe02d40478893039e02dc291837b010600ac5058203074303e44f740b5811e00ac50580b7035202d21bdc08f0056085c505425188c209421bcc4af011d05ee042849106f2056208ccafb0a2e02c41ec4075804201d43c4898d0056282c50282170e22023c55a874b02f628041cd8119140613cc17b417b80ea28140158a0b042e023c1d08a03023300ac03a8a051416085c04788e1015e1a3410089a516921d2c590818102f60d2c08c802f0d1e0b7c3e340af87de0fcc50183a1140101d6269878906f6281c0158a0b016a023c4c6834113de01d44d28201021205543a581e707de13cc501407589a600ac50580b5011e02bc03a437b8b1a008601082f7868227ba136c6a9011d0976075808c844b030c1f986d8843f19fc047410b864a14fa05cc2fd0a2d0086503826d140e042c4c6802104ba087c1e180b88217281c010825d104a09b45034021804202de3c4898c8043089450288e3140e042c010826d016e2692168c241011d089650389df04da1e244c6810b043e01e405b88e104120f0c112877b005e0c1c743423d8eda0df20fbc2d1070213b444d416783120f9208bc2fb07c9042e047825d0a4243cc4298855199e20dc5788a0b03ee28044b4811701a6042a08bc6710ada107c8a282f714060c5c4d2410ba1e6214c6678af114161c7c0fb8a010ce221644418855106e087c03c810b02d6238c2c681a9047a280c0b3838f0746281426b802113be045c4d2834b0e920dec017877905be437a1d1cea70e22277a11ec317021a0e8a0fbc21f00f216340c881a901d6040c0918a0307be106c11e412382a20234084820882070fc4086815081d3046c7ac40d98322020416e8ca8811f0364074812303b6040c205808f040a07dc504440b820603640748123081608142728a088817040c091837b069a195a204cafb01590fee0c484628247282408180e9145e26bc06c871f0ada048a08fc11f235502c608f80b087f3047c25f43f7823e131a056c11f015908ae08f84c2823b047c08e420f823e08aa105c11f0415081608f820e82af047c102408d82ae02320a9c153011905560aa808c87bf0f7c04643dd87ba0232050c0a1011906be0d7808c815302a40464097812e0232053c0a7011903ae075808c87eb12cc04643f3896202321f8c49b01190fbe252808c828b0514046414b8296023209ec13d0119050e0a1808c829b053404641498292023204fc09f01190436086808c8213042404642018402023209dc13b0119041e083808c81c3038404640e781ce02320a3c1470119024e049808c83fb07f40464105820a02320a0c14101190fb6285893887d731e420c40df80f2037a1f3c7550815059e2b58166876b421c1da41ad8a9a06b2106c01504190f1e2fb91fc81630f1c05843a7878e0e9a1d6c3c707590ea61e383a883170fec0c543e587e6062a1f1c3e503150f861f3818a87370e6c0c5439f873e062a1efc4ad03150f76250818a814302840c543db87be062a1ecc3dd03150f561ed818a87a70f640c543d18c92)))) (q (q (q (ReplayFast.packedGroup 6 0xbec2b18551045e001402b8041074610040b68449078a040428b832b05490e8e02b860307622cc41d143b18c06086422c8385078907d624981f487471d443c0822f07450c9e1c286030ea208bc02b832707c60e1c0df87810747158c2a88219089220a21c2c60300ae0e141d643a1a21e32e21c2c22f182a1c0a089c0eb07ea044a1bdd087004104be097815086a705b429283ac84d311e4134433380120972196c205026500d601a852b0759028e08380c8809f013c2ee402581460092195c5130372062a18ac60d01710c3e01589b086031dfc047415b8efe056a085c371004103c6292857501e2042a17fc37107690bde078808e85db08040a9887501c2039c2e942c38212054a088c11101d10a96056818a804b02640164017804a005c2ee82b685031b8c30a83888173066405c409d813a00ba12ec3df04b904561b787ad05e60a640ea82a5046e0454584415b803214bc0e783d10de61bc432e86a3092e1d1c3b9815b0c1909be0e2820484d718641c14269891e2892131ca53023908f621783aa84770bac375808e8427140c28983e48387183c1c4405980b208ea0adc5fb07c904ee31e8780826708cc0194131856610e4158412d852e194c341410185fa2bec0c540d18c160db202fc6f3011d00e61a58033805e000613080d1000201e4176803305fe09a46b18133011a039c206912d0072359a019c03f00020bb4130812d026200cc42581c31b0100ce0988021000200fc17683c71a7a00cc0688d5f00be084c0968d6f04c210343a28ceb017a04ec6bb87a102b6006411b83131b0a3b4c8d88101101235ec1c28790827700040fc82ec826300041768261025a03441348d5d0262359c206803119d104c6068803f00020bb409682610cde212c18980398eb235aa000c03f0e82000401c803f0e8a09ac01f812d00020acc01c826116da098a000c261000210341404001807e00e409682b1228609841e3830700020db419a81310e8a04ec1318336827700fc3a083148263248416782c2807302740478261025a034401f8c8905ee322c17083c718fe04c42068c67017a00e442e80d48263034401f82f704c204b4425824d046e0c3a04ec26101a200fc137809d05ee04c420687b919260c4c3ac8c96813b098409680d1007e0c0437086db049a027457482d4813b00fc09682610dc2212c159844d049a05c436d80d1000a0b4c16a8a690276027448e80b1032a05dc19f83bb077a145c1b9823c865329a4059430184de03443948261007e0c0420686d50cfe425418ac12d1aea33c46cf8daf1b2a104c01e8abe860336b427e87591b6109be130812d007e1b7437186e7049a25f464c412d81a200fc13782f70552053c0968c8b0556324c09882c7192a1af404786e7193104c66338c8b011a04c4647412d84de00fc06882f70552053c1808d5f19d204b4155808d1ace0b1c6b486bd011e1b9c6b6430184d20bfe8ad803e85ef1e0c176c2ed04ca09a46a942ed81a247046af4283818a1772137c26f050303443948741007d09be01f914322ae098415483c700021d14131826b866e0f443a082ff011d098e8a1800500921cd41a6824395f602ca000cb4b00022af2068c03f024a098c092826104de053c154826b01a2090a135c12504c209ac137814f081a360401f87591b0e1cdc6c2426f824a098415f82c901a20cd2135c125007e098e51f914303ff1ce401041c1808a066c25380ad01c10496111812516962d3401f81c106520a020e0c03f024a2d2c5a68335065a0a02092c03f038204940ff80fb147e0ca4196833483ff00fc0e082610c2a0b2483b83290669049601f81c105620a0c09241c1807e185413082bf0382053c1618333066d0706130803f057e185413181c1146a07fa0e0c263057e07040ffc1ff01f5070612c82c1055a00fc1418045007e0984377873706520be40e080b307760ef417b426385820ab401f808f04c60a0c20286c90d8636a2131c03f024b1d0474340fb824a055201fc03f01f6091611182b281f7005401f824523862df41308223056203ec1388b411aa22cfc5588d550d96023c33f90751a2a0c046ac861b05960cac19a40fb807e0ac41308b7d002a09148e18b5f16ba35cc5588d9704c60cb41658a351b460b2430286590d86347407d87e284c700fc5be8015048a470c158821b04c20cd4195861b00420b5c04e82f30031091613582631aad00fe0fc803f048a09841558335065a0c52122c03f03f20054130823f0552090a11fc24d04470a64010403f802a07e411f803f09fa088c137423f807e13f41378261081a17f460a8bc1055608fc1358cef1ae6362405e8244847f35846748d5d0dee056c05e82ed047e202213ac2dd225d09be6b5826b1b490346183832901a244a2111c37b04d61d646b341f9860e006201fc03f04ea2ee2068c5c30b7e109201fcd6504d2324200ac2611afe005448c8d5f04ce354c27e80491b0a00fc1838be504dd00fe6bf80151232357c1338d5309fa3614130803f0556005448c8d7f1abe099c6a984fd04de361201fcd771ade09bc20685fd19d6305405e82451a7900565a58b4d04c2005401f8329060e0a5475d835108da14dc5b883b8807f008400a8261007e1eb414c82c901a2360400c81c38eb20c4c6c2403f865a1eb200ac1c31afe2df41a98d3d1aa600fc0348b4b169a) (ReplayFast.packedGroup 6 0x1a0a062c16f018a1c4c1d3416f8a5e05ba0aec52f001e00240018013045a0984090860d005616140b983ab075a04c4257836b23be132c14d83890e6e0fa40e685d3094e28dc0ae81b514a6409a0b9c52f001e00240018013045a0984090860d005616141ea83c502b61084267851702e62f0c761809b05661a34384829b146e1b440e6854302b905ce297800f02df1d048ef415d85b20b5414d8299094e0df2090c21d024204fa046c6f1011904863a0889281f7082c07d411b80a2012c089c2b1057e04ba06fc36f0645033614d8130802717ec2fa8094801f004c00781e7039e06fc0048003030617ec3414013801e0f8c1f0800901be05d400480df053a004c00783e307c203341468113023617ec0c1411b843a0942089c0df001e0f841f18009019a0a3415e8e2d0532004c0c18ae7055a048206fc00901be046c08982b2819b0334017413f856621dc158411b8012037c0668013001e0f4c1f082b30562014408d802f0bba210411586e517b208141a48018823700243b482b0822717ec0d240df885e10c40f040cd8026028e029806a8027028c00783e107c6004c0048233005e423c06f86fc814708cc01780130012049202ac1df0561004e004800f035e0f7c051400f8012004c007814b029a05143ef82b1056e0aec2fd813f074e015414c80cd02de1b9423782bd0932044c07c8ae6819b052c062400f80121f7c066800f07ee0e9c33e8182819b03340078013041600240c28051074a0fe408d831705760a9c15140cd8026003c13740138012004c066813f05650336009800900a20ac2009c2990025031615d85fb0199004e009800f0032083402980410685004e004801300a2012c062816f02b90316009804b00a2003c00487df029e0fdc086817280270874009817b001204fc01687df018a0aec1d58bf50292170c2ff846f04b20c1417c4013802606320bdc17b00aa063609f8009030a038415d4185827e060a0bdc055027e05ec0c1c0090fbe03120bdc055027e00240bd8431152e05241d4817103062f540194183892a00620bdc055027e055600482ba827f17ec11e41139b92341c6988e23199202ec26f40d18c4e05ea062c2bb05660144141400f818a023c004877f0446003a062c6b700121f7c06685fb0bea0aec1598051018a1774051814908de0b041db40cd8756014404d40b9858211ba051c14b057617ec04d409d8192113a046cba3011d0026004801880f331045fe86c318bd015e537825f15c60cac2e481cf0b4a023c34182ea80130d34004822f005e01ac117805700120d0403c407f858604240708b3d02aa025c0164079805e010401ac035004101b61b1871903563bf41738183140d00260048c1b0aea0c92020c209000100d61b7892b021216ec0d0871a801300240104023a31a0c347b14015869a0812005ce090eb23832004c0150432015c0bb8041000a002403f802d045e180c01a802300da01e404e82a1011a002c18a408d8432015c0168603006a0014020807080f300bc04782e102ee01e410c8057005a180c01a8005008210c421b842903aa082c2d380a3037a00941b6808c8147180c02b8035000a010400580b905fa1cc40c5409d80da08bc01780150432015c0bb8041000a002403f802d0c0600d4011824d0cf210bc04e80770c1a294a04ec08f05c2001401280d1011b12443138dfe80ff0764072829f086a0932036c01502ee08bc33f806d00f2039414f824c80f3180c02b8035043200b40cc8079004a01fc1d64079982a0722036c4af00ae19fc00a81770c0600d40118009000a010410c820b03aa10a412682a1053e00b4036842d1ebd01b6002821900da01c63068afa80db01b40f7807680db07541838358802b008c117802f002a12bc0354015802a008c004822f005e002c035840110de055a035c2050001002e047802f05c2015c30183ad09220214005842f19721c448874015845e008c107833b00f20024035808f10de00540ab8400802b117c01782e1002901ae257886f08be0272011c06d01d60024117800500ae180c020821900460f7c216842307e601ac1d6856503aa03240388209042901fe8968c151da901c6189817e804703ac011815080db015c10c806d014600240bb805701d600140208435049a041c03f406d845e00bc0368145000101b601180eb0012001402b860300820864089855303aa075c0648b2b019a01c433c808d04120d4c306851680d705340194023845e00bc011814d0001008e011800500ae180c10c81130192019c035806c822703ac0028041001210d43f0406d81d6086459586790715008e0758009000a015c301804104320eb404b81850fc10026117800500ae180c02082190aa21d242b1875108b20e141cd82fb054a03ac08983df165e0aac004840102da08940178449078a145c0c58101031a01e40a090ef1d0200b4179835506be008c16887c7133628b428e8ca88047023c1ab82df195207dc28e8a2c80130e1415283df01d6180c10c84590ea2001402b804100460fa419d825d02a201b4082802d02ee0022011c751054a044c3c0838507be03ac597808f0c06086422c82fb0736008c09f833280470f7c053800900450a96301821908b20e1417d822f000a015c0208327054a19fc1e680950c2e116c080818b07470d3405642a5864e180c10c8459070a)) (q (ReplayFast.packedGroup 6 0x4cc00c8043002a00c2021c0310086018c09985a5054601c402c88790031016615189df00b20cf45738bc680e30adc190831f00b1018e01884af011e00bc17081bf010a010c2bb80630b4a32fa031c08f005e189c042852f0b561d04648401f803e01c2021c053006206fc119820e807f0474131801f0c1900de63a8d29079e34b200dc00506961ccc3a1801a806300fc01880a100c6010c07580790286027c1918299006d01e60a78055020e01e4118822f05560bfc4ef405580aa11ba021c06307ea0fcc3c080eb0062028404783f107be103c6c38da719e21b0406d8daf001e1ffc3d380430d6a1f940a182571a420a446b6407985760934117841c807f00bc01880a1007d00c603c806307be0fd404780310c4e00bc044c22f003100de17f837120ad00c603c806307ea00c401b841d011e08bc120403780f200c4155806307be02840a6800f040e383c3ac873b1c1900c6207806307be0fd41f980a10296023c126866f0062383c8b582a701e6281a018c14b028a053401b8c7b19ca00c469240378296003c0a680371bda34240188ccc806f052c126866f029a023c235808919ea31bc68780bf0792017401b82a7014e02cc34787e30fea1ebc07e81db041206a48da8261068a1e22059cd0f1a1a1dbc1bf8d04814f02fc75187ab014d02260a680db0f4e1e8c3cf8ea30112405c65740898f5602ec047805d01fa076c10481a905be0222053c7e301fe0a5c32d8796814b37f465f83cf1c1d028607587ff00c60fc41fa80a10366029415d83770be21d0459340a580c60fd405083df0bee0a1c0e140a181d608fc05080210032018c14c83770be203ac15b83f107ea0f7c1f9822f044e0454017828100820b540bb81d281431d042f880eb056e1ffc03183f301de1aac352824f0c7600bc1a68040812719fc0594063818a03ac031801310a201e415588b10042007400c407981d601e2031c0eb00c601e611182b080c7008407580c505560024458810501ee214415b86810ffe183433f806310de0d6c1ae82cf06e205440a9804900f208243c08537014a20a203cc5850aee14bc3de83ed15f6145c0b2802c80e70dbc0ea896f0d9d018e031816f01d60d3c145812280c703ac03c82b105360adc06285f10cf2183433f802f00c601cc29b809302261d0455d4093814e024c1c481c3005a184c07d84d1071901ce031802f01d601e4158829b02de0adc062867f0be2048c02085d300e6042416281c3040501ce075807905620a6c15b806302de00bc02085d30b16048c06285f10cf21834009893101ee1d140398b7f0da1018e017807902de031433f80eb0be2018c0918041009602842c58109058603dc1c481c30c2a0b640f68745203d018e03182b080f301e411b801880f303ac06282ab02de0024458810500f219fc2f88103056a14dc0e183290245041608290ee820703ac15b85f10cf2183415587ef000a002407b8073005e00b41a68373008103de2a68559087d01e607582b7018a17c433c860d02de19fc0478231051207a431d849f00ee040c09184cf020e041429b802d0706065428b90d5163201e2066c5770f75031607580b382aa110203fc5df1c1d01ce57d8a5302a101a615a824a80cf2f9c5f586bf17e5014657d811e8053082c099401b95f604fa009c00f001208b400d80130096046c43340138026001400c4013801e006c04a80130012000c02880290492119c0944029801e0024001801b0232019c009845b15f600a2033c0130c1a1ccc23386f105d100a6014822d0012003c08c801308b60984062851705f60eac059813100c70d3420e40298012006c11680510232003c009845b04c2000c289851500ce06ec3108243015a01a4014806300e60cbc158825305b100a60dd806706a206dc0d3802902ca125c18c40698212184416c81ed00fd0146007801b012a0464009845b045a09840048003043601a4306812100a2172c12d80f7185e033415881310d061bc4208802d01c204fe1d18018819b098422d80f700d230bc00480030436183414d8299055a0a4c368819502c6090c020815b00561d5c04d4051801e004c116826108b6046400480030436183409080690842097c267851700a2033425341218a26141430f80c48233003c009801b012a08b413080090006219c10d811310ee13e430f82950842165413d40f7801213442658293027d031628b811907b22b241d5810d21cd01ce004801b045a219c383800f012a004c21c8877055a0eac169830b07b20cba031c42104fe0adc308833f15d1014600780131d860eac18580090006086c21084cf003608b4130850f0a261454039915903160ce40e0819f056217bc0be401b80a20024116800f00260314090801b00c6003c009822d018a0484004800308ce1834098829b08b6098419d90a1099603dc210863301f6090c57d839707d103ee047874100f103de2bc84cb0b961c241c48445000a05fc121401b8012000c233860d02620a6c22d8261001e185415e82bf0842133c00d80690676428401680b302f21c2476a401b825e03ac03580fb07fa006c07b86fa824303140078013045a098400480031d860eac26583c507a2048410d860d011e1d0445c80790451048684a822d0012018a062c22d001e0024025811b00c5014600780130012000c090815d00a20aec062839f02b6) (ReplayFast.packedGroup 6 0xd2c1c88087005d009e01281fd132e048c518802700da27e2013c1fd030900960298208803f0ab40df4015802a05bc014805f0aee019c29886d9003e0cac0138219001206dc4588441087e106408b8407009206f40558699004a05a43f7402780be019c00a86d9038a007c014816f002a10640138012803f017c03380150db2018c014816f0062007c01f80d1005e044c146403f80be00540e48066803f017c00a80670a62477c36c85770b0a010c0148031043200240db88b10882214407b843f0ffe3c2c34084070c1a00fc03b8049003e014413e80b080cf010c0e1401f80be161400f4027804e04ba02fc1bb0087010c02f406380520054039405f802a00a4428817680a309ac0e385a300a100a601480438012088c0984029805200ac02f824500c600bc02f804300de0394076816f0d020ab403a806716de2f5406040758ab61574042406f8052005406640678d02018c017806700be08d40148577002a18f42c280ed0062168c00f806f00ea14440c4834f00a101d602f80290aee005431e806701da05bc0188e81036a0b34056811e80df00a42bb801506f218f42d182ad0d02010c2c2806701ca00c406280a102e6183439086191f2600fa031c06700be08d40148577002a0de431e858501da05bc018826105c2057c03185a3048a1a0421581b1003e02c40da80690312023a02fc01500860aa415788b100dd010e01483790aee1614033816f002a00c416782cb008600bc170805f03c600240d688b102be3ce4031876f027603ac0bd80190c2e01a40e380ae80c700a42bb816f002a01fc03a405f80520de42bb806702de005401882af0cf210e4271849100ea05b4074876f022e0282021c06705960b3c014857701ca03b40b78015011211bc31e81c50042070a014c063043e05c405f80290062019c1368269008601ac017807d0e42134400a816f00be03b400d82850319010e014803100c6019c1368269002a05bc10f80bf02e203b4055802f008602640b181c507f90266031821f02e20394014803100ce09b413480bf004a02ac0178043032a026407681c5032502fe0b78067017e002405c8130817f00a4031821f02de00540188419034a09a2014c0150062018c10f832d00ce02fc07280ed02e200a42e982cf03c6002445881f3038a05bc00a803102be056409383ea817f018c10f80310052028c111806f802a021415980090269018e018806f00c616dc014832d02120874154806701da05bc16080ad07f9018e03780e501da005401881bb06f6174c05f8e07092207d40318111040a032400c40bf85c600c2037c06702de005401880bf00de07d47038e310d8e0b2c71b8d9f055e02b4102406f80de06ea05fc76f0b6d01be201801502a9019e00a816f012a10ec157803100ce439c4988f6909fe00a42d481c3015a0b2403740ad838a11ba037c01500ce05bc04a8f69077e0f0434080e501da0302033c16f002a025410f808d00ce16dc38f811880cf05bc00a8095043e02340e0842b087619e4156868101ca03b40188067063a0b4c16b850d00de0474268819d208607442d1844701fd019e033834f01be070a033c01502de023404a843b043e02fc033876b027610e415680ed006200bc170815f14d2071405640bf802a05bc04a8439043e0ab40768031017e00bc170815f14d202b40e4c1c50db102fe0e4821b017e072600a816f012a0abc15680e500620a3416a806503e2047205fc0ed04aa02fa033c01502de025410f808d038200c443882e300cd070e0e1803082031ccc080416f80a600c4196801502dd070e0ab8132838316142c485b6837f0b1c09741bb805200c20dbc01500120aac22041b582da0f9200ac233002a00ba049c2fd0771023e35b881080e7024c047402180e6008204ec09d004106ce35b82e4835f1adc1c4415b82b6023a096c6b7025904ee35b813a803b007401041ab87ce00820d3c6b705dd0696629808e83431174010409b8d6e026a0cfc6b705e10046008808e831b111404741859e3200820c1c6b703b905fe1cc802082fb1adc174417b8d6e0fb20bcc217011d05de437802082eb11ec04741738d6e2c22060c0c10041059635b8bbe82c71f2c047415d90f200820aac7ed0041054e8cb802082a31e6c047413f8e9a023a094c6850041048e01090c7011d0486304808e82373cb40474119a212008208ac6f9004104268a78020820f1adc8c541058cd60082081c847004103fe273802081fb1edc01040fb8d6e2f7a079c6b7084d03be35b8bc281d71adc73f40c982ee0082062c6b70b9d02fe064802081671d4c01040a78ea20082051c1d50041028635b86b4813f19f4047408586b6008203cc35d004101c617a802080c7396c010402386de008200ac0310046005405140599c2a1d6470c4015802a10cc01884af037e023c042862705c243741d08737197d010e411800080470054219817101ca003c018840f004601641c381bf066e0c6c1ed808f00d60b8401284d1032a010c7078dfd1b8e1894413405980460ddc14c826100621e24107402384c200c40118053041d008e00a82a9086605c407680e500620e1c0df831b07b6023c03582e1004a13440ca802300871e042c48ab68047065426882611c2a2ff43ac85171c3230dc2f987230e3e008c0bb837d0669005600a86810576005411c8018802b))) (q (q (ReplayFast.packedGroup 6 0x27dc5ba807b1345004600282af046600bc0088e191b8a1d04706827304ce32f46ed84c502490046038802e801b17ec001806c800b0064189834106961cec39e872f000a1cfc0068011005e03748ac80870c3608ea008c00d00321c3c388870b06260d2c39d873d0e5e0d34002873f0022031402282430812052405b808d00d208d4210400d80320c4c1a5873b0e7a00bc6278b9304e22fea003c2ad0556000431180071b7a003c6dd800d193a0f3c1ee809f002e051402a4017801e36ec64e83cf03ce03146e28cf3007a2de45bd86231a46053c576805d0f4e20843cf88bb0bc244ec04584d31a86098443381a9002e00fc2b280412116061c15a81e5068230ba00bcdc7014e0a9a006c007055600046de814d1aa5001e1568007000233ec0068c69029a33aa006c007055a000467d800f19f20f3c139821100ba337c0a28cea800f188c006800702be007c0094007800e17945924007801a003c05d8017000e34a40a28d7a802f0aac311827310ce0afc63a40078176001c311800d001e005c1e78037028a322a00bc2ad0556084463a8145005e077c146400d85560ab406285e5155600043318021002e17940068d2b029a345a006c03b043a050c0658e0500b62c943ea800d100201944548d45008e00b40b08a931be1005e6fb81431a51000602880010046198c15582ad004e008467c8dbb002e17945558d29028235ea013c023055a0aac028804908d6005c00f8cff1b8632ec26f80070bd9008e028804f004600046fd800908d602c431180b880470144000804f1bf6002415d846b002e051c01180310192015c34680ae80470144000804f1bf6002423580b1002e009c6e04001802e000402780510bc60f2c0118cfd0552370423580b10c460e3c20c8027815200bc16082b880030f2c2f1805100920ab4011800119fd008e00b8413007a0e5474c80da80030ab41e5838f08d6188c16380270046021c000802b0181009e0288d0301ae34ba011c6b3031206d401440218bf601b200dc053004e006c01a822c803700cc00b80270042023c4cd806300de01cc05089930a5e188c0638189031606d40258023186a38dc00d8018804717ec03f807706e9008600c834b005e00cc0158021004615cc0568019009a1c043888a2d0a3a01d40ff89fd214a46e44d880790f8101d6019802b01b20d044fe404d805e02040108019006600ac039834113fa013406c85810a3a05ac5908a2c809b0084019802b005e00640138623068227f40c8801706be0d844d88075001e2ad4516851d009a03d41b481030b4a24fa03ac02f00320d04040801702b200cc2978021005627f400c835f01fa169c1b089b10446068403a83650322009c01a8623002e0c2400d8b21009628b4109851d020603d40264021803200cc29780270c4601cc8c18021014202141af837b046600bc01a834113ea2dd40638082810b00643a5834300e602040fb402180e6460c0ff802080f3225c3ad874902ed009e00c81ff006601cc00b80df00560214013888910360e041af88810fd6221c3da801900f20d2c0178081026e02d413b8279027203d4123822101a6088c0f082db010e038c000407980320d2c03c408580e602b40379183004101e600b801900f215842af80730cde009c444881b04460e041af808480f3037c0178081002e088c2b0855f00e601e4042830706be07841c080d31705037e031801700e601bc013887f199e023c4cd8af101f2262a047c02b0067037c047803281bf014c102408f869e0cb2000c08f0001005600a80f081a3000400a81b2819f06bc00040cd802a04b400040c9802a0f0a03dc07b000103160008015034d026e00080150135030e00a819f000103060008015075d01860308000817f000400a8182816f000400a817c81673ee400040b195b20002057c015143902b600a8165000102ae5778000814b0054083800081433d54000409f802a033a04cc0150209021e000801501f501fe079800080fb0054077800080ef000400a90ce80e70b8c000407185be0002037c671000101b600a87a50001019e00a8a1a80c700544c8405f88e2000202bc483000101463658000809f1b1400040498d7e0002021c48b000100fe00a857a806b189c0004031891a0002014c5b70001009e3698000804700545104021802a27ca00bc015000204cc1ce805302ae0c5c00a80010922122c2358a2100a604cc0ab82e3073a06248c180b713e5004600a8ff280030084119802f000200a4008802300a6055a008c021005e0b741b28031002201c400c4011802a088c03a809f06ca16140108017004e048409f815102ae18741c982950a62004428b403184460acc08a830100b1004600a85310b0a142428a819b033206e41818011027e0544009915f00ae057c2d280a4804f00541118021002e028c0bf855b004e068c0ce81eb02520b5c008813e804f00542c28021002e07ec0878027013e05d4090813f0b4205b42d18591002601fa014c0150002088c0108017041608142c5802302a6065c0bf810f0ab602cc013853702e9009e00a82b3009e0932010c0210265009600a88be804300640ff8019004e16341198021046e014c01a82088043088c013858d056204f407380e100420092013c015004e080401580c30602046c00c8179145a0c3c4cd818f05ee28a4510890302b6) (ReplayFast.packedGroup 4 0xc00385fd055e0aac05f865f001a004400ac311003100460048ea7011207e400c80b3069a0d044ca89f703220042009c03508a1004600e83350396028c1af87d91359003600d8009043200641178311046e0c1c017807114e213c401a8743013a025c049400784460ac40018019001a001c008815f00e20d0a008c01b028e04ca003c01b029600e2001c0a5000e0abc0014007810e029433180110be21d04067802f000e026c1e38009003601c46818de91a9637f405e87151d3244ba008c2870561001e003802f0022057400c400780220014003801b00e2340406d82230f46030c6f38ea30b8202f4066400784c200440438005000e02942f880cf0cc619743a08c631a2231847228def06ce02f46f28aa30fea3a6c0098dd3078e353413a8e18802700ec13280d519b6010c19b8e3a800f01c40028013000e00a470c40078026005400b800702120102003c06b000d005e03e8347069a088c127810b025500560028e0c802700ac0028053003200442978341003600544818017145a004c1f781e7145200d404840139c0a015c02f801302ce28a2009c5fb00ee004a00bc52f0b0a00142658b21156a15d40c0800f01a2169c0d58689004a040200ac01b0ae619bc3a5875b112a333c0558af113ea236c46e88d913160fbc00a810d05da)) (q (ReplayFast.packedGroup 2 0x140008071001500060018007001e025400482b3005e00041474007800e000c1224007800e0054269801b00060014044802f00e2002c52f833109e200d4027875900a601840f383dd007e010404c8028800f000c00280151d4e019c0378019045e0c1c01780b31c12384c6f98dfb00263522001c005010e) (ReplayFast.packedGroup 0 0x8003000a1d0402c807104590006119802f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27196 : (runProg 6 (evenMask 217) (s27196,get4 s27196 0) p27196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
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
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h32 h62 h64 h78 h87 h88 h92 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u29 := (R u62 (R u32 (R u30 Z1523 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1532 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1535 30) 32) 62)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27196 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z812,(R (R (R Z5140 u14 14) u29 29) u78 78),Z812,Z812⟩,⟨(R u45 Z1892 45),Z6506,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2557 113),(R Z7674 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z158,Z3828,Z158,Z158⟩,⟨(R u92 Z1024 92),Z5962,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z2060,Z6758,Z2060,Z2060⟩,Z2779⟩,⟨⟨(R Z324 u23 23),(R (R Z4176 u14 14) u78 78),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1302,Z6148,Z1302,Z1302⟩,⟨(R u107 Z2229 107),(R Z6980 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2946⟩,⟨⟨Z505,Z4885,Z505,Z505⟩,⟨(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64),Z6320,(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7339 u16 16) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R (R Z3314 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,(R (R Z5171 u14 14) u78 78),Z883,Z883⟩,⟨Z1969,(R Z6628 u64 64),Z1969,Z1969⟩,⟨Z2626,(R Z7807 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z180,Z3883,Z180,Z180⟩,⟨Z1077,Z6007,Z1077,Z1077⟩,⟨Z2082,Z6788,Z2082,Z2082⟩,Z2818⟩,⟨⟨Z354,(R Z4336 u22 22),Z354,Z354⟩,⟨(R Z1382 u28 28),Z6184,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2249 43),(R (R Z7067 u16 16) u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5060 u14 14) u26 26) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1772,Z6372,Z1772,Z1772⟩,⟨Z2479,(R Z7388 u16 16),Z2479,Z2479⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3686,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z932,(R Z5346 u26 26),Z932,Z932⟩,⟨Z1992,(R Z6672 u64 64),Z1992,Z1992⟩,⟨Z2666,(R Z7847 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z221 65),Z4092,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1187 87),Z6044,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2098,Z6833,Z2098,Z2098⟩,Z2847⟩,⟨⟨Z384,Z4636,Z384,Z384⟩,⟨(R u124 (R u92 Z1443 92) 124),(R Z6236 u16 16),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u45 Z2307 45),(R Z7183 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨(R u92 Z605 92),(R (R Z5082 u14 14) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u107 Z1828 107),Z6418,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2507 113),(R Z7430 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z989,(R Z5656 u29 29),Z989,Z989⟩,⟨Z2043,(R Z6710 u64 64),Z2043,Z2043⟩,(R u113 Z2713 113)⟩,⟨⟨Z276,(R (R (R Z4146 u14 14) u29 29) u78 78),Z276,Z276⟩,⟨Z1220,Z6094,Z1220,Z1220⟩,⟨Z2202,Z6893,Z2202,Z2202⟩,Z2877⟩,⟨⟨(R u65 Z440 65),(R Z4788 u29 29),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1578 32),(R Z6278 u16 16),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u109 Z2326 109),(R Z7309 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5118 u14 14) u26 26) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1873,(R Z6464 u88 88),Z1873,Z1873⟩,⟨(R u49 Z2524 49),(R Z7556 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3560,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z826 u78 78) u96 96),(R (R (R Z5144 u14 14) u29 29) u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u109 Z1931 109),Z6518,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2579 49),(R Z7678 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z162,Z3832,Z162,Z162⟩,⟨Z1031,Z5970,Z1031,Z1031⟩,⟨Z2064,(R Z6766 u16 16),Z2064,Z2064⟩,(R Z2784 u126 126)⟩,⟨⟨(R u87 Z334 87),(R Z4196 u22 22),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u92 Z1336 92),Z6156,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2234 107),Z7017,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4908 u14 14) u26 26) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6332,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7348 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3652,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z906 u22 22),(R (R Z5177 u14 14) u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1976,Z6640,Z1976,Z1976⟩,⟨(R Z2650 u60 60),(R Z7822 u64 64),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z186,(R (R Z3902 u14 14) u78 78),Z186,Z186⟩,⟨Z1127,Z6014,Z1127,Z1127⟩,⟨Z2086,Z6801,Z2086,Z2086⟩,(R u87 Z2823 87)⟩,⟨⟨Z360,(R Z4472 u29 29),Z360,Z360⟩,⟨(R u92 Z1388 92),Z6202,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7111 u88 88),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u107 Z3042 107)⟩,⟨⟨Z565,(R (R Z5065 u14 14) u78 78),Z565,Z565⟩,⟨Z1779,Z6382,Z1779,Z1779⟩,⟨Z2483,(R Z7392 u16 16),Z2483,Z2483⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3712,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z957 u23 23),Z5392,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1996,Z6680,Z1996,Z1996⟩,(R u124 Z2671 124)⟩,⟨⟨(R u65 Z231 65),(R (R Z4126 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1191 87),Z6052,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6862 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2856⟩,⟨⟨Z392,(R (R Z4751 u14 14) u78 78),Z392,Z392⟩,⟨(R u92 Z1453 92),(R Z6244 u16 16),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u45 Z2311 45),(R Z7234 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3105⟩,⟨⟨Z613,(R (R (R (R Z5089 u14 14) u22 22) u26 26) u78 78),Z613,Z613⟩,⟨Z1841,Z6426,Z1841,Z1841⟩,⟨(R u113 Z2511 113),(R Z7467 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z995,Z5789,Z995,Z995⟩,⟨Z2048,(R Z6719 u88 88),Z2048,Z2048⟩,(R u113 Z2720 113)⟩,⟨⟨Z286,(R (R Z4157 u14 14) u78 78),Z286,Z286⟩,⟨(R (R Z1275 u26 26) u29 29),Z6104,(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨Z2206,(R Z6918 u16 16),Z2206,Z2206⟩,Z2887⟩,⟨⟨Z455,Z4795,Z455,Z455⟩,⟨(R u87 Z1609 87),(R Z6286 u16 16),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2330 45),(R Z7317 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3238⟩,⟨⟨Z753,(R (R (R Z5122 u14 14) u26 26) u78 78),Z753,Z753⟩,⟨Z1877,(R Z6472 u88 88),Z1877,Z1877⟩,⟨(R u49 Z2529 49),(R (R Z7577 u64 64) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5159 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1955,Z6608,Z1955,Z1955⟩,⟨(R u113 Z2603 113),(R Z7682 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z167,Z3866,Z167,Z167⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z5978,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2068,(R Z6774 u16 16),Z2068,Z2068⟩,Z2789⟩,⟨⟨Z341,Z4220,Z341,Z341⟩,⟨(R u92 Z1347 92),Z6164,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2238 107),(R Z7036 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u43 Z522 43),(R (R Z4913 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1742,Z6342,Z1742,Z1742⟩,⟨(R Z2457 u16 16),(R Z7379 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3658,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z921,(R (R Z5186 u14 14) u78 78),Z921,Z921⟩,⟨Z1982,(R Z6650 u64 64),Z1982,Z1982⟩,⟨(R Z2654 u60 60),(R Z7836 u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z190,Z3984,Z190,Z190⟩,⟨(R (R Z1142 u88 88) u94 94),Z6024,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2090,(R Z6821 u88 88),Z2090,Z2090⟩,(R u87 Z2832 87)⟩,⟨⟨Z369,(R Z4520 u29 29),Z369,Z369⟩,⟨(R u92 Z1393 92),Z6214,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2275 107),(R Z7151 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u124 Z3083 124)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5072 u14 14) u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1784,Z6390,Z1784,Z1784⟩,⟨(R u49 Z2490 49),(R (R Z7397 u16 16) u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z962 u23 23),(R (R (R Z5432 u22 22) u26 26) u29 29),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z2012,(R Z6688 u64 64),Z2012,Z2012⟩,Z2677⟩,⟨⟨Z244,(R (R (R Z4131 u14 14) u22 22) u78 78),Z244,Z244⟩,⟨(R (R u87 Z1195 87) u88 88),Z6074,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6870,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2865 u64 64)⟩,⟨⟨(R Z402 u88 88),(R (R Z4756 u14 14) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R u92 Z1460 92) u96 96),(R Z6252 u16 16),(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨(R u109 Z2316 109),(R Z7294 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5094 u14 14) u22 22) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1856,Z6434,Z1856,Z1856⟩,⟨(R u113 Z2515 113),(R Z7482 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1002,Z5807,Z1002,Z1002⟩,⟨Z2052,(R Z6730 u64 64),Z2052,Z2052⟩,(R u62 Z2748 62)⟩,⟨⟨(R Z295 u78 78),(R (R Z4164 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1284,Z6112,Z1284,Z1284⟩,⟨(R u43 Z2221 43),(R (R Z6931 u16 16) u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z2891 u88 88)⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4858 u29 29),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u87 Z1613 87),Z6294,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7326 u16 16),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3258⟩,⟨⟨Z764,(R (R Z5129 u14 14) u78 78),Z764,Z764⟩,⟨Z1883,(R Z6480 u88 88),Z1883,Z1883⟩,⟨(R u113 Z2549 113),(R Z7637 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5165 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1964,Z6620,Z1964,Z1964⟩,⟨(R u113 Z2613 113),(R (R Z7687 u64 64) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z176,Z3875,Z176,Z176⟩,⟨(R u87 Z1070 87),Z5998,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2078,(R (R Z6778 u16 16) u64 64),Z2078,Z2078⟩,Z2804⟩,⟨⟨(R u87 Z345 87),Z4280,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1358 u94 94),(R Z6172 u16 16),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2243 43),(R Z7061 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u107 Z547 107),(R (R Z4917 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1756,Z6352,Z1756,Z1756⟩,⟨Z2474,(R Z7384 u16 16),Z2474,Z2474⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z927,(R (R Z5211 u22 22) u29 29),Z927,Z927⟩,⟨Z1988,Z6664,Z1988,Z1988⟩,⟨(R u124 Z2662 124),(R Z7841 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z194,Z4056,Z194,Z194⟩,⟨(R Z1146 u94 94),Z6034,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2094,(R Z6825 u88 88),Z2094,Z2094⟩,Z2841⟩,⟨⟨(R Z379 u16 16),Z4592,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1403,Z6222,Z1403,Z1403⟩,⟨(R u45 Z2299 45),(R Z7162 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3090 124)⟩,⟨⟨Z596,(R (R (R Z5077 u14 14) u29 29) u78 78),Z596,Z596⟩,⟨(R u107 Z1815 107),(R Z6400 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2496 49),(R Z7410 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3412⟩⟩,⟨⟨⟨Z87,Z3761,Z87,Z87⟩,⟨(R u87 Z979 87),(R (R Z5463 u22 22) u29 29),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2020,(R Z6698 u64 64),Z2020,Z2020⟩,(R u49 Z2694 49)⟩,⟨⟨(R Z270 u22 22),(R (R Z4141 u14 14) u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R u87 Z1199 87) u88 88),Z6084,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2176,(R Z6877 u64 64),Z2176,Z2176⟩,Z2869⟩,⟨⟨Z406,(R (R Z4762 u14 14) u78 78),Z406,Z406⟩,⟨(R Z1515 u94 94),(R Z6268 u16 16),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2322 109),(R Z7304 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u62 (R u30 Z3176 30) 62)⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5098 u14 14) u22 22) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1864,Z6444,Z1864,Z1864⟩,⟨(R u113 Z2520 113),(R Z7508 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3491⟩⟩,⟨⟨⟨Z141,Z3820,Z141,Z141⟩,⟨(R Z1015 u28 28),Z5838,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z2056,Z6742,Z2056,Z2056⟩,Z2770⟩,⟨⟨Z315,(R (R Z4172 u14 14) u78 78),Z315,Z315⟩,⟨Z1293,(R Z6124 u88 88),Z1293,Z1293⟩,⟨(R u43 Z2225 43),(R Z6975 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u113 Z2928 113)⟩,⟨⟨Z489,Z4876,Z489,Z489⟩,⟨Z1617,(R Z6302 u88 88),Z1617,Z1617⟩,⟨(R u109 Z2360 109),(R (R Z7335 u16 16) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3263⟩,⟨⟨Z775,(R (R Z5133 u14 14) u78 78),Z775,Z775⟩,⟨Z1887,(R Z6488 u88 88),Z1887,Z1887⟩,⟨(R u113 Z2553 113),(R Z7668 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3555,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z821,(R (R (R Z5141 u14 14) u29 29) u78 78),Z821,Z821⟩,⟨(R u109 Z1918 109),Z6508,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2558 113),(R Z7675 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z159,Z3829,Z159,Z159⟩,⟨Z1025,Z5964,Z1025,Z1025⟩,⟨Z2061,Z6759,Z2061,Z2061⟩,(R Z2781 u126 126)⟩,⟨⟨Z328,(R (R Z4186 u14 14) u78 78),Z328,Z328⟩,⟨Z1304,Z6150,Z1304,Z1304⟩,⟨(R u107 Z2230 107),(R (R Z6981 u64 64) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u62 Z2952 62)⟩,⟨⟨(R Z506 u78 78),Z4894,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1678,Z6322,Z1678,Z1678⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7340 u16 16) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z899,(R (R Z5172 u14 14) u78 78),Z899,Z899⟩,⟨Z1970,Z6630,Z1970,Z1970⟩,⟨Z2628,(R Z7811 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z182,Z3884,Z182,Z182⟩,⟨(R u87 Z1082 87),Z6008,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2083,(R Z6792 u64 64),Z2083,Z2083⟩,(R u87 Z2820 87)⟩,⟨⟨Z356,(R Z4340 u22 22),Z356,Z356⟩,⟨(R Z1383 u28 28),(R Z6186 u88 88),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2251 43),(R Z7070 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R u107 Z557 107),(R (R Z5061 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1774,Z6374,Z1774,Z1774⟩,⟨Z2480,(R Z7389 u16 16),Z2480,Z2480⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3688,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z933,(R Z5366 u29 29),Z933,Z933⟩,⟨Z1993,Z6674,Z1993,Z1993⟩,⟨(R u124 Z2668 124),(R Z7850 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z225 65),Z4108,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1188 87),Z6046,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2099,Z6856,Z2099,Z2099⟩,Z2850⟩,⟨⟨Z386,Z4648,Z386,Z386⟩,⟨(R u92 Z1447 92),(R Z6238 u16 16),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u45 Z2308 45),(R Z7190 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u124 (R u92 Z3097 92) 124)⟩,⟨⟨(R u92 Z607 92),(R (R Z5083 u14 14) u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u107 Z1830 107),Z6420,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2508 113),(R Z7431 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z990,(R Z5662 u29 29),Z990,Z990⟩,⟨Z2044,(R Z6712 u64 64),Z2044,Z2044⟩,(R u113 Z2714 113)⟩,⟨⟨Z277,(R (R (R Z4147 u14 14) u29 29) u78 78),Z277,Z277⟩,⟨(R u32 Z1221 32),Z6096,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2203,Z6895,Z2203,Z2203⟩,Z2878⟩,⟨⟨(R u65 Z443 65),Z4791,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1579 32),(R Z6280 u16 16),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u109 Z2327 109),(R Z7314 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5119 u14 14) u26 26) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1874,(R Z6466 u88 88),Z1874,Z1874⟩,⟨(R u49 Z2525 49),(R Z7560 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3572,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z827 u78 78) u96 96),(R (R (R Z5147 u14 14) u29 29) u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u109 Z1936 109),Z6522,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2588 49),(R Z7679 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z163,Z3847,Z163,Z163⟩,⟨(R u92 Z1035 92),Z5972,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2065,(R (R Z6767 u16 16) u88 88),Z2065,Z2065⟩,(R Z2785 u126 126)⟩,⟨⟨Z335,Z4206,Z335,Z335⟩,⟨(R u92 Z1337 92),Z6158,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2235 107),(R Z7026 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z511 u78 78),(R (R Z4909 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6334,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7373 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3653,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z907 u26 26),(R (R Z5179 u14 14) u78 78),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1979,Z6642,Z1979,Z1979⟩,⟨Z2651,Z7833,Z2651,Z2651⟩⟩,⟨⟨Z187,Z3910,Z187,Z187⟩,⟨Z1128,Z6016,Z1128,Z1128⟩,⟨Z2087,(R Z6805 u64 64),Z2087,Z2087⟩,(R u87 Z2828 87)⟩,⟨⟨Z363,Z4480,Z363,Z363⟩,⟨(R u92 Z1389 92),Z6206,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2272 107),(R Z7112 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z5066 u14 14) u78 78),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1780,Z6384,Z1780,Z1780⟩,⟨Z2484,(R Z7393 u16 16),Z2484,Z2484⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z958 u23 23),Z5398,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z2003,Z6682,Z2003,Z2003⟩,(R u124 Z2672 124)⟩,⟨⟨(R u65 Z232 65),(R (R Z4128 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1192 87),(R Z6054 u88 88),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6863,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2859⟩,⟨⟨Z394,(R (R Z4752 u14 14) u78 78),Z394,Z394⟩,⟨(R u124 (R u92 Z1454 92) 124),(R (R Z6246 u16 16) u88 88),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u109 Z2313 109),(R (R Z7237 u64 64) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨Z618,(R (R (R Z5090 u14 14) u22 22) u78 78),Z618,Z618⟩,⟨Z1849,Z6428,Z1849,Z1849⟩,⟨(R u113 Z2512 113),Z7468,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z996,Z5791,Z996,Z996⟩,⟨Z2049,Z6723,Z2049,Z2049⟩,(R u113 Z2726 113)⟩,⟨⟨Z289,(R (R Z4158 u14 14) u78 78),Z289,Z289⟩,⟨(R (R Z1276 u26 26) u29 29),(R Z6106 u16 16),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R u43 Z2212 43),(R (R Z6920 u16 16) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z2888 u88 88)⟩,⟨⟨Z459,(R (R Z4800 u22 22) u26 26),Z459,Z459⟩,⟨Z1610,(R Z6288 u16 16),Z1610,Z1610⟩,⟨(R u45 Z2331 45),(R Z7318 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3241⟩,⟨⟨Z755,(R (R (R Z5123 u14 14) u26 26) u78 78),Z755,Z755⟩,⟨Z1879,(R Z6474 u88 88),Z1879,Z1879⟩,⟨(R u49 Z2530 49),Z7612,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5160 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1956,Z6610,Z1956,Z1956⟩,⟨(R u113 Z2604 113),(R Z7683 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z172,Z3868,Z172,Z172⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z5980,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2069,(R Z6775 u16 16),Z2069,Z2069⟩,Z2792⟩,⟨⟨(R u87 Z342 87),Z4224,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u92 Z1348 92),(R Z6166 u64 64),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2239 107),(R Z7037 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z2997 u126 126)⟩,⟨⟨(R u43 Z531 43),(R (R Z4914 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1743,(R Z6346 u64 64),Z1743,Z1743⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7380 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3660,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z922,(R (R Z5189 u14 14) u78 78),Z922,Z922⟩,⟨Z1985,Z6654,Z1985,Z1985⟩,⟨(R u124 Z2659 124),Z7837,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z191,(R Z4008 u29 29),Z191,Z191⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z6026 u64 64),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2091,(R Z6822 u88 88),Z2091,Z2091⟩,(R u87 Z2833 87)⟩,⟨⟨Z372,(R Z4524 u29 29),Z372,Z372⟩,⟨(R u92 Z1394 92),Z6216,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7152,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u124 (R u92 Z3085 92) 124)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (R Z5073 u14 14) u22 22) u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u43 Z1789 43),Z6392,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2491 49),(R Z7399 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z967 87),(R (R Z5442 u22 22) u26 26),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z2015,Z6690,Z2015,Z2015⟩,Z2681⟩,⟨⟨Z247,(R (R (R Z4132 u14 14) u22 22) u78 78),Z247,Z247⟩,⟨(R (R u87 Z1196 87) u88 88),Z6076,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2155,Z6871,Z2155,Z2155⟩,(R Z2866 u64 64)⟩,⟨⟨(R Z403 u88 88),(R (R (R Z4757 u14 14) u29 29) u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1503,(R Z6262 u16 16),Z1503,Z1503⟩,⟨(R u109 Z2317 109),(R (R Z7295 u16 16) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5095 u14 14) u22 22) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1858,Z6438,Z1858,Z1858⟩,⟨(R u113 Z2516 113),(R Z7488 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1005,Z5818,Z1005,Z1005⟩,⟨Z2053,(R Z6732 u16 16),Z2053,Z2053⟩,(R Z2757 u22 22)⟩,⟨⟨(R Z298 u78 78),(R (R Z4166 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1286,Z6114,Z1286,Z1286⟩,⟨(R u43 Z2222 43),(R Z6934 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2892 u88 88)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4868,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1614,Z6296,Z1614,Z1614⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7327 u16 16),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3260⟩,⟨⟨Z772,(R (R Z5130 u14 14) u78 78),Z772,Z772⟩,⟨Z1884,(R Z6482 u88 88),Z1884,Z1884⟩,⟨(R u113 Z2550 113),(R Z7639 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5166 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1965,Z6624,Z1965,Z1965⟩,⟨(R u113 Z2614 113),Z7797,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z177,Z3880,Z177,Z177⟩,⟨(R u87 Z1071 87),Z6000,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2079,Z6779,Z2079,Z2079⟩,(R Z2810 u23 23)⟩,⟨⟨(R u87 Z346 87),Z4284,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1360,Z6174,Z1360,Z1360⟩,⟨(R u43 Z2244 43),(R Z7062 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u43 Z3019 43)⟩,⟨⟨(R u107 Z548 107),(R (R Z4920 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1768,(R Z6356 u88 88),Z1768,Z1768⟩,⟨Z2475,(R Z7385 u16 16),Z2475,Z2475⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z929,(R Z5221 u22 22),Z929,Z929⟩,⟨Z1989,Z6666,Z1989,Z1989⟩,⟨(R u124 Z2663 124),(R Z7842 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4064 u22 22),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1147 u88 88) u94 94),Z6036,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2095,(R Z6826 u88 88),Z2095,Z2095⟩,Z2843⟩,⟨⟨Z380,Z4596,Z380,Z380⟩,⟨Z1412,Z6226,Z1412,Z1412⟩,⟨(R u45 Z2300 45),(R Z7174 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u124 (R u92 Z3091 92) 124)⟩,⟨⟨(R u92 Z599 92),(R (R Z5079 u14 14) u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u107 Z1818 107),(R Z6402 u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2499 49),(R Z7427 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3415⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨(R u87 Z980 87),(R Z5484 u22 22),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2021,Z6702,Z2021,Z2021⟩,(R u49 Z2700 49)⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z4142 u14 14) u78 78),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u87 Z1200 87),Z6086,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2177,(R Z6883 u64 64),Z2177,Z2177⟩,Z2871⟩,⟨⟨(R u1 Z414 1),(R (R Z4763 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1516 u94 94),(R Z6272 u16 16),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2323 109),(R (R Z7306 u16 16) u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨Z724,(R (R (R Z5101 u14 14) u22 22) u78 78),Z724,Z724⟩,⟨Z1866,(R Z6446 u64 64),Z1866,Z1866⟩,⟨(R u113 Z2521 113),(R Z7510 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3493⟩⟩,⟨⟨⟨Z149,Z3823,Z149,Z149⟩,⟨(R u92 Z1017 92),Z5843,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z2057,Z6743,Z2057,Z2057⟩,Z2772⟩,⟨⟨Z318,(R (R Z4173 u14 14) u78 78),Z318,Z318⟩,⟨Z1296,Z6126,Z1296,Z1296⟩,⟨(R u107 Z2226 107),(R Z6976 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u113 Z2934 113)⟩,⟨⟨Z495,Z4878,Z495,Z495⟩,⟨(R u87 Z1618 87),(R Z6304 u88 88),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z7336 u16 16) u88 88),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,(R u124 Z3295 124)⟩,⟨⟨Z776,(R (R Z5134 u14 14) u78 78),Z776,Z776⟩,⟨Z1888,(R (R Z6490 u64 64) u88 88),Z1888,Z1888⟩,⟨(R u113 Z2554 113),(R Z7669 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3557,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R (R Z5142 u14 14) u29 29) u78 78),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u109 Z1924 109),Z6510,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2575,(R Z7676 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z160,Z3830,Z160,Z160⟩,⟨(R u92 Z1029 92),(R Z5966 u16 16),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2062,(R Z6764 u16 16),Z2062,Z2062⟩,(R Z2782 u126 126)⟩,⟨⟨(R u87 Z329 87),(R (R Z4188 u14 14) u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1306,Z6152,Z1306,Z1306⟩,⟨(R u107 Z2232 107),Z7011,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u62 Z2963 62)⟩,⟨⟨(R Z507 u78 78),(R (R Z4905 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6326,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7341 u16 16) u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z904 u22 22) u26 26),(R (R Z5173 u14 14) u78 78),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1972,Z6634,Z1972,Z1972⟩,⟨Z2641,(R Z7816 u64 64),Z2641,Z2641⟩⟩,⟨⟨Z184,Z3885,Z184,Z184⟩,⟨(R u87 Z1083 87),Z6010,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2084,(R Z6794 u88 88),Z2084,Z2084⟩,Z2821⟩,⟨⟨Z357,(R Z4356 u22 22),Z357,Z357⟩,⟨(R Z1385 u28 28),(R Z6188 u88 88),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2269 107),Z7102,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5062 u14 14) u29 29) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1775,Z6378,Z1775,Z1775⟩,⟨Z2481,(R Z7390 u16 16),Z2481,Z2481⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z934,(R Z5369 u29 29),Z934,Z934⟩,⟨Z1994,Z6676,Z1994,Z1994⟩,⟨(R u124 Z2669 124),(R Z7852 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z226 65),Z4120,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1189 87),Z6048,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2100,Z6857,Z2100,Z2100⟩,Z2852⟩,⟨⟨Z388,Z4720,Z388,Z388⟩,⟨(R u124 (R u92 Z1448 92) 124),(R Z6240 u16 16),(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨(R u45 Z2309 45),(R Z7232 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨(R u92 Z608 92),(R (R Z5084 u14 14) u78 78),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1833,Z6422,Z1833,Z1833⟩,⟨(R u113 Z2509 113),(R Z7432 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3769,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z992,(R Z5733 u29 29),Z992,Z992⟩,⟨Z2046,Z6713,Z2046,Z2046⟩,(R u113 Z2718 113)⟩,⟨⟨Z283,(R (R (R Z4148 u14 14) u29 29) u78 78),Z283,Z283⟩,⟨(R (R Z1224 u22 22) u23 23),(R Z6100 u64 64),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2204,Z6896,Z2204,Z2204⟩,Z2880⟩,⟨⟨(R u65 Z446 65),Z4792,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1582 32),(R Z6282 u16 16),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u109 Z2328 109),(R Z7315 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z751,(R (R (R Z5120 u14 14) u26 26) u78 78),Z751,Z751⟩,⟨Z1875,(R Z6468 u88 88),Z1875,Z1875⟩,⟨(R u49 Z2526 49),(R Z7566 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z828 u96 96),(R (R Z5157 u14 14) u78 78),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1939,Z6526,Z1939,Z1939⟩,⟨(R u49 Z2591 49),(R Z7680 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z164,Z3854,Z164,Z164⟩,⟨(R Z1038 u88 88),Z5974,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2066,(R Z6772 u16 16),Z2066,Z2066⟩,(R Z2786 u126 126)⟩,⟨⟨(R u87 Z336 87),Z4208,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1342,Z6160,Z1342,Z1342⟩,⟨(R u107 Z2236 107),Z7028,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u124 Z2986 124)⟩,⟨⟨Z512,(R (R (R Z4910 u14 14) u29 29) u78 78),Z512,Z512⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6338,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2435,(R (R Z7376 u16 16) u64 64),Z2435,Z2435⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3654,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z908 u22 22) u26 26),(R (R Z5182 u14 14) u78 78),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1980,Z6646,Z1980,Z1980⟩,⟨(R Z2652 u60 60),Z7834,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z188,(R (R Z3978 u14 14) u78 78),Z188,Z188⟩,⟨Z1131,Z6020,Z1131,Z1131⟩,⟨Z2088,Z6812,Z2088,Z2088⟩,(R u87 Z2829 87)⟩,⟨⟨Z365,Z4484,Z365,Z365⟩,⟨(R u92 Z1391 92),Z6208,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2273 107),(R Z7113 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u124 Z3079 124)⟩,⟨⟨(R Z587 u16 16),(R (R Z5067 u14 14) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1781,Z6386,Z1781,Z1781⟩,⟨Z2485,(R (R Z7394 u16 16) u64 64),Z2485,Z2485⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z959 u23 23),Z5404,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2006,Z6684,Z2006,Z2006⟩,Z2673⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4129 u14 14) u22 22) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1193 87),(R Z6056 u88 88),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6864,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2861 u64 64)⟩,⟨⟨Z397,(R (R (R Z4753 u14 14) u22 22) u78 78),Z397,Z397⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z6248 u16 16) u88 88),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u109 Z2314 109),(R Z7292 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u45 Z631 45),(R (R (R (R Z5091 u14 14) u22 22) u29 29) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1850,Z6430,Z1850,Z1850⟩,⟨(R u113 Z2513 113),Z7474,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3799,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z999,Z5792,Z999,Z999⟩,⟨Z2050,Z6725,Z2050,Z2050⟩,Z2731⟩,⟨⟨Z292,(R (R Z4159 u14 14) u78 78),Z292,Z292⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z6108 u16 16),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u43 Z2213 43),(R Z6926 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2889 u88 88)⟩,⟨⟨Z463,(R (R Z4827 u26 26) u29 29),Z463,Z463⟩,⟨Z1611,(R (R Z6290 u16 16) u64 64),Z1611,Z1611⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7319 u16 16) u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3244⟩,⟨⟨Z756,(R (R (R Z5126 u14 14) u26 26) u78 78),Z756,Z756⟩,⟨Z1881,(R Z6476 u88 88),Z1881,Z1881⟩,⟨(R u49 Z2531 49),Z7613,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5161 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1959,Z6616,Z1959,Z1959⟩,⟨(R u113 Z2605 113),(R (R Z7684 u64 64) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z173,Z3873,Z173,Z173⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5984 u88 88),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2076,(R Z6776 u16 16),Z2076,Z2076⟩,Z2795⟩,⟨⟨(R u87 Z343 87),Z4240,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u92 Z1349 92),(R Z6168 u64 64),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2240 107),(R Z7053 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u107 Z542 107),(R (R Z4915 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1754,(R Z6348 u64 64),Z1754,Z1754⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7382 u16 16) u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3671,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z923,(R Z5197 u29 29),Z923,Z923⟩,⟨Z1986,Z6658,Z1986,Z1986⟩,⟨Z2660,Z7838,Z2660,Z2660⟩⟩,⟨⟨Z192,Z4048,Z192,Z192⟩,⟨(R Z1144 u88 88),(R Z6028 u64 64),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2092,(R Z6823 u88 88),Z2092,Z2092⟩,Z2834⟩,⟨⟨(R Z375 u16 16),(R Z4540 u29 29),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u92 Z1395 92),Z6218,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2277 107),Z7158,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨Z592,(R (R (R Z5075 u14 14) u26 26) u78 78),Z592,Z592⟩,⟨(R u43 Z1801 43),Z6394,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2492 49),Z7405,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z968 87),(R (R Z5456 u22 22) u29 29),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z2017,Z6694,Z2017,Z2017⟩,(R u49 Z2682 49)⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R (R Z4138 u14 14) u26 26) u78 78),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R (R u87 Z1197 87) u88 88),Z6078,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2169,Z6872,Z2169,Z2169⟩,Z2867⟩,⟨⟨(R Z404 u88 88),(R (R Z4759 u14 14) u78 78),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1513 u94 94),(R Z6264 u16 16),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2320 109),(R Z7301 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5096 u14 14) u22 22) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1859,Z6440,Z1859,Z1859⟩,⟨(R u113 Z2517 113),(R Z7506 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1008,Z5819,Z1008,Z1008⟩,⟨Z2054,(R Z6736 u88 88),Z2054,Z2054⟩,Z2763⟩,⟨⟨Z300,(R (R Z4168 u14 14) u78 78),Z300,Z300⟩,⟨Z1287,Z6116,Z1287,Z1287⟩,⟨(R u43 Z2223 43),Z6966,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2893⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4871,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u87 Z1615 87),Z6298,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2356 109),(R (R Z7331 u16 16) u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3261⟩,⟨⟨Z773,(R (R Z5131 u14 14) u78 78),Z773,Z773⟩,⟨Z1885,(R Z6484 u88 88),Z1885,Z1885⟩,⟨(R u113 Z2551 113),(R (R Z7666 u64 64) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5167 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1966,(R Z6625 u64 64),Z1966,Z1966⟩,⟨(R u113 Z2616 113),Z7798,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z178,Z3881,Z178,Z178⟩,⟨(R u87 Z1072 87),Z6002,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2080,(R Z6781 u88 88),Z2080,Z2080⟩,Z2815⟩,⟨⟨Z348,Z4312,Z348,Z348⟩,⟨Z1371,Z6178,Z1371,Z1371⟩,⟨(R u43 Z2246 43),(R Z7063 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u107 Z551 107),(R (R Z5057 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1769,Z6358,Z1769,Z1769⟩,⟨Z2477,(R Z7386 u16 16),Z2477,Z2477⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3683,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z930,(R Z5247 u29 29),Z930,Z930⟩,⟨Z1990,(R Z6669 u64 64),Z1990,Z1990⟩,⟨Z2664,Z7843,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z200 1),Z4076,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1185 87),(R Z6038 u16 16),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2096,(R Z6827 u88 88),Z2096,Z2096⟩,Z2844⟩,⟨⟨Z381,Z4620,Z381,Z381⟩,⟨(R u92 Z1441 92),(R Z6230 u64 64),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u45 Z2301 45),(R (R Z7176 u16 16) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u124 (R u92 Z3093 92) 124)⟩,⟨⟨Z602,(R (R Z5080 u14 14) u78 78),Z602,Z602⟩,⟨(R u107 Z1819 107),(R Z6404 u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2505 49),(R Z7428 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z981 87),(R (R Z5599 u26 26) u29 29),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z2022,(R Z6705 u64 64),Z2022,Z2022⟩,(R u113 Z2708 113)⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z4143 u14 14) u78 78),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u32 Z1218 32),Z6090,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2199,(R Z6885 u16 16),Z2199,Z2199⟩,Z2872⟩,⟨⟨(R u65 Z434 65),(R (R Z4764 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1517 u94 94),(R Z6274 u16 16),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2324 109),(R Z7307 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3211⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5115 u14 14) u26 26) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1867,(R Z6450 u88 88),Z1867,Z1867⟩,⟨Z2522,(R (R Z7511 u64 64) u88 88),Z2522,Z2522⟩,Z3495⟩⟩,⟨⟨⟨Z155,Z3825,Z155,Z155⟩,⟨Z1018,Z5956,Z1018,Z1018⟩,⟨Z2058,(R Z6747 u64 64),Z2058,Z2058⟩,Z2773⟩,⟨⟨(R Z321 u23 23),(R (R Z4174 u14 14) u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1299,Z6128,Z1299,Z1299⟩,⟨(R u107 Z2227 107),(R Z6978 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u113 Z2937 113)⟩,⟨⟨Z500,Z4879,Z500,Z500⟩,⟨(R Z1621 u96 96),Z6306,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7337 u16 16) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u124 Z3296 124)⟩,⟨⟨Z808,(R (R Z5137 u14 14) u78 78),Z808,Z808⟩,⟨Z1889,(R (R Z6492 u64 64) u88 88),Z1889,Z1889⟩,⟨(R u113 Z2555 113),(R (R Z7672 u64 64) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3559,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z825 u78 78),(R (R (R Z5143 u14 14) u29 29) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u109 Z1925 109),Z6514,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2576 49),(R (R Z7677 u64 64) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z161,Z3831,Z161,Z161⟩,⟨(R u92 Z1030 92),(R Z5968 u16 16),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2063,(R Z6765 u16 16),Z2063,Z2063⟩,Z2783⟩,⟨⟨(R u87 Z332 87),Z4192,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u92 Z1335 92),Z6154,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2233 107),(R Z7015 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z2970 u26 26) u60 60)⟩,⟨⟨(R Z508 u78 78),(R (R (R Z4906 u14 14) u22 22) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6330,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z905 u22 22) u26 26),(R (R Z5174 u14 14) u78 78),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1975,Z6638,Z1975,Z1975⟩,⟨Z2647,Z7819,Z2647,Z2647⟩⟩,⟨⟨Z185,Z3886,Z185,Z185⟩,⟨Z1093,Z6012,Z1093,Z1093⟩,⟨Z2085,Z6800,Z2085,Z2085⟩,(R u87 Z2822 87)⟩,⟨⟨Z359,(R Z4368 u22 22),Z359,Z359⟩,⟨(R u92 Z1387 92),Z6190,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2270 107),(R Z7110 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u107 Z3041 107)⟩,⟨⟨Z559,(R (R Z5064 u14 14) u78 78),Z559,Z559⟩,⟨Z1778,Z6380,Z1778,Z1778⟩,⟨Z2482,(R (R Z7391 u16 16) u64 64),Z2482,Z2482⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z936,(R Z5372 u29 29),Z936,Z936⟩,⟨Z1995,Z6678,Z1995,Z1995⟩,Z2670⟩,⟨⟨(R u65 Z227 65),(R (R Z4124 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1190 87),Z6050,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2101,Z6858,Z2101,Z2101⟩,Z2853⟩,⟨⟨Z390,(R (R Z4733 u14 14) u78 78),Z390,Z390⟩,⟨(R u124 (R u92 Z1449 92) 124),(R Z6242 u16 16),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u45 Z2310 45),(R Z7233 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u124 Z3099 124)⟩,⟨⟨Z609,(R (R Z5087 u14 14) u78 78),Z609,Z609⟩,⟨Z1837,Z6424,Z1837,Z1837⟩,⟨(R u113 Z2510 113),(R (R Z7433 u64 64) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z993,(R Z5737 u29 29),Z993,Z993⟩,⟨Z2047,(R Z6715 u16 16),Z2047,Z2047⟩,(R u113 Z2719 113)⟩,⟨⟨Z285,(R (R Z4156 u14 14) u78 78),Z285,Z285⟩,⟨Z1254,Z6102,Z1254,Z1254⟩,⟨Z2205,(R Z6900 u64 64),Z2205,Z2205⟩,Z2883⟩,⟨⟨(R u65 Z449 65),Z4794,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1591,(R Z6284 u16 16),Z1591,Z1591⟩,⟨Z2329,(R Z7316 u16 16),Z2329,Z2329⟩,Z3237⟩,⟨⟨Z752,(R (R (R Z5121 u14 14) u26 26) u78 78),Z752,Z752⟩,⟨Z1876,(R Z6470 u88 88),Z1876,Z1876⟩,⟨(R u49 Z2528 49),(R Z7576 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3578,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z829 u78 78) u96 96),(R (R Z5158 u14 14) u78 78),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1943,(R Z6530 u64 64),Z1943,Z1943⟩,⟨(R u113 Z2602 113),(R (R Z7681 u64 64) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z166,Z3861,Z166,Z166⟩,⟨Z1042,Z5976,Z1042,Z1042⟩,⟨Z2067,(R Z6773 u16 16),Z2067,Z2067⟩,Z2787⟩,⟨⟨(R u87 Z340 87),(R Z4212 u29 29),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1343,Z6162,Z1343,Z1343⟩,⟨(R u107 Z2237 107),(R Z7030 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u43 Z519 43),(R (R Z4912 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1731,Z6340,Z1731,Z1731⟩,⟨(R Z2456 u64 64),(R Z7377 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3324⟩⟩,⟨⟨⟨Z35,Z3656,Z35,Z35⟩,⟨Z920,(R (R Z5183 u14 14) u78 78),Z920,Z920⟩,⟨Z1981,Z6648,Z1981,Z1981⟩,⟨(R Z2653 u60 60),Z7835,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z189,(R (R Z3980 u14 14) u78 78),Z189,Z189⟩,⟨Z1140,Z6022,Z1140,Z1140⟩,⟨Z2089,Z6813,Z2089,Z2089⟩,(R u87 Z2831 87)⟩,⟨⟨Z366,Z4512,Z366,Z366⟩,⟨(R u92 Z1392 92),Z6210,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z7117 u64 64) u88 88),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u124 (R u92 Z3082 92) 124)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5069 u14 14) u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1782,Z6388,Z1782,Z1782⟩,⟨Z2486,(R (R Z7396 u16 16) u64 64),Z2486,Z2486⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z960,(R (R Z5431 u22 22) u26 26),Z960,Z960⟩,⟨Z2009,(R Z6686 u64 64),Z2009,Z2009⟩,(R u124 Z2674 124)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4130 u14 14) u22 22) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1194 87),Z6058,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6869,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2864 u64 64)⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4755 u14 14) u26 26) u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u124 (R u92 Z1459 92) 124),(R Z6250 u16 16),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u109 Z2315 109),(R Z7293 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u45 Z633 45),(R (R (R Z5093 u14 14) u22 22) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1853,Z6432,Z1853,Z1853⟩,⟨(R u113 Z2514 113),(R Z7478 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1001,Z5797,Z1001,Z1001⟩,⟨Z2051,Z6726,Z2051,Z2051⟩,Z2734⟩,⟨⟨(R Z294 u78 78),(R (R Z4160 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1281,Z6110,Z1281,Z1281⟩,⟨(R u43 Z2214 43),(R Z6927 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z2890 u88 88)⟩,⟨⟨Z474,(R Z4838 u29 29),Z474,Z474⟩,⟨(R u87 Z1612 87),(R (R Z6292 u16 16) u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2334 45),(R (R Z7320 u16 16) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3246⟩,⟨⟨Z758,(R (R (R Z5127 u14 14) u29 29) u78 78),Z758,Z758⟩,⟨Z1882,(R Z6478 u88 88),Z1882,Z1882⟩,⟨(R u49 Z2532 49),(R Z7632 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5164 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1962,Z6618,Z1962,Z1962⟩,⟨(R u113 Z2612 113),(R (R Z7686 u64 64) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z174,Z3874,Z174,Z174⟩,⟨(R (R Z1068 u23 23) u29 29),Z5986,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2077,(R Z6777 u16 16),Z2077,Z2077⟩,Z2801⟩,⟨⟨Z344,Z4252,Z344,Z344⟩,⟨Z1353,(R Z6170 u16 16),Z1353,Z1353⟩,⟨(R u107 Z2241 107),(R (R Z7056 u16 16) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u43 Z3015 43)⟩,⟨⟨(R u107 Z545 107),(R (R Z4916 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1755,Z6350,Z1755,Z1755⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7383 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z926,(R (R Z5209 u22 22) u26 26),Z926,Z926⟩,⟨Z1987,Z6660,Z1987,Z1987⟩,⟨Z2661,(R Z7839 u64 64),Z2661,Z2661⟩⟩,⟨⟨Z193,(R (R Z4052 u14 14) u78 78),Z193,Z193⟩,⟨(R (R Z1145 u88 88) u94 94),Z6032,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2093,(R Z6824 u88 88),Z2093,Z2093⟩,Z2840⟩,⟨⟨(R Z378 u16 16),(R Z4552 u29 29),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1397,Z6220,Z1397,Z1397⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7159,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u124 Z3089 124)⟩,⟨⟨Z593,(R (R Z5076 u14 14) u78 78),Z593,Z593⟩,⟨(R u43 Z1802 43),(R Z6398 u64 64),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2495 49),Z7406,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z969 87),(R (R Z5458 u22 22) u29 29),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z2018,Z6696,Z2018,Z2018⟩,(R u49 Z2688 49)⟩,⟨⟨(R Z269 u14 14),(R (R (R Z4140 u14 14) u26 26) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R u87 Z1198 87) u88 88),Z6082,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2175,(R Z6873 u64 64),Z2175,Z2175⟩,Z2868⟩,⟨⟨(R Z405 u88 88),(R (R Z4761 u14 14) u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1514 u94 94),(R Z6266 u16 16),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2321 109),(R Z7302 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5097 u14 14) u22 22) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1862,Z6442,Z1862,Z1862⟩,⟨(R u113 Z2518 113),(R Z7507 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3489⟩⟩,⟨⟨⟨Z139,Z3817,Z139,Z139⟩,⟨(R Z1014 u28 28),Z5828,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z2055,Z6740,Z2055,Z2055⟩,Z2764⟩,⟨⟨Z309,(R (R Z4170 u14 14) u78 78),Z309,Z309⟩,⟨Z1290,Z6118,Z1290,Z1290⟩,⟨(R u43 Z2224 43),(R Z6974 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u49 Z2902 49)⟩,⟨⟨Z488,Z4872,Z488,Z488⟩,⟨(R u87 Z1616 87),Z6300,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2357 109),(R (R Z7332 u16 16) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3262⟩,⟨⟨Z774,(R (R Z5132 u14 14) u78 78),Z774,Z774⟩,⟨Z1886,(R Z6486 u88 88),Z1886,Z1886⟩,⟨(R u113 Z2552 113),(R Z7667 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5168 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1967,(R Z6626 u64 64),Z1967,Z1967⟩,⟨(R u113 Z2617 113),Z7803,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z179,Z3882,Z179,Z179⟩,⟨Z1076,Z6006,Z1076,Z1076⟩,⟨Z2081,Z6787,Z2081,Z2081⟩,(R u87 Z2817 87)⟩,⟨⟨Z353,(R Z4324 u22 22),Z353,Z353⟩,⟨(R Z1381 u28 28),Z6182,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2247 43),(R Z7066 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5058 u14 14) u22 22) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1770,Z6370,Z1770,Z1770⟩,⟨Z2478,(R (R Z7387 u16 16) u64 64),Z2478,Z2478⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z931,(R Z5267 u29 29),Z931,Z931⟩,⟨Z1991,(R Z6670 u64 64),Z1991,Z1991⟩,⟨(R u124 Z2665 124),(R Z7845 u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u1 Z206 1),Z4088,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1186 87),(R Z6040 u16 16),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2097,(R (R Z6828 u64 64) u88 88),Z2097,Z2097⟩,Z2846⟩,⟨⟨Z383,Z4624,Z383,Z383⟩,⟨(R u92 Z1442 92),(R Z6234 u16 16),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u45 Z2306 45),(R Z7181 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u124 (R u92 Z3094 92) 124)⟩,⟨⟨(R u92 Z603 92),(R (R Z5081 u14 14) u78 78),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u107 Z1827 107),Z6406,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2506 113),(R Z7429 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z986,(R (R Z5604 u26 26) u29 29),Z986,Z986⟩,⟨Z2032,(R Z6708 u64 64),Z2032,Z2032⟩,(R u113 Z2712 113)⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R (R Z4144 u14 14) u78 78),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R u32 Z1219 32),Z6092,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2201,(R Z6889 u88 88),Z2201,Z2201⟩,Z2874⟩,⟨⟨(R u65 Z437 65),(R (R Z4767 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1572,(R Z6276 u16 16),Z1572,Z1572⟩,⟨(R u109 Z2325 109),(R (R Z7308 u16 16) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z747 u16 16),(R (R (R (R Z5116 u14 14) u26 26) u29 29) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1870,(R Z6452 u88 88),Z1870,Z1870⟩,⟨(R u49 Z2523 49),Z7552,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3496⟩⟩,⟨⟨⟨Z156,Z3826,Z156,Z156⟩,⟨(R u92 Z1023 92),Z5960,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z2059,(R Z6748 u16 16),Z2059,Z2059⟩,Z2776⟩,⟨⟨(R Z323 u23 23),(R (R Z4175 u14 14) u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1301,Z6138,Z1301,Z1301⟩,⟨(R u107 Z2228 107),(R Z6979 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2942⟩,⟨⟨Z501,Z4884,Z501,Z501⟩,⟨(R u32 (R u30 Z1627 30) 32),Z6318,(R u32 (R u30 Z1627 30) 32),(R u32 (R u30 Z1627 30) 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7338 u16 16) u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u124 Z3307 124)⟩,⟨⟨Z810,(R (R (R Z5139 u14 14) u29 29) u78 78),Z810,Z810⟩,⟨Z1890,Z6502,Z1890,Z1890⟩,⟨(R u113 Z2556 113),(R Z7673 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27196 ok27196)
