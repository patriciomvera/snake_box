import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s18801 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 1157532865501102088) (lf 1138821) (lf 1138821)) (node (lf 7583703087) (lf 1107963581577969678) (lf 7583703087) (lf 7583703087)) (lf 16711885015) (lf 3391821)) (node (node (lf 1215997190170869775) (lf 90170759004196) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 104466222637210) (lf 9002956948562189631514) (lf 104466222637210) (lf 104466222637210)) (lf 2105567) (lf 9371648630159615164432)) (node (node (lf 1269787) (lf 6124949611188743929864) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 91267652796454) (lf 117111747322053) (lf 117111747322053)) (lf 8523800663) (lf 6862963500321660567580)) (node (node (lf 98967590576260) (lf 7305658327697637818380) (lf 98967590576260) (lf 98967590576260)) (node (lf 7583965257) (lf 108859839004722) (lf 7583965257) (lf 7583965257)) (lf 3408145) (lf 9371873825534146887724))) (node (node (node (lf 1188989885655154697) (lf 141296640016396) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1378133375436881971) (lf 1107963581578444814) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 999920078253867162) (lf 3514795)) (node (node (lf 9346855575561) (lf 107756703268897) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091061) (lf 90163309264932) (lf 16980091061) (lf 16980091061)) (lf 16174882985) (lf 9371783738148436525072)) (node (node (lf 120407194820747) (lf 7231871349203642138632) (lf 120407194820747) (lf 120407194820747)) (node (lf 1646665) (lf 1107976775717699622) (lf 1646665) (lf 1646665)) (lf 68727731871803) (lf 9298140883638609985564)) (node (node (lf 97318121824421) (lf 1098955282677383180) (lf 97318121824421) (lf 97318121824421)) (node (lf 120410953392339) (lf 891820483325509700) (lf 120410953392339) (lf 120410953392339)) (lf 3522847) (lf 9297996782744185028662))) (node (node (node (lf 10403029131) (lf 1157515274522755098) (lf 10403029131) (lf 10403029131)) (node (lf 135802505322663) (lf 747682207786909722) (lf 135802505322663) (lf 135802505322663)) (lf 14832804045) (lf 3252619)) (node (node (lf 7674638256168252850312) (lf 8187625505) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 17114325175) (lf 891802891139465252) (lf 17114325175) (lf 17114325175)) (lf 17114734767) (lf 6198817661073102192664)) (node (node (lf 12684861581) (lf 945830694041829384) (lf 12684861581) (lf 12684861581)) (node (lf 181424653697099) (lf 7248166954) (lf 181424653697099) (lf 181424653697099)) (lf 14093889002893577273406) (lf 8855274911780210950174)) (node (node (lf 163830319906859) (lf 9076743917160580661260) (lf 163830319906859) (lf 163830319906859)) (node (lf 14832804051) (lf 945864778902487110) (lf 14832804051) (lf 14832804051)) (lf 3391789) (lf 9150566947541339553850))) (node (node (node (lf 112711552835723) (lf 141297579819034) (lf 112711552835723) (lf 112711552835723)) (node (lf 12416622761) (lf 1107970178647736346) (lf 12416622761) (lf 12416622761)) (lf 14967038159) (lf 3441021)) (node (node (lf 116560313385092) (lf 945864778902454305) (lf 116560313385092) (lf 116560313385092)) (node (lf 1548465) (lf 91262820892710) (lf 1548465) (lf 1548465)) (lf 66528305913909) (lf 9371864807339775852568)) (node (node (lf 270361) (lf 1107960283312078856) (lf 270361) (lf 270361)) (node (lf 120960239378572) (lf 115455969345578) (lf 120960239378572) (lf 120960239378572)) (lf 3449251) (lf 8043618178033072422952)) (node (node (lf 103365704188044) (lf 7305658328797149446158) (lf 103365704188044) (lf 103365704188044)) (node (lf 14967038163) (lf 1098993765584617546) (lf 14967038163) (lf 14967038163)) (lf 3195205) (lf 9372081013107238862932)))) (node (node (node (node (lf 11074084997) (lf 1157559253780561928) (lf 11074084997) (lf 11074084997)) (node (lf 7583703081) (lf 9076680867865308987406) (lf 7583703081) (lf 7583703081)) (lf 67626206978075) (lf 3424597)) (node (node (lf 96216999387275) (lf 141298384584742) (lf 96216999387275) (lf 96216999387275)) (node (lf 4094124061) (lf 9076897047244492931098) (lf 4094124061) (lf 4094124061)) (lf 2105565) (lf 7526983229984559317008)) (node (node (lf 3959660571) (lf 6124958618387998687240) (lf 3959660571) (lf 3959660571)) (node (lf 116561655931012) (lf 882796793678037030) (lf 116561655931012) (lf 116561655931012)) (lf 140204310192311) (lf 7527109337371195686940)) (node (node (lf 100617059377319) (lf 9002758782482003574796) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027448521) (lf 135247849668658) (lf 14027448521) (lf 14027448521)) (lf 3408153) (lf 9372080991117006307372))) (node (node (node (lf 92918464454789) (lf 141296640409612) (lf 92918464454789) (lf 92918464454789)) (node (lf 11363716799950966136882) (lf 738675004639838234) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 6241869901) (lf 3309933)) (node (node (lf 44531361898505) (lf 4966400033) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228341807) (lf 1098968476816850980) (lf 4228341807) (lf 4228341807)) (lf 16107765928) (lf 9372026932528314974224)) (node (node (lf 981886983818403978) (lf 9002758780282980319240) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 44535120437257) (lf 9076743931454231822374) (lf 44535120437257) (lf 44535120437257)) (lf 2072701) (lf 6862963501421172195358)) (node (node (lf 97318121824393) (lf 7748515293456293724172) (lf 97318121824393) (lf 97318121824393)) (node (lf 14631485651) (lf 9076689904751377694788) (lf 14631485651) (lf 14631485651)) (lf 3260709) (lf 9371900852629469298742))) (node (node (node (lf 42333143965709) (lf 88521021145114) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655833) (lf 84665751126042) (lf 3825655833) (lf 3825655833)) (lf 14832738461) (lf 3449251)) (node (node (lf 679987) (lf 108860308766770) (lf 679987) (lf 679987)) (node (lf 516157) (lf 9076689887159191650340) (lf 516157) (lf 516157)) (lf 17114456239) (lf 6862900447727854010392)) (node (node (lf 10551960966121102983182) (lf 7748515291257270468616) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 44535388921925) (lf 891820483057057834) (lf 44535388921925) (lf 44535388921925)) (lf 1056895) (lf 9371864810638310735902)) (node (node (lf 24741897609229) (lf 6051225688587089690638) (lf 24741897609229) (lf 24741897609229)) (node (lf 134704738771141) (lf 108859839037510) (lf 134704738771141) (lf 134704738771141)) (lf 3424565) (lf 9372026963314640552008))) (node (node (node (lf 112711552868493) (lf 141297579933722) (lf 112711552868493) (lf 112711552868493)) (node (lf 33539064487979) (lf 7748515301152875118618) (lf 33539064487979) (lf 33539064487979)) (lf 17114587295) (lf 3506559)) (node (node (lf 14429905049) (lf 141301337702474) (lf 14429905049) (lf 14429905049)) (node (lf 1515681) (lf 945847186716180518) (lf 1515681) (lf 1515681)) (lf 139104933028053) (lf 6346391615862070296604)) (node (node (lf 1319065) (lf 9076437672385918910476) (lf 1319065) (lf 1319065)) (node (lf 44535523139599) (lf 891820483057057842) (lf 44535523139599) (lf 44535523139599)) (lf 3383707) (lf 9371756731943835041836)) (node (node (lf 25841409253391) (lf 9076545759876487626766) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804653068487) (lf 1108019656671526986) (lf 135804653068487) (lf 135804653068487)) (lf 3342661) (lf 9298239996915272777818)))) (node (node (node (node (lf 13221601413) (lf 725164211797442572) (lf 13221601413) (lf 13221601413)) (node (lf 11879702673) (lf 9076689875064563744782) (lf 11879702673) (lf 11879702673)) (lf 67626072694811) (lf 3359067)) (node (node (lf 113810124955787) (lf 945847189870624806) (lf 113810124955787) (lf 113810124955787)) (node (lf 4094009373) (lf 7231871364596804927524) (lf 4094009373) (lf 4094009373)) (lf 2105553) (lf 6862963493724590800912)) (node (node (lf 6107160603) (lf 738665108498317320) (lf 6107160603) (lf 6107160603)) (node (lf 5302198343) (lf 891803990651093030) (lf 5302198343) (lf 5302198343)) (lf 139654554370230) (lf 9150422815860589019164)) (node (node (lf 12215238823) (lf 891789696731267084) (lf 12215238823) (lf 12215238823)) (node (lf 16174948557) (lf 1108000964973576242) (lf 16174948557) (lf 16174948557)) (lf 3375389) (lf 9372080992216517935150))) (node (node (node (lf 110511187435657) (lf 1157532865903755278) (lf 110511187435657) (lf 110511187435657)) (node (lf 16443154597) (lf 9076536759274302636058) (lf 16443154597) (lf 16443154597)) (lf 6241820701) (lf 3408241)) (node (node (lf 79724190736521) (lf 141301337702442) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228243487) (lf 90164919943204) (lf 4228243487) (lf 4228243487)) (lf 68727060930605) (lf 6420169582758764707864)) (node (node (lf 10478164982626875817996) (lf 891787497708011528) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 110514274869385) (lf 91267653271590) (lf 110514274869385) (lf 110514274869385)) (lf 114852675792889672658288700) (lf 7895981169550786134046)) (node (node (lf 11342766217) (lf 891789699281633292) (lf 11342766217) (lf 11342766217)) (node (lf 64327672045637) (lf 107760327409732) (lf 64327672045637) (lf 64327672045637)) (lf 3424553) (lf 9372080996614564446262))) (node (node (node (lf 1207006483456327693) (lf 891801247240732698) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 8120639541) (lf 1098962979258712090) (lf 8120639541) (lf 8120639541)) (lf 6376087583) (lf 3187075)) (node (node (lf 14295441541) (lf 141300398112836) (lf 14295441541) (lf 14295441541)) (node (lf 499745) (lf 1107975676206071844) (lf 499745) (lf 499745)) (lf 13577380161132188794928) (lf 8043492068447412797464)) (node (node (lf 10671579279) (lf 9076689871766028861448) (lf 10671579279) (lf 10671579279)) (node (lf 59928551661581) (lf 108856617779242) (lf 59928551661581) (lf 59928551661581)) (lf 2105599) (lf 9150566932148176764958)) (node (node (lf 59926403915789) (lf 6125057700878335901710) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443482325) (lf 945864781586907206) (lf 16443482325) (lf 16443482325)) (lf 3375425) (lf 9298239989218691383372))) (node (node (node (lf 7527046280383705464964) (lf 90163309215777) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 67624193450011) (lf 7748524308352129875994) (lf 67624193450011) (lf 67624193450011)) (lf 761889) (lf 6346364587667236257808)) (node (node (lf 117659959279768) (lf 17247977546) (lf 117659959279768) (lf 117659959279768)) (node (lf 2105505) (lf 91267652730918) (lf 2105505) (lf 2105505)) (lf 138555110105300) (lf 7379409283991684235292)) (node (node (lf 160531650773029) (lf 7305649320498383061004) (lf 160531650773029) (lf 160531650773029)) (node (lf 14027448519) (lf 1098986069003108402) (lf 14027448519) (lf 14027448519)) (lf 3178765) (lf 9298059827641410191404)) (node (node (lf 11879702695) (lf 945833992576647182) (lf 11879702695) (lf 11879702695)) (node (lf 5973385289) (lf 115456909082706) (lf 5973385289) (lf 5973385289)) (lf 3457353) (lf 9372063014101892137072)))) (node (node (node (node (lf 1122313) (lf 1157516373094875148) (lf 1122313) (lf 1122313)) (node (lf 16174686377) (lf 945833994321805326) (lf 16174686377) (lf 16174686377)) (lf 121510733439131) (lf 3408225)) (node (node (lf 927828394321764490) (lf 1098969577201500198) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685107373) (lf 747687705345048612) (lf 12685107373) (lf 12685107373)) (lf 974887) (lf 9371765723749927010320)) (node (node (lf 102815008792731) (lf 7748371176069194350600) (lf 102815008792731) (lf 102815008792731)) (node (lf 117661570236615) (lf 891803993872318502) (lf 117661570236615) (lf 117661570236615)) (lf 16712130805) (lf 8043708243428550230044)) (node (node (lf 31338833158153) (lf 891789696731332620) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 8188166194) (lf 1728595) (lf 1728595)) (lf 3490077) (lf 9298140896832749518900))) (node (node (node (lf 900803498022609028) (lf 1157559254183215118) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11437512784544570728498) (lf 7231871359099246788634) (lf 11437512784544570728498) (lf 11437512784544570728498)) (lf 14832853205) (lf 3506545)) (node (node (lf 114910844559497) (lf 134148203560993) (lf 114910844559497) (lf 114910844559497)) (node (lf 12819325087) (lf 90168141168676) (lf 12819325087) (lf 12819325087)) (lf 1639371844329504812) (lf 7600761203478323494936)) (node (node (lf 10537361549) (lf 1107960283043020808) (lf 10537361549) (lf 10537361549)) (node (lf 14027399365) (lf 107756703334442) (lf 14027399365) (lf 14027399365)) (lf 1153060609204125884) (lf 9297978755151535980574)) (node (node (lf 12416524453) (lf 945832893065281548) (lf 12416524453) (lf 12416524453)) (node (lf 119311307530437) (lf 945863682075279428) (lf 119311307530437) (lf 119311307530437)) (lf 3244331) (lf 9298077849736501100602))) (node (node (node (lf 95117487743115) (lf 141297579540506) (lf 95117487743115) (lf 95117487743115)) (node (lf 12416639157) (lf 84667361804314) (lf 12416639157) (lf 12416639157)) (lf 14967070935) (lf 3309947)) (node (node (lf 14295670917) (lf 1157560357318737988) (lf 14295670917) (lf 14295670917)) (node (lf 1564861) (lf 945846089889234980) (lf 1564861) (lf 1564861)) (lf 1974449) (lf 9371657641756916432920)) (node (node (lf 8191210140627843104910) (lf 945830695786921992) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 121509793800333) (lf 108859839004714) (lf 121509793800333) (lf 121509793800333)) (lf 3187075) (lf 9372026940224896368670)) (node (node (lf 846773498580074636) (lf 9076536752677232869390) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12618104422856315822162) (lf 9076897071433748742214) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3506497) (lf 9372081008709192351820))) (node (node (node (lf 1171471) (lf 1157540563961659428) (lf 1171471) (lf 1171471)) (node (lf 67623924883483) (lf 891797396802551834) (lf 67623924883483) (lf 67623924883483)) (lf 106390194915959185433296928) (lf 6346382602065745772560)) (node (node (lf 1261056277933719577) (lf 141303619682412) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 1459212463857270853) (lf 945847186716246054) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1135043461982617780) (lf 8855148809891132719132)) (node (node (lf 99517145063557) (lf 9076536751577721241612) (lf 99517145063557) (lf 99517145063557)) (node (lf 7583965263) (lf 945864778902454322) (lf 7583965263) (lf 7583965263)) (lf 3162383) (lf 9298077842039919706156)) (node (node (lf 855780697969049742) (lf 78070292037646) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5973286937) (lf 135248118464620) (lf 5973286937) (lf 5973286937)) (lf 3244363) (lf 10805583994))))) (node (node (node (node (node (lf 1130628) (lf 141296371580936) (lf 1130628) (lf 1130628)) (node (lf 3288702993) (lf 78073513263118) (lf 3288702993) (lf 3288702993)) (lf 14564368585) (lf 3440975)) (node (node (lf 1216014782356914191) (lf 141298251022372) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12617998490) (lf 9076743924857162055706) (lf 12617998490) (lf 12617998490)) (lf 1826977) (lf 6346391609265000529936)) (node (node (lf 2080612379) (lf 630578717978099720) (lf 2080612379) (lf 2080612379)) (node (lf 117111747289221) (lf 7305793449980110340134) (lf 117111747289221) (lf 117111747289221)) (lf 140204444672215) (lf 9371720694350722990108)) (node (node (lf 1368103) (lf 747674508923813900) (lf 1368103) (lf 1368103)) (node (lf 5436416017) (lf 115454224449586) (lf 5436416017) (lf 5436416017)) (lf 3440913) (lf 9298122878036193493036))) (node (node (node (lf 1188989886728896521) (lf 141296640294924) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1482805) (lf 9076897040647423164430) (lf 1482805) (lf 1482805)) (lf 122060556427418) (lf 3539297)) (node (node (lf 26939175854093) (lf 141300398063658) (lf 26939175854093) (lf 26939175854093)) (node (lf 12684992669) (lf 891802890870800420) (lf 12684992669) (lf 12684992669)) (lf 16711753897) (lf 8043699229632225706000)) (node (node (lf 837756402579759242) (lf 7305658325498614562824) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 44535120453701) (lf 91267652993062) (lf 44535120453701) (lf 44535120453701)) (lf 69827243499579) (lf 9371927859933582409756)) (node (node (lf 101716168335525) (lf 1107962482066341900) (lf 101716168335525) (lf 101716168335525)) (node (lf 119861130461395) (lf 7748524331441874059332) (lf 119861130461395) (lf 119861130461395)) (lf 3178789) (lf 9298077847537477845046))) (node (node (node (lf 10403045515) (lf 747686059164614682) (lf 10403045515) (lf 10403045515)) (node (lf 16577454263) (lf 9002758790178584969242) (lf 16577454263) (lf 16577454263)) (lf 16980353237) (lf 3375481)) (node (node (lf 7674638256168252833928) (lf 17247977514) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226783) (lf 7748524313849688014884) (lf 12819226783) (lf 12819226783)) (lf 16174932143) (lf 6346391613663047041048)) (node (node (lf 8117414157133615939724) (lf 74774038855688) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 181425459003467) (lf 134148203626538) (lf 181425459003467) (lf 181425459003467)) (lf 17114783935) (lf 9150422816960100646942)) (node (node (lf 163831125213227) (lf 945832895749701644) (lf 163831125213227) (lf 163831125213227)) (node (lf 134704470319301) (lf 108858899513414) (lf 134704470319301) (lf 134704470319301)) (lf 3359023) (lf 9298140900131284402234))) (node (node (node (lf 86321394720901) (lf 1098966830100152346) (lf 86321394720901) (lf 86321394720901)) (node (lf 12416622745) (lf 84670583029786) (lf 12416622745) (lf 12416622745)) (lf 17114587351) (lf 3359103)) (node (node (lf 116560313417860) (lf 945864782056669254) (lf 116560313417860) (lf 116560313417860)) (node (lf 1548449) (lf 882796790993469478) (lf 1548449) (lf 1548449)) (lf 68727329169461) (lf 9372026936926361485336)) (node (node (lf 270353) (lf 639588116256112652) (lf 270353) (lf 270353)) (node (lf 120960037978252) (lf 1098993765584617514) (lf 120960037978252) (lf 120960037978252)) (lf 3482023) (lf 9372026945722454507560)) (node (node (lf 846773498580074636) (lf 7748380186566983991310) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 135804116164807) (lf 1108000964973576266) (lf 135804116164807) (lf 135804116164807)) (lf 3227973) (lf 9372026971011221946454)))) (node (node (node (node (lf 13221568645) (lf 1157560353292206088) (lf 13221568645) (lf 13221568645)) (node (lf 7583703057) (lf 891790796511559694) (lf 7583703057) (lf 7583703057)) (lf 67626341195803) (lf 3473749)) (node (node (lf 113809185431691) (lf 1157532867514368038) (lf 113809185431691) (lf 113809185431691)) (node (lf 8389107771) (lf 1107970178916728858) (lf 8389107771) (lf 8389107771)) (lf 1810593) (lf 7822131135164449013776)) (node (node (lf 6107144219) (lf 693629112224530440) (lf 6107144219) (lf 6107144219)) (node (lf 116561924366468) (lf 9002893904764476096550) (lf 116561924366468) (lf 116561924366468)) (lf 139654621749462) (lf 7600896313666168111132)) (node (node (lf 100067236446375) (lf 9076545758776975998988) (lf 100067236446375) (lf 100067236446375)) (node (lf 16174948559) (lf 8187887666) (lf 16174948559) (lf 16174948559)) (lf 3424537) (lf 8043618181331607306286))) (node (node (node (lf 110510650499205) (lf 725164211931660302) (lf 110510650499205) (lf 110510650499205)) (node (lf 11363716799950966136868) (lf 7305649328194964455450) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 8389369947) (lf 3342701)) (node (node (lf 26939175837705) (lf 17247584298) (lf 26939175837705) (lf 26939175837705)) (node (lf 4228341791) (lf 1107975676205809700) (lf 4228341791) (lf 4228341791)) (lf 16644636840) (lf 9372080975723843518480)) (node (node (lf 981886983952621706) (lf 9076545756577952743432) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 48933166948361) (lf 945847189400862758) (lf 48933166948361) (lf 48933166948361)) (lf 68727732084845) (lf 7379472335485979164702)) (node (node (lf 11879653543) (lf 9076680866765797359628) (lf 11879653543) (lf 11879653543)) (node (lf 1744981) (lf 891820486546735172) (lf 1744981) (lf 1744981)) (lf 3309861) (lf 9298140897932261146678))) (node (node (node (lf 42334217707533) (lf 88521021210650) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639543) (lf 882790193923702810) (lf 8120639543) (lf 8120639543)) (lf 16980353181) (lf 3473785)) (node (node (lf 12147990681) (lf 4966465569) (lf 12147990681) (lf 12147990681)) (node (lf 516153) (lf 891802894360690724) (lf 516153) (lf 516153)) (lf 139654084542638) (lf 7379409281792660979736)) (node (node (lf 10551960982613844549658) (lf 891787497976676360) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 59928551710789) (lf 945863679390810154) (lf 59928551710789) (lf 59928551710789)) (lf 1056893) (lf 8043708244528061857822)) (node (node (lf 59926403964965) (lf 693632411296284686) (lf 59926403964965) (lf 59926403964965)) (node (lf 14564368581) (lf 945864780647383110) (lf 14564368581) (lf 14564368581)) (lf 3359031) (lf 9371900864724097204300))) (node (node (node (lf 112711552966797) (lf 1157516374705487908) (lf 112711552966797) (lf 112711552966797)) (node (lf 67624059232299) (lf 9076680874462378754074) (lf 67624059232299) (lf 67624059232299)) (lf 778329) (lf 3539327)) (node (node (lf 14429905055) (lf 17247862858) (lf 14429905055) (lf 14429905055)) (node (lf 2105529) (lf 91266713206822) (lf 2105529) (lf 2105529)) (lf 139104933028021) (lf 6420178592157042720796)) (node (node (lf 1319057) (lf 7748326142271943819276) (lf 1319057) (lf 1319057)) (node (lf 43435743043599) (lf 107757106135090) (lf 43435743043599) (lf 43435743043599)) (lf 3211529) (lf 9371765739143089799212)) (node (node (lf 34637770743823) (lf 747675611656667150) (lf 34637770743823) (lf 34637770743823)) (node (lf 16577650887) (lf 135248118464586) (lf 16577650887) (lf 16577650887)) (lf 3211591) (lf 9372026973210245202010)))) (node (node (node (node (lf 1351813) (lf 1157509776025010188) (lf 1351813) (lf 1351813)) (node (lf 11879686313) (lf 891790799732785166) (lf 11879686313) (lf 11879686313)) (lf 67626072629275) (lf 3539291)) (node (node (lf 113811198697611) (lf 1157540564095877158) (lf 113811198697611) (lf 113811198697611)) (node (lf 8389107757) (lf 7305658340891777351716) (lf 8389107757) (lf 8389107757)) (lf 1712289) (lf 7527046280379342618640)) (node (node (lf 50031738740763) (lf 738665109035188232) (lf 50031738740763) (lf 50031738740763)) (node (lf 5839069255) (lf 7748524314949199642662) (lf 5839069255) (lf 5839069255)) (lf 113643749955258445950812216) (lf 9297996768450533867548)) (node (node (lf 1384489) (lf 945832893065019404) (lf 1384489) (lf 1384489)) (node (lf 14027432081) (lf 115456908869682) (lf 14027432081) (lf 14027432081)) (lf 3391773) (lf 9371765743541136310324))) (node (node (node (lf 110512261177481) (lf 141296774234126) (lf 110512261177481) (lf 110512261177481)) (node (lf 1098981675520925860) (lf 738675009471676442) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 8389369933) (lf 3441009)) (node (node (lf 97316511015049) (lf 7248101409) (lf 97316511015049) (lf 97316511015049)) (node (lf 8523341855) (lf 945846087204618276) (lf 8523341855) (lf 8523341855)) (lf 62129722466349) (lf 6862891440528599253016)) (node (node (lf 10478164998020239958042) (lf 945830694041763848) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 14027399367) (lf 9076897053841562697766) (lf 14027399367) (lf 14027399367)) (lf 114852675792889672121417788) (lf 6862972508620426952734)) (node (node (lf 97318121808009) (lf 9002902897670079692812) (lf 97318121808009) (lf 97318121808009)) (node (lf 12544200349672429731908) (lf 945863681135755332) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3506473) (lf 8043681238323460374586))) (node (node (node (lf 1207006484530069517) (lf 1157533966220705818) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3825541145) (lf 1107970178647670810) (lf 3825541145) (lf 3825541145)) (lf 6376054815) (lf 3219847)) (node (node (lf 14295670937) (lf 1157540566109143108) (lf 14295670937) (lf 14295670937)) (node (lf 466977) (lf 90168141365284) (lf 466977) (lf 466977)) (lf 1657395039200477232) (lf 8855148807692109463576)) (node (node (lf 12819095707) (lf 891787501197901832) (lf 12819095707) (lf 12819095707)) (node (lf 100344237589254090412032012) (lf 945864778902454314) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2105597) (lf 9298140884738121613342)) (node (node (lf 90673421238059478307602444) (lf 738668407570071566) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16443416773) (lf 1098987168515063878) (lf 16443416773) (lf 16443416773)) (lf 3408193) (lf 9372026965513663807564))) (node (node (node (lf 7527046286980976582794) (lf 1157532867380150308) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 32439015923739) (lf 891797395863027738) (lf 32439015923739) (lf 32439015923739)) (lf 729169) (lf 6420151563962208682000)) (node (node (lf 14362787992) (lf 141301337915474) (lf 14362787992) (lf 14362787992)) (node (lf 9445588753034933305504) (lf 882796790993535014) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 138555110105268) (lf 7600770212876601507868)) (node (node (lf 160532187643941) (lf 738667309669056524) (lf 160532187643941) (lf 160532187643941)) (node (lf 13893165199) (lf 1107993268392067122) (lf 13893165199) (lf 13893165199)) (lf 3244301) (lf 8043699245025388494892)) (node (node (lf 105015105872015) (lf 1107963581577904142) (lf 105015105872015) (lf 105015105872015)) (node (lf 8120901717) (lf 9076897078030818508882) (lf 8120901717) (lf 8120901717)) (lf 3490121) (lf 9372081028500401651824)))) (node (node (node (node (lf 22541666230281) (lf 141296639754252) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686353) (lf 9002956941965119864846) (lf 16174686353) (lf 16174686353)) (lf 122610245066907) (lf 3440993)) (node (node (lf 927837191354318991) (lf 1157559255793827878) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685107357) (lf 9002758795676143108132) (lf 12685107357) (lf 12685107357)) (lf 581671) (lf 7527109330774125920272)) (node (node (lf 102814874558603) (lf 9076536749378697986056) (lf 102814874558603) (lf 102814874558603)) (node (lf 13826064583) (lf 945847186716442662) (lf 13826064583) (lf 13826064583)) (lf 9445854497302812229816) (lf 8043744272225569259548)) (node (node (lf 89462576903014139050622984) (lf 76970780409868) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 6107603027) (lf 1108019656671526962) (lf 6107603027) (lf 6107603027)) (lf 3522845) (lf 9372026952319524274228))) (node (node (node (lf 900812294115631236) (lf 141296774627342) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12416639143) (lf 7305658335394219212826) (lf 12416639143) (lf 12416639143)) (lf 14832853197) (lf 3228021)) (node (node (lf 6493974569610265067656) (lf 141303619682346) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 17114325179) (lf 7305793448880598712356) (lf 17114325179) (lf 17114325179)) (lf 1639378441399271468) (lf 7895909108658213191704)) (node (node (lf 12684861595) (lf 882780298319118344) (lf 12684861595) (lf 12684861595)) (node (lf 13490495625) (lf 108856349179946) (lf 13490495625) (lf 13490495625)) (lf 140754468700348) (lf 9371765731446508404766)) (node (node (lf 11342749833) (lf 1107962482066538508) (lf 11342749833) (lf 11342749833)) (node (lf 134704738771155) (lf 1107993268392394820) (lf 134704738771155) (lf 134704738771155)) (lf 3260715) (lf 8043708259921224646714))) (node (node (node (lf 112709673787531) (lf 945844442769276954) (lf 112709673787531) (lf 112709673787531)) (node (lf 12416639145) (lf 945840589646479386) (lf 12416639145) (lf 12416639145)) (lf 14967070927) (lf 3375485)) (node (node (lf 98966516727940) (lf 141300398506052) (lf 98966516727940) (lf 98966516727940)) (node (lf 1564849) (lf 1107975676206350372) (lf 1564849) (lf 1564849)) (lf 2007157) (lf 7527046284777389129752)) (node (node (lf 1318945) (lf 9002956938666584981512) (lf 1318945) (lf 1318945)) (node (lf 120960239378628) (lf 115454224449578) (lf 120960239378628) (lf 120960239378628)) (lf 3252619) (lf 9298275992726942973982)) (node (node (lf 103365905588388) (lf 747675606287958030) (lf 103365905588388) (lf 103365905588388)) (node (lf 14564384979) (lf 1098987168917782598) (lf 14564384979) (lf 14564384979)) (lf 3522881) (lf 9372081009808703979598))) (node (node (node (lf 25840603766799) (lf 141298250907684) (lf 25840603766799) (lf 25840603766799)) (node (lf 94905178124558541550665754) (lf 945840589646675994) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1827037) (lf 6862891436130552741904)) (node (node (lf 10330573028833030774792) (lf 141303753916524) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 178125984563269) (lf 91266713272358) (lf 178125984563269) (lf 178125984563269)) (lf 2023543) (lf 9150296715071022415900)) (node (node (lf 810742502202318980) (lf 747674506776330252) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5436465169) (lf 108858899480626) (lf 5436465169) (lf 5436465169)) (lf 3211535) (lf 9371864818334892130348)) (node (node (lf 3288719405) (lf 945833992576712718) (lf 3288719405) (lf 3288719405)) (lf 8120901657) (lf 3260747) (lf 1157502079175065608))))) (node (node (node (node (node (lf 9463472261) (lf 1157540562082611208) (lf 9463472261) (lf 9463472261)) (node (lf 7583703085) (lf 7305793436785970806798) (lf 7583703085) (lf 7583703085)) (lf 1794139) (lf 3277139)) (node (node (lf 1216014783430656015) (lf 91262283989025) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12752216218) (lf 945840592331096090) (lf 12752216218) (lf 12752216218)) (lf 1810649) (lf 6641539514444890226704)) (node (node (lf 32437673631771) (lf 7305541231908302716936) (lf 32437673631771) (lf 32437673631771)) (node (lf 116561924391109) (lf 882796791396335654) (lf 116561924391109) (lf 116561924391109)) (lf 140204444672183) (lf 6715398554930970476572)) (node (node (lf 3154452519) (lf 7748380185467472363532) (lf 3154452519) (lf 3154452519)) (node (lf 7583965201) (lf 7248363570) (lf 7583965201) (lf 7583965201)) (lf 3457297) (lf 9298140892434703007788))) (node (node (node (lf 1188989886728962057) (lf 1157559254048997388) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 64324987412517) (lf 1107963581846962190) (lf 64324987412517) (lf 64324987412517)) (lf 120960977617050) (lf 3178861)) (node (node (lf 44531361898509) (lf 108856349114401) (lf 44531361898509) (lf 44531361898509)) (node (lf 16980091053) (lf 90164919877668) (lf 16980091053) (lf 16980091053)) (lf 16644964552) (lf 9371864802941729341456)) (node (node (lf 981871590655615114) (lf 747672309900558344) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 48933166964805) (lf 945847188461338662) (lf 48933166964805) (lf 48933166964805)) (lf 1702428837122097210) (lf 9372026939125384740892)) (node (node (lf 92919941079177) (lf 76974001635340) (lf 92919941079177) (lf 92919941079177)) (node (lf 14363033811) (lf 891820485607211076) (lf 14363033811) (lf 14363033811)) (lf 3195173) (lf 9371864823832450269238))) (node (node (node (lf 1155085) (lf 1157516374034399258) (lf 1155085) (lf 1155085)) (node (lf 16577388711) (lf 9076545766473557393434) (lf 16577388711) (lf 16577388711)) (lf 14832803997) (lf 3408249)) (node (node (lf 417819) (lf 141300398063666) (lf 417819) (lf 417819)) (node (lf 17114325167) (lf 891802893421166628) (lf 17114325167) (lf 17114325167)) (lf 2089167) (lf 6420178589958019465240)) (node (node (lf 34636696870927) (lf 1098953083654127624) (lf 34636696870927) (lf 34636696870927)) (node (lf 181425459019851) (lf 135247849472042) (lf 181425459019851) (lf 181425459019851)) (lf 1153061708849987774) (lf 9297996769550045495326)) (node (node (lf 163831125229611) (lf 1107962482066817036) (lf 163831125229611) (lf 163831125229611)) (node (lf 14295916741) (lf 1098987168514785350) (lf 14295916741) (lf 14295916741)) (lf 3277107) (lf 9371927876426256826426))) (node (node (node (lf 95118293082253) (lf 1157559254988521498) (lf 95118293082253) (lf 95118293082253)) (node (lf 16711622825) (lf 7305793443383040573466) (lf 16711622825) (lf 16711622825)) (lf 14967038111) (lf 3383707)) (node (node (lf 12282224793) (lf 141300532609094) (lf 12282224793) (lf 12282224793)) (node (lf 2105533) (lf 891803990382428198) (lf 2105533) (lf 2105533)) (lf 1675407239156768852) (lf 9372080980121890029592)) (node (node (lf 1319071) (lf 7305550241306580729868) (lf 1319071) (lf 1319071)) (node (lf 990906280989720716) (lf 1108000964973576234) (lf 990906280989720716) (lf 990906280989720716)) (lf 3514795) (lf 9372080988917983051816)) (node (node (lf 1433647) (lf 747675610717143054) (lf 1433647) (lf 1433647)) (node (lf 14430134471) (lf 115456908869706) (lf 14430134471) (lf 14430134471)) (lf 3260741) (lf 9298276023513268551766)))) (node (node (node (node (lf 1155205) (lf 639588115115261964) (lf 1155205) (lf 1155205)) (node (lf 11879702701) (lf 7748524301755060109326) (lf 11879702701) (lf 11879702701)) (lf 67626072694859) (lf 3539285)) (node (node (lf 113811198713999) (lf 141298384846886) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094074909) (lf 747687700915863588) (lf 4094074909) (lf 4094074909)) (lf 2105561) (lf 8043492064049366286352)) (node (node (lf 50031738724379) (lf 693629112761401352) (lf 50031738724379) (lf 50031738724379)) (node (lf 1630279) (lf 9076680881059448520742) (lf 1630279) (lf 1630279)) (lf 139654621749430) (lf 8043618171436002656284)) (node (node (lf 11678318759) (lf 747674512145039372) (lf 11678318759) (lf 11678318759)) (node (lf 14027448465) (lf 115455969345586) (lf 14027448465) (lf 14027448465)) (lf 3473689) (lf 9298077843139431333934))) (node (node (node (lf 110512261111941) (lf 1157515273717448718) (lf 110512261111941) (lf 110512261111941)) (node (lf 12416622757) (lf 7748371185964799000602) (lf 12416622757) (lf 12416622757)) (lf 6241869853) (lf 3285391)) (node (node (lf 82209907429036952849072140) (lf 115454224187425) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8523341883) (lf 882795691481907236) (lf 8523341883) (lf 8523341883)) (lf 136355549610152) (lf 5829873772398985314328)) (node (node (lf 1286173) (lf 747672313121783816) (lf 1286173) (lf 1286173)) (node (lf 12101460473106039095304) (lf 1098969576329019430) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 68727732019293) (lf 7527046288075924013086)) (node (node (lf 101716168335497) (lf 891789696999931916) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327135158341) (lf 945863679390859332) (lf 64327135158341) (lf 64327135158341)) (lf 3326245) (lf 9372026953419035902006))) (node (node (node (lf 42334217805837) (lf 882790193923629082) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825639465) (lf 891797393312661530) (lf 3825639465) (lf 3825639465)) (lf 6376087639) (lf 3506553)) (node (node (lf 14295474329) (lf 141301337702450) (lf 14295474329) (lf 14295474329)) (node (lf 516145) (lf 945846087204814884) (lf 516145) (lf 516145)) (lf 1974385) (lf 7526983234382605828120)) (node (node (lf 86441664369572614550798350) (lf 7748524298456525225992) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 42336231399437) (lf 1107993268392067114) (lf 42336231399437) (lf 42336231399437)) (lf 1056889) (lf 9298086841542593069086)) (node (node (lf 33538124898317) (lf 7305604285601620901902) (lf 33538124898317) (lf 33538124898317)) (node (lf 134705007206597) (lf 9002956972751445442630) (lf 134705007206597) (lf 134705007206597)) (lf 3359035) (lf 8855419052257054507084))) (node (node (node (lf 6346382602072256233604) (lf 90162772344865) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 67624059232283) (lf 882790197547794458) (lf 67624059232283) (lf 67624059232283)) (lf 778273) (lf 5756068777307456864272)) (node (node (lf 12215107736) (lf 141303753916490) (lf 12215107736) (lf 12215107736)) (node (lf 1450145) (lf 1098969576328478758) (lf 1450145) (lf 1450145)) (lf 136905641074869) (lf 6641539521041959993372)) (node (node (lf 1351717) (lf 6125057699778824273932) (lf 1351717) (lf 1351717)) (node (lf 52232104534031) (lf 945863679390810162) (lf 52232104534031) (lf 52232104534031)) (lf 3293449) (lf 7527109346167288709164)) (node (node (lf 11142112670088899641358) (lf 78068681359374) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 9076798002144061571270) (lf 1098993765584830546) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293511) (lf 9298276025712291807322)))) (node (node (node (node (lf 1613957) (lf 738678858970333196) (lf 1613957) (lf 1613957)) (node (lf 11879686289) (lf 945833992576909326) (lf 11879686289) (lf 11879686289)) (lf 104576584825608357357961242) (lf 3318163)) (node (node (lf 113811198828687) (lf 141298385125414) (lf 113811198828687) (lf 113811198828687)) (node (lf 8389107741) (lf 747687703063347236) (lf 8389107741) (lf 8389107741)) (lf 9445732885817342951584) (lf 8043555114444149587984)) (node (node (lf 6107389979) (lf 7305649318299359805448) (lf 6107389979) (lf 6107389979)) (node (lf 1468220762757857351) (lf 891803992932794406) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 13872528070710259286072) (lf 9371783744745506291740)) (node (node (lf 22542605918217) (lf 1107962482066276364) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399313) (lf 134148204101682) (lf 14027399313) (lf 14027399313)) (lf 3440925) (lf 8043618184630142189620))) (node (node (node (lf 110512261243017) (lf 1157540562485264398) (lf 110512261243017) (lf 110512261243017)) (node (lf 1499191) (lf 747682203357724698) (lf 1499191) (lf 1499191)) (lf 6241755165) (lf 3457393)) (node (node (lf 114908697059465) (lf 10805411882) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819325111) (lf 90167201644580) (lf 12819325111) (lf 12819325111)) (lf 68726792233005) (lf 7379400274593406222360)) (node (node (lf 85837127663781805736280076) (lf 74774038790152) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14564270279) (lf 1098969576731738150) (lf 14564270279) (lf 14564270279)) (lf 140754468896988) (lf 8043564129339985739806)) (node (node (lf 11879653541) (lf 9076689873965052117004) (lf 11879653541) (lf 11879653541)) (node (lf 12544308438262711230546) (lf 9002956971651933814852) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3162411) (lf 8043699252721969889338))) (node (node (node (lf 1207006484530167821) (lf 84667361665050) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8120639529) (lf 882790193923768346) (lf 8120639529) (lf 8120639529)) (lf 6375989279) (lf 3244411)) (node (node (lf 14295474309) (lf 141300398391364) (lf 14295474309) (lf 14295474309)) (node (lf 401441) (lf 945846088949710884) (lf 401441) (lf 401441)) (lf 13577380161132188794928) (lf 9150296712871999160344)) (node (node (lf 122606218076303) (lf 945830694042025992) (lf 122606218076303) (lf 122606218076303)) (node (lf 100344827939109294114897932) (lf 108858899480618) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2105593) (lf 9371927861033094037534)) (node (node (lf 97318390243469) (lf 7305649321597894688782) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406084) (lf 1107994367904022598) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3440961) (lf 9298276018015710412876))) (node (node (node (lf 7527046286980775231620) (lf 1157533966891794468) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 67623924949035) (lf 9002902905366661087258) (lf 67623924949035) (lf 67623924949035)) (lf 729121) (lf 6862873421732043227152)) (node (node (lf 14362787998) (lf 1157559258746617938) (lf 14362787998) (lf 14362787998)) (node (lf 1613893) (lf 891803990382493734) (lf 1613893) (lf 1613893)) (lf 136355885252788) (lf 7895918118056491204636)) (node (node (lf 160532187676709) (lf 7748371178268217606156) (lf 160532187676709) (lf 160532187676709)) (node (lf 999913480378695822) (lf 107760327360562) (lf 999913480378695822) (lf 999913480378695822)) (lf 3293453) (lf 8855355984270085161004)) (node (node (lf 12819226791) (lf 882783596854001678) (lf 12819226791) (lf 12819226791)) (node (lf 5973385241) (lf 1098993765987549266) (lf 5973385241) (lf 5973385241)) (lf 3162443) (lf 9372081032898448162936)))) (node (node (node (node (lf 40133852274697) (lf 882794047046451212) (lf 40133852274697) (lf 40133852274697)) (node (lf 3691421747) (lf 9076743918260092289038) (lf 3691421747) (lf 3691421747)) (lf 122060556427474) (lf 3473761)) (node (node (lf 927837191354310794) (lf 141298385240102) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685058221) (lf 9076545771971115532324) (lf 12685058221) (lf 12685058221)) (lf 16712081609) (lf 8043618164838932889616)) (node (node (lf 120407060603019) (lf 747672307753074696) (lf 120407060603019) (lf 120407060603019)) (node (lf 14362935495) (lf 91266713468966) (lf 14362935495) (lf 14362935495)) (lf 69827377979483) (lf 8855419025868775440412)) (node (node (lf 10920724719606218145800) (lf 945832893065084940) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 6107619411) (lf 134148606820402) (lf 6107619411) (lf 6107619411)) (lf 3359007) (lf 9372080995515052818484))) (node (node (node (lf 900812294652502148) (lf 738675003700289562) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 135802102669479) (lf 747682205505208346) (lf 135802102669479) (lf 135802102669479)) (lf 16980353243) (lf 3277173)) (node (node (lf 7674566190327676371080) (lf 135247849406497) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819292335) (lf 7748515306650433257508) (lf 12819292335) (lf 12819292335)) (lf 2089201) (lf 8043483061248158040088)) (node (node (lf 14832345243) (lf 891787497708077064) (lf 14832345243) (lf 14832345243)) (node (lf 7969930299079227113608) (lf 4966465578) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 2089087) (lf 7600896314765679738910)) (node (node (lf 6789194545579406164104) (lf 945832894810177548) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 121510330785989) (lf 9076897070334237114436) (lf 121510330785989) (lf 121510330785989)) (lf 3309867) (lf 8043735281518988918842))) (node (node (node (lf 95118293049483) (lf 1157540563290570778) (lf 95118293049483) (lf 95118293049483)) (node (lf 12416639129) (lf 84669643505690) (lf 12416639129) (lf 12416639129)) (lf 17114587355) (lf 3391869)) (node (node (lf 116558702772356) (lf 108856617779233) (lf 116558702772356) (lf 116558702772356)) (node (lf 1564833) (lf 9076897052742051069988) (lf 1564833) (lf 1564833)) (lf 68727597867093) (lf 9371765728147973521432)) (node (node (lf 270367) (lf 945830696726446088) (lf 270367) (lf 270367)) (node (lf 990906280989720716) (lf 134148203823146) (lf 990906280989720716) (lf 990906280989720716)) (lf 3350935) (lf 9372080983420424912926)) (node (node (lf 96768634421388) (lf 747675606824828942) (lf 96768634421388) (lf 96768634421388)) (node (lf 14564384967) (lf 1107994368172539974) (lf 14564384967) (lf 14564384967)) (lf 3547567) (lf 9298140914424935563348))) (node (node (node (lf 43432789811215) (lf 1157559255659610148) (lf 43432789811215) (lf 43432789811215)) (node (lf 104466222637210) (lf 1107970178647932954) (lf 104466222637210) (lf 104466222637210)) (lf 1827033) (lf 7526974222785304559632)) (node (node (lf 10330573028833030774792) (lf 17247977580) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 178126521434181) (lf 1098969576328544294) (lf 178126521434181) (lf 178126521434181)) (lf 8523817079) (lf 9297870667660967264284)) (node (node (lf 94569275629700) (lf 747674507313201164) (lf 94569275629700) (lf 94569275629700)) (node (lf 7583965261) (lf 1098987168514752562) (lf 7583965261) (lf 7583965261)) (lf 3293455) (lf 8855364991469339918380)) (node (node (lf 3288719401) (lf 78072573739022) (lf 3288719401) (lf 3288719401)) (lf 14564384981) (lf 3293515) (lf 1157516372826439688))))) (node (node (node (node (node (lf 1122437) (lf 141296371859464) (lf 1122437) (lf 1122437)) (node (lf 3288670225) (lf 7748515294555805351950) (lf 3288670225) (lf 3288670225)) (lf 67626206978123) (lf 3391829)) (node (node (lf 87420906365067) (lf 91270269976614) (lf 87420906365067) (lf 87420906365067)) (node (lf 4094124085) (lf 1107970178648211482) (lf 4094124085) (lf 4094124085)) (lf 1810641) (lf 6862900443329807499280)) (node (node (lf 50029859676187) (lf 7748263089678137262088) (lf 50029859676187) (lf 50029859676187)) (node (lf 112163609419908) (lf 7748515307749944885286) (lf 112163609419908) (lf 112163609419908)) (lf 136905775308983) (lf 9371765730346996776988)) (node (node (lf 1324087980348211239) (lf 747674511205515276) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14027448525) (lf 134148203823154) (lf 14027448525) (lf 14027448525)) (lf 3490065) (lf 9372026947921477763116))) (node (node (node (lf 84122371432581) (lf 1157560353560641548) (lf 84122371432581) (lf 84122371432581)) (node (lf 64325524299813) (lf 6125057707475405668378) (lf 64325524299813) (lf 64325524299813)) (lf 122060489244826) (lf 3244397)) (node (node (lf 26939175854089) (lf 141300532297770) (lf 26939175854089) (lf 26939175854089)) (node (lf 16980091037) (lf 945846087204552740) (lf 16980091037) (lf 16980091037)) (lf 16644964520) (lf 9298086833846011674640)) (node (node (lf 981886983952629915) (lf 7748380183268449107976) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 40136939708425) (lf 9002956955159259398182) (lf 40136939708425) (lf 40136939708425)) (lf 1702429936633724986) (lf 9372080982320913285148)) (node (node (lf 11342766245) (lf 7305793435686459179020) (lf 11342766245) (lf 11342766245)) (node (lf 14631469267) (lf 9002902928456405270596) (lf 14631469267) (lf 14631469267)) (lf 3227941) (lf 9371873831031705026614))) (node (node (node (lf 24740957921293) (lf 84665214181402) (lf 24740957921293) (lf 24740957921293)) (node (lf 1107989974287311014) (lf 747682208726433818) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 16980353229) (lf 3424633)) (node (node (lf 679963) (lf 108856349179937) (lf 679963) (lf 679963)) (node (lf 17114325151) (lf 9002902910864219226148) (lf 17114325151) (lf 17114325151)) (lf 2089135) (lf 6641539518842936737816)) (node (node (lf 52231030431771) (lf 1107960283043086344) (lf 52231030431771) (lf 52231030431771)) (node (lf 1679437) (lf 8187691050) (lf 1679437) (lf 1679437)) (lf 2105473) (lf 9371783745845017919518)) (node (node (lf 1417261) (lf 9076897039547911536652) (lf 1417261) (lf 1417261)) (node (lf 16443416787) (lf 1107994367903744070) (lf 16443416787) (lf 16443416787)) (lf 3391797) (lf 9372026955618059157562))) (node (node (node (lf 112710479126669) (lf 88521021800474) (lf 112710479126669) (lf 112710479126669)) (node (lf 1531963) (lf 882790194326568986) (lf 1531963) (lf 1531963)) (lf 14966972575) (lf 3441023)) (node (node (lf 14429708441) (lf 141300532723782) (lf 14429708441) (lf 14429708441)) (node (lf 1515697) (lf 91264431505446) (lf 1515697) (lf 1515697)) (lf 1675407238955171892) (lf 6198817663272125448220)) (node (node (lf 1319069) (lf 7748272099076415275020) (lf 1319069) (lf 1319069)) (node (lf 1695823) (lf 115456908869674) (lf 1695823) (lf 1695823)) (lf 3547567) (lf 9150395803058917769260)) (node (node (lf 26941189349391) (lf 9002758783581515202574) (lf 26941189349391) (lf 26941189349391)) (node (lf 16577650899) (lf 135247849947210) (lf 16577650899) (lf 16577650899)) (lf 3293509) (lf 9372081014206750490710)))) (node (node (node (node (lf 11074117765) (lf 693631310643806220) (lf 11074117765) (lf 11074117765)) (node (lf 11879702697) (lf 9002902898769591320590) (lf 11879702697) (lf 11879702697)) (lf 50033349713947) (lf 3424599)) (node (node (lf 96217938911371) (lf 945847186716147745) (lf 96217938911371) (lf 96217938911371)) (node (lf 8389107765) (lf 747687701452734500) (lf 8389107765) (lf 8389107765)) (lf 1777825) (lf 9297870661063897497616)) (node (node (lf 3959676955) (lf 6125057697579801018376) (lf 3959676955) (lf 3959676955)) (node (lf 47834058006599) (lf 882796794617561126) (lf 47834058006599) (lf 47834058006599)) (lf 1144050661371592886) (lf 8855274910680699322396)) (node (node (lf 12215189671) (lf 76969169731596) (lf 12215189671) (lf 12215189671)) (node (lf 14027432137) (lf 1098993765584617522) (lf 14027432137) (lf 14027432137)) (lf 3490073) (lf 9372026949020989390894))) (node (node (node (lf 92919001391241) (lf 141296773971982) (lf 92919001391241) (lf 92919001391241)) (node (lf 12685058213) (lf 738675008532152346) (lf 12685058213) (lf 12685058213)) (lf 8389369941) (lf 3375473)) (node (node (lf 82209907429036952849055752) (lf 115457378631722) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228309023) (lf 891802890870865956) (lf 4228309023) (lf 4228309023)) (lf 68727060930637) (lf 6346382606463792283672)) (node (node (lf 10478020867438799962124) (lf 74770146476040) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13490512069) (lf 1107976775717978150) (lf 13490512069) (lf 13490512069)) (lf 68727329366077) (lf 7600833264370896437278)) (node (node (lf 12416524455) (lf 7748524300655548481548) (lf 12416524455) (lf 12416524455)) (node (lf 64327403610181) (lf 1107993268392116292) (lf 64327403610181) (lf 64327403610181)) (lf 3211559) (lf 9372062982216054931510))) (node (node (node (lf 1206988891270283277) (lf 882794047985975322) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 3825639449) (lf 945840589646413850) (lf 3825639449) (lf 3825639449)) (lf 6376087631) (lf 3539321)) (node (node (lf 12147957893) (lf 17247862834) (lf 12147957893) (lf 12147957893)) (node (lf 516129) (lf 90167201841188) (lf 516129) (lf 516129)) (lf 1657395039200706608) (lf 7600770210677578252312)) (node (node (lf 10551960982613844549646) (lf 9002902895471056437256) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 59928551710733) (lf 107760327360554) (lf 59928551710733) (lf 59928551710733)) (lf 1056881) (lf 8855419026968287068190)) (node (node (lf 59926403964941) (lf 7748326143371455447054) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832804037) (lf 9076743949046417866822) (lf 14832804037) (lf 14832804037)) (lf 3350935) (lf 9298140910026889052236))) (node (node (node (lf 7526974222789667537028) (lf 141298250367012) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 67624193450035) (lf 891797393581326362) (lf 67624193450035) (lf 67624193450035)) (lf 761937) (lf 5829855753602429288464)) (node (node (lf 14362591384) (lf 8187887649) (lf 14362591384) (lf 14362591384)) (node (lf 2105521) (lf 1107976775717437478) (lf 2105521) (lf 2105521)) (lf 139104664330421) (lf 6862900449926877265948)) (node (node (lf 29140078370853) (lf 738667308058443788) (lf 29140078370853) (lf 29140078370853)) (node (lf 12322848423588720590862) (lf 107759387836466) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 3326217) (lf 8043618180232095678508)) (node (node (lf 97318524477583) (lf 891790796242894862) (lf 97318524477583) (lf 97318524477583)) (node (lf 8120901719) (lf 1108000964973789266) (lf 8120901719) (lf 8120901719)) (lf 3424585) (lf 9372081016405773746266)))) (node (node (node (node (lf 13221798021) (lf 1157515273583230988) (lf 13221798021) (lf 13221798021)) (node (lf 11879653521) (lf 1107963581578166286) (lf 11879653521) (lf 11879653521)) (lf 104576584825608357357895706) (lf 3375457)) (node (node (lf 783713206245908618) (lf 1098969576328445985) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12685107381) (lf 7748380198661611896868) (lf 12685107381) (lf 12685107381)) (lf 974919) (lf 9371720687753653223440)) (node (node (lf 87421711769739) (lf 738665110645800968) (lf 87421711769739) (lf 87421711769739)) (node (lf 118211393167559) (lf 9002902911963730853926) (lf 118211393167559) (lf 118211393167559)) (lf 13872528070710125068344) (lf 9371864809538799108124)) (node (node (lf 26940786647049) (lf 882782497342373900) (lf 26940786647049) (lf 26940786647049)) (node (lf 16174948497) (lf 135247849947186) (lf 16174948497) (lf 16174948497)) (lf 3473693) (lf 9371864822732938641460))) (node (node (node (lf 756688309946753156) (lf 141296774512654) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 65424633258023) (lf 747682203894595610) (lf 65424633258023) (lf 65424633258023)) (lf 8389369885) (lf 3482023)) (node (node (lf 97316510998665) (lf 17247862826) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819325103) (lf 1107975676205875236) (lf 12819325103) (lf 12819325103)) (lf 1639378441600868428) (lf 7526974227183351070744)) (node (node (lf 10478164998020239958028) (lf 1098953083654062088) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 13490512009) (lf 1107976775986495526) (lf 13490512009) (lf 13490512009)) (lf 140754468896956) (lf 9297942726354516951070)) (node (node (lf 101716168319113) (lf 891789700221157388) (lf 101716168319113) (lf 101716168319113)) (node (lf 12544308438262711230532) (lf 9076743947946906239044) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3195179) (lf 8855355991966666555450))) (node (node (node (lf 86321394720907) (lf 88521021407258) (lf 86321394720907) (lf 86321394720907)) (node (lf 8120639513) (lf 891797393312727066) (lf 8120639513) (lf 8120639513)) (lf 8523603999) (lf 3277179)) (node (node (lf 14295670941) (lf 1157559257807093828) (lf 14295670941) (lf 14295670941)) (node (lf 96718788214909369626001440) (lf 9076743930354720194596) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1974481) (lf 9297870665461944008728)) (node (node (lf 14966579343) (lf 1107960283043282952) (lf 14966579343) (lf 14966579343)) (node (lf 114912724033677) (lf 1107994367903711274) (lf 114912724033677) (lf 114912724033677)) (lf 2105585) (lf 9298239963929923944478)) (node (node (lf 103915460010125) (lf 7748371179367729233934) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761367) (lf 108859839316038) (lf 1761367) (lf 1761367)) (lf 3473729) (lf 9372062994310682837068))) (node (node (node (lf 7527046286980976582788) (lf 141298250629156) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 67623924949019) (lf 9076689881661633511450) (lf 67623924949019) (lf 67623924949019)) (lf 663585) (lf 5829873768000938803216)) (node (node (lf 1253401) (lf 1157560358258262098) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 91264431570982) (lf 46734412161093) (lf 46734412161093)) (lf 138554908508340) (lf 8043492070646436053020)) (node (node (lf 99517413531813) (lf 738667311950757900) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436465225) (lf 108856617779250) (lf 5436465225) (lf 5436465225)) (lf 3326221) (lf 9150503889449974857772)) (node (node (lf 11745419407) (lf 891790796242960398) (lf 11745419407) (lf 11745419407)) (node (lf 8120901705) (lf 1108000965242306642) (lf 8120901705) (lf 8120901705)) (lf 3195211) (lf 17247862817)))) (node (node (node (node (lf 40134926016521) (lf 1157532865769537548) (lf 40134926016521) (lf 40134926016521)) (node (lf 3959857203) (lf 945833995261329422) (lf 3959857203) (lf 3959857203)) (lf 999920078253867162) (lf 3490145)) (node (node (lf 1187857) (lf 3355787297) (lf 1187857) (lf 1187857)) (node (lf 12685058205) (lf 747687706284572708) (lf 12685058205) (lf 12685058205)) (lf 16712081577) (lf 9297996761853464100880)) (node (node (lf 102815008776331) (lf 747672308289945608) (lf 102815008776331) (lf 102815008776331)) (node (lf 14362984647) (lf 1098969576328740902) (lf 14362984647) (lf 14362984647)) (lf 69827377979451) (lf 9150566931048665137180)) (node (node (lf 10920724719606218129416) (lf 76973062111244) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1522266157846528083) (lf 135248118464562) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3408159) (lf 8043618185729653817398))) (node (node (node (lf 9597722763) (lf 738678859909857306) (lf 9597722763) (lf 9597722763)) (node (lf 12819292327) (lf 7748380193164053757978) (lf 12819292327) (lf 12819292327)) (lf 14832853149) (lf 3309941)) (node (node (lf 7674638256168252850316) (lf 141303753916458) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819292319) (lf 9076680879959936892964) (lf 12819292319) (lf 12819292319)) (lf 17114734799) (lf 9297861658262689251352)) (node (node (lf 121506572230797) (lf 74771757154312) (lf 121506572230797) (lf 121506572230797)) (node (lf 50033081294923) (lf 115454224252970) (lf 50033081294923) (lf 50033081294923)) (lf 115457138711704186634616894) (lf 8043618172535514284062)) (node (node (lf 32438747504683) (lf 9002956940865608237068) (lf 32438747504683) (lf 32438747504683)) (node (lf 134705007206611) (lf 1107993268660912196) (lf 134705007206611) (lf 134705007206611)) (lf 3326251) (lf 8855419042361449857082))) (node (node (node (lf 112710479093899) (lf 88521021685786) (lf 112710479093899) (lf 112710479093899)) (node (lf 16711622839) (lf 1098962979258777626) (lf 16711622839) (lf 16711622839)) (lf 14967070879) (lf 3416479)) (node (node (lf 116560313417880) (lf 141300532330566) (lf 116560313417880) (lf 116560313417880)) (node (lf 2105535) (lf 1107975676474867748) (lf 2105535) (lf 2105535)) (lf 68727597867061) (lf 8043618169236979400728)) (node (node (lf 270365) (lf 9076897037348888281096) (lf 270365) (lf 270365)) (node (lf 114362968211596) (lf 135247849668650) (lf 114362968211596) (lf 114362968211596)) (lf 3416479) (lf 9371765736944066543656)) (node (node (lf 103365905588364) (lf 7231871352502177021966) (lf 103365905588364) (lf 103365905588364)) (node (lf 135804653068499) (lf 115455969345610) (lf 135804653068499) (lf 135804653068499)) (lf 3178821) (lf 9372026969911710318676))) (node (node (node (lf 43433863553039) (lf 1157560355171254308) (lf 43433863553039) (lf 43433863553039)) (node (lf 12752224443) (lf 945840591391571994) (lf 12752224443) (lf 12752224443)) (lf 1827025) (lf 8043483056850111528976)) (node (node (lf 1253513) (lf 141303753949302) (lf 1253513) (lf 1253513)) (node (lf 178126521466949) (lf 1107976775717503014) (lf 178126521466949) (lf 178126521466949)) (lf 66528440148023) (lf 9371657643955939688476)) (node (node (lf 98967322140804) (lf 7231871351402665394188) (lf 98967322140804) (lf 98967322140804)) (node (lf 5436448785) (lf 1107994367903711282) (lf 5436448785) (lf 5436448785)) (lf 3375377) (lf 9298086849239174463532)) (node (node (lf 3288719377) (lf 1098956382189010958) (lf 3288719377) (lf 3288719377)) (lf 14564384969) (lf 3342667) (lf 74769609531400))))))
set_option maxRecDepth 524288 in
private def p18801 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6401986a502c6082c1c280af0b02157c2e0822b0f2e05dc3bd84b10526074a115c551028a00d437080330d4a15543eb85530fb2137c383414582f2003c2a885550fae154c3ec814509be13743cb87cb02ee035c24882f105de01dc03a803f018105160bc800f008a05b42aa85510fae154c3ec849105e20bbc0a286a5018200fc115871700ea10dc14a81770f2e09440af8c38845705e400785510aa61f642ab87d300ca1dec25885ed11f105162a885530fb2155c3e9814502ee1dec258823111f105162ab85510fa60e14105816302f201140b685550fae154c3ec85470f2e0a3c12887070dc208ac2e385c90abe15842c085d30b2a02b416b814518d61c5a0a2c0790aaa154c2a882f10272033433184f90e92051443247078aaa15443eb83fb04a2154c3ec828f02c605b411585c70abe320232fc49105e20bbc01980c282f315542a887d70aa61f642ab87d30cbe1e5c3838c7902ee05e43bd8717096223e406b84dd0f951c1e2a8865f04621e5a0bcc5510cbe1e5c2a987d90aae1f4c24882f105de05dc0bc81bb0ef6030c21986a48d33155c2aa81a7094d197e2aa85510fae154c3ec822309be197c27988f88c6318c444a465f85ca0bbc2a885570fa6154c3ec84b103be1dea318c247046e01822f8c2fb18ea05c22c1c5930cbe16222b1c5630c69135602c8002899f0bbc17281da886704b40e384b1008e01dc41143558aae155425380350949033e31b85f080c30184637406b802a0c2a030c49100d6006426782f50aa2155c3d680610f4a0df42a987b1095e10cc2a382f105de033c02283550c02157c31884d504161a642df80c0819f154403087a500d6006424882f105de033a267c55100c21e94035801909220bc417784cf019f030c0678698899f01ac00c848d09220cf432385510aae1eb42a987b100c21e94257806b0032124417882ef008200fc33180c1106e1cec34c807d0f4e0c5c07a406180c2160c47c84cf0dbb15542a984f0899f124424484ce8c8f003400145838aa215543d785530f62124424484dd0f52133e180835a80c31244244835b0aa2154c3d880610aaa1ebc2a382f506021ea426e83f3085e145c322855f0c0e0eda067c5510aae1eb42a987b1095e0bbc17288230096319a035c5510aae1eb42a987b10922122426784b1095e1dac3d280610b0632141b2804500d201ac34c870702c6082c21b82950fee16042af8593026d01862a885570f5a154c3d884af0f4a12c43b585550f5e0bbc172825504ae09443af86dd0f2605dc06781e300c2000a2c1c5510aaa1ebc3d483f30aa61ec426e85570f5a133c25787a509621dac2a382ef05ca145c32385610b06201c63e88090d32082c27c87f718e2078a403c5510aaa1ebc3d483f30aa61ec426e85470a2e191c2b085830aae1eb426784af0f4a12c43b584910912321c3fb833b06c91fde02280690d32058c64144cf8aa215543d785570f5a154c3d88547100e321c26786330ac2191c64487f70f521374645c3f30a2d1fde2a885550f5e201c64483370aae1eb464384cf0c6615842d888e50fee0fec36e80350ebe126c0ce4c8984aa095c3af80350db91fde40385510aae1eb464384cf0c661584323858b0fee15543d785530f62151c28b84df0f2603ec06986dc899f15442ab87ad0a8e133a643c20904161d7c0198698990b15442ab87ad0aa61ec418087a5095e0cec4034c83870a02ba640c58901f131fe32f865c98fb124417882ef00d2030a63dcc7705fd31e62aa8557094d168e2ac85a302e931de2f485ad02e931d62d585e78c2a179a639c6490cc131c60bb84a698df15542ab84a498db15542a9823109e531ae21b813698d322dc41181c910f5319e0ef876a98cb010c0954c6391e603244674c6182a2049262fc5550aa2142a609c34d182531761f2831e98b7010c0014c59887e04740a14c578572047c0ac4c55842605dc0de4c4f871e313a629c48106e9198e16f848102b1046e08d80028c2f0104038453f88f214fc331861698a3059c14d82b505e5313e180833c989b0104001481d903a207c1794c4b8902120c1794c498ba60b5a623c04100d9188e2b38622988b1584323461f82ce112403581428acb159430f84788cc719943314c4384ee2ce2620c3f3076d30fe1e982328dab1b5c26f86d4987b084c14e8177102b205c40a82f29877084c14e817703b12206440888305e530e609b822b0b2a30de32485c8911305dc14e8232910f221c44482f2986b0ad413e4c11868230440e145cd8cca1732619c65f0b25175e2a784d305ae18d431b85d68cab190432a4c3188f2184433286168ca316d4312c6510c4930be6088342985b16d42ac8625097517b611881808b7318542f6455b8ab616e2615c1e9038916fe01f8c1c8abb15742df4c29868a309e60881c48af7194c2bd4c258026000a2fcc6410bf116b62ae85ac984705d4610cc190b69036606c80028c0b18b43024c1f865e129260ec0110005306e00980e2983319442d14c178ca215c260ac5550aa60f1c27845c58c5a1712609c3431813302417d4c118b7a17f630a85fc981f0d2c606c34318170bfc604c5f50bbf19442ef4c078aaa15441f1850a980b00fc0014c0386960bfa2f5c6530bd516e62dc81c2980319042dc4bff839e0d3c3b94bfd87ca0ea22d7c6530b5d2fee1c0820909a5) (ReplayFast.packedGroup 6 0xb9416f81e30f0e028c05388150396206a053c0a30aa2155c0fd82e505de011c0f18787039e074443740a38aa2155c0fd82e505de011c0f18c690f0d011e02380a30abe181c2a985510aae1fcc21b81fb0aaa1fc42488489014e0d9417a83010fbe137462040a78aa2155c2a987f30146157c0a28593086e057c0fd82ef05ca1e5c02681df0f0d0296248848905de0b940ef83610b920512023c04703761a92023c0a30abe164c2a985510aae1fcc21b815f03f615543f8849105e20bbc06186a90152137c3cd8797008e1e1c0bb86a50aa2155c051855f014e02943ef40a98aae1544051855f014e1f7c32e85930aa61fcc14a84370a8e14c42a8855709220bbc17881fb01861aa42a987f3052a10dc0af848909021e5c09980490202074c1b283d3078a108447a84110fd5029e2a8855709220bbc17881fb01861aa430385930aa61fcc21b815f0aaa1fc424484dd07e61e5c1db804905ea029a052c5510aae124417782f103f6030c35480a30abe18042c985530fe60a5421b815f0912120405282f506020514024837f026a0d4c0808829084615a2052c5510aae124417782f103f6030c35480a30abe164c2a987f3052a10dc24480a50092029e1b281d2814b057c09b40a38aa2155c0af85550fe2162405186e307f6095c07c40a383f615442aa855709220bc417780a30d52030c01780310959028e2a885550aae1fc406987e307de18642cf85530fe610dc0af81fb0a8e028c165824b00c2039407f875908a611e40a780a9014a1fea051c6450aa2155c051879b0aaa1fc406987e307de029c30c85d30b3e154c3f98295086e057c0fd854705ca0b7c16b87cb01fe144c27f806101ca1d6422982ab08f21f1c13e81010ac2052405487fa81a715442ab80a30f3619142aa87f10a8e03a4030824b0f96034c64587de814f07ec2ab8551040e080c3b18c3b0f0d028e2e9859f0b12154c2a885570fe60a540af81fb0aaa1fc42a3849105e20bbc12884b50dc6160c23583ef0fc6039c074875900c20abc16b814f00f202fc35480a70aae154416680a3029e039c3ac40a78aa2155c2aa87f10b060fdc3e483ef0fc611ac2c484b50dc609442e9859f0aa61fcc14a815f03f6151c07380e90eb2018415782d7029e081c0538763006a1fea2c1c5510aae15543f882510aa61fcc26f86450a8e145a2b0c6190b3e154c2a885570fe610dc0af81fb0aaa1fc42a3849105e20bbc27f806101ca1d642298479029201e405280bf0d5112d6128815f07f603e20fdc5530aa2155c3f985550fe2011425a86e302c20fec12b8583001a000c2a985510aae1fcc2aa87f103f61e6c26f805d00be1e1c0a286dd0f5d07ee2ab855503f6129a149c1610ebd07ee2a885570fce1d6433185550fe212d4371825707f605842a987f30a8e0bac3d388890f0e0a4c07c80ed0b1606242b0878f0baa0ac40fd82d68f4f1b7400685510aaa155c3f884b50dc6095c1fd81610aa61fcc07c80030b12017c2af872501ba10dc1e987a6900f15542a8850c8fcf1d2432345838e4a10dc3cb858301f11f5e2ea82d68e930bc401f87488cc7201c00185570aa20bc417782df007e01043f381f90cc61e3c3ac807b0d52016c02c81450b9222dc3eb8894900f155c2aa82ef05d6003c00287f7837a129a3f3c5530aa2155c3f9848909020b9416f803f00820a04211883b0f8e14843f547d78aae154417782df00f207a40fc878e8fa7155c2a8849118a6132a2cac7df01ae1e6a2b4c4130fd512d6022800d0aae15442a987f30aaa1fc4248848905e2000c01f8041096a198c392875902be10dc3cb85950ac218243e585690fa6018436e80e906b61f8c17a83d307de0edc3ef47cb8aa615442ab87f30aaa1fc426e84df0fbe034c3cd45698aa615442ab87f3052a10dc0af848909020abc3e581350b2215a42ce814b08a2108c3f547cb8aa2155c17282df0f95172e33285ca8fa715442ab82f10cc61d6417282df10ca1f2e082827d0f8d12d62a985510aae1fcc2aa87f100be01740a286dd0f0e033425a87df09ba23e23d7c4b511f11eb624887a989120d723d3c4910912164c3cb804506c91e96310858e8f2f0a5409b46138b16192430d45678ace184a3c9c6650b391dee09080028ed731cc30445718116000a2acc5f50ab215c402a475f81fa160c09b46dd8dba05143af85c918da133a3afc3c718c51b862aa85510dc11d260208662848f15542a882eb05be091c370c3eb0a1517262ab85530aa2172437087f28c63233c47d82eb05be18c239dc8d9069623b238bc5550aa615443fa84ff0fcd1c1e2aa855309e6035c27846e189661e222e4c5570aa21722352c5570aaa12b22e4c4af096a1e1a2e3c5570aaa1244246833d09490a3e1e9806a828b05142a885570fa6154c3ec828f0962133c3bd428f851e16060c98c78851f051443d85510aaa1f5c2a987d90b021f2c26e88f909f201ac637822311aa0c8414782fa8b03233c0a2887b0aa215543eb85530fb20eac2e388d50b02137c47c83c7019223ca2e3c1450aaa15443eb85530fb2171c3cb84df07a623e22e3c2eb05ca30fa2e0c33b060d160617f828f98ea05ca115c5570aaa06c425341d385de05142a885530fb2155c3e982e503c61dec2588c6882f30014001414598f215542ab84a502f201140b685510aa61f642ab87d3028a)) (q (ReplayFast.packedGroup 6 0x67416b85d50acf19242d8456185ae11e431185da8abf0324547453381922b3228bc2d704f617342e8451385ae17742ed44ff82a20262058c373063d01c601f80b100e10dfe021837e89df0d2c17d44d38456171a267c62f096b19942e144ad8936239a239c15118c911be050808488d700146264435875a0bf2219c6150af910863168656883f000c06880ee87ef0b9416f828086a7072c0e1406186a60c042a9806106a6147c3d543f38aae154c02387e90a3e1efa1f7c41306890fb61b383b383ca132a1c7c51f0a3a30a21bfc15101390df61b3834486cb224c11b88cc86a7154c030879f0a3a1e82180c5230a4200d2178c553028a1ee428e87b4859b20640e7889481cf122417282f10286039c24883610aae154c24082df0502108c1b28301059a02a434d87090f6e10cc3dc40a98152104c14942cd8aae154c166430186ca124424483610aa606fc1a9878d0a3e0c021b2c4890902108c2a9836501520a4c20982ca86cb1224240842309220d84198830086a702a413c829286631db4291877286031224240842309220d84414886911fa2ffc0e7876d02261cb2166c7bf0e1a1f0c219869c815302a443042cb8ede147c3c2429390520d3c47e4291985e070a12ac7cf0f9a12c43b940fd82be094c07e424b842a02fa104c38f08761252101c54f09a505de1ca80be826f13bc2218538826308540ef412f852a14ca06cc00b0b81034e0a584150ace1682051c01302fd01361e383a68097095c1fd84790c2603e201ac04b001a301401a404b8912124406c835d006a012c2a9855105e2122417782e50fb2077c3c480d30146013400481370e4d012e2a9855105e2124417782e501861aac09781df0aa2154c3ec87890096034a097c4910f5203662448035002a000c02182e505e200fc0a1849105de15542ab80d90186039e248848905de0b940ef83610091036619d84a480cf005c001405f802a000a01ac05f006a0b3202fc05f0aa615442aa82f10922120417782df18de0cdc06086ab025e019c0ac80e701ca1ec4287871710160284128882680cf017c637833705e215442a9849105de030435582df0eba01ec3c881f90aa615443ae8c6f00be124417782f1066e0304355807d0fb60c5c07a807b0f22062463c403598de04bc07b806700be03642a985510aaa1fd42ab83210d320cbc2538193006a20e441880250ade173c2f482fb05fa13841d6879d106a05dc1f28c5f0b9218c201ac5570aaa017c253832f0d320c8409780f70aa61544009800300ce124417782f1006a0304355816d05be028409887490eba07e403d87908263064c06c85530aa215543fa82eb05be207c41280250ade173c2f482fb05fa0d1c27080d3187a1e72097c5530aa21b942a8855309220bbc178803501821aac0b185550fea0fec12b80f90b1e188431c8047070a082c1014067806a017c34c8067014f0cbc637406780ce0f943fe8c5f0932202a033c80101b220242a98551091a122440283d5075a1f8202fc5570aaa12942ab85510aa6124417782f1006a030435580a700ce155409784a705ea017c02383850416058c3fa8547091a120417287d309a606240ec86350f621e2431b824b0146192c2c6860b189e1f841f985150a2e13ec38b84e107da1e741cc80f907661b9421880cb0e4d04be17780350aae155417587f6814f0bbc16f869900d307e43e94067806a171a02fc5530aa2017c3f3875c80bf154c2a8805f0e4e0114023849105de0bc401a80c10d560e14105848909020dd43ed812f0202041c21187ee80bf154c2a887e70eba191c2a8855309220bbc178803501821aac023848100ba017c1ba87890fb21f6c25980a6806b154c2a885550fea31bc0988c6f0aa2154c03486ab02c6006403386210b1e15543fa85810eca00d437283fb01f9080e2a384d280cf31bc0338209008e151c165406998de00642a985510aaa1fd4178849105de00ac05f803300621d9437282550aa2154c10187d90aaa1fd41fd80450006015c02c87270f1210d414840678032154c2a885550fea011c178849105de11cc237838506fa1aac3ec80bf006600c40348067008a1d9437287890e4e0954148c2910525082602385530aa20824105876500661aaa166c82d0aa615442678789106e072c41742c98c42161a13ec20b070a02b207dc16101f5080e02d80028263095412b8765006a1b9206ccc150aa6154436e82030f5a094402285550912120406c87070e92016c393841f0eba1aac09887ee8407080c00383d306760c22101c27d0aa6155410185c6829b001c00140d989e60364278412f82c601f422a80ad0afe161433286370b3a165c0a682c9025d04c602383850416058c2a3842d020e04c42cc8621059718e4269427d8dba155c2aa849109121294197835a84a30104323420387a613c2069c0d3028907ee0058331060d074e3108598829f053c391871502261bfa0a7c14f0e8e041c3e24049828a1724024414f821a04143aa40498aa20bbc172882303be0124340804d0d2d0126024804b0e0502961978308808f07ec2448047029e1b72023c1fb008e029447c414f89220d8209bcc5b0285011e2a88557008e1c942a987f30aaa1fc426e84df0b29034e2e48822815321641a78812814f01f441b40a385ca0bbc0ec81450b9231a2023c04703f6155c2a882ef05d6) (ReplayFast.packedGroup 6 0xd444a83b3069e20642aa8557094e0b7c17582e505de221c18b81bb092212942468834876708ac2aa8557094e00d416f82eb05ca0bbc443831703761244252848d067a005c2a8838f076600d40e085bd0bfa0d0c44e841318b621121c7c2df05de01a218bc8950aae15542528321094e064c17782eb10d606f40e5833b104a222a115c5570aaa129c2a88699099607940fb81890a1a08ac40a88a6845708ac40983170396125c4724317892e21d2115c2e505de076c01a822b0aae154c2a886650efa1e043bf84af071d08ae01a861110ea0dac41640ad8936229a01ac0ad006a20bc00a84d2815b00d4417822b10061a6443b85570aaa129419084a7032623ac45581cb02e216942b5802309a602b4185850110420284419800300860c5a280c035105e134c185822b10061a6443b85570aaa129419084a7032623ac45581cb02e216942b58023013e0b9417781db0c2e0c5e42c83c5018e23a2056c035105e08ac401869910ee155c2aa84a50642129c0c988eb1156072c0b885a50ad6008c2d3858d18021244244834706c212e402283850416080c31c82c9015a01e430787d2806b20bc47585570aaa154c2a888ab10720634265819311e2129434c80a706420c5c43b88d10a16072c47685f102e200d42d38c01038613f4280851f0fc920e645588eb105e155c2aa84a70d32062443b883783961842417c88d105e126437088ec89ff010c27f465f89221234019865f106b16fc19e48318f860414390482f91be126c446482985ca0b7c13f4827882609e46144823989a21820a5c14b11f90bc62a981450f9e147c17842558aae154c12a481d85de0bac17282df10460d3c40e834b104723541a68822904b0d2c2f84071800a01c240fc171068217f42d5438f871e23f226ec87b0aaa154c3f8882302e20d342d587790eee179c26e82fe9003200447c481b988a162a40bc041027201d240ac497117d204e47d81cb10fd20060e588ba808f163425c4035808e12bc01a47fd886616aa3fdc7f704f221840e588408fef0bbc17582e505be23f444081cb11851fc663487f110de073c40b47f18396074440d43ed80121fc20a5c8f10696236a09ac1350b221e4c0a543018602155c2a881c107da0d123fac27503891fce61383408fe306940be47ef864231ba3f5c48909020e8420e46658cca0d023f3cc7705f51f8e21085ba8c0318040e147d982e216ac3ec85a68fc317f41a147df98fe16223edc5630b2d018e021812300c6025a3ecc5fd18020d14180c30103851f361f5831e8f970fac18e47c9828a14741a147c7888a0a6c0a147c58872108a04ac0950f730b0c0ac47b7864212a204cc09d0132084406147b58bf20d023d8c5770bfd1d961a58764841b0a7410682f28f5f073c0e047ad90ba216c17947ab869e0d2c4cb47a9869e0d2c4bf47a7819227da20acc3108291e86062899c8f3b0dac1a0479b818a29a21c5c38b06351e5e0648afc8f23073c029478f83760cdc254478d834e0632381c1cf0c35199633285fe8caf0cec32b40778e0628aa039c077000201ca3c4c3e50ca5097e12f851a86e30dc4199831a8f0f0314559455b8ab6169a3b2c3430ec710141d383ab05fd034e22880d28ebf0cbc18347598b7a18262f385fd05f618241a04749892e12645894727960e07a4503472587860e92391c1af03191c5e0648a288e2b073c4b747098ad60082383c1af0476063a381c0c5155d1bfe06489d28dcb07c4371c1ab03191b7621985bc8d53031c352c0c914ad1a5e17d80530d0315dc2f446658aba0702331c32f063519760ca81708caf002c18444cf899e07b2329c32f063919260088309060e0ff422084948c8f100428d4645819225f2320c0c915e518f611281748c6f03fc003803c8c6b07a40e04631834a05ea316c16902ca03ba313c04302a2025a23cc5630405033e23c80cf0659188e1c980c08c4307c40d0818c8c3f0d64185461d869e186e05080528b83170418d461981922aba30ac5750b79184e0fb818c8c2306440c781e50326181a307c1e50381182619083670635181e0e08601984205c22f9c1f706fd174e2d585bd0ba517be1a585ed98120d022eec1cb069617641a045db8bc6163425d45d98bea17fc60c85d58aba174e0b885d18382173e0c981e5031917260208c1c896f14a426684b68b8f005c18545c3839e0d3c25d45c186ce0d022d8c017030104a60208139025116861a783408a9f003c62645498272003407140d382ba034a025c161009503f61fa80fc825f152c09745158a9a145209ac15f026904ce0af81328a8315242a040af82c602ba056c163015903e60b080f88a63152c29844d18a9e13422cdc5dd0b35167e31085f28aef173c2bb45758c2a15d22b6c6150ad91676324860e8b33192430445958c9217ba2c9c6650c21163e316863c8b1b190431345738c8215ca2b5c6530ad511e630e84788b17186c23c45898c3211e216bc5d905ad05260ae8148829705740a541378aa604da125c16b049505de0b581768b0f004c2f6427d82c609f22c2c16718b1160e0b28c568b03098462a40c382d6030a05ec16b017902ee0b580ba818305ac06040bf82d602fa0a1c167028515f62a78bfa8a37155428d415982ca05622a2c5510a8914ee2a9853a8a73154c29c45378aa614da29ac5530a6915be151861e8ad3))) (q (q (ReplayFast.packedGroup 6 0x5940b385230a3e01a2033c16502ce147403387448913215c408834f10bd12060e4817088d3057c0b1815d0cee00c437843cd887e050a1e4c3c9079a029a232c24505c9118e18e8389063d100e0e7834f0521038e1d580e287ef000463043f38022187a1f6c00518090f5619784a8876707440b8438f82d6059c007806e86eb14642794365830e08d4076408d871a02321b1c3370635078601b803d072a092a0eec1dd05c207821afc34d0d2d0d5612c817e867b082c1c282028663100c1fe831c83ab07540eb8092826f0a8409b420d863e08342654317847e06420d2c1a500121e340bf83ed0603063c15e825900450b1e163846902b10be621e853a805b0b0412c802c811b084404680be815b116405642f3869a0bea178c4650f710bbe3ef853085d715dc31542e583ee064216fc441014d0b360be829d02fd0b2e1b1848706bd0b060048630855b02844b74293864e0bea145c3a50f8a0ea2142c1b1031902b61ff80ac8507084c14c809284bf05ac0b48009034a00da12ac27f0245091e1a58340846f141c12f420589620812115c3e70749081610284d0841b118c16085090a890826152853a8283050400680da835f073c3c886150381052e03a806f042a03020a2c1af047a063a011c0230419039e0118648815b008c10440a980463142053c0230929024e01182f280e30a0c16c828480d320c43a94067820e1c4a030c5e70c7d00b60d2818e804700b40118061014e052a030c0610046227401684990dc223fa030c7ef0046018446d86990fee008c2ab8555094e1a640c985f111050186053802c8093115c159853e806b073c608403380fa01ec3324023806a0124034834b0066008c2488489005a029c1ad855309020bbc17281db00c21de403881cb1026301c20e806710f101c60348061006a01241a580330922122401680a706b6154c24088bf180e107403388b080d300cc177802d0046012405380350912120417282df11b221cc603841d11a6231413f81db1146103413a81cb0edd00ce2aa8557094e0bbc252802d066e0bac01181bd0092064c0538035006621cc45181cb02e2169c2ec8c01060100ce2aa802d0092124424480a706b600d42a9834b028a00cc030c0230aaa155c17784a5005a00d4024834b0a5601842488489014e0d6c0a2851d0642154c17281db04aa13c41d587eb05f20c7c2f183670f6901862ab8555094a0c84253819310fa20042f8402380921a64030802300d201c42958499113501c62488489005a029c1ad8035069605142aa8553006501a601680a70932222a011c0610d3201242488489005a029c1ad85570aaa129419b84a7006a154c24684810046236446b8c070a5610741ea88d3081a1f3c3f487ed0fba12cc27087850b021e62011c035005a029c2ab8555094a129c0c98321092212241ad804900c20d2c0118491091200b4053835b0aae15542528337006a154c240880b1012301c295841d100a019e20687ce80470d2c27785e10bc615ac2fc802500461f242ab85550aa61f443ea825707f60e1410585150406158c3254061809230540168699048e201c2488489014e0d6c01a855309021074030840d00ce23dc0a283650a3a1e8a030c02d0d32091c40384910912029c1ad803510520bc4030834b0e76222c11b88c48093318c01680a711aa155c2aa84a50642129c0c98553180e23ec24c88950d3221ec024822302e616ac2f382fd075613c417582e50465012617282ef005a301c47d8499112a1a640ed8035014e155c2aa88d5092212241ad84a70326305447c84dd005a305417282ef180e23ec24c88950d32076c2aa855100d201243b484fd0ecd012601a88b709121204034800d04a2012441184230ff6104c3ca406991f221ec11288ce80cf23cc1a588d280930b9416f8c4d050100ce27e87d4805b00cc0168049006a1224240806707ee108c03481e50936154c47288a711ce214c13c84130f8607141f985bd095e1f82034c5570aa201a41b384ca80d30124038806909362392038c4ad009101a601a8049006600b403380ad0912120421183f70aa6126c429827908261f0c1f984b1095e3042019c04903060e3a016c049006a00b42ab8555094e126c0c988e5114e21d447381cb0fb100b602481830aae1554244848105de0bac25384a5037a00b462d83f708460b9417781db0092060c01a85570aaa154c2a3849109120bac25384a5006606f41aa833b06b601c440e87f10d261b6c3b981450eda1ddc3bc877502c60dec10583fb04ae113c21582ad05161582019c5570aaa0bbc17584a7094a00cc0de40678086155c2aa8491091a129c25281bb00ce0cf2024c049045615542ab84a703261244240806906ea0d9c01a889d0d32134c44185bf0526207a024c22b0aae155425284a709221204034837505de0b94049869909a607dc32f81db0b7e189c248848906c200d42a9848105ca0b7c14084230286012419880a90595024e2ab8555094a129c248848100d20dd401a848d05de0bac17282df110e0c5c0dd865f067a16fc00b800303be0244049804301cd08ae248848100d20dd401a82ef05d60b9416f822b110e0b3418b800f180908ae34c84d30b7e1fc2034c0350aae1554248848d05de0bac17282df094e12941158887062e06ec19e8069059a16fc1c7406984560b7c17780690456) (ReplayFast.packedGroup 6 0x76037801d068e0b8c176806703b6006c0b28167024e217c42b834b109e171c00782e902d6122c16e833f00fa103429d87ad00f60f0c431852b098a1a9a03ec01b02ca059c0938866803b003c0b3816b00fa1a6c351801d0cf901f6171800f003605940b3812702d6122c024c53b10ce01bc024807b80f6148428e86a080f71a7c29186aa809301bc00d816502ce049c433848b05c614ec007801b02ca059c093884910be05ac03d88630a56012434f407b85d20b8c249848b05da0b7442b835b081a1eb41e184f1020a0e8a037c01b02ca059c0938867001e21240b5869d009309d4425401d803a0aac2288033008a006c024406780660114007801b02ce00740b586910d2a19e41558451009310b414481348067003c00d816502ce049c424885f02d60b8c249848b05da20440ef81cf06c21224349400f803605940b38127003a003c42b834710be21240b581670696122442780730022071c037803f060e20ac03d81c10b6e17ac01f882b00fa0c841978851062a0f5c316400f82ca059c093801b10be212400e816b0066071c0e581cf107e2044007806d007e20ac42b807b00fa05f41a085f70b5e069c0c9816502d20d944214033803605940b381271092007442f84930916026c42b836100660114415803f109200cc415816b02ca01241a185ff0aba019c0e0404990920124019845101f212e2024c6290c5617f42ae83410092070207cc27d0afe1e4c0a440f18856148420b40af837605f204dc01b02ca059c093801d05c60bb404d81df0ee61db4171848b0a76219c2908778813721240b5816705c60bb403981db071e00fc415803310ad01fe28c84a480971f6c099401d82ca059c093801b10ce0074025807f0e7e1ccc28e84c70e8d01fe0b285210a3e1cd42638754809705940b381270036219c00e816b0096148428f868d0eaa0124262874a809705940b381270036219c00e816b0e7e1a1c28e80490e8e131439e401d82ca059c093801b10ce122c171853b009600743a987450a460a243ae807f013609bc425409b82ca05ac34783850416056c2eb407f82d2059436b824904ae1ce4078875a809307940b5816506ce0122025c01b02ca059c093816b05c6122c29d886700fe026c3a987450d1e148c3ae84c1097e012c02487368137059424582e30a76006c0b3812710ce01fc04d873f0a3a12f43a3409b82ca148428f84bd0ea901fe3a0874f0a421d5a025c165097e012c3a6406985ae074c099404981360122033c1e5012d00760b38165003a012c37e404980fe20aa00ec16502ce1bdc377812700361484433401b803a045400d401d803605940b3801d02161bba00ec111003705940b380690e7e01243df801b05660ac40a784c10f15006e0b380690e1a059439f80490f7e012c4188295086e05a436f801b0f820fec12b801d02d61a74033815b015e053c22b85410cd219ac2b2851306f607fc3dd84c30f1502be0b5869d02ca1cfc0ad84c1097e1e2c3dd81ff08aa0dec2b0404b85c6122c29d404982d201a436f801b0f8200740b3870d02d61a740b2873f02b60b8c24580490a7620c2024c20b07f6095c14a8049028e0b5c3d280f8809310dc1c2804a8037007403481690dbe059c386816b0d3a059439f8067091e0ba40ad82e3091603ec00d82530492093c3b0879f0f2a127c07887bf029e0e1422b80af0a72146c251883109f61ecc21b83f9009102be0b486df02ce1c340b2873f02b6136c27684eb0f7a20c421883f505dd007603387f8803701a410380fb021a05a436f81670e1a05ac34e81650e7e019c0ad82e309160bb416b8c490fae0b243d2801d18fe159c3d981130ec2006c07e87bd021e14e4418849d086e04bc0cf87bf02da0e1425880af0ede01140f1411380d2081c07d810d0225081e0b2873f02ce0acc157814f01e21e7a07dc16700d21c340b2873f05c6122c14682950f2a03ec418411382d21b7c0b5869d02b60b5c00e84a30f6500763d283f90039043e26d84e9106210dc298410d82d61a74103820b0ec2127c3df410589060b74281854481f713ac29c40f189060b742828544803b007407d4069821205940b3810f0ded019e241816505ba05a4033854500d2141428180f08207162c2ce83d880d3019c24582e30a7605940b380690206044c08685210df9040e24182dd0a8a13ec0b5816704da040c11c81070cf60e141bd870f097e1c2a081c103020909b60b281670e86041c388423982d60594343838506f61d0425f873c820b05940b381690d66041c3644103881610240ad810280d3120c16e80670a8a13ec24582e30a7605940b3806904ee09b4138849104721c7c08287508473123427d816b02b6059c2a6825707f61454321864b0c9e172c2b18513092a040c253810508aa114c33f87190e3608e40ff84c90a121c12253c16b02ca1a3419e81ff0e9e130439a449582d6059424a81050d1a0cf41bd874f097e1d2a24ac16b02ce19fc19e837b0e3a12fc38c449184f2122c171853b02ca059c24887210a5a22d2248c105086e1d4a246c16502ce05a436881050d79040e2a6825707f6206c28a406982d605940ad816702d21cfc34e87c30e1a1b7c3e0854b086e095c1fd85150c9619342b1833d0f7e12fc3dd845506f61592033c16502ce053c24582e30a7601a403381650e7e059c081870c80d3)) (q (ReplayFast.packedGroup 6 0x19d205ac06500ae00b415f815b054602d4003809a816b0b9c0ec800902090196072802c80af00b40728005180a019402b817880cb001401682bf00ba05840ad8163043600dc338825b006619cc0df8675023202a416381590432119c265402d80ca11ac016406582c605740b080ff0cde00b405a8009020a01943618215015203340dd80b480cb02d4004815d02c203fc016805d00ca046c36480cb078101960e380b500120174082816302ba058407f866f005a056c0bd829f00ca1b140df811b0d9102d6016813b0169032e06d8032816b00b4003811b00ba00b407f815d02c202d406586c3000e058c337815b0d9206fc362806504b6033606686cb02ee036e0188c64819b0c8401e40cb8546076205ac16302ba058407f866f00ba085410886c30d8a06fc3648007023600b2032c2bd051900c608e8002805b0534016805d02c2056c0b1815d007e00c407f866f0166022436281bf0d920a6c11b8212806300b401f805d02c2058c0ae80310cde1a0c151856f00ca1a22018c02d007e00040b0815d0166022c01882a30ade07642c28143020a112c05480b50d9e1b3436886d70d9214841cb40b5805e032c0bf4031805a022c05a80b3007e00040b0815d0d86097401880a901b611241ae80cd0611036e0ae87290e561cbc0b086c3005a00fc000805d0e5a036c13980e90e620c6418788c681b7203c42a834d060e2132016c0ff005901960b1815d079a050c06580cd0d1a112c342868b0d1e019461a868680cb138c23a847105a60b4423681630a4214c432d86610b2630dc2cc8229076e09cc17b880f06be03c2016c16102c60574337802d054601941258487028500b60b1815d02c219bc02e847705aa0b4c167846d02b6006436180db0d9206fc3628033057a08440fc86c1030600b404982a7053e1b5c363816f0336159c160883d0cce18cc13c8541040a1b6426086d2805b05740b086c300ba096401686c702de20f413988708497019412543c1837e1b121cbc33f11dd086e01b825b0135084e3e3800701c106de1cb821a81370a8c04982130135017602e80d7115906ce08c80db853630d206bc0c9113d026e10a803680bb125406b889f000e03fc07080db07820f1c45c822510da309424f809b057e12740a183ed00ae01740ac8037036e06cc625449d800e0a8c0c0409b81b603840b0816302ba19bc077805701361114153849c893f05840ae811b022e087c364449581ae227c0b0815d000e031442380ff01b61b1c09bc1170299035e0b0815f02ba006424f80ff094e035c3568495023e048435986bd118204dc29086be894f127c07f800701ba230414f800701ba04e409e816102ba000c08d81170b0a1b24368804d0a4214e436b449f913e0314423449d82be057424e80cd0dda1bf426f86fa893b05840ae86d50d8d0efe1df83a6804f05840af816302ba1ab4013867681bf03a406f4495829a1ffa11bc259046d07d60fa8316804b15b42f3802505fa03dc1d580e083c3001c07f81e08927069c103444581b60384222814288230ce4254440f892612542078411176112565dc84131759124e5368a69081a299a248c01702fd123e58e8b0506a2260a200c401165628fc2098b1a88031004208840d147910062008a46891b10ec211421b843602fa056c0ad061112261a68342871709fc185c2b9024902b618580ad074d0b7e184830707fa0b7a199c3330716129222bcae901922b8222ac23102fd01b609c806c836f004c0db44538272048a152c213054a077a228c1b1031d110e0dd800902fd10ae206842786960a42212c51909e1105e1a6898688170d340e482908813103413a8c288803103c59143fb844a0442158c22305610fe620682750521052e28c84f4827f04fc0a543f586ce1f321eec5190a1501ce28c818109ea01cc27943db86e60d8a180c78d034e05fc180817c841b0dcc0fb820d05c902c61f580b0841308ec10443d9871e0aba1d1c1cb03810e3e1a586088713166c30643858c1216aa1bdc04705fd0d9615e81f886b709dc5ac43558aea16aa1a9c1cf03850cd6340805485df091430842ed842e01ea174c03702ee00f216bc1c90ba21202164caeb03a225ea162c1cb16490ace2b58024856314a413642af8396174a155cb4f14da09cc5ba41b7836e08b40bd4047808e178a146c211012501d622d87c480db01b4311807484fb08cc14f80dc84e317641a14239848a20da060c29f053a08e4170829f053a0304036426384c60372137c52b0a4909b60ba825f897616342d3425789362752129c49b1419093e188834084930b14286423980ea0e4c0364237856a024a11ac2b5056e0642104c1ad031d081e122818e83c7084406041db8bd20bfa0c5c193046a062a0e9c4971401069619382fc83130cd41ee831c821b04344f1416b87b60e920a7c49713d1052619087ca828f07040c28170826b0cdc18e412f818a2722093c22502e5044613a8110822709d40e141118396308c1a9410f875608aa086c0c913b901be1c3806e820b096c1aa40fd802a0f4c18440fb801a205a07cc25f0349026e200823680fb111c104407b871a02fa039c2a5088614ea037c389060d019e213847b0849012612281908067083c15e818903f100761f383a880370f8c1d4400f82ca059c093816b05c6122c00d800f006600740e3804900e5) (ReplayFast.packedGroup 6 0xbde0038c5a85cf0d3408242e38462306a16fc5a1069e02842fa8c170f210b7609c8c4685ab03244f8408f865e023a01cc0ff0071059e000816681c7305c2ef805505fe04b407142d383a21872168c47d090a107201cc00100710ae655680c915790a7e223853a84330a5c14f8700837b005c08f40e78022039a068c24501a203ca0b1c51900fe12ac10c81bc82c30ef405340d7892e24e2047c31d026e0c6a013c3c3060a023c1844021804e035c45088a902c2058c19380210ad6178427788b2804f009c3ff40d781ae22b4168822b05710b4606b83c511590ae624b88bc80af0ae402b4027804e114424d888483bf0b340ef41f383e60c5a02dc1b100b50b3e22f87b8858f0ea41d2831f08c6116c21c8331014d041e083813283f714c43b583b4817f116c1c380a680df002c09a865703f60d8c1fe844108c201bc053405b831a0cec00580d900760e4c001808900b602fa161c351039e12ea032c6530cc60cbc230806485830d4414942bf871a029a15ec1c903810a9e0098454854702841a781ae851b0d342f64065802a0c1c184838700c908fe18b823f058603b2141c3d9149d087610e817284fb125c522426d893628aa070c27d01c109761a881d104d9044e0e481128243048407742598bce0972119c4051819045e24b8aaa81670e9420280b281bb001c07f80dd01c204ec08b823304b203b2140c3270bd9093e2f385fd049e0bea132c35104c9067613a80cc818304e4006854901820672132c1d10fcd098e5618225179902e601b82e9017202fa12ec5fd0ec902fe10880be84ab12645bf424b983e0f5413286470ca508de1ff80a684530f1c1d2421b87ee316a10bc21b042e2d540e8899084372b144b881cf1545085e0e581c91361085614b82b70125084e06480c714b1081606480c714bd00ae1c6802a83f3126c5bf41e189362d5a0acc0c9168900a6014815883b32acc0638a2883ab03245b141bf8392261a0d9c1c30b6a306431e41ad8f2e2c9a061c0c301d9067e5b7834d1709030e07f80c282470544091419d84c608ca0cdc015078a003a0c4c24507ce08ac07980f5075203443bd41858bd216b42f18c0105ad016600080ff03c2016401b417b839218f20bcc1c902e901d662e8bfd07ca062422d807508c6106405340ef81fe03ba0b7c1a9035a024a0b4c339060d04de2308307070e04da03ac3a500ea0ea20b3c3c3001d059600280af037613540ae40e7860e0d5c073415d866e00ea0adca39093229aa0aac0c91679050e0648a48815b032452a400f874a003c0564137801e0b7a032c00f00c9015e00780568067003c019411f801e0c0208dc00f0791046600781d48047003c01140e7801e039a053c00f014d024e0078092820b0eb460640f189362a3204cc04302aa0262074c3e108360ea2072c3550c35036e2068342815f002405740cd8392156c24040cb800e037205ac5a30be902ce1d58c0c813717fc1a0408d886210b41cf407b83923042007c00f000201ea007c00f011a05940b3816901de0e8406e400f801e0b8c16e827e811f0c0c1d340878a1a12f4252407b810e120c171848b05ba01ea046c48305c6122c16e827f083a003a043c16502ce0b8c16e825480f70a04211800e80cb0f2c1e780a68067004c019405d869a3032019c0330145015e00b849100670a0c0c0402f880a0132016c53705f20efc29d402b842e030a014c2bf01e5009e01480e502be00b40ae802902c619dc0158469004e11dc23680570c060174019802e80bb01e41b7802e80af05740af802d003200a4015802708d211dc23a859500ae0194379405782be05740b185710ced00be2b886f2805700a4016805d02be058c0ae801900ae00ac33b8469005e06dc37386f9010e1bcc03d808d042a1bac374808f0ace18cc2be408f85aa0b4c0ce819f03d20724406408782ba057c23b84750afa18e42cf8065865a00ce187803280af00a4072815f005a057401481630cee00bc37380b708d2015c00c806503060d940c286ea80cb057c0ae86e708ee11d416a82d3033a16cc2cf83130659015e0af815d005a00a4072803381d21bd2015c0e5005300b402b815f02c2057435680eb0d7600a415f81630cda000c01586af042a016405f807b02ee11fc1c986b906321ad40ac86b7061e048446e833f0d7900ae0b0815f005a0574356805d00ae00a400181630cda00ac1ca8033017e0b8410886b1037e1acc08f8c348067057c0b08163005a19b40ae86ad00ae00a400182bf08d6016c0ac86b708be119c35e86b9067e215406288ca805705840af802d02ba1ab402e805701d61aec014800302c619b435a803d042e00cc35881bf0d66160c23f845f08ce02fc35e86b90632016c18786b7067e2372014c15f02c2058c3368005005200ac0db84a880af057c0b0802d02c619b40ae80870d5900b601682bf00ae023c14f815b04b2024c03280b3026e056423d814280cb001c032802d053e05840b1805d03660afc0ad8259012603c404d80ca811f0194016805d02c2058c05a80cd0536036c047810501b7033414d82e1016a019402b802d057e01740b0816301b600cc06580bf005211fc001811702b1036e032805701b5023e065808f029904160168087810e0532066c02d00ca015c09b80cc81e3083c01b40db800e0ba2066c0070889032e3398671037e)))) (q (q (q (ReplayFast.packedGroup 6 0x58e24c8ac882b7126c5a9415789322e420a1c01518b5049e3fe808481eb0d9c04240ad892e287204ac1e9074500be24c8bce804f055c145401b804e00bc00d8091040e012411e819303ca02b404a80f501922a143fa85b5183205740938a8081eb0254122883714b9025604a804903ca28cc5168a2b145206a420440ad8036009c11e8143149d025602482450f9a03d42338094804f009c53080c9004e2a0c0cd802e804f02b40ad8377004e125c52b8a7914ea0fec539415b815a056c01780ad00be059c0db40ed868e01aa056c065005f00bc0568091005e0a0c0b1801b0192298c1038245009210340c982e5139603b41b5845101ee0d1448685f7064e0aca0b1c02f02c60a0a0f7c1ef0dc5058e24b8162853f125c5184283805e0a0c352802f015a00bc00d829f01210bc60d88285066e0d8c26184a8853f0324178420d861e0834250861285071c5c017c02f050629a4516829f01210a0e017801b047b0f9c22040f38aba02ca017c23d050608f40178a6b092e2992017c23d01e602441b78a8b150e294c1a581cb14c20fec13a802f15110dbe048836f06ee125c52b8a7304ee0fec1a581cb14ea00be017829086ef125c526436f892e29e211ec0f30036024403a823d14d10bc652e83d914910a0e0db8a82847b0a0c53f40f3945a28c403a8027892e28aa00dc01b01e6009a11bc37d0f9905960e181458fc609ba013c1650036289c0a28a3f148e009c5218a41146a0fec51b40619806018427341658036289c5238a3502ca290c51b83fb1481059600d8145144e28e40488a3506062902005c00b0005006e00d8145046e126c0b286a4846f006c0a2849b03360594538408780de0cbc04340278786009c21283390e4a0e9c21e82368037006c056801b028a02441b782f1047a10343e687cb06ce0c841a285f50bbe10d4102436f8e2e02441b781918f9a0fac26283dc8037006c53480750321006e0488145003628b414fca8514fe0a7c527425f83a2097c0b8429f83960a7c54083fb14b5006e0a28091003601d41b7c49b14f229cc5268a5703960fec14f8a748037006c0484333878e08aa182c00d18090c0e0e5829e85e3126c35242b186960c0c2f385fd18060bec1238343075e0ec41bb844f082909b61a582328357072c0f481aa803728bc00d826c853f0d2c15883ab06de31ec294822306e906ae1d18c210cb9064624d8a64828b06ac522814500ca06420d5c145093229841fe849b0f1229da013c3c3004e1c9418284590919056e064849714ad05160ad81ab02c605140d5425b869a182211ec0c914c506ae11e8a31148a2a0c0d58a5301222a2c543834b0396298413a8291080a2ff2124c34b0f3908f60488499144e291c51f8a3514820d2c0e58a3704ea0fec148802f148506de24b8a708357126c53b4191892e28ea0b1c0c914c1051624c80f3819228da076c0ed05e203ca08dc5190ca60644199814507d206ac0b1811b060d0646331818d09860f520b1c23d012609240c8414b84620f4c0a540878a32058c255825b010d059619787ca82bb0f4c0358425060e0a7a014c0290299022e00481bb06c605943c7815d011606da048c09101922962163c3ab0295024604882c714f60f94220c22b048a0ea4288845d0f8910ee22f80ee812329f4048849714dd0f9653d809114de0f9c24b8a7c858f28f4048849b14dd024653d83e5058e29ea014c3eb0f9a00a404880ee8873091422841a986d611944e4401b8696006a05bc0b7035200da216c36b18510ffe13a8afc846f116411b4297852e09fa1fec0c915050fce24d8b6887c7072c0e4899e877b126c570439395f2031c51b435b881a104c52d42a1892e2e7a07ac3eb01e9078e1c981e280fb01f429d82a10b6109de13b8b3b06b6293213bc3bd04ee09e45c043bd94ae09d453c427784ee09cc5ac416187fa05821c4c389137a072456a4389839e0fdc4ba40a7814e0ef41f94261871204ca119c22b07ce0eac11983a8816717fc130401b87c602cc00d404786a2011a1fbc1d10396264a1f0cb670a562d8a023c04705f50aae15583e104f209d452a43e19886292a1e6c0c5167d0cd619a82fa8483090448f43cb967227d40f48af28793031c38b43c196da031c52a43b781922d2a1d0c0c5149d0e7e0648b38872f031454241a386ce11ba0d0c1a10346024a1cac1c90b5a17521c3c1c9069a007c15e42b182960ac42124373869612ea00fc5bd0b6a15d42f38c1900a60bec00f8170842300240be417782ee262c24b898082ef126c24c89b48197072c300408981fe032a01ec001007a00dc044821102ed0dbe601834b0bb50d961d7832505f90d762a5854d09c90b5e2d585bd05ad0d562e782bc867f0d341c2848080db003403642618bd21d9210ac26104290cc6021809c863f0d440e880e5076505be0b7818c863b0104229431986420d9c18c431b8dba021218bc34b18060bec1d5832100fd00a61f587cd01de03fc233802885a3259c0e489d6853b091407a409988fe0262083c42d020d02fe16880be84330a7410c42dd801a0b72187c373063502fe21d80be8043008445243078a3213c4150814a8607072c2d585bd02e205d40e181c1049a07f411282270552145a180c1d10cb90be61a881ae848303244934023856e008a0fdc42f03f501fe21284b700fd08f6120823d0125) (ReplayFast.packedGroup 6 0x8942ba8611178a013c1e38229025a037a066c1130392308a05dc34d05a60bac05d40bd8b421ec416940b9811e0314064801b17a202f45a9846b04ea03fc00380c9135e0724300819301720a1205ec08f01922f445e080c500362d4c05e8251135d02f6064894d022616f42ba82d31795023e03a80cd026a023c4fd820d13f1023e09a80cd00ea02f41bb819f011e2e0c1ec8b8c811f023c05e419f80ea023c5b640bd826a03340cf80bd06aa0f644cf40bd85ea07dc014899b039202841b880bd13360bd416581dd170a0d4434941f7805207dc49f419f819a04d403a819f00ca0cda0cfc2a100ca2dac4cb840d039217641a187ab033d0a860328b7484b7031c2e4801a826b03344f680cd00ea00a44978b3d167e031c00d806504a22ce44c7825b069a18a405d8b40819b02a403a8135019a032403d8955018a006c0328251066e26e40e48113003e0d445ef40a980ea02a2066c07501920332106c06513ea0d544b1808f818e023a0fbc02912760d5448141ef869a0d2c4bb41618192275a075c0c9014d03460628a70800b03fc1048004815303240b44063869a038a01fc23d01a2316a015c465004f00ac05f8075004e2abc59d81f70c260a140c98b7b03961804133827718b605440318160804f0ce401580bf03ee0b943098193041a02a400d82a1082607bc01f83a906ce0274075802683df08d413c83e30c0102a617281f7041a1c8c0f783390056010c0a880a9066210141b383a9868a07ce24b85fd03e62d12106c02b04190e165a88363892e2d7a1accbeb092e2f221abc49717d10ce605f8075067200ae0fb80c500560bdc00d402b818a0c14015801a86730a6c5bb4337975a01ec5b6432b81922ac218fc34d049d0c0624b8be285e3125c5db409b872a0d3404d41db872a076a16bc9a90bba26f214dc49717110a6624b8b9684e70f8c3084235892e2d120f9c2af172d05a659f807b16b503365f2807b172502fe0f980bf02d2006c1828613032608d41e680cd0f4108d65b389c304e62e4a0f9c0bf02d21e1c00d4169817e0bb2073c3270519029e0538ab2817f0bdc0b081f70e4607bc0a880e703e617cc18e8093017e0a6407d416183ee00ae0a8802a8133116c04c402b80860cc404b802b031904ae0648b4681cf05440218473024a0a6c11a827e815304ac0548124814f01ec566400f8022003c1dc80e70752106c053835702d1039e1ef816101cd0b3e1f3822b0086054420f416b877605aa14ec3e700920074167829c81a30f9c068822a8563125c54e4269892e276212fc497157d058619c816084bb101400e420f892e2b420d4c0c90351083624b8ab683f7032454b41a9892e2b5a09fc01100820d6409f416786ce027c27f408f84a2006a000c001011d02ee0508166816f1f2c10787cc810f0d9c146407b80ea01ec0a3897500ca2af41a68aa70eb22b6413a8389038501ee032808701760ff4080807b028e01d41c481a9032a197430084990b5a09d45fb8bf117720fac05b41a9911e22445838b25130a102400f81c304d209d410f82b104ca09741f4832b03f5051e12883fc80f701ec03a89271292051c0d4408780ea2d8403a80bb15d201ec499819507fa08342e48993069e097c24c83e1010e2d92106c07500f624cc5a5834b04a2264c1c283008177019416b80bb07fa01d417883d9055e15d412889a905a6083450342f181760ff403a8bb306aa09444de42d781760ff403d807505ae01944a442d780f601d41aa81a984a2241a05dc18300ca02ea0b3c31f03a2064c25c835f099a1eda05dc07500520ff40b38ae9017608344f840bb80ea2a9c499807916c20d2c1288993059607741fb80a10d261b9405d416780ea2d2a014c08b005200e400d413580f606a40648075026a0fac0b341a9819201ec03a82f1163501ee03780c901160cdc03a82d700f610640d4834d028e2b6413a836306ce1fcc0f483db13ad06a603a813507d606a220cc029082f11ac00d4337819201d403d833709321f2c5b242d785ae00e6235803885af00a403a80c914d101ee17882d70832105c064807a8073001c62d803880f701d42358985069a2cac13a808b06c62a5c1b3807a88330bc4064807515d1105e1788075005210560648a3e85af0bc403a80c9160d08fe0e481c282af0b5c2fe85a08053031417880c700ea2be40ab81010051055e03a8156800b08fc002809288131ea420b40cd84f203321b9c41304f2100a18ccbbf17760fec5de422d818a024210ac2511335084651a825112f5083e1b383210519028e11680a2816f0d2c05b41f18a560dca0b7c09303e205ba08dc2790f85016602c8210816f17fc2f4834106320bea045c0090116000a036c04100d9021e08d808680fb111c03e4005800a02da0afc20f042901a60af806880c314ac03041b384ea07240d943bf88320efa1aac34d067e1d641aa43fd818a006a139c1c904e61802005c0430015086e62d82ec81ab316c06a821a87d307241a68c7a87cb03245a943d5867e268a0a3c34d039218242d585bd028d0f0e0648b6a87472cf40648b5a86fb038c2da43778022023a176c0c7003500e60a68363066e00e4176863686df03244d440e5869a03940b8430f89362cea159cc0b06810a2e19d8636850712645e341db869a076a0dbc06f067603f45e641a9893227020b3c49917c5)) (q (ReplayFast.packedGroup 6 0x2dca035c021009e034c0718077078a01ac0c4834703e61e72081c189172d03de0c4894681c7008403b80d3009e062414d40d3804203040718941009e0dac069807681c7013c060802100ee0dac24b80e301ee09142e48273168202f44c740f7973e10341d440e3928624bc11c894681a72e3405e85c9133903060108b850042013c59e81cb015b0bbc14d4021818202b40108077009e038c08180d3024e125c0c48a2101ee0e540594127878e00b424b8a0881a7034c081c2d5092e03245038a1d06062862071c19b015a008402784970192057450e40c180420304056804f092e0ccc50b40c1815a032450a40ad804201dc02780c1015a038c0cd836b092e01341e38405068a17d42fd85ff18321714210855d020600b45fc8961011e2efa081c2750fea14940f2852909ee088c110818b02e5038e0cd836b045201341eb8405068a125c2fb85f50bd6177c312831501c60c9c49c83171269038e0c48b4c815b030403b804f015a0c340cd8497020609d4093818904a2255c5f380e31375049e0c48bae815b030403b80ad009d040e0c48358805b146427883070059030602780770182040c064836b0276125c093836b17662564193828d04a20b5a09dc04f00ee0084060810301920dac24b813b04ea05946088347051d05962e48388827705745fb4127839617743088245176d040e0608077009e032412889b90392184424b824517c5038e1a880de81c32f7c11c83008183013c01080c912662d6c0608b4b011e2d82060c49702ba2d92041c0e30be90086041802100ee013c060822501a6125c07080cd031203de128896881c3062451240d3892e06244f940c1892e06245114083809e020c1b580770042030406982250336125c0c4825101c203dc04d89c481ef2efc06689aa81c3177418c40d3809e01dc010808306d6066c24b818904a2257c5de80e7138d0306027808306d601dc01081890182094406b8497169a039c4ca40c1809e01dc01080830b92035c00a83c500d60c2424b834706422654383879d014203842fb80f70e11020e02780770042020c11280c10312094408180cd01a5040e186835881a7125c4dd40c1809e01dc01080ad83120d8a041c18906ad00860278077004203244f886e50106071c03682d08107184412280ac804301dc0278083019203040698021020609441b58127064e023c14689bc824f026c48341038dca03b40e381c900da26a2076c611048a0bc2010c22506d62d2c0768933004216ac0ba8173038e064c07d82dd03c60632010c327061a16e42f385fd062a0d940d282fb068a125c1d88349089a0084457810281db0dac4998327051a264a069c04f0182020c064895b176a023c5f640c18106032403b804f175a2d6c06082af17bd03065f08955044a179c0d283ab018205945ad40c180820302041c04f00ee040409380c9027605bc2e4836b044a03b406980830b56125c0ba81730392064c10389c0810710cc2fe8341068a10a44de80a1019a020a069c3fb05be270a041c085010607ac069416f844a09440b2c9b9019a2f9209dc0c9002a31344df81c90c22125c1228bf2824f01dc2e481d5044a013c0648b5b06d6264c49980a1092e2d941038049032607940938172826b125c51140ed920e03344ae40e584f2059203bc01b07fa013c03b80e4811f0dac19385ee80ef023c1fe804f01da08f403b8b8506d604d45cc4077847a0abc2fe849700ed04d620983a880ef2e7c03b8b8881db023c1fe804f018e2e0c1b58b93104e125c0f28049172103ae14e8298811f0ff40478a4881cb031c4fd823d03a5033e24b8b728173125c4d1408f87fa013c0638b3f053a08d203bc36b07dd013e02780b900ed013e03b804f011e2b2c5578aa304ea24544ea825112e22b040678abb069a2b1406fc3530c2a1c0a067c04f011e2abc064819b158501de0278077011f013c03a808f1572274c55980291562244c2068aa1019e09444b780a100ca2ab41a684890bea305c3c88ab4819f023c027807503b1023e03a80eb009f023c02780df019e2ddc0cd8b6901ca09445c08b3b14ae09dc209829106962dea072c08f009e2cec0e58b7a819f023c0278b81167627dc06f88c7119226645bb80e5127a016c5b4834d03b6026c1ca818506d20db42ff82fb06860fc420380ce81cb072446380a103362da41a6835f070e039400f861b0652079c0f58199047e15d4135862916f6175c25c40df811e013c5c08b790d522cec5bb80ed16d2037c128899881db2de45bb825b133207245c08b7901da0d3c5bd40ed881a09c206fc40d091207242ec404f811e013c50980c501922734506825112ca27bc0668225141e067c505404f809e031405c801a81770f1407640b988d603fc00381f5041205bc17081b105d1013e04780b9018a006c027813501be02ec09d8251033f0134202819b04ea067c4d38217084e26c20cfc2750806102c5d2413b811e02e4062801b009e04d406f80bb04a204ec11283fb019a26c209dc2511366044c2de857505a62f4a05dc2511322066c5a480bb16a9037e498825103ea24140e480cd0c22088c112823b0dca037c4a7413596b2254c12889b7039207d4308823b026a05d411182250dca2f6c06fc093078e08a409d80de826b16ac2ba82d317ad013e5e4894b16a209444d680a10226072406685bd0446) (ReplayFast.packedGroup 6 0x126c04a8b69132e2dac014809718b60f0204bc00b12762ce40c189f507960a8c5b74095812a002c00980c918b61e6a04ac49b0016032c1b7800b030603245dc8727140e2e8c3fa8499005216dc5db89490af6068c3e6402382a2010c04a802304fe027404b82db056a0e34061409988e6010c0a88123027a107422c80ef0131045e1a881cf06fa0d4a08ac34d0465042e1e382e282070d343b1848881f701d40628a4c81ef00a449f40e380160fca06cc54f074100ce062854f0121008e0518013056e00cc0af802302f9032e00583b680af028c009811900ad025616c822f0065002e0cd800a805f126c141400b801605b401780f680d711ac048400b80ca01ac03280e30196126c081800b16f22f441fd81b680170cec07e81170cae0f3c06c8347018e006c00580fb02160d8404a8391082216f42da81930bfa30641d980db136d032e03280e30932126c065810396f603245e540cb8396032c147815d068e2f745bf8bc707f22f3a065c1cb0206065432e85a7180218d4085811501962de413a8bd0822f2ddc5e483fb1789045600a821a8217283c4fb83fb1425040e4a7893d07f6254a07dc0c7082d03de03280f700ca126c0648b7a81ef126c5e540f18932126c5ea40ed8192031c52e40e3802a00840718c5b07f9038e010821b156500be01780e281d709d41a940e381c6019400a80eb04a6316c182849b178229c45a98373135d03ae50f8b9318b60e5a071c065002a126c3d38c5b0d5100d60c18499006a2b22070c0c9173902fe0648b8a80f312640f0402f80f200bc010406b861e03240ad402f805e126c035806507c901f603887c280d7019459d402f805e01aa036c3d301fa0a9c1478231094601f427c406b80ca01ac24d80c9178101ae24d8b76805f126c017405782fa06d4036402f80ae01ac032802e80d7015c064806504a9015e051814b00d6019407081e9179a2de429580c50fea09d453885b5015a189420285c3135e04e40208129024a054c14b805680d7052c03280c901c210340f486a916fa02b4133806b127a06ec145406b80f200641518999017e01aa070c0e100ca2f42070c0c900ca2e0206fc07502d1034e17a8408814f01d405340bf890e04fa019c0a3006502ee01e8a96805700ac0024027804e0012051c1b9014500f605f80048043008400289d1007a275c03a8256810f0eb4607403d8dfe00860438021007a029c5614087810e00142af4087807a18641958021010e034c01480c90572244c550896f156a07bc05080ba810f021c19780fc81a709441e440c18496135c1b040bb83d206ba043c03d010e1862056c1451855021e19580650932031c064801b1572103412880c9015a1f2c3e68321155a021c4b740ad92f22afc1738adc80d704a4008831c809f19442e1404983d21fd201ec03d0042001424d81fa8043066c03a804900422a8a024c021000a03c201ec49b000a2a3a010c075000a00845628a93007a2b2c5578275185616ec1f3801d08421014293826f0a7a0f745634021800a126c54a800509362a645488a9f007a0dac1a582490bea17ec2ef862508420a4c4878a8f04ea00844b68317153609bc209846b144d00f603a803502c62a4a01ac49b0561004622f841c800b00140088ab1006a274c0278ab915420dac01e8913050a079455a8827069628a4332846b0e2900f60478ab4806b00d4002801103362ab201ac011000a2acc55c8ab1081a013c4e9836b068a17dc2bd8497156e031c5148049087207944898251055a0212008c005002200f40278035031209a201ec011000a058201ac011000a04ba008c005006a004402780c5003601ac05680bb018210e42358005009e037c0698275092e2b4401e82848183062406080df86d6083a060c0c104a2034e24b8ad1069a25e2060c49715a20a0448d40bb8312045a056c0c50036062412f406b8312125c56f4035806a0014027806b018a032400d8ad9159a2a9c024836b04ea07943f9834d04a225d2035c0050352013a01ac0050572004602d801080430d3c01a40118042004462683fc807b07943f940218042013c002806b031202b41b58117092e25e401e8ada815b245c5698973159e2a9413a80bb01bd026e1b582de80d70084002804f053a031414f4021828e013c002802106d6032456c891912ea02845538275092e2b5c02481e50636071201ec2df123500862998005800a00f4060400580d6008402780d3007a00145b78b41170a0dac04d899f08d603aa002c06b007a008402780ad16722dac0e582af06d617f40ab8345132e11ac00d810b022a03fc0028219028100f601080c5003611ac01e814c81a7034c0358021009e038c056849708722e5a056c0e103960abc2fe82490159038621c823481a7013c03580210192034c1b580e1092e03b42ee843917dd03b621c8b6481c32ecc5a581cb01d9034e0708b5a807b06c414280ff007901ae02d8021804201ac060c9fd009e125c500823913d901de59f83ad168501ae035804f004201dc06080d301ee125c08140f780ee01ac010804f0182034c07b808f0312033a07bc49701ed034e1b5812701a62dbc1938b41013617b424b899f068e2e5c07d81c705dd034e04780d2824f24ec4a189410696125c3ce89470bea177c3128c03062e0eb44a240d381a62ce2071cb3916de034e24b81cb05de))) (q (q (ReplayFast.packedGroup 6 0x6240134099818a291a04bc09f06bd021e0648b128107032448f407d81922bda039c0c9160101c61c980c50829019e24c807300e201d40088067032a01f45c88b89018e006c005825107aa2dca03ec07300ce0654038801100fa031c00d80b1010627e40f480810429020e03e8011018e006c128807300ce065403e80710162020c0398071039202040b881e90b56280c2fe840d046d020e4b181ab133d01f6039806700e201d405889fb03562e32033c0710052126403a830d01ee25044a380c70016243403380b704a2240a039c0710022008424c80b1156d01c624d807d01c62ddc038807301062e042068b7d010e2dea038c49b16ee01f4071807100e6020e1818b7a80e3126c5bc8b7700fa2e040718b7d16f6072c03881f081030724303407d89360044557407784c20ed201ac011006901ce24c81f880e30964314406796d200a449d404f8a56013a031c49909362ea202cc10906a500ee00481bb03be02ba019c009037602bc19d82cd026200ea008c01100660fb40088057829a01060dd8058806700440dd80328047053400e83e70242008a019c0ff002605f41668131006d008e00e822b07ce10ec3e24011802201d400580330932126c0208b6917522eac0118ba516922e845d3852b009e0c144d3404f809e03aa020c49b0932004403a804116fe2dec1368b76808300440198013060a316c020849b00ea03c44d881151785010624d849900ea08b41a580c5046629da019c01100ea002c020849909362d245028bab16d22ea413a8051174e2e94019801c80a300c402b4041802201d40208051061e126c13b89f718562dec0798b7680af0134114810b08b210fc21140518082004403a849b04ee126c02880c5002201d44e68c2b14e61574059809080a3126c07d8010809309741374041802200c40208057010a02542028153063a099c15d82b500ea126424d804916ae28445ec8bdd015a03c2024c3e70a2101060088041009201d424d84990306018c1a6823312a20144508406380ea05dc119834b136101460f48075069a0a8c11980f08093126c03a8079022a2642020c07509362d444a58a0b135a07a405082f9178500c6009804d0062042a019c4050159008e118801300e5004601182310026004424c807d0016004c01182310022126403880410b0e00cc04281c700e601dc5f18bef04ea03141a58a8301320a42020c011004608c4009849900cd00460118033093201042c38085038e08c4009800b00e603245cf8b9700922e241a5842b00a2099c0088a60808308c4009807302b100462a48095063a0f440084033804608c400980330082126424d806700c601f60398b9080c7161c0e382310026002c038807704ea070c2da8063138206444d7407780e62fda038c073176d019e0398b64808300cc0118587038e08c4009800b0932010420680c90092019c03989a280cf12241a68082809301cc5b94041893208c400980c900e62e7a019c023006608c4009849900e62f8a019c3a30046126424d823100160f0c0648b89058e0202011c023012e00cc5c780c50a9e2a02019c033012e010403b8023010a012429b8b8d0a560944033807114b60d6c08d4049804601f403b8041012e00cc24d8013018a31345388a7f180a0d2c4e78759009100ce04b802300662e0a04bc041004601f404b809d01922e541a580db0932126c2fa8b9b16fa177c0a484ee813b004c2068087189a03b204bc0230026031c045cc4d012101060118041172603142a78a848083008c03e80bf01c2126c00980c917322e0404380c7011630142028a6300ae04a409c8041061501de03b8b3f01b2008a03bc09700fa055420680c900ee303c5a04099880a025204bc12b16cd025609c8041071604a2042c013045e075c0c0407d8132126c24c8085012e008c009800b013a2ed45d98b6d176e2e8c2958275012a08bc29b8c4d081e019c03e40958146004c0bf8181012a046204ec00b002610340648b6f16e2301400589f5015a094415540958a86025204cc00b177203245ba409780162d2c005839e812b0fac3e582430946143a042c00b07862eb2028c27908260a42011c013012a008c24d8051173a2df45c78b87168626842068029069a12244a285f5182e081462d89ff0e062e52028c49b004602540288085133a2de45c18499016e2e42042c3ad010202144d2840d010e267a042c3ad069a0174159840d06ce2e0424c87cd173d0206009899b16ee02044fc8c5b0425020607b81e9014212645c487cd0f960d9c190808505fa177c2bc4051968e2cf403b8b3f131e103402e4023812a004c24d8097004603245fa8be1137e2f3413a834d018a2a0462d8a1b03d212643f983f517e5008e04a849b012e004c064809d004626bc4e180c512d6316c4b380490eb20d2c4de4023812a126c04b80c9013a014404e8013018a02041a6802318b61d640758a7e804729c401180988103316c5424051869a030c028875901d6012450c405184ea0d3447188e1141a07a402487f30b6e16f41b683690af615d42f385fd05fe0bcc24483b1075e16242c58c330b2a0cb4050861b010201440e6810681872f4424c80b717ed02760098be5178226e413a802912aa03140488c5b142a07a424c8c2b01422f8c2db87cd0af603d204bc0c913262d6c5a98499016e2d9204ac0130016) (ReplayFast.packedGroup 6 0x2403a82511322066c5a4809d15ca01e403a822b003a0eac202805d16a1002624d800900560202004c0090056126c0f280430046028c03a807d06d601a402f80450112007404c40b58b5a15740bc821f047d0266051807d06d6125c04c892a811310141a2801f0bfe1574089405f8146038402f819b0179017e1b5805e80d300ac24d800903ca010c01180a300fa0dac034801f019a0894026800080d311ac24d802b00fa00240f28043009a053400080dd044a0f1405e80b5130d008e1bf802300fa0d9c0008225003e03340a180bd00be0bdc070405f864e034c2f640438042027c021837f04a2017c03e836712da039c5484023877e05ac1bf862701d20afa004c49b001200ac062809f004624740a682f70422028c03e836b009a03741d583c500d22b8a026c14d078e013408e80888047008c07082bd0b6a30640bd800103360134490840501e2102c03e402380fa007c13a81c50b6a306417b80a304a201d42168405009a00040bd802302ed027e01082f7121d002624d802b00120206128897b0102066c571408180fa0d3411980be8013126c00c802b01e207142de80810042094403e896d00122a62040c08101e207142da8c190b7a179c0158251013e03bc0cd897e81df00ac0bd800103360f1c11580ee813f06941d584970456262c1c3807c8103027c04080f1038a16d460c85bd0bfa179c2db85af00ea03cc491891504a2241424c817b12a20ccc4a740f380ea001c0798021059e00d2079c195043a061a003c07504a226040cd8b030206001a040c0c500ea03cc07a808114f103d6079802b0936007a040c9531596027c1288081003d03ce00880b3003d03c613a80f1003e02cc01540f184ea004403a849b12a609dc56582510103065404089b681df125c58640ed80ea03ae00b8b3a81c701d44fb40d384a2034a070c251120102f6128897e81332cbc05e817680930944038401f9602012400f898d08d6026200fc0ab161e01cc03a8b1900fa0d34119801e809301cc03e8075163224b402480ab161d036e03a8bac81b303140334093812600aa04dc01100f900ee0dd84a909b200ea024c09b131a0d345788327182610141d38b310756012204dc327060a028c1b5809b0bd9032e2ac83428157066c039c0731655026e03e834b1661025e56180111625025629581cf185a03aa047c07500f62be2046c0bb00ea2a4a034c34d056501060648984806f010c091401f892e2cda00bc06715e9003e24b8afe801b01d422b40098bfa15d41a7879102ce1682001c101075a0bfc06485e30bd217942b98c010b5a18142c7835d00060e740048ae1151e072411f848102ea070402a81fd049a089c154808d00d100261d680c90026002448f81bb015e03fc31b8037038e01f4190809680132b840248afa8007041403e4001835a00040558a428003000454d800d1252002462d8041000500360008a9b001a028c0098c5a801b01f403a8b17001a2c2c0478b2c801b000454d8aed002e2cb40558a43035a01d458b807d001a24a4007898918b6026c051400f835a02ac5218075162e003c04a400d8156290c235800100662a6a000caed01962c5c03e8b2d0396225c0008b0b069600344c480d9003e070c1c780db0b560a1c0ba40db870e072c1a5801f03860aa41c7833f0c5206640cb84b90bae0e041bc85ec81b300344c480cb162e01f4596800116160d2c57681cb1132225c1c78759067e16ac0e081c302ea07f41548287049a15a2006c0cb162e01d4593800d189a0362000c05f0196000458b40cb95fa038403e8b35092e2ccc59680ed15fa2bb408881cb038616f42fe80cb13120d3c20180db080a007459340cb84462bb40e581c30b7a179c2a483ab18062c2c07180ca81db0ffc57640e384460f142a440e1818a290a06cc0c71485032e0648b268157031457e4095892e2cca045c2c9039606fa03ec07d1636032c04580d91529022e03e808b1635001e57380ab01b22a5417a8983012a072400340d980d60382065c19b160901ae071816d00fa036458d4025804a2a5403a8b1100d6032a012caf700ea2c440cd8b05019600940dd82a7163d009659180c9004a2c6a035c02900d5022e03a806b962203b4077806b13060724573406b95ee0314035808a81df2bdc58f8225092e2c8458f80ef07560eb41158b1a81df2c740ba85a90b1e2c7c273852b164503b624b8b2100fa0ccc58d408b80fa2c6c065800d15ee031404540cb8196260c0768333163e24941938af7044a099458e40ed952a0364071c051163d038603e8b1a81b32a545918025804a2c72003c98303862c1458e848f022e007c0038924815709d457b40958446033457b4049839e0dec17f85e30ae630043c8861b03820d4c055833d0552133a012c0751622125c5908ae715ee09d4009819b160a0124111817f022e110c0c98983124a0c9c01280c50cb2024404a826e8093043c13a852b09ce18ec32a80488197125c59040b5848e072c05a40c38e922ca205fc49715dd02ce009811e8147028c0864095880a0252058c1350936279c2498004815b062414e4095810a0252051c07513c2053c4ed822b01460f144ef40a393ba27ac13a801d080a08ac1d583e700ea27840118909064e279417e85e30caa09bc29389e70a7a0f72049c62103ea024c11d81f50342063a04fc03d013b)) (q (ReplayFast.packedGroup 6 0x2001c001000a000c007800b0072004c051816d00fa023c041834d0392005430d4013839201f41a68759047e099c01b8473025a1014065400b800e01c2001c0070016001c00b80130032000c0518c5b00e10066003800100520902001c001000a01f41a68003019200543818afa802b0d342b98c170bc617d400a400381420d34001835f0c360c8460b85f50b81005e5478007019202ea00ac2ff07361222002c005002e00545794017800a00540338b38802b001400080c9000e2c1c5a5801100ce01ec06d4001802a000424d80c901d5005600380010932126c0028b79012e2f3c00a89af04a2034200ac00717462d4c0038bd10022033405a822304c618ac1ba852905862f2a000c007000a00540078001160e2be403e831f000e16f45748003038609d40394003800e2ba40e78b248003001432080c900fa001c038800f15c2005424b8aff002e2a3c1a6800300020c0c57d4017800e003c0228015092e001432080c915fe01c403e834d0006000411882a70b0e0a941ba400f800e002e005804912f9002e0038041000e0122002c00b001e016c002806f002b2b9400b8007010d001600780050066003c005801900160014007805b01160cec07e8657079e077400a801f00420004112808b01560074066898680430074575401f80160014007805b0116195c1e7833b01fa077400a8afb003b000405585350a561dc418883130efe04dc3c14019800e016c00c80bb013e0bb2007c007002a003c08f803c801f019400f800f00162b82007c01f002e007c007800b123e002c03e801d018e28dc00a800b18b6028c1b582df00162bea00fc0c9001d0076002800b0c89003e003800b000a261400f801d0176001c0058af900da003c0108b25069e01f2010c0070156000404a8b24803f001400a800b00420cbc3af80a501fa0f3c060401d800a001c0058985001e0574055800103662be2002c007003a0014005802304a2007c0ae8401003600040638007001e2c940728007001e0b1405d4023803a0014128800b003601940638020803b005408f801c8043001c061401d84a2001c00580708013031c004400f800e002c5744009946a004400d40078012001c007801d0046007403e826d003a066c012400f803a003c0764009803a126c004401d803a009c02881a701f2184c010802b005a001c03a8b8113322cec49e8b7d16f6038c5b483510a561c0c17582c2804300ac010802d000e033a016c1bd004d008600380b905ea125c5cb802116e500ae0498085004d00960038af2804300bc016802100620ec401587af004a0d4a015c1cf06a216f42da85750c4a1e4402a82c309720cf4297804a804b00bc0e7802d06a2008415480250ae615d42f1862905f60b0c25c83230a5614bc100802b0405009615481e5005a00c41d8849b005e073c1a88021008a1e4402a81ff051204cc2c88597096a158c0f6833d0e0612e43148007049e24fc1428024806300d4017402b805618ba017c351005e125c1198007168900be0038b3c805b00bc0188b5d005e0d4401683ab05fe178c2fc80310042294401d879d01aa02c2018c3c7005b0d4401882fb005e178c2fc803f074e1014609802d06c500c60178351064e00c42948047126e010c25d81c703a202bc5544047806214a4193802f06a20e9c1d28459008e12ec0e8843d084601440268910808f0e9c20286290bfa12240168075070900c60178075006218a42fe8043074e101424484250709010e31485fd007f0e9c01dc40509122d72018c02f0062001c5a14031808a0084190832700620d4403f804d01ad00c6485803b003500be1a88399039e00d4018833500aa0c9419185750b7a18a43d782c3097210bc100802e806300d41a88021073200c416186290c56179c2ae82fb06a60c94144803e80630a540e78351009e1e440188043008d013e14a83510ae6178c17d8043864a00fe218807680630a542188030806b073c1a8802105fe0dec2f185730b1a1e4402a82c3052a10dc018c04b067900ae2e6800704f5008624b80208047001c57d402180620074011802117f2073c1a8802b12c20b0419385e3066a300402c402b806203e4015403180460364010801e804700840038b4680430e6401082790046073c1a883530b7a16d42ba85e70c4a014c02a82fb05fe0b0c25c838308620c94295820b005f0ed423c860a80470084003806715f6007414c4021800e008401583bc80430044570801d046900162df8004803b00fc056400981da001e0cd80070012004c62d80570046008404d801101460dac0188001092e017c017822b003a0eac202805d003e2b8c0278b08805f2c34073892a804700240038013006209440088075023e01ac4c0800115ca007c0278b1480130314048800700120314010819b002228e40088a41069608cc13e40218166001a004c0070022031403a80b31475001e062801b000e002416780208013001c0cd82510046002403a822b003a0eac1e38405005e269c5d381b3175500be03a802f136e26cc4d6822500c226c2017c05d178a06cc5e44007804e0944011800900ea00bc01a8043130202d42ff85e9000d010e0058062806b01d41cc808d00162aea017c027001201d41cc802f006a0232017c02704a201d40bb80270046002405a85ff0bd2001c03a8103005d001e003801e8047) (q (ReplayFast.packedGroup 2 0xf2000c0070002000c008800500ce00a4004800b019201ec4aa8be5032a0672005c067002203240534009800e000c002806700220004062801b04a2032403d89b8800b000c00880050002037c00480c909322cf405b8b448013000c008800101be002c4c782510011002e001801101520002001c003001a) (ReplayFast.packedGroup 0 0x380010166))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18801 : (runProg 6 (evenMask 217) (s18801,get4 s18801 0) p18801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h67 h74 h75 h85 h89 h114 h116 h117 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u52 := (R u116 Z2628 116)
  have u118 := (R u119 (R u117 (R u113 Z2708 113) 117) 119)
  have u125 := (R u119 (R u117 (R u113 Z2718 113) 117) 119)
  have u101 := (R u119 (R u117 (R u113 Z2719 113) 117) 119)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s18801 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5992,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1210 32),(R Z7126 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 Z2274 112),Z3672⟩,⟨⟨(R (R Z321 u3 3) u5 5),(R Z6398 u125 125),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R (R Z1516 u85 85) u125 125),Z7471,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,(R u112 Z2475 112),Z4767⟩,⟨⟨Z618,Z6718,Z618,Z618⟩,⟨Z1749,(R (R Z7587 u89 89) u125 125),Z1749,Z1749⟩,(R u51 Z3016 51),Z5091⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z6962,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u48 Z2047 48),(R (R Z7704 u89 89) u125 125),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3393,Z5487⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),(R Z6072 u101 101),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z1276 u17 17) u57 57),(R Z7165 u118 118),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,(R Z2344 u125 125),Z3763⟩,⟨⟨Z354,(R Z6453 u85 85),Z354,Z354⟩,⟨(R u96 Z1558 96),(R (R Z7501 u85 85) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u116 Z2673 116),Z4858⟩,⟨⟨Z659,Z6808,Z659,Z659⟩,⟨Z1818,(R Z7610 u101 101),Z1818,Z1818⟩,Z3115,Z5185⟩,⟨⟨Z1016,(R Z6989 u89 89),Z1016,Z1016⟩,⟨Z2110,(R Z7733 u101 101),Z2110,Z2110⟩,Z3467,Z5661⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6296,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1404,(R Z7418 u118 118),Z1404,Z1404⟩,(R u112 Z2385 112),Z3854⟩,⟨⟨Z404,(R (R Z6489 u85 85) u125 125),Z404,Z404⟩,⟨(R u96 Z1605 96),(R Z7531 u101 101),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u119 Z2822 119),Z4921⟩,⟨⟨(R u74 Z714 74),(R Z6832 u89 89),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z7638 u85 85) u89 89) u118 118),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R Z3235 u55 55),Z5264⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z7020,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u74 Z2169 74),(R Z7769 u101 101),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3528,Z5744⟩⟩,⟨⟨⟨Z283,(R Z6332 u118 118),Z283,Z283⟩,⟨(R u96 Z1450 96),(R Z7442 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2432 112),Z3876⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z6573,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1649 96),(R (R Z7567 u85 85) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2962,Z5028⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6883 u125 125),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1974 u101 101) u118 118),(R (R Z7668 u85 85) u118 118),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,Z3333,Z5368⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z7098,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u75 Z2228 75),(R Z7800 u101 101),(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3633,Z5852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z6020,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z1219 32),Z7135,(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2305,Z3710⟩,⟨⟨Z329,(R Z6404 u85 85),Z329,Z329⟩,⟨(R u32 Z1522 32),Z7486,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2479 112),Z4775⟩,⟨⟨(R u9 Z624 9),Z6735,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z7592 u118 118),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,Z3044,Z5139⟩,⟨⟨Z967,Z6968,Z967,Z967⟩,⟨(R u112 Z2061 112),(R (R Z7710 u89 89) u101 101),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3433,Z5508⟩⟩,⟨⟨⟨Z179,(R Z6100 u125 125),Z179,Z179⟩,⟨(R Z1330 u10 10),(R Z7400 u89 89),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u48 Z2350 48),Z3816⟩,⟨⟨Z360,(R (R Z6461 u85 85) u101 101),Z360,Z360⟩,⟨(R u32 Z1574 32),(R Z7509 u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z4900⟩,⟨⟨(R Z669 u73 73),Z6815,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1831,Z7616,Z1831,Z1831⟩,Z3158,Z5211⟩,⟨⟨Z1021,Z6994,Z1021,Z1021⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z7739,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3493,Z5692⟩⟩,⟨⟨⟨Z262,(R Z6302 u85 85),Z262,Z262⟩,⟨(R u32 Z1419 32),(R (R Z7423 u85 85) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2389 112),Z3861⟩,⟨⟨(R u9 (R u1 Z426 1) 9),(R Z6499 u89 89),(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u32 Z1627 32),Z7537,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u119 Z2833 119),Z4926⟩,⟨⟨(R Z746 u11 11),Z6841,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1925,(R Z7643 u85 85),Z1925,Z1925⟩,(R u48 (R u32 Z3274 32) 48),Z5284⟩,⟨⟨Z1101,Z7068,Z1101,Z1101⟩,⟨Z2176,(R (R Z7775 u101 101) u125 125),Z2176,Z2176⟩,Z3566,Z5785⟩⟩,⟨⟨⟨Z289,(R Z6348 u125 125),Z289,Z289⟩,⟨Z1471,Z7446,Z1471,Z1471⟩,(R u112 Z2437 112),Z3885⟩,⟨⟨(R u75 Z548 75),(R Z6604 u101 101),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1653 96),(R Z7571 u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2984,Z5058⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6899,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1981,(R Z7688 u89 89),Z1981,Z1981⟩,Z3341,Z5442⟩,⟨⟨Z1160,Z7105,Z1160,Z1160⟩,⟨Z2232,(R Z7815 u101 101),Z2232,Z2232⟩,Z3641,Z5864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z6042,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1235 96),Z7143,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2314,Z3733⟩,⟨⟨Z341,Z6423,Z341,Z341⟩,⟨(R u32 Z1533 32),Z7491,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2484 112),Z4802⟩,⟨⟨(R u9 Z631 9),(R Z6794 u85 85),(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u51 Z1771 51),(R Z7597 u101 101),(R u51 Z1771 51),(R u51 Z1771 51)⟩,(R (R Z3051 u115 115) u121 121),Z5145⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6973 u85 85),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2070 112),(R Z7716 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3451,Z5586⟩⟩,⟨⟨⟨Z185,Z6132,Z185,Z185⟩,⟨(R u74 Z1353 74),Z7409,(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u48 Z2361 48),Z3827⟩,⟨⟨Z380,(R Z6468 u85 85),Z380,Z380⟩,⟨(R u32 Z1580 32),(R (R Z7514 u89 89) u101 101),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2749,Z4907⟩,⟨⟨(R Z693 u10 10),(R Z6820 u85 85),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1848,(R (R Z7626 u118 118) u125 125),Z1848,Z1848⟩,Z3181,Z5216⟩,⟨⟨(R u116 Z1025 116),(R Z7004 u118 118),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z2153,(R (R Z7747 u101 101) u125 125),Z2153,Z2153⟩,Z3510,Z5707⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z6314,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1426 32),(R Z7431 u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2405 48),Z3866⟩,⟨⟨(R u74 Z500 74),(R Z6540 u101 101),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u32 Z1634 32),(R Z7544 u101 101),(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R Z2864 u55 55),Z4932⟩,⟨⟨(R u75 Z761 75),Z6854,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1943,(R (R Z7652 u85 85) u101 101),Z1943,Z1943⟩,(R u112 (R u96 Z3300 96) 112),Z5304⟩,⟨⟨Z1114,Z7082,Z1114,Z1114⟩,⟨(R u74 Z2181 74),(R Z7781 u125 125),(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3614,Z5812⟩⟩,⟨⟨⟨Z296,(R Z6357 u89 89),Z296,Z296⟩,⟨Z1482,Z7454,Z1482,Z1482⟩,(R u48 Z2464 48),Z4736⟩,⟨⟨(R u75 (R Z561 u73 73) 75),(R (R Z6628 u101 101) u125 125),(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1657 96),(R (R Z7577 u85 85) u125 125),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z2993 u114 114) u121 121),Z5063⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6950,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u119 Z2009 119),(R Z7694 u89 89),(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z3372,Z5471⟩,⟨⟨(R u119 Z1181 119),(R Z7111 u85 85),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2253 48),(R (R Z7826 u118 118) u125 125),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3656,Z5870⟩⟩⟩,⟨⟨⟨⟨Z141,Z6052,Z141,Z141⟩,⟨(R u96 Z1245 96),(R Z7153 u118 118),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2328,Z3759⟩,⟨⟨(R Z348 u67 67),Z6439,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1547 96),(R Z7496 u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u51 (R u49 Z2590 49) 51),Z4848⟩,⟨⟨Z647,Z6799,Z647,Z647⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z7604 u125 125),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R u116 Z3080 116),Z5167⟩,⟨⟨Z1003,(R Z6983 u89 89),Z1003,Z1003⟩,⟨Z2083,(R (R (R Z7726 u89 89) u118 118) u125 125),Z2083,Z2083⟩,Z3456,Z5645⟩⟩,⟨⟨⟨(R Z189 u67 67),Z6160,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1383 u11 11),Z7413,(R Z1383 u11 11),(R Z1383 u11 11)⟩,(R u112 Z2375 112),Z3831⟩,⟨⟨Z398,(R Z6481 u85 85),Z398,Z398⟩,⟨(R u96 Z1601 96),(R (R Z7521 u89 89) u125 125),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R Z2757 u50 50) u53 53),Z4913⟩,⟨⟨(R u74 Z702 74),(R Z6827 u85 85),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u116 Z1856 116),(R (R Z7633 u85 85) u89 89),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R Z3207 u125 125),Z5256⟩,⟨⟨(R u116 Z1030 116),(R Z7009 u101 101),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2164,(R Z7753 u125 125),Z2164,Z2164⟩,Z3521,Z5723⟩⟩,⟨⟨⟨Z276,(R Z6320 u101 101),Z276,Z276⟩,⟨(R u96 Z1440 96),(R (R Z7436 u89 89) u101 101),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2428 112),Z3871⟩,⟨⟨(R u74 Z505 74),Z6564,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1643 96),(R Z7551 u125 125),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u119 (R u116 Z2873 116) 119),Z4936⟩,⟨⟨Z774,(R Z6864 u118 118),Z774,Z774⟩,⟨Z1968,(R (R Z7659 u85 85) u125 125),Z1968,Z1968⟩,Z3318,Z5309⟩,⟨⟨(R Z1142 u85 85),Z7093,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2212 u11 11),Z7794,(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3618,Z5816⟩⟩,⟨⟨⟨Z300,Z6376,Z300,Z300⟩,⟨Z1486,(R Z7460 u125 125),Z1486,Z1486⟩,(R u48 Z2471 48),Z4753⟩,⟨⟨(R (R Z588 u10 10) u11 11),(R Z6680 u118 118),(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z7581 u89 89),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R Z2998 u114 114),Z5069⟩,⟨⟨Z923,Z6957,Z923,Z923⟩,⟨(R u48 Z2038 48),(R Z7698 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3382,Z5479⟩,⟨⟨(R Z1195 u85 85),(R (R Z7120 u89 89) u101 101),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2260 48),(R (R Z7848 u118 118) u125 125),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3665,(R Z5951 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R Z6000 u101 101),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨(R u32 Z1215 32),(R (R Z7127 u89 89) u125 125),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2279 112),Z3683⟩,⟨⟨(R (R Z322 u3 3) u5 5),(R Z6400 u125 125),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z7472,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,(R u112 Z2476 112),Z4769⟩,⟨⟨(R u9 Z619 9),(R Z6720 u89 89),(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1756,Z7588,Z1756,Z1756⟩,Z3031,Z5101⟩,⟨⟨Z936,(R Z6963 u101 101),Z936,Z936⟩,⟨(R u48 Z2048 48),(R (R Z7705 u89 89) u101 101),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3394,Z5497⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z6084 u118 118),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1307,Z7170,Z1307,Z1307⟩,(R (R Z2345 u101 101) u125 125),Z3764⟩,⟨⟨Z356,(R Z6456 u85 85),Z356,Z356⟩,⟨(R u96 Z1559 96),(R Z7503 u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u116 Z2674 116),Z4871⟩,⟨⟨(R Z665 u73 73),Z6809,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1819,(R (R Z7611 u101 101) u125 125),Z1819,Z1819⟩,Z3121,Z5186⟩,⟨⟨Z1017,(R Z6990 u89 89),Z1017,Z1017⟩,⟨(R (R Z2130 u97 97) u121 121),Z7734,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3488,Z5678⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6298,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u75 Z1405 75),Z7420,(R u75 Z1405 75),(R u75 Z1405 75)⟩,(R u112 Z2386 112),Z3858⟩,⟨⟨Z405,(R (R Z6492 u85 85) u125 125),Z405,Z405⟩,⟨(R u96 Z1606 96),Z7532,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u119 Z2823 119),Z4922⟩,⟨⟨Z721,(R (R Z6834 u89 89) u118 118),Z721,Z721⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7640 u85 85) u89 89),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u119 Z3255 119),Z5265⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z7021 u125 125),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2170,(R (R Z7771 u101 101) u118 118),Z2170,Z2170⟩,Z3536,Z5745⟩⟩,⟨⟨⟨Z284,Z6338,Z284,Z284⟩,⟨(R u96 Z1451 96),(R (R Z7443 u89 89) u125 125),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2433 112),Z3880⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z6575,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1650 96),(R Z7568 u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2965,Z5053⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6890 u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1975 u101 101) u118 118),(R Z7670 u85 85),(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,Z3335,Z5414⟩,⟨⟨(R Z1147 u118 118),Z7100,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2229,(R Z7801 u101 101),Z2229,Z2229⟩,Z3635,Z5859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z6024,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1221 32),(R Z7137 u101 101),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2311,Z3712⟩,⟨⟨Z330,Z6412,Z330,Z330⟩,⟨(R u32 Z1523 32),(R Z7488 u125 125),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2480 112),Z4777⟩,⟨⟨(R u9 Z625 9),(R Z6781 u85 85),(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R (R Z1763 u97 97) u114 114),Z7594,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,(R (R Z3046 u115 115) u121 121),Z5140⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6969,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u112 Z2064 112),(R (R (R Z7711 u89 89) u101 101) u125 125),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3434,Z5537⟩⟩,⟨⟨⟨Z180,Z6110,Z180,Z180⟩,⟨(R Z1333 u10 10),Z7402,(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u48 Z2351 48),Z3817⟩,⟨⟨Z365,(R (R Z6464 u85 85) u101 101),Z365,Z365⟩,⟨(R u32 Z1575 32),(R Z7510 u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z4903⟩,⟨⟨(R Z670 u73 73),Z6816,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1833,(R Z7617 u125 125),Z1833,Z1833⟩,Z3163,Z5212⟩,⟨⟨(R u116 Z1022 116),Z6999,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z2136,(R Z7740 u125 125),Z2136,Z2136⟩,Z3495,Z5700⟩⟩,⟨⟨⟨Z263,(R Z6306 u89 89),Z263,Z263⟩,⟨(R u32 Z1420 32),(R Z7424 u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2390 112),Z3862⟩,⟨⟨(R u74 Z497 74),(R (R Z6501 u89 89) u101 101),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1628 32),(R Z7538 u125 125),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u119 (R Z2838 u115 115) 119),Z4927⟩,⟨⟨(R Z747 u11 11),(R Z6848 u101 101),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1930,(R Z7645 u85 85),Z1930,Z1930⟩,(R u48 (R u32 Z3280 32) 48),Z5287⟩,⟨⟨Z1102,(R Z7071 u89 89),Z1102,Z1102⟩,⟨(R u74 Z2177 74),(R Z7777 u118 118),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3572,Z5801⟩⟩,⟨⟨⟨Z293,Z6352,Z293,Z293⟩,⟨Z1475,Z7451,Z1475,Z1475⟩,(R u48 Z2457 48),Z3886⟩,⟨⟨(R u75 Z557 75),(R (R Z6612 u101 101) u118 118),(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1654 96),(R (R Z7573 u85 85) u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2985,Z5059⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6939,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1990,(R (R Z7689 u89 89) u101 101),Z1990,Z1990⟩,Z3352,Z5453⟩,⟨⟨Z1162,(R Z7106 u125 125),Z1162,Z1162⟩,⟨(R u75 Z2235 75),(R (R Z7817 u101 101) u125 125),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3644,Z5865⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z6044,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u96 Z1238 96),(R Z7144 u125 125),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2315,Z3741⟩,⟨⟨Z342,Z6424,Z342,Z342⟩,⟨(R u32 Z1534 32),Z7492,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2485 112),Z4804⟩,⟨⟨Z634,(R Z6795 u89 89),Z634,Z634⟩,⟨(R u51 Z1773 51),Z7598,(R u51 Z1773 51),(R u51 Z1773 51)⟩,Z3075,Z5146⟩,⟨⟨Z989,(R Z6975 u85 85),Z989,Z989⟩,⟨(R u112 Z2071 112),(R (R Z7717 u89 89) u125 125),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3452,Z5597⟩⟩,⟨⟨⟨Z186,(R Z6140 u101 101),Z186,Z186⟩,⟨(R Z1355 u89 89),(R Z7410 u125 125),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u48 Z2362 48),Z3828⟩,⟨⟨Z385,(R (R Z6473 u85 85) u118 118),Z385,Z385⟩,⟨(R u32 Z1582 32),(R Z7515 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2750,Z4910⟩,⟨⟨(R Z694 u10 10),(R Z6822 u85 85),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u116 Z1850 116),Z7630,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z3182,Z5224⟩,⟨⟨Z1027,Z7006,Z1027,Z1027⟩,⟨(R Z2158 u10 10),(R Z7749 u118 118),(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3514,Z5712⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z6316,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1430 32),(R Z7432 u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2408 48),Z3868⟩,⟨⟨(R u74 Z501 74),Z6544,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1637 32),(R (R Z7545 u101 101) u125 125),(R u32 Z1637 32),(R u32 Z1637 32)⟩,(R (R Z2865 u52 52) u55 55),Z4933⟩,⟨⟨(R u75 Z762 75),(R Z6855 u125 125),(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1946,(R Z7653 u85 85),Z1946,Z1946⟩,(R u112 (R u96 Z3306 96) 112),Z5305⟩,⟨⟨Z1121,(R Z7084 u89 89),Z1121,Z1121⟩,⟨(R u74 Z2182 74),(R Z7788 u118 118),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3615,Z5813⟩⟩,⟨⟨⟨Z297,Z6364,Z297,Z297⟩,⟨Z1483,(R Z7456 u118 118),Z1483,Z1483⟩,(R u48 Z2465 48),Z4737⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R Z6636 u118 118),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1658 96),(R Z7578 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z2994 u114 114) u121 121),Z5065⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6951 u101 101),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u119 Z2022 119),(R Z7695 u89 89),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3375,Z5476⟩,⟨⟨Z1191,(R Z7116 u85 85),Z1191,Z1191⟩,⟨(R u48 Z2254 48),Z7830,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3658,Z5871⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6056 u85 85),Z158,Z158⟩,⟨(R u96 Z1247 96),Z7155,(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2334,Z3760⟩,⟨⟨(R Z351 u67 67),Z6440,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1548 96),Z7498,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u51 (R u49 Z2591 49) 51),Z4850⟩,⟨⟨Z652,Z6804,Z652,Z652⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7605 u101 101),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z3101,Z5178⟩,⟨⟨Z1010,(R (R Z6984 u89 89) u101 101),Z1010,Z1010⟩,⟨(R u9 Z2090 9),(R Z7730 u89 89),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3458,Z5649⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z6168 u125 125),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u75 Z1394 75),Z7414,(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R u112 Z2376 112),Z3845⟩,⟨⟨Z400,(R Z6484 u85 85),Z400,Z400⟩,⟨(R u96 Z1602 96),Z7522,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R (R Z2759 u50 50) u53 53),Z4915⟩,⟨⟨(R u74 Z703 74),(R Z6829 u89 89),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u116 Z1860 116),(R (R Z7634 u85 85) u89 89),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R (R Z3208 u118 118) u125 125),Z5257⟩,⟨⟨(R u116 Z1031 116),(R Z7014 u101 101),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2165,(R Z7761 u118 118),Z2165,Z2165⟩,Z3522,Z5727⟩⟩,⟨⟨⟨Z277,Z6322,Z277,Z277⟩,⟨(R u96 Z1444 96),(R Z7437 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2429 112),Z3873⟩,⟨⟨(R u74 (R Z506 u73 73) 74),(R Z6568 u125 125),(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1645 96),(R Z7559 u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2946,Z4957⟩,⟨⟨Z777,Z6866,Z777,Z777⟩,⟨(R (R Z1971 u101 101) u118 118),(R (R Z7660 u85 85) u101 101),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,Z3322,Z5310⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R Z7095 u85 85),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u75 Z2219 75),(R Z7795 u125 125),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3619,Z5837⟩⟩,⟨⟨⟨Z308,(R Z6384 u118 118),Z308,Z308⟩,⟨Z1489,(R Z7461 u101 101),Z1489,Z1489⟩,(R u112 Z2472 112),Z4757⟩,⟨⟨(R Z590 u11 11),(R Z6684 u118 118),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7583 u89 89) u118 118),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2999,Z5070⟩,⟨⟨(R Z930 u81 81),(R Z6959 u85 85),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u48 Z2039 48),(R (R Z7700 u89 89) u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3384,Z5480⟩,⟨⟨(R u32 Z1203 32),(R Z7121 u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2261 48),Z3666,Z5956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z6004,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1216 32),Z7128,(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2295,Z3703⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R Z6401 u85 85),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),(R Z7473 u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,(R u112 Z2477 112),Z4771⟩,⟨⟨Z621,Z6722,Z621,Z621⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z7589 u101 101),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z3032,Z5103⟩,⟨⟨(R u51 Z943 51),Z6964,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u48 Z2050 48),(R (R (R Z7707 u89 89) u101 101) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3395,Z5501⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6092,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1316,(R Z7172 u125 125),Z1316,Z1316⟩,(R (R Z2346 u101 101) u125 125),Z3810⟩,⟨⟨Z357,(R Z6457 u85 85),Z357,Z357⟩,⟨(R u96 Z1560 96),(R (R Z7504 u85 85) u101 101),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4875⟩,⟨⟨(R Z666 u73 73),(R Z6810 u101 101),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1820,(R Z7613 u118 118),Z1820,Z1820⟩,(R (R Z3130 u53 53) u57 57),Z5189⟩,⟨⟨Z1018,(R (R Z6991 u89 89) u125 125),Z1018,Z1018⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z7736 u118 118),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3489,Z5679⟩⟩,⟨⟨⟨Z247,Z6300,Z247,Z247⟩,⟨(R u75 Z1406 75),Z7421,(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R u112 Z2387 112),Z3859⟩,⟨⟨(R u9 (R u1 Z423 1) 9),(R Z6496 u89 89),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1607 96),(R Z7534 u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u119 (R u117 Z2827 117) 119),Z4923⟩,⟨⟨Z738,(R Z6836 u89 89),Z738,Z738⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z7641 u85 85) u89 89),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R Z3260 u125 125),Z5266⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z7029 u118 118),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u74 Z2171 74),(R Z7773 u101 101),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3559,Z5746⟩⟩,⟨⟨⟨Z287,Z6340,Z287,Z287⟩,⟨(R u96 Z1457 96),Z7444,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2434 112),Z3881⟩,⟨⟨(R u75 Z544 75),(R Z6584 u118 118),(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1651 96),(R Z7569 u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R Z2967 u50 50) u57 57),Z5056⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6892,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1976 u118 118),(R Z7671 u85 85),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3337,Z5417⟩,⟨⟨Z1148,(R Z7102 u118 118),Z1148,Z1148⟩,⟨(R u75 Z2230 75),(R (R Z7802 u101 101) u125 125),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3637,Z5860⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z6029,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u96 Z1229 96),Z7138,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2312,Z3715⟩,⟨⟨Z336,(R Z6420 u101 101),Z336,Z336⟩,⟨(R u32 Z1531 32),(R Z7489 u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2482 112),Z4779⟩,⟨⟨Z628,(R Z6782 u89 89),Z628,Z628⟩,⟨Z1765,Z7595,Z1765,Z1765⟩,(R (R Z3047 u115 115) u121 121),Z5143⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6970 u125 125),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2065 112),(R (R Z7713 u89 89) u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3436,Z5557⟩⟩,⟨⟨⟨Z183,Z6116,Z183,Z183⟩,⟨(R u74 Z1347 74),Z7404,(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u48 Z2352 48),Z3823⟩,⟨⟨Z377,(R Z6465 u85 85),Z377,Z377⟩,⟨(R u32 Z1576 32),(R Z7512 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u116 (R Z2679 u115 115) 116),Z4904⟩,⟨⟨Z671,(R Z6817 u125 125),Z671,Z671⟩,⟨(R Z1843 u52 52),(R Z7624 u118 118),(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z3166,Z5213⟩,⟨⟨Z1023,(R Z7001 u101 101),Z1023,Z1023⟩,⟨Z2144,(R Z7741 u101 101),Z2144,Z2144⟩,Z3496,Z5704⟩⟩,⟨⟨⟨Z267,Z6309,Z267,Z267⟩,⟨(R u32 Z1424 32),(R Z7425 u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2402 48),Z3863⟩,⟨⟨(R u74 Z498 74),(R Z6508 u89 89),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1629 32),(R Z7539 u101 101),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2840,Z4928⟩,⟨⟨Z748,Z6849,Z748,Z748⟩,⟨Z1931,(R Z7650 u85 85),Z1931,Z1931⟩,(R u48 (R u32 Z3283 32) 48),Z5290⟩,⟨⟨Z1103,Z7073,Z1103,Z1103⟩,⟨Z2179,Z7779,Z2179,Z2179⟩,Z3589,Z5807⟩⟩,⟨⟨⟨Z294,(R Z6353 u85 85),Z294,Z294⟩,⟨Z1476,(R Z7452 u125 125),Z1476,Z1476⟩,(R u48 Z2460 48),Z4733⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R Z6624 u101 101),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1655 96),(R Z7575 u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2988,Z5060⟩,⟨⟨Z883,Z6946,Z883,Z883⟩,⟨Z1992,(R Z7690 u89 89),Z1992,Z1992⟩,Z3357,Z5455⟩,⟨⟨(R Z1173 u55 55),(R (R Z7107 u85 85) u89 89),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2236,(R Z7824 u118 118),Z2236,Z2236⟩,Z3649,Z5866⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z6046,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u96 Z1241 96),(R Z7145 u101 101),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2318,Z3756⟩,⟨⟨Z346,(R Z6432 u118 118),Z346,Z346⟩,⟨(R u32 Z1535 32),(R Z7493 u101 101),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2487 112),Z4808⟩,⟨⟨(R u9 Z637 9),Z6797,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7600 u118 118),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R Z3077 u52 52),Z5147⟩,⟨⟨Z992,(R Z6980 u85 85),Z992,Z992⟩,⟨(R u112 Z2074 112),(R (R Z7724 u89 89) u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3454,Z5603⟩⟩,⟨⟨⟨Z187,Z6144,Z187,Z187⟩,⟨Z1360,(R Z7411 u85 85),Z1360,Z1360⟩,(R u48 Z2363 48),Z3829⟩,⟨⟨Z386,(R (R Z6474 u85 85) u118 118),Z386,Z386⟩,⟨(R u96 Z1599 96),(R (R Z7517 u89 89) u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2754,Z4911⟩,⟨⟨Z695,(R (R Z6824 u85 85) u118 118),Z695,Z695⟩,⟨(R u116 Z1852 116),(R Z7631 u125 125),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R (R Z3205 u118 118) u125 125),Z5230⟩,⟨⟨(R u116 Z1028 116),Z7007,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z2159 u10 10),Z7751,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3517,Z5720⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z6317 u101 101),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1431 32),(R Z7434 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2410 48),Z3869⟩,⟨⟨(R u74 Z503 74),(R Z6552 u118 118),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1639 32),(R Z7547 u118 118),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R Z2866 u52 52),Z4934⟩,⟨⟨Z765,(R Z6856 u101 101),Z765,Z765⟩,⟨Z1950,(R (R Z7655 u85 85) u118 118),Z1950,Z1950⟩,(R u112 (R u96 Z3309 96) 112),Z5306⟩,⟨⟨Z1133,Z7086,Z1133,Z1133⟩,⟨Z2183,(R Z7789 u118 118),Z2183,Z2183⟩,Z3616,Z5814⟩⟩,⟨⟨⟨Z298,Z6368,Z298,Z298⟩,⟨Z1484,Z7458,Z1484,Z1484⟩,(R u48 Z2467 48),Z4740⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z6644,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1712,(R Z7579 u89 89),Z1712,Z1712⟩,(R (R Z2996 u114 114) u121 121),Z5067⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6952,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z2025 u101 101),(R (R Z7696 u89 89) u125 125),(R Z2025 u101 101),(R Z2025 u101 101)⟩,Z3378,Z5477⟩,⟨⟨(R u119 Z1192 119),(R Z7118 u89 89),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2255 48),(R Z7831 u125 125),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3661,Z5872⟩⟩⟩,⟨⟨⟨⟨Z159,Z6062,Z159,Z159⟩,⟨(R u9 Z1257 9),Z7156,(R u9 Z1257 9),(R u9 Z1257 9)⟩,(R (R Z2342 u101 101) u125 125),Z3761⟩,⟨⟨(R Z352 u67 67),(R Z6448 u125 125),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1556 96),Z7499,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u116 Z2671 116),Z4854⟩,⟨⟨Z653,(R Z6806 u85 85),Z653,Z653⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7607 u101 101) u118 118),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z3108,Z5183⟩,⟨⟨(R Z1014 u52 52),(R Z6985 u89 89),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u9 Z2096 9),(R (R Z7731 u89 89) u125 125),(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3460,Z5652⟩⟩,⟨⟨⟨(R Z191 u67 67),Z6293,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1395,(R Z7415 u101 101),Z1395,Z1395⟩,(R u112 Z2377 112),Z3847⟩,⟨⟨Z401,(R Z6485 u85 85),Z401,Z401⟩,⟨(R u96 Z1603 96),Z7524,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u119 (R u117 Z2815 117) 119),Z4916⟩,⟨⟨(R u74 Z704 74),(R Z6830 u89 89),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1866,(R (R (R Z7635 u85 85) u89 89) u101 101),Z1866,Z1866⟩,Z3211,Z5260⟩,⟨⟨Z1036,(R Z7017 u118 118),Z1036,Z1036⟩,⟨Z2167,Z7766,Z2167,Z2167⟩,Z3524,Z5733⟩⟩,⟨⟨⟨Z281,Z6324,Z281,Z281⟩,⟨(R u96 Z1445 96),(R (R Z7439 u89 89) u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2430 112),Z3874⟩,⟨⟨(R u74 (R Z507 u73 73) 74),(R Z6569 u101 101),(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1646 96),Z7564,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2958,Z5001⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6868 u125 125),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1972 u101 101),(R (R Z7664 u85 85) u101 101),(R Z1972 u101 101),(R Z1972 u101 101)⟩,Z3328,Z5312⟩,⟨⟨(R (R Z1144 u85 85) u118 118),(R Z7096 u89 89),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u75 Z2224 75),(R Z7796 u125 125),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3620,Z5845⟩⟩,⟨⟨⟨Z309,Z6392,Z309,Z309⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7466 u101 101),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u112 Z2473 112),Z4759⟩,⟨⟨(R Z591 u10 10),(R (R Z6688 u118 118) u125 125),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7585 u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u51 Z3004 51),Z5071⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z6960 u89 89),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u48 Z2044 48),(R Z7702 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3388,Z5484⟩,⟨⟨(R u32 Z1206 32),(R (R Z7123 u89 89) u118 118),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u112 Z2269 112),Z3668,Z5980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z6012 u118 118),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u32 Z1218 32),Z7130,(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2303,Z3708⟩,⟨⟨Z328,(R Z6402 u85 85),Z328,Z328⟩,⟨(R u32 Z1520 32),(R Z7481 u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2478 112),Z4773⟩,⟨⟨Z622,Z6724,Z622,Z622⟩,⟨(R (R Z1761 u97 97) u114 114),Z7590,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,Z3035,Z5137⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z6966 u118 118),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u112 Z2058 112),(R (R Z7709 u89 89) u101 101),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3397,Z5505⟩⟩,⟨⟨⟨Z178,Z6096,Z178,Z178⟩,⟨Z1325,Z7398,Z1325,Z1325⟩,(R (R Z2347 u101 101) u125 125),Z3813⟩,⟨⟨Z359,(R Z6460 u85 85),Z359,Z359⟩,⟨(R u96 Z1561 96),(R Z7505 u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z4881⟩,⟨⟨(R Z667 u73 73),Z6811,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1822,Z7615,Z1822,Z1822⟩,(R (R Z3131 u53 53) u57 57),Z5192⟩,⟨⟨(R u116 Z1019 116),Z6992,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z7738,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3491,Z5686⟩⟩,⟨⟨⟨Z261,(R Z6301 u85 85),Z261,Z261⟩,⟨(R Z1408 u89 89),(R Z7422 u125 125),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u112 Z2388 112),Z3860⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R Z6497 u89 89),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1608 96),Z7536,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u119 (R u117 Z2828 117) 119),Z4924⟩,⟨⟨Z740,(R Z6837 u89 89),Z740,Z740⟩,⟨Z1924,(R (R (R Z7642 u85 85) u89 89) u125 125),Z1924,Z1924⟩,Z3264,Z5267⟩,⟨⟨Z1095,Z7034,Z1095,Z1095⟩,⟨(R u74 Z2172 74),(R Z7774 u101 101),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3564,Z5749⟩⟩,⟨⟨⟨Z288,(R Z6346 u125 125),Z288,Z288⟩,⟨Z1466,(R Z7445 u101 101),Z1466,Z1466⟩,(R u112 Z2436 112),Z3883⟩,⟨⟨(R u75 Z545 75),(R Z6600 u125 125),(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1652 96),(R (R Z7570 u85 85) u101 101),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2971 u50 50) u57 57),Z5057⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6894,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1977,(R (R Z7672 u85 85) u125 125),Z1977,Z1977⟩,Z3339,Z5440⟩,⟨⟨Z1151,Z7104,Z1151,Z1151⟩,⟨(R u75 Z2231 75),(R (R Z7810 u101 101) u118 118),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3639,Z5862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z6041,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1232 96),Z7142,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2313,Z3719⟩,⟨⟨Z340,Z6421,Z340,Z340⟩,⟨(R u32 Z1532 32),(R Z7490 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2483 112),Z4782⟩,⟨⟨(R u9 Z630 9),Z6793,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1770,(R Z7596 u125 125),Z1770,Z1770⟩,(R Z3050 u115 115),Z5144⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z6971 u85 85) u89 89),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2067 112),(R Z7715 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3437,Z5583⟩⟩,⟨⟨⟨Z184,(R Z6124 u85 85),Z184,Z184⟩,⟨(R u74 Z1350 74),(R Z7406 u118 118),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u48 Z2360 48),Z3826⟩,⟨⟨Z379,(R Z6467 u85 85),Z379,Z379⟩,⟨(R u32 Z1578 32),(R Z7513 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2748,Z4906⟩,⟨⟨(R Z692 u10 10),(R (R Z6818 u85 85) u89 89),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u116 Z1847 116),(R Z7625 u118 118),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z3176,Z5214⟩,⟨⟨(R u116 Z1024 116),Z7002,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z2150,(R Z7746 u101 101),Z2150,Z2150⟩,Z3500,Z5706⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z6310,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1425 32),(R Z7427 u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2403 48),Z3864⟩,⟨⟨(R u74 Z499 74),(R (R Z6516 u89 89) u118 118),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u32 Z1630 32),(R (R Z7541 u101 101) u118 118),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R (R Z2862 u52 52) u55 55),Z4929⟩,⟨⟨(R Z749 u11 11),Z6853,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1934,(R (R Z7651 u85 85) u125 125),Z1934,Z1934⟩,(R u48 (R u32 Z3284 32) 48),Z5303⟩,⟨⟨Z1105,Z7075,Z1105,Z1105⟩,⟨(R u74 Z2180 74),Z7780,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3613,Z5809⟩⟩,⟨⟨⟨Z295,(R Z6356 u85 85),Z295,Z295⟩,⟨Z1479,(R Z7453 u101 101),Z1479,Z1479⟩,(R u48 Z2462 48),Z4734⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R (R Z6625 u101 101) u125 125),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1656 96),(R Z7576 u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2991,Z5062⟩,⟨⟨Z894,(R Z6948 u89 89),Z894,Z894⟩,⟨(R Z2002 u55 55),(R (R Z7692 u89 89) u118 118),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3359,Z5459⟩,⟨⟨Z1180,(R Z7109 u85 85),Z1180,Z1180⟩,⟨(R u48 Z2248 48),(R Z7825 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3654,Z5868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z6048,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1244 96),(R Z7150 u101 101),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2319,Z3758⟩,⟨⟨(R Z347 u67 67),Z6437,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1546 96),Z7494,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u51 (R u49 Z2589 49) 51),Z4812⟩,⟨⟨Z646,(R Z6798 u101 101),Z646,Z646⟩,⟨Z1796,Z7602,Z1796,Z1796⟩,(R Z3078 u52 52),Z5164⟩,⟨⟨Z1001,(R Z6982 u89 89),Z1001,Z1001⟩,⟨(R u112 Z2076 112),(R (R Z7725 u89 89) u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3455,Z5624⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z6152 u118 118),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1375,(R Z7412 u89 89),Z1375,Z1375⟩,(R u48 Z2364 48),Z3830⟩,⟨⟨Z391,(R (R Z6476 u85 85) u118 118),Z391,Z391⟩,⟨(R u96 Z1600 96),(R Z7520 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R (R Z2755 u50 50) u53 53),Z4912⟩,⟨⟨(R Z697 u10 10),(R Z6826 u85 85),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u116 Z1854 116),(R Z7632 u125 125),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R Z3206 u118 118) u125 125),Z5233⟩,⟨⟨Z1029,(R Z7008 u125 125),Z1029,Z1029⟩,⟨(R Z2162 u10 10),Z7752,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3519,Z5721⟩⟩,⟨⟨⟨Z275,(R Z6318 u101 101),Z275,Z275⟩,⟨(R u32 Z1432 32),(R Z7435 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2411 48),Z3870⟩,⟨⟨(R u74 Z504 74),Z6560,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1642 32),Z7550,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u119 (R u116 Z2872 116) 119),Z4935⟩,⟨⟨(R u75 Z768 75),(R Z6861 u101 101),(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1963,(R Z7658 u85 85),Z1963,Z1963⟩,(R u112 (R u96 Z3310 96) 112),Z5308⟩,⟨⟨Z1138,Z7088,Z1138,Z1138⟩,⟨Z2189,(R (R Z7790 u118 118) u125 125),Z2189,Z2189⟩,Z3617,Z5815⟩⟩,⟨⟨⟨Z299,(R Z6372 u101 101),Z299,Z299⟩,⟨Z1485,Z7459,Z1485,Z1485⟩,(R u48 Z2469 48),Z4751⟩,⟨⟨Z565,Z6648,Z565,Z565⟩,⟨Z1723,(R (R Z7580 u89 89) u101 101),Z1723,Z1723⟩,(R (R Z2997 u114 114) u121 121),Z5068⟩,⟨⟨Z920,(R Z6954 u118 118),Z920,Z920⟩,⟨(R u48 Z2035 48),(R (R Z7697 u89 89) u101 101),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3380,Z5478⟩,⟨⟨(R u119 Z1193 119),(R Z7119 u89 89),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2259 48),(R Z7832 u125 125),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3663,(R Z5934 u118 118)⟩⟩⟩,⟨⟨⟨⟨Z160,Z6064,Z160,Z160⟩,⟨(R u9 Z1260 9),(R Z7157 u125 125),(R u9 Z1260 9),(R u9 Z1260 9)⟩,(R Z2343 u101 101),Z3762⟩,⟨⟨Z353,(R (R Z6449 u85 85) u89 89),Z353,Z353⟩,⟨(R u96 Z1557 96),(R Z7500 u125 125),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u116 Z2672 116),Z4857⟩,⟨⟨Z658,(R Z6807 u89 89),Z658,Z658⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7609 u101 101),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z3109,Z5184⟩,⟨⟨(R Z1015 u52 52),(R (R Z6987 u89 89) u118 118),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z7732 u89 89) u125 125),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3462,Z5658⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6294,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u75 Z1403 75),Z7416,(R u75 Z1403 75),(R u75 Z1403 75)⟩,(R u112 Z2378 112),Z3848⟩,⟨⟨Z403,(R Z6488 u85 85),Z403,Z403⟩,⟨(R u96 Z1604 96),Z7529,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u119 Z2821 119),Z4919⟩,⟨⟨Z706,(R (R Z6831 u89 89) u101 101),Z706,Z706⟩,⟨Z1873,(R (R Z7636 u85 85) u89 89),Z1873,Z1873⟩,Z3234,Z5263⟩,⟨⟨Z1044,Z7019,Z1044,Z1044⟩,⟨Z2168,(R Z7768 u125 125),Z2168,Z2168⟩,Z3525,Z5743⟩⟩,⟨⟨⟨Z282,(R Z6330 u118 118),Z282,Z282⟩,⟨(R u96 Z1446 96),(R Z7441 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2431 112),Z3875⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R Z6572 u101 101),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1647 96),(R Z7566 u125 125),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2959,Z5007⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6881,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1973 u101 101) u118 118),(R (R Z7665 u85 85) u101 101),(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,Z3331,Z5362⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z7097,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2227,(R (R Z7798 u101 101) u118 118),Z2227,Z2227⟩,Z3632,Z5849⟩⟩,⟨⟨⟨Z310,Z6396,Z310,Z310⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),(R Z7469 u118 118),(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,(R u112 Z2474 112),Z4763⟩,⟨⟨(R u75 (R u74 Z593 74) 75),(R Z6712 u125 125),(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7586 u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z3009,Z5072⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z6961,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u48 Z2045 48),(R Z7703 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3392,Z5486⟩,⟨⟨(R u32 Z1209 32),(R Z7125 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2273 112),Z3670,(R Z5981 u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18801 ok18801)
