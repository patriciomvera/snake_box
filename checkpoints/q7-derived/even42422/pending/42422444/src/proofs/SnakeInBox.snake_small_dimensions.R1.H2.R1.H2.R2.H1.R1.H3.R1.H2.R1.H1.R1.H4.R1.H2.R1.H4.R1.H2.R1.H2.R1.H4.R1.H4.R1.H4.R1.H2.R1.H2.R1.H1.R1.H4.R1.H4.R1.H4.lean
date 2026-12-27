import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s33684 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3277173) (lf 1106053) (lf 1106053)) (node (lf 1342130966965370923) (lf 7527172396562072010796) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 42336231399437) (lf 1126015366369067090) (lf 42336231399437) (lf 42336231399437)) (node (lf 7181262891) (lf 7453376408669798318116) (lf 7181262891) (lf 7181262891))) (node (node (lf 42333143965709) (lf 7379382255796850196496) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686381) (lf 9150666042126304673878) (lf 16174686381) (lf 16174686381)) (node (lf 5839167571) (lf 7748542312855034740744) (lf 5839167571) (lf 5839167571)) (node (lf 1144050661371723990) (lf 7453376426261984362564) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 7674638256168252850312) (lf 6420178589958019465240) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16845856939) (lf 738668406630522894) (lf 16845856939) (lf 16845856939)) (node (lf 14564384921) (lf 9224281840953506480140) (lf 14564384921) (lf 14564384921)) (lf 3219847)) (node (node (lf 10551960982613844549646) (lf 8855220867485170778140) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 117111747322053) (lf 1157532867514368038) (lf 117111747322053) (lf 117111747322053)) (node (lf 778329) (lf 882795691481792534) (lf 778329) (lf 778329)) (lf 3473723))) (node (node (node (lf 13221798021) (lf 3244411) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 9150485880549023481910) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 6051171642093026263048) (lf 121509793800333) (lf 121509793800333)) (node (lf 15503843503) (lf 7305676356389798494246) (lf 15503843503) (lf 15503843503))) (node (node (lf 6346382602072256233604) (lf 8855139796094808195088) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1548469) (lf 725156514947497992) (lf 1548469) (lf 1548469)) (node (lf 64327672045637) (lf 9076437672385918910476) (lf 64327672045637) (lf 64327672045637)) (node (lf 69827377979451) (lf 9002920943954426413126) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 954862087519273092) (lf 7379454317788934766616) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16980091061) (lf 1157560353694859278) (lf 16980091061) (lf 16980091061)) (node (lf 14832853203) (lf 1125977980355657742) (lf 14832853203) (lf 14832853203)) (lf 3244301)) (node (node (lf 160532187643941) (lf 6420241643651337650206) (lf 160532187643941) (lf 160532187643941)) (node (lf 1468229559387799623) (lf 891806189405683745) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1777873) (lf 891806189405683734) (lf 1777873) (lf 1777873)) (lf 3211591))) (node (node (node (lf 84122371432583) (lf 878288798956634136) (lf 84122371432583) (lf 84122371432583)) (node (lf 11142112670088899674126) (lf 9150666026733141884986) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 122609439695047) (lf 1125974681820774408) (lf 122609439695047) (lf 122609439695047)) (node (lf 8255332435) (lf 9224263840848648126502) (lf 8255332435) (lf 8255332435))) (node (node (lf 113809185431691) (lf 7379472327789397770256) (lf 113809185431691) (lf 113809185431691)) (node (lf 16577388711) (lf 909815644542287880) (lf 16577388711) (lf 16577388711)) (node (lf 65426915254343) (lf 7453223273088327909388) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144052860663316666) (lf 9224471030620763357266) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 12416393353) (lf 8855274908481676066840) (lf 12416393353) (lf 12416393353)) (node (lf 12819226783) (lf 115459526115350) (lf 12819226783) (lf 12819226783)) (node (lf 6241820749) (lf 9076545759876487626766) (lf 6241820749) (lf 6241820749)) (lf 3473689)) (node (node (lf 127004935774343) (lf 7896125284738862252062) (lf 127004935774343) (lf 127004935774343)) (node (lf 5436416069) (lf 891820489163980868) (lf 5436416069) (lf 5436416069)) (node (lf 1876133) (lf 1126008766681628694) (lf 1876133) (lf 1876133)) (lf 3391829))) (node (node (node (lf 7379454313395251101828) (lf 900827139132686376) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288719405) (lf 9372026963314640552008) (lf 3288719405) (lf 3288719405)) (node (lf 5436448785) (lf 7231889363602151653384) (lf 5436448785) (lf 5436448785)) (node (lf 1135043461982748852) (lf 9224254835848416624682) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 7600842271574581174406) (lf 9150503874056812068880) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16711622809) (lf 891801246301208588) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571270) (lf 9076563773175485513740) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204578889919)) (node (node (lf 119859250954378) (lf 7895918118056491204636) (lf 119859250954378) (lf 119859250954378)) (node (lf 2105529) (lf 891802896977936420) (lf 2105529) (lf 2105529)) (node (lf 6376087583) (lf 7748524301755060109326) (lf 6376087583) (lf 6376087583)) (lf 3227943)) (node (node (lf 101716168335525) (lf 7896107275837910876200) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033081294923) (lf 945864782056669254) (lf 50033081294923) (lf 50033081294923)) (node (lf 15503777959) (lf 9002758795676143108132) (lf 15503777959) (lf 15503777959)) (lf 3228003)))) (node (node (node (node (lf 1597575) (lf 3211639) (lf 1597575) (lf 1597575)) (node (lf 102816082649227) (lf 7600959373956556062766) (lf 102816082649227) (lf 102816082649227)) (node (lf 12249052440094493409292) (lf 1157562559563251828) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16980517037) (lf 9224263839749136498724) (lf 16980517037) (lf 16980517037))) (node (node (lf 1207006484530069517) (lf 9371630615761105649680) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12550856885) (lf 9298239996915272777818) (lf 12550856885) (lf 12550856885)) (node (lf 6107619411) (lf 9002956938666584981512) (lf 6107619411) (lf 6107619411)) (node (lf 1144050110474928310) (lf 9224263857341322543172) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 12147990681) (lf 7379409281792660979736) (lf 12147990681) (lf 12147990681)) (node (lf 4094074925) (lf 765690004797399054) (lf 4094074925) (lf 4094074925)) (node (lf 16711885001) (lf 9076897039547911536652) (lf 16711885001) (lf 16711885001)) (lf 3416479)) (node (node (lf 270367) (lf 7527172387765978988572) (lf 270367) (lf 270367)) (node (lf 125907571875973) (lf 1157536166049300518) (lf 125907571875973) (lf 125907571875973)) (node (lf 729169) (lf 1098968476816801814) (lf 729169) (lf 729169)) (lf 3375425))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 11611234445) (lf 8855401025763917086774) (lf 11611234445) (lf 11611234445)) (node (lf 1695823) (lf 7305550239107557474312) (lf 1695823) (lf 1695823)) (node (lf 131956832059566) (lf 9076563787469136674854) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 7527046286980775231620) (lf 6346391609265000529936) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 2007221) (lf 88519813021704) (lf 2007221) (lf 2007221)) (node (lf 119311307530437) (lf 765688905285681164) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727731871803) (lf 9076743949046417866822) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 30238650343447) (lf 7527046284777389129752) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341815) (lf 90170758299670) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356819) (lf 7305649321597894688782) (lf 138003676356819) (lf 138003676356819)) (lf 3211535)) (node (node (lf 810742502202318980) (lf 8855211861385427648542) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 118210990497927) (lf 909820594022334506) (lf 118210990497927) (lf 118210990497927)) (node (lf 1712289) (lf 1107978974740693014) (lf 1712289) (lf 1712289)) (lf 3342663))) (node (node (node (lf 110511187370119) (lf 878288799225069596) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318524477583) (lf 9372062984415078187066) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439694991) (lf 7305649318299359805448) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727329415253) (lf 9224281855247157641254) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 96217938927759) (lf 8043555114444149587984) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639543) (lf 1157540562082611208) (lf 8120639543) (lf 8120639543)) (node (lf 47834326425623) (lf 9224110704167666089996) (lf 47834326425623) (lf 47834326425623)) (lf 14020102025499227619420)) (node (node (lf 12550660253) (lf 7896125281440327368728) (lf 12550660253) (lf 12550660253)) (node (lf 499745) (lf 135250735710230) (lf 499745) (lf 499745)) (node (lf 8389369885) (lf 7453250295785603809294) (lf 8389369885) (lf 8389369885)) (lf 3440925)) (node (node (lf 1035923583082487942) (lf 9372080983420424912926) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 110514274869385) (lf 945863684692525124) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 1126010965704917014) (lf 1892455) (lf 1892455)) (lf 3359067))) (node (node (node (lf 9597722763) (lf 1117002671837872200) (lf 9597722763) (lf 9597722763)) (node (lf 3288703017) (lf 9371900864724097204300) (lf 3288703017) (lf 3288703017)) (node (lf 14027448521) (lf 9076563770976462258184) (lf 14027448521) (lf 14027448521)) (node (lf 2023543) (lf 9076689890457726533674) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898509) (lf 9372080975723843518480) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685107371) (lf 945844441829752844) (lf 12685107371) (lf 12685107371)) (node (lf 1108007568621101254) (lf 7748515293456293724172) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 17114783935)) (node (node (lf 1279072875734892573) (lf 9371657643955939688476) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 9445588753034933305504) (lf 945846092506480676) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6375989279) (lf 7748542316153569624078) (lf 6375989279) (lf 6375989279)) (lf 3162411)) (node (node (lf 6789194545579406164104) (lf 9150539916047970631720) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1486246156383649867) (lf 1126008766681628705) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 8121016361) (lf 7305676355290286866468) (lf 8121016361) (lf 8121016361)) (lf 3178857)))) (node (node (node (node (lf 1122437) (lf 3309943) (lf 1122437) (lf 1122437)) (node (lf 102266259726474) (lf 9372026949020989390894) (lf 102266259726474) (lf 102266259726474)) (node (lf 13758980293) (lf 6124949611188743929864) (lf 13758980293) (lf 13758980293)) (node (lf 138554573095116) (lf 9224281854147646013476) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 112711552835723) (lf 6420169578360718196752) (lf 112711552835723) (lf 112711552835723)) (node (lf 1523894) (lf 9298276037806919712880) (lf 1523894) (lf 1523894)) (node (lf 120410953392339) (lf 639588114377064460) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153058410315284696) (lf 9224281871739832057924) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12147990661) (lf 8043492068447412797464) (lf 12147990661) (lf 12147990661)) (node (lf 8389107757) (lf 1157532865903755278) (lf 8389107757) (lf 8389107757)) (node (lf 51133398278219) (lf 747675606019391502) (lf 51133398278219) (lf 51133398278219)) (lf 3547567)) (node (node (lf 1319071) (lf 9371873816738053865500) (lf 1319071) (lf 1319071)) (node (lf 8412670170696942895236) (lf 1157540564095877158) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1827033) (lf 882796790993436694) (lf 1827033) (lf 1827033)) (lf 3547567))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 11611185293) (lf 9372062982216054931510) (lf 11611185293) (lf 11611185293)) (node (lf 52232104534031) (lf 9076437670186895654920) (lf 52232104534031) (lf 52232104534031)) (node (lf 1657395039200477232) (lf 7748515307749944885286) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 43432789811215) (lf 7822131135164449013776) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 1157516372826439688) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 945832893064855564) (lf 134704470319301) (lf 134704470319301)) (node (lf 114248065300118170422165562) (lf 9224480031222948347974) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 5838725143) (lf 9371720692151699734552) (lf 5838725143) (lf 5838725143)) (node (lf 8523341855) (lf 93469293232150) (lf 8523341855) (lf 8523341855)) (node (lf 16846151899) (lf 9076536752677232869390) (lf 16846151899) (lf 16846151899)) (lf 3326223)) (node (node (lf 1368103) (lf 7379517371482252951582) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 945849388893880362) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942187) (lf 945863679390810134) (lf 942187) (lf 942187)) (lf 3293515))) (node (node (node (lf 110510650499205) (lf 981891931620196380) (lf 110510650499205) (lf 110510650499205)) (node (lf 96218744414351) (lf 7896161336625625464904) (lf 96218744414351) (lf 96218744414351)) (node (lf 14966972559) (lf 9076536749378697986056) (lf 14966972559) (lf 14966972559)) (node (lf 68727329169461) (lf 9076897053841562697766) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113811198697611) (lf 7527055287578597376016) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416639157) (lf 738678858970333196) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215151126) (lf 7748380185467472363532) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139105067245789)) (node (node (lf 14698373277) (lf 9372080980121890029592) (lf 14698373277) (lf 14698373277)) (node (lf 1564849) (lf 747687700647411745) (lf 1564849) (lf 1564849)) (node (lf 14832853149) (lf 9224137726864941989902) (lf 14832853149) (lf 14832853149)) (lf 3178789)) (node (node (lf 31338833174565) (lf 9150404808059149271080) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502109321) (lf 1126007669787672644) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798663) (lf 1108019656671526934) (lf 7986798663) (lf 7986798663)) (lf 3408225))) (node (node (node (lf 1171595) (lf 1144050657881211000) (lf 1171595) (lf 1171595)) (node (lf 7583703081) (lf 9372026966613175435342) (lf 7583703081) (lf 7583703081)) (node (lf 16174948557) (lf 7748515291257270468616) (lf 16174948557) (lf 16174948557)) (node (lf 69826975031351) (lf 9076707904856236048426) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 79724190736521) (lf 6420169582758764707864) (lf 79724190736521) (lf 79724190736521)) (node (lf 16845873339) (lf 1098966829160628236) (lf 16845873339) (lf 16845873339)) (node (lf 5973401625) (lf 7453376395475658784780) (lf 5973401625) (lf 5973401625)) (lf 1056893)) (node (node (lf 1810589) (lf 7379472334386467536924) (lf 1810589) (lf 1810589)) (node (lf 1728707) (lf 1125990077601628196) (lf 1728707) (lf 1728707)) (node (lf 17114587355) (lf 9002956941965119864846) (lf 17114587355) (lf 17114587355)) (lf 3326251)) (node (node (lf 828759099802173576) (lf 9150666016837537234984) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 113813212455051) (lf 1157559258209747018) (lf 113813212455051) (lf 113813212455051)) (node (lf 7583899689) (lf 9076563786369625047076) (lf 7583899689) (lf 7583899689)) (lf 3342697)))) (node (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 90671650296583557193433100) (lf 9150666023434607001652) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980237) (lf 9002641686692668473352) (lf 13758980237) (lf 13758980237)) (node (lf 138553767592108) (lf 9076897052742051069988) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 112710479126669) (lf 7526974222785304559632) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416622757) (lf 88520082333708) (lf 12416622757) (lf 12416622757)) (node (lf 119861130453186) (lf 7231763265011608305676) (lf 119861130453186) (lf 119861130453186)) (node (lf 2056315) (lf 9076897070334237114436) (lf 2056315) (lf 2056315))) (node (node (lf 116558702772356) (lf 9371657641756916432920) (lf 116558702772356) (lf 116558702772356)) (node (lf 12685107357) (lf 909815644944941070) (lf 12685107357) (lf 12685107357)) (node (lf 12765570287955625001034) (lf 909805195020648462) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3227913)) (node (node (lf 1351717) (lf 6346436652957855711262) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 1157562554328760358) (lf 56630151028807) (lf 56630151028807)) (node (lf 1810649) (lf 1098969576328445974) (lf 1810649) (lf 1810649)) (lf 3260741))) (node (node (node (lf 1188972293469110281) (lf 878287698908119056) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 26941189316623) (lf 9298059835337991585850) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448523) (lf 882780298318888968) (lf 14027448523) (lf 14027448523)) (node (lf 8255348851) (lf 7453376409769309945894) (lf 8255348851) (lf 8255348851))) (node (node (lf 1216014783430656015) (lf 7527028265980833103888) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416639143) (lf 882794046778015752) (lf 12416639143) (lf 12416639143)) (node (lf 14832804037) (lf 6125057699778824273932) (lf 14832804037) (lf 14832804037)) (node (lf 139105067032763) (lf 9076897073632771997770) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10330573015638421454856) (lf 7379517368183718068248) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 17114325179) (lf 108856349040662) (lf 17114325179) (lf 17114325179)) (node (lf 16846119115) (lf 7305658328797149446158) (lf 16846119115) (lf 16846119115)) (lf 3490065)) (node (node (lf 1324114369164197927) (lf 7822257243650597011486) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 48933166964805) (lf 1157560355573907498) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892547) (lf 909835981346619414) (lf 1892547) (lf 1892547)) (lf 3457359))) (node (node (node (lf 110512261177481) (lf 878296495940796446) (lf 110512261177481) (lf 110512261177481)) (node (lf 105015105872015) (lf 9150548940839411433544) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965263) (lf 7453232278088559411208) (lf 7583965263) (lf 7583965263)) (node (lf 13724936101522781667380) (lf 7453367404769078444074) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 6420178585566483398790) (lf 7600959357463881646096) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416622761) (lf 765700456734605324) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415303) (lf 7231889365801174908940) (lf 135804250415303) (lf 135804250415303)) (lf 2089087)) (node (node (lf 14698373259) (lf 6862900449926877265948) (lf 14698373259) (lf 14698373259)) (node (lf 1548449) (lf 882795691481792545) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 9002893891570336563214) (lf 16980353229) (lf 16980353229)) (lf 3309861)) (node (node (lf 2751782921) (lf 8855274917277769089064) (lf 2751782921) (lf 2751782921)) (node (lf 972888033719779464) (lf 909835987185123398) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1892551) (lf 7231871364596804927524) (lf 1892551) (lf 1892551)) (lf 3514795))) (node (node (node (lf 1663115) (lf 6198790635077291409424) (lf 1663115) (lf 1663115)) (node (lf 11879702673) (lf 9150666041026793046100) (lf 11879702673) (lf 11879702673)) (node (lf 16174948497) (lf 7748524298456525225992) (lf 16174948497) (lf 16174948497)) (node (lf 113039213249465437307715638) (lf 9224317886243199926314) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 97316510998665) (lf 7895909108658213191704) (lf 97316510998665) (lf 97316510998665)) (node (lf 16845889723) (lf 1125988426924900364) (lf 16845889723) (lf 16845889723)) (node (lf 8120901657) (lf 9224263826554996965388) (lf 8120901657) (lf 8120901657)) (lf 2105597)) (node (node (lf 1302559) (lf 9371720694350722990108) (lf 1302559) (lf 1302559)) (node (lf 1459212463857270853) (lf 765703206922960934) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038111) (lf 9224470993237368012814) (lf 14967038111) (lf 14967038111)) (lf 3457327)) (node (node (lf 58827026571307) (lf 9372062974519473537064) (lf 58827026571307) (lf 58827026571307)) (node (lf 981897982089117834) (lf 1157559258746617938) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1621357445350228008) (lf 7748515306650433257508) (lf 1621357445350228008) (lf 1621357445350228008)) (lf 3457393))))) (node (node (node (node (node (lf 1138821) (lf 3309941) (lf 1138821) (lf 1138821)) (node (lf 102816082665643) (lf 7600977387255553949740) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388872717) (lf 1157562557281550418) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980517093) (lf 7748524313849688014884) (lf 16980517093) (lf 16980517093))) (node (node (lf 42334217707533) (lf 7526956208386795044880) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879653521) (lf 9372026971011221946454) (lf 11879653521) (lf 11879653521)) (node (lf 6107603027) (lf 9002920909869565952008) (lf 6107603027) (lf 6107603027)) (node (lf 1144050661371723958) (lf 7748524331441874059332) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 7674638256168252833928) (lf 6641539518842936737816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094124085) (lf 738678859104550926) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 9002956940865608237068) (lf 14564368585) (lf 14564368585)) (lf 3252619)) (node (node (lf 14966579343) (lf 7379535384781250838556) (lf 14966579343) (lf 14966579343)) (node (lf 125907840344261) (lf 891803990382395425) (lf 125907840344261) (lf 125907840344261)) (node (lf 778273) (lf 891802890870751254) (lf 778273) (lf 778273)) (lf 3506491))) (node (node (node (lf 9597689991) (lf 3277179) (lf 9597689991) (lf 9597689991)) (node (lf 11611234469) (lf 9371846809433940754486) (lf 11611234469) (lf 11611234469)) (node (lf 13758931085) (lf 6124958618387998687240) (lf 13758931085) (lf 13758931085)) (node (lf 17114456239) (lf 7453250308979743342630) (lf 17114456239) (lf 17114456239))) (node (node (lf 7526974222789667537028) (lf 9150287701274697891856) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16443220149) (lf 630578723279699976) (lf 16443220149) (lf 16443220149)) (node (lf 12544200349672429731908) (lf 9224011624975863758860) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 68727732068443) (lf 9076707920249398837318) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 2080579607) (lf 6420241640352802766872) (lf 2080579607) (lf 2080579607)) (node (lf 12684992669) (lf 1125977980355747854) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139083) (lf 6125057700878335901710) (lf 138003542139083) (lf 138003542139083)) (lf 3293453)) (node (node (lf 160532187676709) (lf 7379472335485979164702) (lf 160532187676709) (lf 160532187676709)) (node (lf 118211393167559) (lf 891806195512819754) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105561) (lf 909820588183601174) (lf 2105561) (lf 2105561)) (lf 3227975))) (node (node (node (lf 92918464454791) (lf 878296495538143256) (lf 92918464454791) (lf 92918464454791)) (node (lf 11142112670088899641358) (lf 9298239979323086733370) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 13893198023) (lf 6125057697579801018376) (lf 13893198023) (lf 13893198023)) (node (lf 2007157) (lf 7748542329347709157414) (lf 2007157) (lf 2007157))) (node (node (lf 87420906365063) (lf 7527046280379342618640) (lf 87420906365063) (lf 87420906365063)) (node (lf 1107989974287311014) (lf 1157536164036034568) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65426915254295) (lf 7748371178268217606156) (lf 65426915254295) (lf 65426915254295)) (node (lf 138555311210682) (lf 9224480037820018114642) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 14563877001) (lf 7896107267041817853976) (lf 14563877001) (lf 14563877001)) (node (lf 17114325167) (lf 141301337702422) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 9224119712466432475150) (lf 8389369941) (lf 8389369941)) (lf 3490073)) (node (node (lf 127005875364007) (lf 8043744273325080887326) (lf 127005875364007) (lf 127005875364007)) (node (lf 4899512329) (lf 1157533969039278148) (lf 4899512329) (lf 4899512329)) (node (lf 16443547845) (lf 945866977925742614) (lf 16443547845) (lf 16443547845)) (lf 3424597))) (node (node (node (lf 7379454317793297612932) (lf 1144021519950659638) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288719401) (lf 9298276015816687157320) (lf 3288719401) (lf 3288719401)) (node (lf 5436416017) (lf 7305676339897124077576) (lf 5436416017) (lf 5436416017)) (node (lf 1135043461982617780) (lf 7453376411968333201450) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 7600842271574514024582) (lf 9371864802941729341456) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1531963) (lf 1157533965281181708) (lf 1531963) (lf 1531963)) (node (lf 999917878962176198) (lf 9224137725765430362124) (lf 999917878962176198) (lf 999917878962176198)) (lf 17114816735)) (node (node (lf 119859250970762) (lf 8855148809891132719132) (lf 119859250970762) (lf 119859250970762)) (node (lf 1450145) (lf 1157533966891794468) (lf 1450145) (lf 1450145)) (node (lf 6376054863) (lf 9002902898769591320590) (lf 6376054863) (lf 6376054863)) (lf 3260711)) (node (node (lf 92919941079177) (lf 9150485872852442087464) (lf 92919941079177) (lf 92919941079177)) (node (lf 58829174317131) (lf 1157540566243360838) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584145481) (lf 9076545771971115532324) (lf 7584145481) (lf 7584145481)) (lf 3260771)))) (node (node (node (node (lf 1597579) (lf 3228023) (lf 1597579) (lf 1597579)) (node (lf 102266259734699) (lf 9150512897748741242926) (lf 102266259734699) (lf 102266259734699)) (node (lf 114912724082885) (lf 1157562559697469558) (lf 114912724082885) (lf 114912724082885)) (node (lf 16174915757) (lf 7748542328248197529636) (lf 16174915757) (lf 16174915757))) (node (node (lf 1207006484530167821) (lf 5829873768000938803216) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12483739828) (lf 9372026973210245202010) (lf 12483739828) (lf 12483739828)) (node (lf 7718232147) (lf 9076743914961557405704) (lf 7718232147) (lf 7718232147)) (node (lf 2039929) (lf 7748542345840383574084) (lf 2039929) (lf 2039929))) (node (node (lf 14295474329) (lf 7526983234382605828120) (lf 14295474329) (lf 14295474329)) (node (lf 4094074909) (lf 765700456868823054) (lf 4094074909) (lf 4094074909)) (node (lf 14564270233) (lf 9224470992137856385036) (lf 14564270233) (lf 14564270233)) (lf 3449251)) (node (node (lf 270365) (lf 7600977378459460927516) (lf 270365) (lf 270365)) (node (lf 8412670172896167502018) (lf 945847186716147745) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 663585) (lf 1107975676205760534) (lf 663585) (lf 663585)) (lf 3473729))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 11879686309) (lf 9150548930943806783542) (lf 11879686309) (lf 11879686309)) (node (lf 44535523139655) (lf 7453124191697502322696) (lf 44535523139655) (lf 44535523139655)) (node (lf 139654084542638) (lf 9224137740059081523238) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 7527046286980976582788) (lf 6641539514444890226704) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12416622757) (lf 738678858701897736) (lf 12416622757) (lf 12416622757)) (node (lf 14564368595) (lf 882782497342144524) (lf 14564368595) (lf 14564368595)) (node (lf 69827243696219) (lf 9224317901636362715206) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 47830836387863) (lf 7822194189957278826520) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341807) (lf 91270269943830) (lf 4228341807) (lf 4228341807)) (node (lf 14967070931) (lf 7453223274187839537166) (lf 14967070931) (lf 14967070931)) (lf 3244303)) (node (node (lf 1026915284316102788) (lf 7379481342685233922078) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 118211393151111) (lf 1157536166317735978) (lf 118211393151111) (lf 118211393151111)) (node (lf 9445732885817342951584) (lf 1125993373518610454) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3162443))) (node (node (node (lf 110512261111943) (lf 900827138327379996) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879702695) (lf 9150503904843137646664) (lf 11879702695) (lf 11879702695)) (node (lf 13893197967) (lf 7453223270889304653832) (lf 13893197967) (lf 13893197967)) (node (lf 68727597867093) (lf 9002956955159259398182) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 113810124972175) (lf 9150359758868735950864) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825541145) (lf 1157559253780561928) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003799) (lf 6272640659568023879692) (lf 65426781003799) (lf 65426781003799)) (lf 14020102025499227422780)) (node (node (lf 14698143901) (lf 8043744270026546003992) (lf 14698143901) (lf 14698143901)) (node (lf 466977) (lf 141303753916438) (lf 466977) (lf 466977)) (node (lf 14832853205) (lf 7748398200965493506062) (lf 14832853205) (lf 14832853205)) (lf 3490077)) (node (node (lf 1035927981128999046) (lf 7379517376979811090472) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 114912455614601) (lf 1157559257807093828) (lf 114912455614601) (lf 114912455614601)) (node (lf 974951) (lf 1098993765584617494) (lf 974951) (lf 974951)) (lf 3490139))) (node (node (node (lf 1155211) (lf 1144024269602144328) (lf 1155211) (lf 1155211)) (node (lf 3288702993) (lf 9372026965513663807564) (lf 3288702993) (lf 3288702993)) (node (lf 16174948559) (lf 9224137723566407106568) (lf 16174948559) (lf 16174948559)) (node (lf 66528440377399) (lf 9224263843047671382058) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 44531361882121) (lf 5829873772398985314328) (lf 44531361882121) (lf 44531361882121)) (node (lf 1548475) (lf 945832896219463692) (lf 1548475) (lf 1548475)) (node (lf 1108007568553951430) (lf 9002893890470824935436) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9445881521099733975230)) (node (node (lf 10478164998020239958028) (lf 6420223628153316507676) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1614019) (lf 1157559255659610148) (lf 1614019) (lf 1614019)) (node (lf 8523603999) (lf 9002920913168100835342) (lf 8523603999) (lf 8523603999)) (lf 3195179)) (node (node (lf 828759099802173604) (lf 9150548923247225389096) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1486246157188956235) (lf 1157562556476244038) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 6912811049) (lf 7453250307880231714852) (lf 6912811049) (lf 6912811049)) (lf 3211625)))) (node (node (node (node (lf 11074084997) (lf 3342711) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 9372080992216517935150) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 7231754255613330292744) (lf 112713566560397) (lf 112713566560397)) (node (lf 138554573095084) (lf 9002956954059747770404) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 95117487743109) (lf 6715317483540607893520) (lf 95117487743109) (lf 95117487743109)) (node (lf 1482805) (lf 9372063014101892137072) (lf 1482805) (lf 1482805)) (node (lf 981902380739748034) (lf 6051171644292049518604) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9445854497302812229816) (lf 9002956971651933814852) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14295474309) (lf 8855148807692109463576) (lf 14295474309) (lf 14295474309)) (node (lf 8389107741) (lf 891790796242821134) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978123) (lf 765690004797308942) (lf 67626206978123) (lf 67626206978123)) (lf 3383707)) (node (node (lf 1319069) (lf 9372026939125384740892) (lf 1319069) (lf 1319069)) (node (lf 8412670172895966150788) (lf 1157559255793827878) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1827025) (lf 891803990382395414) (lf 1827025) (lf 1827025)) (lf 3178821))) (node (node (node (lf 22541666230281) (lf 3473791) (lf 22541666230281) (lf 22541666230281)) (node (lf 12684992653) (lf 9372080996614564446262) (lf 12684992653) (lf 12684992653)) (node (lf 52232104501263) (lf 738665108095549448) (lf 52232104501263) (lf 52232104501263)) (node (lf 1974481) (lf 9002893904764476096550) (lf 1974481) (lf 1974481))) (node (node (lf 43433863553039) (lf 7895918111459421437968) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339772698647) (lf 765686706262515720) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916741) (lf 1098955282677153804) (lf 14295916741) (lf 14295916741)) (node (lf 114248139087094465260372026) (lf 9002956974950468698186) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 5838921751) (lf 7379481339386699038744) (lf 5838921751) (lf 5838921751)) (node (lf 12819325111) (lf 93467145748502) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855819) (lf 9224110705267177717774) (lf 138003407855819) (lf 138003407855819)) (lf 3408145)) (node (node (lf 1324087980348211239) (lf 7527091324072197799966) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8486466154191170060422) (lf 1157540564364312618) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 194621209395302) (lf 1098986069003108374) (lf 194621209395302) (lf 194621209395302)) (lf 3342667))) (node (node (node (lf 110512261111941) (lf 1080971123422527516) (lf 110512261111941) (lf 110512261111941)) (node (lf 11745452199) (lf 8855392028460266979400) (lf 11745452199) (lf 11745452199)) (node (lf 8191291231262545068174) (lf 9224110701968642834440) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724936103172250681428) (lf 9224471006431507546150) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 96217938911367) (lf 7527091316375616405520) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416639145) (lf 1157515273583230988) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038939215052822) (lf 9002758782482003574796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16980599005)) (node (node (lf 12550660235) (lf 6198817663272125448220) (lf 12550660235) (lf 12550660235)) (node (lf 1564833) (lf 747687708901818404) (lf 1564833) (lf 1564833)) (node (lf 14832804045) (lf 7305793436785970806798) (lf 14832804045) (lf 14832804045)) (lf 3195173)) (node (node (lf 22542605918217) (lf 9371765736944066543656) (lf 22542605918217) (lf 22542605918217)) (node (lf 972891882211819716) (lf 1126007667640188996) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7986798631) (lf 1126034055449444374) (lf 7986798631) (lf 7986798631)) (lf 3440993))) (node (node (node (lf 11476787339) (lf 1144052856904466556) (lf 11476787339) (lf 11476787339)) (node (lf 7583703057) (lf 9372062995410194464846) (lf 7583703057) (lf 7583703057)) (node (lf 14027432081) (lf 9076680864566774104072) (lf 14027432081) (lf 14027432081)) (node (lf 113039213253971786519593046) (lf 9224281857446180896810) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 97316511015053) (lf 7379400274593406222360) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819325099) (lf 1157559254048997388) (lf 12819325099) (lf 12819325099)) (node (lf 5973385289) (lf 7748524300655548481548) (lf 5973385289) (lf 5973385289)) (lf 1056889)) (node (node (lf 12684861581) (lf 7600833263271384809500) (lf 12684861581) (lf 12684861581)) (node (lf 1613893) (lf 1125990075454144548) (lf 1613893) (lf 1613893)) (node (lf 14967070879) (lf 9076743918260092289038) (lf 14967070879) (lf 14967070879)) (lf 3375405)) (node (node (lf 828759099802157192) (lf 9298239969427482083368) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 981897982156300482) (lf 1157560357721391178) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8120770601) (lf 9224137738959569895460) (lf 8120770601) (lf 8120770601)) (lf 3285391)))) (node (node (node (node (lf 13221601413) (lf 3506553) (lf 13221601413) (lf 13221601413)) (node (lf 11068316686594672508940) (lf 9372026952319524274228) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14027432133) (lf 9076428662987640897544) (lf 14027432133) (lf 14027432133)) (node (lf 16175128783) (lf 9224471005331995918372) (lf 16175128783) (lf 16175128783))) (node (node (lf 112711552868493) (lf 7600761199080276983824) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515701) (lf 10805583894) (lf 1515701) (lf 1515701)) (node (lf 1744981) (lf 7453124193896525578252) (lf 1744981) (lf 1744981)) (node (lf 69827377979507) (lf 9224471022924181962820) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 116560313417880) (lf 6346436649659320827928) (lf 116560313417880) (lf 116560313417880)) (node (lf 16980091067) (lf 945844441963970574) (lf 16980091067) (lf 16980091067)) (node (lf 12765696389844770185298) (lf 945833992576483342) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3293449)) (node (node (lf 29140078370853) (lf 7379454321087469649950) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736550504854519879) (lf 882798990016725025) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1810641) (lf 1107976775717404694) (lf 1810641) (lf 1810641)) (lf 3293509))) (node (node (node (lf 1188989885655154697) (lf 878288798419763216) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 34637770743847) (lf 9371846811632964010042) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858300559) (lf 891787497707847688) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852679251) (lf 7748524314949199642662) (lf 7852679251) (lf 7852679251))) (node (node (lf 1216014783430770703) (lf 7895963147455695224848) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16577405111) (lf 1157532865501102088) (lf 16577405111) (lf 16577405111)) (node (lf 16443416773) (lf 6272631652368769122316) (lf 16443416773) (lf 16443416773)) (node (lf 140204578660539) (lf 9224471026222716846154) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10330573028833030774806) (lf 7527091320773662916632) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819292335) (lf 108862456250390) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029675210) (lf 7453232281387094294542) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375385)) (node (node (lf 100617059377319) (lf 7600959365160463040542) (lf 100617059377319) (lf 100617059377319)) (node (lf 4899528773) (lf 1125993373518610465) (lf 4899528773) (lf 4899528773)) (node (lf 15436906690) (lf 945864778902454294) (lf 15436906690) (lf 15436906690)) (lf 3162451))) (node (node (node (lf 110512261243017) (lf 900827138461597726) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745419407) (lf 9150566955237920948296) (lf 11745419407) (lf 11745419407)) (node (lf 5436465169) (lf 7748380183268449107976) (lf 5436465169) (lf 5436465169)) (node (lf 136905641205941) (lf 7748515309948968140842) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7600770206283894702214) (lf 9371846788543219826704) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416622745) (lf 882782497342234636) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631495) (lf 7305676342096147333132) (lf 122609976631495) (lf 122609976631495)) (lf 14093889002893577273406)) (node (node (lf 102265185861770) (lf 7379409283991684235292) (lf 102265185861770) (lf 102265185861770)) (node (lf 2105533) (lf 882795697723179044) (lf 2105533) (lf 2105533)) (node (lf 16980353181) (lf 9076680867865308987406) (lf 16980353181) (lf 16980353181)) (lf 3326245)) (node (node (lf 31338833158153) (lf 9150422822457658785832) (lf 31338833158153) (lf 31338833158153)) (node (lf 972891882211819656) (lf 1157536168196784198) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1892519) (lf 7305658340891777351716) (lf 1892519) (lf 1892519)) (lf 3539297))) (node (node (node (lf 13624500363) (lf 6346364587667236257808) (lf 13624500363) (lf 13624500363)) (node (lf 16174686383) (lf 9372026969911710318676) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 9002902895471056437256) (lf 1728595) (lf 1728595)) (node (lf 140204444672183) (lf 9076897056040585953322) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 114910844559497) (lf 8855139800492854706200) (lf 114910844559497) (lf 114910844559497)) (node (lf 1532075) (lf 1157562552583929868) (lf 1532075) (lf 1532075)) (node (lf 14564384981) (lf 7748542315054057996300) (lf 14564384981) (lf 14564384981)) (lf 2105593)) (node (node (lf 34636696838159) (lf 7379481341585722294300) (lf 34636696838159) (lf 34636696838159)) (node (lf 178125984563269) (lf 1157518573862993958) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587343) (lf 9224480000436622770190) (lf 17114587343) (lf 17114587343)) (lf 3424565)) (node (node (lf 1342104577880981547) (lf 9372080988917983051816) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1679437) (lf 1108000964973576225) (lf 1679437) (lf 1679437)) (node (lf 1621361843396739112) (lf 9002893903664964468772) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3482023))))) (node (node (node (node (node (lf 1597573) (lf 3342709) (lf 1597573) (lf 1597573)) (node (lf 96218878664843) (lf 9372026947921477763116) (lf 96218878664843) (lf 96218878664843)) (node (lf 51132458639373) (lf 1157560360539963508) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175112397) (lf 9002902910864219226148) (lf 16175112397) (lf 16175112397))) (node (node (lf 42334217805837) (lf 7895891089861657165840) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686377) (lf 9372062999808240975958) (lf 16174686377) (lf 16174686377)) (node (lf 7718215763) (lf 9076707886164538376200) (lf 7718215763) (lf 7718215763)) (node (lf 1144050661371592886) (lf 9002902928456405270596) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 679959) (lf 6715326495137909162008) (lf 679959) (lf 679959)) (node (lf 4094124077) (lf 747686058359308302) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 9076743917160580661260) (lf 16711885013) (lf 16711885013)) (lf 3318163)) (node (node (lf 999903581619609742) (lf 7600896313666168111132) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 112713432342661) (lf 1157533967026012198) (lf 112713432342661) (lf 112713432342661)) (node (lf 761937) (lf 909817289648668694) (lf 761937) (lf 761937)) (lf 3522875))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (node (lf 103915460059277) (lf 9150539923744552026166) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832738445) (lf 6272532570977943535624) (lf 14832738445) (lf 14832738445)) (node (lf 139654084739278) (lf 7748398214159633039398) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 7527046280383705464964) (lf 9371648630159615164432) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482917) (lf 1157502079175065608) (lf 1482917) (lf 1482917)) (node (lf 12544308438262711230546) (lf 738667307118805004) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727732068411) (lf 9224281872839343685702) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 3691192343) (lf 6862963498122637312024) (lf 3691192343) (lf 3691192343)) (node (lf 16980091053) (lf 1125988427059118094) (lf 16980091053) (lf 16980091053)) (node (lf 14832853195) (lf 6272631653468280750094) (lf 14832853195) (lf 14832853195)) (lf 3326221)) (node (node (lf 99517413531813) (lf 7527046288075924013086) (lf 99517413531813) (lf 99517413531813)) (node (lf 113812943986823) (lf 1157533967294447658) (lf 113812943986823) (lf 113812943986823)) (node (lf 1777825) (lf 945849385739436054) (lf 1777825) (lf 1777825)) (lf 3260743))) (node (node (node (lf 110510650499207) (lf 878297595049787416) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318524510375) (lf 9372026955618059157562) (lf 97318524510375) (lf 97318524510375)) (node (lf 113813078204559) (lf 6272631650169745866760) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528306159701) (lf 9002920926362240368678) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 96216999387271) (lf 7600833256674315042832) (lf 96216999387271) (lf 96216999387271)) (node (lf 3825655861) (lf 945830694041690120) (lf 3825655861) (lf 3825655861)) (node (lf 52232641470535) (lf 9002749775282748817420) (lf 52232641470535) (lf 52232641470535)) (node (lf 139654822838458) (lf 9224480056511715786868) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 972878685320454280) (lf 9150485864056349065240) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325151) (lf 134151224066070) (lf 17114325151) (lf 17114325151)) (node (lf 8389369933) (lf 7231889366900686536718) (lf 8389369933) (lf 8389369933)) (lf 3375389)) (node (node (lf 819750800968704134) (lf 9372026940224896368670) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 114912455614661) (lf 909834887673495620) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 1098989367538040854) (lf 16443547813) (lf 16443547813)) (lf 3359063))) (node (node (node (lf 7379454317793767399558) (lf 927851487487967304) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3288719377) (lf 9372062992111659581512) (lf 3288719377) (lf 3288719377)) (node (lf 7583965201) (lf 7453250292487068925960) (lf 7583965201) (lf 7583965201)) (node (lf 1117027413064843444) (lf 7748524317148222898218) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 1187857) (lf 9372026932528314974224) (lf 1187857) (lf 1187857)) (node (lf 1414197357364871227) (lf 909815644810723340) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 1108007568621101266) (lf 7305793435686459179020) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 17114816703)) (node (node (lf 1286173) (lf 9150296715071022415900) (lf 1286173) (lf 1286173)) (node (lf 2105521) (lf 909817295487451172) (lf 2105521) (lf 2105521)) (node (lf 6376054815) (lf 9076689875064563744782) (lf 6376054815) (lf 6376054815)) (lf 3309863)) (node (node (lf 97318121824393) (lf 9371846801737359360040) (lf 97318121824393) (lf 97318121824393)) (node (lf 58829979623499) (lf 1157559257941311558) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584145449) (lf 9224119724561060380708) (lf 7584145449) (lf 7584145449)) (lf 3309923)))) (node (node (node (node (lf 106661890015364) (lf 3252619) (lf 106661890015364) (lf 106661890015364)) (node (lf 95669055742090) (lf 8855401021365870575662) (lf 95669055742090) (lf 95669055742090)) (node (lf 14027432139) (lf 630578716099051528) (lf 14027432139) (lf 14027432139)) (node (lf 16980418733) (lf 9002920925262728740900) (lf 16980418733) (lf 16980418733))) (node (node (lf 112709673787531) (lf 6198808649475800924176) (lf 112709673787531) (lf 112709673787531)) (node (lf 1491124) (lf 9298276025712291807322) (lf 1491124) (lf 1491124)) (node (lf 7718264915) (lf 9224317867551502254088) (lf 7718264915) (lf 7718264915)) (node (lf 8121147509) (lf 9002920942854914785348) (lf 8121147509) (lf 8121147509))) (node (node (lf 12147957893) (lf 7600770210677578252312) (lf 12147957893) (lf 12147957893)) (node (lf 8389107765) (lf 1157518572252381198) (lf 8389107765) (lf 8389107765)) (node (lf 16711884953) (lf 9224479999337111142412) (lf 16711884953) (lf 16711884953)) (lf 3482023)) (node (node (lf 270361) (lf 7896134290838605381660) (lf 270361) (lf 270361)) (node (lf 7822338331541218279556) (lf 945847192018108454) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106390194915959185433296928) (lf 1125990074983677974) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506497))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 11879686285) (lf 9150666024534118629430) (lf 11879686285) (lf 11879686285)) (node (lf 52232104534087) (lf 7748272096877392019464) (lf 52232104534087) (lf 52232104534087)) (node (lf 139653413453998) (lf 7305793449980110340134) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 1171471) (lf 7379409277394614468624) (lf 1171471) (lf 1171471)) (node (lf 12685058213) (lf 1157515273314795528) (lf 12685058213) (lf 12685058213)) (node (lf 121510330785989) (lf 891789696731103244) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827243696187) (lf 9076897071433748742214) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 47832447000599) (lf 7895981166252251250712) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341791) (lf 141298384551958) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356811) (lf 7748371179367729233934) (lf 138003676356811) (lf 138003676356811)) (lf 3260687)) (node (node (lf 1026919682362613892) (lf 7527055295275178770462) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8486466157489772093634) (lf 945849385739436065) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 876647) (lf 891820483057057814) (lf 876647) (lf 876647)) (lf 3195211))) (node (node (node (lf 84122371432581) (lf 927848736091652124) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879702671) (lf 9371864833728054919240) (lf 11879702671) (lf 11879702671)) (node (lf 14966972615) (lf 7748371176069194350600) (lf 14966972615) (lf 14966972615)) (node (lf 68727597867061) (lf 9076743931454231822374) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113811198713999) (lf 9371720687753653223440) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639529) (lf 725157614727577612) (lf 8120639529) (lf 8120639529)) (node (lf 65427317907479) (lf 7231871351402665394188) (lf 65427317907479) (lf 65427317907479)) (lf 14020102025498824769596)) (node (node (lf 12550643851) (lf 9372026936926361485336) (lf 12550643851) (lf 12550643851)) (node (lf 96718788214909369626001440) (lf 137449758998550) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853197) (lf 9002776797980024717326) (lf 14832853197) (lf 14832853197)) (lf 3359007)) (node (node (lf 1035927981531652230) (lf 7896026211044618059816) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125705) (lf 1157560357318737988) (lf 119310502125705) (lf 119310502125705)) (node (lf 843847) (lf 1108000964973576214) (lf 843847) (lf 843847)) (lf 3318163))) (node (node (node (lf 11476770955) (lf 981902379597906006) (lf 11476770955) (lf 11476770955)) (node (lf 7583703085) (lf 9372062994310682837068) (lf 7583703085) (lf 7583703085)) (node (lf 14027448465) (lf 7305793433487435923464) (lf 14027448465) (lf 14027448465)) (node (lf 69827109511223) (lf 7748542331546732412970) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 82209907429036952849072140) (lf 6198808653873847435288) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16845873339) (lf 1157540562351046668) (lf 16845873339) (lf 16845873339)) (node (lf 5973401685) (lf 9076680866765797359628) (lf 5973401685) (lf 5973401685)) (lf 2105473)) (node (node (lf 1286285) (lf 7600815248872875294748) (lf 1286285) (lf 1286285)) (node (lf 1630403) (lf 1157560355171254308) (lf 1630403) (lf 1630403)) (node (lf 14967070935) (lf 9076707889463073259534) (lf 14967070935) (lf 14967070935)) (lf 3244331)) (node (node (lf 792726454291169416) (lf 9298140890235679752232) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1486246157188972619) (lf 945866983227408458) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8121098313) (lf 7748398213060121411620) (lf 8121098313) (lf 8121098313)) (lf 3260777)))) (node (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 9371846808334429126708) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738507) (lf 7305541231908302716936) (lf 14832738507) (lf 14832738507)) (node (lf 131956697825452) (lf 9076743930354720194596) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 112709673787525) (lf 6862891436130552741904) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325524299813) (lf 9372081028500401651824) (lf 64325524299813) (lf 64325524299813)) (node (lf 117661972979906) (lf 6124958620587021942796) (lf 117661972979906) (lf 117661972979906)) (node (lf 1153058410315055288) (lf 9076743947946906239044) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14295670941) (lf 9150296712871999160344) (lf 14295670941) (lf 14295670941)) (node (lf 12685107381) (lf 891801246435426318) (lf 12685107381) (lf 12685107381)) (node (lf 67626341195851) (lf 882783596853772302) (lf 67626341195851) (lf 67626341195851)) (lf 3178761)) (node (node (lf 1319065) (lf 9372062967922403770396) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 1157560355305472038) (lf 1630279) (lf 1630279)) (node (lf 2105567) (lf 909818389160312854) (lf 2105567) (lf 2105567)) (lf 3195205))) (node (node (node (lf 40133852274697) (lf 3506559) (lf 40133852274697) (lf 40133852274697)) (node (lf 6936768500368374268044) (lf 8855337977568157040698) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322848423588720590862) (lf 747672307484508168) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1974449) (lf 9076680881059448520742) (lf 1974449) (lf 1974449))) (node (node (lf 43433863667727) (lf 9297870661063897497616) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638307581975) (lf 765700456466169864) (lf 34638307581975) (lf 34638307581975)) (node (lf 16443416787) (lf 1107962482066112524) (lf 16443416787) (lf 16443416787)) (node (lf 140204713140443) (lf 9076743951245441122378) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1253401) (lf 7600842268271616311320) (lf 1253401) (lf 1253401)) (node (lf 12819325103) (lf 141298653020182) (lf 12819325103) (lf 12819325103)) (node (lf 14698569931) (lf 6272640660667535507470) (lf 14698569931) (lf 14698569931)) (lf 3440913)) (node (node (lf 1324114368627277863) (lf 7379535385880762466334) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 8486466157489704943750) (lf 1098971775351734305) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892581) (lf 1107993268392067094) (lf 1892581) (lf 1892581)) (lf 3391821))) (node (node (node (lf 92919001391241) (lf 1135014318951071772) (lf 92919001391241) (lf 92919001391241)) (node (lf 12819226795) (lf 9150539933640156676168) (lf 12819226795) (lf 12819226795)) (node (lf 5436465229) (lf 6272640657369000624136) (lf 5436465229) (lf 5436465229)) (node (lf 13724936103172250681396) (lf 9224480013630762303526) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 113810124955783) (lf 9371765723749927010320) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416639129) (lf 747686058225090572) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748167) (lf 9076545758776975998988) (lf 119311441748167) (lf 119311441748167)) (lf 16980598973)) (node (node (lf 14698143883) (lf 6346391615862070296604) (lf 14698143883) (lf 14698143883)) (node (lf 2105535) (lf 765702099425329185) (lf 2105535) (lf 2105535)) (node (lf 16980353237) (lf 7453367389375915655182) (lf 16980353237) (lf 16980353237)) (lf 3227941)) (node (node (lf 2751782949) (lf 7379535391378320605224) (lf 2751782949) (lf 2751782949)) (node (lf 7969930299079227113608) (lf 1157562556342026308) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6912794663) (lf 1126035154961088534) (lf 6912794663) (lf 6912794663)) (lf 3473761))) (node (node (node (lf 13624270987) (lf 5756068777307456864272) (lf 13624270987) (lf 13624270987)) (node (lf 11879702701) (lf 9372081009808703979598) (lf 11879702701) (lf 11879702701)) (node (lf 16174948553) (lf 9224254817156718952456) (lf 16174948553) (lf 16174948553)) (node (lf 113039213253971786519593014) (lf 9002956957358282653738) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 114908697059469) (lf 7526974227183351070744) (lf 114908697059469) (lf 114908697059469)) (node (lf 1564859) (lf 1107974028415385612) (lf 1564859) (lf 1564859)) (node (lf 8120901717) (lf 9002902897670079692812) (lf 8120901717) (lf 8120901717)) (lf 1056881)) (node (node (lf 14832345229) (lf 8043555121041219354652) (lf 14832345229) (lf 14832345229)) (node (lf 46734412161093) (lf 1157562554194542628) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038159) (lf 9224317870850037137422) (lf 14967038159) (lf 14967038159)) (lf 3391789)) (node (node (lf 1400875) (lf 9372026945722454507560) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 1126010968322555978) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1621361844068073544) (lf 7305793448880598712356) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 3408241)))) (node (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 97318390292621) (lf 9372062981116543303732) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432077) (lf 9224002615577585745928) (lf 14027432077) (lf 14027432077)) (node (lf 17114734767) (lf 9224480012531250675748) (lf 17114734767) (lf 17114734767))) (node (node (lf 112711552835717) (lf 7895909104260166680592) (lf 112711552835717) (lf 112711552835717)) (node (lf 16443187381) (lf 141303619682337) (lf 16443187381) (lf 16443187381)) (node (lf 64327135158341) (lf 7748272099076415275020) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827377979499) (lf 9224480030123436720196) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 116560313385092) (lf 6420223625954293252120) (lf 116560313385092) (lf 116560313385092)) (node (lf 12685058221) (lf 1157540562485264398) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439179) (lf 1098956382188781582) (lf 121510733439179) (lf 121510733439179)) (lf 3326217)) (node (node (lf 1315079681447624741) (lf 7895963155152276619294) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1468229558850879559) (lf 882798996258062378) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 2105565) (lf 1125991174495322134) (lf 2105565) (lf 2105565)) (lf 3342661))) (node (node (node (lf 1188989886728896521) (lf 900827137522073616) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 25841409253391) (lf 8855419042361449857082) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448519) (lf 909801896485765128) (lf 14027448519) (lf 14027448519)) (node (lf 8255365235) (lf 9002902911963730853926) (lf 8255365235) (lf 8255365235))) (node (node (lf 87420906365067) (lf 6420241635954756255760) (lf 87420906365067) (lf 87420906365067)) (node (lf 12819292327) (lf 891801246032773128) (lf 12819292327) (lf 12819292327)) (node (lf 9003002018649834406084) (lf 7231862344203410636812) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139654890217690) (lf 9224480033421971603530) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 84628054252200188107210760) (lf 9371765728147973521432) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292319) (lf 141300532297750) (lf 12819292319) (lf 12819292319)) (node (lf 6241869909) (lf 7748380186566983991310) (lf 6241869909) (lf 6241869909)) (lf 3408153)) (node (node (lf 96218610196615) (lf 9150485867354883948574) (lf 96218610196615) (lf 96218610196615)) (node (lf 40136939708425) (lf 1125993376136511530) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007269) (lf 1098987168514752534) (lf 2007269) (lf 2007269)) (lf 3277139))) (node (node (node (lf 6198790635083801870468) (lf 918841536971112478) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7010555477762724118670) (lf 9150666034429723279432) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448841) (lf 9002758780282980319240) (lf 5436448841) (lf 5436448841)) (node (lf 136905641074869) (lf 9002893906963499352106) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7600842263877932630150) (lf 7600977371862391160848) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16711622837) (lf 882794047046451212) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068499) (lf 7453250294686092181516) (lf 135804653068499) (lf 135804653068499)) (lf 14093889002893308837950)) (node (node (lf 119857371906186) (lf 7526983236581629083676) (lf 119857371906186) (lf 119857371906186)) (node (lf 1515697) (lf 1157532867380150308) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 9224254820455253835790) (lf 6376087639) (lf 6376087639)) (lf 3162407)) (node (node (lf 2751766537) (lf 9297996775047603634216) (lf 2751766537) (lf 2751766537)) (node (lf 972891882211803272) (lf 945864778902454305) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16577781959) (lf 7453232293481722200100) (lf 16577781959) (lf 16577781959)) (lf 3162467))) (node (node (node (lf 1155085) (lf 6420151563962208682000) (lf 1155085) (lf 1155085)) (node (lf 11879686313) (lf 9372062998708729348180) (lf 11879686313) (lf 11879686313)) (node (lf 50033618231379) (lf 9076689871766028861448) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775308983) (lf 9224471008630530801706) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7674566190327676371080) (lf 6198817661073102192664) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16845856939) (lf 88520215674894) (lf 16845856939) (lf 16845856939)) (node (lf 14564384969) (lf 9002920912068589207564) (lf 14564384969) (lf 14564384969)) (lf 2105585)) (node (node (lf 52228882882575) (lf 7527055294175667142684) (lf 52228882882575) (lf 52228882882575)) (node (lf 178126521434181) (lf 882796790993436705) (lf 178126521434181) (lf 178126521434181)) (node (lf 14966972575) (lf 747687700647411734) (lf 14966972575) (lf 14966972575)) (lf 3473717)) (node (node (lf 1342130966160048171) (lf 7527055302971760164908) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 44535388921925) (lf 1108000965712068690) (lf 44535388921925) (lf 44535388921925)) (node (lf 8255266891) (lf 9076680879959936892964) (lf 8255266891) (lf 8255266891)) (lf 3506545))))) (node (node (node (node (node (lf 1138823) (lf 3162487) (lf 1138823) (lf 1138823)) (node (lf 102815948431499) (lf 9372080991117006307372) (lf 102815948431499) (lf 102815948431499)) (node (lf 12249052440094493458444) (lf 1126034055449444385) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16980517069) (lf 9076689887159191650340) (lf 16980517069) (lf 16980517069))) (node (node (lf 1207006483456327693) (lf 8043465042451602014224) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 16174686353) (lf 9372081014206750490710) (lf 16174686353) (lf 16174686353)) (node (lf 63228026216531) (lf 9224281838754483224584) (lf 63228026216531) (lf 63228026216531)) (node (lf 1117028512710705334) (lf 9076689904751377694788) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10537345157) (lf 6862900447727854010392) (lf 10537345157) (lf 10537345157)) (node (lf 8389107771) (lf 1157516373229092878) (lf 8389107771) (lf 8389107771)) (node (lf 14564368537) (lf 9224317869750525509644) (lf 14564368537) (lf 14564368537)) (lf 3350935)) (node (node (lf 1318945) (lf 8855274910680699322396) (lf 1318945) (lf 1318945)) (node (lf 117111478853765) (lf 909818394999078950) (lf 117111478853765) (lf 117111478853765)) (node (lf 761889) (lf 945846087204503574) (lf 761889) (lf 761889)) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (node (lf 12684992683) (lf 8043744286519220420662) (lf 12684992683) (lf 12684992683)) (node (lf 8117504253868195217548) (lf 7231763262812585050120) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654084739246) (lf 9002776811174164250662) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 7527046286980976582794) (lf 6198817656675055681552) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16443154597) (lf 1157503178686709768) (lf 16443154597) (lf 16443154597)) (node (lf 12544308438262711230532) (lf 747674506507763724) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 68727732002875) (lf 9002956972751445442630) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 5838675991) (lf 7379472332187444281368) (lf 5838675991) (lf 5838675991)) (node (lf 16980091037) (lf 1157562552718147598) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066955) (lf 7231862345302922264590) (lf 122610245066955) (lf 122610245066955)) (lf 3162383)) (node (node (lf 125906229502117) (lf 7600833264370896437278) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 909820588183601185) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105553) (lf 1098971775351734294) (lf 2105553) (lf 2105553)) (lf 3293511))) (node (node (node (lf 92919001325703) (lf 878304192119652376) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879702699) (lf 9298276008120105762874) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 7231862342004387381256) (lf 14966972619) (lf 14966972619)) (node (lf 66528306159669) (lf 9076707902657212792870) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 113809185431687) (lf 7895981161854204739600) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825655849) (lf 945844441561317384) (lf 3825655849) (lf 3825655849)) (node (lf 65426781003847) (lf 9076536751577721241612) (lf 65426781003847) (lf 65426781003847)) (lf 2072701)) (node (node (lf 10671595659) (lf 9371846792941266337816) (lf 10671595659) (lf 10671595659)) (node (lf 516129) (lf 141303619682326) (lf 516129) (lf 516129)) (node (lf 6241755165) (lf 7305676343195658960910) (lf 6241755165) (lf 6241755165)) (lf 3391773)) (node (node (lf 1035927981531660455) (lf 9372062969021915398174) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 119310502125765) (lf 1157536168062566468) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369543845) (lf 1107996566926999574) (lf 15369543845) (lf 15369543845)) (lf 3424599))) (node (node (node (lf 7379454317793767399556) (lf 1080973874818842696) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7583703087) (lf 9372081006510169096264) (lf 7583703087) (lf 7583703087)) (node (lf 14027448525) (lf 7748398197666958622728) (lf 14027448525) (lf 14027448525)) (node (lf 1135041811574325428) (lf 9002902914162754109482) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 9346855575561) (lf 9372062961325334003728) (lf 9346855575561) (lf 9346855575561)) (node (lf 11585104751533025091626) (lf 945832893064945676) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1108004270019068102) (lf 7453367388276404027404) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 17114783967)) (node (node (lf 1279055281669775372) (lf 9297870667660967264284) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 2105505) (lf 1157536165915082788) (lf 2105505) (lf 2105505)) (node (lf 8523604047) (lf 9224263827654508593166) (lf 8523604047) (lf 8523604047)) (lf 3326247)) (node (node (lf 101716168335497) (lf 7896134297435675148328) (lf 101716168335497) (lf 101716168335497)) (node (lf 1486237360290627659) (lf 1157560357452955718) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 8121016393) (lf 7231889378995314442276) (lf 8121016393) (lf 8121016393)) (lf 3342691)))) (node (node (node (node (lf 9463472261) (lf 3277175) (lf 9463472261) (lf 9463472261)) (node (lf 102266125508746) (lf 9150548926545760272430) (lf 102266125508746) (lf 102266125508746)) (node (lf 114912724082829) (lf 6051162634893771505672) (lf 114912724082829) (lf 114912724082829)) (node (lf 15369609389) (lf 9076707901557701165092) (lf 15369609389) (lf 15369609389))) (node (node (lf 112710479093899) (lf 6346382602065745772560) (lf 112710479093899) (lf 112710479093899)) (node (lf 1523892) (lf 9372063002007264231514) (lf 1523892) (lf 1523892)) (node (lf 12470512453668972429395) (lf 9224470989938833129480) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 113643749955258445950812216) (lf 9076707919149887209540) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14295670937) (lf 7822131139562495524888) (lf 14295670937) (lf 14295670937)) (node (lf 4094009373) (lf 882794047180668942) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 738668406630432782) (lf 1794139) (lf 1794139)) (lf 3514795)) (node (node (lf 270353) (lf 8043708243428550230044) (lf 270353) (lf 270353)) (node (lf 8412634141899923931268) (lf 945847189870624806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827037) (lf 765703198936973334) (lf 1827037) (lf 1827037)) (lf 3522881))) (node (node (node (lf 891803995215036551) (lf 3359103) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 12684992677) (lf 9372026953419035902006) (lf 12684992677) (lf 12684992677)) (node (lf 43435743043599) (lf 9002650693891923230728) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 7453367402570055188518) (lf 1974385) (lf 1974385))) (node (node (lf 25840603766799) (lf 7526983229984559317008) (lf 25840603766799) (lf 25840603766799)) (node (lf 16443154597) (lf 747686057956655112) (lf 16443154597) (lf 16443154597)) (node (lf 14832804051) (lf 909804095509020684) (lf 14832804051) (lf 14832804051)) (node (lf 69827243499579) (lf 9224471024023693590598) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 3691241495) (lf 8043555118842196099096) (lf 3691241495) (lf 3691241495)) (node (lf 4228309039) (lf 93461307203606) (lf 4228309039) (lf 4228309039)) (node (lf 14967070923) (lf 9002749776382260445198) (lf 14967070923) (lf 14967070923)) (lf 3293455)) (node (node (lf 1026919682631049348) (lf 7822203200455068467230) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7896134315035445444742) (lf 945849391041364010) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 942183) (lf 909834881834975254) (lf 942183) (lf 942183)) (lf 3244363))) (node (node (node (lf 92918464454789) (lf 963877533110681628) (lf 92918464454789) (lf 92918464454789)) (node (lf 105015105904807) (lf 9371873840927309676616) (lf 105015105904807) (lf 105015105904807)) (node (lf 13893165199) (lf 9002749773083725561864) (lf 13893165199) (lf 13893165199)) (node (lf 66528305913909) (lf 9224317884044176670758) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113810124955787) (lf 7379481334988652527632) (lf 113810124955787) (lf 113810124955787)) (node (lf 8120639513) (lf 88520081457164) (lf 8120639513) (lf 8120639513)) (node (lf 65426780905495) (lf 7305658327697637818380) (lf 65426780905495) (lf 65426780905495)) (lf 16980599029)) (node (node (lf 14698127499) (lf 9372062965723380514840) (lf 14698127499) (lf 14698127499)) (node (lf 1564857) (lf 141304022384662) (lf 1564857) (lf 1564857)) (node (lf 16980353243) (lf 9076563774274997141518) (lf 16980353243) (lf 16980353243)) (lf 3490079)) (node (node (lf 1384489) (lf 8855256902879259574312) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 1126007667169984545) (lf 114912455598217) (lf 114912455598217)) (node (lf 843815) (lf 1126015363751493654) (lf 843815) (lf 843815)) (lf 3375457))) (node (node (node (lf 13624254603) (lf 1144046259834699888) (lf 13624254603) (lf 13624254603)) (node (lf 3288670225) (lf 9372081008709192351820) (lf 3288670225) (lf 3288670225)) (node (lf 14027432137) (lf 7453367386077380771848) (lf 14027432137) (lf 14027432137)) (node (lf 66528440148023) (lf 9002920928561263624234) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 82209907429036952849055752) (lf 6346382606463792283672) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 138001394393259) (lf 1098955282677243916) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901719) (lf 9224254819355742208012) (lf 8120901719) (lf 8120901719)) (lf 1056895)) (node (node (lf 1548445) (lf 7895963154052764991516) (lf 1548445) (lf 1548445)) (node (lf 1663171) (lf 1125990074983677985) (lf 1663171) (lf 1663171)) (node (lf 14967070927) (lf 9224281842053018107918) (lf 14967070927) (lf 14967070927)) (lf 3309867)) (node (node (lf 828755251310133384) (lf 9371927866530652176424) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 120410416455883) (lf 1157540566511796298) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121098281) (lf 9002776810074652622884) (lf 8121098281) (lf 8121098281)) (lf 3309929)))) (node (node (node (node (lf 1155205) (lf 3424633) (lf 1155205) (lf 1155205)) (node (lf 33538124849165) (lf 9371864822732938641460) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793849485) (lf 7748263089678137262088) (lf 121509793849485) (lf 121509793849485)) (node (lf 138554572898476) (lf 9224317882944665042980) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 95118293082253) (lf 7379400270195359711248) (lf 95118293082253) (lf 95118293082253)) (node (lf 1387172460931514421) (lf 9372081032898448162936) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 119860996235458) (lf 6272532573176966791180) (lf 119860996235458) (lf 119860996235458)) (node (lf 1153058410180837560) (lf 9224317900536851087428) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 98966516727940) (lf 9297870665461944008728) (lf 98966516727940) (lf 98966516727940)) (node (lf 12685107373) (lf 1157533965415399438) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694859) (lf 891790796242731022) (lf 67626072694859) (lf 67626072694859)) (lf 3211529)) (node (node (lf 1319057) (lf 9372080982320913285148) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 1125991174495322145) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826977) (lf 945847186716147734) (lf 1826977) (lf 1826977)) (lf 3227973))) (node (node (node (lf 40134926082057) (lf 3539327) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 9150485882748046737466) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 765686706262425608) (lf 114912858300615) (lf 114912858300615)) (node (lf 7986913395) (lf 9224254833649393369126) (lf 7986913395) (lf 7986913395))) (node (node (lf 1216014782356914191) (lf 7379454313390888255504) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 65424633159703) (lf 1157518571849728008) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368581) (lf 1125976880844029964) (lf 14564368581) (lf 14564368581)) (node (lf 140204713140411) (lf 9224317903835385970762) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 31337759301641) (lf 8855220865286147522584) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819325087) (lf 107762944606230) (lf 12819325087) (lf 12819325087)) (node (lf 16846119123) (lf 7231871352502177021966) (lf 16846119123) (lf 16846119123)) (lf 3457297)) (node (node (lf 1324114369164148775) (lf 7527109338470707314718) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 1646665) (lf 1157559256062263338) (lf 1646665) (lf 1646665)) (node (lf 1876163) (lf 1126007667169984534) (lf 1876163) (lf 1876163)) (lf 3457357))) (node (node (node (lf 110511187435657) (lf 1144021518205829148) (lf 110511187435657) (lf 110511187435657)) (node (lf 11745452175) (lf 8855401035659521736776) (lf 11745452175) (lf 11745452175)) (node (lf 5436465225) (lf 7231871349203642138632) (lf 5436465225) (lf 5436465225)) (node (lf 13724918087124272185396) (lf 7305793452179133595690) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 113811198697607) (lf 7527172381168909221904) (lf 113811198697607) (lf 113811198697607)) (node (lf 16711622839) (lf 765688905285771276) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415315) (lf 9224119711366920847372) (lf 135804250415315) (lf 135804250415315)) (lf 9445872513900345000124)) (node (node (lf 14698373279) (lf 6641539521041959993372) (lf 14698373279) (lf 14698373279)) (node (lf 1548465) (lf 765702107411333156) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 7748515294555805351950) (lf 14832803997) (lf 14832803997)) (lf 3260709)) (node (node (lf 3288670247) (lf 8043618178033072422952) (lf 3288670247) (lf 3288670247)) (node (lf 936859236700815496) (lf 909835981346619425) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023655) (lf 6272640672762163413028) (lf 2023655) (lf 2023655)) (lf 3490145))) (node (node (node (lf 1400971) (lf 5829855753602429288464) (lf 1400971) (lf 1400971)) (node (lf 11879702697) (lf 9150548947436481200212) (lf 11879702697) (lf 11879702697)) (node (lf 14027399313) (lf 7453376393276635529224) (lf 14027399313) (lf 14027399313)) (node (lf 113038991888536552793096246) (lf 9076743933653255077930) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 97316511015049) (lf 7600761203478323494936) (lf 97316511015049) (lf 97316511015049)) (node (lf 16845889723) (lf 1157560353560641548) (lf 16845889723) (lf 16845889723)) (node (lf 5973385241) (lf 9076689873965052117004) (lf 5973385241) (lf 5973385241)) (lf 2105599)) (node (node (lf 14832345229) (lf 8855211860285916020764) (lf 14832345229) (lf 14832345229)) (node (lf 1459212463857270853) (lf 765703198936973345) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587351) (lf 9076897040647423164430) (lf 17114587351) (lf 17114587351)) (lf 3359023)) (node (node (lf 32438747504683) (lf 9298275998224501112872) (lf 32438747504683) (lf 32438747504683)) (node (lf 981896882577490058) (lf 1157562556744679498) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1621361844068073512) (lf 7453367401470543560740) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3441009)))) (node (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (node (lf 11879686315) (lf 8855337975369133785142) (lf 11879686315) (lf 11879686315)) (node (lf 14832738501) (lf 639585915353808904) (lf 14832738501) (lf 14832738501)) (node (lf 16174932143) (lf 7231889380094826070054) (lf 16174932143) (lf 16174932143))) (node (node (lf 112711552966797) (lf 8043483056850111528976) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685058213) (lf 630578716837249032) (lf 12685058213) (lf 12685058213)) (node (lf 64327403610181) (lf 9002650696090946486284) (lf 64327403610181) (lf 64327403610181)) (node (lf 69827377979483) (lf 7748542346939895201862) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 116560313417860) (lf 6862945483724127797272) (lf 116560313417860) (lf 116560313417860)) (node (lf 12685058205) (lf 1157559254183215118) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139091) (lf 1107963581577740302) (lf 138003542139091) (lf 138003542139091)) (lf 3178765)) (node (node (lf 160531650773029) (lf 9150341752166807830558) (lf 160531650773029) (lf 160531650773029)) (node (lf 1468229559387750471) (lf 1157532867782803498) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1810593) (lf 882798990016725014) (lf 1810593) (lf 1810593)) (lf 3162439))) (node (node (node (lf 1188989886728962057) (lf 878287699444989976) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 34637770743823) (lf 9150566947541339553850) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858267791) (lf 945830694041600008) (lf 114912858267791) (lf 114912858267791)) (node (lf 7986896979) (lf 9076689888258703278118) (lf 7986896979) (lf 7986896979))) (node (node (lf 96216999387275) (lf 6715389541134645952528) (lf 96216999387275) (lf 96216999387275)) (node (lf 16577454263) (lf 1157533965012746248) (lf 16577454263) (lf 16577454263)) (node (lf 1761367) (lf 7305649320498383061004) (lf 1761367) (lf 1761367)) (node (lf 139654890217658) (lf 9076897078030818508882) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 10330573028833030774792) (lf 7379535382582227583000) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325175) (lf 111061479538710) (lf 17114325175) (lf 17114325175)) (node (lf 6241869853) (lf 9002758783581515202574) (lf 6241869853) (lf 6241869853)) (lf 3424537)) (node (node (lf 127005875314855) (lf 7600977379558972555294) (lf 127005875314855) (lf 127005875314855)) (node (lf 4899528713) (lf 1157562554597195818) (lf 4899528713) (lf 4899528713)) (node (lf 1876165) (lf 1107994367903711254) (lf 1876165) (lf 1876165)) (lf 3293523))) (node (node (node (lf 7379382255801213173892) (lf 954870333990141982) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1450033) (lf 9298239987019668127816) (lf 1450033) (lf 1450033)) (node (lf 7583965261) (lf 9224119709167897591816) (lf 7583965261) (lf 7583965261)) (node (lf 1135043461982748884) (lf 9076680883258471776298) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 7600842271574581174410) (lf 7896125277042280857616) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12416524441) (lf 1157532865769537548) (lf 12416524441) (lf 12416524441)) (node (lf 135804116164807) (lf 7748398199865981878284) (lf 135804116164807) (lf 135804116164807)) (lf 17114816759)) (node (node (lf 119859250970780) (lf 7600770212876601507868) (lf 119859250970780) (lf 119859250970780)) (node (lf 1515681) (lf 891802890870751265) (lf 1515681) (lf 1515681)) (node (lf 6376087631) (lf 7453376396575170412558) (lf 6376087631) (lf 6376087631)) (lf 3211559)) (node (node (lf 97318121824421) (lf 9371783751342576058408) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 945864784204152902) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 7748380198661611896868) (lf 16577781927) (lf 16577781927)) (lf 3195235))) (node (node (node (lf 24740957921293) (lf 6862873421732043227152) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686289) (lf 9372081013107238862932) (lf 11879686289) (lf 11879686289)) (node (lf 63227757764691) (lf 9224263824355973709832) (lf 63227757764691) (lf 63227757764691)) (node (lf 140204310192311) (lf 9224480015829785559082) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7674638256168252850316) (lf 6346391613663047041048) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 2056379) (lf 141296773808142) (lf 2056379) (lf 2056379)) (node (lf 16711885015) (lf 9076707888363561631756) (lf 16711885015) (lf 16711885015)) (lf 3187075)) (node (node (lf 10551960982613844549654) (lf 7600842270470639566876) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 178126521466949) (lf 882796795087323174) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587295) (lf 765702099425329174) (lf 17114587295) (lf 17114587295)) (lf 3359035)) (node (node (lf 1342130966965354539) (lf 7379508371979579588652) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 51132458688581) (lf 1157560358258262098) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255266859) (lf 9224254832549881741348) (lf 8255266859) (lf 8255266859)) (lf 3178869))))))
set_option maxRecDepth 524288 in
private def p33684 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x407e037800ca00b0aa4802501d8be627d280dc5c5035940662f789e4a02f1bec37c810b0212198a80ac6f90dee1bec54b86fd152a169c2d183dd202717b453350118df61be437b8a970cde2a1a807c2c30519402e37d85a30b4e0f5437b8a65129e27e401b8ff29f2f1bf437d86f7152627d42f98a609dab24f41bd4a6d86fe24f649e81a094d7003c0064a699dd216ca526c5a70b460d941b0804b1f2d28be37c86f705fa1afa50bc5b31daa0fa20d3d001142e0a4c37c86fd0c2e084c37b86fb14da29bc53585a70b461674805864b14d2069c7da85b50b7e12f434685ed149a0f4c77b8bcd145e2db20d3c6f9142e1bf430b81a71f69402e50b86f90dfa185c37b86fb14da29ac80581a70c21285e37c86fd0dee1bec5368a6f14d6285c802864d201617047da500d80520032805c6f90dfa185c1098b6b1f6a16fc5e585ed0bde40261bd9007927a067a802c6fb0df2400e2de8660a00316f47da4fff8e8e20a439e4ffd8e1a1fe27fdc6fb0dee175c3414ff39fe62afa7fcc6fb0df23fde2de865e9feb08c43094ff387762aea7f8c36506c207ac0f88fef80263bc2062c0c5018e18aa7f6c01700193fae03c800c9fd3023c0064fe78baa3f961cf8fe386fa3f8677c879e9fbf168c1b08f769fbb109c30b4fdb861a1b327ecc829104d3b6676c81fe9faf169c1b383650136040a511ca2306fd28c637f8751034528be1bb8a238f3a1d6c0d149d39eb206da49ec75911ab1f343cd48638bc216ea029c6f70dfa28bc37d8a310bda288c2f789d310c61bb42d385a305220a3402985bf07ba00c402c805b11aa24f40c7827308ca3f5616784f90fef04fc39f870b0fee18c2029c6fd0df20d941b086130c2206940f9804b00a6003410380911f191dee3bd881910553f4e025805300193f461bd87938b661e4c7e7c81d0fb93f362e086129f9701dc0064fc985fe0a427e3c63d0b653c662e28f189f8b01c40b14fc38bae18927e0c2ff02b53efe2ec83b49f7b01ac0064f1588023c527ddc5a70b46006c00783dc9e9300f43ae8715903a1c523b3c7671e920e7a7dcc36506aa00b4015825c9f6f01c40064fb58dfa1be43084fb38dee15ec2d543b586da0ed27d0c46f1f413ec637b86269f5f11a40068f8506d60f527d6c14d001920be41785669f57064c18c833306d13ea605980b112013e861c083d49f370dac234856f1f423e6c2d583ef0a060e4a7d3cadd15be0da27d2c5950b2e0da27d1c3810aa6109a7d0c54b0a9a0e4a49ac3ef08a5243648680af12693b5e2d98ed703f93e6e2348f9b0b552826003800b00f2114c2ec83b2937726ec05980b1135526ee4dd80af14113e7e1b58390905f20bc1a64f9d834a07ca7cdc3c708a53e161b683a500191f6e03580a08e231c443ed453d8a7a3e6a0b3cf8502cd3e6e2ae84ed08fa163425187d11f3320a43e047d78e1e1f5c2c6482f8f1220c44174f9783e200b41ed4f9596ba2d6c1b44f9385ee3e4615e82909f1f245c326891495a72b4c56883689f1b09f418e81a504692dc65b88b7506d13e2e0ca8f770b460da27c4c31d04fa0da27c3c50308de0e041ee4f858e960d34387878c96f706440ca88fc96f32de45bd83689f0700b400642ab855607840d64f6986d63da27c0c5071eed3dfe15281169efb0fa4788cf1103fd3dee2df85ba9ef3065428581449eef06540a247298e52207c3d64f2f8b663cbc0da4f758bb216ea7b9c5d70b751d8605d87610e5720343954f7186de0fe27b7c6df0bae1a223bfc8310efd1b7617e8210875b0db41d645678dde159c36e4f6d8dde1b727b5c34d0ff21fec3c54f698966125a3dac7b510521fd27b3c80d10413d960368221014127662eb868693ab1bf437d89db13aa17b44ec4f439e860e72772c7cd0f4d1c0e3818ee49ec708dc1004f61847a08027afc02301b53d760da8f5b83423d66792875c949710045254f578ede1c143d883eb15030fec30847718dfa1bec54047078e0e1dc27aac6011ea70fb47a8cf1104013d3e77f839c9e9b1c1c3b34f4b8ece0e847a4c7070f513d1e40f87289e8b06d47a1c7a70f9a1d927a0c01d001928b637e86fb0be217cc5164a818be217cc5404f3f802a3bc278bcf170b653cf640687ae8eb71c1c3ad4f3b8dfa1be47964f3986de006c20983929e6f068c79acf250ed11eee77c87ba9e671bf437c8f328f7f1f343df47bd8fe61ef2799c2230c253cc62d98f2f8ebe207c3ef4f2d88221842795c1d503413ca61dd839c9e4f12c432f4f25903a1d42791c81d0e3d3c8678583ea9dab3b543d74f1f808a040278ec0f100463c6e03480dc9e331bec37c82a70cc13c5e3f28f0f07d93c561f58f139df60dea788c76f1e1f1f343d84b6783aa2d9a786c1d516b93c2e3d885b30e0a1f92784c1d516d53c1e0348f0580560032781c3ed1e030e8477fcee70f593bf61f5837f1df71eac77cc81d0f253bde37d86f709be1a02380c76b0e021d7c0da4ef5856e06da779c0691de3008c0064eef8c6e16ca776ced104013bae2d983a11dd31f7c773c81f0f413b963b681fe9dc716cc76b82009dc320343b64ed38baa3b4a76fc7031dbb1f842d94edb89c61a0276cc5b31daf1db476ac80d0fc13b4e0dc8ed18ed63b3e40f875e9d9b1bf437b82530c4d286637e86fb0be617c450c4ecb85823b262ef86829d8f0d941b081bb03d5) (ReplayFast.packedGroup 6 0xcc00380010df62a4c16784f9031a01f437c8a950dda168c2ca836706aa008c013802500ce06144e2846101de1cd4385873f102e04f4386812b025219a454180530d1e138c325864d14f6286c248828902c5118637b86fd0b4e168c2ca846108b6069c538845308260f4a3a6ca4d13e91d0e015802300521c7a39bca7b022a286a38fc5a70b460d941b081f107b63e5a386c6fd0dee168c2ca836106aa13a41618a83025a014a382c6f90dee1bf454a86fb1526192c3268a7b021e286a37fc36506c20d6c1aa8f8b001e1bf437b886f0df62a4c035800d0d4f011c02484a28c933ddc4a6453d8b4e167429e458197ca2d1c37e86f70b4616545fc84e30ad31324541426d859e1a3c09f881b0fb21d0a0e0c59d038240142d186f70b4e0f5406786fb14ca21ac37e86f906ca0d8425181f303e200742e0826d0c22184c7eb81810462236c50a84270c9a2bcc0738b1f0a8701d4806426d8df61bdc5328acb0c9a0a9450a41c18dfa1bec37b85a70b4616541b2836106d6007c2df83db071e10440e08a9314ca17c44fc81f10bb613dc2298624838316fc00f836b0b4e168c1ed838f082216541b2836104da114c0e084f78dfa1bdc2ed825b0c4d09b62d383650b460f6c37e86f706c218942ed81c183e2128a0cec64d1fb5033e8108ff3077e2f0a046c6fb0df2126c0ce80cf011a192c0e0826d1fee168c2d383d50dfa1bdc1b2836115962f2c5f283bd14c213dc2f781f313c913de37b886b003a170427b800c84db0704046864b019e06741fd849b0dee169c2d1801107a63fe45e58be509460eec435800d04da2dac2e084f7854a169c2ce811f035e027c29e426d8dee1bf453081cf0022150c24d86ed06f61e6c38287590342067c149826d023a119402a88da83830234067849b0382169c2d183d309460094000836506c2011c0f582a50239070604680cf0dfa169c2d1836506c20f5425181bd83e207040de8fb089471bf437b84a30bda4072251c6fd0dee4064530418186ca0d847ce408d819e06742a1849b0df61bdc251808d129e13dc2c08001023205b432480070df61bdc43886ed0b4e16741b38365084e1bfc35380ff07f229cc473814b02a2271c524856901620cb42c68181060e1f3a353c6f70df61bf454986ed0b2a0d9c1aa83ef151e1a9c47382730c621fe438687d50b1a15840c289c68dff001c37d86f710e2008c0148ff120151a9e2d3836706ca1a9a324c6f70df61bf454985a706ce0d9422c84650c9229cc47384190d4f031c07f4581833a1a9c00885810dee1bec43885a70b3a3fac21346a78dee1bec4a785a70b460d9c1b283d514ca160408188e7006a3fca2c0c6fb0dee21c40ce80171fd2023e24d8118811b1bec37b8871019e06742d3859d011e16043288a1d021a1a9c0068079084e024404687da8d931c3439b46a786ca0d841ad83551f161bdc37d86fd152601240238a650be227e22c0c6fb0dee0674067808f132a0c4c25185430dda13d6366882d0e1e1d2c0b4408f8df61bdc43885a70b3a041c80b8109143a194427a800d011e14f603c842689eb2f945e585a70b4613d402483d489eb1bec37b83bb14c9128e37d86f7031606344ca894f202e042454e86511439033e0ce849b0df61bdc2d3836706ca0dac00f85bf08460e4427a80cf031a063c4a788e700ae040a067c6fb0dee13d400f836b093616fc1c8819d0822150c2d385a30b2a0d84067858109da13dc542894f09c63ddc0248057092e003447386a7029e056403889c7132a2924229832d062605a4539874501621c4c3a68180860f20c43a640cf8df61bdc27a86fd15260674208801f06e60dac2a186ed0b4e165418384a3019e14f42c640cf833a0dac00f841109ea126c2df83910df61bdc2d385a30b2a033c54786a7138e15a4539845300e2003401183da8d4f168c1b081550296003408c80491eed033e37d86f70b4e16542af856114e6271c22980d5019e003229ec45908ca192453988e708a60306060800c8947150c37d86f70dda168c2ce85950fa21c243e0882709461b2c23d86990a762a3c23e84e315090c1e37d86f70a861bb42d1859506260c1c4ca8a4902a205247d68a8f138e1584324858d0a7a1f4454287090f82128c23d84e28c931bdc37d86fd1526169c2ca845908ca29cc47380c708a513d624d85bf033a108c208837307f6150c37d86f90dda192c27a84a70f821f0c384870b0fa220ac36686c906920c4c188865f0dda2f945f88af30bfa19241f487ab0dfe1c7c0454649885610b42c6419d89360674103c36b2049067681386f90dfa185c80081a70dee169c2d1859506ca0d841ad8fb50b6e17041e9819d0c962f945e583750bde27940f581f3004a00441038235001a01bc0348bf1163e114c2178a4e840f1be437e861704522bcc2008bf100f600320cec5a70b460f4c10986fb0df21bdc1b2836106b60d543fa8a6517862f2c7ca85e30be2192432883bf033a27e455d875103d6004437f80250fba00342d99029040e1afc52486a717a940a61b2835b046a2e7c0378601178d409e80081a709361bf437d86f70b4e168c4378a930c9640945e5837507a62982812c5bf2047007c1c947f58df61bdc2d385a306e60dd41e98a6484db09b418886cd104e1c243fa863082d704fc7ff816a9013207c404477b8ef60a5a810c3c31fe5)) (q (ReplayFast.packedGroup 6 0x4b454341c18fb21d2a096c12d1695069e2de85ba83030db42de8f7482431bf437c85bd0c25044602986fb0dee29242f789de820f170c2dd40eb8dfa1bdc062c5d90c49023604688a5010a2332046c081010625e2029c6fd0dee169c1b3836510de03140758993020e004408890172002014c013800d00e214f407f83c900bd014e06286f70dfa0444800810700221be454a886f00a6003429e84bb011a29ea029c6f70df61bf454980eb132606040889017129a063408380310dda13e413686690b4616541b08355004a0b0c27480528223041c0c080c506ce1bdc37e85a70b2a0d941aa8111000e008c012802701fe2c7c2c0818511ca271405880af14e2284412e845305f614d40b141118dee1bf40758993020e00440c086f9152a21bc0068fad029e291454586a90d823022083c181018a041c0908af2820f041c06286f70dfa03ac4c986f9152a21bc37d901702220c4433184bb0a7a07040d3800c86231bdc37e80eb132604547fc41a78dee1bf44a685a706ca0d9c062810311ca1cd44fa8f9700661182088c6fb0df2044408986628243041c37b86fd0b4e0d941b380c5020623940c0859d01d6264c43785a31596039c58f80711fbe253401a8a610242000400f842707aa11141fc814b01b5048637b86fd00e221bc3a1800c820f1bdc37e85a706ca0d9c062810311ca06042d1836120022b2c08389f500661922083c0c50dee1bf4800818115e61be454a812114c2041c0e041818dee1bf407589930df22a5437d8a930c96193439b41078dee1bf42d3836506ce031408188e501d6264c4378acb006a039c4a68b1f020e04fe0388f0482431bdc37e85a706ca0d9c062810311ca1cfc80086f9152a21bc37d8a930b46060450d864d15962bcc0738b1f00e20704015800d003e0f72075c0c50df21bdc37e8a950df62a4c2d3836706ca0d841ad835509ea040c7c588e5129a03ac0d38081154a00cc4fa900115e6193450d81810c2d03ae37b86fb0dfa2a4c1b2835506b60d8427a8f8b129a0b3c27c85a706ce031408188e5094e1be454a83130a9203ac3258a7b1f46298401a813e81d703ac2d380c5094e1674213801f0dee1bf41b2835506b60d8427a8f8b129a0d9c08188e502ca2b2c5798035006601fc53089f5140a3e8c0c0812081d7169c06284a70b3a109c2df86f70df61bf4549836506aa0d6c1b0831109ea3e2c4a682cf09f20d9c08188e50df22a54189854903161bb42d185950c8606f436688270e121f4440a868f0cd2139454184cb099a2bb456480eb0b1913d637c86f70dfa2a5418985490df62a4c0188519129a13e427a455d80463eda09fc18b027d146637c86f70dfa2a54189854903161bb43a344f583160b3c09fc13f1ffe05a2253c6f70df61bf454984f5094e01e40b2886f00220034353811889eb129c37e86f70a322a2c29a807906221be454a83130a92062c37685a30b3a157425e864309e9157637e86f710de168c2ca836706aa00540068023004e061427189c5150604ac4a6870509761602253c6fd0dee129c2ae8a7a894f1bdc37d86fd15260d941aa835b06c23e2c4a682cf09f2169c1b380c50206239437c8a95062615240c585a30c961bfc0b487090e921cf4385813f0f8600d42538a6106e60f722aec6f70dfa0d941aa835b06c20c447c5894d0b4e0d9c062810311ca1464545853500f221bc2ae800d0ad21c3c019874c8e1f1bdc37e85a706ca0d9c062810311ca168c552846101023e840d345698dee1bf41b2835506b60d847c5894d0b4e0d9c062810311ca168c2ca8a611f2e00d439a8ac909c615a455f455d8dee1bf41b2835506b60d841888f8b129a169c1b380c50206239428c8a8b0a6a15745308035020a2b222aec5a70b460e1c1ee451980f21bdc37e886f0b4616541b383550a32157c2b0855d14e22714541818501aa1114274800d0442004438f45198a1e0f7c37c86f70dfa2a541898549031605a43a2874b0e261c3c3e4882d0a3211ec03c86f90dee1bf454a83130a9221bc37d8a930dda168c2ce86cd07ee190c3258411097a29ea3a3c70509e91cfe37e86f90c2d0c4637c86f70dfa2a54189854903160c44384874702d11cce039800c8e1b01d400646ff8dee1bf441386f9152a0c4c2a486fb15261bb432586cc86231bdc37e818b0df62a4c39e8311129a13e4167813a86231bdc37e831114361c141548b4688c708140064053950619bc02943118df21bdc37e8a950df62a4c3269005168d088637d86f71d950866160868282d706340b541bd8df61be4793413d90321cfa062c0c50dfa1bdc43780ef80d63fb2062c6f70dfa03bc06286f70df61bf454985a706ce0d9408080450086128a077c6f70dfa239409e81bd00962984231859500460d541b38185138a009401380310dfe25341b2836103d603bc12e8a11015e086457f85d70e19086637e86f7037a00941b2835500462394018813d00962984231836103d603bc12e87c081df066437b86fd0dfe25340c6807d0df22a540fa8221140a0c44135821901de1dd441487328f831bf47d841bd827a1bf41b2836103791e6e37b86248e6b0d941b0802d03e104f637b86fd11ca1bfc4a689f5027a3e5c01985a70b460f6c230c00700021bf437b859506ce0d547c2802b14e22a9c0c280b1138904f637b86fd11ca27d413786ff129a) (ReplayFast.packedGroup 6 0x1e840dc82b7169d1e863b287cd0f4e0e7c20887368eeb176c2eb836106aa0b0c2ec85d70bb61d7c583476d8dfa1bec4e789d10bda272a3afcb1716421bf437d85a30b2a2bfc27482b7099e28ac51485ef0bda0b323a6cf31036d1ab6356874b961a176c2ec85d707e216e47f88ba517720d941aa836106b62de437e86fb0b46165459a84e905860adc2678a29139a17bc51547478d421a7c7a9473d8df61bdc25189f88e3f10a41f6470b9e9606e2356c5db0bae1b0435682370e162fdc5c48bf30bfe18f42e4873d1e5d1c2e35682370bb2175c2ed85c90b6a1bf437c86010e3e1d1c38582010ede1db43e6880d0f621f8430883fb07d6145c7e385b90b4616545ff84e9093106f66028bff037a2f323a3c6ad046e18042eb85db0b6a1bf437c850f0e163d5c100471f8c02175c2ed85c906ca0d841ad83551732302c39c82e304021dac3b6881f101a1d7c3f081b51dde075438f8c088e8b1f9c2d946ad8bb21b042eb85db0b921bf437b862b08521ab45fb8bf317b617fc31e87450e8e3baa3a4c7df0b651d1e2dc84bf098e12645f7474597ee2fcc31e85ff17121724287870b0e7a16cc31e87df0fc2207c40687a10ebe20841d081b70ce21aca39ec3f10b722d9c0ec8fef15851c2e1b0835505c61c3a356c6fd0dee18ac21485d90bae180438586ad0e791d0e54889f30be6297a39fc3f10b72169c2d183d31e7e0f6a39ec5b50dfa1be4308861307f6084c38446ad8c021ab4354c6af0d5200d239cc36106aa1c3a356c3ed0f5e20343f086010b9216d437e86f90c22184c1fd82130e1216cc352c6ad0d4a00d2385c5c90b6a1bf437c870b15020fa2385cbeb0f5a1ebc40f880d0f421f841ce870b0e6f0eec5ea473587f60faa38fcf1916e11c4e2dc85b500360e3a387c2c305211c2e6058beb1dde0e8460484c7037a300a384c6011ef91bfe1dd837a87e31bfc1f8470591a2237405a88ae8dff01cc2d3807b0b6a1bf437c86f70b2a1764229862b040a184a1f8c6fd0b6a1be430883f1082201c436046ed8b663ba41ce46c18b4e165436043f18b4e16541f8806f00d21b0634785d908a50fc62da86fd0df2169c2ce83f1084e18421f8c0750d1e16d437e86f907e21842353c9bb11b11a3e37e86f706ca0d54315862500cf176c12e406580ce0004032466384fe03fa2c4c141023916061b88163093215e40c243d988f20a1c08043d787ae16841ec456988ce24d22b2c46f0a9a16aa2a4c1950309146623b80fe84cf099c31844d386d20a6411a44098b7e0e3a1c8c5bf072503ae1ba845d0811012e1b884b5092d00d601a83910046012c03986f90dee21cc188404b809600d437c86f70b4e168c075802300561622075c0eb002e15a21c8c04b202903ae07580110b3a169c0258391084e00d403a80eb00461be437b887300190e4637c86fd06ca0d6c1c840eb8df21bf41b2835b01d60e4639f82350627170430840eb8b4e012c01a859d084e0c4c22280ea86271bdc37c85a70b010b362ea8767036d012e37c86f70df62a5c43980530b4e168c02582cd0bda17bc53389fb1fa60f6a166c071006905ae2df839080971be437b86fb152e014c0259012825b0944108404b87921bdc37c80350056012c01088731f6d012e37c86f70df62a5c029836506c207cc18940358df21bdc37d8a9700a60d941b082cd006a012c2f685ef14ce27ec1e481f2809704b416690050df21bdc37d8a9702d619240254461a00e0df20b5c12d1622401458f86f90dee168c2ce85191639051600b806d001904b62308035059a1be437b86fb152e014c1b3859506ca0d841aa85ef13f607cc02c805b11d225440c289c9015e02c45098a751d8e0e8c0964099846a3f72025cb1f0d1a2c8201ac16b0dee1be42d3836506ce026408088e9031e00741668395009621cc2d1859506c20d540a2818512a2272401a803314ce27ec26983a314ea15240588aff025228cc0dd82a504ba0034104828e89a71be437b86fb152e13e41679005150e04ac2b28b4702761cec41887c50d1a134a0b5c0990df21bdc1b385a306c205140b589508a3312f424e8a7e82d7014c37b86f90b4e0d941b38099020223a4139813502d5026637c86f70df62a5c02984610cc6118404c851900621be437b86fb152e014c37688e9031e17bc4fd805b1faa2542342c5c11e65198e02c83128c93177477b44618dee1be4230458987aa033c5334585882601bc05142cd8df21bdc2d382cd0b031bec54b80530b4617b41ed8a668ad31be437b88731f790b3637b86f900a61bec54b85ed14ce17bc4fd805911d2016c28c803102d7014c23286f90dee1bec54b895109f20b3c0c686ed0fed026601886f90dee1bec54b805306ce169c1b285890b0a119422f88e914de03fc02c80570136026403e89fb12a2281c4cb82cd061e05aa28cc0530df21bdc138827313f60164474404b8df21bdc37d8a9700a6404c2d385a30a320e9402583da8a931bdc37e862a8a331be437b8a750096146447483670b4616541b08355028a06144a889c901622a9c0198a4d13f514f63fe87d90e7114661b385a706ca3c7a27ac27308ca03b2025c6f90dee1bec54b805300960c4a253c49102b9118653380530df21bdc37d85ed152d0c4e2f789fa825b28cc342812c86230044006426d821a00320dec5c3037904b637c86f72022))) (q (q (ReplayFast.packedGroup 6 0xac41484a4186fe120c1f54a3d847a07f251ac3bf073d28ce1ee859309c928b63468656945710bc78083e894530bb41474a1f854e06ba178c2f1143d28862148a16943f0be41b442ad855a06ba50ec6e30c49286e17181fe942b176c12581df03911086210839294270cf40c24a1181ce0222507c2930cc92836154881e9413131c2658d82940f1b64316490d921a0ec2502c1dd033d27ee1588fc893f3096c0e449f5846e24d24f9c1cd039608dc0e781fd13df3cd40cf46d18da21b0a4f2c2370c5e18a24efcf1307d127562e487ab0f663c944e8c707033e07f40e782370391273e035801b139b0dac006410786d6041a4e5c68d106b1d2440486768faf1f5c41a49c9820a36624e3c2b10ced243621483e8903f0bfc147481d87d20edc1fd838e90331eec1bf480d80d605b40b048018792009c02f47f783fe0b8c3fb471f8c5a143c38f47fb9dba3b840ff87e705c61fea3ffc2d105851fee149828e8fef0a3c3f9c29303451fae21783a08fc705b400b811e89a70c7426941678316059a3ecc5cf11cd1f362e887f682d70dac0b547cb80e228223c8cfa912191ab61b386ac87f301e41fc46f18baa1f8a133c6f504cd1626008858881d71504075419d8de60672377c2d91f1105a60c581688db71bbc36d40ed831e03b209cc18d027104ee0c6813a8d9b1bc436646cb8de21b2a318c6f50c611e163c887848f0f1f643e5474f8fb21d3a392c7870e491c763c3871c8e471f34391471b8f9a1c6a3dcc7fb0f711ede3fd87b68ef31fec3bc47c790321f1a3e1c8190f851fa63f988008e43203439047e5903e1faa38bc81f0e2d1f5640e87fe8fa720743f445b38fca16ca2c6c7d50b191f463e9858c8f1b1f442c6434d8f1a0d323c5c78b06991e6e37e83f10f3505fe0c4817e8a9315e42a445698ade15a24e2c5d50371198e0cb86628a33065c28c458580361612204c36b08110e461b5839089eb063c27a499786d6408a3e0c3f10f81265600c8f64855700741554103832e040a07ec19701f904060cb8100871f0dac1c740ff832e03fa1fac36f07e906160c88184871b0dac1c6439386d60e4a24ac3710929124e1b88492932718041f5438b86d60e2a1d9c36d07650ebe1b683ae87630db41d8449786e2125a1f9c36f07e50fde1b783f68d2f1bec34b46958df61a52349c6fb0d251a4637d86908dd71bdc37546d78df21b5a438c06d10e10f660cb83d892f301ec7b8495186ce2e924a7c5db1d99253636386c2926b18bc3c7c4290c511c461a6858d0e221e3a3c4c789069923a62ec844f00560ed2473c1d5036d23962fe85d1098e145c78148db89360df246cc2fb051d20c614481168eef20c43bb48d18df21bdc35e48cd873a21ce77387528ea31d440cf47dd8fba16ca096c073025921be78583ed0a1e21bc24cc371093121c6114820e90df12fc775486b9dfe0fb2416c3bb10573f8c1ce482987760df2413cfe106f5208e2f889d48e7301cc0714581801e3ef21b3c3f10dee1bf431382570b4e18942ca84530e7201ec1b383550a6a0bec2c0468f8df21bdc34747398e7220861f886fb0dee168c2ca8eda903712741be476187760dda39cc3f105f63b3439c473f87e21bec37b86830d020ac425f870a8e6302ec3c387308e5f1d840dc470f8f9a1cba385c5d50e151b0626783a08d5b2e941dd8b9e87e3176438786ad015a0fc42d185950bae1cfc36048178df61be4531869f14b520561b385a706ca040400780fe8e1f176c1aa85d706c21c3a407c68d0ced1ff60ec81b687f314d41fc47f98df21bdc29986bc8e7f13a439f47f7874219dc3d287f58fe6203a3b8c7f310450fc62ec83f08edb009c00643f18bb60fc23a5c02500191a3e29c86bc87e3175c2d1859509c20fc45f3876d0d5a2e545dc823d06ca0d54056825d0b921a3c214874b0dfa1bec5068a0f074217bc7a2476d86c20d54387c2c30cdb0bec14843f187e20d841aa82c3051a0a9435680ad0d8216d437e86f90c2616d437e86f906ca0d6c11a84190c210fc634283f10cda0bec107466d86c20d5433682030e1d19b61b083550586168c2ca84e10d5a02b437e86f70b4e18ac22987f506ca0d840f5876d0fee1bec251866d0ce21dc23fbc6fb0fee128a3fac5a70b461fd41e947f78cda19c452c47f58b6a3cea356c5db0d591f9e0d187518b663f3c3a846ad8bb21ab23efc6fb0dee014c54785ef13dd1d7e37e86f900a62a243508a3c8d5b1ab43ef875e8fc73d0c0dc47e19d9e1e523efc3f104ae1f3e17d82108f931e4c1bf475f8bae1d7a3e2c6b31dbe20823afcb0706c20d54161875e8f631d2c3e28be68e971ec43a547718ee227aa3e2cbe309962cf23d8c4c7099e2d0a3d7c6f70df21e9a356c6f70df21ab43d3c2ff0d7d1dd625186fd0df61d0c35089d5148217cc51a47438dfa1bec37c87428e972ffc2648b4a8e7b3b941d044a38df61bdc02984a30e7a17c4532473f8b7214d424c46ad8e96176c2ec85d70d5a0fc42dc86fd0dee1dd4225862b07f208dc29a873905c61cfc5c8810516591e863f185b28e7f168c2ca84e10e7e16e41f88ff10f422f9c3d382b716791e862dc83f107ea17243d087a70bfe1bf437d87af056e2d0c2638eed036a1dc452b85ef14b11ebe5a5810517fd1e9e1b0835505861db637e86fb0eda28b450f85ef14411e866058c03098e) (ReplayFast.packedGroup 6 0x1bf437c81fd0402084c35487350c2d00d61b382710f8208dc5f98be7177217f42e6856b1dd21a9401a8f528ad70fc437e86f70ad513861b3827107e21bf437b863909c22fcc5f38bb90bfa1734774856b88521892270c68d0df621a41b382710f820fc42d385950f363c242299015013109c637d86f90dee169c2d18f3b0e7e2e4c1b383d317ca09c434c8ae3178617fc5dc868d14c61a7453242719e761cfc5c9868f17ca19c4351879b08522d742d185a707a61f0411b86fd0df61bdc27087f918161a342258a5d14ca2c9c1ce879f0f461f4c39585fb017602e413883310ad6119436d8fa90c6113863388be51726168c2d38f3b07a61cfc321859d0b2a12f42708a250f622942512c59517ca168c5c984e11e761cfc34786710b4e0f4c37d849d14b11a8e2d185a707a6190c37d859d17d62f9c3fc868d097a2d8c5f1467197ca1f045c98367170a1a3c39f86431e761bf437d86f70b4616742ca80cf0d461fe425e84e117fe2f8c5f3849d0d1a29e453e8a770be219c44f48a2503c63b1a5ffc3bb0d1d2f963e08b9306ce08845c24bc38d5a17fc3514b8587e21bf437b836506aa0974225862496c7127452a4a5997fe1a343d88a5895c72e4c5718b5d8b96173c2e68be704422e12571c73f0c723cec5c987c1046e1bf437c8ae30b82184430983fb04263e5a571c73f0c721a3c79d8b930f8208dc37e86f916ba185c1fd841917861f7477c837b15c62d8c10a8f9697871ab47e84b5d8e7e18e434c8f3b17260d9c32187c106ca0d6c11a8fa108522d744a886ad1f9d2d761098adf846e3b5a347cf3b17260d9c39f87c1046e1bf437c836506b62f0c5cf85cd17ca2b7c30b8213046a01bc1fb8b5d0d1e2f5431c8ed6a02b035c0774b5d86ce2e7c2ff853917a92b7e5f28f3b16ba2e4c1b38b9f0e7e1f0411b83fb08322b7c10a90150d1e2f5280ac367173e2f0c2e686390bfe3e5a339c68d0ce52f961b783f11e112e4e1f886fd0dee110c312473f8f36110c3cd84291e76405480c8bcb06ce2f945db83bb0b9a17fc3e082370dda18f410c8c050e7e2e4a810cee507394076109819e84330fc437d86f70c7a08646025015a02a40662de836f202f0fc42dd50158d1e3022809c3fb06f540463e086fd0df21bdc30b82030d7d203e31b880ea01b18ec24e848ea017009c1d95007804e0c42802c22900da0832800cc090c6e18ec6058649180527be4f781fe9fdf067c3ac8fef0ea93ffe0fe82131f613f7e2d385a31fbe02627fbc49b1fe71e4c1be4dad9b5a17ea5a7cc03020a2d3a774c5b31e1e1d1438386fd0df2285c1f683fb0d523ba430b4ff18cea1fd43d04fef9e1e3b841f686a903fd3fa603b86dc9fbf004c1ee4fdd8b963c0a7edc601142d3f5e4e9819e9fab1d243f285fa9fa73d3c1f44fcf977e2edc31c86ec9f8f1c743d44fbd842607f27d8c3fb0c2d3ea67fe883297b7078c7ce473782b20032355cbdb07762f1a351c73717d500d635186ab0069026637e86f90b4e16741b2835b01312d8e1b2836106b60d547ca83bb16c52b8e1b2836106b60d5457183bb1f4d3e8e1dd90089f4301bc20c83f49f3b00940e44f9786ce3b742d98ee111aa07f45cf86ad06f51d4610a87509e7716fc79d4f898776209a7becfe10739209e413839c9e1317042dd4af38b9a1bb2558c1dd03aa2ac2565c199039e3c240ee8b9315961e6c1f8802d039208dc579844317e12bce21486fd0df20fec30b82130dee3df4579894f001e2edc30081fd0ede3c3c1f6850f0d7a302428b8f1917f13df61fd8401179616fc7da4f6585ae1a527abc007000603fc07e828300c53d2e01681cc9e8b140c27d83ac9e871a342fb4f35898e0e82392c7250f652d9e24d8b669e670a941474787897e1e0e24d84948a370b9428d87870f053c9e24d84929e3f14dc24c4f1986e23ef2789c3711f6d3c2e18e827506d13c162ec83b09e071a342fd4f018a1e264a77fc49d0cb1195634686549df7084c76b4ef7853e28a2777cd91093a366240ecedd0b663cf4772881c9ddb1fd43b14eeb8c5e17e2774c21303fd3b7e2ed85ba9db7131c1cf4ecd86d616ea50dc21314353b2e153828c9b5b0edc25f83b295072a0c3d94bef805a00ac69e4ba585620a32055c4cf1b01029e0558003014d2e4624b849509aa14a2349c2d70d252dc61f68b678a1e125a5a5c3b7039e402240ec42f10391c0e3818754903b20741ce44c1856e361a1dcc5d3077213041cf4b4787f6264a5a1c4cf1b0d2cf676e85b31e7a23541f58b358a1e125c24d837e940f08dc5034b2d8a6e125a590c4af092d24361db890c963f07fc171828e95ff12fc57f45298a3e14a42d54b1d89fa125258bc01b071d2c467928a7e961b38c411e8d56960f12c424a4aff8a1e1262520cedd0b663cf446a8a4095db120c1bf4ac981e6028255fc3b707612aee2d9873d885e1cf2553c72301152a9617f880c953b3b941cf4a97820a343a54ac1051b052a4e36c8678951f041468b4a8b820a36b2544c15d032605d42d54a878e1e1dba542c7250f392a0e38381fc95030f141d84a7f83a6067a53dc1051b2529d634685f494e704146c04a71847a0adc0dc474f85ca05fc3a7878294df08f40dc4a6794d20e7a530c1051af9297e171815a94b700440314a579df60fa2527c1d91e5d293676e823d14933b840fe4a4585c6)) (q (ReplayFast.packedGroup 6 0x253c10c879b08521f0411b875d0f560f9c28788d10b2a2e62086c0350d0a0d941b0894f03d6035c06783b71e4a3be41bf865103422ac450c802700c204340324385806a1a141b28361129e07ac06b83b709461a6c067421980a6033c01a86fd0df617942f385e30bd619244f882190d0a1aa210cc7c11d8e3fea029c219019e1e6c21484630f8208dc27b81f5070a180401a83f10dfa1bec37c86f70b96179c2f185eb00a627c454881bb0e8e1a0c60544f78c021be437b84f68433033c0fa83850c021f043cd842906da08dc1f886f90dee16ec2de821909ee400210cc63904311a6e34d8a2f200116560ea81b489ef1af435f850f05c63d4a110cb9f07862ada06bc3b70df61be43a185f10bda27da067c03506ce08842e085bf019e0264007879b006a0edc13887c10b4e16541b2836108a6033427b80d703d60182110c22109ee1e6a2d1c1e3035513de13885a70b2a13dc229422186ce00d43e082370dfa1be41b2835b06aa09743cd8fb501ae184c21480d107f6084c18986ad06d6108c11a80210019048613886fd0df2169c2ce85bd02421844088c229084d00d613887c107e21bec37b803504420d9c34286490e7e23442d186831d8e04445a748178d0a0d941b0894f03d5168e1108271006a0d9c32487c107e21bf437d86f90dee169c2d1859d0406082430b81210c2616fc3418427097a0a241b3836d06ca0d841ad8355002e047400680271f151fe62f78a528e7f0d9c324859d0b2a28bc29d4221806a1f041f8836506aa0884354825d06e21e6c06b85bb0b7e1cfa3efc1bb0d051a9635286a984420e1441040358df21bdc3d38034870712747f940358d5200d43e082370dfa1be460585cb0f3610a41c18c090b7a0484308821307f61ec45df83138c020c4a3d8c2130f8208dc342894f16ea2e640ea819f0ebf3d640da43838f3610a41c18035181618fc2e586a90f8208dc3468463177e1a144a78b75173207542fd81b50ad73d343f844638f8208dc37e86f90c021d1450b87071ffd0e0e01a87af18060e0c3528c08870700d43d78c0b0b961aa43e082370dfa1be431b8383177e180476e8ee103fa084c30b83fb0ad6285a1c1c0350f5e302c3468c0306e21aa413883f10b7616fc1c184630d470bec438446397aa1bec2d3859d15f6109c525438386ce1f042d385a30d460f7443880270022118c1c146a586e21a9239ac371034d1aa613880350f5e2fda1d2c2b105260a32102c2710b4e16748088427037b0c044384035840a00d42ff85bf074a0dcc0de87c1046e1bf437c8efb0c250e9613887c1046e0fc437e86f90dee172c3128fb517e6184c21483fb04260c4e54183e8806b0814189803482230e9408843138b46169c1e9836d03ea1f047dc8313001a01ac04c43858f820fc437e86f706ca0d5412e844f0c490c4e1388fbb1fbd081601a87c10b4e168c18983670d4621c41c182050d520e1400883dc870b16fc1c28fb48d533e143cd411182221aa43ef438384e21bf437c85a70b3a185c3098383084d1a8e1b3836d04e21f0437e86f90b4e168c2ce82090406185c309838307ba109c270c02714d50e9637e86fb0df20e94354869f1486291c2f789dc874b1be43af83a50bde27b435089d6874b1bec37c8a8d0d4228fa0dec63903790c4e2f2803517720c4c5db863d0b7a3ed41fd86f707e21bf4312842904e22eac2fe8a16862718f41388bab0bfa1f041f886fd0dee169c2ca868d0626189421483a504b6114c1d18271175617f476e87a11e7a1fa41f6850f0d3e145c3298f2717650e96214836506aa097422785b320422542189c68d0f820fc437e86f706ca0d543d085b30e921fd477287e50cea17ec15881cf0c4a10a4189825d089e0e744a843138dee0fc437e862504e21f042d3859504b6072c1d28452806b1a8c270863904e21f0437e86fb0df21bdc18985e5006a2f1c5f98bab0d1a298c53286a10d3a28dc2d9820311aa404c30b40358626179435184e10c7217f401a8b9f179a1a1434687490fca17ec4a78f0d170100d618985e50d4600d41b687c10e6a3ee439fc0ef01311cd62fe84e10c721bec37c86f70e6a1a345318a650d420bec51b47358dfa1be42d988d506f60fec200861704522bda2f2c5cb0b9e2ee44a78b9486271a8c2708639006a1f041f886fd0df207d42ff8fb9076210a439a8ee90b962f3404c831316da17947f782130c2e0fec4ef45e58dfa1bec2f485e514b90c4e37e86f90b823fd204cc2710dfa1be42d3859d084e0c4c04c4735806a1f047dc86a309c20db413886fb0df21bdc5f9868d14c629943508817146e05640778f4101311a8e01a86718b7e0db480b44e1806a09c439f8bf1180a17f431e85cb09c21a8c5db87451dba1f743ad8f3d1df219c43d88bcb0b7e1cd47da47b18dfa1be41bd83fb15961a3e80e86168ce309c45f887c10dfa1be428786710a2e080c5fc86170c260fec2df84970d1e2f2a39fc03506da1a961f881a68ce31aa437c86f70ce11a8e5b58685176d19c651d869f147100d601a85bf06d6405a0dec63d0c8206f2270c5ff0b661d1478787070ce100d6138836709c200d431e85cb0d462eac5cf8bb70bfa16f437d86f91fee197a351c5ff04e21f0411b87dd0b661d1477c8f0f0e0e19c45e38bf11f7a1bf437c86171ff20fec347c49b06ed19c62ff87c1046e) (q (ReplayFast.packedGroup 6 0x9be0ca89430766133c57041db832e065444081b317aa24e40c8890917e224cc0dd892104de0194550835f06b20d8c1a9801d15a6076c0b3c01d1532000c0c8819306b20d8c0b3815b05f60c2c1878289046a27fa5eac1b3000216942cb8197032206541588acf17d6073c03281cb1542177c2f08af509d22b842678bd50066250a5f5c01d17d600445504beb803e2b741a9836306be0d645698acf17d62fde38b8125007d2fae0c981950ea61e545fb41e98936046a0d9c01f15ba0d7c0cb819106b20d8c1a9819515aa07a40328aa1003a2b4c0e988b7133624845f88bf917d606ca5fcc193032a1d943ae88d51e4a2fde1be81a109360a4c08d4bf18002000c0cb819117e12fce0c9815c97e308dc05780d9159907a61af8363003a00440f44beb82522b3a5f3c0af15992af61e183bb15790bb617686be97cb0b540e540cd88da03325dbc2d905a2072a070c3c30d1a0df45db85fa8033006411881ae81bf037c00380e097c70bac1b44bd5916604a44424bcd851a2f2e18a8290978f0b445e1c5c1035913ae031805d09fa11dc2d544e789d6164427343fd87fa0ffc3e84bbf8afe0612389c4130e252ee60e681cb051a0a4419a827705b20a8c1b4422f8a0613ec1d9422b845e08ac1b447bb8f760df25dbc8d50fdd2ece03a844507e92eae2f0802d13e20ed427e83dc93f300a42ed89f8973f112c1fa4b9989fe1a425cac2d706d1033613c80cd01fd2e4e2b886bb0dd52e4619d833304312e262bd8b85867e1baa544c56d15112e06200837a96eb088c2e0861896db08dc1064b6b8bb218a252bc40114ae0dfa5b1c7170f2a0df25aecf230e4d2d3e1e1837a964f126424b84fb09d127c601689f0962f039c01e4af78026078c57b4b118052176c12d81cc95f7154c2d54af783560c740d64af3805a0ed2571c07b07e92b7e341868909fe1a5a565c71d0f392b0e1de837a956f17847a54a7d93ee17ea128c56f0aea1262096c07304a200a42ed8a7d02592ac62998498955b084418b820c848b091414282810392001c1064a9184a60832546c7f50fd92a2627e856494ef17840168a76950f0b5c0d3869685df0bbc1074a838a9a109a53bc1c914ee084253ec1c914ef08341998a6b85a62942532c21114a20832531c33d14bb15e40c24a59867a15f40c247298e5202ea529c33703091dde7728a248ee71ddc3b94a5184fa0c5c1b44a3b805228ea523c197032a00940098a46949706440c982fb02b5291e0f1805c9487065c0c88a3a947f00740c981951efd28ee12880d894732c443ae4a3787f6028a517c01f023128962e8839e8ab3184c30a83210ab21b5a50cc5cd077617e41ce89f79dca1fba4f8c5e1076127b627d89e78aea16aa4eec5d70dbe1a024edc53307ed275e7678ee7073e19bc0db46938cfa1a4a4cec4ff0d29026627d8098929f15dc4a7495180e203724a7c33f0cfe1baa49ec41107e9230649e8081010a230249ec9710106225a2b5c1d90bf615ac0db48d1802e045a45dc50d0d2d21a629984969047094c802482188462c5a40bc06d041a0cd410748158a9a154c24b47df8152028c13f81008f8312bc3d8c11f02320b6c7bb47af80de105c1fa4035806a3c2a3cdc03515111dd601a8b908a5300d429442f1806a0bc22b2c0350ac9134e01a84d28e8f00d47cd46ef806a1bba3a1c0351f5516ae01a85aa86d300d41b4421f843e083239fc75b03411bf61fd86fb88520fd237cc70303451bde1bf86c191aa200a356c49b05261aae49e837c8d5310a41ce46a58a6e057234dc9a511861a1605880af062519c6180820e8c9307640da45ed801e3c622f3c4cf056e0b322f2c99d13ce02c445d45e38baa0e722d3c5d50369168e2e886c08b3b18f42d944f78b9e3cba251c06d0149118e3ee83f19e4a06821c2c401142d0d9e46a837c86cb01ac0b680a886c317341ce435b87762bca1aac0231e2509c603c853507ed09b61008a870175088603d820e843301ec108420580de104c1fa420387f63f4a090c4b30929043601683b281af0dc42dd40cf8026168a04cc49109c9014e3ea87dc806b1bf437c87c104e200d41db805301321ebc5fb80cf0c26080c40b84a301ae1dd43508822819f02641b3803504e2014c2df8bc707862b0c013836d00223f2a04cc27100a61be437b809917ee1afc029827101320bfc5fb409984e2014c01a87c107e21bf437d86f7019e02642e585e70bc617ac2e78bf313e21f7c5c440cf84e2014c31e863917e61a945f8409984e2014c5d585ff0f8208dc37e86f91dba3b8404c8fbd0c2d02661388053175617fc37e86f90b4e167404c80cf084e16fc30940cf84e2014c01a87c1084601ac3558bc706da3ee41e18a6b15850266109827100a62eac56f87c080a7033c01a87c1021a3ee4029836d024202642c08220824319c4067410d819e0db41f88f7b02421a141b28361019e0db401a82710b4e16741ad8355084e01b40868f9507861384556410d82420fec0864121806a1a141b28361129e07ac06b83b7094608643e086fd0df61be430b901104061ec43ba86a10be217b44ed410d82420e1410c879b0852285c2fe846304da04341028bd484db04841028c08821b3be41bf8f25006a1a141b28361129e07ac06b80cf0f36113c1b683b70b4e043432880ff020220540d0806d004e018c1368a1888c7) (ReplayFast.packedGroup 6 0x357c6a3860103aa173c82ac7450f921d6c1fd903d033d128e03690110b6a0dfc1be83fb076e0ecc1d68001004e10f408084a2972b16d47ff837d20aa308a112cd231a5634a42e78a971a5a137c3c182251a4a18042d988d520ad089626f85cf160601b4808900504aa089482b8d3311aa17f42d9422580da3dbc1128b9513b9415e2da8fff06fa308482ac3b72015414e3518d4aa09b3ddc08b504b9a721a8c69e503f8936357c3518d68a03712740828d1c8d47137c24a421b87f21a8c10d8d3f1ad634bc6b885d503aa0eec4a18237200a35343008fb9a09640ba4a1c5d51e5e169c3b28ee511aa301210dc3f90d4641344a1901b0436118624d87e2852b068432785fa8437175481f902f0c0207541dd905320563ee42308295065e086a81fc5d51a9207541dd905308c20df40fc8792a03734ac6968d250c02299c25f8783207d250e351904d00da404480282372036250c829c3bb0b2a41463f0837ca0372c0c80d504f8baa1e5446a8ee71d9e16cc80989c50bfa12fc1588f6f1a65413669d8d3d209234d482186012097126c24a84bf14cd4126582806d2022406a81ec21306c9250e24d894320351a8e351903d093a410482185d5208a411e0ea8ba51f7141160828d18a08734d469d8601206141066918d2b1a4a40fe2ea8601205d40f669f8d4d1ad6175430083bb14ce16cc46a848189020df281dc5fd0c02354281cc4c914cd40de8029035846e1652819cd3b1a8617f4818c5cd205f0eec7f9502d893a348c6958d330baa145c2fe87a10b661ef446a8f0f201a0df41cb83eca05707541dd86aa8f5f0fd43d7840f0b553ca67d084291e51250e0ca819302350bbe1588686844b08941774417882e16aa1fcc3f9128540a65448f7092870a3c03784191fea0fd42b784390a4a05444a185ab002e045c0a187de87f30dcc2da847b07f2041468b816d002e110c08f87af204f3d1425e50259eee3de480bc501075928de2218fa087f30fe480b806f0b6e0e5414682bb057e041468e8afd1a26207c7c280ef02da005c24e901d06d200bc2ff80f9146e1f221fcc5cf07f13e0608b8f81023d0fe680c8d3d051a01bc29a83f91df612642238a6309ae1e6a80cc1051a212c96592901aa02f292c03790112032405a811c2bb0519405e0379011042208841458255044a405a80ec1051a41406e1479019851a0bcc174901785760da2808c21d048e08327a1c5d12021086e130821a93ab16b44ea4a678b9a299a5f1c33317c51e6e035879a93db17144f6456b8b9e15aa4ebc5d113ad29de53b8ab69dff18ec77f46558c6e1952516c5cb1e8519ce31b8a2c84e7172c33940ed84e603b27fdc5d11ff52f1e1698bc68b2b173c2ca480f8b96203a76dc5d11db507be2e1801f09763e7a0f6c1ef06ba07b21b2c01706c904b60968b10813315b404c4a4380e6290a51dc0731475405630083e88f9f01dc3e750138baa0e7a1fcc37107f11976282865c928f01d44a34af38bc22bca00cc5c1003115fe1a2857e977f0d145df410d8bc20432525c077149522ee17088ba8d2713fc34948218b7e20825c9c339172540461dd900193ae17ea7ffc3c306f93ee61dd8f8b0eca3b3c77288d50e920e741f1837690c70db4431453d976e0a32232c541080d03b623280ed0a7a3ee27fdc4cf073d1dce2a786d6848309d412e421b84821dcc10d4ff984ee0cec0dd825c881716d4205838f08d20fd27fbc4651f713fd603783f692eb065c0c988c9010225d27f7c6df0d893f7e0c8819302bd3cee0398f3a9f9f175c0d34fbd89be12627ddc44b1ee1019e1b1835300cd3ee613986309f6b0dbc76f4fab80de10641fb4fa98962125a7d1c77f05c93e6e28b8f209f2f07547d147c7885e08f4189478b846e0362268c7d10f8e1342364c6c90f153e561608fc89f1717540db46d18a9a1b427c2c2eb051d3dfe174828e9ebf08540cf4f538b7215724adc18b031e0624445805712b5299e1dd8a668cbb0b7432e86969e9709fc0814f4188220fda79dc25704213c9e7df8a891e093c4e2e883a09e230ecc23483b49e1b16c437c4f0b864a09d411a4efb87ee119c7b84ef3853e0a3a774c7e50ea53b5e1b88f089d8f0f248054c0b85f63cca2bfc57f0dd5302629a84988843006c2104a6b851e0b4414849ed866606bc535901a902b119c40a849913da125a602c5ad06f60f8c1ce4c0385ee2ffe15f829097f3003c7794bf18056036a5f5c6df1f852f56153901a97470d7c0cb8363032a0edc1dd83c315c22a844f8802700ca017c00981ea95a7176c12986289533065c0ca800f0386017a3ddc49d0f7640324ffc19703223d7a490c9210256266a4a3c197032200ac22280da928714d458d41c3804e16940cb85a9032a0f4c0e180648ebf074c3af8a7e92733d640cf4881877a09be0e9900884cb005c0514137877a04da11fcba3077a2ad20edc9930c023c420e1c35f06c607cc01281ea826f005c09b41b3832e06444568195024622020b3c213034504de0cb819104de22b40c9895b03662f544d881c303b6266c0dd89ab0002000c06c8acd04ca00445508acf026e059c0ad82fb047e2b62137c1c302462b3a0edc197032a073c01980651541070e0c9819511e606cc5ea81951272065c440819112122fc449981c3000216942cb8acf05822bd413784e913e2076c3118331128d))))) (q (q (q (ReplayFast.packedGroup 6 0xa4c7d0909508520e6c1d0879f1e4a3caa1cdcfa1085210640378293160a350c1dd801707361e7c7738f250e92068c2ff82131a6a02a440b9011063e1eba311c06f160634a46998a670bfe349411488712022205c46641d78436101c14981d71a5234e46b186231abe42540ea86ab14da06841e183fb0eae3c9461487e90fba003c33986570bfa18046b2868b1ace351c547806d045221c480882d10e8602a2311cb151a720a4c03783f91ace42540ea81a10eae3c943f487dd0ce6195c2ff8d650d16351c114862283af086c14989432056348c6978d2b0baa075c1dd902f0c0234948028237209e0df24a1cfa1212a2e4a466c3150f5f0a6c1b4462380de16d4106822105121a1c341857709ae188c3d7440784360a4c2039049209a425446684291f42250c24e8d3d1ad207541dd81a10ea61d647928ee711aa30143ee49439a7e35ac4a181d508c52336819849d119a34f2819cd3f119b07541dd88cd0341091e1238368951f16d4836440784360a4c54784071a5234e482c81d5200a068411b9060880f2a3c2038293205740ac82181bd2065101e69784071a592a3e1498fa10852424c5478d3d20563582547d095105a2a3a84ac5cd0b9e34e2849cfa10852348c69490918baa20b2847c3fb14d9118619d80348437118410d417782ee02a2846c41904e10e661cc83e8a11712746a6504d9ac612746b0441786660da2207c40f082d3bee1998efa944316d45104efb866a2ada19bc6b9066d288626a822f09290cde18d86d68437288410d8337092a12ac14682b9002e05b42f6904c8a93077407043378fc6124400b806b02da05840ae8117066e15224f3cf711df6279a844c3350399421e2da86250c061af2842c5b50c6a092c31445ed804a17b2841c3410309420621e863316d541fe0ca8193022d41f623383b0a017135c80585aaa0f7094c556425184a2114a83cc6eb0c4941de119822d06d1288610d9071144141d668c86011a2541c601685b701dd3ca630f86168bd306842f486569443086c51090711ac23ca46b4907387760df446a85b30c02208c6a54f299e523582838ca21043616dc83990751abe41c42d988d51ffe30a401280eea0eb41cc834c1051a320eec1be88d520d216ca839cf29151d41c630088231a8d41be7928ef90faa06841be85f30cad288610d8a211ac2174482b8d729443288410d506d8dbe1a0a510ca8f0ba2415c510506b84a6072282dc60110463492793c4431ee23c9c1fa505785820a3282ac3cb07614126697849d1a5941066b690531a3140661de837c938f2a3c6b048e7a03234f240ac54b0aa60fda10dc46104351ed615b85d320911a3e0ea90528437410440a87b50436415c82a89c70d1e35ac68e85d3056e239c3a285fd0c0235e45b68d4c8d1f086c3da9041102a415c82a89c70d1e346482d85fd0c0234845b68d128d1f174c15b88e70f3a1fc4402837f07f6075434681b7145a194c3ae862f0d8e3c9434749c79a7634fc2e589c70bfa18046a18b6d1a69271e34687a10b661fd446a8b95097e271c14650559ada35042e781d520aa17f43008d7b16da353a834c5fd0c0241a2781c5d303aa3c0a834cd13037a3482831c60107d9417e6bd81bd1a9d415e69c8d5f1aca415c68b505d8c5e185a82bc5d3056e41242fe86011ace2db46a350538ba60adc0db8eed101d412e26a8494a083205482050498e8a239e7a688e6a083410451b8b1500de14d4112c22507ed411e29a8496a083410451b8d60a083041451b8d16902b1ed410d84611029250e3008d4d200a08dc0ea83bb128540fe1dd9012a07b1c743f8500b80de10e420783f4902b205481e900b03aa0eec1be87950fca3d0a81ec5d51e5140b61be8fe11db5402e2ea90471ad93ca67d08b93885220b25b6c2fd051d2c961098b6c9443041468f48159a8234fc2e883bb0d1a0df43ca8809051a0ac433b84cf1a211ed610d8d231a6234bc3da84611a5234bc3468a371a5620542fe86011a66276e0de8d24902b174c3d085b30fea235482b84bf0cee0adc68747b5872a075c24d849d102a34b20ebcd310d1a0eec69185d303ae34ac2038d2d06fa34c42da879511aa3b9c3f285b3144a0e742fa8601097e10a43178d250c4a21c45c98498880f41040de902c83af0eec1ef8f290f3e3be43e987d506ee17ec2fa865303ae117c31885450f6a101a40ac783002e047424b85010ada13a21fcc53313b6089640a8f7084370fe410d822520be402c24d903f207a2c9483181d50b9e4174824849b0b6a414c30087450e921d6c3f281a10c9e17ec1db837514420eb2592c06d202221c480282371649412624a8d70a07b126c825500ba0be16dc2da903d2092418c805905d20b617f43008d511a963dbc4ee9067950e141424a505d8b9e075426f905d1a9541962a585aaa01735246b481d50b9e137c80587950f3a2354767875b0b6616540fc819ea01716d41be8fff076e402c61550639abe351c300905b83aa173c82d504990e240141148237209208dc0369011164b07542e78f2f05fa17f459250618ea63b3c2ca50499abe35a426f84a30fc2165281ed05f0b6a34ec69c8d3d09be2e543cb879d1e7a1d6c8248d350c02126428783ed132610a41fd83b5004e308c81e8a04a0bf236480c9045020a07542e78d1320bb180482dc28d0e8a0ac47a681b6a0b3) (ReplayFast.packedGroup 6 0x3ffa869c4431e092c5e1e181dd162d434600e80111891433e0ea8fd6a19b16f46f050cb88863efa864c42907e5431e70686011bdd401e1b69006a053004c0d6444580ea111401590288a870dbc2a150c58d9e1862592cb250dfb3b9446a86fc9fc70eec7f1903a8eff1dfc17350c38776075416650c189f61a1a85fc3bb06ce2c9285ec7650b292c963ac8765164942ee85d8ea50c0239aa85dc5ff0bfa398a85ccda10bfe370285bcf4d16494206265905280b3113c474825b00b20ec427e908107b942d623b83dca16718042fe8daaa163180472150af8452106430a50ad8d9e199a220ce0b0bfa385a21bc4371cda17f473c44378bfe180475b43f7886e11042d584150a4a0fda855c401042a076a4a6c293129a1992854c5ff1b91429e7b28664a137426c320863f1cfd429684f863f1ba9428e1db8f04a0530ec481483b48d631b1c3584a0f8d16283a57bca4715ed29de1298a76a053251c222902917652f6e75b863d1d692bde57b8bdb03c6033c0e581ad04ea0cec5db8368a143199c32f82dd1339427e6e6863d1b9d427670a863d1c2d426e73b863d1cf14266345849b0cc9425e1ec8686883b0edc46d439b883a0e6a849c5bd1a05422e3ac890d91aa3c3c486837aa0e716f473a50718a720fda836c6df210e1af4226843d0da616aa592c1d5164941a62e78d3aa0c303c40514c31889e096c4fc80591862254202cc44f04b627e44a880590761417e26c83cd0765417612e8628a0b70cec12e50599ee241641fa473982ae1ce282cc3ef13e22a24579504f85ae1a5a435c42f10d61faa826c5bf1bf141262df85c11bed410e3db858c9b6716f46d945f78dea1bcc2fb50418b8216f4706503b8b9a0eec2a450378f8612927d2c5cd1f4940ce0458f1d8e461d62354c6a91e3940be2e085bf197940ae2de85bf1bf5406e2de85c11c252a16542808aa02316f42df8e92a01307547af493983aa24e42ca4fa59f4a1f727d9c5bf195535362e68d4c9f4b3be437f4f7d8a723dc2561c3bd15851bee1fd86fb073935361dd87a90f3a1bf61ce86fd0dfd278e21489e2929b1a2c2fd4659929a1962592c19f164a1652618c283184530be14981a0985307547c54ac39efa2b0a611c1c9039a0b4c0f9429583ba0a525cac3bd07392e4e0ee90089697017c5a5805c946b173451a4b15877a20aa51bc27906d1278e11b8f1c8eaf13241d04691885220aa32ac5cb0b9e381c6ed85e985822c422a4c4c9073d138615c81cc884b094c0e643a98b1e166427141d786d23e942d284e2828b075c8388144873710942d5421b876e10a44f841bd876e12fc086414583ae086c149839b146e06f424d8495092e12fc26f84d50a1e1a440a284a3075207540d087531e4a3b3c3ee84e10bfa180482f903720ea414c6a644e1a08235aa1d4c4a31a7e34ec6a0868d002e0ea40368d350c021f743f38f210fa61f5410983fb06ea19542fa86c720b90ea62db84e1001a07b461183a903ba0f0c4f144a38b9e172c6a041458b6e348c6978b931a5634c46879053056e07644078c210fea009c3d081450c0234920dec21b03ae0e6c51b82930a9217a40de84a3001e009c78c44a383aa1aac0d090330eb21d5c79288d50fd21f7430083c3185e309433982290946137c61841bd8bd20a4c69f8a37037917a614985cf1a7e172c6a084df172a1e743cc875b0fd217a22a4c21b0736075c14985b51a4634bc5818b93146e34ac80d8c21004e1384510806d07b2349430087dd0faa19cc69884df0d02125424c83b51e22152c7d9439b8436075c1498a37185240ac824839b0a9207540d087531e4a1c5c3f287dd0c022c54036908b1a952c562708b1507864042815c21b03ae30a451b8293205640bc035829309c207543558a6d03421d6479288d50f7e1f74819860107ca0f0c6168c25091e08a425f84a2a0670f0c615502f9a7e06f669d906f0fba17f43008d43037a34d2815c1d71852348c80d8c2100d6138280dc1d907863ffc3ca87170fca404601e900b81da17e2614c5cf11cd2e4e2e78d22962b30b424e8c2e89c316dc27045499ad612746b4439b9a7e127469e41d78436075c1cd85490936125403580170b6e00340128943160b05b408c43d985ba1a5a052c61707b20292547c1dd0341250e16d882d8a023dda2a4c06b052616dc2a48d29002e00340128c2910470f0c4a14549905a0a4c2db85cd1046005c0068025151e40bc4e38f950a9218041dd8943184915266b58c2b0a9235b2547cd2b1842416c4edc7931ffd271e81d8d6f0bfe35224a1c1dd0d5523360c98197014120b6846839a8f5f0b04343439b85260e6c24d9049209a406c1dd80170b6e03bc0b68025023230b409a862383ba068401f871b0eb10e6e4e3839b0c4635a42e690728c47173483444078582071a1cdc9c71f4210a42e6882c83af086c149840703ae0e6c3118d291a72357c84a81d503421d4c7928ecf0fba180481b8d468c47188c1cd849b092a12fc14987af03aa0eec0d088732025205e20e80a28f5f126c24a84bf1a561ebc533860113b51ebe69585331a65188e1cd849b092a12fc5968d3b1a8614ce2fe8a668737126c24a84970ada12fc149851d0a66188c1cd8d391ace1ebc0ea81a10ea63c9476787dd0b2a17fc11b90051a8d1ebe58a85d3201635921cdc49b092a12fc24b85330c46)) (q (ReplayFast.packedGroup 6 0x9482d890103ee241c20b80430312063448188ff11fa06a4113414f831a042c0c4814d00d6003c420800c829b063c0c4818d021621dc420814d00262f1c0aa88ff04fe1d0c1a5818d0312042c0a68013019207d45e3818f10ee055447f827f030e0c8c1b4833f12321d0c4838915120221040218f8d03c6053c48886af103e3f145cb823d164505560a68013031e06240c6810b10ee210406481f502de010c7d6890702d605520b7c213029a004c0648bc7031e06240c6810b10ee061c0d4831f122a24040fb8289120d05360a6831f1f0905ae02182e71ff105360858189031a0534008818f10ee21040b587431f5a0b4c022816f121105ae064810b031206340fa814d02d623fc008818f10ee21040c3890703ee240448a82d3069705bc48480450a320b9e0a78fc482df06240c688fd031e21dc1db85f100c6244c011890e82d70c8c11a414d831e06240c6810b10ee032413f827905060a1c47f890111fa244c0fb89070022063c0c4818d021621dc4208fad008a17c4484410b819207d4008816d02e205bc084810b02d601041a5877f05ce0a3c0a686a0869700442e0864a82d704240c4818f115605ac45a810b116219442c3834b06921dec366416b831e06240b58109107605bc0b8801105aa2564199814d0e960b0c40f8fcf0dad05ae085810902de05c40b6801105aa03240fa81870312015402b860d03520b9c48a8785029a05ac41247858082004406486a1906e00341b7836b10bd05ae0c4814d00f205ac3c2885f0d41245619d8a3685cf015c02a804102da07d40c482e700e2243c4cc89a30be226a242fc473084d1836008827f0c1a192c11a485d88e6185a3bfc27f04691a8635083750efd053e0a7800c90b30ccc16142e78312004408482e710b20c8c13f809700aa2f0c11a4859831e062441d800c906f084c0c4804d00aa015c0d4838d0f0a20dc42c837510ba003242cc85f001920de42d800c904b26d40fb89aa8f0b2b6c10a8b588eff26e40fb89ae8d4326b40fb89b68c97015408481ac8bdf171c0d542e790b2003216bc74b04b9089e0cd8b01047a2d420aac1f7120103260aa80770191067607f82790c5503260ce833d12ae05541a483470b0606340c3818f0bde21c4108820f04ea089c1b482d305ae052c064887f110e004402e8023177e222435782e70db618263c2883685af0cf40c6818b031e21d4064c0c905ad17be17d815485af198c2c98184833b255c0aa818d031e062443b819d176a06344ab818b031223ac3a182d705a623f40c68189122a063c43b818b11d621042f9890900a201147d6419d833a063c4ab8189031a21dc0c38155031623ac7c7821112ce0b5c16988fd0312063448a85ef0c3a244a0cec18f12ae06240c68877030e05540c588eb1f1e241c48c820f12ce0b5c16882d3122a240c47e819d0c1206240c682d705a2245c32586a12006301a0cec18d0312241c2c38349068e1a648788917033a1dfc41250f1831a0624304c6090bde244a7c7c33b066608424abc15512ae0cec19980770421255e0aa807712ad3bc64a985f112c52ed613f82790419259e108820f04f20c8c1b4495792ae05524acc109051d255e0c382d505f61f3c1478035041d243e23c90f282ab05545974725854e43c2326c32306d209f413f805c82ab05540828bac852f0fac392808682ab00441b88155051e3e1440f82970096126424b8b21176a1a4c36b864d02a63bc4531464d83160624325810b12ae259c32689648c9706340c48f8f120505561b8818d03120a841548289176a286429585370ee62eec0aa8959022a042424a890f122e1a4c325891492b306340c5818911d625644b3810f0d4212544a7896882ab004419e8155001a008c0c24a198512126424b811502be05840388a62905b06340c5818f031223ac026888a8efb12440a8811b08bf0b5441642c985aa3dda14bc0110316063c0c4815902a2055c00681170082222a133c1d50b9e0eec7c48a19073a20ac22f879f0f523c943e98f4d034217ec0db81b506120b24327829704ce1df25dcc4850e91099e7fe826682ef01bc46685ab081e05da36ec1d9077e179a20bc2d1082d19c62dc80091771156631a855888c30b4433884610db90aee15d829b0519440638d88d5007e0df409a90ff893604727acc54b0ae216aa12ac1d303423d642d3424784aa091a127c07b05e6093c10850fd857a07124f3c81513cd43ee03d820ca1f30b042ef86888fff0a443ff828ea1ef139c27284fd076143d60ad833d0521156e2ad86d6a1e70a1c07f50f193da0a3a877c4950002170c54450ed867609ec1b44a1d8bb2113450e4555814611b406387de864b185430883250aaa1b5a4f3c4fb13cd43ae2a584fb0ada16aa544ca891f3d43a620083eaa1cf05b405150e58b9a0e7a544c3931512125a57dcf9f071e13ec57d50cf87763012838c5cf219d051603e814481c3172c07043f780f20fda618c5d918613e262e68f888cab173432a4a718ba629c257bc02515ed09ce31b82728ffb173c3fe505f8bba417a212c5db0849200600a88009efb01e48384a4380f23df2096c12d0052290a871c00f01e2008c03050e186de00ac38650178232142e2859016a1bf0edc1d650dd82da056a783c36d1e0d436e12985db0391016601685e100b143662de8862a1af1b3c35e50d58fc2) (q (ReplayFast.packedGroup 6 0x414574440786de3dca1a5c19117e50d260828b1a8627007418943478bb60dbc78441c3832e06440e14323813a0b5a0d4c36f03510c7e11e85a686270abc83f42d786c60d6451f8234813b08c404e42998b4a165c0c885a90f3509fe01690d2838726ec0e188cf016a22b20e1c19703221a9a04ec091013a070c1fd841904fd070e1b9821307f6165c2d4859f07be109c11882290c1e182c04e809103860a6416b8b5716c20b9c5818453085e0c4c11b85db0c510b9e0cb819100520b9a16bc29900fa065c0c88edf00120a1c16b82e784b6036216bc5a906e616941ea83df0b2e065c0c88453157a216c41e886710ca02c4076423f83fe143c1718fde8387167c2d4837307be109c305860f045208c410983fb0b2e0d4c0e18241047e114c137c36d1ee908fe1b985a50b5218a42ec83d3153209bc11f860105ce07fc1718fdf0a1e264c3d58ef905ad0b9e3b788d505af2af41bd426f96a62d5c58187c716c1070e2cf85a906e60f7c2138091013a08a4118821307f6065c0c881c313fe037c06d8237005609bc5a98b5715562d84594860103fa0ef43b58ee71d9e404c09989c484df064c0ca823f0c0207f43b788d5011f023c1bf41c387f616a42cf837307be109c1188229013a024430782130852113c137823706262d5c0e1823e84df113c21483fb032e064406c8009004609bc5a98b5715562d8430085d5077a3f4a137c42907f60d4c11f870905c63dcc3ff423f86be0d641b18353156a2de411f826e83870dcc10981c284ff0dcc1098b6504fe070e0e18287832e06545a5427f96ca09fc143829986da3e0a143cac117b20ef45c9427f95822d945c383c304dd09de5ce81db1789089e7ff86c10ce506a6011870c833b0a6414641738aea13920b7c1bf051905ae2ef868682ab0eec7f2415388023bf2066c0cd00c9053e1608bcb20ad052e2ef8406828f126424b84fb0aea13a2085c56d092d04260e582770399032e016824b03920a145b540c98c4e113437540c185b60a3205ec5010a0e125204bcec921f2016e27f83d880af0a0c0814055866a0a42026c3210dad011e1b78fea8087004402a8097008e063c021818b009a20e42ae404d8046062c0268057019602f4006836d06e2212c426805b072e213c2bc850109c5016e59c810517b901560c4818b0086025c0238023105a256c0c7888b00aa254c060895f0192016c4b4867b0be62592060c18b031221240c780c111150326021818b0312025c0c7888b00aa254c023895b015a0b542c583470b06016c3348f6d10661ee421a839702d6258202dc5f312ca14347b24047812e010c0c5818f0312042c023888b12b601544878ef0808f025c19e81850022298c2be81090ae62efc02180c903ea062c0c78147008e015402d8ff91072227444d889f112e2244006839702a601e45eb88950c560f840fb88990c16223a0a3c097067a061400885730b262efc085804301920d241a385830316063c0a3814b1072225c452889f009200340a9814f1129052e020805701fe198c425827912e200344bd81f702a6260a0a3ca63067a06142be81090b26042c02180c90316063c0a3888d12de25b407f839704f22c4c0a5896a828f0edc04b833d030a0044531857d021215cc2c9810b008603240c58187031e17c42f98147121e227444d806111460e5c0038025117605845c182a913da07545af41479142214c02080ff0cc6003413c897702a626040fb89868217042c52c810b012e010c0c5818f0312222c424895b00aa254c2f885f312c6259430d850d150d042e04b80430316063c0c4810b028e01040aa895b0216062c0c48043012e063c0a3804102aa258402a895305aa05ae2f989650cfa26720aaca63109e03ba0a3c88b14c62272085c00f012e010c06481f50316063c0c484bf0212042c00380250092011c020888b112e226c050833d072e0904589814b1121042e0858043028d052e11b823d1706176c7ce4147831606244248580821712fc084809705aa010c0c58187031e0cf40c28bbf0ae62034077885710722144426805701f2212c1b482f1072e0c6c5f4869f10a9042604b82d50086009c1d783b515e60edc2ee895b067a0b0a04bc18d0086062c0c488eb012e0cf40648a6311f204245df81850b2615f4085806b031e21d407c88f7107e07d40a382d711e1051e084818d0316063c43a883f001a1d2c013804511e60e5c589823d1705042e0c5818d031e21d4487819c8213062c0c6818f10ea003c0278051121e23b447985f111f5025e0c5818d0086063c43a818911d602f4011883f0621010e0848043067a03240c6818702160b4418f836902960a240aa828304fe245407b828714c6051c0088097008a2efc08a816b02de07dc49f891f0be225020b7c18d123a24cc2f8893682d7161c1a483470b0606344978925125a24ac498847d0d5e146a0aac0110212010c18f814b031a063c44380c905120cf40c382d106d20d241a3858302aa09dc876805d004a008c0c28bbf058615f47e1415590fe05543268023177e22240a7c6af0db61824172410b829e010a04bc097021609e413b805c8217042c006415590fa21ec0fb887e8213010c084814f82920a3a0a6ca091b15042e42181f71089025e423800c808703240fa818d030e063c0c4810b10ee05340078173012e03c407c88ff029e) (ReplayFast.packedGroup 6 0x2cac59d845316921a541d0823d14de19bc505413780fa006c09b823e80cf1b0403386210279076e0058005119904f60cb819100d2036c00088cc820f076c5258b31027a065c0c88287020e0a6406f823703fa1dbc78783eb0a1e0bfc7ef4299850e292c0838b3108521c241718888820f0a1c1ef8a4b0d822cc405a8b45032e06442d4859f15fa0a642ed8107084e1a6a14ccafd07be292c3608b31032e06441b183531656097411e88bd0d0a2682143cacf03b6292c59883df0d8202d45a285a90b3e085459485c50d9e1864010842683b70f7c52586c1166202d45a2819103260a1c14c8acf02ba000c26281910326292c1438fdf02ba001c3668afd05c62d34598813d016a2d140ed870903fe145c214842f0ede2d0459d88d5092e3c1424d84b1076e0de459b428794960f7c59886c1027a065c0c88193032a143c4c987ab0f663c8c383833102b62224001800700d62bf456783e7042a07f4508808915521a140598287134a269c59b88010ad10f9e05a83e716890cc605a8b450e861b04598819703220b8c0ac81ff040208dc1988afd01b200044668acf098b08541f3cb290b8a287a198c0b5168a3d8459583078bb6069a138c42f047f176459d41d78a1e20ca010c021143d04f63008b310bfa2d3405a8b450d9e16f41ef813d047e2ca40eb849b0552199a11fc197032616a42cf8995084e2dd20ebc13d166e1804598837f0f2a075c005885683af1f9405a8b450b7a16ec7e785db0bb22d245958b3b03aa3d0a09ec5fd169a02d45a286cf0b7a16941af836b1f9e1a5425d865e816b292c05a8acf002e01ac0cb8193013a233443f8b3681d30b8c78640b590ce02d457e8271052603a209cc95d00fe2692074c071027102d603e82710526065c0c8835906c603a409e8a3f1652292c09c8b31046a01e410a8b3f034622a43008755016a29220bfc40107ea2cfa09eca3f04e20a4c5948a4b02722cc403c8215167e068c300823e827306440c98a4b02b63f0459882e3169a08542ff86f881d3064c0ca80e71552004408c80e904e2126c0738aa900220a4c0cb81951002009c59b805d00be073c1db86ab10cd03a607480ad00fa190c2d2819103260d642cf8363027215f403c84bd02b6057435c8569147e292c11a883c8273190c2d2859f0afa01e449e84bc81d309c40738aa901d202b4149859706be065c1ac85a906c60d4c0ca8b3f110e20042598b3b08a6075c217813900fe02041f387ab1e4a28fc0d18b2882732d0459f8a9b0b2e06440c381930b3e06544af88f7131a131427881390e7604f418387d102fe1444198832d131e26444c286bb0a75221e59f82710936039c5548011015a01f41498597032e06440c985a90b3e065459b84270802219c2c38a6d00fe073c4ae805d0162009c229898a90cf28fc59443e787ce40542878833166115f60c88193110d09c643e857d10ce0fec2d2859f0c8606540c9811b04e212f2433c3fb166e065c0c98b3f08022b3c0538019012308a4048457d8afa2bf444a887d166e219c567907f06fe004400e879715522ca43908a11042a292c598457d90fa224459b8197032241fc00180010022036c06c8aa9085215f4200844b167d15f62be860b167515f62be825b165522560c9819503d122464338ace826f2b3c59b800f026e2aa2444c19103262222446c5850036292c36087da8d730d642cf86b90dad2226038815a910f14d403c815c90ff1614360487d803e41fa433c01720fd21960cb819500ca2aa45958acf15fa21940ec80e7116d219655483c3166d217e0c881951241216e17e8f3a90af0dbc1b8858a8b07160c554485583a6214e7a481b690a328fc5b4484f83a606823b3c9c50baa1d9a426c7651f151b360c881930d99212e10a8708838720ec0e18acc909316942d483a307b5211e10a9070908b1e943fa880e8cc7198c7b04705842a3c32325c89d118e021446f40af832e06440c9864b0e0a02bc4fe807f12f902be05780b3137d210e300850f13260fb4214864a90831c1c41fca6f148a3d8241ec5bf0c3104de2d285a9072a04da04ec1970326233404e80a2826f0f5409b483b832e064c460898911ae01fc50048398d82029a41bc60110d520ce0c8819300ee0572416c193032a12cc517482788221022412c50f02b91f1e2e589ca8f0b01e40ad464b832e064432587850f8e021445480b511791f1e0cb81910326224405a888a8f0b06440c98083016202044aa464b8efe0204325477f832e064c462808511351dee1af835906c60d4c5508ae1077a3e9a3a1c5970322064c2cf800b06e21c3629d815c8db7165c0c881930b3e14ec366c07102b91b0651f80908d5f0dc435346a18d422af45e046a78bb63c220fec60103f91a8655e83bf15711a7e17f85371fbd19ee51e86639da229ba328ca5f03fd193617181910326056a325c191032625fc057895e8c1f0db4306c5d91e11182e0cb8191089e2fc2304c5970b3e0bfc29d423f8eb21d547878ee1047e0fb213bc23d12710246048836306b208d4035819703260992048c36306b208d410983fb064602442118191032605740ad850f05c609da2c5c5970322064c2cf815d02b60c0429d45878326065483f81190526126c511432394960c8a2c1c105158d04462d4859f022115f61de85d5104d146e15b8fd688fb07740ec8b52882f)))) (q (q (ReplayFast.packedGroup 6 0x64c4d28955010222a20ebc021032e064c0ca80b104ca048c173887a838700dc09cc021020a15f45e4403783ea075c0cb819103860f9c360874304da00dc09c8b1900e20a647db80d9046e08043b48f2500222b0451f8b65042a29fc12d8b86853316942d4802b00462f641ea8379158104e613681f50d8210042b48299202a09c43d981390e0e3d8a14cc197032210a414c86cd01be143c11b8f5103b50a6610a82988ad300840c881951252048c4d24271832e064c46e8a0300fe262a09cc743032e0644214884b0272222403880d900020274144907e8273165c2d484530c1a2c0a01bc3e704da07d436081c303ae165c2d480ad006e08dc11e80af08a6176409c81f50d8216942d48b87005a07240e7813d16ca291c56083dd078620ea09ec2150e063d7a01bc1f50d8201f40cb8193032a080405c876f0ed210a446a8f25027228fc5b28215027a3d7c149907f0236004424d8ac106fa039c01b887a827306440c98401027109b630085ff17e902e60108193032a0804136876b02463d1c05c84c5010609c2262c193032a23bc040892887cf070c03e81f503ae00841b18353032a0dbc14383e70ad208043b58f470b0e10a4262826d01720b5c09180e7020a15f403c8851158e0854048825d1245161e03c83f48ad317fc010857d020a30021f3c237050e070c2b4807d0042041416b80af07cd15a61b781c300fa00842d285a90886131411e82d709e20414288857d00f202441ea8379158d14462be8bde89e30084082857d171913161438021020a0f9e2be8b1a86f30ef441d42d783ea0b5a189c5cb0ea10b9e0428874850f01d45cf4251851e08543f941c383ae070c1288acd04620a1c5708af90bfe065c0c88ae500e21b34173850f15aa1754189823701be0364214802307da1dec7a7431395c217540108f55040210a43b589ff1dce3b3c3bd81b902660e7a143c1970322251c0158ae500e21b3406d80d90a1e10a411b8f5484a307d40cb8193014e08fc36041c3804202b40fa81d70b4a0d7c0cb819306b216a42cf81c30e0e041411f86c10e86029c57c8ae515d217f41008f61046e2b542ed85bb0b7a1b5c57886970c2e18e431782870b661d243f2831304a22b845d18331885e4082189c02d156e072416081cf145a2bd2143c5cb0b9a2bd457084df0f5d070e0e1823f826e08c601081050afa2ba20e1c79d0f6602b40fa81970326065436080a715f22b942fe823107da10a42178ae11746070c1be849b002204620e1c1970326029c2d285a906c60d4c5d583dd174609740e1423195ca1e740cb819103260654287851702ba2ba40018007092e126c1be83b700be3ffc55041d78c9a01ac0eb8231147e2b42118c2e31fbe02d4326806b000601dc2be88890a1e023c0eb82310d8208fc2008287053328fc58142878322064c09cc265027209940108193032a048c342827180fe23d2132c021032e06440ca88af0246220a11fca3f16c908c651f8b5a83af0b8c7ef850f016a1934001806b000e01dc2be8889011e1b04148828f0b4a065c2d48363032a075c5e88add161e2f142fe821504620fb44218429085e416c0dd8bc113e201741ee42318526088e51887aa83af15f4035800700060a4c2878193032a075c5728af9159a1804154811915e2126c248863904460fb483787aa844710a42178fbf15c1075e2be850f042a068c3ac8f0f03b6075c58c41db8802264a0ebc21503461d6446a857d000601dc2cb806b032616a40ca81190b0e126c248840106fa2fd41db85ff0f9604f2047c193032a2e745de8ad9175217f420083eb0f563be4047413d86b20d8c0cc8215046a068c0578755046e2922097cf371479041e2d485a507aa00840ea86a110be278205acfdf0b2e06440c9859f0f0a14ea04ec0210322065404e89b3024624ea04ec02103220654097812512150246008874a80cf126c77e4021949602d45a280910b86027403383fb032e064c59886c1014e2b3c083821500422ca2083c0b5168a019c1fd80910b8602743608b3f032e064c0538acf218a2d342cb859f020e000c1c984b1168214ec28b8974820f027405a8b450122170c59f8193027a2bf4598860106d60644083815d0ede143c78783ed04e216ea048c09d167e019c1fd819703262cdc2008acf014e08c4048413d813a2cfc05a8b450b8604f40bf821310b62d340eb85fd032e064451d8b2b00e6019c1fd82231652173c0ea819f0eb23c9478787dd07da19042148b4101b612c4000839282ff01cc12b820c827b02d45a285c300ce0fec0cb81910d82431436d807109622c1c1c9838b0002005442480da813b027405a8b45097602d45a285c300ce0fec4cb409d80f202745678067166e0fec0bf813d08962bf209ec0ad027a02d45a2809d0b7a0dbc2d2835f0b520d8c2dd85db07a6219418981ea827b019c1fd809d159e2cdc221817e826f065c0c9806f04c9019e0338acf016a2d140cb819114960c4c5988b29042a0aa4147907f026e0b8c001800100221e5c55487211dc228440fd878b15f904de0c9819520fe046c00f849b06fe2cda083c19103261942033c067167e02760cb81930b0a01bc59b80170139019e05a8b4507be292c360810703b6069c0838a4b16620f7c36085a50b2e0d7c2d485c900ce04dc466806915fa09c480a87ad1dce3b3c2ed85d90bae) (ReplayFast.packedGroup 6 0xfda118c02120b108ae010906c83e300841fc41e98042103a0ebc0211e4d070e0109076837700845f14197804208aa0cac02109d5064e01089ec8323008453241878042294201ac021006905f6010877482f70084294417780420bc209bc0210ac9041e01084d2817300843a340b580421bba058c0210b5502be0108368814f127477e409d804216d41da856f1e2212545109064813735fc047c1051bd9023615884bf101d02167e482ff05622a4c362408380ea3eea040c09b1e9501fe2e587c8806716c452b40218326065c019888d006620b40108105010601c403b80070006020403f83fb0066065c0c9819510a22ebc58d811702320854149838100be2b1c0d18f1d1421020e03f80330322064c0ae815b016a104430440818102008203fca4b0066041c03f882d0645020605a841680ff00cc416823f00fe041c2d28597032e06440c980830afa138c042808d053227044b08081116502360cb81910326065409b4085832e065404281e9110a064c0ca88f901022522042c1230041020e01085a50b2e065c0c381930b520d8c1a986c108a6027404180af02fa05ec058825d011e04a405384e90cd20214461888f117e11542a3867d0cfe232c04686f309f21f5c2b340858cd2029c04e8021011e04a40cb81870326021444c88d3061e06ec33e867f1172238447182cb04d21bcc4174085832e064c04282c11125029e010809d011e04ac0cb81930c9501fe0108105006601fc4168ae880ff05dc019882d00fd023e0cb8195014e0994047407f872a01fc28782e70d8202740c8819302be0b8c0ca8bed175e18040eb80b9046e08f45c68ab702ba000c4184177820e070c05a8b1a820f06440c9807102ba0a1c4448609016b20b40194083832609c43bf8083010225ca03fc0b50066008403f8105105a2f7a03fc021024e12fc0bb8af3085208c403c80770d8201c403581970322064c0ca81e911d6244443b88ff02b201fc4838acd15b2041c0fb872882ef08c403c80770d8200cc038806b000606540cb880106be064c1b1835304ba07c42f7817706920a6609380208463008409381950066065c40084bf06d616943058a4b04620a642ec82d7005a04347d783890b750b5e360836306a609740ca8033032e20041af819306c607c416b87db0bde05dc1a4c8ed10f2246c48e8b7b00fe2f9a16bc0330322064c00083b302ba056c1c384950c110a6636081950066065c40084bf06c60d4c579825d05ae125414c834900020e1c1d7434980660d7c0cb819103260d8c0ca81f10bde05dc476887912361e441a442d78322064c0ad860902b908c60198443127907a60988020820f2b648318ae4816b008408380b5020a144205aca4b020e01e42be80330326065c2c281951002251c19182310b0607a407380330042065c0c8819306b20d8c0ca8fc1016a070c5d78851003e045c51f8215051208d445f8129115108c60198193032e161411841e98afa251c19180e7004204142be8193032a065c43a80330b0a2ebc16b887b010a10444414107869607a4083434b820e06440c9834b00e23f021a5c1070d3e0d2c0e18bde869700cc0cb819510021b040198021032e06440c98195003e1f6c0e18baf16362ba456380e710a2085443d81231151041e019882d020d0a66019801b05310d2603f8acc820f065401981970b2e169408384e31002167c29d81910b52292c366879b0d820c8c0e18ae9175e2b1c42880e7042a2322191c3490041041e2cb859f0a7606544a580210322270c0948a271fbe0a2408341cb8b7e104449e8003071d06ce00a81a882ef11f455581d5155d04e6003805e822329a43ab410790fa00ca01bc4cf20a500ce08385d9006e04e408883230b4a165c2d481770322064c09c80790afa3f0405a82e3149600dc0888323004216940cb85a9032a0f4c08282310a222ebc6008851039617fc1dd821500ca04f40d9892700662b1a0e5c13900f20dbc1af8363147e07cc04881ea820f167c2d48037027206440c9807902ba0fbc2be8fc1016a0dbc01085a50b2e0d7c1b18195147e16ec2de84bd0232046c000801105120f740f981cb0762041427884e3020e2da2173c079069506ce0d9802082ef005c0bb426d8bfa0faa09cc1930b3e16a401b8427002e04440cb83230fb5044609c826d15ba005c01b811104da2b7414cc19703261f6a136c59f0b5200dc03e8139084d044608886c084cb021443d408f832e064c0ca80a711de020c43a4037806e3df4047423f882e00820f4c191032607a2047c0370322064c04781e980ee1a942c5408f8d8200dc047869f0b4a06440c9859f032a12f408c80031f81027604e826c814f064c0ca88f5032e0654494807f110502760cb8191032602744ae807f115d02760cb819103260214041888a811f16f48624037811e08fc04780371496065c0c9883915b1023e01b829914962ef45d485fd014e10040c9819505ce143c1f587ab1df2023c444809d051207a41bf408f806e0a645258ba9014e100403e8b0b011e004413280e715690b9e0c88193032a3f7c0ae80031062027214cc0370042292c2be8105175d070e0828020826f242c43b808111d5029e01b8a4b173900de0cb819303ea00dc0e18add014e04dc36041c3806e07d40e186c10042065c0ca8a3f16b608541368123098a21ea136c1970322)) (q (ReplayFast.packedGroup 6 0x2126282865d1eca0a32421c37113ba3f3c7b986931edd20f632087dc90770a34418c831052116762e8859c907312747f3483387763fea349c5b70b6a1a4c8334831821207345db828a905f0a84514482d82da2342400c4910237054408d47f386fa3f8451247d78932125c26d87af895a02c2029c63700a619ca2e3c01f0b8e1c661528187830e0a32332c5af1fc919661dd8fe68bc7144433244778dca1afa234c5b50cc910ee234847701b50a5e40f82ff05261962136c2b70e99063e1dd90e4831b0eec325903e831310ec1fa4173876605cc1d8403980722e6c1dd8297031a2acc1368ad70c5a2eb41b88719031a2acc1368ad70c5a2eb40c78189016e1cac2f687a30bc62dda14bc18d15660a5c5d3826d15ae18b45d68371085e1c665fc8b08831b18b45d68039173606340c783bd00761c5c3ca87150f3e0df43c38a34852f09b456b806f0c5a2eb429a822484db09b45848039173606340c7829709361c643d78ab28e3318b45d6832386e20bc601180111f6d0a5e3168bad00722e6c5968bbb092e18b45d6818b031e143c29a8ba7080217f414b426d864600e45cd826d174e18b45d6853500f20bc424c432380722e6c1368ba70c5a411c5d6426d8316063c0c48401085e021c5ae80b6807300e43eb80150c5a2eb42df8322807318b45d68ab304da171c5aa81dd007212fc090426d8c5a2eb41368ad70966006c3168323175909b6559818d0316063c13683b700761c64390808707f61f5c4cb426d8c5a2eb43f98ba7096618b45d6818b031e0e2c1fd80871e461eac24b8b2d0a1e09b45dd47f38c5a2eb482387d78c5a12cc5d647d1859e0fd2275c5fd09d500e60c6818f146a3f1c01c444d889a0f9a3e5c5fd085e13aa3d7c3bd16c600ea3d6c55709791e6e154828c8c5b0414597427b97d618b413d905a8f230dbc1b68c768f170aa43c2c28f051a0b8c15886628eff0a94147828d0b82061a3bdc2a920ad1dd615c8f808ee70a9482b416b858205aa3a0c3bb1db518760348ac886371dac760863d1d7d0c5e0ce83430e82187412580af062e0c6c7e6476b8c8218fc76247578e963a6c3208e928e9718e431d8e968e8f396c3a1c1051b3d1d061a1819d04963bcc057419d857206722b7c001035f177426f8499092a0ed4788856f0a9608bc05841ad8ade119c0584187866606bc0d682d3030d1cfe28290c0838b09240e2459f8c6e167a2b4c5d70ad11cee1dd8729885e0e72110c28f04420a42392d005215e187c7d04709892e125428e84d701611c0e2bc8c088093170c332836b003e07bc08e828f023e0b840248fac8df7172c31b868d1fa91be610a81fc8087010c562422185a208641108b9100691bce00e8bd48ddf10446d846db803e118436bc411050d1b3620089de8d83077439f447988f22172348c49b0d221892231c1dd08c51ae64e981a08d4b172c6df46a382ba294c0b046a180d6005c0b6880d1e0e294c0ae46858d0a2daa34fc01702da1f8c2f684c48d3718a4342c565018919f61dd864c8ce319342d9466f885e21ba328c3c303ba068477485fa8c9b3b9446a839f0c9712fc3c1837c8c1b17f473e4067892a143c033411380ee2cb429b83010226058209dc5cd03ba04ec231439991aa3c3c1cc837a8c173d5c02f46098786077476a44ef877613ba2b5c7491f4a3b9c37d43678ffa15ac3b2864f06cd17be2148a428aab1bfc1bd84ef878631e2167c0010aa904ee2d681dd077e06843a98ee70e2e1f94872803f007a17e42fd84ef059e04ec7fb8ffd0e81161629a8585093117163c3880e8b57148459045a989661a8a04ec09d093116962598b2c8b2f0eec2cb86fe8b3f17442d945858a6a01e42c245979fc243922c5c501023115560b685548b0b0bc424b458380ee0b5e7e482d711b115f60088fac864f0a1416980ae809b1dcc0268327023d15a636f86268203207c2bf404588ee0114080456785ee1b1419f82908153001c00080a88acb0d0c37545478c223c2c30a438988863dc41f980070712105420686051f7e3c1450e84fd016100860108eca8a5312d424a451185c214347bb404980923de219ac55308de02c2040c47301010c5626e849885170c5419a80ae82df06bc0d6828b02de42240c344f988023e22278c6411f3513ae32085171e2d13862ed84e084cb01dc13244d3823e13164a1811888fb00040d0837d052643fa230c93d0b7e3d0405c882688a712a405844178ba218fc5348eda837306e476881fc85cf12c4173405788da015a207c6b3140e08021fcc5770c490fde6c98d9b098e365a1f7c50316390f9e21e80b0869b08f407641c184fa184a0b4c34d038205a21f2d0370fa10f5600f84b306450f4e29b8fc91432207a1cdc0770cda236417d87cf0536083c19d8034871f17845798f110ade02c21c4c00b1ee90e1e28b90aa870308540d141558b9a05521bcc5730af212620f3c1e503ce02ba187c575071e119c187436989620c8a0c9c01d03250d8e31d87eb0f3e1e947738ef90f7a1d241bf83e520190c8e191849486bf11a423a8bea86b30a441468efb062a02ba1a9c1d901c10d2e0828d7e804300843924349804219c2191c0211511091e0108246861f008457d42f18042279a173c02121dd0896010822485af008423042cb80423d6214cc02121d509c6010839a84cb008453b423f8042) (q (ReplayFast.packedGroup 6 0x233651a83a118260c8c64c842f0b0a339a23fc8c908fe193e32786f58b7e33a2327c1051f6511fe614875d0fa63c943b288d51e9a173c0ea85bd0776430c0d0837d0bf217ec37a864f15de340c232847f0e89232615888c9199e16f42df8cd3199a0e6c6658fc919ae18e42ff8a67206212fc24d849d092a3342464c8c90b7a0e6c158828d0b9e075414981a10ea63c941ce8cf519b6232c7e48cf8919718e42ff87dc873b173c76781b5046e1f9477385b507760e7449a85f891930ac42db85b5017e232431b86390b7e33b4677805b0519232615885bf1f66173c0ea828d052604140d08ce91e4a0e6c7e4858511861f72463c5bf182523162da822e91871e9c66c44658f3a1ea41dd839d21ca1bfc602837d0ac61154232854109da410a3d6c3c31dca23547ff881b0936330c0c6849509be32fa117c11d022e08bc3d648c18e020df2299c6390a65050e0a18172917f075445287010f52063228cc1d5056e1ae213cc29d106102fe2de85bf19d5018e2de8c1880bb001c001806300ba02fc13c8518917b17fc2fe8cdc80930aa402442f385f63cea0f2c1e503890b664a788bc819316d405780cb0496072419380c88323094c160814b084a0a3414882d9000e0bcc0c848bd97120ed245dc2a11f0922e631e85ff112922de21788e483e301e40f848b5960e3ea425f850f10d522ce31a824b0c4d22c61488a19051d1b2e26f809c8caf210c36f8beb09ae421c319817a861b195c329830d0d9522be11b86f8915b18043fbc2150fed22ae200908b1ebd22a60078864914b3d343ad86c891470e947c548a18b6a20ea046c5b5005a0424046809c85930104164489f80e2038a44ec2d305b20a321b3c293174a0d9a44dc419050d020603d8083050e112c79d825702ae083404080de9133079c7ce40c185aa030244bc2cf01dd22562e98f3114dd224e03590dc90cb0dbc80f4851841602d4147469580e201ac64a468385e60aec05741499e36037c0008149014514f62da869486b31a3431b8ff0821300b4084853d06b1016e36f8f6f1ee6016c341483194520a3415c80ae8a070a44361828f06420b440574449902a140c22480b08f8f0f1c26a83b2888f111c05842df85be2f923d3c5ff0c023a423b5c5c11bcd1d863ad90b68e670b8c2878fee898b131408f46678a3a02c2330c6610cce14147b246f38d1a36b440746e18bba0eb433f8fc28da3177434ac02d20ae1a4e16088308cbf0efc0ec85d10cb71f94800464983a61ae2318cc9d042a34b21c7c54b045e0e3a0c3c187051d18b61dd87610f0e439202dc65b00b501362a7804c873316b41cc4363893a0d8a30dc6370f8d044e29b811286d30eec1b442cf80d60b3a278c5fd09e1025e16080968b4f00ac399458b8b7a1a4a080c2c10201012625d8048871f00b41c744ff85ea43d2065c5db0195138e0148c30856b005c15a42af8c761daa0e2c0290389064e157819288ef16fc79643f980262bda1fbc44f10c906b62a681ac866b140c19a43378a9e0cda1d4c02720bd0d163168bac807300e45d042f99e92169a14cc4e305310bde34486830752138c2bc84ff01610b763008e488517173c32440fd89f6162a02fc0fd00bd06562ba83f881ff3dac31840fd8162140407f80fd0506065213ac44b148508d61fb82351c7e132472642358996133c71d41a582a2047a0bbc61b0b7500d64288893006a0a042de86cf0cbe0b7418e80af05ee1b3c23b40358d9e16f442880350b76197c0bb82dd034a3f2419f85db0585069636787a682ef1b3c2de885111260c7432f82dd02ee02bc37086bf051615a20bbc89304ea15a204fc5990b42109a01ac85111260c742de86cf0cbe0b740bb86110d2a0be401a8fe9046a0c7405a81a5013d00d61a18034846b16f4367865f10a20b74449831d02ee184434a82f90de60dac1b78fe9013e070c21382ff0da1027e005835106720d1411a809f02b50be61b5836f0d9e1afc86b82f90a9a070c21346958d9e16f432f885105ba224c18e81770f4e184423385a10b720b7434a80350c511a5616e86e10d2905de367828102ee11dc05748938b7a1b3c30988511f920a2435f833f0c6a0a72448c54d0ada02c2447c50d03aa315a446c5dd09be0eb23bbc7770b39222e3eb852b0161222682b82c10bbe20c2443c4950cba2762442c521095e124a441c3bd202513162628494853b0a7415180ae90ff003c783480185520a3c2948801009521f620885bf104e140c1c9487b80ea00ac0eb46e58dca1ffa43cc3bb0b9a15aa43bc0270b010066152801890eb1004053486f853a408a433c2fb044121960158f0490bf174c77a47018f3a1d6c3ca8ecf0d933e2c2a4c3a5034113d611e8701147911f601685e103910ad60b687da85671c547928ef9007e04d423e426b83b20efc2e684c90a920b343cf82b505661c5479287d3007a28140d085f904d613d418486c886d317341b0882b1dce2ee21a0c3711ee50c0600185c306d1044e1b8807702260c047f4800d02c6034c1a08a5c8273000c09c47b78c6a02ba085c4ff09d2042c273450d988e07646ec445d9ff63b942ce40eb88ba03aa19ec33d015d0b8628682e10d2903ae2a084f30b1a1edc075485d9bc2077462e48579dde365a2c9cded1bde12746f344e38b26168427148518b7a42b238cc7191e65212e2e781d50d71) (ReplayFast.packedGroup 6 0x3c943e9828d051e0ccc19b82c308f20304169806506f60fec1e04065817e0edc1e1806500c516262e5868d101e201c4098f250fa63d342fd81b7199a0f0c0d08c1105260a34147858910b1185e02e82b309b61354058843d0b6a017408482b309b6135405889f108ea16d41e98b850c4906b62e5868d035a17ea2a2c49709b613542da85210162151408483d3087a18cc5c280c48a8b33540ea85cf0a8a33542de8d090c2e1a4426646178bfa18046868ce1087a18cc17e86e5018913363ee87451e4a0f9e7a681a103d70e940db408d80ba0acc0cc808d095e009c26d84d50b6a02c400883cb076204e42368109057a01840f3c8bb03cd04e61d1802709b613540588011200e11b40308139113a07ac0878351201d0f6631e85fd0e89056e21e83b0811b126c15984bf0b7e16f404681d507b2056c05f8cb31832435442f415b8d1e3ecc1a98c0c811b01740468cd50b6a056a046c2b300ba026424d84db09aa16f42da808d19a6056e0168109057a0ae41e9815a811b172c2df805d0b6a1a3431b84cd005a0234408880711aa3c943e987d50ca61b1c1f388c703ba28145908a2d0bf6084c058862f076e41f430b43e78b6a0df41db8b2107ce0ec2266c4cd19990ace02e85bf0b7a027424a8499005a009c24d88490566334c6668cd5099b3044261c1dd01c10ace02e80270b7e16f415983d999da342460d830d87860d9c41142b383aa066402e802d004e07b42de830d017e32cc60c885f07860acc3ae430d8b9e07542df868d13d60c3465588c7056e1924149828f0262055c4cf430d8c6e1a342e781d506a62a8c54f8c0d056e217c26684c30eca1d743b18ecf11aa1fd43a4837f061a19d21acc5cb06b10bb60ea81fb8b9e08f4797415b91760322085c6d505d90176085805d02b607ec1ec86f51f66132432282c10b7e33b2322c8a1051a009414988c708cb2a3c4398a3487b307ec0ad810b00ba16f41dd83d91a0634241608cb3114240ec012879f1832077415943d983f617340ad810b00ba0f645758ae71a0a0b04450828d004a0a4c60b8823151e1944792875b0c8a11943ee43d9893a0414104ccb505822284146802505260f620fdc15b0216017467b8cf30b7a16fc1608cf519ca2284146849d004a0a4c4118c1482b7042c0ad810b0c9e042c02e85bd077607ec35d820919611aee24e902c841318dc34683bb0b9604142678ffb0b8a1e9460b87f5004a082433b41fb9a0606360828cb2821701740c681fb0b7a042c67a8d090b960eec65984cf0c9a165c3f987590fde0fec24d8495092e15b427480bd09fa0f040e781dd00c6009452d43c18342067c2fc8293042618bc14783370c2d042e0fd818d021633dc1e086918c720f4c68645458b0a33fa1e0c5cd077619342d98585073633fc3008ce0821707ec02e810b0b9632b41dd864d07761a342e586370b6a1fbc40885fb0bea07743178c0d004a2284158880f0cea12fc36c869109290c3677c87d50ca60df42a2869d07821e347ec830c821718dc02e85b502160e6c2e5858511760f4c85d87dd1e4a1aec15882bd05720d6405786d911651cde31a86268d772284146802505262a3c60a410b83f60634085420985622282085c4cf0ba20eec34687f30c9a126c4088495092e203c2b6810b024a13a405e84fd128907ee0c6805d017e3ecc2df8ced19ca133c34685c51826009445082b1101e20447728ffb076e201c3ea87d31e4a202c77086370f9a186c15e86bb039e07ec339849b092a125c2b684e9017a296a0fdc5b5004a073c0e482370b6e0a4c0cd828f05c6024410481fb19b11aee21485bf034228b4149862f15a6421466c88310bfe33ba2e2c5cd03ba0efc53e8a3489a7009444444a7824e00fa1ecc8231819063602e9057031a045416085b50e7e222401480070b7a025c1ec8bbf094e1a1a0c6c495092e0174160888905220004012815109a5017602e8ccf0b7a16fc6698ccd077603ec668818d0c6e18e466a8cd7108612fc332847f89362cb20c6c05d01f633440c68cce835b1fbc3f688d50fea17141be418d8b7e33340c6849b0359063624a84bf14ce0e6c2c283d3031906b62df8ccd077640c41be87951dce063c25f839b0b0a3c7c0c6c8bd19ad03ee0828ca680bb232402e80fb02b733cc0828cac81f71f642de8cf50b9e07543ae87631d9e3c943e987f5033e06841098293051e03ec67b82bb02b60bfc67c415b8c721d242fe85ff19e2336c03d820d1efe091a095c5bd0b6a125424c8681093612ac19b82cb06fe18cc7d840fb8b7a33d42da86370d1a203c5168675097e18bc36c8495093212ac19b8625035a185a02ec8c918521d9477288d508fe063423f88c918521d9477285cf017e16fc466805d19da133c7d9405d83aa30a43ae85bf097e12643e987650e363b9476785cf033232ac02e8c1303da0f5c32483bf007e0a4c095828f02ae266a02ec4bf0b6a075424a84ab0c860aec34b868709321a0416585cf01f60d842fc862f064610a42df85b5193210bc35d8ce7051e10341108629021e0fd47fc805c81f716fc00884bf0b6a1254255864305761a5c34384990d0215c42e781990b6e0edc07d800d0046284c35d828f022a056a35dc6bb19de18e41cd858511861d2207dc011092a12ac24c82cb057616dc00380fb021e1cdc14740fb800e04e452d80fb03d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe54533814709d217fc2bb9087199104a60238ca500c6331c03280e1073632ec02e8637205e16d424c80bd197e299c30085ff19822ac466440e18b6a12fc2678499197e02f6016838e80cb011c0318cc7194a017481785bd0b6a125424b84bf1732019465f81090562186c05e839b197502f630085ff198221a466440658ada12fc34683950776063c27487a5017a13f43fa8945101e04a415889bd02ae0a42031c04700ba40bc2de853d11120b0482b8cbf004a0a4404b85cd181e0b8c36c8063092e3e542878cc9032218e43e285ff1975018e24d865d1ffe05ac3ca84bf1dce063a030c0470b6e16d47848ca50362011c2db85b51e1201748178063198e018424d8353181e02fc65f8065004e02742da859b079604e41d840bf856e133c422903e80cb009c510809d0132136c59080b080c30adc023805d205e125424b84bf0ada414c407861b039e07644088c0f1dca40fc65f84d500c205f40588cc90a3a17f46604063808e16dc2da8f09205e018c65f83bb00ca125425f903f0f463b8405f8c9302560384660412b892a137403a8709081a0622070c04700c632fc817805d092a12fc29983d3199102fe2db85b51e12038417180be81c30aec25f85b5051e0a4415082b1057e19fc3b380af046e1cda032c5b70b6a3c240238063197e40bc24d8065051a197434384bf0cb102fe1cd8585197633043008f6080cb16dc2da8f09008e018c65f849b00ca40bc1dd82b101c2001c0118c93095602fc3788237047a32ec10f8aad0d06084205fc5b70b6a3c240118c93000e10a405f842f0c0a33047e18225081a0b2a070c0470b6e16d47848063197e126c03283110b6e16d4784804700e2324c0318cbf093603842178585198103860239091205d02fe214800700460fd4649842f19810196023902f181e07647ff839d0f29018e02385cf00ba16f481785b50d96137c0138495181e07643d68765057612ac0db869705dd017602385bd0b6e16d47848cc4808f01742de804700ca02fc29e8cd301c20b4c68186cb09be009c24a8063019b126c7ff40658b7e019465580cd020a1bd2066c0650b7e01742de80470a7a33342e785b51f7a1b2c2b784df004e125446380cd031a1922032c05d008e14f4032812b194e32c436584df004e1254606849b061904ae02e804700ca050c0ea85cf03d604ac01386cb04120684149828d051e401c15882e3073601e417f807119be10dc3318c9c8413009c36581430ea61d547678ee10fb20ac4803829105c60e6c03c8fc900e2337c21b8f61193907ae06887f101c2173c0ea83c31ffe0d9c14a864917ee1d4a095c065028603840ea85bd0b6a305c26f849502561d4c76787d9031b0ac4146873f212d04ae0cf81a104260a4c146828f0b1604aa068c75b1e9a03420a1c53d19a23ef4365856f09be009c24a8c11093603ee41180cd85260aec14781511f01019629e80650b9e03ea032c49d0a7a03340828ca700ca0f0c60640e18f2a1e74767875b01a1033608280cc81a307542a487d8819b0ea4013849d0a7a16d46538065076e0ec4066839b047e32a43008cae819b075424e863b0fba1d148378f4d03d501961be87951d9e07540f586aa808f16f4023818d01a207540ee81cf008e019402e80cd0b7e16d40138159093a041410480e111aa206c1db814314b508261048cd481c32044401863b0b961a3433985b30ca60a4c14682b1101e19d4265869d103e32da068c04700ca017406883c101c216fc0ac80270b6a151446a881b076e0ecc0b99007002201c42d085010c1515162e585b50eb21fbc40881a1074a1bca1e0c2d3008d034602380d105a716f40c640d1808e16fc0688159820a32aa068c04701a203860828cb481a3127407080cd820a3032023c0650b7e16f402e86f52126341434685cb008e305c1e181dd0ca20acc2fd8293100e1fbc146871b056232c4253880e808f34142da8027008e03341d984bf196205cc347850119a20b4c08487530562202440740cd804e34142e5868d0b6e0edc2fd87ef0fe223543ad837d0342126c14981590afa0a3a023c0271a0a16d40e781d519a2042423e8cb10562011c403880f097e0ed480384290e4e08dc0688c9d026202ea023c1cf03aa334423e82370b6a04241588cb1004e34142e58637019a0ed421490070022034464e839b008e337c67d86010c361d140988730819b1f4c0138d050b961a342da80cd09ca05cc1db85f50c5e0652066c5910a0213f406690f685a70684149801111890ace3e98f250b960f0c0ee829501c105662fd87f10eb606841498011023d02361e183670ca1019602e82b3011a151424b84db09aa12fc03281dd03aa0562030c5b5004e0f2c1d8846d002201820acc05d0b7a0e6c2c283d30a4202c40ac82d319fa340445e861a82b316d41588109052230440ac900685a70f4c2de805d0b6a0f04169802720a90b4e60c82d318390f0621e805c80cb023424b852100c90b4e2fe861a82b717f4266406580ba0acc04685450b96136c26a85bf0b7a16d4058861700ca0ac4146829305a61a341e08ccd0ca2056c60843c18d1a0ac414682930b9601742da82b71f661944606815b804e0f2c0ad42d399660adc66940658c2e017415984db09aa02c404685450b96125c25f85bf0b7a162405f8cb319a6217c28c8fd70eca1d74149821311aa) (ReplayFast.packedGroup 6 0x10044864647885213aa322c2b10f3512a600784a88c2f0f0c54781dd05264402305c4010dfd1816149884a8b8f100459e459b877606b22c5c1d5099916260348fec8afb075438086fe81d30a34148829301d114be297828c8ae30efc20b42799f2609e22b0c7450fba3fcc3ad87d3093625340d0455b802e3c1a14ec29d051d15662e38f328a9f173c2924549898e0efc51a89f71fb914be1498f2a8a4f0ef435d452583a61d243ee8ecf1e4a06dc1d2884e8a1b007438c450b87762302282c5ff09990e262e28a0f08c90d3e26f84db09aa170c2588389069e02c227dcef7015d13de86a87fc89b33ffc3f0828a89971b3c33044ad8c8e17ea0a1c1431efd12a61b6876c8797009c058844d07963c121e8c4290b0d0d0e1e8834288e70e9430d44678bae1b7c4ee8505078d114e24d8034888f1ea47a6879f0fa616bc0ec87fd0cd617ea221cf8b0776414218cc3190d6e156a21ccf251195036e0c180da8843344c6d0842f1b450f1e340904f0d110f163848527092d0cee19d862a87470fcc1c6c439088d072e23584750395048600f84b302420e341e4801f078e12cc26d838d078a0e8c1d387d70162154408c43c789520f1c1c5838d0002288220ac499092a14ac22943f5802a0d5204ac28308e602540278102875f009c1d743cf802a27321c7c4fb0f5d0e262e190a10a9e3ea21b3c4ad08410d3e1e28f9f071600042338a8086870f3c05843358a1e43220bbc1770c210cb620d83cf002a102209cc2db02710bde258803485b716fc1ea406789be019c7de425d8c0208f40dc8a6f0cc61cbc1828765065a3c3c83185610e9d08c65df82f6817b178424a80bd0931075e2e480fd9e9a2102026c86700f2075c013825d009a03f411883c3020a30da118c44300f20fd41fd81d7004e08c412e804d01fa17641bd8795020a3b3c3f28d8f0b0e30da12ec0fd020a0972120c241111d0976221807907ea104402688671b3d09060ee850c83c311ec32090a4809b110c7d08571009904de32080c5820a36da026c44300f2075c11883f501fa104443d8027009a0e2423d8757020a34546c8823d1b6e364406285ff09ed03166c881d91871013607e847b088617641b980791ee214942b8902710f6110c0fa807904620fd40eb80271ee214bc29282db0bb20e3c2b8838906de013408c816502a2047409b80c50c0a16ea062c44300f20fd47b885d9071e03f411881d7004e14bc08284150ae20cd41fd81f5071221ec31480c506ce0d0c12e84d9048215641d68fcd008e0edc1bd85490f2a085476781e1186504de07e847b0886176409b80b1075a11c427286e105210b6e2ec850b1eee02c41a7835d08e2417208cc11f05b6046219ac3fb0a1e0dcc23d8d9910ae329c61a837f01ce132c3cb84bf0e420eb40438137066a059480b457783b213da2b8c5d90adb0dbc0d34415888601e47b883f5046203f41c4838f10f6348468886410bfe105468e8225055215b40d2441587f612741bf88d504ff173c2d940fd888609fc03c80fd0a3a10542ec84431e8a0fd42a68373097a15b60eb802708860fd41c785d9044a0aa47c3828d075a117c08bc151022d10562ec844307ea03f41b981d7004e10342b684150ae213641d683b706de3f3c2858fa107f608c428e83890aee323462d8c890b9e0dec77c88cb0736319a2bbc0fd08860fd41fd81d70a3a0e3c2ec8b4f0f2a3b3c3f2857d0aee2fbc2c3c28b13ca0ea22bec047080d15de5a787970e42039c0438165023115b62c8856d07ba0eb228cc5cf0a3115c622183f506de0d9c3028f748acb1f845a743678712110c2ec8629018a0d9c2b240fd8a3a03f2284c5270ccd03f622185870dde110c2ec887b1f4214742b88411081a355c67480fd15e6432c1d68e31004e0edc2e78c7107ba039c0ec850910a60ac415b86871d2903f62b88443081a03f4448827f80f23dc207ec87b0a3a15c42088d5708863e8467483fb071e13f426c827f1e0a3a547188027056e31c43fe80e70eca1c8c043816501f915c622185868a3b0e2422185d90aee0ec486584fd09be136c20a83f30a3a15c40584415882a15f22bbc5770886001c7b883f50a4e1474206904b016115de22185d91e8a15dc0038f7107ea2054293857d881a02c22bbc4430bb20ec486584db09220cd41f9457188ea1a6a2a4ca8506f5151640487e50b961a3413985f50db218bc062453d820a396a265c49d103240321e0c1051b4d0ea60ec85cf0bf10b6e16d9024873b331424e8cbc871f000c00081d68713110c5214367888606542b890cb000e3dc20f0c23d0515077e0ef81e1015d0c3610a875b13a10bbe1dd86fc837b1bec0de861a85a736f424e8dba847f0dfc511879705263b8458f422585520a3a108c1a314461d6424d8f0f1e02125a104c0070d2507ae26387ea831f18dc31f8e92831b18dc18d414385d2050a0c4c5cb0b9e33520bec5b50c4e18a42bd86ea82870c741054139994e0414668412b85d22142094c6390c7a3422070c2e313dd0196267806387761dda030c01d0efd011e02385b70b6a3c2402e8cc3020a329202ec0470b6e16d4784805d00c232e46528063198e01941cd8cbb01c204a404c812b197e0424158861b0c0217fc6608389199104ae2db85b51e12011c0308cb900ca04a427d80630132329466380e1073632ec02e8637205e)) (q (ReplayFast.packedGroup 6 0x1fe2ec807e813b16f43cd82a9214d01fe1b68f0907361aac04e850f092e126424d84d510d2172c03f87dd080221ec226868490f705d4439c04704dd21a624c84db092e126c7148de3047e21a204ec39b0d5602742e58f211e2e1f7420084290d0b3be420e84db09aa21cc24b85210d0921ce20e84db093602647ff837d076e0ec400380270d4605b4608441d892a10741d6409d8d5609bc04e84d509b621cc24b8521089a1a1605886330d0921ce24d809902a621a63508cd4813b0dcc24a809d110a0ecc24d84ab00023bf40a9844d07f6335424983ac90932124728863d1ca5212631c86371ca920c66f2863d1bc5202e71b863d1c691f5e2e585c68f8307741e1856084371f7477c8a1704360dea385c4011091073601685e1039a072415881cf03790ed62e083408767009c44283b507660f3422646ab8c0217f4715418b8852062a341c60118d5193e2fe86531c6d169e31f864e829301a40a4416f833a05ba136c5d304d9163e2e8870a8acf1734355455785d21a0a281c5670a0513e62e88f3483d717440f5440f9f2620c205cc1e1213d006e00d80b88413177c104418d8cd2063214cc4910531062e2ff840e82d3062c0b4416f914205ba095c5e10255124e03583ef216a439a1a6c9ef042a011a198c6371c350c3644585210fad05c60778cb4800702c4290817100060c320b8c1710f810c360b886a2851702c429084930aae1a8a13dc30d0e8905d6035858f02ea1484351420d8c763862049c1d907860a2c1a683a880a317641b685a7089e0fdc0398257005618a406e820d08ea01440498f4a80b7181402d85831bd9097631b8e1280b7097413786010bb20db430283311a5a016c70a8fc90562225431b901a80b718042e7878503ea06c436f805b04f60a242148fef0a1e1b2a198c86504ba0fdc1db88e9097e113c198826f0c0a385427c8cc308020dec3ca8545203513e647483f709fa0dcc43f8a3286630974137860520990976302825d1bf2380c1988ded10b60b5c696806d085e13e466143318c0a380c12e8df90776173c300880b1a5a0cc4384480b8c02181412e8df91c06219470a8869189a21cc6c384cf1016165a439c60504ba37e47018cc308022d0c2cb48698c0a3854701825d1bf20eec0ec86fb0996384a432c2ff14d620bc60180af049a18d42b4425d86e6181482686051c060f3c70a836b0b76361c30286dd189a005415b86050d323d4c2c18d2d04ba37b221fc43f1501195e32b83408cb308542ea865890c30efc430426d8c7e09b2405c3fb101511ae3ca846b0e91216603887c490af173c3d64851842a196632c87508f5b3b743ee8ee11e4a1fda224c3fb08911e0e3c187ad11aa2bb2424c90d0b65030e44980c30569211630088aa9083041461c481989fe20560e1861d015d202e008807102da4182244c7491e2e3b9c24483a08fdb12142468efc8fc3041465447d9820a36ba3eac1051b451e0e3b78759115919ee33d8ee511aa1e0c441467b83a619ea3e6c23f16ce1eb23e2c36b1e7d1ebe26384c91b691eb630090e90f561ecc79287070fed1e060ea85cf0e991de63bc87808e5f13fc16145318a62284a38fc5d70dbe1c7c7f746059f920ac4302881e8227044c78f470b83d618fc534425d885e175411e825d0e1604c439745c58d1a17123c1c4bf0f0640623cbc4cf0d1d1db631b81448403180410046cb8d961db2265c5bd09951dfe10e80ae8eef08f40ea85cf0f0a16541498f5a8edb180438446b985620a4c35c4763842a29323a7cb1715962d3a13ac2750a711cf611e8d4d1e9a165239bc0fd0e891cc60828da08c2b18542bdc3b71dd50c7e10a81d314720c7a29cca4300f214e417f81630af61b120b1cfc905fe284c0b144458bba1112393c3bd0df91c662eb8e148e27126c01a85928e131d943b7883e8d9317540ea82ef0eb21d94364434d869a00f2380c3bd0dfa19ee3ac87651146213a02dc5d700b514b629683a288930edc2044413a0123272074c67b01d22932205c2d50585081600b88648173102c2da87130036104c10280b91fe9102e03785b50e263ce4102840b08910c4601183108deb208c61d46f1804e22a2377c1d31eb91b9613b80468dc3069c75346d590be36ea13bc21504ed1b2e787906289971e6c15484ca8d7b12ec01a46b780e61d82256c20309591aae30085b31dca1f743e9871503ba0efc01e87510e52402a11fc601042a100411f44a7880218b2122c3bd0ce905f6122817c84071c6c77283bf03ba129c51a41ef8b8612ec0f78997076e080a34ec5d1099e1cf42ce469b8b7e0dac7ba40538b96014a349c63f0ba216cc77287408a3f0ac430d412b8b760af415c802d04a641ac09580c8895b07743ac87ef095a2a3a105c51f164102d605a820a8d23133c5334689856220ea340c3bd08b90c1e1b883068cff16f41a0467586c220ac3d1849b1e7a2dc2339c36b0b863dca103c423040d0f3e1b583018b7e3dca173c2e706020f3a2a7c6390a9d19ae31c852488cf119c24a466795fe1faa331c2b10fb1197628b83978b6623543df881b1e2e0e5c80646038852099a235c48506f905ee301846b02f61af2323c3b70c8d196683880e9856203a2187c015004e3b1c1e4830f07610d3e1a78b068ca70dac7bd464f8bfa1744263859d0f7e105c247837509e1191e32383b08c93) (q (ReplayFast.packedGroup 6 0x10fc001844f07ee176447483ef07ba11d426d83d302b611d4198443b8c7a3a6a198c2f520f103ae31e8330813b10fc001802b015a0db404e80eb07a603446218de51bb220c42ff85cb0b6623545a783fb08762ecc6ee443b8fae32e434a8fec81d7013404e843f000600ac1e980eb01a20b740c0884900e2113c1fb88e9076e0fbc1ee84750876056c0ab84970936172c7f942dd8bfe0b7214ec1bb053903ae1e9809d087e000c015836d0816034440582410b961d442c48ccc813b01341e9809d000603ac02c8e2281d7000c1e9855b08e601642e580ea88e7016435543139a020854189409d8c7a18dc04e8e7c889b42cc6d1443f8646000a218c8bd19c5102e02687a68797013472c43138ba637240ea851a841715943fe41fb80ae03620bac6010bfe3af2095c41b1bd503ee3068e6e81d7387c2e38cca81a301640014099805610fa046c63d0861000e307800280a7067418940038d36013402980031a560f4c04c8ddd1bee034470784df035e1254013839b0936312c0468dea81a30f4c04c8ddd1c22361415b88b9017b0e6c6f540999c2217641b6802d111202f441d8e0f097e0ac40958deb0bfe436430d8e0c8007014c0018d550132014c0688d3b1ade346483480eb1ada137c0d78495004e126c61580fb09ed03ae0ea82b70c7a14643a6829311b2271a068c5d900a60db40168889017a20ec6b684bf056204ac4e390d90c3635aa04cc0530006082c0fd400380a6000c04c83d301a20e6c0758175047a0f2c2ff877687973af426f81af092a009c24d84d9190d05d673884df035e1254013849b18ca102c07dc3a5104503ae72384df0ade06bc7de8495004e126c07d8c5881a30f4c717839b1cb21e9c3bb40998006014c1e9844d07361764029836d0b96026431e80eb03aa13342ff8da3034e034415b885f1cde1fc440986f30eba0acc0138c6481d718f42e5839b0cd2388c2ff85b30fba235406085ab1c8a03ac15984d509b60f2c62c4099873619a42ec80531b9239247398a7104ee1d9468088d502ea0264075444d87a636bc7178e910b960adc0ea863d0e9a1e9c1cd8e58887b18e464144318c6e3aea20ec04d1b45102e72c84f718c90cee6c286051b2907ee69d86051a55056e14887ff129e0cea090c1211af618e46bb40538c1e014a065ce990c723a72046c23d09b1014e1e9805280cf069c6c44053811a056c02980670b52349a033c06700a7023426f83df02b6014c06585290736271c0d780270b5235646ae854f184d032e04685dd06da069c065808c82b702342ee836d034e02341cd815b083606bc0138053036216a40338dfb1bfe09046f3863903f5019e04685a909be12547de839b0836019a0adc08d0bba0db40d3808d0b52014c065839b035e009c1d9877702b50ece30085fd1cc1056e72e8c610a9e3982065c05309be12542ee8fbd0a960aec25580eb0d2e1e543438ecf0cc502361b685d9034e176404680530362128c0658d311a5e34cc68785fd07b20adc7a6861b0ffa12fc1d98c208197023402981b10946032c6bb815b1af5048631b81208197023402981b109460f7c1cd89c70816032c6bc440b81a20f62046c18101190306112879b10020bd4205408d8bb2194c029808d0b9e030470c8e1d0bfa18e43a280fd074f0e6c6f840c180a602342e7839b018218dc20d8745074e03f46bf441b8c0217f46f943a7856e18dc2ec8749112a1d3440481d9101e0e9c62240c187be386c6f790c701fa0f62046c08d0736030430082c38bfa39fa060c053011a03041cd82c301a21d1431c87771cfd0b0e2e7805282b7075431c815a81833b142fe8777073639ea046c0530182023416186010bfa0e6c6d542c38ba6032e31b858a811b18dc2e985d90f6a18042fe839b1cc21a34347808d097e0ecc63540c18ba609bc0ea80c10196056c6e940c183aa174c0d8851910be0a4c7a6828d051e0f6419982c301820e6c41686e51cf90d3e1a780cb8c6e032a1d5c1191cfa18dc73f41198c7a18e473d409989b6005c78c86a102da009c1d5809902310f1e25a87e2808b08b402243a7897e0eca1c5c27d03910d3e6ea86391ba1082e2f0836d0b7600b441d82b9057a02f426a882f041602bc22690848627285427d40538006014a090c63d1af1045e057824b1131032e31e8dd2800700b42f0883b05720af405e84db09aa22ec05780cb049610f444c800280a70f4c02940eb8bb2125420e84ab0899014e02980eb1f7a14ac26f84950a9606bc01380070ade177415d85a90a5212ac7bb8d911a6e315c1e3844d05162efc446846f216a124c66680e702423ccc1528116824307b412085e50262229a075c05309be0dcc24a8fbd07361aac033c49b0a1e019c0a9807f07f606bc013856f06da225c249888c80ff01741a0405380fe014c424880b069e170c58384b109aa0e9c186841b0715014e03f85d90c9e0274075850f092e12647b4849b097e38d4719847300a503ae03f85d90c9e0db4784809d0736176434284d509b62e6418984970a420f2c07586531c6903ae0f685cb1e423c5c1fd81211a6e2df45bf8e1f1c66376412084310d1a1bec3a880eb13d10c4e26d84d5013212bc25986a1079638d470f8dd9199a09041894685813a176424a8885076612cc25582411c6a38cc22690df0df501fe03f8849013b12d429484d50139) (ReplayFast.packedGroup 6 0x1e7a333cdc30202372a207ce0b1c2a040470943e187761c9c0ee87ef1fb9037e06f80570e623e4c12d85db162227e408586d9038200a444483e1020a36fa1f0cb11056202540828db91b7a0406300835881bf0f8402b80291f26222412d85db162227e4339810b0cce18fc36c89f9039e2c4415885d1098e19e44038f25185e1b6458882b104b627e420781010506037c21486868ce700a444480570bb627e40e78b11012a096c7c983e10d1e194c08586d90d4219cc34286010d211a166e38e8f0d0a3ae2348c5cd0fba3c9434846a196220ac431f85d1098e19e440386959e4a27e40e7869183420a4c40f410b8c4e042c193468f838227e2343c5d1098e19e44088ee51e251a1624e8fe28d031194632467f87761aea339c63b020a37421f0ca950696176c02b80951f2a27e432981c1020a36146c58d811b12180431f8396838309e42de86cf0c6a0702106c63f04190e5e2e8859f072e235424483e115d90b7e0b68017105a0b7c7c0466b8c7e3a72333c1051b51193e0828dc68c9737246d58119196d18b663286811ce115fe5a78c6287172d3c63f427b8bfe1eb20f3c5ff04f506ee11281bb0f35015e1428057162227e415e81e6850b01c401480ef002e05b42dc84ff107622ec15c80af04920e2c30e40578052222412d85db13f2015c2bf8c23050a189a30dce83146a31c202bc0710052227c06c80570391183e0828dc08c1b370c74586911d6917960828dc883770ae40dd45a98c7e190475845a7991a18f46454587831a0c6c31c8ec28a87341431e8d06812b150c2ed80750896096c04a82868af304146d540dd8b7e151a04ac02901ba02540e44575804a22a22b7c2fb0cda236450c88930a56284a2b5c639189d15a61dd864b21c9122e245848d10d5159602d8e0a8aaf03f436587a90ccd15461de86708a9f10047d245498a2e169a298cbf91985148603c80908a3b190431f8e1c89d3330c1b28a1b101913367e48aa50a623f02265c29909d215e40ae446780523eda174c63b1c1906ce2e183d4817b18ec3208e1a8137119c0d9809b1bba02f4174839b1bee382c1dd8deb0bfe384441784cb18060aec05786350ad208dc26644cb8776383c26584c710723832174c39b05d237aa05ec09b036602f41b9836b1bba16b42ff90491c223dcc2dd8e0f05d2382c263801f0092383428d8c4b1f923d4c1588d2b101e3bb4537451b83b21522174c5ff05d1026e04d81b2866f0cdc438409b8b0a026c13a85059c2e13de0828d8c8137161404d44db907204142638d8a81370e6c2ff809a88eb01e436d41b38366119e7008585048f2a5470141b38366091c223ce0b07a304146c242478b9a091c6fb83bb0ce237dc1dd8ddd07a2383c2eb82bb0cfe383431c8e1118061b7c233882f015e2b7c25f8635056215a411b876687a318f4174c3d31c21091e17485cd1bba091c3a2847518960f441fa8d2a87a303f405e4247848e0ba61e78e0e848f18dc70682e7160e312c25f83bf088e28d210fc3bf07a106ce10f8a610365087e0d98505043e173427b85b3048e0dbc693807508960c4426d42478776088603c86fc843f173427b8505043e146c2e685b31dca1d04539421f89ee1d1407e82bb09ee147403d822105d2155c123821e8a3b379c81c8d7e8a3737f481c8d8a866f3e8420c90051f5608a419b8f288a0b007c2828417076e209a282c3cf09f704146c544f784ea0dbc31f863b0c82387470d86731bfe13dc6998075050e0fec188879b18a60ac410544f78c8209d431d8e1b0f16219c6f941b3836616146ef44df89560f120d9c5cd0365136e62383bf0fba1d1423a87d31e9a37f42eb858689b316cc77288d50c5913561df856a87a30f441b041b380f216140d98df9077615ac13a85851c2e0dbc31c863d1c263f3c70a41b384ea161470b84d510ce37b426c8c4d03661cdc69644d98b0a219c6f682751c2e1354527823d0dae34b226ac6390c7a384c3398e14899b3f241588d8509921d9a258c3bf0dd9124e1dd856a88fb18e470244758cbe1d22239c1111af910fe0778cee887303bc64c440b87b235721f7c1a71cb90ec6200874e8663000c1b681a71ae10c362008a40823310042f08601023105ce0828d9480bf00541e4802700063b1c1d8857502e6168402f423f880218042d98fdb11aa10a455f8b8083ff08540ff42118b824332068c7450ea21c1c0e780d0835f000c6ef82651bd906262e58d0480bf14042cc805e82b739bc2ff8eba8233211448681cf0ede0346457847c813b01a42a6855120c102662e58e2880b3172c2e78e4c8007000c01581af0bb20164001802b0f8e0264186405980060144030851d013a10fc001855b00b203440c083d30232056c64285cf1c1e3ae475e81dd0c7214120adc09d0302034402c80030ab610fc1e9811902b6331c6288e1d1c32173c2008b4f1df2232a0adc09d0302034402c80030ab610fc1e981190c02056c10a8401047e084424d8293092a125c146877d051d056e0d88c1b031234340948524823339c46708e7f0b9e04642fe85c680b3034404e80030ab601646f18e2919aa1f340268e4681a3060404e8e5f1bfa3a640688c7302b6173c3028e9d081619aa0adc09d0006016471a40d1813a060474c8dfd1cbe000c43f80d119da38d430290090b9e10e474e409d8c1e000c028809d0362)))) (q (q (ReplayFast.packedGroup 6 0x30fc6e5883b0bfe173431c800709a9080e343805f010a071c09181250bb60dbc0d382750bb6080c160883b051a001c14984c90bfe21e412985108993094c64642039d86322c2e685870bfe080a092c123038e176c04286690ba209d42648125004a15d405c8dcf03ce32c2092c4c900be021409185db02491326343805f010a071c09182750bb60dbc267866906e6069c2c384c9087e171464644c99d82199c1f0c5ff08b9049661f83bd0ba20dbc0d38dcb07c219e40378cb0824701342ed808500be0dcc2648dbb1d520b0411884d3051a31e414984ef0c460f5c092812313611326343804d010a017c0e382751d5617fc2ed836f066b31e427781dd0df61b820e3c05f010a0cd40e3824f02fa39dc160888909a60a340038c67080f0a4c129c6c11a9905f60c8817c849f3e5405a8e76838f017c04283350cd209d40be8da500be021419a866904ea05f42ed836f034e39d4267836f0b8a1484633417d8bb601ec1298a91042605f40e381cf033e1d6c6a6417d84a601ec83d824f0bb60ae4057817d1f690cd602681e11cc9063e31c8dca8123344c0c88d1e810b021413a805f01220cd40c7849d0c76101c2ff9030880f063c24e81051baa0b04269828d080e31020c7c105031e19042ff807910f10cd608285d1098e18fc264849d0a4e168c2ff859f0f923b943df83fb09f20cd480645a38d0e3102264c63f098e04140c7843f8bfe299a0c7c5db06de069c6e94091810a017c082818f093a02440f08da90582134c1468c37080f0a4c41140918a4e078403c836f012230da0c7c1e10bb60dbc0d38da6810b017c0828085093a063c0268dbf20ae1a1c14986f4831f0414042849d009a1a1c0a1c4c31875021602685db06de069c6de405f80be0e5433984070286355c74585db010a0b040c88f95046210dc26985cd1b6205ac3bd8756810b36c474a85d11d1610bc26785a30f461e947728f3d0fea078472d860120c6143c042859d1d2d021617f8085044a063a0a1c6730286101c339805f087e06447ca87d909a604146db8c391b3e19042b3441d804a176c035816d107622ec27f841c88c70094212443f80be101c339846303c2041421f85d11b6910fe33584c91d1e05d421f44c99b6e22dc6d74463816a1ebc0828daf1b6a367c2e8863f0c022aea203c67300be118c2648db104ea3a5c0c884071cb6134c2ff8c7120221d2c37644c99d2a36c413a8e9703c2396c2ff859d1dca0e5426786870c35118e39882c100be19cc0c88f9509a60a34149877b0eae13240828c391b6e17fc23144c99b3e318426484648e6319cc02f827503c204146da86871b3e36dc2ff87258ae230e2335c6410cd510c645e84310c023402288cc8d0c7232220b5c2c1157612fc0998127026205ac28889048e071dec73c8c671cea1bce31c86ed8b9a080e10185b28d77133c2e242c38bfe18046e4417582ea0b0a2bccf9520ae0a4c35d86410af11b96082844c85870b0c73846bb820a30dc231c5cd08c51a0e320863b1cf910fe2178488884b3e4c417883b083b0ae408b42fd85fa17f434142fd990e17fc63242d99aae050e0828d1480bf017c0a186731d05078612987ce8287017c3398a8a81a3172c734405f805a2224026814300be0bf421b802d06da19cc74b8e8b1d2a396c2e5863d01a203bc674405f8286078402f81050ce617f4320802d06da36d46cf85cb01a203bc655405f83c2050c02687d9020a10740268dc7005a273c2e585ff009a176c41e8f25195e017c10a8a05187907860a1802d06da0bf416c81e11d3a39841d9863f0b96034421f41e1820a00b46ea81e11b5642cc2e580d1139e32da16cc04d0bc9050e01685db05fa064412990db084a0af416c862702860c9a17ec27505fa19cc34a40b585ae001c05a42fd805a176c08482b104de0db47ca867305fa1aec7458e950b9618040d39011031e047c0688c710b0233a235dc5db02120ac4137802d06da3e540828daf1b6a18042e5863f01a236cc655811f0b0230e217ec02d0e8e02d67c9825305fa436c05a8b6c8d431cc4732469595163a0a33ac5cd077619d2348c3fb08020d9465245699b0a163c6c5452d8f3a1ea42b443438a5a0d0a347c41b025617fc70844818f3a1ea41dd848121c91a1e1b785208d0b0f7c30080fa88c301e423044b18b9a12c206fc3bf01bd19e60ee8b17207a3f72339c5db0ca5199e64483bd1d25199628786a28907145c0ed821508022754278439380de1f421bac15d0e061a8a19bc7250b7a0cda0dec49b09062d1c1c9411f83ba06f208ec079200d021e2e58ea88077126c08f811d02ca04d40438375007509ce24c8273092d13862cd8e58881f3af475288331b9109ce25f849b0cc9042e2e685cb1d4504063c98b4e81bf07747ee405789c604b402b80df04b6176c58889f91f2a194c15e810b039e070436c81011cca39dc72d8da51cea0eec2678273151a3f72080c05716220af412d85db13f2042c36c8f95012a070415880df081e3a7c75481011d4d103e02b85db0ca63e5458882b113f2070404a82bd04b6042c36c840f005213843338e951b9a3ad475f83bb095a19cc64544ad8b9a12b42b3466780ae176c58882bd04b600a427086670ce720bc08b466780ae176c58882b113f2070404a82bd04b6042c36c86671f2a103c0148c230c6a18a421485a30d2a) (ReplayFast.packedGroup 6 0x2140528d6900be02a46b085db1f2a02d46b98d4b099e180453386371ae209e40e081a7049600240e440a9812202140528d6900be178401680b51a96046464e90d906621b44431876d1ae502960488085021202e405281631b9a06446e18dcf1b4a22242698009187e3f3c6e586390acd029605c8109072a0244042805f02c6176c0b88189024a0b0411890571112134c1488293041200240c681a71ee6025c2e682e3000210bc0b58f0d0e0a1444109804715860fec0528319015106360c88702824b021404880b902c6017c0848171031210bc2e685db024a0d6c2c38349034d04962ed82bd057204942c3829d049618d43148b890c4d062621b85fd03223b0a0b8c5db1d6e3ad40c884371112134c0048c81034e1bcc759416381720424048808500be176c7ca824f1d6a18047c9842f1f920bfc15c882f015e045c12586351916189c1de8bbf0d9a224c6824125870a285c68283fb03860d9208fc0f9056902e60848091010a017c08f81251b8610bc0f084370cd202e41ad4125823e04242e88091010a017c05a8da51b86180421781251b9618dc1ad4125885e176c7c9827906ae0d7408b8c3f077a114c415411f82121744048808500be133c08f81250fd63b940f08437157628ac2ce818d07f610040dd8d07027708b41b24125823e04243348091010a017c1b98bdb03c210dc306411f8212133c2ed85d1012202d409287eb0f3e1e9479287f5103e3f2417f8293056206840e7811f10d6143c28186c504961b8c0e4800702c5047e300880f023d049604280910212133c40f82930bb611942318c80823f089473a41098122021402f8109023e3aa474f82c120ae22242698291179a0a4c0048c7905ea3dcc15d80af0c120ec484283fb059e33ca08fc0910212021402f802d1112047c016836d04ca39dc08c80ef1a09047e01688891d690426048812500be042408f8eab0bb6078409d80090bfa009419a413b8bb63aac31e85fd027620ec15e82b9053a0d5c08b8c79066a172c2db87c082773aac31e85fd1d4e04ec67985cb0fba0acc20e8c78827739942ed8eab0c7a094a092c11f02120db42f08123834e048c132802d06da03bc0c6802d00be04640488085086e011c681802d0cd206240e6868d0fba086c3e983fb0a8e18bc30f90a30be9048e048808504ca10dc01685e106da19a402f909b01de337c32485cb0b65047e0848091010a3a7c1b685e10246069c21b8e6d005a17841b6811f13e608540778cfa823f3acc21b8e6d005a17841b68eb70cd22f6c15885cb023e079c640858119f5048e1328e9e82130244042805f0246176c0848125027600240128601066904ee02f80850122048c084812505fe04ec1128ea68277176c41d82b9056218047c9882f015e092c31a86270db20d62092c05f06da00b408c81c710c5042605a8e65024a218c05a90730bb60424158802d016a109408f8c66824b176c431802d016a16b4839868d103e0a4c328842518cd048e74f8123024a436475941258bc20424158802d084a047c64041238bc200b42d690d91d661a3440f82930ca21094640409180be048c092813b020a05c41018d210c82024411384d30ace307a113c12502e2048c082805f0276347c101c5491a4105c6082813b024a048c042805f02e23e5468f41718c7e02d483a8397141a347209dc123010a4112092c123020a345c016805f010a048c0828d19024a04641b680ef192104960168889024604141018d1e8247017c091813b085e04943008368824b048c09d8105024a134c7ca8191216615e2092c105024a089a09dc123010a05c416084d3051a0a4c7ca81051b9230f4320813a82e30494042864e8247017c08281230582134c444828d001200b41498c3b1f9e0b4c4114123824a04146df805f024a048c119810506da00b408c8170846704940828227032222240168da0844f07846d44123824a021408281231b7105f673886d11cc50496042805f03c204942e884c702fa0d8c2c781050c02113417f82251b4d05f609284c70c7e017c042817d044e041421f8dc8844f176c092805f010a04145068dc50a4e118c61e412583c2017c0428125020a089c1f090bb1b72176c6e082330012009461d81a71b7a0b4c26142338a2e176c2418cad00d609f405383fb083a0d9416f816d045a08cc5db84ff015d09f62ed8dbd10760af415c829d04960724141827d05690f862ed836d034e017c092808503c2041411383e1080e1274300802d0bb6132431f85cb0c8e3fca264c02d06da03bc3254407805a04641b680ef19650f861138085024a041431f802d06da176c6e480ef195e094e2e581e6844f07840828da104070784092810502fa4364016836d010a017c6d3849d089a36ac28b80ef02a632a20bec08503c21f520a1c1a702b504962ed805f1f2604140928fc905fe0ae44178225022e0b4c0a18dbc824b04140f0805f010a0db4016826f05fe207c149817d024a04640e3c0ef008d04962ed802d084a089461e81251b8905f640f829305fe176c0168425044a30dc6d38125893a089a091c02d1112371a042c05f010a176c02681231ac204946b982c109a620ec1468c2d000e101a092c04d1ac204946a583bb1a3614e41f08d74824b02d40be4123810a017c0e38123024a080c12984d31b99094e13a85db06de069c6e682c11b9e)) (q (ReplayFast.packedGroup 6 0x1e9c050406580be029403380651b0e362c2e883d303c216146c68d850d1e0282032c05f014a02d4032810987a607842c2868f1be637c434e8dea80cb0f4c032842f03ea16141e9868f0ce901962c281f50d1e383c0328e10816b017c03380b503c237b205ac05f014a019c70a84cf0ba202d470586010fd620dc51587a30a1e0fec2008ee109d102d602f80a500ce385426785391c2e18f421f40a580ce017c0528d2d1a4e017c0018d290b0a34ac7ca8d330582415c3bd88871a5e12fc29940a5816a0b04033805f20ae22242698291041200040168e03110e137405240b580be019c05a8df9032216146fb842f09a6311c6f38f951bfe17fc3bd81091bf502d602f81911f2a019c05a8ded0b0a04ac07d8dea816b017c03380b50c0210bc33a84d3016a18042178f951c2e31343bd8e13021318e425840b59f2a415c10480b50b0a385c2ff877b1c2618e443c40b589a606447ca8e0b0d1e3844625877b1c1a18e42e6855080cf017c0338a97020a02d40c88f951b0236346bf86410bfe2224003810910f23612084c42f06d102d608286d11b05019e082805f1a1e017c27d810900be019c08281e11b0a35fc300856880cf042402f80b5020a36040f0868f0bb6360c6c28d8d06da00b428b80ef194a10040538066816b042433985db00be118c05a863f020a36146c18d811afe30cc30081810b96276c24e8d88821319cc02f82750212041434385d10c7e078403c8d7f1b0236342ff84d51865042602f8085809a2a5202fc05f010a415c1608887010a017c82b820909ba0b0414884d311120004052c11909220292054c6391ac50216042805f000619cc1e9858503c2271c08481211a32345468b8d1f1a421f342e8863d19221544054412180be021433983d303c204242ed858506e204d40928d6d0f9a32840d381210285049609281e1138e133c5338307024104960018d65024a357a09acd5b1aba18f40018d5303c204242c28d550ba2271c1b881350eb61c1c3fb8439004a159c61341098b0a271c0018d451a8e353c0848d490ba215442e38c250bda325a0a1c1450b7504d66aa840b1ab504266a7863d1aa102a62f68c1e810b017c001808520ae222416084d3041200041488307012e221c3738119053202960a884c4812310f464340858122017c04283d30b0a19cc0528307069e173416180a8814b19cc02f83d3012202142e6830702121804217866f014a19d406540a58cde10bc052863d0cea3a6a084c3070b0a07d408481751d1e045c7dc410986e2176c2dd83070b0a133c04681091dba16cc3ee8ee11dca3c947fd87f700ba17b41dd8e8d0b8a31ba084c1f50bb6000c1b885ff0f4e050c20785c50f4a042464341179d7218e475e40fb885e19d2054c66f0b6619f46d7409180be024416090570152017c04882c1010a415c7ca84d30322161407d82090526045c18380970dce046428785cd10d5046624b81150d45045e0c884d30d0103ee14982fd08ca02a625f88868123017c04283d30b0a07840488dab1b5211346d185d1014102460f0805f0b0a021407d8091099e39c421786730cea397a048c0850b9a03ec0f0805f0b0a0f4c0428119022e10bc3f5886b1dca143c24b849b157602a40198245012202942ce83071cf9045e07d81e100be16141e985db010a39cc72c81170c5904662ed811910d6143c7b441199ce639c422e83bf18ca0094173883b0a3e39ba07dc1e100be16141e985db010a05d4267830701f6171417e8117804a20ec15e82b91176045a084c7f5004a1a2440740a99cbe167473040a58c6e19ba050c63d0cdd024667085ed18d1021602f85db06e2021405280910152415c08487cd02460c1c04b8bbf060e415c04b834105820a4417a888900020824269814f0bb60aec0b680af038613140ae908501421cfc23682ca82130b0414882e320ae0a4c0fa80031f2a161485d88890002134c63b8341078607744118623069a126c09a8b048153000c0b187cd19ee17b463e801702da131424d882305261dd41464091814a021402f80030122046482b84d303220a4c63188230762126c05c8cda814b017c001816b1f2a021408480a505820a44171905704120a4c26980a90c020c1c1a086731d0a31b404b86390db22efc54781dd0eaa0d347b3816d104a1aca0b5c05f010a000c3398e8682c7000c2c28ea28213000c08c81910211046600181e11cd102462c2800302fa0644751408580be0f4c0428119012204963e683710006176c091806b0bda19a400b816d09fe131425584cb093214ac14586eb04e218cc44b86248247011c2dd409187a619a400181230bfa18f40f083071cce03443ee85c705660242091c00303c239aa08cc08500be0f4c08c8003014a18f400183710b960f6413d875b0ce633942f680ef002e05b463684c5140a2a3c255821305260ad414682c91059046600181e1021319cc72b40b98d3e1252042c05f07a619a400180b90b0a3a9431e81e12176398c1838ea102161f7413d82b3010902e602f80a9800616143398e80814b19cc74440918006336c2f68c62810b33c42f68c7680bf02440528d1b012202140528d6900be02a46ba80b9021235cc0c88d4b1112134c0048c2d077a3f3c2568d70821317f403240b9814a02446b0802d111202940488d610bc20db405480851ad2048c6b940a98122) (q (ReplayFast.packedGroup 6 0x145c4c9414d810a06c40a683df0302026a0a6c0490a0a1a3c042801f031206342e7814d1c06361c3a48ee71d9e1f9442c8c4d0dba1c6410f41919ee638520a6c68f069606c40a68517013505362e781b1013606242df836b1ee605320c6c01f010a0dac09f418b9d56373c2f38ec2814b06c42e980a51c0d05363d087bd1dba3cf40de8105029a123a0c4c6390c82384a0c0c01f21c105f62e985d51cd1045e2ac8084819317f4064404586d60112046c08d022d03462e680d082e3000c593415b8d0a056a0a3c003028d058e32a808482a30abc2c3409d801e02720a2c0171609049602b8dde81d7138c031405f8332017a02bc05700c502d62e983d8810b021407580b507a634b2075c085024a05140428d3301d602d469680031a520dc47e78d310c7a17fc0318d230baa3ee4693414581d6021405a81b31a5903ae04280eb024b0e6c69240eb810a018c05a8d2d01f6018c0428d23016a34b40018d290baa34cc2ff8d2f0c7204943a48ee711961f4c77c8d270a6613641dd84a7097e0fec6498495028a0d0419280eb1a61049604280b505b634b2090c5170bfe19043a287a109d61c1c3b8818a8193190432e40b5952e021605a808500c6377c0b580b5010a03247018125010a02d470b80631bbe17f409082250b9e1e2c17d8dec82430e6c05a80851c2e384c31c81211bf20324701836d00c6377c6f68151189a009c07785d91986173c11f4151816a02140318ddf1c2e17f470986391bda08f42bb4121816a03240428e03024204960268e0a82430e6c04280b51c2e17f40318ddf1bda0124709863902410216031808514c104662df8150810b032408c8085141a049470485ff0b9e1e2a0a7c5c3061d04660c080858232160c042404581de2084211816d00d6028c02283648233032408c8e05010a09d47008de90c0218ec090c5cf0e6d0466042827507a202142c1818d0d36018c08c81210b5e18ec0a78def1bf633143d9848d03b5048608c869b0b9e0624186887282330214035816d0999033627f81c2810b173c042811909ee17f405e80cd020a36041868ca4819b033404284f709e20fec1148364819b021408c84f7017a17f405a8517019a058c27881050241058e2c98de702a632ea090ca4d04261a446c040cd8bfa033208cc085017a0e6c20d81191be608f45b78b730e8a29347718f2f1e9a0c141348a6f06520b1c7d18788823302140908118819b13c41fd80cc82a3107c25c89968243007c2ec85bf061e17f405e874909e21f941fd81050722102419283b70c5e0ea4619411981922a52066c1051afe0d941098a4c810b0f4404280c9816a018c06480cd1bbe05ac6ef85d5072a385c04d85fd023237e41cd8ded0e123b9439d41199c2e17f421785d503dd03360318a610192033450683df0baa0e6c34781210f1637ca066c3950199032605a8063019205c40318a6102c6018c0be8151085e175408c85b10c7637bc0a786cb0f52121c3f541198baa062408c818d8c020d2a0c4cde70c021cda0bec0c904ea018c0bdc1050675058e06480b500c6058c0b8cddf02d709d42b2416381920e5403181631bc218ec2e6809b085e160c6eb860108e5058e0a88063019209d409585d5079e08340b18601218e37c426381eb0f4a1a343fa89fb0ced058e21785d5091105462c180c882570e5404d40c9872a02d4031839b0192050c095414f9bc203f46f7412b829e1a3c095414f8baa2982095c0bd0e8a3d34383812b1bba20fc6f5412b8e8a1c1c7a6842f09d6379441f8df28193377c7098e171bda175431c85ff019104862ea87ca823310bc1ad40c98e6e37b205ac0c903660f4c05a80031c1238141cd8de9000602d40318ddb0b9e048205ac0b507be000c066c063013502d61cd80c900c60f3c06680a501f60f4c34780b5023219ba07dc003013503360528dd71bba180445a80cc819303ec00180c9024b0e6c6f440fb87a6018c095806306e204942e68f73000603ec6ff902b0c7219bc04d414387be026a07dc063000603ec04d413597023322092c063024a04ae1cd80030836026a092c063014a0324001809b0cde0e6c08ccdf30c7a37c2084c5fd0cdd032603180c900060dc47e781091bb638142e78119024317fc31c8736821303241b88f730bae000c2e6810910861b7c32b84bf09ae10a40bd83a10c4e1e8c11b8ee1013618044358733040104261b880c91ee61734001809b0c0202d43378de50c720842064c0030192381c084811987a63822084c0031bb6174c2ff80fd07b2026a075c62f14e903360528601016a19bc6f186371bc103260528003013610bc30080b50cea376205ac601085e155a052c5d50ba2378a050c1051c15018e339806280cf167c26783bf153901960758e1d0c723862031c05f00ca019c69680031a5202946988d0f099e078469383d30b0a34cc347806280cb0194033805f0362028470181af0142019c02f80a500ca380c0268e0b0c02385405a82ff1f2629ac45d8225015e384c12581cc816b0284033805f014a0194701802d0bb220ec15c82bd1176032413740a180ca017c00180a103c237a2050c065014a017c0fa80031bea000c2c283d32176381c2e5800307a6382431e85851c021f7477c87d7197e17b400b816d189203342624065814a019c02f80651bf236040848dfd0ba20f4c2c28dff1bee) (ReplayFast.packedGroup 6 0x6c407d80850baa0c8c45d8189015e091431a824d0f1d080628e909c83db3b4c100419b85d2382a0c4c56b18a5044611e8a4d03363cba078cf250301036e04e811701b5038645d816d09fe02bc0e1811e81b70184042877705b2354c06d85d500c2162c04240db80c2021430282990b7a0184042860503620a64060c341018102ae192863308290276055811703121a5404e80db06de1754056830500fa2fe40f686050c822f4c5e78db704d631d206dc07506de226c18880e0813b03c43ec80f10222139c3d786050cd6090419a8bf9013a21b428b8e9d043e36da04ec09d01b614ea19ac6050cd6041442b8caa848304143928db4822303c43ec80f1060a04dc088829105620b1c12041118482175417185d70c0a04440908db682230b8c2ea8ee313c6044209bc605026d0c1630281370baa0414655827b1b6d09062ea81ed8a4a2102078ce8b048203c40f686051d2e3a5431e8db1043f0adc16341ed8c0a3a5c74a863d0ace31c2078c0f105220ac40f6821f058f17543a4874d1dce3b3c0e789c521c608dc1db86a8843f31c40e9821e83db1814112875681e307b407882e3058e084c15a42c783aa27ba15fc2b1185107b62ea8c710a4a31c40e986050eae3f3c638806103620f5c0f68860848333a410a833505c607fc3b48f2520110386674821518e2074c070821f8baa0a3c35c82908313018408b80ab1bf2018453940bd831202f470b40ab8156087c120414986e20522159c1d3187109060d880c08157087c08b832301560c1430280cb00c206c412085250e9a31cc15b8c388197032c163843a81570c140308dfd1bea37ec31b87490d1a202415980ab0ced0ace03082b71b0107a61598eaf0c7a3ab2094c2bf0251052625a82a90b7a200418885e281ab0aec1b8858900ea14d414e88bb02da12644068315015e057426b80f301a603540f48148869f01841a6c3df0362026a10fc3d3043d0cee214865686030dc4180421f86e23f3c19d83cf002e0dc47b985d700ba004410f433b86760dc47e782bb05860d2615d88bb02da205219ec3bf09590cee2eb865306e23dcc0238fcf06aa087e03081b10482087c10a834d05c60cd614882b120e1087e0308df51bf637fc62385cf0c72087a198c48d1e29036e03580f10046114406d40338f0e00ca194ccdf080239b218cc5fd0a2e21d2189c2fb0cda29ac19e430f85f601dc0b0421f8e8a087c3ee43058ba6175474342e79d9e11aa129c63b1af1075e31d86010b661efc3a2849d0a2e13ac8068105085212fc7f983b7075a0ebc0eb825285bf3dcc68242d397fe0542167c63b0c82342a165ce5f1b3e1b7463041298252342a163c643058d0afe31c86371a1900de72b8e5f1b3e00dc72e40f9815e03e43ed429d857e0a72164c6b50c550b1e31b80ca8587175c15f86e915bd0ace31b86391d610a7617a82908533357431c8d58815302a46b3428b9cd618e4733427d9cc218e472e427998f618e463f421f8e921f4c7a68ee7043d09b61d987a71cb109a66db85ff1b3d09968548da2829b399473a814d1b4908fe082823e84a7276c60f424f8bfe183a125c04d1cc908fe0268da084670eec6e042318a2e054a0edc8d51e1e100459a81da82bf05840af8071177d053605f8e76827f1724784412b8802011a08bc2db029a18142ac808506d6007c08b812b027e380c31d80491c0904ae2e785bf04de05343028559010a045c42d814d0c0a09d47008de90c021d147a68605010a3f2442c82b10ffa312208bc117029a18142ac81b10256012402d83cf0c0a041442c8d8b1b12146c61942279c1e18046f84117829a181408b421b88fa38220a6c2db0299082673986391cdd080e67c863919e9079e75586391d4d07360e681e6831f063c6e741cd8c8218ec75d41c98baa162a0c0c1d50301071e3a28f4d206a1f3a0ddd0811b8105361cd814c835f01dc3e782fb046e083c0da8213147105362ac801f032a05320c0c1a1074a1e020a6c181009205342df836b1ee606bc0ad843702ea07540dd41af8b7e0dac7b98181029a06bc73c8e6d1cee075405a8f4d039106be0a68049030207bc2df836b1ee6007c0ea85cf0fba3c943e981c7033e084c0e683fb09e206ba0e6c5bf0c2a10220e3c5cf0e8a3d340ea81c6830311d40c041958dae11820c0c203009205342df836b03623dcc0a88181086e01643a28f4d032a215c6148d05056e32c20cac0490b7e0dac7b98151036201640e687dd0fa6075442b819519e507360e682ed0c61060602485bf06d63dcc0a88203029a08240c085ff0c020c4c0ba41818b9e01242df836b1ee6054400f87491dba3b9c79e821b020a215c0c083b71db632d20c0c40907f632dc0c08cae843701242df836b1ee605443ee87d3003e075442b819519e233e467b8cf509e2112437d41958bb223a41fb84fd09ca15ec0ca4209841217fc30089c704ee3402104c5bf06d63dcc17681b1094607543a8874d19420adc6484203840e12dc4108423009216fc00f836b064a18cc0228f0717f20f6a0fac6410c763aba0f7c6831cf218e473a41eb9a0618e468341e79d6e18e475941cd839a075427a81c0839b1f745268f250825072642f8da4838f36ac42f8e7e838335c431c8d74837b36847338e65210239a20c6c5ff031a10da0ddd081089906be6d1826d1ce1063630085e48303))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c030884f14fe04443184047808602a405280030c0a0db42ec8777034e03e2021c0a50056010c1b685888087029405480bd008602941b682f0808701343028043008e04142928c0d061a30f2023c105090a190465b80bb01fa23541bf8dc907f62eca021c6050006011c2928042808f00ac3028003008e06242d3811f0bba15b2023c60500060db40e988510182011c33482de823f000c60b85a71902100405d85dd121902f605480a506da02f408f8877022e04dc2ad8605020a36dc15987450eb63cbc0cf823d03ee01342ec81211aa9047e05280a9017a1a6c08f8215026e1fea08fc69b02b103ce0d38c9e817b029405480f3017a009c1b6858081e71764302800306da06c408f869b18e22c340e980f31e5d047e2ad80bd817a047c2ec8605000604a413b88571aae053c07c4129822e33a208fc0030bb218141b683f7017a0f24674885701e7069c3ab40bd8006181408b8ce918e208540e98fd70ea20ac43cd87568153173c052804d0152018404280a501e6156c05e8061010a0fdc1db85d906da047c0d383831c19047e05e80610bb20db40d38373010a0fdc1db85d9005609bc09585b30e1623541ce8376817b0dcc03080850bb20db4094811f17f2069c04283f711d213f400180bd041a0d7c1ee41298bb2000c1b681a70335047e2ec836d034e018404283f7076e000c198821e81e702a4030811714e502a6052800300c2382c042802b06da176405480f31bf21c2c2c48cc281e70294030808507ee0edc2ec800306da0f2462681d9034e384c37d85bf032102a603085d90006382c1b681a700c2000c02d80bc814b173c054858b014903360668364814b001403080a5048d036e0ed85b2814b001405480db0b0a0184042807106e20c4462480f3197e005c0b684c50936097405289da81e7018470081db04fd02a600280db015203cc302811f0c82183a08fc12906de181408f85af1d5618f475482250f160b8c6b08071062231e40e9813d04ba33ca094c6050252183c75541298c0a047c11282e30f360ccc15885af0f1618f43208ea91ac23a7c5f0886f117602bc12f812919e6005c1a441298b5e085405d84010e0a42ac09e81b90e46022c28981d1047604c208fc1f503cd03ce03082468153001406d80f3009618142d7811f025202a411e878505261bbc0a082788253181412e81e8823f181410187cd0b0a3a9431c8ea081e70014025806107a6086a074c06f02da14d41ba40c981c200ba048cc2d0ec6305a021cc1704f63232002c0430392010c00280db00f202443cd82b101921d946144091917601e42c2827506de17540a882bb012205b427f80af01d203e411e87850526095409781890426047a074c0170622187407981890426028c1fd88808123161413a80e9012203e60e0864104a5024613a836f062202440c4404b8f36012c40085290022117a074c27506de17543c28293025e085409440c98baa0bba060c5430c8218fc68640bb8ede1d643fb409183a601d413a836f0baa1c9c3ac8f5f0251010e030834d000b036c06480050392181402186410bc9010e05d86050baa010c3c5806917b609746b44043802e18142ea81cd011a0dc415d809117f2010c3c28293054204bc109829d02da03e2048c605039a005c04881d3077a05b47c086ad098902ee0d880bb0f360ac442380c08097089415484b5034a012a060c0c119f502ee30285d5039a02ec10a865903a6024419180e9008502ee680863919f9010e6b586391add001606d80c901761e6c158878101761e6c158818f017616f43cd82b1055217543c58605000a010c00b816900d235d4616863d1ae63dcc005c00b01c101a615483c6808702ec002879b056217543c58061117e18c483840058f360ac415486050292001400b806902d2097407085a6800b1e6c158822505c60aa400280430c8607542be907104ce430c221813d07fe10b427684a515d61f0c1fe40058c0a074c0b4813d000a3f3c2a1414980e205220c7c5d507760b9c614416983a60ef4880884c828301ac070c0e10536050441640bb81760722098c30b02d102ee30285d50176190431d80fd059e04c42458d788263181412e82ae81fb10043f640bb8c0a17540f588bf038208f421780fd0e121ea438787eb017604c40c741eb8c0a22fc0a8825d0c0a22fc0f5821508023e5a094c129008e3dca0f6c5d50776075479585fb06fa0a4c84c41898a22190431d8c8e8193036c03081b10192026c2de8061010a1e6c15481890d9e21943304189844a1e6c03085d505620b8c0f682370362030412081890b66153c7728245020a1d046c5424580c20a6466142418312089417180850bae09742a78cc90242330a0c4c79b044a0ccc04282010bae0aec12e818908023e24214862911761eda060c5bd0181062666186411991032603080db0312111c06d818904820324030808510ca17540d8824d061a0914038881f1f9205b414d872e849b018402d40c9848206242ea806104d6153c1268299058638640648e1c85870e5c2a48e1a8533018470a82990baa1d24030865f18990a66030808509820b1a135c0850a9e093412ec01700d205b427f8348849b331466180c9199109166628cc7072e330a120c18900c2021405e8865041b083412e8e14843f330c31d8cc4831317547dc83d300c2019415d82c30bae) (ReplayFast.packedGroup 6 0xeec73240a980da18142e481c7017a02a405a40bd9d5617f474f40b58fe21e740ea85c90776182c1be85fb1d6a126c4eb8753025d02a60ea875b07cd01ce1cd85d70bb200dc040800500b601b40ea860500e60eec05480c1031502a61dd81d50b9239dc0548f2b0cb61d4a054cbb1068a190c14980a90eca02f2054c3bb1dca235481f83b906c21bfc1be856308aa10141f240738c0a047c755406d8c0a01cc7548eab19e60304732806d0ec202d419b8e9e80e7075430285c90b6a0eec2b080731a0e03042fe8cdf01e633ea039c3bb03aa1724039806f0dfa1d647d08603033d01ce1dd81d50c0a172421b806d217e1d8424d87a90f3a1fc460285fb025e3ad44eb875280b7001404080610bae16e4042805b00fa0804039853080fb01840b5407380c2001404285d91c06172470b807d00e601d424985ff1bd901f670584410a9d016e2eb80050102018470a80850bb2380c2e48c4d0cbe1e542aa83fb050e382c02d820108821d22002c07d010201842ec85d70bb600141d380610086180404d4005815201f404080370bb2175c2e485b5023600142e483bb0f360ac461482210ec900163028175077607542b080052135046e04080a900ee1d8424040a980fa020403080370bb2175c2e48e070c0a3ac40608e69023602a4751411b80c2381c30285a91d62030473485fd0e8a0c343b0806d19ed01f62ec808102520e6c03e40a98c8a01ec3b0879d0bae212c83882930426083c87d862115c625e41fd837f093611a4170811a80fb04c409a80a90b9201f4302823f217504d60988605049e0292098c0611bd2029403086010bfe380413a8e088253020403080370bb2176c263869307761d047f3879f09363c943e9812f0252026c01a841a825f172479581d5052617ec345846882531d043cf8ef9077601842ec85db010a05fc09482290136152409a412980c2216c042412180c217642ed8142823f03041254111a176181470040a980c237a43028e6a8103020401b85d90bae176c0548111023e0e6c70f8e231c520eec50686ab082d047e1cd8e20822317242da81111c7e38e431f8a0d05521e6c112811f1dba390433082e31ece145c3584111820a047c0888d90823f283416e41118776041406fc4171b3502a604081050bb6364404081050bb2176c6c980df010204142ed80a901f309d46ce40df81020414041c5db0736363a040c5db0222176c2ec8e3b1c620eec2eb8e4d006e020472186010106393c22e8d968107283401b40818bb6176471d83bb0bae39342e480811c9e00d424d80de810318f42ff8079092501ce12b8f3b0102112c04180230e7100de2ed803700e638c472580f91c86176c2eb8e4d0c6e176471d823514ce1804088c39b1c4903e62ed803700e638c472585db0bb238ec2eb8e4d0c6e0e6c71280f90bfe09d472740f9846a299a039c03700e603e42ed80fd820a364207cc39b0bb6272431d849d0bae176c2e483bb0cfe38a47f985ff0c02395472380df8bde20aa039c5db006e176453d40378bb2018403980371bea181474480c10736395a01bc07300c200dc6fd86051d3603041cd8e5c806f16e42eb85d900e6037c0308037010a37f428d82f1188d00de03980370bae181474e80c10736397a01bc60500e61e5c6db807303aa175c2ec80c1073600da06fc0611d0637e474a8e930f2e36c2039c0610bb2175c2e4807301be3a9c75f8e13077618140ea831b1d82030473a80f31d6617f43ee87490fa6400206fc0730bb2037c0828dbc81bf01842ec85d70bb6037c1dd80f9010a386470d841704ea216c86340f9877618140ea8ec50bce374a06fc06101be152407c81d5013503e63a0879f1e4a131c1dd8061059a026c158852e81bf190403085c91c32030473d80f31d721f2c2fe8d770d6e1d12039c073093a037c0ea850b03aa17642eb80f9018217642eb839b037903e60ea860503763ac206fc49d00c217642eb808501be381c1a98c4921a23d4a06fc0610bae0eec26d407380c217642eb85db0b9216e403980df013618140ea83bb031603040a680f31d6a1e5c6e140f38776172403d8b2481bf17642eb80611c0618147558ea91b76146414980c1051e0bec732407380c2016c0a880731c063aa475581d507b23d3436a407380c2016c1dd80df00e6128424f80f31dca23545c080f90a62021207cc3bb06c210ac81f856303aa433c37d874d17f62ff409984d081e70f7c03087ef0b6617f42208f031d8501ce1dd83df00c220a43ca88d51dce16cc39485fd086e11046ba8073217d037e1dd806100b6037c46a837d00c2016c06f8ee50776235460287dd0fa63c943a480f30302313206fc3df0fde16cc2fe8441191a037c76140f380c2197c14a8e1481e317f411840c18bfe010a05ec2bf051902a632085ff0b9a0eec3a28ff30e0e126c24e8d99044a0aa43cd82e3032635f43f181ff194d024e1e284df095e02c42848314812322946a6407d8c8203c441e40478c7237ba021c5cf015202f40528043008e013403e873706da024443b807d020a149460f409180fa0244082830d1a3102462ec860506da328c64d81d701e501f63bb86410c0a4072023c0a5009a011c02180a9017a0294176809100fa1f743e987451e9a16cc38d800300d612a40498c2c8123000c0608091004e17641768003193a1c2c6b440c18e8a)) (q (ReplayFast.packedGroup 6 0x2b401780510c0a01542ff823d020a03fc1028117042a047c683867b009101560d8801b00620134056802f040a045c02680510c0a161402a81050235015602a853d0036039c02881d30b5a0ef4429803d02661c543cf888280ab041466f405180a201341a7805180c20214050860100a2023c096868f1bd2045c4328054811f0184097405180c20214001805101421804030808f0259028603081b11b0a03ec050412f85e60212096c0611afe17fc3008d8d04ea3612094c01b00620b2a088c111024338e43008e20823f006c2ff8d5d1d120c7c677411b9cca17fc7554119803600c42bf85ff071503fe00d85ad0ebd03e600285ba81d7170407540df9c9e17f472140cf9c9e17fc71240bf8d560b74711409ba162389203ec01b03a616b40d7406d8eb21d9453f81f90369014e0628e4e809333e40018d06806f00dc727401b87360124029801b00c209d4302808500da380462580031c1609bc22783f711d2410482483b7079a12fc3dd881b0a1e1e5411585451c1d01b602480530036018430286011bd2000c1a5807c8093014c00d80610c0a02140d883950136180462288650c0a06c41ca8061013618040248d7f00ab18140308275044e379c1dd80bf1ff6431c3cf80351df2236a024c0610c0a2164042401b80a6018400d804900aa000c036868f2176037c0ba85d7019d037e1dd80610d1e07542f3844c819f07542d683bb0a5a19343ad8f4d0fde067c2ca85f913ea099a040c3bb03aa16b46a686fd0eb63d343f78f2b033e16540db85f70bf20b14133830904c20cbc22c80fe80db161402ac0490036014c02a843700f210dc12580610d9237b202ac01b00c201b41b78055188a021403a831080ab01b4024801b00a6015411f406d80361b92024c053009201b400d80530102045c63040818e8e00540ca406d80a61614024401b8bfe014c030801b05fa314c0268c7f00da015603c86c88037014c00d8055000642ec030868f0c0217fc08b88bf1d2101560c6801b8b0a00440d48079200e01e403080850bfe045c02a8d21047a42e400d85ad04661bf485e405580f2018404285ff020a35d474b873d1d55014e029808100aa02a604a806280ab014c1a3808080a7020406f8053004a02a40f180cf057a015487e40a9815217f4300805700c617a40798e6b1cfe0c1c58889f90ce61a1415881cf0b363982029c2fd01e600267c9805300121a9a075c1df032e0ab206fc08101be03ac08c80a901f242ea054c0030bc202a402b4119804a046473885db0152015c0318307107627e473786730562073c27040cf8b8206740cb80ce823317fc01285db0152015c0318735107627e433982b1039e03e43d381750b363aea07cc5db08c503ce1e9805681d7020406f82fd190a176c079805700c603ac39a80d7162227e463b8c830b7e0ac40e7859b18dd03ce2ed8c850b8203cc3c885ba81e7176c76b8c810b8203cc7668c6e81e7131c1dd867f0fe6114c64140df8bbe03740548f9505f903762f48062815317041fc4081815218040408c5901ba05cc72140dd8c020b7406e8e2f1e3e12fc596849b0006055471c40dd9e3e2cb429b832d071e1b8c17f86c4810302a42ff808104ea16147274081810202a2062c1051b3903060418e30815302a42c280bc815302a405ec05b1c4902a671186ab0152387c2d680031c420eec05e8d350e521e7c77c847f06f902f61b88c5517f2000c71080a91c3e388c35583bb199610045c087951dce165c25f88431c523fec6c740a9813a0b6c712409d88f6020e0028652810317fc01b407b825a018a03bc00300e710dc0218e7880db045c63a4049822e09b200dc1171b6d00160028117003500de08280f88037012400d85db14c200da00dc0050bb600dc03b806d009205ec08c801f0bb216e42da801b08221b6c039882710fa01ec1ed83a3071a072c23b80dd059101b603680770d3200dc00285d70bb617242da8105013a020c300808110420edc06f40818152007c04040a98c7e18ec728409d80ee1af400240818c0204e440e8745042a02043ad87071db2068c0fe826306060cac121877905c90206300875080ef00dc2ec85db14f6001423a8049006e00142eb85db0b6a01dc040809d098e02a46f28c5f0b8a394c25d8388815317f40828571186902760828d9a810301dc01b80050bae176c2e480811caa1f2c42c8d40810301dc01b80050bb604146ce8105116e21646884077806e176c0b940738822209c43e83430a461b4c0bb83f280db17642ed8a7b006d016e0828d8e8093156400240378bb600dc2eb8e4d0bb238ec00285c90b7216d402d8e4300da389430080491a7a365c03983bf18b600542ae407388ba3fec7278ee50b3e207c1548e4a8093180472680730c6e0124725406d80ee01b2039c42f103a12c400a8c5a80db00dc2ed806d05ae393a036c5d9006e175c2ed82351b2e016c7218e4d1c7600142e4863d0bfa117455d83bf1a7a1f1462d405b88ea001201bc117000b02040308005006e37e43028e9701820e6c72d4037800a020402d80370c0a031201bc5d9010200141cd8061010a00dc6f386010139016e0408005073603043a14037800a01840908df6800b00142eb808100b618142d885d9014a0e6c84d400580b602040ea86050bae176400280370b9216d40368073015210dc2b08857016b) (q (ReplayFast.packedGroup 6 0x1ac0b684ff06e203bc061856e81d30064142806281ab12ac0b6806b000614d4074849901aa132a0a6c06b0006398c6f5867b01c231920a4c0030179050624e812f8c7603aa006c06b056a01040064109893a04ba061c8bb11b20bec14d877f018503b671580bb1bc900f601e8211007a14346f0406d8a56060c7e2403d829206641cd8e2700da38cc4e48e4b0b9a0eec296871d0eb6042400787cd0282334c21780510016317442e803d01da17e43f780170c2d04264e485851c9501b6036836b0b7e3dcc72885d10736389c2c2800f07a6394c42481090ace01441fa8c5c829704d405d41499c7a000c036400980120602021c0090085036e00480da8177002405d40a580120292080c0090201050e004870a8283002433a413d801219ba09cc00908b904de0048670826b0024324413380120c32098c0090f0104be0048152825b002478a412980121c7a093c0091069048600485c6823f0024292411b801243a208cc0090709044e0048ed8814f002405341118012243207fc00910d503ee0048efc81e700247d240eb80121f2206fc0091e4103760048a2a81af00243a240cf80121e82062c0090fb902fe0048edc817300243f340ad80120fa2054c00907d5028600483ec80db2724725400f82e6390c036800f1c5d01b60b982db1c85003e0018e3900963654007807700d9003e722863b0c72390c1e98e488017002c5fc400d801e002c0064097812e29e42f88a54812f17cc3fc4055853e0a9c04b80550521019e00485cd00cd0276152802f8b8200ba04dc0090b65024e00e85c10556065c07581aa811f00247e8408180121d22028c05111cd01f6004887880f701ec028811700fa01ec028407d80fa01840428003036242540ea808080fb0024021800300fa351a040c061010a19b435c88d880fb00240308085008622fc6a24055862e0ce40ef814a80a301540018d3900fa35042e880511a8618f401f407d85b634dc0288d4306e201f431c8fcf1a7d01f600180771a710146028807b8d5e018a03bc5cd007d014601a805100ab0b6c69b4051806a0154004803500a2000c69c833b0ce901560f88d3a80a3000c01a8d391a82174402a80511a7d015617b80351a8234dc0048003006a34e41dd85d10ce214dc1394051806a18dc01f85a51a6d00fe0048fb8806b01843028084805f078c814401b9b26041471d40098012160c00d4009801201542fe83df005e00d406280de8013006c00480550bfa00bc001803f03c2390201fc113003500d60f0801b806a006c02a85fd0c0200fc0288e78807f002402a83df00060f4c85d4035803611ec03080568037002402a860107be00bc6c781210006041404d400980aa1804017801b0b5a00241de839b006a0f8c1bd87951dce0e7c25f8077020a00fc3558f1f1c4900fe00d8009077a015401a83e306f61e5438b85ad1dce0e7c03b8127007e073c082842f073618042ed89f900c63b5c6a540778012006c1de8055006a0f8c1bd87950fca10a41cd83950c020f7c01785ad1b1e10842ed89f904b6073c7758628806b0e6c00d8009077a0154300802f0b5a2c545ca849b0f3e3c943e980772166363c01a85db1b4e12746d28ed7052a35fa03bc0550012006c2d68ac308022c5424d839b0bfa18041ef810500ee01ec21880b91cf101ee03b8b2d00a101de02a8601005e1aac5968e24801301dc02a8601003601ec2ed81e10012015c7ca837101ae194c72f83ef0ed61aec6cf400980ee002403dc07700aa0f7c0f0867304d901de03b802f013a03f203bc0550bfa00bc03b8e3705b6393a03bc077005e01ec0898e3080f70dac2df811301f101de02a8601005e387c2df807707aa389203bc02f00aa180402d405580aa09d402a806101520e6c01780770b0a033a03bc10500aa0184054839b005e36742ff8d8e80db04147214055805e01541cd806d00c201dc1e9809a80ef03cc036c39b00aa00bc00d80bf086e176c18383710ca6056c353826d0786018c06e868f162205d40ee82b10359015602a8c0b005e01ec0b9405588f600bc0828d9504ca01460048056809303f471840319f9e38a2017c117005e0144302801b009201b403b803100a901de01780510c0a01f413640558cf60152036c049005e0144302806d006242ec082807680db01240178061036217f40188111005e0144302800300ab041421b4049805e014402485fd0bfe01f46d1404980a218140178dc900fa42ca017c02f006301f4028402f809a0144302802f006217fc02a88d50092359c143811707f6046474440498062015400d85ad009201e43934055803601440e985ad00d901260288605006217fc08b8269020a161474b4031806200bc026801b022e012472b8d47050e0fec02a8e69056e082a02ac287081a024c082824a8093045c018802f003601440248d45020a19ec6a54049822e00c40248129050e1034049853c8093006c02881d30b5a01d43804031809a00e401780510c0a42e46898075022e0204134402f809a014430281b1003600c4056802f009242e402a8039040a006c0288605022e09a41de8b3303a616b465480e710aa0be401e832f04721c5c38a87530f2a1e7c53f884f20320dec5ca8883042e0b142768541080610cc38840558362006c018804d015a00bc02886050bfe0c7c1028cb6809306c400d8031009a) (ReplayFast.packedGroup 6 0x10600b806100c6010444e89f880830104030806300520dc4233805500be0d5c7c282a305d60c7419088b10a1e01b412d895108f2040c02789f880db000c00381e905260e6c1b8842901421eac7878f25013603440b185c90702048a02fc06100c600a4038805f00aa02bc053806d051e027c06c80f7015227e4031409f86f2055c0b8406d80c2018c4fc800700c2018c014809f00aa0a240368b8500be06fc1938626813f01c402a829103ca071414180a912a2055c0a3405f85ea3e4202ac8890582415c02a80288083000c2c28cf10082018470040418006001c752805f0bd23a8c020863d00060e6c13d8e628083000c08540178736000c23d8e2100c2010416d809f001a333c3e68585002d02ce6eb8df10cbe3112058c639007900662e78018815307ec07140a78492096405740a58b96040204fc39b0006395c0218e2c810737640218de680a70314792800880930af40b74037810608ba019c00d194d008e24e80488033172c2e68e3e802b0034668401380a60dc40088de5027e005471b8037001e003466b8401013e00446f2801300a6000c720801906aa0144217803301b9006600a8e37006e003c0068cd70802014c00180f31c810046008800d19ad004602980031c82066400a8e37006e003c200801107320e6c0764011802a38dc01b800f0802014c0018e41013e00440118051085e03740198120802300dc0078053002a38dc04f837100221f347e58e2a802b014c04f80150006390401b800f00320d54028409f80a600dc00780031c82317c04f8e370366367401e85590736379419e8e2a806f161401b408381063dda051c2250f36064c0258056807300e40018344813f003466b8401077a04b4287827301e5006602985cd0966125400c8496812f013400740839ef21404086406b87e20312034c0571af9016631d86391c9d01260788045800e3902020c1250006376a014c02900c5001e01a858304ea0bfc0068f33141a0f4c00380430c0a32ec3898deb1bda37bc6f3863b0802173c075400787a60bfc7998057141a003440f82930b0609d4007803d000e37647188e1f199a18ec1c087590eaa3c947878ee1018a1be411b85cb025238d2003c00707a60bfc7998057141a00f413a800f00b2003440f8fc90526160c200812b19a2011436380411dfd011636186bf008a184419f8281020d01061e982ff1e66015c506803d001a09d400780070802334431d8cb9103e0a4c40188050fd223543ad80cf103617ac0d0400787a60bfc7998057001a283401e858304ea003c40f82930082015c6ec8e1f199a0e0410a80490eb21d5428787231e1e3b840458089202a1be40b280e5085202cc11b81611a6e001c4a8404180ae160c13a800f103e0a4c17f80490a1e1b1436180410d8e0594034812500d6334202cc3fb07a6283417f8f330b06016402186050b9e1c4c6f68def025e379a02cc81f1f920b445068275001a027c34b82ff1e660fec1e980570526160c007803d0092143c36286c300821b1c369860702ca0454213846f00b2020c09280691bb1020e0358e1f07020854819406b80d2389410a8aa7017501a624e86f71dfd016602b8cd1199a32e424e809714d9012602b80a90f563c940248059070233440538ccc80b3015c09280a71bb1012671280a71c3d011630c861308e22a0a020c2ff02bd00d62df83d50105006625f850f01fd005e00780431cc5003600c80e9006a005c00183d30186010400780690086045c1048deb1cb2398c05285d50cf605143f180d718ca0a4c3ad816700190106846801782da005c17d830f01de224c2b98219040a034c8414017806a03a400c816d00d6011407a829305360a841548017001e010c27f80e11bd639647368e6f015e319424e813b03a6423a00bc0f505520a6c149806b01d200640b6801704ea3e847d58419040a10a428780a306ca0e4c07280c70426070c3788041010a0a7417a82d3028a224c24d81790092014411a80b70e5a1cac3de80bf091e0162024c04302fa02e2022c1170db6003a01ac0f502da01ac14d82a109fe02bc1a8804507be05b40358017006a16440248185045a1872024c5910b323f043864035806a043c0b6806b002e03843d84045806a043c150829b052600640b6806b002e125c27f850f015e131409d800b019100d6150829b02da01ac0a28035095613fc057813b04e20de4295815c806b0514035804501c200d2022c29b02da01ac2a980cc806b0a8414d816d00d6005c40c81450552005c01a8045097900d60748035028a05b403580170b4212dc3ef83fb009205142c8849b02da01ac33280fa806b0f7c00c816d00d6005c05880ef01aa22ec27f80f505260a6c057813b07f600d40a2849b0386187404281d514d900d61ef80b1117601ac0b684ff01ea0a6c0578017021e053430e800d006a1ec42cc85910a761a8a0a6c8bb00d605b427f829b045a02ba07ac28d105a0b543f1850700d603847bb40ef82da160c17d830f112615cc29d854b0a9a1f8c1b282a1043a0c4a06ac0b1022e010c3a340b180d602c40a287e3092a03844a140c9801a02141fd8213044602a2058c0b100d6005c78c800301d20322058c4ab0b5605b4035801701aa126429580b101ea205a06ac01700d612ac0b684ff00060d2426540a581aa030c07480190006003c052814c8187)))) (q (q (ReplayFast.packedGroup 5 0x333a00fc5cd0006006a00cc2e304a1005e0018019022e007c00b801300ae1dcc01040178ab2005a010c2a50132034401680490125005e0018117002d00661ef87430001002601080190002003450680090266338a004c00500c200340008517017e035c79e875b0236002465d40218b9e001200cc001001a1d0c1e087e1093a100408480f106fe143c3cc87e9020a0a5c6d5400580021d0c0008003000a005e02b805a800b0034152881f003a0a94002812b030d001600e802100b61dcc0028e7f19c20c6473d40058b9613c40a08e7c8003000c72d8e6d001a337c20080011c4a015c3b982a51cee00bc0528c668003000c72d8e6d00c237b430280730b9e000c0068cdf08022ec401c811901be03ac047855f0a26115c279858d0f7202d400180611bda0464200808f08ae037c2af80d70eb61c7405f872101d600141ca8143086a00040138c67109e039c149803a8027000c08b8e248007012c0068007004a010c0018055002600f431c801707361614007801900520d042df80310b9a036c0414031800600a402a8025008600f40038013002e1734005402980fe000a00cc3b50005002e31c827a8007001c0128043000621241b880290ce600c42ed86a70b76032c04a805d011a1f3403240038006002c04e832300c5000e0018019004a0b6c0218017000e0e6c0098e35199a174413d80610105002e16d8003003200940218017000e0dc400580310d4e2c444fc82b903e60d5c02f400b802638d462b8d91077e04e2001c017001616fc1b38207084620841db800301023b9c1cf84bf0b7e001c055400b8b0a00640128043002e00fc03d800b008200a401e8c5700ce3642020c0250086010201fc025008600fc020c0291c6900fe0128043002e174409e8029001d00c63538062803301dc00b4003800600a400c40258062005c16d839b008e387c02a8e5f0ba2001c020803f004a176c183883b1cba367c34682b1099e049a01fc2db008e005c1cd80311c3e318402a83071cbe01ac72e4031808e005c003839b06e201b400985cd007e013c31e803080db005c1dd83070b9a013c09b406b80ce367a027c047000e0e6c1d580550162004a023c0170baa011c0628f250012005c2ea80470736018402780810b7e06c4042834110b202ca027c047002e175401f8047002e175403081b10736014c041404780c2005c003839b0096013c13e88bf008e37ca027c0070736012c18083aa8083398431e8e5e802f01041468293002e010c0308003073637a42e7800703aa01ac025828a8083012c00b806100060e6c0218de90562001c1458130802f005c020802986e21a9c03180290b11) (ReplayFast.packedGroup 4 0x46001803d00b2004400d80351c621734003800f0736389413d8cd100de01f2003c003000e0302005c0c502263c9400c400780060e6c7128007002200540018b8b171e085420080bb0e462354787808b01120dfc5c0811b015a14fc22d84f30a2a1e347cc80050a7e002c252401f800e004200dc00300c2007c02b801a803f000c1cd80430d410076001839b0179005e0018328800b17340018017000a015c3b986a5020a021a00bc005002e000c04e8056802f00d400285c9000600b402b801d033a028c1528036800b007c0218005009a005c1cd80350b5e000400487d4803f0e6c00f81490009007e011801f001e008400b8061080200a43c180848053005c010801f001e018400285c90056052c5304023804a00860028097000601840928015042a005c00285c908020084028814b0176009c3918a1118b50086001801500c2049400b80050b9200ac0a54017802e00d41cd80fd0041005e01a80050736005c02183ca802f0e6c2d78043002d00860018e310086396a00fc04d000b000c01a85af003e173c1cd800f000a00843cd822503260b8c2e68e2d1c76376c0068ccf070e0112010c035003e173c01e85cd0006003c7168e3b0046008200fc003003e010c2ea802910ce092a014c01f00861754433823e804b04140194021801a)) (q (ReplayFast.packedGroup 3 0x2c0cc8057000e003472d800f1cda005c000857d003600ac2ee81110eca198c3cd40018006066402b80070c0a07bc000400f8006066402b800706de01d41888c6703a6396c00584450122006a005c0030332015c00386052136002c73b82b70261002e0018da48013000c0cc8057000e18140828117001e002c6cf80091b45003e3208daa8017004400580030332015c0038005020a003a008c0030332015c00381170e85003e08f8c3680170dcc03c900700361d0c03c807c800f001c012801d000e002c320801e80170854002800a800f003c0038096801f00440038275001d00460018007001e0dbc00885bd01f1) (q (ReplayFast.packedGroup 2 0x66402b80130006066402b80070c0a00040f7800e8003000c0cc8057000e003400580011a96004472d8cdf0c861e6c15881b70eca1d74839871b11aa3c943e98b1703da319c00d80270bba04d408e8e6c8023000c0cc805703aa001a000c0030332015c0098000801f000c0cc8057000e173c02940018006) (ReplayFast.packedGroup 1 0x8003000e0012001c0610006015a002c0610002000c092810500d10006021839b000a0004030834a800b000c00080611bd9000600480050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33684 : (runProg 6 (evenMask 217) (s33684,get4 s33684 0) p33684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h52 h74 h75 h77 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s33684 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3847,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1068 u5 5) u17 17),Z5464,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1931,Z6650,Z1931,Z1931⟩,⟨(R u49 Z2700 49),Z7531,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z262,Z4741,Z262,Z262⟩,⟨(R u96 Z1242 96),Z5857,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u9 Z2087 9),Z6856,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R Z3046 u121 121),Z7733,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z404,Z4923,Z404,Z404⟩,⟨(R u77 Z1512 77),Z6113,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u112 Z2275 112),Z7015,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3320⟩,⟨⟨(R Z748 u13 13),Z5111,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1749,Z6412,Z1749,Z1749⟩,⟨(R u48 Z2457 48),(R Z7310 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3869,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,Z5669,Z1127,Z1127⟩,⟨Z1968,Z6734,Z1968,Z1968⟩,⟨(R u119 Z2832 119),Z7569,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z294,Z4764,Z294,Z294⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5954,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2153,Z6899,Z2153,Z2153⟩,⟨Z3109,Z7773,Z3109,Z3109⟩⟩,⟨⟨(R u74 Z511 74),Z4942,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u96 Z1558 96),Z6164,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u77 Z2328 77),(R Z7067 u75 75),(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3375⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5208,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1791 u3 3) u33 33),Z6457,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u112 Z2481 112),(R Z7334 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3644⟩⟩,⟨⟨⟨Z172,Z4056,Z172,Z172⟩,⟨(R Z1172 u55 55),Z5747,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z2014,(R Z6778 u75 75),Z2014,Z2014⟩,⟨(R u49 Z2910 49),Z7604,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z330,Z4803,Z330,Z330⟩,⟨(R u89 Z1401 89),Z5998,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2197,Z6951,Z2197,Z2197⟩,⟨(R Z3155 u117 117),Z7831,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u74 Z605 74),Z5008,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1606 96),(R Z6266 u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2359 48),Z7105,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3436⟩,⟨⟨Z972,Z5279,Z972,Z972⟩,⟨(R u52 Z1830 52),Z6534,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z7369 u75 75),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3708⟩⟩,⟨⟨⟨Z190,Z4276,Z190,Z190⟩,⟨(R u32 Z1203 32),Z5785,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2045 48),Z6819,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2994 u121 121),Z7651,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z351,Z4873,Z351,Z351⟩,⟨(R u96 Z1458 96),Z6066,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2236,Z6980,Z2236,Z2236⟩,Z3250⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z5067,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u96 Z1654 96),Z6366,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2405 48),Z7138,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3501⟩,⟨⟨Z1017,Z5376,Z1017,Z1017⟩,⟨Z1873,Z6575,Z1873,Z1873⟩,⟨(R u113 Z2617 113),Z7498,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3852,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,Z5543,Z1082,Z1082⟩,⟨(R Z1950 u54 54),Z6708,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2775 118),Z7538,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z4750,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u89 Z1281 89),Z5864,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u9 Z2096 9),Z6866,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R Z3051 u121 121),Z7740,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u74 Z497 74),Z4927,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1530 32),Z6121,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2285 112),Z7034,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3331⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5148,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1754,Z6420,Z1754,Z1754⟩,⟨(R u48 Z2465 48),(R Z7317 u75 75),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u118 Z1131 118),Z5694,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1977,Z6739,Z1977,Z1977⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7576,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z298,Z4769,Z298,Z298⟩,⟨(R u89 (R u74 Z1343 74) 89),(R Z5966 u75 75),(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨Z2164,(R Z6920 u75 75),Z2164,Z2164⟩,⟨Z3115,Z7780,Z3115,Z3115⟩⟩,⟨⟨Z518,Z4957,Z518,Z518⟩,⟨(R u32 Z1573 32),(R Z6238 u75 75),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2333,Z7086,Z2333,Z2333⟩,Z3384⟩,⟨⟨(R Z930 u81 81),Z5218,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1800,Z6462,Z1800,Z1800⟩,⟨(R u112 Z2485 112),(R Z7341 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3651⟩⟩,⟨⟨⟨Z176,Z4124,Z176,Z176⟩,⟨Z1180,Z5751,Z1180,Z1180⟩,⟨Z2018,Z6797,Z2018,Z2018⟩,⟨Z2952,Z7611,Z2952,Z2952⟩⟩,⟨⟨Z334,Z4808,Z334,Z334⟩,⟨(R u32 Z1420 32),Z6004,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2204,Z6958,Z2204,Z2204⟩,(R Z3179 u54 54)⟩,⟨⟨(R u77 Z647 77),Z5023,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1634 32),(R Z6286 u75 75),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2364 48),Z7110,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3454⟩,⟨⟨(R Z985 u81 81),Z5312,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1848,Z6542,Z1848,Z1848⟩,⟨Z2575,(R Z7376 u75 75),Z2575,Z2575⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4580,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1212 32),Z5801,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2061 112),Z6827,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2999,Z7658,Z2999,Z2999⟩⟩,⟨⟨Z357,Z4903,Z357,Z357⟩,⟨(R u89 Z1497 89),Z6074,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R Z2240 u75 75),Z6994,(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R u119 Z3255 119)⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5072,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u96 Z1658 96),Z6374,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2410 48),Z7145,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3517⟩,⟨⟨Z1036,Z5400,Z1036,Z1036⟩,⟨(R (R Z1894 u5 5) u33 33),Z6597,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u52 Z2637 52),Z7503,(R u52 Z2637 52),(R u52 Z2637 52)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3856,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1094 u81 81) u117 117),Z5583,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R u118 Z1956 118),Z6718,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z7545,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z283,Z4754,Z283,Z283⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5869,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2110,(R Z6885 u75 75),Z2110,Z2110⟩,⟨(R Z3099 u116 116),Z7747,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u74 Z502 74),Z4932,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u32 Z1534 32),Z6132,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2300,(R Z7055 u75 75),Z2300,Z2300⟩,Z3339⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5171,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1762,Z6424,Z1762,Z1762⟩,⟨(R u112 Z2473 112),(R Z7322 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3620⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R u118 Z1140 118),Z5706,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1992,Z6746,Z1992,Z1992⟩,⟨(R (R Z2864 u54 54) u55 55),Z7590,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z309,Z4777,Z309,Z309⟩,⟨Z1360,Z5980,Z1360,Z1360⟩,⟨Z2170,(R Z6925 u75 75),Z2170,Z2170⟩,⟨Z3130,Z7796,Z3130,Z3130⟩⟩,⟨⟨(R u9 Z525 9),Z4965,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u32 Z1582 32),(R Z6246 u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u77 Z2337 77),Z7093,(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3390⟩,⟨⟨Z936,Z5248,Z936,Z936⟩,⟨Z1814,Z6467,Z1814,Z1814⟩,⟨(R u49 Z2499 49),(R Z7355 u75 75),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3668⟩⟩,⟨⟨⟨Z180,Z4172,Z180,Z180⟩,⟨Z1186,Z5768,Z1186,Z1186⟩,⟨(R u119 Z2023 119),Z6804,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2965,Z7630,Z2965,Z2965⟩⟩,⟨⟨Z342,Z4817,Z342,Z342⟩,⟨(R u96 Z1440 96),Z6046,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2212,Z6964,Z2212,Z2212⟩,Z3190⟩,⟨⟨(R u77 Z654 77),Z5056,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1645 96),Z6349,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2378 112),Z7117,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3488⟩,⟨⟨Z991,Z5360,Z991,Z991⟩,⟨Z1859,Z6566,Z1859,Z1859⟩,⟨(R u49 Z2589 49),(R Z7395 u75 75),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4728,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u32 Z1219 32),Z5834,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2070 112),Z6841,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3018,Z7665,Z3018,Z3018⟩⟩,⟨⟨Z380,Z4907,Z380,Z380⟩,⟨(R u77 Z1502 77),Z6090,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2249 48),Z7001,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z5092,(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6398,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2430 112),Z7155,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3525⟩,⟨⟨(R Z1040 u116 116),Z5412,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1901,Z6620,Z1901,Z1901⟩,⟨(R u52 Z2647 52),Z7510,(R u52 Z2647 52),(R u52 Z2647 52)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1116,Z5647,Z1116,Z1116⟩,⟨(R u118 Z1960 118),Z6728,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z7564,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z288,Z4759,Z288,Z288⟩,⟨(R u89 Z1335 89),Z5879,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6891,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3105,Z7766,Z3105,Z3105⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4936,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1548 96),Z6138,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2317 u13 13),(R Z7060 u75 75),(R Z2317 u13 13),(R Z2317 u13 13)⟩,Z3353⟩,⟨⟨Z883,Z5193,Z883,Z883⟩,⟨Z1771,Z6448,Z1771,Z1771⟩,⟨(R u112 Z2477 112),(R Z7329 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3637⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3980,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1154,Z5715,Z1154,Z1154⟩,⟨(R u119 Z2006 119),(R Z6769 u75 75),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u49 Z2898 49),Z7597,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4790,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 Z1388 89),Z5990,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u74 Z2180 74),Z6946,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3141,Z7815,Z3141,Z3141⟩⟩,⟨⟨(R Z587 u10 10),Z4992,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1602 96),(R Z6257 u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u77 Z2341 77),Z7098,(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3397⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z5261,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z1820,Z6488,Z1820,Z1820⟩,⟨(R u113 Z2513 113),(R Z7362 u75 75),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3684⟩⟩,⟨⟨⟨Z186,Z4196,Z186,Z186⟩,⟨Z1191,Z5776,Z1191,Z1191⟩,⟨(R u48 Z2038 48),Z6810,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2971 u50 50),Z7644,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z347,Z4860,Z347,Z347⟩,⟨(R u96 Z1450 96),Z6054,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2223,Z6972,Z2223,Z2223⟩,Z3211⟩,⟨⟨(R u77 Z664 77),Z5062,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u96 Z1650 96),Z6361,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),Z7134,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3495⟩,⟨⟨(R u52 Z999 52),Z5369,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R Z1868 u116 116),Z6570,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z7491,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3763⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4735,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u96 Z1235 96),Z5847,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2076 112),Z6849,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3025,Z7672,Z3025,Z3025⟩⟩,⟨⟨Z391,Z4915,Z391,Z391⟩,⟨(R u77 Z1508 77),Z6098,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2261 48),Z7008,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z724,Z5101,Z724,Z724⟩,⟨(R (R Z1734 u2 2) u33 33),Z6402,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2434 112),Z7171,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3540⟩,⟨⟨Z1046,Z5416,Z1046,Z1046⟩,⟨(R Z1923 u117 117),Z6644,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u52 (R Z2651 u50 50) 52),Z7524,(R u52 (R Z2651 u50 50) 52),(R u52 (R Z2651 u50 50) 52)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3848,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1070,Z5473,Z1070,Z1070⟩,⟨Z1937,Z6652,Z1937,Z1937⟩,⟨(R u118 Z2771 118),Z7532,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z263,Z4742,Z263,Z263⟩,⟨(R u96 Z1244 96),Z5859,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u9 Z2090 9),Z6860,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z3047 u121 121),Z7734,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z405,Z4924,Z405,Z405⟩,⟨(R u32 Z1520 32),Z6114,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),Z7019,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3322⟩,⟨⟨(R u77 Z765 77),Z5138,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1750,Z6413,Z1750,Z1750⟩,⟨(R u48 Z2460 48),(R Z7311 u75 75),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3870,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u118 Z1128 118),Z5671,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 Z1969 118),Z6735,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u119 Z2833 119),Z7570,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z295,Z4765,Z295,Z295⟩,⟨(R u89 Z1340 89),Z5955,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2158 u10 10),Z6900,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3111,Z7774,Z3111,Z3111⟩⟩,⟨⟨(R u9 Z513 9),Z4952,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u96 Z1559 96),Z6165,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2329,Z7082,Z2329,Z2329⟩,Z3378⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5212,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1796,Z6458,Z1796,Z1796⟩,⟨(R u112 Z2482 112),(R Z7335 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3645⟩⟩,⟨⟨⟨Z173,Z4064,Z173,Z173⟩,⟨(R Z1173 u55 55),Z5748,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u119 Z2015 119),Z6793,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2946,Z7605,Z2946,Z2946⟩⟩,⟨⟨Z331,Z4804,Z331,Z331⟩,⟨(R Z1411 u75 75),Z6000,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2199,Z6952,Z2199,Z2199⟩,⟨(R (R Z3156 u117 117) u121 121),Z7832,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R u74 Z606 74),Z5015,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1607 96),(R Z6268 u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2360 48),Z7106,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3437⟩,⟨⟨Z980,Z5298,Z980,Z980⟩,⟨(R u52 Z1834 52),Z6536,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u113 Z2556 113),(R Z7370 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3710⟩⟩,⟨⟨⟨Z191,Z4512,Z191,Z191⟩,⟨(R u32 Z1206 32),Z5786,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2048 48),Z6820,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2995 u121 121),Z7652,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z352,Z4875,Z352,Z352⟩,⟨Z1466,Z6068,Z1466,Z1466⟩,⟨(R Z2237 u75 75),Z6981,(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R u119 Z3251 119)⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z5069,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u96 Z1655 96),Z6368,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2406 48),Z7142,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3503⟩,⟨⟨Z1018,Z5379,Z1018,Z1018⟩,⟨Z1874,Z6576,Z1874,Z1874⟩,⟨(R u52 Z2634 52),Z7499,(R u52 Z2634 52),(R u52 Z2634 52)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3853,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1090 u81 81) u117 117),Z5563,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1951,Z6712,Z1951,Z1951⟩,⟨(R u118 Z2776 118),Z7539,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z4751,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5865,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u9 Z2099 9),Z6867,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3052,Z7741,Z3052,Z3052⟩⟩,⟨⟨(R u74 Z498 74),Z4928,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1531 32),Z6122,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2286 112),Z7035,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3333⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5157,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1759,Z6421,Z1759,Z1759⟩,⟨(R u48 Z2469 48),(R Z7318 u75 75),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u118 Z1134 118),Z5695,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1978,Z6740,Z1978,Z1978⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7577,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z299,Z4771,Z299,Z299⟩,⟨(R u74 Z1347 74),Z5974,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u74 Z2166 74),(R Z6922 u75 75),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3117,Z7781,Z3117,Z3117⟩⟩,⟨⟨Z519,Z4959,Z519,Z519⟩,⟨(R u32 Z1574 32),(R Z6242 u75 75),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u77 Z2334 77),Z7087,(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3385⟩,⟨⟨(R Z932 u81 81),Z5225,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1809,Z6464,Z1809,Z1809⟩,⟨(R u112 Z2487 112),(R Z7342 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3661⟩⟩,⟨⟨⟨Z177,Z4152,Z177,Z177⟩,⟨(R u119 Z1181 119),Z5758,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 Z2019 119),Z6798,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2958,Z7615,Z2958,Z2958⟩⟩,⟨⟨Z335,Z4810,Z335,Z335⟩,⟨(R u32 Z1430 32),Z6020,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2205,Z6959,Z2205,Z2205⟩,(R Z3182 u54 54)⟩,⟨⟨(R u77 Z648 77),Z5042,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u32 Z1637 32),(R Z6288 u75 75),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2375 112),Z7111,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3456⟩,⟨⟨(R Z986 u81 81),Z5353,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1851,Z6560,Z1851,Z1851⟩,⟨(R u52 (R u49 Z2577 49) 52),(R Z7380 u75 75),(R u52 (R u49 Z2577 49) 52),(R u52 (R u49 Z2577 49) 52)⟩,Z3739⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4588,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨(R u32 Z1215 32),Z5813,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2064 112),Z6828,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3003,Z7659,Z3003,Z3003⟩⟩,⟨⟨Z366,Z4904,Z366,Z366⟩,⟨(R u89 (R u77 Z1498 77) 89),Z6075,(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,⟨(R Z2241 u75 75),Z6998,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3260⟩,⟨⟨(R Z697 u10 10),Z5074,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6392,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2411 48),Z7149,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3519⟩,⟨⟨(R Z1037 u116 116),Z5405,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6600,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u52 Z2638 52),Z7504,(R u52 Z2638 52),(R u52 Z2638 52)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3857,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,Z5586,Z1095,Z1095⟩,⟨Z1957,Z6721,Z1957,Z1957⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7549,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z285,Z4756,Z285,Z285⟩,⟨Z1307,Z5870,Z1307,Z1307⟩,⟨(R Z2130 u121 121),Z6887,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3101,Z7751,Z3101,Z3101⟩⟩,⟨⟨(R u74 Z503 74),Z4933,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1535 32),Z6133,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2303,(R Z7056 u75 75),Z2303,Z2303⟩,Z3341⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5189,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1763,Z6440,Z1763,Z1763⟩,⟨(R u112 Z2474 112),(R Z7323 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3632⟩⟩,⟨⟨⟨Z158,Z3884,Z158,Z158⟩,⟨(R u118 Z1141 118),Z5707,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1995,(R Z6765 u75 75),Z1995,Z1995⟩,⟨(R u119 (R u118 Z2869 118) 119),Z7594,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z310,Z4778,Z310,Z310⟩,⟨Z1368,Z5981,Z1368,Z1368⟩,⟨(R u74 Z2171 74),(R Z6929 u75 75),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3131,Z7800,Z3131,Z3131⟩⟩,⟨⟨(R u9 Z528 9),Z4969,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u96 Z1599 96),(R Z6247 u75 75),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2338,Z7094,Z2338,Z2338⟩,Z3393⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5249,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1815,Z6468,Z1815,Z1815⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R Z7359 u75 75),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩,Z3670⟩⟩,⟨⟨⟨Z183,Z4176,Z183,Z183⟩,⟨(R u119 Z1187 119),Z5770,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z2025,Z6805,Z2025,Z2025⟩,⟨(R Z2967 u50 50),Z7631,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z343,Z4840,Z343,Z343⟩,⟨(R u96 Z1444 96),Z6048,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2214,Z6968,Z2214,Z2214⟩,(R u118 Z3192 118)⟩,⟨⟨(R u77 Z658 77),Z5057,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1646 96),Z6350,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2385 112),Z7128,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3489⟩,⟨⟨Z992,Z5362,Z992,Z992⟩,⟨(R Z1865 u116 116),Z6567,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u49 Z2590 49),(R Z7396 u75 75),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4732,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1221 32),Z5836,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2071 112),Z6846,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3020,Z7666,Z3020,Z3020⟩⟩,⟨⟨Z382,Z4911,Z382,Z382⟩,⟨(R u89 Z1503 89),Z6092,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2253 48),Z7002,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u77 Z705 77),Z5094,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1712,Z6399,Z1712,Z1712⟩,⟨(R u112 Z2431 112),Z7156,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3527⟩,⟨⟨(R Z1041 u116 116),Z5413,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1918 u117 117),Z6624,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u52 Z2648 52),Z7511,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3863,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1119 u54 54),Z5649,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u118 Z1962 118),Z6729,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u119 Z2819 119),Z7565,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z289,Z4760,Z289,Z289⟩,⟨(R u89 (R u74 Z1336 74) 89),(R Z5891 u75 75),(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2136,Z6893,Z2136,Z2136⟩,⟨Z3106,Z7767,Z3106,Z3106⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4937,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1549 96),Z6142,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2318 u13 13),(R Z7061 u75 75),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3357⟩,⟨⟨Z894,Z5198,Z894,Z894⟩,⟨(R Z1786 u33 33),Z6453,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u112 Z2478 112),(R Z7330 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3639⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3984,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1159,Z5716,Z1159,Z1159⟩,⟨Z2007,(R Z6770 u75 75),Z2007,Z2007⟩,⟨(R u49 Z2901 49),Z7598,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4793,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1390 89),Z5992,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u74 Z2182 74),Z6947,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3147,Z7816,Z3147,Z3147⟩⟩,⟨⟨(R Z588 u10 10),Z4993,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1603 96),(R Z6258 u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2342,Z7099,Z2342,Z2342⟩,Z3432⟩,⟨⟨Z967,Z5269,Z967,Z967⟩,⟨(R u52 Z1821 52),Z6489,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R Z7363 u75 75),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩,Z3697⟩⟩,⟨⟨⟨Z187,Z4216,Z187,Z187⟩,⟨(R u119 Z1193 119),Z5780,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2039 48),Z6811,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2987,Z7645,Z2987,Z2987⟩⟩,⟨⟨Z348,Z4867,Z348,Z348⟩,⟨(R u96 Z1451 96),Z6061,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2226,Z6973,Z2226,Z2226⟩,(R Z3235 u55 55)⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z5063,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1651 96),Z6362,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2390 112),Z7135,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3496⟩,⟨⟨Z1003,Z5370,Z1003,Z1003⟩,⟨(R Z1869 u116 116),Z6572,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7492,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4736,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1236 96),Z5849,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2083,Z6853,Z2083,Z2083⟩,⟨Z3032,Z7685,Z3032,Z3032⟩⟩,⟨⟨Z398,Z4917,Z398,Z398⟩,⟨(R u89 (R u77 Z1509 77) 89),Z6100,(R u89 (R u77 Z1509 77) 89),(R u89 (R u77 Z1509 77) 89)⟩,⟨(R u112 Z2269 112),Z7009,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z741,Z5105,Z741,Z741⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6404,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2435 112),Z7172,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3566⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5417,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1924,Z6645,Z1924,Z1924⟩,⟨(R u52 (R Z2652 u50 50) 52),Z7528,(R u52 (R Z2652 u50 50) 52),(R u52 (R Z2652 u50 50) 52)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3849,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1071,Z5505,Z1071,Z1071⟩,⟨Z1942,Z6704,Z1942,Z1942⟩,⟨(R u118 Z2772 118),Z7536,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z267,Z4745,Z267,Z267⟩,⟨(R u96 Z1245 96),Z5861,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u9 Z2093 9),Z6861,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z3048 u121 121),Z7738,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4925,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u32 Z1521 32),Z6118,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),Z7020,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3326⟩,⟨⟨(R Z775 u75 75),Z5140,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1751,Z6416,Z1751,Z1751⟩,⟨(R u48 Z2462 48),(R Z7312 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1129,Z5690,Z1129,Z1129⟩,⟨(R u118 Z1970 118),Z6736,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7571,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z296,Z4767,Z296,Z296⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5956,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R Z2159 u10 10),(R Z6918 u75 75),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3112,Z7775,Z3112,Z3112⟩⟩,⟨⟨(R u9 Z515 9),Z4955,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u96 Z1560 96),Z6166,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u77 Z2330 77),Z7083,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3380⟩,⟨⟨Z920,Z5213,Z920,Z920⟩,⟨Z1798,Z6460,Z1798,Z1798⟩,⟨(R u112 Z2483 112),(R Z7336 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3647⟩⟩,⟨⟨⟨Z174,Z4068,Z174,Z174⟩,⟨Z1175,Z5749,Z1175,Z1175⟩,⟨Z2016,Z6794,Z2016,Z2016⟩,⟨Z2949,Z7609,Z2949,Z2949⟩⟩,⟨⟨Z332,Z4805,Z332,Z332⟩,⟨(R u32 Z1414 32),Z6001,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2200,Z6956,Z2200,Z2200⟩,⟨(R (R Z3157 u117 117) u121 121),Z7852,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R Z616 u75 75),Z5018,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1608 96),(R Z6282 u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2362 48),Z7108,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3451⟩,⟨⟨(R Z983 u81 81),Z5309,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1845,Z6538,Z1845,Z1845⟩,⟨(R u113 Z2557 113),(R Z7374 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3716⟩⟩,⟨⟨⟨Z192,Z4560,Z192,Z192⟩,⟨(R u32 Z1209 32),Z5787,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2050 48),Z6821,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2996 u121 121),Z7653,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z353,Z4900,Z353,Z353⟩,⟨(R (R Z1489 u13 13) u25 25),Z6070,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨(R Z2238 u75 75),Z6992,(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R u119 Z3252 119)⟩,⟨⟨Z671,Z5070,Z671,Z671⟩,⟨(R u96 Z1656 96),Z6370,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2408 48),Z7143,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3505⟩,⟨⟨Z1021,Z5381,Z1021,Z1021⟩,⟨Z1879,Z6592,Z1879,Z1879⟩,⟨(R u52 Z2635 52),Z7500,(R u52 Z2635 52),(R u52 Z2635 52)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3854,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R (R Z1091 u81 81) u117 117),Z5573,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u118 Z1953 118),(R Z6715 u75 75),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2778 118),Z7543,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z277,Z4752,Z277,Z277⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5866,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u9 Z2102 9),Z6868,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R u52 Z3054 52),Z7745,(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨(R u74 Z499 74),Z4929,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u32 Z1532 32),Z6124,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),Z7036,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3335⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5166,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1760,Z6422,Z1760,Z1760⟩,⟨(R u48 Z2471 48),(R Z7319 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u118 Z1137 118),Z5702,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1988,Z6741,Z1988,Z1988⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7588,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z300,Z4774,Z300,Z300⟩,⟨(R u74 Z1350 74),Z5976,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2167,(R Z6923 u75 75),Z2167,Z2167⟩,⟨Z3118,Z7794,Z3118,Z3118⟩⟩,⟨⟨Z522,Z4960,Z522,Z522⟩,⟨(R u32 Z1575 32),(R Z6244 u75 75),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2335,Z7088,Z2335,Z2335⟩,Z3386⟩,⟨⟨(R Z933 u81 81),Z5226,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1812,Z6465,Z1812,Z1812⟩,⟨(R u49 Z2495 49),(R Z7353 u75 75),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3663⟩⟩,⟨⟨⟨Z178,Z4160,Z178,Z178⟩,⟨(R u119 Z1184 119),Z5760,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u119 Z2020 119),Z6799,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2959,Z7616,Z2959,Z2959⟩⟩,⟨⟨Z336,Z4812,Z336,Z336⟩,⟨(R u32 Z1431 32),Z6030,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2208,Z6961,Z2208,Z2208⟩,(R Z3184 u54 54)⟩,⟨⟨(R u77 Z652 77),Z5053,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u32 Z1642 32),(R Z6290 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2376 112),Z7115,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3460⟩,⟨⟨(R Z988 u81 81),Z5357,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1853,Z6564,Z1853,Z1853⟩,⟨(R u52 (R u49 Z2578 49) 52),(R Z7381 u75 75),(R u52 (R u49 Z2578 49) 52),(R u52 (R u49 Z2578 49) 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4676,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 Z1216 32),Z5815,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2065 112),Z6839,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3006,Z7660,Z3006,Z3006⟩⟩,⟨⟨Z377,Z4905,Z377,Z377⟩,⟨(R u89 Z1499 89),Z6076,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2243 48),Z6999,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3264⟩,⟨⟨(R u77 (R u74 Z702 74) 77),Z5080,(R u77 (R u74 Z702 74) 77),(R u77 (R u74 Z702 74) 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6396,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2428 112),Z7150,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3521⟩,⟨⟨(R Z1038 u116 116),Z5410,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6602,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u52 Z2645 52),Z7505,(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1101,Z5616,Z1101,Z1101⟩,⟨(R u118 Z1958 118),Z6722,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7550,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z286,Z4757,Z286,Z286⟩,⟨Z1325,Z5871,Z1325,Z1325⟩,⟨(R (R Z2133 u73 73) u121 121),Z6888,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z3103 u116 116),Z7752,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u74 Z504 74),Z4934,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1546 96),Z6134,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2309,(R Z7058 u75 75),Z2309,Z2309⟩,Z3351⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5191,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1765,Z6444,Z1765,Z1765⟩,⟨(R u112 Z2475 112),(R Z7324 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3633⟩⟩,⟨⟨⟨Z159,Z3885,Z159,Z159⟩,⟨Z1142,Z5713,Z1142,Z1142⟩,⟨(R Z2002 u55 55),(R Z6766 u75 75),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 (R u118 Z2870 118) 119),Z7595,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z320,Z4782,Z320,Z320⟩,⟨Z1377,Z5982,Z1377,Z1377⟩,⟨(R u74 Z2172 74),(R Z6930 u75 75),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3134,Z7801,Z3134,Z3134⟩⟩,⟨⟨Z565,Z4971,Z565,Z565⟩,⟨(R u96 Z1600 96),(R Z6248 u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u77 Z2339 77),Z7095,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3394⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z5258,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1817,Z6481,Z1817,Z1817⟩,⟨(R u113 Z2506 113),(R Z7360 u75 75),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3672⟩⟩,⟨⟨⟨Z184,Z4184,Z184,Z184⟩,⟨(R u119 Z1189 119),Z5771,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u48 Z2032 48),Z6806,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2968 u50 50),Z7632,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z344,Z4848,Z344,Z344⟩,⟨(R u96 Z1445 96),Z6050,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2217,Z6969,Z2217,Z2217⟩,(R u118 Z3193 118)⟩,⟨⟨(R u77 Z659 77),Z5058,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u96 Z1647 96),Z6353,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2386 112),Z7129,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3491⟩,⟨⟨(R u52 Z993 52),Z5363,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1866,Z6568,Z1866,Z1866⟩,⟨(R u49 Z2591 49),(R Z7397 u75 75),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4733,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1229 96),Z5837,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2073 112),Z6847,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3021,Z7670,Z3021,Z3021⟩⟩,⟨⟨Z383,Z4912,Z383,Z383⟩,⟨(R u89 (R u77 Z1504 77) 89),Z6094,(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,⟨(R u48 Z2254 48),Z7006,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u77 Z706 77),Z5097,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1723,Z6400,Z1723,Z1723⟩,⟨(R u112 Z2432 112),Z7157,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3528⟩,⟨⟨Z1042,Z5414,Z1042,Z1042⟩,⟨(R Z1920 u117 117),Z6626,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u52 (R Z2649 u50 50) 52),Z7522,(R u52 (R Z2649 u50 50) 52),(R u52 (R Z2649 u50 50) 52)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3866,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1124,Z5651,Z1124,Z1124⟩,⟨(R u118 Z1966 118),Z6730,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u119 Z2822 119),Z7566,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z292,Z4762,Z292,Z292⟩,⟨(R u89 Z1337 89),Z5942,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2144,Z6894,Z2144,Z2144⟩,⟨Z3107,Z7768,Z3107,Z3107⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4938,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1556 96),Z6144,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2326,(R Z7065 u75 75),Z2326,Z2326⟩,Z3359⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5202,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1788 u3 3) u33 33),Z6454,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u112 Z2479 112),(R Z7331 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4012,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1160,Z5743,Z1160,Z1160⟩,⟨(R u119 Z2009 119),(R Z6771 u75 75),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u49 Z2904 49),Z7602,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z328,Z4799,Z328,Z328⟩,⟨(R u89 Z1397 89),Z5994,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2183,Z6949,Z2183,Z2183⟩,⟨(R (R Z3152 u117 117) u121 121),Z7817,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z590,Z5001,Z590,Z590⟩,⟨(R u96 Z1604 96),(R Z6260 u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2349 48),Z7100,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3433⟩,⟨⟨Z968,Z5274,Z968,Z968⟩,⟨Z1822,Z6490,Z1822,Z1822⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7367 u75 75),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3703⟩⟩,⟨⟨⟨Z188,Z4220,Z188,Z188⟩,⟨Z1195,Z5783,Z1195,Z1195⟩,⟨(R u48 Z2041 48),Z6815,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2988,Z7649,Z2988,Z2988⟩⟩,⟨⟨Z349,Z4868,Z349,Z349⟩,⟨(R u96 Z1452 96),Z6062,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2227,Z6974,Z2227,Z2227⟩,(R Z3236 u55 55)⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z5064,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u96 Z1652 96),Z6364,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),Z7136,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3498⟩,⟨⟨(R u52 Z1005 52),Z5371,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R Z1870 u116 116),Z6573,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2615 113),Z7493,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3765⟩⟩,⟨⟨⟨Z247,Z4737,Z247,Z247⟩,⟨(R u96 Z1238 96),Z5851,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2084,Z6854,Z2084,Z2084⟩,⟨Z3035,Z7686,Z3035,Z3035⟩⟩,⟨⟨Z401,Z4921,Z401,Z401⟩,⟨(R u89 Z1510 89),(R Z6106 u75 75),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2273 112),Z7013,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z742,Z5106,Z742,Z742⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6409,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2436 112),(R Z7307 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3568⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5422,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1925,Z6647,Z1925,Z1925⟩,⟨(R u49 Z2698 49),Z7529,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3850,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1076,Z5508,Z1076,Z1076⟩,⟨(R Z1948 u54 54),Z6705,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2774 118),Z7537,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z4746,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1247 96),Z5862,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2095,Z6862,Z2095,Z2095⟩,⟨(R Z3049 u121 121),Z7739,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u74 Z496 74),Z4926,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u32 Z1523 32),Z6120,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2281 112),Z7021,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3328⟩,⟨⟨Z777,Z5144,Z777,Z777⟩,⟨Z1753,Z6418,Z1753,Z1753⟩,⟨(R u48 Z2464 48),(R Z7313 u75 75),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u118 Z1130 118),Z5693,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1972,Z6738,Z1972,Z1972⟩,⟨(R u119 (R Z2835 u117 117) 119),Z7575,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z297,Z4768,Z297,Z297⟩,⟨(R u89 Z1342 89),Z5960,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2162 u10 10),(R Z6919 u75 75),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3114,Z7779,Z3114,Z3114⟩⟩,⟨⟨(R u9 Z516 9),Z4956,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u96 Z1561 96),Z6168,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2332,Z7085,Z2332,Z2332⟩,Z3382⟩,⟨⟨Z927,Z5214,Z927,Z927⟩,⟨Z1799,Z6461,Z1799,Z1799⟩,⟨(R u112 Z2484 112),(R Z7340 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3649⟩⟩,⟨⟨⟨Z175,Z4080,Z175,Z175⟩,⟨(R u119 Z1178 119),Z5750,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u119 Z2017 119),Z6796,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2950,Z7610,Z2950,Z2950⟩⟩,⟨⟨Z333,Z4807,Z333,Z333⟩,⟨(R u32 Z1418 32),Z6002,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2203,Z6957,Z2203,Z2203⟩,Z3158⟩,⟨⟨(R u77 Z646 77),Z5020,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u32 Z1630 32),(R Z6284 u75 75),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2363 48),Z7109,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3452⟩,⟨⟨(R Z984 u81 81),Z5311,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1846,Z6540,Z1846,Z1846⟩,⟨(R u113 Z2558 113),(R Z7375 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3719⟩⟩,⟨⟨⟨Z193,Z4576,Z193,Z193⟩,⟨(R u32 Z1210 32),Z5788,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2058 112),Z6822,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2997 u121 121),Z7657,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z354,Z4902,Z354,Z354⟩,⟨(R Z1490 u13 13),Z6073,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R Z2239 u75 75),Z6993,(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R u119 Z3254 119)⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z5071,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨(R u96 Z1657 96),Z6372,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2409 48),Z7144,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3506⟩,⟨⟨Z1023,Z5391,Z1023,Z1023⟩,⟨(R (R Z1893 u5 5) u33 33),Z6596,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u52 Z2636 52),Z7502,(R u52 Z2636 52),(R u52 Z2636 52)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3855,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1093 u81 81) u117 117),Z5574,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1954,Z6717,Z1954,Z1954⟩,⟨(R u118 Z2779 118),Z7544,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z282,Z4753,Z282,Z282⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5867,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2104 u33 33),Z6882,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3075,Z7746,Z3075,Z3075⟩⟩,⟨⟨(R u74 Z501 74),Z4930,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1533 32),Z6130,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,(R Z7054 u75 75),Z2295,Z2295⟩,Z3337⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5167,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1761,Z6423,Z1761,Z1761⟩,⟨(R u112 Z2472 112),(R Z7320 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3619⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3880,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u118 Z1139 118),Z5704,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1990,Z6745,Z1990,Z1990⟩,⟨Z2840,Z7589,Z2840,Z2840⟩⟩,⟨⟨Z308,Z4775,Z308,Z308⟩,⟨(R u74 Z1353 74),Z5978,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2169 74),(R Z6924 u75 75),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3121,Z7795,Z3121,Z3121⟩⟩,⟨⟨(R u9 Z524 9),Z4961,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u32 Z1577 32),(R Z6245 u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u77 Z2336 77),Z7092,(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3388⟩,⟨⟨(R Z934 u81 81),Z5228,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1813,Z6466,Z1813,Z1813⟩,⟨(R u49 Z2496 49),(R Z7354 u75 75),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3665⟩⟩,⟨⟨⟨Z179,Z4168,Z179,Z179⟩,⟨Z1185,Z5767,Z1185,Z1185⟩,⟨(R u119 Z2022 119),Z6803,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2962,Z7617,Z2962,Z2962⟩⟩,⟨⟨Z341,Z4816,Z341,Z341⟩,⟨(R u32 Z1432 32),(R Z6038 u75 75),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2209,Z6962,Z2209,Z2209⟩,(R u118 Z3189 118)⟩,⟨⟨(R u77 Z653 77),Z5055,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u96 Z1644 96),(R Z6292 u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2377 112),Z7116,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3465⟩,⟨⟨Z989,Z5359,Z989,Z989⟩,⟨Z1857,Z6565,Z1857,Z1857⟩,⟨(R u52 (R u49 Z2579 49) 52),(R Z7382 u75 75),(R u52 (R u49 Z2579 49) 52),(R u52 (R u49 Z2579 49) 52)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4720,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1218 32),Z5816,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2067 112),Z6840,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3009,Z7664,Z3009,Z3009⟩⟩,⟨⟨Z379,Z4906,Z379,Z379⟩,⟨Z1501,Z6089,Z1501,Z1501⟩,⟨(R u48 Z2248 48),Z7000,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z5082,(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6397,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2429 112),Z7151,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3524⟩,⟨⟨(R Z1039 u116 116),Z5411,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1899,Z6604,Z1899,Z1899⟩,⟨(R u52 Z2646 52),Z7509,(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3860,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1112,Z5624,Z1112,Z1112⟩,⟨Z1959,Z6724,Z1959,Z1959⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7551,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z287,Z4758,Z287,Z287⟩,⟨(R (R Z1330 u10 10) u25 25),Z5872,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6889,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z3104 u116 116),Z7753,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4935,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1547 96),Z6136,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2312,(R Z7059 u75 75),Z2312,Z2312⟩,Z3352⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5192,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1770,Z6445,Z1770,Z1770⟩,⟨(R u112 Z2476 112),(R Z7325 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3635⟩⟩,⟨⟨⟨Z161,Z3886,Z161,Z161⟩,⟨Z1148,Z5714,Z1148,Z1148⟩,⟨Z2004,(R Z6767 u75 75),Z2004,Z2004⟩,⟨(R u49 Z2895 49),Z7596,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4789,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1380,Z5984,Z1380,Z1380⟩,⟨(R u74 Z2177 74),(R Z6931 u75 75),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3135,Z7802,Z3135,Z3135⟩⟩,⟨⟨Z573,Z4975,Z573,Z573⟩,⟨(R u96 Z1601 96),(R Z6254 u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u77 Z2340 77),Z7097,(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3395⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z5259,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z1818,Z6484,Z1818,Z1818⟩,⟨(R u113 Z2509 113),(R Z7361 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3675⟩⟩,⟨⟨⟨Z185,Z4188,Z185,Z185⟩,⟨(R u119 Z1190 119),Z5775,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u48 Z2035 48),Z6808,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2970 u50 50),Z7643,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z345,Z4859,Z345,Z345⟩,⟨(R u96 Z1446 96),Z6053,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2218,Z6970,Z2218,Z2218⟩,Z3207⟩,⟨⟨(R u77 Z660 77),Z5060,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1649 96),Z6354,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),Z7130,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3493⟩,⟨⟨(R u52 Z996 52),Z5368,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R Z1867 u116 116),Z6569,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z7489,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3762⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4734,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨(R u96 Z1232 96),Z5840,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2074 112),Z6848,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3023,Z7671,Z3023,Z3023⟩⟩,⟨⟨Z385,Z4913,Z385,Z385⟩,⟨(R u89 Z1505 89),Z6096,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2255 48),Z7007,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u74 Z715 74),Z5098,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6401,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2433 112),Z7170,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3536⟩,⟨⟨Z1044,Z5415,Z1044,Z1044⟩,⟨(R Z1922 u117 117),Z6628,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u52 (R Z2650 u50 50) 52),Z7523,(R u52 (R Z2650 u50 50) 52),(R u52 (R Z2650 u50 50) 52)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3868,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u118 Z1125 118),Z5668,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u118 Z1967 118),(R Z6732 u75 75),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u119 Z2823 119),Z7568,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z293,Z4763,Z293,Z293⟩,⟨(R u89 Z1338 89),Z5953,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2150,Z6898,Z2150,Z2150⟩,⟨Z3108,Z7769,Z3108,Z3108⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4941,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1557 96),Z6160,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2327,(R Z7066 u75 75),Z2327,Z2327⟩,Z3372⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5205,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1789 u3 3) u33 33),Z6456,(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R u112 Z2480 112),(R Z7333 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4052,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1162,Z5744,Z1162,Z1162⟩,⟨Z2010,(R Z6772 u75 75),Z2010,Z2010⟩,⟨(R u49 Z2907 49),Z7603,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z329,Z4801,Z329,Z329⟩,⟨(R u89 Z1399 89),Z5996,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2189,Z6950,Z2189,Z2189⟩,⟨(R (R Z3153 u117 117) u121 121),Z7830,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R Z591 u10 10),Z5002,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1605 96),(R Z6262 u75 75),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2352 48),Z7104,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3434⟩,⟨⟨Z971,Z5277,Z971,Z971⟩,⟨(R u52 Z1828 52),Z6492,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7368 u75 75),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3704⟩⟩,⟨⟨⟨Z189,Z4228,Z189,Z189⟩,⟨Z1201,Z5784,Z1201,Z1201⟩,⟨(R u48 Z2044 48),Z6817,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2993 u121 121),Z7650,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z350,Z4870,Z350,Z350⟩,⟨(R u96 Z1456 96),Z6064,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2229,Z6975,Z2229,Z2229⟩,(R u119 Z3248 119)⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5065,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1653 96),Z6365,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2403 48),Z7137,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3500⟩,⟨⟨Z1016,Z5372,Z1016,Z1016⟩,⟨Z1871,Z6574,Z1871,Z1871⟩,⟨(R u113 Z2616 113),Z7494,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3767⟩⟩,⟨⟨⟨Z261,Z4740,Z261,Z261⟩,⟨(R u96 Z1241 96),Z5852,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2086,Z6855,Z2086,Z2086⟩,⟨Z3044,Z7687,Z3044,Z3044⟩⟩,⟨⟨Z403,Z4922,Z403,Z403⟩,⟨(R u89 (R u77 Z1511 77) 89),(R Z6108 u75 75),(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,⟨(R u112 Z2274 112),Z7014,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3318⟩,⟨⟨(R Z747 u13 13),Z5107,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6411,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2437 112),(R Z7308 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3589⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5433,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1929,Z6648,Z1929,Z1929⟩,⟨(R u49 Z2699 49),Z7530,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3842⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33684 ok33684)
