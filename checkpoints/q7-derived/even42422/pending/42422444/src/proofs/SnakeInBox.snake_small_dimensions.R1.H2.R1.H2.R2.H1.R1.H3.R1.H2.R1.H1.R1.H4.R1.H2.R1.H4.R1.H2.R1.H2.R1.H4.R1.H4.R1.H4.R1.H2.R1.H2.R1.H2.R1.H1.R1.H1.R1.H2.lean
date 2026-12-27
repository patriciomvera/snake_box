import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s15903 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 90170288537626) (lf 1138823) (lf 1138823)) (lf 3825639449) (lf 1827025) (lf 7526974227183351070744)) (node (node (lf 417819) (lf 7453286339975785627690) (lf 417819) (lf 417819)) (lf 516145) (lf 2056437) (lf 8043618181331607306286)) (node (node (lf 270353) (lf 9224444002425929318470) (lf 270353) (lf 270353)) (lf 42336231399437) (lf 140204578824383) (lf 97865662087176)) (node (lf 97318524510375) (lf 122060287959238) (lf 3227975) (lf 84672327663636))) (node (node (node (lf 92918464454791) (lf 6567788577942053109796) (lf 92918464454791) (lf 92918464454791)) (lf 67623924883483) (lf 136904835670185) (lf 8043492070646436053020)) (node (node (lf 5838725143) (lf 129753781469226) (lf 5838725143) (lf 5838725143)) (lf 2105521) (lf 1684412239320891446) (lf 1125988426656464904)) (node (node (lf 161631296618535) (lf 137454792163436) (lf 161631296618535) (lf 161631296618535)) (lf 8707854109071898083468) (lf 3449251) (lf 8781713103371979554824)) (node (lf 7583703087) (lf 16711885001) (lf 3342697) (lf 127553281785876))) (node (node (node (lf 42333143965709) (lf 107763145932836) (lf 42333143965709) (lf 42333143965709)) (lf 9224227824150620029082) (lf 68727060930605) (lf 9150566931048665137180)) (node (node (lf 50031738724379) (lf 7453376416366379712562) (lf 50031738724379) (lf 50031738724379)) (lf 117661167575174) (lf 136904835801273) (lf 1125993376136511530)) (node (lf 128104447402149) (lf 122609439694991) (lf 3490073) (lf 137448349712396)) (node (lf 102266796671155) (lf 1126021967331803290) (lf 3187075) (lf 11140382742))) (node (node (node (lf 113809185431687) (lf 9224443983734231646244) (lf 113809185431687) (lf 113809185431687)) (lf 4228309039) (lf 139654017433774) (lf 9297996769550045495326)) (node (node (lf 121506572230797) (lf 8781713126461723738162) (lf 121506572230797) (lf 121506572230797)) (lf 128107668906181) (lf 68727732084797) (lf 6124985639985762959368)) (node (lf 11678343306) (lf 14027432137) (lf 3506477) (lf 107761669537806)) (node (lf 1499191) (lf 8523603999) (lf 7895891089861657165840) (lf 13153894422)))) (node (node (node (node (lf 13355786375) (lf 93468823470106) (lf 13355786375) (lf 13355786375)) (lf 12416639145) (lf 1777873) (lf 6862900447727854010392)) (node (node (lf 46731190542357) (lf 8781451913285289263146) (lf 46731190542357) (lf 46731190542357)) (lf 1564857) (lf 2056371) (lf 8043699252721969889338)) (node (node (lf 1319057) (lf 134153975529546) (lf 1319057) (lf 1319057)) (lf 114912724082885) (lf 9445881521099733975230) (lf 108860778528776)) (node (lf 105015105904807) (lf 5973401685) (lf 3293515) (lf 91269397528596))) (node (node (node (lf 9597722763) (lf 6567806592340562624548) (lf 9597722763) (lf 9597722763)) (lf 138001394393243) (lf 136355079848104) (lf 6715398554930970476572)) (node (node (lf 13745439023113) (lf 137450362978346) (lf 13745439023113) (lf 13745439023113)) (lf 178126521434181) (lf 140204444672183) (lf 93467145748502)) (node (node (lf 100067236446375) (lf 137455463252086) (lf 100067236446375) (lf 100067236446375)) (lf 61028197556239) (lf 3178761) (lf 1125976880844029964)) (node (lf 7583703057) (lf 67626206978075) (lf 3482023) (lf 747682203089190934))) (node (node (node (lf 1207006484530069517) (lf 111061680865316) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 4094124061) (lf 16913400045) (lf 7895963155152276619294)) (node (node (lf 6107389979) (lf 9224263847445717893170) (lf 6107389979) (lf 6107389979)) (lf 40136939708425) (lf 2056315) (lf 17248436274)) (node (lf 97318121808009) (lf 8781587041621250719886) (lf 3195173) (lf 9529638926)) (node (lf 101716973740197) (lf 8389369885) (lf 3416479) (lf 882798990016725014))) (node (node (node (lf 9346855575561) (lf 8707664934791293583398) (lf 9346855575561) (lf 9346855575561)) (lf 12819325111) (lf 111225898279995991730552880) (lf 8043699237328807100446)) (node (node (lf 17044242358287) (lf 111063828348996) (lf 17044242358287) (lf 17044242358287)) (lf 8560262142083443769540) (lf 139105067245805) (lf 6125012661583527231496)) (node (lf 59926403964965) (lf 16174948497) (lf 3408193) (lf 129751902421006)) (node (lf 65424633159703) (lf 14967038159) (lf 711647908914774032) (lf 1126008766681628694)))) (node (node (node (node (lf 891803995215036551) (lf 107762474844186) (lf 891803995215036551) (lf 891803995215036551)) (lf 16711622837) (lf 1908841) (lf 7895963151853741735960)) (node (node (lf 954862087519273109) (lf 8560181056392919564330) (lf 954862087519273109) (lf 954862087519273109)) (lf 1548473) (lf 16443416757) (lf 9150566947541339553850)) (node (node (lf 160532187676709) (lf 9224434997425697816650) (lf 160532187676709) (lf 160532187676709)) (lf 112713566560397) (lf 1056893) (lf 8781559980984648679432)) (node (lf 131403384971407) (lf 8120901657) (lf 3408225) (lf 93468420816916))) (node (node (node (lf 10403045515) (lf 8707628904894762926116) (lf 10403045515) (lf 10403045515)) (lf 138001528610987) (lf 892971) (lf 8855274910680699322396)) (node (node (lf 119309428007061) (lf 9224443987032766529578) (lf 119309428007061) (lf 119309428007061)) (lf 14228750533) (lf 140204310192311) (lf 765700457674129434)) (node (lf 1384489) (lf 114912858300615) (lf 3244301) (lf 7231925394598193938444)) (node (lf 11879653521) (lf 121510733373595) (lf 3252619) (lf 747687700647411734))) (node (node (node (lf 112159850864778) (lf 127554355527716) (lf 112159850864778) (lf 112159850864778)) (lf 8389107741) (lf 7584210991) (lf 981871586225520670)) (node (node (lf 981886983952629915) (lf 9224281861844227407922) (lf 981886983952629915) (lf 981886983952629915)) (lf 119310502125765) (lf 69827243499579) (lf 1062960573539254346)) (node (lf 128104447385737) (lf 5436465169) (lf 3162407) (lf 6567806580245934718990)) (node (lf 101716973625493) (lf 14832853149) (lf 3359103) (lf 1044928579017981974))) (node (node (node (lf 7674566190327676371080) (lf 127554489745446) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819292335) (lf 132507192074449) (lf 8855419026968287068190)) (node (node (lf 52228882915343) (lf 135253084520516) (lf 52228882915343) (lf 52228882915343)) (lf 1663051) (lf 9445872513899808129212) (lf 90169080578056)) (node (lf 90673421238059478307651596) (lf 134705007206597) (lf 3522881) (lf 747678904554274836)) (node (lf 855785096552530086) (lf 17114587295) (lf 8043492064049366286352) (lf 15570108438)))) (node (node (node (node (lf 40134926082057) (lf 129752707727386) (lf 40134926082057) (lf 40134926082057)) (lf 67624059232283) (lf 1621361843598065704) (lf 711654505984540700)) (node (node (lf 5838675991) (lf 8707773023381373927466) (lf 5838675991) (lf 5838675991)) (lf 1515697) (lf 139104664330421) (lf 137449759055994)) (node (node (lf 12080971941) (lf 137454523727976) (lf 12080971941) (lf 12080971941)) (lf 130306960629957) (lf 2105597) (lf 130851011411976)) (node (lf 8781505959783715618958) (lf 14564384921) (lf 3539297) (lf 97866467393556))) (node (node (node (lf 13624369291) (lf 7453286336677250744356) (lf 13624369291) (lf 13624369291)) (lf 138001260109979) (lf 1007691) (lf 8043699236229295472668)) (node (node (lf 32437673631771) (lf 107764085456946) (lf 32437673631771) (lf 32437673631771)) (lf 179226167328839) (lf 113643749955258445950812216) (lf 1157522972178006058)) (node (lf 57727112224777) (lf 122609439695047) (lf 3457297) (lf 111060070252556)) (node (lf 1466419) (lf 1126021967399051466) (lf 3449251) (lf 11006148630))) (node (node (node (lf 43432789811215) (lf 135250937036836) (lf 43432789811215) (lf 43432789811215)) (lf 16980091061) (lf 140203773255855) (lf 7600896314765679738910)) (node (node (lf 51129237069845) (lf 134152364916786) (lf 51129237069845) (lf 51129237069845)) (lf 128107668906183) (lf 140204578660539) (lf 17249026170)) (node (lf 8560118009301034123400) (lf 7583965201) (lf 3309863) (lf 7231925395697705566222)) (node (lf 134702859460757) (lf 16980353229) (lf 5756068777307456864272) (lf 11945787414))) (node (node (node (lf 221205) (lf 135251071254566) (lf 221205) (lf 221205)) (lf 17114325167) (lf 9445818464107209818288) (lf 7896026211044618059816)) (node (node (lf 999903581619609742) (lf 130855172161606) (lf 999903581619609742) (lf 999903581619609742)) (lf 113263389532298) (lf 69826975227999) (lf 91268592222216)) (node (lf 25841409253391) (lf 1098999269854716052) (lf 3227973) (lf 1044916484389912596)) (node (lf 1107989974220161190) (lf 761945) (lf 8043618164838932889616) (lf 16509747222))))) (node (node (node (node (node (lf 1130630) (lf 6567788572444494970906) (lf 1130630) (lf 1130630)) (lf 3825541145) (lf 1826977) (lf 7895909108658213191704)) (node (node (lf 1220629) (lf 97867943788586) (lf 1220629) (lf 1220629)) (lf 1056831) (lf 2007219) (lf 8043618184630142189620)) (node (node (lf 1319071) (lf 127556905664586) (lf 1319071) (lf 1319071)) (lf 44535388872717) (lf 140204578693311) (lf 8707664918298619166728)) (node (lf 97318524510351) (lf 135254830153943) (lf 3260743) (lf 90169885884436))) (node (node (node (lf 110512261243017) (lf 91270471270436) (lf 110512261243017) (lf 110512261243017)) (lf 103916399648939) (lf 136355549880520) (lf 9297870667660967264284)) (node (node (lf 5838921751) (lf 130853293113386) (lf 5838921751) (lf 5838921751)) (lf 9445588753034933305504) (lf 17114800375) (lf 10805673996)) (node (node (lf 161631833489447) (lf 135255903092846) (lf 161631833489447) (lf 161631833489447)) (lf 1695823) (lf 3482023) (lf 9224443968341068857352)) (node (lf 3288702993) (lf 14564270233) (lf 3285391) (lf 129752305074196))) (node (node (node (lf 42334217707533) (lf 7453376408669798318116) (lf 42334217707533) (lf 42334217707533)) (lf 9224227824150619963546) (lf 62129722466349) (lf 9298140883638609985564)) (node (node (lf 3959676955) (lf 108863597101106) (lf 3959676955) (lf 3959676955)) (lf 117661570228358) (lf 9445854497302812229816) (lf 909824986230177825)) (node (lf 97318121824393) (lf 131405532717199) (lf 3522841) (lf 9224443970540092112908)) (node (lf 1482805) (lf 6241820749) (lf 3219847) (lf 1062940778772611094))) (node (node (node (lf 113810124955783) (lf 93469628776486) (lf 113810124955783) (lf 113810124955783)) (lf 4228309023) (lf 1974385) (lf 9371783745845017919518)) (node (node (lf 103914386137229) (lf 9076870038840868192306) (lf 103914386137229) (lf 103914386137229)) (lf 119310502109321) (lf 68727732019293) (lf 81372987424776)) (node (lf 12483649674) (lf 16174948557) (lf 3473717) (lf 9224263827654508593166)) (node (lf 30239992635415) (lf 14967070935) (lf 5829873768000938803216) (lf 1126007667169984534)))) (node (node (node (node (lf 11208351879) (lf 7231925402294775332890) (lf 11208351879) (lf 11208351879)) (lf 16711622839) (lf 1777825) (lf 7526983234382605828120)) (node (node (lf 117108525703317) (lf 9224173771055123808298) (lf 117108525703317) (lf 117108525703317)) (lf 1564849) (lf 137455464251570) (lf 8043708259921224646714)) (node (node (lf 1351717) (lf 135253487173706) (lf 1351717) (lf 1351717)) (lf 130306155323595) (lf 9445881521099197104318) (lf 9224263824355973709832)) (node (lf 131403384971431) (lf 5973401625) (lf 3457357) (lf 7231889370199221420052))) (node (node (node (lf 10403029131) (lf 7305676355290286866468) (lf 10403029131) (lf 10403029131)) (lf 105015911276715) (lf 909421) (lf 6862972507520915324956)) (node (node (lf 84628054252200188107210772) (lf 9076843012845057409066) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 117111747322053) (lf 136905775308983) (lf 141298653020182)) (node (node (lf 95668787273862) (lf 9224444023316650246252) (lf 95668787273862) (lf 95668787273862)) (lf 52232104501263) (lf 3211529) (lf 90169349013516)) (node (lf 11879702697) (lf 67626341195803) (lf 3506545) (lf 765696601867108374))) (node (node (node (lf 1207006484530167821) (lf 8707773020082839044132) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 4094074925) (lf 16108069068) (lf 8043537107742221467678)) (node (node (lf 120409073885339) (lf 111062620389426) (lf 120409073885339) (lf 120409073885339)) (lf 57729259986953) (lf 69827377979483) (lf 13154656324)) (node (lf 128104984289445) (lf 8781650092566125265038) (lf 3227941) (lf 84671925010446)) (node (lf 101716973740181) (lf 14832853205) (lf 3473789) (lf 891806189405683734))) (node (node (node (lf 82209907429036952849072140) (lf 8781451911086266007590) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12819325103) (lf 111225898279994892218925104) (lf 8043708244528061857822)) (node (node (lf 34636696870935) (lf 127556503011396) (lf 34636696870935) (lf 34636696870935)) (lf 7969930299079227113608) (lf 139105067180253) (lf 84671522357256)) (node (lf 59926403964941) (lf 1744981) (lf 3440961) (lf 130851414065166)) (node (lf 93696104730989123407855638) (lf 17114587351) (lf 6862900443329807499280) (lf 13556596758)))) (node (node (node (node (lf 1122313) (lf 108861986488346) (lf 1122313) (lf 1122313)) (lf 12416524441) (lf 1621361844068098120) (lf 918817891967926296)) (node (node (lf 116560313385109) (lf 8781541985277836836906) (lf 116560313385109) (lf 116560313385109)) (lf 1548465) (lf 139104933028053) (lf 9298140900131284402234)) (node (node (lf 12080971941) (lf 9224444004624952574026) (lf 12080971941) (lf 12080971941)) (lf 130306960629963) (lf 1056889) (lf 9224281838754483224584)) (node (lf 131404458745999) (lf 14564384981) (lf 3440993) (lf 8781415872393642328084))) (node (node (node (lf 11476787339) (lf 8781415881189735350308) (lf 11476787339) (lf 11476787339)) (lf 138001528610971) (lf 1007727) (lf 9150422815860589019164)) (node (node (lf 972878685320454280) (lf 9224480015829785559082) (lf 972878685320454280) (lf 972878685320454280)) (lf 1630279) (lf 1144050661371592886) (lf 10805788698)) (node (lf 22542605918217) (lf 131405666967755) (lf 3293453) (lf 97865930522636)) (node (lf 16174686377) (lf 138003676356811) (lf 3277175) (lf 765702099425329174))) (node (node (node (lf 112160656171146) (lf 129753378816036) (lf 112160656171146) (lf 112160656171146)) (lf 12685107381) (lf 140203907735759) (lf 8043564129339985739806)) (node (node (lf 981886983952621706) (lf 127555295051826) (lf 981886983952621706) (lf 981886983952621706)) (lf 128106595147973) (lf 17114833147) (lf 15839010924)) (node (lf 128105521160329) (lf 7583965261) (lf 3211559) (lf 93468018163726)) (node (lf 134702591025317) (lf 14832804045) (lf 3383707) (lf 1071950177184858134))) (node (node (node (lf 7674638256168252850316) (lf 129753513033766) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819292319) (lf 132507057856721) (lf 9150566932148176764958)) (node (node (lf 52231030431771) (lf 137452107808836) (lf 52231030431771) (lf 52231030431771)) (lf 1486237360290627659) (lf 9445872510601273245884) (lf 8781388844198808289288)) (node (lf 90673421238059478307602444) (lf 121510330671253) (lf 3547567) (lf 765693303332192276)) (node (lf 1107989974287311026) (lf 9371950412022486253726) (lf 783705503087034384) (lf 15838576662)))) (node (node (node (node (lf 1188972293469110281) (lf 130852219371546) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 34638576050203) (lf 136905372803273) (lf 6862900449926877265948)) (node (node (lf 30238650343447) (lf 8781559999676346351658) (lf 30238650343447) (lf 30238650343447)) (lf 1515681) (lf 1135043461982617780) (lf 10805641224)) (node (node (lf 1474725) (lf 130857722298476) (lf 1474725) (lf 1474725)) (lf 130305886822541) (lf 2105593) (lf 134149546344456)) (node (lf 8781505959233624260750) (lf 14564368585) (lf 3178857) (lf 107762072190996))) (node (node (node (lf 13624500363) (lf 97867541135396) (lf 13624500363) (lf 13624500363)) (lf 138001260044443) (lf 1007659) (lf 8043708243428550230044)) (node (node (lf 50029859676187) (lf 8560172053591711318066) (lf 50029859676187) (lf 50029859676187)) (lf 118211393167559) (lf 113643749955258445145505848) (lf 909820594022334506)) (node (lf 97318121824421) (lf 131405532717255) (lf 3490065) (lf 127552744914956)) (node (lf 3691421747) (lf 999920078253801626) (lf 3473785) (lf 1125990074983677974))) (node (node (node (lf 43433863553039) (lf 137449960325156) (lf 43433863553039) (lf 43433863553039)) (lf 4228341815) (lf 139654084813006) (lf 8043618172535514284062)) (node (node (lf 85837127663781805736280076) (lf 135251876560946) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 128106595147913) (lf 1144052860663316666) (lf 1099008062255956076)) (node (lf 1400875) (lf 14027448525) (lf 3326247) (lf 7453286324582622838798)) (node (lf 134702322458773) (lf 8523604055) (lf 5829855753602429288464) (lf 1071954575231434774))) (node (node (node (lf 417813) (lf 137450094542886) (lf 417813) (lf 417813)) (lf 17114325151) (lf 9445818464106941382832) (lf 8043618178033072422952)) (node (node (lf 1318945) (lf 137452242026566) (lf 1318945) (lf 1318945)) (lf 119860459298954) (lf 115457138711704186634616894) (lf 8781397851398063046664)) (node (lf 61026049810471) (lf 1761367) (lf 3293509) (lf 1071938082556788756)) (node (lf 3825655861) (lf 106390194915959185433296928) (lf 8043681215233716191248) (lf 16778215446))))) (node (node (node (node (node (lf 9597689991) (lf 91269800181786) (lf 9597689991) (lf 9597689991)) (lf 8120639513) (lf 1810641) (lf 8043483061248158040088)) (node (node (lf 5704687637) (lf 8560090984400371990570) (lf 5704687637) (lf 5704687637)) (lf 96718788214909369626001440) (lf 2056439) (lf 8043618185729653817398)) (node (node (lf 1319069) (lf 129755928952906) (lf 1319069) (lf 1319069)) (lf 59928551661581) (lf 140204310388959) (lf 8781451894593591590920)) (node (lf 131403519221931) (lf 135254427492550) (lf 3293511) (lf 6567788569145960087572))) (node (node (node (lf 900803498022609030) (lf 8781397866791225835556) (lf 900803498022609030) (lf 900803498022609030)) (lf 103916399583387) (lf 136355549880488) (lf 9371657643955939688476)) (node (node (lf 47832447049751) (lf 134151828045866) (lf 47832447049751) (lf 47832447049751)) (lf 1613893) (lf 16712130743) (lf 10805690382)) (node (node (lf 161631833538599) (lf 137454926381166) (lf 161631833538599) (lf 161631833538599)) (lf 44535523106831) (lf 3514795) (lf 765688905285681164)) (node (lf 7583703085) (lf 16711884953) (lf 3408241) (lf 130851816718356))) (node (node (node (lf 42334217805837) (lf 108862657576996) (lf 42334217805837) (lf 42334217805837)) (lf 9224218816401005428890) (lf 139104396091597) (lf 9371927859933582409756)) (node (node (lf 6107160603) (lf 8560181060790966075442) (lf 6107160603) (lf 6107160603)) (lf 1646665) (lf 9445854497302006923448) (lf 909824989921361970)) (node (lf 101716168335497) (lf 131406606491847) (lf 3391773) (lf 6272559595874242691086)) (node (lf 64324987412517) (lf 6241820701) (lf 3375485) (lf 1071947978161569814))) (node (node (node (lf 113811198697607) (lf 7453286337776762372134) (lf 113811198697607) (lf 113811198697607)) (lf 4228243487) (lf 62129856946281) (lf 8043681222930297585694)) (node (node (lf 8117414157133615939724) (lf 9224443991430813040690) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 128106595131529) (lf 114852675792889672658288700) (lf 9126985736)) (node (lf 102266259726474) (lf 14027432081) (lf 3359031) (lf 111060204470286)) (node (lf 65424633258023) (lf 14967070927) (lf 6862891436130552741904) (lf 909835981346619414)))) (node (node (node (node (lf 13355835527) (lf 97866870046746) (lf 13355835527) (lf 13355835527)) (lf 12416622761) (lf 1712289) (lf 8043492068447412797464)) (node (node (lf 98966516727957) (lf 107763548586026) (lf 98966516727957) (lf 98966516727957)) (lf 1564833) (lf 2007157) (lf 8043735281518988918842)) (node (node (lf 160531650773029) (lf 137452510462026) (lf 160531650773029) (lf 160531650773029)) (lf 121509793849541) (lf 9445881518900173848766) (lf 111059801817096)) (node (lf 105015105904783) (lf 5973385241) (lf 3318163) (lf 7305676346494193844244))) (node (node (node (lf 11476770955) (lf 7453250307880231714852) (lf 11476770955) (lf 11476770955)) (lf 105015911276699) (lf 1007725) (lf 7600896313666168111132)) (node (node (lf 84628054252200188107194376) (lf 8781713122063677227050) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 13691846853) (lf 17114783959) (lf 1318934)) (node (lf 100066833784966) (lf 61028197523471) (lf 3293449) (lf 91268860657676)) (node (lf 11879702673) (lf 67626072629275) (lf 3539313) (lf 10334978070))) (node (node (node (lf 85771571798154) (lf 8781559996377811468324) (lf 85771571798154) (lf 85771571798154)) (lf 4094074909) (lf 16913375436) (lf 837756396002181150)) (node (node (lf 837756402579759242) (lf 8560199075189475590194) (lf 837756402579759242) (lf 837756402579759242)) (lf 57729259970569) (lf 69827377979451) (lf 13288874054)) (node (lf 101716168319113) (lf 8781650092016033906830) (lf 3309861) (lf 90169483231246)) (node (lf 103915996995749) (lf 14832853197) (lf 3506557) (lf 909820588183601174))) (node (node (node (lf 82209907429036952849055752) (lf 107763280150566) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819325087) (lf 132507192107241) (lf 8043735266125826129950)) (node (node (lf 52228882915351) (lf 129755526299716) (lf 52228882915351) (lf 52228882915351)) (lf 8560262142083443769480) (lf 139105067180221) (lf 6567779555349635563528)) (node (lf 33538124849165) (lf 134704738771141) (lf 3473729) (lf 137448483930126)) (node (lf 135802102669479) (lf 17114587343) (lf 7526983229984559317008) (lf 1044946171204288534)))) (node (node (node (node (lf 22541666230281) (lf 111061009776666) (lf 22541666230281) (lf 22541666230281)) (lf 16711622825) (lf 1621361844068098088) (lf 8043618169236979400728)) (node (node (lf 116560313417877) (lf 9224263843047671382058) (lf 116560313417877) (lf 116560313417877)) (lf 1548449) (lf 139104933028021) (lf 9371927876426256826426)) (node (node (lf 12080971941) (lf 129757942218856) (lf 12080971941) (lf 12080971941)) (lf 130305886871693) (lf 1056881) (lf 127552476479496)) (node (lf 7010555477762724118670) (lf 14564384969) (lf 3490145) (lf 9224137730163476873236))) (node (node (node (lf 13624270987) (lf 9224137738959569895460) (lf 13624270987) (lf 13624270987)) (lf 102816351084699) (lf 909387) (lf 9297996768450533867548)) (node (node (lf 1269787) (lf 7305793456577180106802) (lf 1269787) (lf 1269787)) (lf 179225630408775) (lf 2039929) (lf 17248239642)) (node (lf 57727112241189) (lf 114912858300559) (lf 3244303) (lf 107761535320076)) (node (lf 16174686353) (lf 122610245001371) (lf 3375481) (lf 801730896981164054))) (node (node (node (lf 112160656195725) (lf 130852890460196) (lf 112160656195725) (lf 112160656195725)) (lf 16980091067) (lf 140203907735727) (lf 8043591150937750011934)) (node (node (lf 1286173) (lf 129754318340146) (lf 1286173) (lf 1286173)) (lf 110514274869385) (lf 16980598971) (lf 17248911468)) (node (lf 8560081976655523119240) (lf 5436448785) (lf 3227943) (lf 8781415869095107444750)) (node (lf 134702591025301) (lf 16980353237) (lf 3506559) (lf 1125993373518610454))) (node (node (node (lf 7674638256168252850312) (lf 130853024677926) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 17114325175) (lf 9445818464107210014928) (lf 9298140884738121613342)) (node (node (lf 999887088878043278) (lf 111063962566726) (lf 999887088878043278) (lf 999887088878043278)) (lf 120410416455883) (lf 2089087) (lf 6567788562548890320904)) (node (lf 1433647) (lf 134704470204565) (lf 3178821) (lf 909808493555531796)) (node (lf 1107986675685277862) (lf 778333) (lf 819734300642869264) (lf 15972810774)))) (node (node (node (node (lf 1188989886728896521) (lf 135250265948186) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 67624193450011) (lf 136905372803241) (lf 7526983236581629083676)) (node (node (lf 47830836387863) (lf 9224281857446180896810) (lf 47830836387863) (lf 47830836387863)) (lf 2105529) (lf 2023543) (lf 1071945231127920648)) (node (node (lf 1368103) (lf 134156257230956) (lf 1368103) (lf 1368103)) (lf 8117504253868195217548) (lf 2105585) (lf 135249057988616)) (node (lf 3288719405) (lf 16711885013) (lf 3211625) (lf 9224263830953043476500))) (node (node (node (lf 7453250302387237781643) (lf 8707664933691781955620) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7010609527555859234970) (lf 614443) (lf 8043744272225569259548)) (node (node (lf 3959660571) (lf 8781532982476628590642) (lf 3959660571) (lf 3959660571)) (lf 117661570236615) (lf 136905775456441) (lf 11408850977)) (node (lf 101716168335525) (lf 113813078204559) (lf 3522833) (lf 129751768203276)) (node (lf 102816619602099) (lf 1126021967399051418) (lf 3506553) (lf 801731996492808214))) (node (node (node (lf 1216014783430656015) (lf 8781713118765142343716) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 4228341807) (lf 139654084812974) (lf 8855274911780210950174)) (node (node (lf 85837127663781805736230924) (lf 137450899849266) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 128107132035269) (lf 68727732084845) (lf 1126035157578367094)) (node (lf 3154485291) (lf 14027448521) (lf 3391789) (lf 97866064740366)) (node (lf 9002857885867424759972) (lf 6376054815) (lf 684626311150501904) (lf 1125997771565187094))) (node (node (node (lf 221207) (lf 9224434977634488516646) (lf 221207) (lf 221207)) (lf 9371806279240076607646) (lf 9445818463007429755056) (lf 981886979388424236)) (node (node (lf 270365) (lf 9224416980828165046342) (lf 270365) (lf 270365)) (lf 119860593516682) (lf 115457138711704186097745982) (lf 7305676339897124077576)) (node (lf 61026049810447) (lf 65426780905495) (lf 3342661) (lf 1125981278890541076)) (node (lf 3825655833) (lf 1827037) (lf 5829873772398985314328) (lf 1126030756914511894))))) (node (node (node (node (node (lf 11208302727) (lf 6567806586843004485658) (lf 11208302727) (lf 11208302727)) (lf 12416639157) (lf 1810593) (lf 6198817661073102192664)) (node (node (lf 29139004497941) (lf 8707664936990316838954) (lf 29139004497941) (lf 29139004497941)) (lf 1564861) (lf 2023603) (lf 8043681238323460374586)) (node (node (lf 1319065) (lf 130855440597066) (lf 1319065) (lf 1319065)) (lf 100344827939109294114897932) (lf 9445881521099734106334) (lf 107761266884616)) (node (lf 131403519221903) (lf 135254830145734) (lf 3342663) (lf 7453232284685629177876))) (node (node (node (lf 900812294652559497) (lf 9224119724561060380708) (lf 900812294652559497) (lf 900812294652559497)) (lf 138001394393259) (lf 131957033337000) (lf 8043537106642709839900)) (node (node (lf 1253401) (lf 135251339690026) (lf 1253401) (lf 1253401)) (lf 178125984563269) (lf 140204444672215) (lf 10805739540)) (node (node (lf 100617059377319) (lf 137455329034356) (lf 100617059377319) (lf 100617059377319)) (lf 43435743043599) (lf 3547567) (lf 9395421196)) (node (lf 3288670225) (lf 1794139) (lf 3457393) (lf 137448886583316))) (node (node (node (lf 1207006483456327693) (lf 9224263839749136498724) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 9224227823600260169882) (lf 138554573168844) (lf 6715371534432717832222)) (node (node (lf 50031738740763) (lf 8781541989675883348018) (lf 50031738740763) (lf 50031738740763)) (lf 57729259987013) (lf 9445854496202495295672) (lf 11946696754)) (node (lf 128104447402121) (lf 8191291231262545068174) (lf 3178789) (lf 765690004797308942)) (node (lf 93091568025198314593337364) (lf 6241755165) (lf 3391869) (lf 801734195516096534))) (node (node (node (lf 7600770206283894702214) (lf 97867675353126) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 8523341855) (lf 111225898279995991998988336) (lf 7896125284738862252062)) (node (node (lf 8117414157133615890572) (lf 9224263857341322543172) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 128107668906121) (lf 114852675792889672121417788) (lf 1071931485487022088)) (node (lf 24741897609229) (lf 16174948553) (lf 3350935) (lf 127552879132686)) (node (lf 65424633258007) (lf 17114587355) (lf 8043483056850111528976) (lf 13288128534)))) (node (node (node (node (lf 13356032135) (lf 8781451904489196240922) (lf 13356032135) (lf 13356032135)) (lf 12416622745) (lf 9445732885817342951584) (lf 6715371531134182948888)) (node (node (lf 116558702772373) (lf 108863060230186) (lf 116558702772373) (lf 116558702772373)) (lf 2105535) (lf 66528305913909) (lf 8855419042361449857082)) (node (node (lf 160532187643941) (lf 8781713139655863271498) (lf 160532187643941) (lf 160532187643941)) (lf 130305886871749) (lf 1056895) (lf 8707773004689676255240)) (node (lf 131404458746027) (lf 5973286937) (lf 3375457) (lf 7453250299084138692628))) (node (node (node (lf 13624254603) (lf 93469494558756) (lf 13624254603) (lf 13624254603)) (lf 105015911211163) (lf 893003) (lf 8043618171436002656284)) (node (node (lf 101715094446217) (lf 9076870034442821681194) (lf 101715094446217) (lf 101715094446217)) (lf 14228717765) (lf 17114783927) (lf 2105366)) (node (lf 100067236438150) (lf 61029271330831) (lf 3326217) (lf 93467883945996)) (node (lf 16174686383) (lf 138003542139083) (lf 3211639) (lf 1071941381091704854))) (node (node (node (lf 918820095555379338) (lf 9224281854147646013476) (lf 918820095555379338) (lf 918820095555379338)) (lf 4094009373) (lf 1957999) (lf 918821190502809630)) (node (node (lf 981871590655615114) (lf 8781560004074392862770) (lf 981871590655615114) (lf 981871590655615114)) (lf 114912455614661) (lf 68727731871803) (lf 17248632906)) (node (lf 128105521160357) (lf 7583965263) (lf 3326245) (lf 91268994875406)) (node (lf 99517816152213) (lf 16980353243) (lf 3539325) (lf 11408850966))) (node (node (node (lf 6493974569610265067656) (lf 111061815083046) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 17114325179) (lf 132507192107185) (lf 8043744273325080887326)) (node (node (lf 34636696870927) (lf 130855037943876) (lf 34636696870927) (lf 34636696870927)) (lf 8560262142083443753096) (lf 9445872513900345000124) (lf 7453223270889304653832)) (node (lf 59926403915789) (lf 119311307415701) (lf 3506497) (lf 9224443971639603740686)) (node (lf 105015642841255) (lf 14966972575) (lf 7895918111459421437968) (lf 1126010965704917014)))) (node (node (node (node (lf 40133852274697) (lf 127553684439066) (lf 40133852274697) (lf 40133852274697)) (lf 16711622809) (lf 1621357445551554600) (lf 7896125281440327368728)) (node (node (lf 2080579607) (lf 111062083518506) (lf 2080579607) (lf 2080579607)) (lf 2105533) (lf 136905641074869) (lf 88520082333708)) (node (node (lf 1376421) (lf 135255500439656) (lf 1376421) (lf 1376421)) (lf 130306155323589) (lf 2105599) (lf 129751499767816)) (node (lf 8781442908838841073806) (lf 16711885015) (lf 3514795) (lf 7453286327881157722132))) (node (node (node (lf 11476885643) (lf 7231925407792333471780) (lf 11476885643) (lf 11476885643)) (lf 138001260109995) (lf 909355) (lf 9371783744745506291740)) (node (node (lf 2080612379) (lf 7453367409167124955186) (lf 2080612379) (lf 2080612379)) (lf 179226167279687) (lf 66528440393833) (lf 11007172644)) (node (lf 57727112241161) (lf 131405666967751) (lf 3293455) (lf 9224263826554996965388)) (node (lf 1080961229026295952) (lf 138003407790235) (lf 3424633) (lf 909817289648668694))) (node (node (node (lf 1171471) (lf 134151425392676) (lf 1171471) (lf 1171471)) (lf 12685058205) (lf 132507191861423) (lf 8043600158137004769310)) (node (node (lf 15944730714125) (lf 130853829984306) (lf 15944730714125) (lf 15944730714125)) (lf 128107132035271) (lf 17114816731) (lf 16778535034)) (node (lf 8560118005452542083208) (lf 5436416017) (lf 3260711) (lf 9224137726864941989902)) (node (lf 103915996881045) (lf 14832803997) (lf 3539327) (lf 909824986230177814))) (node (node (node (lf 188437) (lf 134151559610406) (lf 188437) (lf 188437)) (lf 12819226783) (lf 9445818464107210014896) (lf 9371927861033094037534)) (node (node (lf 8191210140627843104910) (lf 129755660517446) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 119860593524939) (lf 69827243729007) (lf 7453232278088559411208)) (node (lf 26941189316623) (lf 1098999269854716100) (lf 3195205) (lf 9932292116)) (node (lf 1107989974287311014) (lf 778329) (lf 7600842263873569800208) (lf 16375513110)))) (node (node (node (node (lf 1188989886728962057) (lf 137449289236506) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 67623924949019) (lf 132506789159081) (lf 7895918118056491204636)) (node (node (lf 47832447000599) (lf 127554758180906) (lf 47832447000599) (lf 47832447000599)) (lf 1450145) (lf 1684415537923154006) (lf 1107974028146950152)) (node (node (lf 1324087980348211239) (lf 135255768875116) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 8707854109071898132620) (lf 3350935) (lf 137448081276936)) (node (lf 3288719377) (lf 14564368537) (lf 3309929) (lf 9224281845351552991252))) (node (node (node (lf 24740957921293) (lf 9224173767756588924964) (lf 24740957921293) (lf 24740957921293)) (lf 9224227824150620029098) (lf 1941613) (lf 8855419025868775440412)) (node (node (lf 6107144219) (lf 9224254840246463135794) (lf 6107144219) (lf 6107144219)) (lf 113263121064070) (lf 136905641238713) (lf 11409825834)) (node (lf 92919941079177) (lf 131406606491851) (lf 3424537) (lf 130851279847436)) (node (lf 12550840499) (lf 1126020867820175514) (lf 3539321) (lf 909818389160312854))) (node (node (node (lf 1216014783430770703) (lf 9224434976534976888868) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 8523341883) (lf 131957436039342) (lf 9150422816960100646942)) (node (node (lf 86322065875085) (lf 8707908135768241799218) (lf 86322065875085) (lf 86322065875085)) (lf 114912455598217) (lf 68727732084829) (lf 76974940848136)) (node (lf 12483674283) (lf 16174948559) (lf 3457325) (lf 8707664921597154050062)) (node (lf 9002857885867424759956) (lf 6375989279) (lf 7526956208386795044880) (lf 909834881834975254))) (node (node (node (lf 417815) (lf 7231925411090868355114) (lf 417815) (lf 417815)) (lf 516153) (lf 2023669) (lf 1144046255204073516)) (node (node (lf 270361) (lf 8781713137456840015942) (lf 270361) (lf 270361)) (lf 1679437) (lf 140204578824415) (lf 93467615510536)) (node (lf 61026049777679) (lf 135804250415303) (lf 3162439) (lf 6125012668180596998164)) (node (lf 8120639543) (lf 1827033) (lf 6862891440528599253016) (lf 6567779565245240213530))))))
set_option maxRecDepth 524288 in
private def p15903 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x38614780e084530a3c11442a1851e263214ec28f12b50a5e147840e848f0a3c1514245848a0a1c123428f851e1aac49e84310da90a3e49f82a1053a0a5c14786510d921ad2328c977125a1942355c6ab127f12244bb46cf85fe0c8c17c46af8ade19d231ac0bb0c691a264b682a88ca31b3c35741f787c2099c0fb46398c7219a405c86888c9b186432880c10c991b6611d81628d9f01fc367893f0db1274e09b812093a30df40f4855a8adf1a4c05c86428a4314842b749cf92d60aa206fc02b01be014a4e6c00512c5198e2658662939700ec0b149c9807605924e3c02f06220be24e2c00f058125de36c842d12ed1b3e21c86ce8d7304d409046ab8d7201fc3554947928e04822d0c51f0b4115ce11d8572893f12dc24f497192e20a9a4e1c17f0241270601681608adb171c2b649bf806e08ec0b249bd92de04324ddc02f062a0be24cec2c7133917262e482b4933b267415a49b987360e4c15e47c580fe1f1209fc13f022d26de0a081168d6b1ad435982a2926b24d408b49b586c6257a4d9c107080e04142058377011d26c603f87f4935f073c08d49ad810220424d5c35f057d26a61068158934f06cc08b49a583a604624d1c48910752686007800d0e9d166e19b859a8417082c2614991900201f43dc4955918607e603f87e683eb07e414481f492a31f04244869580fe219a2e1c215098517060a984c28b630b4c15645a98a8e1652070c0cf020a0384207459d85ca0aba2cdc2cf057d166616982be8b2b04cc086458d83d204922b3c1790249152e16582b6846704c408b4229845208ca29cc1d312a108ce11982a28a37075c08d404980d2012227ac1c30a960442231c17508c6117a209c41309ea118c22d42d585aa0024012450f891221a227ec4f5093d03fe07f853883e308240f844bb871a26420d0c5150341093e288824e8843146c21040fd8a2612ea06dc0fd01b513ee28784fa8973143c27e41018a2612e2036c10100d901ae080806a88d7145423540ad81fe02b2055c0ff0155139628884e489cf144427344678a2a119a297c5670a5d14ce2c685328a5b1634296458b8b52162a2afc5a90abd14c62d885308b27170c2ce452b8b8614aa2c8c5c10b350fee2cc83fa8adf164c1fd456d8b220fea142c56f050914662b682848933146424c458f82021a5228ec39b0b1d145e28c895480e30424038406f821201ba039c10900e5039608280e481f3040c07c447b8a3a11ea23cc51d08f111de28e847688eb147423a44f38a3213ca263c51b098d143628b850c898b146c26244c38a36130a07ac10301e903de08180f68a17145c28545098a2e1422283c5170a0d13c628c84f089df14642774573805a058a03ac10900e915c601d82fc869b0a141fd85950ae10d2614285730ae1066e1a684010691065e0cb828b0335267e01b823502c9002e019800a92e725cc15a499d8b920a9a496c5190a2e08ec49684da8a6f163429b42b986fa0ae2250c4b70941266e09b81228b6712842c185a38b4616ca496c3b7125926660048002932f250409249958aa615da2bdc58d058e15ec1534993928a049202dc2c7054d016602c805b0ca5264607e8089040602b24c7c0af012501d61b481b500e926361b083cd081d11a628a846883430684233449989320f5427749898a32084424a84c281cf0414073424f84a2139a06ec0fd049e00fc06e4539840a0e441fd85390155156e2ad81228b2f00b4001404f862200bc027453b8b2e14ea34ac1a906b201aa322c375055d18de16a82ac8c4b1a543228637018e189234ac9890cc602ec34a498b929a11aa4c4c0c1017219da2e9c1bd048116e601a80028a7f16e429f456b8ad60a122b2c5d30ac915062cb8540930f00d400545398a7e16e42c945238a4614e24c2c03b000516be2e185ae930700bc001498186ea0ac24bfc96d054d25f617282ac92db25b4087453d806624ba293c5270a7925ee00380028017002c00145a78a46169a010c021000525e60a8811692ef24f436a49758072000a4b9c2a90b9315d42bf45c78b92171a4b8c57d0a9e04424b7c947024525b62a6896b8b1a15ea2a1c5270a8525a611a81c092cf00dc00149658062034a11cc2390199250e00e85510a531704294455b8ab6250c15b49638062000a2c7c36112c507de1fd84fb0ba2163a0f8c271024e07dc0f8496385560baa4adc35d07ca25744ad840f05ea25861cd82b088fb14741b3847c92bf147423e495d87960f3415845698ad20a124adc35d081e0b441a341f7890e07da2dbc02b00991656293859883e3049c0f845218a4216da2aec5c90ab91496292859507f525661ff83468ba3174c2e844218842131a4abc39b06c20aac177495587b213ca4a9c1d112a304f408c4581839e0232059c107016514d6218884a80bf017c29a85808aab155429ac5b10a69253e11b81648a8b17242a2494d850a169c2d4856c92970b4c15e41db83b6046a4a0c941056916162c685849293048408789478a8e154228fc51f0ab525162ad82b91287147c2c349418b0a16342ac46c981021b222a7c51f0a9d24b6496893f89121b2249ec51d0a32112249dc2d3084524e609a810e926f0b1c15a45478b82151a2c4c58d0b1100a6014800d000515d62e08574926b04c4090493383d2048a498c029125f001400145538b86154a496c0810d69) (q (ReplayFast.packedGroup 6 0x94434182810add02260838615020a18bc08485f90206196c20580fb050a15a42a085c7002e1a1c10a83570d1a0f141c68089069a03b405540178a8214ec1c7801686af1234249856f079213920d3c1090bf2069c0d4867b0cc21a3a141c40b0206080c100864b0caa125c10a40fd88160a6c08185d70b9e13ec24e84c3091a124c07e40c78816100c14d828d094e0dc426140c38406069c00a8285018e14ec0614281892a13ca13fc103020a02e410f8625021217c41ac824908160a6c07d8989098a082c51a867509b6104424686dd09ca172c2e685a70a4a13e41c3421f8816100c14684a906e2082a10cc50d090a142a080c40d053e115423c40fd89ca19d200bc01706ae02b4061c0d700d902f605e80c2818f00540d3853f0159030e08181050183030c31040bb88060a3426484cb0a12128c2658407052a13242788103020a03f405d80c70182133c31140bb8992100c1468509093a142c084810507ba0864080827f017617941ac83510c62114c3164101843e0e441028407052a132427882830a220eac1d4810901f60414206829f0a42149420885bd12be0404270834d050202ec2f281a90c610a0608481030bd606a432e4219880e0a5426484f10506087c201828d0a16113c284849d050208621eec103020a197c05d86328507040c082863485030424082827f017609942f2862b06b21154318427f8212040c2f5835906a219742298658843f040c08281070bfe02ec3044219850209fc14183ab0752040c07d8105081a0a7c1c885210a4a10442de85ab12be040426e84670cba02ec31840fd8992100c14684cb0a16113c284849d080e0a542788109020603ec206829f020e03f44af84590432196c2fc86930c2a1a44347851104a208141c881a906b2087c2938543069203bc075821d8b1e035c05542198212040c07d8219043a183405c86730cea17c41ee867088b3042407d8105020e18bc32186410bce181431f8219043a0f762888205072206a41ac8349043f16fc2d6810109ba119a07ec4c908060a342658509093a142c203829509e2040c08284111466087c10c821d09be03f40f5c641017219ca07ec60d093a042407d81050a2608141c880fd0b6a16ec2df85650b4e0d2427185210db602e41ef83dd01da179c31d863d03d6067c22c84b10c511b6e2278109020617c41c3819f0ce2115432944e3889e042408184e3017217c41c383510ce2114c33544e3889e042408285e7070e0d4431f84530c75137e2038295099213c40818105146a190c26f84e308fe1b6a51ac0b9079219d2306c103020a041c30680b90c09148628982050722148407e4a33889e042408180fb020a041c32d85f90d2618bc30a86910a220f24102839101fa16ec2de85a7070e1a3c229868b07be0d442924661881a0a7c20e895e8997040c0828625080e0a5426484f109a2132c081865b020a02dc31744d18206041426884cd0d5d132e0818105099618d631a866086e31204284436d86da0dc414b4a31861e0bea517c19102c928b6160835d058528ae17d835b05f928a61e6831e8933112c24c844c940308d4500418d846a272a0c1c18d0306091a168c2d1055d289e36483e505f5251e16984268d13062c22f40678212040c006833d00cd15ae09989470b2914fe29f856a810f02240438688944b0834103812c94470b244e84a21819a0f461e880e688d30b6c00482be870f06a41ac8468870b0e1c1ff8384943f08240d5812702b10fc61f880f8943b0e6c1c982c094370f441de4a19861e112a50bc035067a0be24d5c8c5135611ea0d7c1af06be23144f74a0f86860be2463c5290039014618a80508653231c194832d1181231e4678327118d27de0a082110231103e0b08163081e27da1ecc3d9141d13661f384d90a11285613c826f1391284e35584da942300ec4f8811b022e058c12989fa941f13c412a8162941b0fb413ac2750a11282e1f6826f0a11282622d8461035e257a503c2b105f60ab41cd83e507960d7414b4a05857e0b0c4eec3e313b9280e18082a693ef045c4f889f70235280601b81628adb15b427249ff82ea05824fec00102c605844fcc117023627c412989f893ef094c4fb49fb939605844fcc26b13ef06ac12349f5829a04624f9c2cd054d27c608b820d023527be00782be93db01a400e48c586ce11ea297c52f003922ee46282c9117527ae1e9829681c7075c07149e9801e0b0a4f3c293050e057c0b180330236045c0cc8259028224f24f2c03b05f114be297857c93c70b24153493f927e10624f0c12b000205824efc18b02c127761ca82a093b7062c4df49d9861a0b4414b42738076058207bc18b13ae03dc13680f881ef062c4eb842102ca09cc07b49d787de0fc423040f7806e03da4eac36705d926360818105046a03322c0c105020e16022d4c5a90aa1126612c844509320ac24bbc449089609644b6c3d909dd0d7e1af8457035e11ea4adc2c7082e0ad449fc5850b3d24f62268449125b0d8c23d442183160594000812e84430e4c1c14215842a108206dc3c90b8e15142ae84e701b608840b841a5834a119a36ac3eb04ea12c428446c9861e0be22d0c1370832168409146ab890213ca071c0e30119194618d82ac881f00b40b0826b02c50a8e236820f04f2116a107c46d08bd025604a808f041e02ca147c46d0895) (ReplayFast.packedGroup 6 0xbd61e7844685b710ec21b892a853f2274219889a85370a6c21c843512550a6e4888433121d03861468407052a0904070429986260ec4044428588761fba141c42b1225037615f82c300ce0cf406e8a1682f705ec49a4281809a103a13fc1a9124109ee215892484e310dc4874267886e241a124c42f04910996110811084c7076424d425f876e02f212ec435087a22b212dc3b705f50926218824884a309c40ca424f85fa0be417a89ef13ba27a2126c5150a261052124c42b11350886299854c803316cc00c405f80be0ad2048c3770121087e1db82fc84070b24101421d858e161c2be821b856a1b3c02d421993fe1ae2097c12f041204aa10ac14d022707440894205840a238421b8886840b10ac2188888840717244f14201840210ac219885e84032174216886083fb0b2415a41f7846e058a0f5c42b086e22820eec13502721be20d4c42d0866246a0d3c18b025d068e0ee8257011d013608281090099067e12989ca82e709a4123417185920ada096c007025903e613b80f882af01fc3a44155831604aa093c33b05fa281417c410185920aa207fc17b0ea503f61e583d305f503ee16382b681e7002416d82c081e3265415440ef8eda10b43b440e1877a005206ec9dd05f9036e1cc82bc81b300ac07040c9807627ea063c2cf13b1031650382f880db0d6c03640c3861e289a060c15705320552028c02f00a102fe1f18220817700cc5174067806a019a05cc27b07e102de01b898c815b00dc36c40ab84de1362044c03b05f5021e236842480db0d74156406b865a05fc4c9405987820ff41df401986fa0ada00bc1ab04e2049c0ca4015817600540648015017602fc05d801502060414062861a802b041400a862f0176040c0604015817602dc30680b9003201ac00b8103020a097c312825d0ca6096c32b821b021217c41248089087e0164079864d06b200fc0b885610aba14ec2d2806d08d6004c00a8411143e192a02cc403051a0162035c109020602ec05b80b90be2022408285150a2203cc33a84450cd20154020869680b3115410c40198212040c05d80b7017217c408281a30c99005e08180bb016e02e4124860d01f6041414a8407002e0fdc1fc838b071a0e441c7866f0cda03bc33280c7050618941a480fd0992134424984ee802f040c05d80b701721834044843f020a005c0fe82050402195c0778655043e189402c80f1146a136c268824f0b9a17142e8806b07b619bc255801904fe03ca035c109020602ec05b80b90be203ec292835909f603cc24e801880b3102c14a84071312125424284ee802f042408180bb016e02e42f882490c1a022421f840b01f604142068519069215a4142855f0b16169c2e785450a82005c33280db018601ac02c834d146a0f1c06c83c50c7202b4336844500260aac07982ef082203fa02cc0bb016e02e4081864b0cca04242f88249011210fc206829f07ea040423380f3083e11ec04380f109ce02ac229845500b219aa043c109020602ec05b80b90be209243068089087e0414222864d0cd200fc0b980dd010e0c1a080c057020602ec05b80b908060414206828d089e0cbc335834b057619bc1ed82190c4901ae07d80b7049215a406d85190a46042408180bb017217c4082806b007e193206dc109020602ec05b80b90be20924044843f020a0d541ac863901e61114078864d007e036a05bc0bb020602dc32d40ff83520d644c540f38206041431f80b90ce1006608181050176100c14685090c4a102c14d84c50c1a0224084810708da107420d802701fe03cc00a80190bf503fe08181050c4e02e432540f38d421a7c27b869c81df02ec077869081e302ec08181050d5d03be081810503d503b601782fa81d711b422e40d786860bf205ec02f062a0bea05dc103020a034405d408982060414068808901770a3414a829b053e1ad2055c0ab099e133433b40ab8cc6196a044c0ab01920222055c0890206041405580bf0c3502ae06280898206041405e865b01561a3c044826704ca189408086808113041405e862f0206196c206829f01561a3c23c80d70ade09441e4844f020e18540448691072208140d381090bf202ec07d80eb0c4a0f8425c85d50bae14941a48351033e1a2c22b868081d7103414f8479021217e4081865b01f6040422986810d16067c1ef83510699035e14a840701ad02ae08380bd0c2a022434881a7020a18bc08485f90206196c07d8295080e02ac2b780d78d5613c2055c1a90722081412880ab01e603c407682850a76150410e40ab84a20f241ac81a9072208141a683fb01de03ac293858f01ae03fa044c1a7017a041c30a81050c5e04242fc81030cb602ec205829b01f60a5420380ab0112080c0fe82010cf61a143418661043e1a3c312835907c2093427984c3042a15bc24e868707920e3c0fb424d820e1854082862f0206196c07d848d092e1254346856f078a0e342b641a7817a040c32d80bb020a0a5420385110d321aac2b74089817a093405581a7020e1854082862f021217e4081865b0176102c14d80fb052a101c14285690a82005c2e38687011219ec00a84bb0d1a0d5c27984c70ade106c1e4824f0d1e110433e4089817a093405581a7021217e405d866101120d64347424d8206196c082826704c6189410f86848157041405e862f0206196c14a8407049a))) (q (ReplayFast.packedGroup 6 0x16c15387e7059a2664372433780fe1faa18ec399011d0c1603d807f0eed08260d9820900e509a612982690ba509162048397138a0d2a120c241048a09ac0b0430184f2142216ac25500e5085e0d9841f1189034617082ae814b033406880390771027e1e98361012102761d282170985026e04f809b0c220294307409b8136027433c409f8c92181c04f864682fb1d3c0be8862859f094c1358072855700dc4ef42a188da116a14ec1c308a90a5e3648a31012e0a52117c18100e608bc4e5428d86220282121c32d02fe090a12ec3a106ba024212bc8bb05960b3445a424f83420aba124c3370121091e4f48a2d07ca024211cc869028b01fc3e1414382860514039422986b6088616e82ac84170a441068452802b00541fd41bd802a103a0d0c0150415060e00a8440824f005420840a7802a029a084c0150541041e00a8370820b00541274103802a049a070c01506d9036600a81828193005406440d7802a27f2063c01513f1031600a8a10816f005406340a1802a031204cc0150451025e00a829c8123005414b4073802a091a033c01500aa0be417e82ab08220af2027c01500aa16644a58001009d015616783090559013e20882fc809b0c3c1584045806a035a020c035018500b60d08072802b041408483530b6e1064356807706a60104018803700021a8c00a82ff005a0424082810704ae123c35f86a5011a023c0b381c30556009434d804382220884024404186a6040c08280cd083208d411c84a90d7d005635180150816100c0848103020a0e04021804d008a199c30f80410bdd01360848103020a041c25840438212041c02680430bc2041408386030082185a026c0970d5900561598014808b0264356404381421ab200ac6cd009a0d4c0218039005a0424356810705aa019c352804f0d36011403480a901c20d4c3568109020604140838239002a1afc353848f011a059c0de85f5013617a2027c02d020a042402786a2808b019c3528069020a041c08485d9005a1afc2ee816b008a1b4c18785de809b0d4c35680b70775010e1a9828d00860d4c0188003001a1b32021c4510d9a00b4084810705aa0d4c35681090206041408385b70d7e1a94351869b00d2106424781670bba025c2f4403f84920972016c02d020604141a98039083208e40488014805b101c206803f063a0134082802d021216dc06c403f8d96129c01f825b06a500fe02a86ad00860c0404b803e8603095c2538301060a1b441f889b28087010c255403f820a041c3008109020e184c01f85de8087042408181050086187401f85ec808704240818105008a010c2f144a7894e0d4e1a986b2894f12a425c8419016e129a25cc4a9083212e405b86be897700d450744b98952100c20383530d620ef404444b18c16176c02085fc8957042408181050c9e186402085e8895310ec36b40558212041402a86a2894f1b0421c86ba88a301dc3564015802a100c0818105080e0ef422883b881c3040c082803901c2033a24bc42f0535125609984939286048a247c6b70b021a9a23cc133021d0fe60bc83f888d701a42fb44598b06168c25043f980d2059c2f940e1876e038214ac30f05590a3601b83f8848701742aa8120847f0b4c15740e181c2040c0828295051a090c11f845180720332070c40301c1110e25b85a088331ab41ddc07f0d8d090e2018295080e0a3411f83b900290366201840704860eec06c43f98806040c0828407019e033411d83b886d300ec001811d00210d4e03e86ac8123095c2058105080e041c24181bf01210aa60bc812084b3003c1fc42578d5a01dc35340d98816100c0818295081a0a3400a80d90479090e205840302060a542068407051a12241dc801501b2090a105c36f06e60a5a002c0050b7107fe09e81c90231071e1f48382836b0e8410541ad84b213ba0d0c1ad02c105ce1b481b48293052408b40e784ae039a042c135058e26744ad8173056a25cc1a9857f0b0e151c2c8851f021e10640918121049607fc24781bb010a071c2b185a708a206820b9c99d0886256a053c20702e5007e296896b003e0aa4053845586d6024a229c08d01260f5c072444187960f9c14b4427826625221fdc18f07f5107601d822b0312059220ac95d0779060609d8180836b06d40394181830227821eac3d509dd10461e5839307c60a5a207c2af055a0e4c4f5417d82f205f443a43a382f205fc4444271826627fc090425d84ba09c216dc43105b50976217825c84b700e412d421f8072087a112c0370449036e1d180da85430b6415043fb830a091a1fcc33b057d0fde166813913d90fd619d82c2825b051c0964281805a0a0206ec035067a003406e43f189d211321f0c1e50acd0f7e236842287bb0bf426b845a84370b1c10c858512d6086a02fc0e902fe017a1edc431086e23fa1e7c2c7026a156a1e3c363078d0f2621483c7836611e21e2c343041d0f0616389cf0433156410c43bf877e240421b8894877f10ec219889287631f2c21d87e8875710d421c88e4844b08940b143a987d6141a1c8c43708761ff21c7c43d08721f521c6c46d084d0e2e21a843d11450e1e18a844a86e3146c4a9824684e309c444c4349869224121acc357115210cc4514357887610dc492435590920d4621c885a869310e44904307860e0cbe44b843911510c1e21d843d1219) (q (ReplayFast.packedGroup 6 0x1542c080b70122282415e837f05170c04284845f051626d2033c0670b7e10c444645c5890e22e22dfc5bd139608d403f88b88b7b10541e685b7077a0f9c25885810b65105619d82f9007216cc19d82f70b6e0be400083f507c600e420a40678676019c17c80390b7701f440c4067867623b402a85811412019c15f83f507d602da033c8ed0b020cec02a8a0900020bf403383e7016e0aba2d7c6eb00f21b8a1ccc3990f01138e03b84e2893f020444144138b5e164c25b8413093d16e604084ac8b6f0cec10f85ac8b6b1f842d9c07d102116b61f885a7891212b22d2c07f0f8116863e7858f80fe220a28cc5190f9d12b627887d887bb04dc20b42d98f7a01f440141098676083c150846d0a1a042418084d307ba111c000830b06260afc16c809082130cec1508109095a0fd2084c33b054211b4286800105fa0be408484a307bd143619d850d07ce0fd400082fc8b030b4c2c082ae8b17020440f458380fa207a2c0c33b009d15f625e8153010d15be0bc89d2827704ec09e80728adb0de446e44978f4e01dc3fd437980fe1fea14dc81f00fa1fea020c035061e138451882b112ba01041bc424380d2090a141c497053610b41414569844601ca123c00f048d152e0f4837d08b3116407d413982720b2c49f854a84ff04d40f4827e8acf1b5450682c28acb00e41db80d28ac7147c09045618ab209c216ac26b05a9083610682ce86cb0d94038455f862a12ea2aec03b0ab706440b04555859a27b22a2c07d1001150e41d854180fe1ee217dca2b05f60c4c048453f862212ea29dc33f0121149e188825a8a47062403943c788520f1c21143c98792108a290c2910482058a122c1c50489146603e880883070e6c0c142478796287412342458272043a04fc33b013d081e1d0824483bf081c0ef40538002014a24cc4990235091e0078246892f0bc424b45158446057a10bc22302c503de00580f6820f060408341af8ca20c6c10b412b835e04aa289c1f300e514464a1812087d3085c156439387d20fac230431d87260c72286c3e907d6116a233c94d08cd142e1a1821e89f71fe40f287d886bf02043d4423d84d60d7c11e44f98f061e8409c86e289cb139403f84f180fa2032274c3cd07c602421ddc3bb0fb1139e03e881a89cb1ddc271c0790f590ebe03e881c873f0f941d783310121009617182af073e0092270c30f12c20a52017c30f0d92030c01744df806a003408144dd92f22822017c2b1055a0d740d04021805e045c010805089b301e43d444d1846201ca258c4010961085e08b8217089504ae007812a899f1334040807f0f5d13363ed807d101d132e0f2812289930b4c211839d047d01ae1be81e900d5131619c833103420fec05b82b085830b4c16044b985ee0be401c83bc89630cfc50444ab8fd601fc465436d86120242070c13504fd0106020803501c20cd4364409f87ea000415e809f05f10b0616082bf04520db20e3c2c1038e0afa1a2c30903410a36017828c84930d1412443d787ae0dda247c6ef086a1bca234c11b03db075c03941e7827a07b40944019896e0df40f3801888a326ec18a8051068601d603a844a83e7052c08b41df83e60a1c0ef440d901201e43c8439980f201f43bb425388122562053c253014d0e1e1d084c286db0fa40de40f381e6167431b846907260f4c1f4822901210d7e143829303290d4e19382b4836327041c3835f137502f605e89bb07ca0c5414a806d05620e6c4ae8090835706ac0ca828902b101be0d8806e845f0fc403d807f0eee0d4c3f3836d0f7211441cc87e1091e1fac4ba84ab061e1fcc21687fb043e10ac20687f50f9e0d0c117801089570fc403f848f0fd600e41cc80a10fc1123e03f848f095310e43fd448f87e201fc24744a7887a1f3a1ccc07f07e20e643f584390ff6123e21e80ad0f9d0e6603f836d0f720d4c3f383f112ea0e64247422f92a6146c117445180fe0fc422889cd0e91114603f836d0f720d4c3f383f108a20c8c19387eb12ea087c247c7fb0876035c3e7445180fe0db43dc83530fce0fc422882b5058e1f8420887cf087a1fac01c805700fe10f43f5829708ab10c43f9445180f601fc3bb836d0f720fc42c3851f022e04fc08d81310f82075c09089c302f21fd43e7803708a1114e28d845193e2110600a816086db01fc1f884410f9e0db405687fa86db0fc403f84410f9e00dc1b687c10866110e4ef87f4888301fc1a987e707e210ec20687fa86db01fc1a987e707e20db43fd80ad0f9e1036218843d0fe61fac12d839908170c3c3f0436d80fe0fc421687f3087610cc21c87cf0fea1fac01b82190b0a25ac1b687e1052e0c3c25d435380fe0fc420587c1081a1f3c01b84410f7202b43fd842d0fe610cc21c82190fea1fac4b5833b05f21b2417f83530fc1110603f840d0f9e10661f88411806e103e06b8002881b01fc1f8843d087610dc3f587fb0fea0cec10f440b80fe003c1f8840712ce1f3a203c07f001e0fc421e84370fd61fd401c8102880701fc3d643fb855a0abc1ad81a087e301fc1ddc0810f59068e0d1809284ff25bc087427b859a079422141a9835209ec13f43b9859a04e44bf4399843e096c19182ff13390e5e17f825a870316144b582b50d9e0a9a1b8c42d0e2d0db61b682ff06a50db601c825b05f21fec19184330fea0cec49b87e686a7) (ReplayFast.packedGroup 6 0x122419182ff0b42106c20e899d02ae087c191848902f201fc39387f102ce121427d84370862265c4de87f505be1fca20ec5ad015a106c24485a100fe1f9c00d84370fe9106e244821f0b420c8c3ec875d02f2104c461848511b610561be81e91325104e00d843711ad102e03f87ce8807087428f86b887f304cc4de43f782ce04cc2d482a88673231c2bf41bd867206f21fac82b003620ca1f5c2c907010f8e0348510837b07040de404f809e08fa152c1e906fa0a921eec71b08fe1c721e8c47306950f2e21b87a4809f131402743bb8622271c07680970559010601a802f00810ce619c83b30ae10ee6244809e875f00244c143ad80fa1fd21cfc07d0fcd0e56019855a8453002c11441ab831606ac10780eb141610821c1c2d506ff11b4224436d864e07f21b3c2af07be0e341b785c286cb251c49d84c90b850cee1c685c107bd0c86244880c863b083c50680ea8617011c40a8439103d0bbe403807f0f55011e244804685d30bfc14742df82620b7a171c46d09aa11220d5c0eb0356083a16fc2c507190b360988086845311b40c58689059a08a41a341b5871a06d404342cf8066103a166c50501d50afe1ef82a1096a13f20ecc2e303b103c609182c701e10af603f86e685770fb428342a5928a048a13fc41b05d20c3c23e4275875a2032138c2cb1282274a0d5c3ed03550966149819884a30bdc116c3330a7508361b3829482ff0ab4158813f136e0e6c17640ff889e03fa0bec29508ed03fe0be817f01fd02264f28097011105ae0b5873d02ce214a0b5c16b014a1caa0eec41d00e5076616f809083830c341b641bd93ca0e7c0444127809a0c3c02a812705ee0aec14a41ab895e09d2082c1830a31006e082833b00360bf401c85b70307047c081c07d0205047e21d87fa820b0cec00d857105fa02e601c851880370cec00d8001057e0fd41f1839501720e0a081c43b103d02e600d8039090e02a6023809f810201f43ec40478806203200dc01b054a0cec081810505f20bfc1e6804713720ddc241811f08fe02fc05482bd013e0d8c24882c50306107c1da81190172118208fc01b008e0cec4dc82f9079a0a941bb81030012255c15e847f017d02960b781690e5d011e2db8047014a036a084c7f301cf01fc46a40db819a248421d88a0819b10b421888a8814b011c19d82f9079a006c15280a501b6100406682810641036e19d82f9079a16dc0c683bc819b040c004801b014a0cec17c82ff020a0f8c1f383b5057a118416281751322121c15385770aa603341d7858d00fa2012066c7c104e21b9205cc17513220eec15385770aa6002403e8805101a1bac09981e3023d02de34a87c0814b02942db87fb008e02ae21687f2814b011c2db807f0137237421688d4811f0f9c258406786e21c7a023c33b05f20bfc0818009020a006c15284df13760424185809b0626019c1bf82bd058a011c3e087490dca1c9c3f8813700d214bc4f9404786760be400d82a502060024084830b01360c4c033837f057a0b1406d89bb05fe137c052804700fe121c380404780360cec17c82ff020604144f985770aa6164c04780471342274c23183dc811f1cb4243899b03c61cca023c9f30af214c42bb852b00d2155403b8047026e1e2406a808e814b1c5439d876700d201dc15387a10af2023c29880d5008d026e1ff83e305de0af2033c33b05f202a423784df020600244dd836502120f3417f8105003616dc1de831301b6019c2308161017214240558287051203340ac83d1022e024c0e180e7016e026c38a88710ece227c1fc88508137026c37c871d04fe1bc204dc2cd13e60ee40de857710b2208c2a9893280cf0cec17c8313020602a4222810905fe0024082801b02ea019c04d87c10dca1fc44e9899513e5026e1bd810306760be408489bb05fe0024082801b0b6e137c04d80a50e3e1be438e81e90b1a01fc2ab87010b46063424184a108762292052c2cd13e615dc295855313a62684396887907ee104c03b882310ee076c3c4409b8e2a21c448b873b0ece01a42c6855900ee14cc3d0804701aa0c72033c4df01f20cec06d80a908de04244dd801b0b6e0af416283a1014a06340338251035608b40e081170386039c04d81bd0e2a21c40998850837b0a9c0ee8577105e1d3437888230aa615ba073c6e50fe20ee43dc40a581f2122c0fa849b014a1fc411787d8814b070c05281db03b2075406080b7002a026c07381dd12e2059c44f40e780fe20ea052c0e7014a083416789a5013601dc27c40b78dbe1cec1dc872a815316dc19d845f08b6143418040678a120654230401b8676019c17b85b705f200041fa83e309720f2c00d82b10fc1019e00d833b00ce02a41fa82bd00020d843f082fd0b0202dc1f38a088153019c00d833b0fc201542c085bd14120fac0de40678816006e19d84df00ce26ec0848415061e1d8439a88eb003627a41fa82bd10da0024162870700d204dc24981e903c61714478401b80ce1054187833b0616006c27482fd007216d200dc4df00ce10541878761067626ec39a810911d60bfc1ca837f04b20afc478886d001207a4383899b00d204dc2ac852d0a66006c02380a901aa0c743cd431386260c2c048428b85162822033c33b082a019c17e800100720afc1fa85b30b7b160405b83eb0961019e20a85b706760f342de83b500ce)))) (q (q (ReplayFast.packedGroup 6 0x71412d82ff043e0c8c03f86e50086080c39a404382ce010a029c25b05fe087c19180ad111a080c37f404982ae014c0ad80a900c200e4024829701b5012601c83b704b628c417f831102d6027c0e281110a9a14cc024841c813f10c448e40538152018401c80f7052e03bc0548039052e027c02c80a900c203dc2e980cd038a0acc029807f0e4e05bc088854d0a6603a402440f7815a1d4c01c83b71462096c18882ff11421cbc45280a50092071413240ed88960a3c1e840cb8dd60b24408406d875e002202cc059118601640fc40538622271c4c180f701da014c1f280cb00da062c4e440f78622271c4c180ed00a60f9450d40e985fe0222037c03b052d016602c843b0bad016602c84f10eb901662eb84f1001e17642e48597001213c438088cb001e0a1c3998069086a235c15580f702aa0164185827500de17c407487d88bb3006c21988d68baf13c414388dc89e313c414385a388760de2278c5a3066e175c2054407886610d43894287850e101c461428789e210f414344f1880e232c3ec85d909e106d60a381b5025911be2378448880f07e42038287850e220c05684ac8bb3003c4ba45d7801e26122eac8f5086a23e2143c28708151746004899900720fc22dfc8b3086622ba1c5c38b04cd091e24482468adf15bc483842b120912de00585be877312dc1dc45bf8b7e12242e8439f873e204a2e8c9870ba212be25788828ba3102c21e85d08ba701fc3fb45d1930e0cda2e7c33d119514d621e85348b9b10c448d45cb917a10dc43f45c99106168c44b45c7921a168c46e45c5914610d444b45c38dfa27cc44845c191fa27cc38545558ae624342198906848f091c41d436786ce15544404507886610dc445429f8a0e0a7a2dfc00b130e0c1a1a5c8e5087622220d9c4330fa904ae007812b036626aa123c5a3109101b64e3806d0695049e0938a31048e0132143c0ad07e1066601d8287052606640b041c193ca15c41da81c08b7b00e44bd4397872e0a9a2dbc21f04b60c8c17f820281fb150441d84890b59030e4228849104620ec061804b10b5030e24180c3090e214442b884110b2152c3dc40c3887603f4025882f007616cc50c86c90186115c4cf45b3885a214a07ec5b3104220942198489104d030e1878a3101860ef407e82b08b67012c2d6c8550b5310cc42d45a580ee1ee2031c0630ffd017e196805e8b47168c2a042c180020b022d1c5a300fe13f425445a38b4a169c17885a309bd169e21e840a8b470aac2c9c07f0b0310d43fa409f80fe1fca004c5811196160404f80090006203401b841a8b1b10e446e4581866e10f41f8840b006e26622bcc43d085e22822b9c439086a24922b7c435085e246a2adc71108661c4a1d4c20f06020a8215dc3a905760b0a2aac43d0876234212cc4d91059090601d8273139609ac12c82408aa701e440a453b81022052297c0770f7d0a7e297829f086e244a298c07d10290d7e03f835e8663219403f87be85af0cc416b89ee8a5f10ec14f417b8ab205ea286c3e9022e11240d9892c8a0f10f421a84391161136621e843910690d9e21e843911150d861b084d90ee10d8603b807d0efd09fe1b0827e842719141b3408981120ab20b5c15b02d5082e109820a8a0b0c24158417d918a05f2103c3ff040d1146187844c8043008422844fd82160cd227cc07d05560c2a27ac4f909e913ee03e87ba89f301fc03d877089eb1ef403b878489d300cc0b244df81020c2a264c07d061512e604e8086896f10d42178720896b01fc03d877487f70fec3eb44b188ee102a248c491091212be21e88ca894301ec37144918912220a23ec79900ee1f620e1c79100ee1f3a00fc1c3003e15621dcc71108561c3a19ac33508fa0ee2117c07f045e1fc223ec04b08ef01fc21e87ea87730cd402583b908e60c2a23ac07f0ff111ce056840a88bf10bc3f9445580fe012c3f540d39442034a210c07f0ee9106e21e888287f701dc3cb43f991aa0f5e2188882866b012c1dc830b057e122421e833487970c8c22484d305410cf621a88d6866b02b44414017802e06d216fc38707190afe0258098827312dc09c41b780f21dd20b4c7db1266238a06ac07d0fd5030604088ca816302341eb80928133122446540658b460afa031c07d0f69012e031804b1345018e2a0804b85be106c21084550096096c12f8311043e0bfc19e83231262018c47687e10e0e05a40f183f880c707e4101806180fe1b92025c45508420edc16f850b006a117c2318a3100961cfc215873c809710841db821f07f60b7c01a850b08aa117c2318a31066a11d4056816b0836047400280c1043e0d0412d81c1076e0bfc19a850b006a0f2c0d0800300ca018c03081b712ca033c04c80d50162012c049853109e90fee22f84550842087c12d82df0682142c20d846303820b841fd83cb80f60f2a231c43711dd117e22a8421043e096c17f82df067a0c8c285803508be080c49784370e31117e21b88f888ab1084056840b083510861f8841b85be169c285848911ae02b4190c43711050b7e1dc82df0836097c1908421088b01fc22a44218ae6102a20dc3f106431084190825f0912106a210c321091215cc441441d88621cf216fc2df0b5a02b4210841d04b601fc3f0830f08a91086205841d84b6122444188b9061e106e21888d485bf16b410f825b015a) (q (ReplayFast.packedGroup 6 0x27c06d81c5060e120c14a8155058a121c21d825f026a246204fc0db09060714183830f008202f40aa809f12fa02ac44788a30e5e1d4c37f8133048502ae06d8307061e25f404f80bd0082071421d80ab086e1c8c1fb87428517042c12e8108850f121c455427f861e1262110c317044104264d7810884eb040c15682b105ba0682133c22f110509962c588dc838b00ac12e81c50082214a12ec25d135e10b42b6425f91f61fec4e8892884bb10b442d4259935e1682127c24f055a0ac41b981d8849f0c3418481d9049d091e00d88a2848b0cfc2304229874209fa104c15b0715053e29f83ba8017002c0034113829e044a0f7c9b7000d07ae25b80068057001c411802b0096091a015c02b108a0d44424801b0b5905f600d837505a2120c00384c5038209020b7c23f06e616c4169848504260d94238831e82d70c641b982b082ab006c026830f143216c40be845105260f52082c12d020900ae0158007066a208a0a1c43d091220a209cc3ff067e070208fc089068a0aba015c5410056121c41d402b8056216c21d882e8057001c159835505e2030c01580fd001e05d4082832310b2001c08f412d867e11b4043838d0742097418982f505f5047e41184150f7104162b883a907ce0a82081c309061a03460d080d1012100ae2d9885a801f083c075833f142a1422003c0070f72001c07e802b020620bc0078544820700ac00384890876216a021c4390ed9005e2438928800f001c00b822903d5005e1148007002e01f4185800705560c1a00bc017045215ca00bc229000e155427c889708762432003c02b002e001c2448487087624a2003c0070056005c244811e800f00ac00b8007091210ec2de8582800f001c00b81030056010c244812d019a10ec1be81050e3d04b61be8483025a10ec38f8139123104b621d89268207010c00d802b002e1224024c43b11f5005e0158043002e03bc24388a6802f010c07787cf0056001c0218049091203bc00b837d01b6120c081889f025a1bfc082c2c902e215fc2ba82e9054d040e452837d0272040c2de86fe802f122406d81e106fa12742418017114a116444f40498036223c007839e8087010c3fa802b008612240244043805608a41ab8043114606342734043808606341ac404380fa10cc40f400f8316267a003c0070056122400788ef091223cc021843b1119010e0c5899f0b69003e21988f2800f003c021800700561224183802b091225d4082412b8ff610ec3e7410382061462021c02b02560554003896702de05ac185400f8056003c0a181ef09120acc1048307013e010a104c02b028607bc24480da840f10c448f41ef8056062c077899f0616122403e81eb89521faa0b5c07d02d5050e0a1822906b1071e0f585cd1145050e0a18155805601bc2448554828700ac24481a88257001c0d38155031607bc28a8142811f0bf417c808f06120a2a021c30f055a13844ea8a18801f08a4021800f0255037e18d80de825723ec3f3812b0876223a095c2ab024f01f4409409f861e0a3a00bc0170639003e021801b001e08a4183400f8086003c114802b090e062c0aa81a703de159c22e85150411010e02185d50086027c47c8437111d027e021802b0fce01f40c688128087010c114829f008600ac500830b00fa16043f540438452027c02182d7001e00ac160859905a6121c09381c7040e0f2204fc229008604ac50c82db001e00ac24382bb025628644c182451152228c44f88a1114e027c27b84650cfd09160958a19031a091403e87f508561fca122c81b08562062114c4890055080e29a882d0a6a10bc41841c589b2096421d884e805700ac2a1414784ce225a055c0ab0eaa10ec3b740ab886e10cc3ab402b815600ac0a381c5055616f425741c5815612b20a3c0ab0b9e02ac015897b007603de19088d6815700ac05580f701020c2c0e282ab045e051c2408306838b03dc0dac593066d051e0a3812d036a1294043416f807625ea055c16f07f205bc46a80ab085e232a055c0ef015506ae2bc8897086224120b7c0f700fe05ae22f87ea81ef00ac2de83f081df00ec4ef40a5875603da04fc0a502d6228202cc31b051d00ae015875d00b200ac2c6809f00b200ac05489db0835027e015833d00b300ac04f80ef0e0222e44658059015200ac2db803913be055e46e843b110503be04f802b01521c0402c815701de235c21988dc81df0b2415980ef03fa15fc2ba83971195055e45e85cb086602b445f41118a0e0d2a07bc8cf08662342077c323043e0ca204fc02b013e163404f802b0152106c4ed833c813f00ac054809f119603a601c8296813f00ac46a80e90056232c1eb809f015103a601588d5015710ac46b402b815600ac2d140cd82b6036a055c07f01561f3a015c481005502ae054802b00fe02b4066847f045e1fec0d580aa819b01fc029c0490fe9010e479843311dd00ae0ab80a900b2014c03f80430ba610f43f08435019a00ac3fa89df0f9d033619380cd0a9a1fd437282c9048a10bc1a9857f0aea280c153873b05d21cf2066c58503fa1b92021c07f00861faa029c04308ee010c054847300fe1fac3e7805900fe0acc21787f30aaa122c114822e8087055c02185a30086014c054409f8072277a029c07f0f9e01fc01c8443009310cc3fd4043809202a402c85d300a6010c12f84448087) (ReplayFast.packedGroup 6 0x5441ae82ea80ab07cc0ca4031822600c428081170236052c0f6404f89a61122026c50b07e100f62368155041e0d1c1ad844a806303ac0898193030e11a2012c40b086e26c2001c003066a0092001c04f006200942448003009a006c26281bd007a0812027c025009e00c424480550006017c21788d5009a146c0b580d7023609242cd81d10586024400a839280bf00940188489086a1044266400380620094244800311850156018805e809f00c42488024809b0dbc168403d80aa013418781a107660bda018c22f007a023401284810062013c038403185a6044c11f836f098603cc05985b106ca0d8c0d083730062038c1e384f30a26092427f894b08c202fc13584da80e300f4012848102de06d202cc88f086223da01ec00303f100c602c81ae8007009419a8003059e000c01e8041004a122401884ae807b000c038803d018a15ba038c025091200c41fc403f8a1612b2018c1b9004a13f42a18003004a00c4017822e8063009400183f1096200c41db825b043e28ac186834101a208ba01ec03308a500be28d811303e60364039823109d1000e0128003005e149c27e802b01be0a040d5402f804a000c0568025090200f4244875d023a009427e802b090200f40018489056601c401c802f043e00fc191808f01120812047c883086205e446f82710e0501c60128481007a122420d80250902026401ec22f0006009427e802b056604744bc825f004a13f401580030566047401f803d0ea610f43b2403f92f200444ba403d811a009427e802b022600f401f81ab02d60884109846d01a20b141c384ff084a0a84098832312820aa201fc03d011a009427e802b0226225c0d5816b0442084c23680d1058a0e1c0aa8353084a05d42c381310ac500f601284fd005625e408e81970b8a00fc110807102f20acc0cd843d0e72241c386832d08d5000e01284fd005612241f8800305020a342574003804a13f4015803d018a009401e84fd005604740018089032e121404781c680070fc401280030912220c3ae88d302f21c04399813705960f8a047c24f07660854244830f08a20bdc27684d509a60fbc0fa827d0896269c0394089849e0ecc1ff840107fa0cfc27f8251061e137201ec02509fa00ac244811d07e2017c21e8089090a023c01e8882811f00941f8805f00061224469875d0e021ccc09b82cb0179022602f8435004a1224266405f8132009201ec2150912146c0a4801500e608c428081f504fa275c07a40038112017c01e802509fa00ac4bc808f00050236242802480bf022401284fd0056122408e8275090a0ff41ff83b3011a0b1404a830f05ee094419182b50b0e161428f83f1012e017c21b823302d1025e403817b101d017e3a8888900be1f1a04ac02509fa00ac08d811d004a13f40158089011a0b14089848504ea0ecc1fe848903ae144c2818a13022e08f41368131083e117404a85870a3e048404b83a30ea210c43af4097823a132c07f8922812b0adc15a837b06460fca046c4810226121413a83ff0986122414a82ad0a360ecc1fe85130a06284c11e8245078d022601284fd005625e4089851b018a022416e808d05620dcc0d0809f09fa00ac0f980730a0608c45098097013a15ba046c02509020b8416e851b056614740464089804a13f4015851b022612040f980730462022424280c505660abc156836f06e60bfc26180c1062e045c109815f034204c40cd827704f202541c2855907e616241d382f3086a0c9c3b540c1863e0d8c211409f851e0fa204ec01508c10256091812103c205d413e4089804a13f401580c501122052046c08d02d6039404a408d8a36044c0f98073046228a428b84db04f2057a044c02509fa00ac4d780c50181009604481db0112027c16780890216097404f811d011a042428d811702d6104408d80d70502126418b820b09de073c4bb850d134e05cc00a807302b2057c012826904de131c048848b072612ca046c08d01120274064c11b12ee11b42aa409d85160222047c11d05660042046c09f018a0226121809f007600bc046809f048600ec017808913020f6418683750a0a19140be808f013a0bb41d0849b033e075406781a8813b090c04f803b005e02240be8103019206a2047c03b0b3a076404781a88113090c04f803b005e0224046c55d0351022e47d842d11ed022604f824300760224017808b031a08bc04d408b811610b414d408b8b761fca044c243013e013c1b4809f0486022408183ff07fa0eec01d802f023a0b940458487023e06640c680e5078e027426182110119022e04f82430076040c1dd802f023a04e40cc808b048104e609c83f10135033e00a8272819300ec017898107b20dd42418645067e04e42b8852107ce118422d8185002a08a4131408f867e11fc047408b80760b944be859d02060c241b783b5005a07041f780cf0116009c0a980c88207040c044411f80760014172897d090e053c08f8309067e00b42b883e708c20a4c0a9821700290a4e214809d004d09fe11788ca8487090c2558243013e1fac132ca010a61097e00889668487090c21c85c68487027c21c81c594020a6a0aac20f07da03aa055c439015502f6034833906a502ae2178920813f036c04f827f060d027e04f85a1013e036c183804101d210ec132409f81b6027c055804101d21462055c32f013f))) (q (q (ReplayFast.packedGroup 6 0x1c8a005c073001607aa030c0610e0102460488716801701cc002800b13e202660c080bb139501ce005807300df00340254041808201ba039c005001600b601d80ad03ee02fa005c099001600b40a68116805b0264039800b001a001414080ad005a1b84244807b0de90266039800b000a027404c800d02be104408d8015039a02fa04cc00b000a01cc0068099006e12241988435099d0276002800b044e08c404e800b00e6001411b823b001a1bd404086e881d3289408a4073801601cc072c13d022d01ce002800b027e060405d815f000a06040c4818b00e6279c1dc40bb844e134204cc40f000900860f5886e801700140ad800b09fa122404c86ef01b21bb2005c00500421224005822f10cd0086002800b00421be405d80050042056c27e802b0dde00cc0c880d9129e1bb205dc0050042002c05d84fd091d02ee37b84350df50086005802101fa13f4437800b004203f421a848909fa1f144354023891208e2010c00b004202ec2448022817713f41ca802a817310bc06c883c813313f429e802a80470cc42178238804312142408103090a0084244800b01721224236810905ce008c07280988047008c25c40998346024c0a98098817300ac27e84f480430b8c05d40058042003400284fd0172050c05c8021001a0afc00240e586ee0f4c07240b98042001405c843d001a115205cc4fd001a012c07a882c80cb0b1c09a821d0702153c28f859f1272043435c8123049a105c0fd808504960674130834f08cd0016074800500420c1c05c8307115210cc017835901b61f3c03288a7090e163a032c00d105e127403e837d03d220241e7889f00ea0194098812c81e31e4c219879481c304d4070829d01e103a618380050042223406d8003008203a4206400588761c7c0668021060e10ec14d843b06f2001401c89990876125c00187fb00720034015843b0eda0d6446e88f311f605e408f84031231047e01c848700ea04b4494813100c90086010811f0dfe10c438b411f823e04dc09f8006826f04dc4c3811e8043047c0f58137023e05044c3801b00420c3c27080e902fe1014200820d0666094422d84d70779008608f813f0dfe04e408f813f004104e608f813f02721c0408f8137028204fc00d8709023e050409f8707005204fc38a813f090a1c7416384810e3600643724141823e04e409f8141086e1bfa0a0c2bd0e0904e6244811f027e008437f4137823e04dc09c4029890a00a209bc43d026e1bfa09cc11f0e1a04de09f81ea80530504240808713ee00a208fc8630876044e4a8887a82130e341ef833b02a2054c1ce83a50345040e2ce82e507be0e7419d40d981b203d627e800d01fa00ac17880f501ff06444df84de81eb036427e80f3801a20ba072c4eb088d038e2bd821881bb0dfc4b6828e81b310e403f80d901b9037e0aa850901d5037600687ba81b313f41bc40d18f4e033e00188f281971df400187e281930cfc01c83b505f9031e006843d0876210c0258846818b088c22040c190e610b443d40bf86be0b62059c875086621ea054c2c507bd01961be893313a20a942ab82c506460192050c185070502462158718801b0244006403d80761b62006c00d08fa122424180a1018a028405980bf029202a44bc811b039a25dc04e803d0456063c0af40bf8166032408e811b022e25dc4d389a8817b01e43d3842d0f4502ce05980c5014102ce08d8283039207340508015037e057a050c0a10876003424b40a9839227d2050c00d0385027e2718398813b052403940998422021a04bc343008a0f14150817507ce0c0425182cd0241025618780a081230034182408f887610f43cf408d8aa61e5a044c79508721e3a03ac03905fa0ed41d440718fd210e43f2406d8fc610ec3e4405f872206cc3e9405d850a1f32006c9af001a02a202ac349085e0146216890c809f207c2168818801b1044006404d845615a2016c1d104160462013c409073600b4013403f92ee00f623d892d080a06b4226402f848e223a010c43b0e3d00364d78259087615b4244802f001a008406288828043003401780210826230a010c021018a00ba010c00d005e220c21b88d7007e00340178883086e235c1fc80210eba05e424288db000622e4399803d0e02085402688d3090223642a587d8809b1214240846d02a20b7c212403d800622e4164806904661442017c00d119600bc28d843511ae00f44f8801502be08c426a846f00e500f621788d4805f00342574029871a0e1c043400d8832169c01781b9001a00a4036803100fe1fac18a807500a10036017800d005e013401e81b90ba101363a98765086e006c3b5403d805e1214026803d004b006c012403d890200f444b873912161c34484820902f20f84034827b0ab2240c29b846d07960172026c031005d003606e800d12c614ea01ec003111a23a400d8462806306ac00d81c6805f08bc00181130062146c20880c5022e00bc0f98979026201cc118815f02ea04842ac8081102a1d2c4098585135a0db404086ea806312040fc8025007a013401881aa807b102c0128003023a00f4242805f08da013c15080eb064605d4063805504ee11d40f28081132e0b142b2838d02a2032a02fc20708621da41f080810ab220642c2821f06460ae43f9403d804a044c001811d090a06ac01e80550546094c261808707be) (ReplayFast.packedGroup 6 0x1141e682f1000a04740618097004e156403a83eb090e20da024c051001a03f4027843d01b210e4015819100920154244806280ab013c0068439087a036401580fd0322012427d830a80a3013c21e80f2809f00344244049937e267c41f4043801a1ecc21d843d0f7601bc3db4041808200342d24041810613f4020843b092d010603b87cf00ee020c04f807b14021f6201fc0a7023500ce0c5815e80630204052401f8876001409982c90eda05e4154801f084d00b6024888e804f000415083e70779008e00280130b8610ec2e040178ad6001200ac001007e07aa007c31300d5002643d843b10c500060008009002e00f40008009001e07ac00a801700330264144810709c9003e00b800f000200b40044017801e00040d4800901de030200ac1810076085c0ff81dc801f0034000804b001e005400d808a802b0004006804b0351003e0078003002a0004006804b0179003e00a80090002001401d800f0ac20fac006804b00f2034421688ec802b001400080090076003c2b083eb001a012c00a8a01009d005600680010096026c03d80d1085a23b400187a2801f0034000804b001208042ae802a801715342ac859502ba0482004c009001610c421d800f004621f2007c00b0002003402580cc801300044c3800701b61204007800b086200143f9891d090a12244db891f11aa002448a400f8016003c01883da801f000400d80588017002c00080db00de218a005c00b0002261c0f7400b81b61224133400985960062000c1ab00aa002c2b78489001206040c5800102ca009c05d4009801221bc02a800b001e15bc4ef800183160604000812f0176057a007c42f00120154287842f00120512005c00903d6002c2178872801707ac437800980aa003427e8203091214d405c8839109610ac42680ff00550016005800f00120144002800f120a0026002800b01550016007800b000a056c03980150872005c06c8033038a00244644033802a00140ad801701b210e400588dd002a00cc19380170872002c0028041133e121c0ba8929082a1fea020c0150872039a019c0330016010c00a4017802a002c020843910f5005600a8041001e21ba00ac061000a058c00a8093001a005c2278033005601cc030843f001e00140b0817500b6002436286c30eb6230446686b90ab215442c285470b22021c09a83c1058e043404280e301f60e241e1841706560c9429285ab0349016e002800f046a0c2c02d84c9036d016e039805b000a018411a800f0616005400181cb131e26641b5807d001a00cc015800f001600143f6807107821f7a043c8b700060fea02dc00d002e01840028441001a00cc0158093001e00540028061002e058c06288cd00e60024460822502c209540ba86b90ab211344b582ff00b622dc001808c802b003400b807300c2002c002808702c6005412a837e802b00540484087801a005c039800b0522021a049c00d002e01cc030800f00160014040830b044a024c0488015010f054c04384bf01b9024e007807f0fda0034019802b00c2001400781b9026a01cc03f80930fbe005c040830b044a00240b08175002a1ae42a88547021e06ec25a80af01c223d2049c07b00061082048c0df02c901ce00780bf08721c32030c0610872003c002803701aa0c2a030c005001600dc14d4041801e002c00281eb01ae04fc039818b034e0aac0af82690235009e09e853903ce254c09481df0231003e056806100820014005887b0df210cc43a8033001e1be43e0822f00fa219c013880480c3001401d800b03d600fc09f89df012100fe0c0803b13be09cc4e589b7127a0b5409e811503a600fa020c0ad000a010404e80611172010450085b480c30014005800d002e01840078033005600ec050821b01521fc401d800d0056086c03e8817004f120c0338041007603241128235133e03e400a80d3015e072c4b48093016207c401340a9801a00cc002803b0056028410d809d0016005c030800f11a5028604e8005001a005c00d88c300361f9c03e8a0110250276002800b001a005c030822f001f00ec007857d013a0582007c03b001e02740a98104813b02844e5406b845a2792033c01b036226ec18a833f01d901860068033002e006c01580050076002c03080670e12086c38380030d921b8c2d7807b0e02267c22b8a1880c3003400b801b0e121c540068017000a00ec005806b00c21234241847f07ba1c04007808103ca12840ba86eb024a000c11285590e0e00541c084bf01510186035809d090e018204ec00d002e0014005848b1396088c06e406b86e203ac035809c81d7001401d800d006600ac07580170016086c07a81031232237403e881f023e02b2081c00b0ff503d6005837881d7003400b801b001623ea056c00b015a1fec056800501ce0634005807f11b9039e005829a815b10b43f980e70fe600140c685ba80d7020c00580d0802f005c1d6800b08661fec03e801780d6005c21989b080d7005c21988d7000a02b400b8433031a206a00bc1eb001621ec0058925015a00cc002803b00161db438f899911f61fec03f806b002e237206fc0eb04de11040a98087097a037a05fc00b0e3d00ce01980f5017e00142ae871881eb00141ca8073017f14f400240ad80161552019c433000a00cc005892f0e3d0276005849680e7002c203855b0872)) (q (ReplayFast.packedGroup 5 0x2c05380bb034e00c2007c00103d6035c0c089df02c2058c0c489b7127a095416a813b01d1002e005801503d600f400c400b801e01fc005400f8076000c20787b0801b000c08581eb0f8201fc08581eb0017219c001c003001a13f4005800f060e10f406c8017016a009a00bc00d09fa0a6a007c00b0006003427e890c8017002c001800d09fa0c1a005c4390016000c03f82650872000c465400b8006002c21c87ea8017003427e80030fde10f406c838f038a1f72001c005001a002c01d8561002e0fac00787e100820014005803b001a158400b83eb09fa003c06584330b0a000400186c9061e1dec19182b505960a3c3bc400f808201fc00f800f00061e62007c01f000a0034099800b007601fc2b0801707d614b401584fd000222fc21988bd0aba019c3ac873100fa01a4405801d0532089406482c504ae110400784c107bd007e0058a0100fa007c001809e803f002c0068a01000a00ec2b0801707d6204200bc00b0056005c5008954802f00ac3f3802b024d002e015800d09fa0104000802d005e10ec005896b003e0efc3ce87630abe12ec001873705fe239c0b38023002e05d41e2401f805e002c21d800d09fa001424b804307d600d400f400b800a0034099800a8087003427e802f0876033c24b402f805a00ac00684fd0082000401787450f1a03c401a8343008a1b243c5402f8056003427e8043077e113c0174043805a1d4c001888d006a010c002800d026613f451183eb0ab2048c0f180450b7e121c0884045808600140068133006a0fac2ac812303c6288c35e84fd000210fc227809700ca0a1c442404380561af4016800d09fa01040028001087e017c1d887470ee6113c01a800300da0fac0328559012e1f42016c02b001a13f408e80050026015c008802d0762010c35e8983000a003427e80410ee6000c03682c90d5204cc3928069092a144400e826102ee14ac29485490aee15fc2ca847902020a9c0fe817102da07ec1c483c306060cac1a64043823a0014009802b00ae004400684fd08760fdc4c18728805b047400280130056015c008800d09fa00b421d8179002e260c0b38740805b01043c8811d000a004c01580570022260c001802b001a13f4016872f111a0014034800d02660b24249801d014614a42bf81708057003427e801b06b200ac00d804300fe01f440d8a0111ad010e00684fd0036014a015c01b001a13f4219805300fe01f4013c00d09fa207c50088dc801b0034024804b004e006c2d4800d10a9009e0068049005603f4227855d004e031c1fa4027801a00ac02480fd0aba010c03f8049000200340158035009603f41a186c90976) (ReplayFast.packedGroup 4 0x20014003800900050016006800b000900362538004801710e421e807f115200141788490801307ac07281810176005a003c0050ae6000c00282f1060e07ac0c0803301ae00fc0d34003800a10e40018112800b002c244800d001e001c00280030011001e4c38006800b002c2448005001e07ac00180b2800b003400d800f000a004c0f5855d00222612007c00b0002003c4d780191402000c1b0400f801626bc00780150f4e10ec3c840158016122403b812a801b003c0068015001a002c5008552803307fc00e400d8032003c006800b000600043c3808f03fe022400ec0170302013200cc00d000600640f587868033000c0f5852e802b01dc02e400f8912002a006c00b000626bc010400b8016003c257800d002a07aa007c00f0016006c07b800b004a003a00ac9b7045d003e00780150b72011a00ac00f0306002c00782ef0016127a007c00b001e006400a836700fe017200cc1eb00190056007800b028e0004006802904fd003e0008039012a002c4aa8005001e01fc3f085b70255003e45c80050b6e055a006c003016d002e006800b001e000c198400f800207ac006800b001e00dc08d89f1102a005400bc1810066057c4f38522802b07ac06b8181001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15903 : (runProg 6 (evenMask 217) (s15903,get4 s15903 0) p15903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h53 h66 h75 h86 h105 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u57 := (R u53 (R u49 Z2499 49) 53)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have good : Claims4 f s15903 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7404 u41 41) u105 105),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u32 Z1425 32),(R u112 Z2474 112),Z4912⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z7635,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,(R u32 Z1629 32),(R u121 (R u113 Z2924 113) 121),Z5537⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7793,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1931,Z3252,(R (R Z6832 u41 41) u105 105)⟩,⟨Z1175,(R (R Z2237 u75 75) u105 105),Z3645,(R (R Z7195 u41 41) u105 105)⟩⟩,⟨⟨⟨Z173,Z7490,Z173,Z173⟩,Z1486,Z2674,Z5068⟩,⟨⟨(R u9 Z525 9),(R (R Z7668 u41 41) u105 105),(R u9 Z525 9),(R u9 Z525 9)⟩,(R u96 Z1656 96),(R (R Z3023 u51 51) u57 57),Z6026⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z7826 u41 41) u105 105),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z1976,Z3333,Z6874⟩,⟨(R u32 Z1210 32),(R u112 Z2285 112),Z3800,(R (R Z7272 u41 41) u105 105)⟩⟩,⟨⟨⟨Z262,(R (R Z7524 u41 41) u105 105),Z262,Z262⟩,Z1515,Z2749,Z5184⟩,⟨⟨Z628,Z7697,Z628,Z628⟩,(R (R Z1815 u97 97) u115 115),Z3098,Z6490⟩,⟨Z1019,Z2018,Z3437,(R (R Z7021 u41 41) u105 105)⟩,⟨(R (R Z1301 u73 73) u81 81),(R Z2347 u105 105),Z3866,(R (R (R Z7325 u41 41) u75 75) u105 105)⟩⟩,⟨⟨⟨Z333,Z7563,Z333,Z333⟩,(R u32 Z1577 32),(R (R Z2839 u115 115) u117 117),Z5266⟩,⟨⟨Z706,Z7723,Z706,Z706⟩,Z1858,Z3165,Z6751⟩,⟨(R (R (R Z1091 u81 81) u86 86) u117 117),(R u112 Z2067 112),Z3533,(R (R Z7130 u41 41) u105 105)⟩,⟨Z1360,(R u48 Z2411 48),Z4745,(R (R (R Z7355 u41 41) u75 75) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z7427 u41 41) u105 105),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1444 96),(R u112 Z2481 112),Z4926⟩,⟨⟨Z472,Z7639,Z472,Z472⟩,(R u96 Z1644 96),(R u121 (R u113 Z2937 113) 121),Z5720⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7800 u41 41) u105 105),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1951,Z3260,(R (R Z6849 u41 41) u105 105)⟩,⟨Z1185,(R u48 Z2243 48),Z3668,(R (R Z7220 u41 41) u105 105)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7501,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1502,(R (R Z2678 u114 114) u115 115),Z5103⟩,⟨⟨Z567,(R (R Z7672 u41 41) u105 105),Z567,Z567⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3032,(R Z6247 u75 75)⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z7832 u41 41) u105 105),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,Z1993,Z3351,(R Z6931 u75 75)⟩,⟨(R u32 Z1221 32),Z2305,Z3830,(R Z7294 u75 75)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z7539 u41 41) u105 105),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u32 Z1522 32),(R (R (R Z2782 u86 86) u114 114) u117 117),Z5202⟩,⟨⟨(R u9 Z637 9),Z7704,(R u9 Z637 9),(R u9 Z637 9)⟩,Z1822,Z3105,(R (R Z6508 u41 41) u105 105)⟩,⟨Z1027,Z2026,Z3489,(R (R (R Z7061 u41 41) u75 75) u105 105)⟩,⟨Z1335,(R u48 Z2364 48),Z3875,(R Z7333 u75 75)⟩⟩,⟨⟨⟨Z354,Z7583,Z354,Z354⟩,(R u96 Z1599 96),Z2865,Z5280⟩,⟨⟨Z735,(R (R Z7741 u41 41) u105 105),Z735,Z735⟩,Z1865,Z3189,Z6780⟩,⟨Z1102,(R u112 Z2076 112),Z3615,(R (R Z7153 u41 41) u105 105)⟩,⟨Z1380,(R u112 Z2432 112),(R Z4769 u86 86),(R Z7369 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),(R (R Z7446 u41 41) u105 105),(R Z139 u75 75),(R Z139 u75 75)⟩,(R u96 Z1452 96),Z2628,Z4946⟩,⟨⟨(R Z508 u73 73),Z7654,(R Z508 u73 73),(R Z508 u73 73)⟩,(R u96 Z1648 96),(R u121 Z2982 121),Z5744⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z7811,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z1957,(R u48 (R u32 Z3280 32) 48),Z6859⟩,⟨Z1190,(R u48 Z2261 48),Z3759,(R (R Z7231 u41 41) u105 105)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z7507,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1507,(R u53 (R u49 Z2688 49) 53),Z5144⟩,⟨⟨Z607,Z7684,Z607,Z607⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),Z3044,Z6302⟩,⟨Z989,Z2004,Z3375,Z6982⟩,⟨(R u96 Z1244 96),Z2330,Z3854,(R Z7307 u75 75)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z7546 u41 41) u105 105),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R u32 Z1535 32),(R u53 Z2791 53),(R Z5217 u86 86)⟩,⟨⟨(R Z667 u73 73),Z7711,(R Z667 u73 73),(R Z667 u73 73)⟩,Z1846,Z3121,Z6610⟩,⟨Z1031,(R u48 Z2039 48),Z3498,Z7107⟩,⟨Z1347,(R u112 Z2378 112),Z3880,(R Z7337 u75 75)⟩⟩,⟨⟨⟨Z401,(R (R Z7612 u41 41) u105 105),Z401,Z401⟩,(R u96 Z1603 96),Z2872,Z5303⟩,⟨⟨Z739,(R (R Z7752 u41 41) u105 105),Z739,Z739⟩,Z1871,Z3208,(R (R Z6799 u41 41) u105 105)⟩,⟨Z1119,Z2179,Z3619,(R Z7175 u75 75)⟩,⟨(R Z1407 u75 75),(R u112 Z2437 112),Z4779,(R (R (R Z7377 u41 41) u75 75) u105 105)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z7469 u41 41) u105 105),Z161,Z161⟩,Z1476,(R (R Z2652 u50 50) u51 51),(R Z5058 u86 86)⟩,⟨⟨(R u9 Z516 9),Z7662,(R u9 Z516 9),(R u9 Z516 9)⟩,(R u96 Z1652 96),Z2991,Z5951⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z7822 u41 41) u105 105),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,Z1967,(R u112 (R u96 Z3306 96) 112),(R (R Z6865 u41 41) u105 105)⟩,⟨Z1199,(R u112 Z2275 112),Z3764,(R (R Z7241 u41 41) u105 105)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z7514,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1511,(R u53 (R u49 Z2698 49) 53),Z5160⟩,⟨⟨Z621,(R (R Z7690 u41 41) u105 105),Z621,Z621⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3075,Z6452⟩,⟨Z1005,Z2014,Z3395,(R (R Z7009 u41 41) u105 105)⟩,⟨Z1254,(R Z2342 u105 105),Z3861,(R (R (R Z7313 u41 41) u75 75) u105 105)⟩⟩,⟨⟨⟨Z309,(R (R Z7550 u41 41) u105 105),Z309,Z309⟩,(R u96 Z1558 96),Z2833,Z5260⟩,⟨⟨Z678,(R (R Z7715 u41 41) u105 105),Z678,Z678⟩,Z1852,Z3147,(R (R Z6652 u41 41) u105 105)⟩,⟨Z1040,(R u48 Z2050 48),Z3505,Z7118⟩,⟨Z1352,(R u112 Z2388 112),Z4733,(R (R (R Z7346 u41 41) u75 75) u105 105)⟩⟩,⟨⟨⟨(R u9 (R u1 Z411 1) 9),(R (R Z7616 u41 41) u105 105),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,(R u96 Z1607 96),Z2890,Z5357⟩,⟨⟨(R Z775 u75 75),(R (R Z7778 u41 41) u105 105),(R Z775 u75 75),(R Z775 u75 75)⟩,(R (R Z1920 u97 97) u117 117),Z3228,(R (R Z6811 u41 41) u105 105)⟩,⟨Z1160,(R Z2185 u105 105),Z3635,(R Z7182 u75 75)⟩,⟨(R Z1412 u75 75),(R u48 Z2461 48),Z4854,(R (R (R Z7381 u41 41) u75 75) u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z7412,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,(R u32 Z1430 32),(R u112 Z2476 112),Z4915⟩,⟨⟨Z459,(R (R Z7636 u41 41) u105 105),Z459,Z459⟩,(R u32 Z1631 32),(R u121 (R u113 Z2928 113) 121),Z5603⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7797 u41 41) u105 105),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1937,Z3253,Z6834⟩,⟨Z1177,(R (R Z2238 u75 75) u105 105),Z3647,(R (R Z7208 u41 41) u105 105)⟩⟩,⟨⟨⟨Z187,(R (R Z7494 u41 41) u105 105),Z187,Z187⟩,Z1497,(R (R Z2675 u114 114) u115 115),Z5071⟩,⟨⟨(R u9 Z528 9),(R (R Z7669 u41 41) u105 105),(R u9 Z528 9),(R u9 Z528 9)⟩,(R u96 Z1658 96),(R u121 Z3026 121),(R (R Z6074 u41 41) u105 105)⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z7828 u41 41) u105 105),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z1977,Z3335,Z6880⟩,⟨(R u32 Z1215 32),(R u112 Z2286 112),Z3823,(R (R Z7273 u41 41) u105 105)⟩⟩,⟨⟨⟨Z263,Z7531,Z263,Z263⟩,Z1516,Z2750,Z5185⟩,⟨⟨(R u9 Z630 9),(R (R Z7698 u41 41) u105 105),(R u9 Z630 9),(R u9 Z630 9)⟩,(R (R Z1817 u97 97) u115 115),Z3101,Z6501⟩,⟨Z1021,Z2019,Z3439,Z7033⟩,⟨Z1307,(R u48 Z2359 48),Z3868,(R Z7327 u75 75)⟩⟩,⟨⟨⟨Z344,(R (R Z7571 u41 41) u105 105),Z344,Z344⟩,(R u32 Z1578 32),Z2840,Z5267⟩,⟨⟨Z714,Z7728,Z714,Z714⟩,Z1859,Z3166,(R (R Z6757 u41 41) u105 105)⟩,⟨(R (R (R Z1093 u81 81) u86 86) u117 117),(R u112 Z2070 112),Z3568,Z7144⟩,⟨Z1374,(R u112 Z2428 112),Z4751,(R Z7361 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z7434,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1446 96),(R u112 Z2483 112),Z4928⟩,⟨⟨Z498,Z7642,Z498,Z498⟩,(R u96 Z1645 96),(R u121 (R Z2942 u105 105) 121),Z5727⟩,⟨⟨Z883,(R (R Z7801 u41 41) u105 105),Z883,Z883⟩,Z1953,Z3261,Z6855⟩,⟨Z1187,(R u48 Z2249 48),Z3675,Z7228⟩⟩,⟨⟨⟨(R u65 Z225 65),Z7503,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1503,(R u53 (R u49 Z2682 49) 53),Z5104⟩,⟨⟨Z588,Z7676,Z588,Z588⟩,Z1749,Z3035,(R Z6248 u75 75)⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z7845,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,Z1995,Z3352,(R (R Z6952 u41 41) u105 105)⟩,⟨(R u96 Z1232 96),Z2311,Z3831,(R Z7295 u75 75)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z7541,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u32 Z1530 32),(R (R (R Z2783 u86 86) u114 114) u117 117),Z5203⟩,⟨⟨Z654,(R (R Z7705 u41 41) u105 105),Z654,Z654⟩,Z1828,Z3108,(R (R Z6542 u41 41) u105 105)⟩,⟨Z1028,Z2028,Z3491,(R (R Z7075 u41 41) u105 105)⟩,⟨Z1336,(R u112 Z2375 112),Z3877,(R Z7334 u75 75)⟩⟩,⟨⟨⟨Z377,Z7584,Z377,Z377⟩,(R u96 Z1600 96),Z2866,Z5287⟩,⟨⟨Z736,(R (R Z7748 u41 41) u105 105),Z736,Z736⟩,Z1866,Z3192,(R (R Z6786 u41 41) u105 105)⟩,⟨Z1105,Z2136,Z3616,(R (R Z7154 u41 41) u105 105)⟩,⟨Z1383,(R u112 Z2433 112),Z4773,(R (R (R Z7370 u41 41) u75 75) u105 105)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z7454 u41 41) u105 105),Z141,Z141⟩,(R u96 Z1456 96),(R (R Z2649 u50 50) u51 51),(R Z4957 u86 86)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z7656,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u96 Z1649 96),Z2984,Z5745⟩,⟨⟨(R (R (R Z930 u66 66) u81 81) u86 86),Z7814,(R (R (R Z930 u66 66) u81 81) u86 86),(R (R (R Z930 u66 66) u81 81) u86 86)⟩,Z1958,(R u48 (R u32 Z3283 32) 48),Z6862⟩,⟨Z1194,(R u112 Z2269 112),Z3760,Z7234⟩⟩,⟨⟨⟨(R u65 Z232 65),Z7508,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1508,(R u53 (R u49 Z2692 49) 53),Z5145⟩,⟨⟨(R Z616 u75 75),Z7687,(R Z616 u75 75),(R Z616 u75 75)⟩,Z1765,(R Z3050 u115 115),(R (R Z6322 u41 41) u105 105)⟩,⟨Z992,Z2006,Z3378,(R (R Z6985 u41 41) u105 105)⟩,⟨(R u96 Z1245 96),Z2335,Z3855,(R Z7308 u75 75)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z7547 u41 41) u105 105),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,(R u96 Z1546 96),Z2821,Z5230⟩,⟨⟨(R Z670 u73 73),(R (R Z7712 u41 41) u105 105),(R Z670 u73 73),(R Z670 u73 73)⟩,Z1847,(R u121 Z3132 121),(R (R Z6634 u41 41) u105 105)⟩,⟨Z1035,(R u48 Z2044 48),Z3500,(R (R Z7111 u41 41) u105 105)⟩,⟨Z1348,(R u112 Z2385 112),Z3881,(R Z7339 u75 75)⟩⟩,⟨⟨⟨Z403,(R (R Z7613 u41 41) u105 105),Z403,Z403⟩,(R u96 Z1604 96),Z2878,Z5304⟩,⟨⟨Z740,(R (R Z7753 u41 41) u105 105),Z740,Z740⟩,(R (R Z1893 u5 5) u33 33),Z3210,Z6802⟩,⟨Z1121,Z2180,Z3620,(R Z7176 u75 75)⟩,⟨(R Z1409 u75 75),Z2453,(R Z4799 u86 86),(R (R (R Z7378 u41 41) u75 75) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),(R (R Z7470 u41 41) u105 105),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,Z1480,Z2671,Z5062⟩,⟨⟨Z518,Z7663,Z518,Z518⟩,(R u96 Z1653 96),(R Z2998 u114 114),(R (R Z6002 u41 41) u105 105)⟩,⟨⟨(R (R (R (R Z934 u66 66) u81 81) u86 86) u114 114),(R (R Z7823 u41 41) u105 105),(R (R (R (R Z934 u66 66) u81 81) u86 86) u114 114),(R (R (R (R Z934 u66 66) u81 81) u86 86) u114 114)⟩,Z1969,(R u112 (R u96 Z3309 96) 112),(R (R Z6866 u41 41) u105 105)⟩,⟨Z1200,(R u112 Z2279 112),Z3793,(R (R Z7250 u41 41) u105 105)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7515 u41 41) u105 105),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1512,(R u53 (R u49 Z2699 49) 53),Z5167⟩,⟨⟨Z622,Z7691,Z622,Z622⟩,Z1796,Z3077,Z6462⟩,⟨Z1016,Z2015,Z3397,(R (R Z7016 u41 41) u105 105)⟩,⟨(R u9 Z1257 9),(R Z2343 u105 105),Z3862,(R Z7319 u75 75)⟩⟩,⟨⟨⟨Z310,(R (R Z7551 u41 41) u105 105),Z310,Z310⟩,(R u32 Z1573 32),(R (R Z2834 u115 115) u117 117),Z5263⟩,⟨⟨Z695,(R (R Z7716 u41 41) u105 105),Z695,Z695⟩,Z1854,(R Z3155 u117 117),Z6678⟩,⟨Z1042,(R u112 Z2058 112),Z3506,Z7120⟩,⟨Z1353,(R u48 Z2407 48),Z4734,(R Z7349 u75 75)⟩⟩,⟨⟨⟨(R u9 (R u1 Z414 1) 9),(R (R Z7617 u41 41) u105 105),(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,(R u96 Z1608 96),Z2891,Z5368⟩,⟨⟨Z777,(R (R Z7781 u41 41) u105 105),Z777,Z777⟩,(R (R Z1922 u97 97) u117 117),Z3234,Z6814⟩,⟨Z1161,Z2189,Z3639,(R Z7184 u75 75)⟩,⟨(R u32 Z1414 32),(R u48 Z2471 48),Z4863,(R (R (R Z7382 u41 41) u75 75) u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),(R (R Z7416 u41 41) u105 105),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1432 32),(R u112 Z2478 112),Z4916⟩,⟨⟨(R u9 Z469 9),Z7637,(R u9 Z469 9),(R u9 Z469 9)⟩,(R u32 Z1642 32),(R u121 (R u113 Z2930 113) 121),Z5658⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7798 u41 41) u105 105),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1943,Z3254,Z6835⟩,⟨Z1178,(R (R Z2239 u75 75) u105 105),Z3649,Z7216⟩⟩,⟨⟨⟨(R Z189 u66 66),Z7497,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1500,(R (R Z2676 u114 114) u115 115),Z5072⟩,⟨⟨Z531,(R (R Z7670 u41 41) u105 105),Z531,Z531⟩,Z1712,(R u121 Z3029 121),(R (R Z6142 u41 41) u105 105)⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z7829 u41 41) u105 105),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z1984,Z3337,(R Z6920 u75 75)⟩,⟨(R u32 Z1216 32),(R u112 Z2287 112),Z3827,(R (R Z7274 u41 41) u105 105)⟩⟩,⟨⟨⟨Z267,(R (R Z7532 u41 41) u105 105),Z267,Z267⟩,Z1517,Z2774,Z5186⟩,⟨⟨(R u9 Z631 9),Z7699,(R u9 Z631 9),(R u9 Z631 9)⟩,Z1818,Z3103,Z6503⟩,⟨Z1023,Z2020,Z3452,Z7041⟩,⟨Z1316,(R u48 Z2361 48),Z3873,(R Z7328 u75 75)⟩⟩,⟨⟨⟨Z345,Z7580,Z345,Z345⟩,(R u32 Z1580 32),Z2841,Z5272⟩,⟨⟨Z721,Z7729,Z721,Z721⟩,Z1860,Z3181,(R (R (R Z6772 u41 41) u75 75) u105 105)⟩,⟨(R (R Z1094 u81 81) u117 117),(R u112 Z2071 112),Z3572,(R (R Z7145 u41 41) u105 105)⟩,⟨Z1375,(R u112 Z2429 112),Z4757,(R Z7362 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R (R Z7437 u41 41) u105 105),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1450 96),(R u112 Z2485 112),Z4932⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R (R Z7645 u41 41) u105 105),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R u96 Z1646 96),Z2946,Z5733⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z7802 u41 41) u105 105),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z1955,Z3262,(R (R Z6856 u41 41) u105 105)⟩,⟨Z1188,(R u48 Z2255 48),Z3756,Z7229⟩⟩,⟨⟨⟨(R u65 Z226 65),Z7504,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1504,(R u53 (R u49 Z2686 49) 53),Z5140⟩,⟨⟨Z591,Z7678,Z591,Z591⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u121 Z3037 121),(R (R (R Z6266 u41 41) u75 75) u105 105)⟩,⟨(R (R Z986 u81 81) u115 115),Z1996,Z3357,(R (R Z6964 u41 41) u105 105)⟩,⟨(R u96 Z1235 96),Z2315,Z3832,(R (R (R Z7300 u41 41) u75 75) u105 105)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),Z7542,(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,(R u32 Z1531 32),(R (R (R Z2785 u86 86) u114 114) u117 117),(R Z5211 u86 86)⟩,⟨⟨(R Z665 u73 73),Z7706,(R Z665 u73 73),(R Z665 u73 73)⟩,Z1834,Z3109,(R (R Z6574 u41 41) u105 105)⟩,⟨Z1029,Z2029,Z3495,(R (R Z7088 u41 41) u105 105)⟩,⟨Z1338,(R u112 Z2376 112),Z3878,(R Z7335 u75 75)⟩⟩,⟨⟨⟨Z379,(R (R Z7590 u41 41) u105 105),Z379,Z379⟩,(R u96 Z1601 96),Z2867,Z5293⟩,⟨⟨Z737,(R (R Z7749 u41 41) u105 105),Z737,Z737⟩,Z1869,Z3193,Z6795⟩,⟨Z1112,Z2176,Z3617,(R (R Z7157 u41 41) u105 105)⟩,⟨Z1395,(R u112 Z2435 112),Z4775,(R Z7371 u75 75)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z7461 u41 41) u105 105),Z158,Z158⟩,(R u96 Z1457 96),(R (R Z2650 u50 50) u51 51),Z5007⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z7659,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u96 Z1650 96),Z2985,Z5746⟩,⟨⟨(R (R (R Z931 u81 81) u86 86) u114 114),(R (R Z7818 u41 41) u105 105),(R (R (R Z931 u81 81) u86 86) u114 114),(R (R (R Z931 u81 81) u86 86) u114 114)⟩,Z1960,(R u48 (R u32 Z3284 32) 48),(R (R Z6863 u41 41) u105 105)⟩,⟨Z1195,(R u112 Z2273 112),Z3762,Z7237⟩⟩,⟨⟨⟨(R u65 Z233 65),Z7511,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1509,(R u53 (R u49 Z2693 49) 53),Z5146⟩,⟨⟨Z618,Z7688,Z618,Z618⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z3052,(R (R Z6324 u41 41) u105 105)⟩,⟨Z993,Z2007,Z3385,(R (R Z6994 u41 41) u105 105)⟩,⟨(R u96 Z1247 96),Z2336,Z3858,(R Z7309 u75 75)⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u86 86),(R (R Z7548 u41 41) u105 105),(R (R Z299 u66 66) u86 86),(R (R Z299 u66 66) u86 86)⟩,(R u96 Z1549 96),Z2822,Z5242⟩,⟨⟨Z671,(R (R Z7713 u41 41) u105 105),Z671,Z671⟩,Z1848,(R u121 Z3138 121),(R (R Z6636 u41 41) u105 105)⟩,⟨Z1038,(R u48 Z2045 48),Z3501,Z7114⟩,⟨Z1349,(R u112 Z2386 112),Z3885,(R Z7342 u75 75)⟩⟩,⟨⟨⟨Z404,(R (R Z7614 u41 41) u105 105),Z404,Z404⟩,(R u96 Z1605 96),Z2887,Z5305⟩,⟨⟨(R Z772 u75 75),(R (R Z7769 u41 41) u105 105),(R Z772 u75 75),(R Z772 u75 75)⟩,Z1899,Z3211,Z6807⟩,⟨Z1148,Z2182,Z3632,(R Z7180 u75 75)⟩,⟨(R Z1410 u75 75),(R u48 Z2456 48),(R Z4801 u86 86),(R (R (R Z7379 u41 41) u75 75) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R Z7472 u41 41) u105 105),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1482,Z2672,Z5064⟩,⟨⟨Z519,Z7666,Z519,Z519⟩,(R u96 Z1654 96),Z2999,Z6014⟩,⟨⟨Z936,(R (R Z7824 u41 41) u105 105),Z936,Z936⟩,Z1972,(R u112 (R u96 Z3310 96) 112),(R (R Z6867 u41 41) u105 105)⟩,⟨(R u32 Z1203 32),(R u112 Z2280 112),Z3794,Z7264⟩⟩,⟨⟨⟨Z244,Z7517,Z244,Z244⟩,Z1513,(R u53 (R u49 Z2700 49) 53),Z5178⟩,⟨⟨(R u9 Z624 9),Z7693,(R u9 Z624 9),(R u9 Z624 9)⟩,(R (R Z1812 u97 97) u115 115),Z3087,(R (R Z6465 u41 41) u105 105)⟩,⟨Z1017,Z2016,Z3399,(R (R Z7017 u41 41) u105 105)⟩,⟨Z1281,(R Z2344 u105 105),Z3863,(R Z7321 u75 75)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z7557,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R u32 Z1574 32),(R (R Z2835 u115 115) u117 117),Z5264⟩,⟨⟨Z697,(R (R Z7717 u41 41) u105 105),Z697,Z697⟩,Z1856,Z3163,Z6710⟩,⟨(R u53 Z1046 53),(R u112 Z2061 112),Z3528,(R (R Z7121 u41 41) u105 105)⟩,⟨Z1355,(R u48 Z2408 48),(R Z4736 u86 86),(R Z7352 u75 75)⟩⟩,⟨⟨⟨(R u9 (R u1 Z417 1) 9),Z7626,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,Z1624,Z2892,(R Z5459 u86 86)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7786,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R (R Z1923 u97 97) u117 117),Z3235,Z6820⟩,⟨Z1164,Z2209,Z3641,(R Z7187 u75 75)⟩,⟨(R u32 Z1419 32),(R u112 Z2472 112),Z4904,(R Z7394 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z117 65),Z7423,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1440 96),(R u112 Z2480 112),Z4921⟩,⟨⟨Z471,Z7638,Z471,Z471⟩,(R u96 Z1643 96),(R u121 (R u113 Z2934 113) 121),Z5712⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7799 u41 41) u105 105),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1950,Z3258,(R (R Z6841 u41 41) u105 105)⟩,⟨Z1184,(R (R Z2241 u75 75) u105 105),Z3651,Z7219⟩⟩,⟨⟨⟨(R Z193 u66 66),Z7500,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1501,(R (R Z2677 u114 114) u115 115),Z5083⟩,⟨⟨Z565,(R (R Z7671 u41 41) u105 105),Z565,Z565⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z3031,(R (R Z6206 u41 41) u105 105)⟩,⟨⟨Z967,(R (R Z7831 u41 41) u105 105),Z967,Z967⟩,Z1990,Z3339,(R (R (R Z6925 u41 41) u75 75) u105 105)⟩,⟨(R u32 Z1218 32),Z2295,Z3829,(R (R Z7277 u41 41) u105 105)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z7538,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,Z1518,(R (R Z2781 u114 114) u117 117),Z5196⟩,⟨⟨Z634,Z7701,Z634,Z634⟩,Z1821,Z3104,(R (R Z6506 u41 41) u105 105)⟩,⟨Z1025,Z2025,Z3488,(R Z7056 u75 75)⟩,⟨Z1330,(R u48 Z2363 48),Z3874,(R Z7332 u75 75)⟩⟩,⟨⟨⟨Z348,(R (R Z7581 u41 41) u105 105),Z348,Z348⟩,(R u32 Z1582 32),Z2864,Z5279⟩,⟨⟨Z723,Z7740,Z723,Z723⟩,Z1864,Z3182,(R Z6775 u75 75)⟩,⟨Z1101,(R u112 Z2073 112),Z3613,(R (R Z7152 u41 41) u105 105)⟩,⟨Z1376,(R u112 Z2430 112),Z4763,(R (R (R Z7363 u41 41) u75 75) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z7440,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1451 96),(R u112 Z2487 112),Z4940⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R (R Z7653 u41 41) u105 105),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,(R u96 Z1647 96),Z2962,Z5743⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7808,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z1956,(R u48 (R u32 Z3274 32) 48),Z6858⟩,⟨Z1189,(R u48 Z2260 48),Z3758,Z7230⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7505 u41 41) u105 105),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1506,(R u53 (R u49 Z2687 49) 53),Z5143⟩,⟨⟨Z605,Z7683,Z605,Z605⟩,(R (R (R Z1762 u66 66) u97 97) u114 114),(R u121 Z3038 121),(R (R (R Z6268 u41 41) u75 75) u105 105)⟩,⟨(R (R Z988 u81 81) u115 115),Z1997,Z3359,(R (R Z6975 u41 41) u105 105)⟩,⟨(R u96 Z1236 96),Z2329,Z3852,(R Z7303 u75 75)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z7545,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u32 Z1533 32),Z2787,(R Z5213 u86 86)⟩,⟨⟨(R Z666 u73 73),Z7708,(R Z666 u73 73),(R Z666 u73 73)⟩,Z1845,Z3115,(R (R Z6604 u41 41) u105 105)⟩,⟨Z1030,(R u48 Z2038 48),Z3496,(R (R Z7100 u41 41) u105 105)⟩,⟨Z1341,(R u112 Z2377 112),Z3879,(R (R (R Z7336 u41 41) u75 75) u105 105)⟩⟩,⟨⟨⟨Z400,(R (R Z7605 u41 41) u105 105),Z400,Z400⟩,(R u96 Z1602 96),Z2870,Z5298⟩,⟨⟨Z738,(R (R Z7750 u41 41) u105 105),Z738,Z738⟩,Z1870,Z3207,Z6798⟩,⟨Z1114,Z2177,Z3618,Z7169⟩,⟨Z1397,(R u112 Z2436 112),Z4778,(R Z7376 u75 75)⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z7468 u41 41) u105 105),Z159,Z159⟩,(R u96 Z1458 96),(R (R Z2651 u50 50) u51 51),Z5023⟩,⟨⟨(R u9 Z513 9),(R (R Z7660 u41 41) u105 105),(R u9 Z513 9),(R u9 Z513 9)⟩,(R u96 Z1651 96),Z2988,Z5879⟩,⟨⟨(R (R (R (R Z932 u66 66) u81 81) u86 86) u114 114),(R (R Z7821 u41 41) u105 105),(R (R (R (R Z932 u66 66) u81 81) u86 86) u114 114),(R (R (R (R Z932 u66 66) u81 81) u86 86) u114 114)⟩,Z1962,(R u112 (R u96 Z3300 96) 112),(R (R Z6864 u41 41) u105 105)⟩,⟨Z1197,(R u112 Z2274 112),Z3763,Z7240⟩⟩,⟨⟨⟨(R u65 Z237 65),Z7512,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1510,(R u53 (R u49 Z2694 49) 53),Z5147⟩,⟨⟨(R u9 Z619 9),Z7689,(R u9 Z619 9),(R u9 Z619 9)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3054,(R (R Z6374 u41 41) u105 105)⟩,⟨Z999,Z2009,Z3388,Z7008⟩,⟨(R Z1250 u86 86),Z2341,Z3860,(R Z7312 u75 75)⟩⟩,⟨⟨⟨Z300,(R (R Z7549 u41 41) u105 105),Z300,Z300⟩,(R u96 Z1557 96),Z2823,Z5253⟩,⟨⟨Z676,(R (R Z7714 u41 41) u105 105),Z676,Z676⟩,Z1850,(R u121 Z3143 121),(R (R Z6650 u41 41) u105 105)⟩,⟨Z1039,(R u48 Z2048 48),Z3503,Z7117⟩,⟨Z1350,(R u112 Z2387 112),Z3886,(R Z7345 u75 75)⟩⟩,⟨⟨⟨(R u9 (R u1 Z408 1) 9),(R (R Z7615 u41 41) u105 105),(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,(R u96 Z1606 96),Z2888,Z5306⟩,⟨⟨Z774,(R (R Z7777 u41 41) u105 105),Z774,Z774⟩,(R (R Z1918 u97 97) u117 117),Z3222,Z6810⟩,⟨Z1154,(R Z2183 u105 105),Z3633,(R (R (R Z7181 u41 41) u75 75) u105 105)⟩,⟨(R Z1411 u75 75),(R u48 Z2457 48),Z4818,(R (R (R Z7380 u41 41) u75 75) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R Z7473 u41 41) u105 105),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,Z1485,Z2673,Z5067⟩,⟨⟨Z522,(R (R Z7667 u41 41) u105 105),Z522,Z522⟩,(R u96 Z1655 96),(R (R Z3020 u51 51) u57 57),Z6022⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R Z7825 u41 41) u105 105),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,Z1974,Z3328,(R (R Z6868 u41 41) u105 105)⟩,⟨(R u32 Z1209 32),(R u112 Z2281 112),Z3799,Z7271⟩⟩,⟨⟨⟨Z261,Z7521,Z261,Z261⟩,Z1514,Z2734,Z5183⟩,⟨⟨(R u9 Z625 9),Z7696,(R u9 Z625 9),(R u9 Z625 9)⟩,(R (R Z1814 u97 97) u115 115),Z3093,(R (R Z6466 u41 41) u105 105)⟩,⟨Z1018,Z2017,Z3434,(R (R Z7018 u41 41) u105 105)⟩,⟨(R u121 Z1287 121),(R Z2346 u105 105),Z3864,(R Z7324 u75 75)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z7560,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u32 Z1576 32),(R (R Z2836 u115 115) u117 117),Z5265⟩,⟨⟨Z702,Z7718,Z702,Z702⟩,Z1857,Z3164,(R (R Z6724 u41 41) u105 105)⟩,⟨(R (R (R Z1090 u81 81) u86 86) u117 117),(R u112 Z2064 112),Z3531,Z7123⟩,⟨Z1356,(R u48 Z2410 48),Z4742,(R Z7354 u75 75)⟩⟩,⟨⟨⟨(R u9 (R u1 Z420 1) 9),Z7633,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,(R u32 Z1628 32),(R u121 (R u113 Z2921 113) 121),(R Z5505 u86 86)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7787,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1924,Z3251,(R (R Z6822 u41 41) u105 105)⟩,⟨Z1167,Z2223,Z3642,Z7189⟩,⟨(R u32 Z1420 32),(R u112 Z2473 112),Z4910,Z7400⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15903 ok15903)
