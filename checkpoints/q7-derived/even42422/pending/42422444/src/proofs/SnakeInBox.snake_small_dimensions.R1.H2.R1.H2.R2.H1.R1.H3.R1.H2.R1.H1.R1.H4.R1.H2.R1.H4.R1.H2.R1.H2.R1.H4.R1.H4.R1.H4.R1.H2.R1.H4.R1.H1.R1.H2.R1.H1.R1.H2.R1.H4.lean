import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s14816 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 891802895300214792) (lf 2113540) (lf 2113540)) (lf 1548449) (lf 1153061709118423230) (lf 9297996778346138517550)) (node (node (lf 1252047979033067543) (lf 909818389160312852) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 185823237144659) (lf 3440941) (lf 9372081028500401651824)) (node (node (lf 26940786663433) (lf 11006820378) (lf 26940786663433) (lf 26940786663433)) (lf 17114587355) (lf 3359103) (lf 137449758998548)) (node (node (lf 1482805) (lf 134151828062250) (lf 1482805) (lf 1482805)) (lf 138554170245292) (lf 9371720694350722990108) (lf 1157533967294447658))) (node (node (node (lf 109961364504713) (lf 765688905285664780) (lf 109961364504713) (lf 109961364504713)) (lf 179225630408775) (lf 3252619) (lf 9372026952319524274228)) (node (node (lf 1270064576834289691) (lf 130849803452436) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 122060287959238) (lf 3244363) (lf 1125988426656464904)) (node (node (lf 102266259734699) (lf 137455329034266) (lf 102266259734699) (lf 102266259734699)) (lf 1810593) (lf 7600833256674315042832) (lf 141304022384662)) (node (lf 12416639157) (lf 9372026984762097385646) (lf 9371783744745506291740) (lf 134153707462726))) (node (node (node (lf 918828892453732493) (lf 1071934784021889038) (lf 918828892453732493) (lf 918828892453732493)) (lf 128657491853515) (lf 3490065) (lf 9371873833230728282170)) (node (node (lf 52228882915351) (lf 16375906326) (lf 52228882915351) (lf 52228882915351)) (lf 67626072694859) (lf 3490145) (lf 1125988426924900364)) (node (node (lf 12684992653) (lf 1126008769500627014) (lf 12684992653) (lf 12684992653)) (lf 15503777959) (lf 5829873772398985314328) (lf 10805493786)) (node (lf 1126004373065261226) (lf 69827109511223) (lf 6862999530218191224862) (lf 16375619666))) (node (node (node (lf 82209907429036952849055752) (lf 11006066708) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 131405532717199) (lf 3408159) (lf 8855419053356566134862)) (node (node (lf 1319065) (lf 1071967769371164694) (lf 1319065) (lf 1319065)) (lf 8389369941) (lf 3309943) (lf 141296774299662)) (node (node (lf 3288719401) (lf 1098987171870195750) (lf 3288719401) (lf 3288719401)) (lf 16040943787) (lf 6346391615862070296604) (lf 137449960644730)) (node (lf 16980091037) (lf 1702428837122097210) (lf 9150566932148176764958) (lf 1098956383530893320)))) (node (node (node (node (lf 1409392645) (lf 7453232278088559411208) (lf 1409392645) (lf 1409392645)) (lf 1450145) (lf 1056895) (lf 9298086850338686091310)) (node (node (lf 84628054252200188107210760) (lf 909820588183601172) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 5704933397) (lf 3408193) (lf 725157614459142152)) (node (node (lf 92919941079177) (lf 91264968343578) (lf 92919941079177) (lf 92919941079177)) (lf 17114587343) (lf 5829873768000938803216) (lf 17248321558)) (node (node (lf 16443220149) (lf 1071965570885075014) (lf 16443220149) (lf 16443220149)) (lf 69826572574767) (lf 9371729701549977747484) (lf 1071950180607967274))) (node (node (node (lf 24740957921293) (lf 76971317084172) (lf 24740957921293) (lf 24740957921293)) (lf 126458200129735) (lf 3326211) (lf 7896161326730020814902)) (node (node (lf 51129237069845) (lf 93461307146262) (lf 51129237069845) (lf 51129237069845)) (lf 14899929286) (lf 3391821) (lf 90170759151628)) (node (node (lf 1417261) (lf 1071947981786038310) (lf 1417261) (lf 1417261)) (lf 2105553) (lf 9371729694952907980816) (lf 93469293232154)) (node (lf 12416622761) (lf 1974449) (lf 8043735265026314502172) (lf 1157562556476244038))) (node (node (node (lf 43433863553039) (lf 1071946880798015502) (lf 43433863553039) (lf 43433863553039)) (lf 12249052440094493458444) (lf 3211543) (lf 9371909862027747311674)) (node (node (lf 86441664369572614550798350) (lf 909818389160312854) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 138003676356811) (lf 3244399) (lf 88520215707662)) (node (node (lf 61026049810471) (lf 1126010968523882570) (lf 61026049810471) (lf 61026049810471)) (lf 16712081577) (lf 6862900447727854010392) (lf 91270472278054)) (node (lf 8389107771) (lf 1684412239320891446) (lf 7822257243650597011486) (lf 137449758998610))) (node (node (node (lf 29139004497941) (lf 5503139860) (lf 29139004497941) (lf 29139004497941)) (lf 8781650092566125297806) (lf 3227943) (lf 9298239990318203011150)) (node (node (lf 12080971941) (lf 134156391399446) (lf 12080971941) (lf 12080971941)) (lf 14832853197) (lf 3473785) (lf 141296774594574)) (node (node (lf 7583703081) (lf 1125991174495682598) (lf 7583703081) (lf 7583703081)) (lf 16175161549) (lf 7600770212876601507868) (lf 891803996489564198)) (node (lf 8523341855) (lf 9298289549712696230074) (lf 9371765736944066543656) (lf 747672307484491784)))) (node (node (node (node (lf 22541129293829) (lf 765686708946944008) (lf 22541129293829) (lf 22541129293829)) (lf 5704884297) (lf 2105599) (lf 9371909855430677545006)) (node (node (lf 972878685320454280) (lf 1071965570347876372) (lf 972878685320454280) (lf 972878685320454280)) (lf 16376365269) (lf 3522881) (lf 747686057956655112)) (node (node (lf 12416524453) (lf 134151827439642) (lf 12416524453) (lf 12416524453)) (lf 1827037) (lf 8043483056850111528976) (lf 141300532297750)) (node (node (lf 65424633159703) (lf 1126034060818202698) (lf 65424633159703) (lf 65424633159703)) (lf 1648386740299874350) (lf 7896026204447548293148) (lf 141298653642794))) (node (node (node (lf 9887797121270329483268) (lf 747674509460684812) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 13490512009) (lf 3482023) (lf 9371927874227233570870)) (node (node (lf 85837127663781805736280076) (lf 16374775830) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 8120901657) (lf 3293523) (lf 891801246301208588)) (node (node (lf 11879686315) (lf 909820594223661098) (lf 11879686315) (lf 11879686315)) (lf 1990887) (lf 9371783738148436525072) (lf 111061479538714)) (node (lf 1531963) (lf 139104933028053) (lf 9371927859933582409756) (lf 1157555959674814538))) (node (node (node (lf 113260302041231) (lf 91262015422484) (lf 113260302041231) (lf 113260302041231)) (lf 1695823) (lf 3424537) (lf 9371927876426256826426)) (node (node (lf 999903581619609742) (lf 909820588183601174) (lf 999903581619609742) (lf 999903581619609742)) (lf 1126021967399051466) (lf 3408241) (lf 747686058359308302)) (node (node (lf 131403384971431) (lf 137449960325202) (lf 131403384971431) (lf 131403384971431)) (lf 131956832010408) (lf 9371765728147973521432) (lf 141300533067846)) (node (lf 8389107741) (lf 16712114393) (lf 9297996769550045495326) (lf 141303217045614))) (node (node (node (lf 10182981046451145187332) (lf 93469494558740) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 5436448785) (lf 3424553) (lf 9372081013107238862932)) (node (node (lf 161631296618535) (lf 137447141720086) (lf 161631296618535) (lf 161631296618535)) (lf 16980353229) (lf 3244411) (lf 11007172628)) (node (node (lf 11879686313) (lf 9224263843047671382058) (lf 11879686313) (lf 11879686313)) (lf 15772262573) (lf 9150296715071022415900) (lf 91270270304294)) (node (lf 12819292335) (lf 1711438235534327868) (lf 8043618180232095678508) (lf 1071931485487005704)))) (node (node (node (node (lf 9740205143287027277828) (lf 1099009160089813000) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 630789) (lf 3162371) (lf 9372062977818008420398)) (node (node (lf 50031738740763) (lf 1071967769371164692) (lf 50031738740763) (lf 50031738740763)) (lf 47834326425623) (lf 3227975) (lf 88519813513224)) (node (node (lf 163830319906859) (lf 1071967769371164698) (lf 163830319906859) (lf 163830319906859)) (lf 1826977) (lf 7526983229984559317008) (lf 141303216979990)) (node (lf 3825639449) (lf 9372026984762366017742) (lf 8043618171436002656284) (lf 108862456348742))) (node (node (node (lf 94568470151309) (lf 765688910386118668) (lf 94568470151309) (lf 94568470151309)) (lf 181425459003467) (lf 3244301) (lf 8043681238323460374586)) (node (node (lf 990895282853224588) (lf 108862657576982) (lf 990895282853224588) (lf 990895282853224588)) (lf 16711884953) (lf 3318163) (lf 1071945231396356108)) (node (node (lf 11879686309) (lf 108862657675334) (lf 11879686309) (lf 11879686309)) (lf 1892551) (lf 9298140877041540218896) (lf 130852689133594)) (node (lf 67623924883483) (lf 1135043461982863572) (lf 6862963501421172195358) (lf 1157562556744679498))) (node (node (node (lf 1187857) (lf 130849265860628) (lf 1187857) (lf 1187857)) (lf 61028197556239) (lf 3277083) (lf 8043744299713359953998)) (node (node (lf 270361) (lf 909835981346619414) (lf 270361) (lf 270361)) (lf 6241869901) (lf 3539313) (lf 1157533965415399438)) (node (node (lf 8781505959783715651750) (lf 137455329378426) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1925323) (lf 9371927857734559154200) (lf 141303217422446)) (node (lf 12685058221) (lf 69827377979483) (lf 8855364983772758523934) (lf 137455329353850))) (node (node (node (lf 47830836387863) (lf 130852890460180) (lf 47830836387863) (lf 47830836387863)) (lf 14027432137) (lf 3260715) (lf 9298239996915272777818)) (node (node (lf 126455515512999) (lf 111061680865306) (lf 126455515512999) (lf 126455515512999)) (lf 6376087583) (lf 3391869) (lf 111061479538708)) (node (node (lf 1532087) (lf 1071950177185185834) (lf 1532087) (lf 1532087)) (lf 16980222125) (lf 8043537106642709839900) (lf 141303620091942)) (node (lf 466993) (lf 69827243729007) (lf 9150404811357684154414) (lf 134149545574408))))) (node (node (node (node (node (lf 872488965) (lf 909817293809729544) (lf 872488965) (lf 872488965)) (lf 2105533) (lf 9445881521099197104318) (lf 9371783754641110941742)) (node (node (lf 1253401) (lf 91264968343572) (lf 1253401) (lf 1253401)) (lf 185823505580115) (lf 3457325) (lf 10805583898)) (node (node (lf 31338833174537) (lf 137449960325146) (lf 31338833174537) (lf 31338833174537)) (lf 14967038159) (lf 3383707) (lf 10804740118)) (node (node (lf 1387141674337476628) (lf 1126034058670719018) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 138554572898476) (lf 7527055294175667142684) (lf 909820594022334506))) (node (node (node (lf 109962438312073) (lf 891789696731086860) (lf 109962438312073) (lf 109962438312073)) (lf 179226167279687) (lf 3260675) (lf 8043618185729653817398)) (node (node (lf 1286173) (lf 1126030756914511892) (lf 1286173) (lf 1286173)) (lf 14899937495) (lf 3260747) (lf 725157614727577612)) (node (node (lf 128654538801323) (lf 891803996690890790) (lf 128654538801323) (lf 128654538801323)) (lf 1777873) (lf 9371720687753653223440) (lf 11007172634)) (node (lf 12416639145) (lf 13577380161132323012656) (lf 7896125283639350624284) (lf 141303620354118))) (node (node (node (lf 1171471) (lf 134149948211214) (lf 1171471) (lf 1171471)) (lf 128657491869899) (lf 3522833) (lf 8043735281518988918842)) (node (node (lf 34636696870927) (lf 11006820374) (lf 34636696870927) (lf 34636696870927)) (lf 50033349713947) (lf 3514795) (lf 88520215658510)) (node (node (lf 6936768500368374268044) (lf 111061680930890) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 16712081639) (lf 6862891440528599253016) (lf 17247944730)) (node (lf 4094124085) (lf 66528440148023) (lf 8043591150937750011934) (lf 17248976978))) (node (node (node (lf 79724190736521) (lf 91262015455252) (lf 79724190736521) (lf 79724190736521)) (lf 131405532684431) (lf 3473695) (lf 9150566958536455831630)) (node (node (lf 1319057) (lf 111058593857558) (lf 1319057) (lf 1319057)) (lf 8389369933) (lf 3408249) (lf 1071945231530573838)) (node (node (lf 3288703017) (lf 891803993603883046) (lf 3288703017) (lf 3288703017)) (lf 16846250187) (lf 6641539521041959993372) (lf 141304022728826)) (node (lf 4228341791) (lf 1702429936633724986) (lf 9298140884738121613342) (lf 74768267247624)))) (node (node (node (node (lf 106501) (lf 747672310437429256) (lf 106501) (lf 106501)) (lf 2105521) (lf 1056893) (lf 9371873826633658515502)) (node (node (lf 84628054252200188107194376) (lf 93463991631892) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12544200349672429731860) (lf 3440961) (lf 88519813005320)) (node (node (lf 11342766245) (lf 891806189405683738) (lf 11342766245) (lf 11342766245)) (lf 778333) (lf 6420169578360718196752) (lf 141298384551958)) (node (node (lf 16443154597) (lf 134153707110470) (lf 16443154597) (lf 16443154597)) (lf 62129856700463) (lf 6862999529118679597084) (lf 1157555957527330858))) (node (node (node (lf 42333143965709) (lf 134149814042636) (lf 42333143965709) (lf 42333143965709)) (lf 126458200178887) (lf 3350935) (lf 9371900852629469298742)) (node (node (lf 33537051025421) (lf 108856348983318) (lf 33537051025421) (lf 33537051025421)) (lf 8120901717) (lf 3195219) (lf 141298251169804)) (node (node (lf 33538124898317) (lf 134151560003622) (lf 33538124898317) (lf 33538124898317)) (lf 1712289) (lf 8043591143241168617488) (lf 141298653020186)) (node (lf 16711622837) (lf 16846332147) (lf 8855419025868775440412) (lf 111061479604298))) (node (node (node (lf 43433863667727) (lf 134151425605646) (lf 43433863667727) (lf 43433863667727)) (lf 14027432139) (lf 3277079) (lf 8855419042361449857082)) (node (node (lf 86441664369572614550765582) (lf 91264968343574) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1126021967399051466) (lf 3285391) (lf 141296773840910)) (node (node (lf 61026049810447) (lf 130852890460242) (lf 61026049810447) (lf 61026049810447)) (lf 16711753897) (lf 7895918115857467949080) (lf 141298385584166)) (node (lf 4094074909) (lf 1684415537855774774) (lf 8043618172535514284062) (lf 141304022384722))) (node (node (node (lf 46731190542357) (lf 130849265893396) (lf 46731190542357) (lf 46731190542357)) (lf 8781650092566125265038) (lf 3260711) (lf 9372081009808703979598)) (node (node (lf 12081004709) (lf 130849803452438) (lf 12081004709) (lf 12081004709)) (lf 14832853149) (lf 3506553) (lf 1157562552718147598)) (node (node (lf 7583703057) (lf 891806190211219498) (lf 7583703057) (lf 7583703057)) (lf 16175161517) (lf 7822131141761518780444) (lf 1157533967026012198)) (node (lf 12819325111) (lf 9372076526007534436538) (lf 8043618178033072422952) (lf 765686706262409224)))) (node (node (node (node (lf 22541666230281) (lf 1098971776693911560) (lf 22541666230281) (lf 22541666230281)) (lf 696393) (lf 2105597) (lf 9298140893534214635566)) (node (node (lf 32437673631771) (lf 134153706717204) (lf 32437673631771) (lf 32437673631771)) (lf 134155184308437) (lf 3547567) (lf 765700456466169864)) (node (node (lf 11342749833) (lf 93466407551002) (lf 11342749833) (lf 11342749833)) (lf 1827033) (lf 9371648630159615164432) (lf 111061479538710)) (node (node (lf 104465954168998) (lf 134156391399506) (lf 104465954168998) (lf 104465954168998)) (lf 132507192058031) (lf 9371765730346996776988) (lf 1157562554597195818))) (node (node (node (lf 9887797121271134789636) (lf 7453250294686092181516) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 972891882211819656) (lf 3514795) (lf 9372026953419035902006)) (node (node (lf 85837127663781805736230924) (lf 7919058966) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 14564384969) (lf 3342675) (lf 909815644810723340)) (node (node (lf 95119232770189) (lf 93469494886442) (lf 95119232770189) (lf 95119232770189)) (lf 1990891) (lf 8043681215233716191248) (lf 141300800765978)) (node (lf 67624059232299) (lf 139104933028021) (lf 9372026939125384740892) (lf 134153975898186))) (node (node (node (lf 113261375783055) (lf 93461307113492) (lf 113261375783055) (lf 113261375783055)) (lf 61028331806795) (lf 3490073) (lf 9298239979323086733370)) (node (node (lf 1318945) (lf 93463991631894) (lf 1318945) (lf 1318945)) (lf 137453719216330) (lf 3457393) (lf 765700456868823054)) (node (node (lf 131403384971407) (lf 134156391841902) (lf 131403384971407) (lf 131403384971407)) (lf 136354878521512) (lf 8043618169236979400728) (lf 111061681578058)) (node (lf 12685107381) (lf 16712114361) (lf 9371783745845017919518) (lf 1157562559160598638))) (node (node (node (lf 10182981059645284720644) (lf 108862657576980) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 7583965257) (lf 3457321) (lf 9298140915524447191126)) (node (node (lf 161631833489447) (lf 91270471270426) (lf 161631833489447) (lf 161631833489447)) (lf 14832738461) (lf 3309947) (lf 17248321556)) (node (node (lf 1499317) (lf 909820588720734250) (lf 1499317) (lf 1499317)) (lf 16980517069) (lf 9297870667660967264284) (lf 141298384912422)) (node (lf 12819292319) (lf 16980599029) (lf 8855419034664868462636) (lf 134149545558024)))) (node (node (node (node (lf 9740205152083657170948) (lf 1126034056389017608) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 696325) (lf 3195139) (lf 9372080992216517935150)) (node (node (lf 1270046982769180699) (lf 134153975185428) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 65426781003799) (lf 3293511) (lf 1071945231127920648)) (node (node (lf 163831125213227) (lf 134153975185434) (lf 163831125213227) (lf 163831125213227)) (lf 1810649) (lf 7895918111459421437968) (lf 17248976918)) (node (lf 3825541145) (lf 9372026984762366017710) (lf 8855274910680699322396) (lf 141300532396102))) (node (node (node (lf 112160656195725) (lf 134149814501388) (lf 112160656195725) (lf 112160656195725)) (lf 181425459019851) (lf 3244303) (lf 8043699252721969889338)) (node (node (lf 990895282853224588) (lf 111061680865302) (lf 990895282853224588) (lf 990895282853224588)) (lf 1794139) (lf 3408225) (lf 1157555955514064908)) (node (node (lf 11879686285) (lf 1071965573972082758) (lf 11879686285) (lf 11879686285)) (lf 1892519) (lf 9371927853336512643088) (lf 141303216979994)) (node (lf 12819325099) (lf 1135043461982863540) (lf 7527046288075924013086) (lf 141303216980050))) (node (node (node (lf 9346855575561) (lf 16374743060) (lf 9346855575561) (lf 9346855575561)) (lf 61028197523471) (lf 3391773) (lf 8855401038958056620110)) (node (node (lf 270353) (lf 1071965570347876374) (lf 270353) (lf 270353)) (lf 8389369947) (lf 3211639) (lf 909815644944941070)) (node (node (lf 8781505959783715651726) (lf 7305676356389798494246) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1925291) (lf 9372026936926361485336) (lf 17248977060)) (node (lf 12685058205) (lf 69827377979451) (lf 9371873817837565493278) (lf 141304023384186))) (node (node (node (lf 47832447000599) (lf 16375906324) (lf 47832447000599) (lf 47832447000599)) (lf 16174948557) (lf 3309867) (lf 9372026973210245202010)) (node (node (lf 126456052383911) (lf 11006525466) (lf 126456052383911) (lf 126456052383911)) (lf 6375989279) (lf 3416479) (lf 141303216979988)) (node (node (lf 16308986039) (lf 134151827767338) (lf 16308986039) (lf 16308986039)) (lf 138554573144268) (lf 6862963500321660567580) (lf 141298385207334)) (node (lf 96718788214909369626001440) (lf 115457138711704186097745982) (lf 7600896323561772761134) (lf 765686706262458376))))) (node (node (node (node (node (lf 1409359877) (lf 90169080954888) (lf 1409359877) (lf 1409359877)) (lf 1515681) (lf 1153061708313116862) (lf 7896134300734210031662)) (node (node (lf 13745439023113) (lf 134151558971412) (lf 13745439023113) (lf 13745439023113)) (lf 185823505596499) (lf 3391797) (lf 16375881857)) (node (node (lf 1333096279248805926) (lf 891803990382395418) (lf 1333096279248805926) (lf 1333096279248805926)) (lf 17114587351) (lf 7895891089861657165840) (lf 17247191062)) (node (node (lf 12416622757) (lf 8781560015069509140550) (lf 12416622757) (lf 12416622757)) (lf 1957999) (lf 7600842270470639566876) (lf 1157536166317735978))) (node (node (node (lf 900812294652559497) (lf 76971317035020) (lf 900812294652559497) (lf 900812294652559497)) (lf 179226167328839) (lf 3293443) (lf 9371846809433940754486)) (node (node (lf 15944730714125) (lf 11006066710) (lf 15944730714125) (lf 15944730714125)) (lf 14497276102) (lf 3293515) (lf 88520081440780)) (node (node (lf 128655344107691) (lf 909818395200405542) (lf 128655344107691) (lf 128655344107691)) (lf 2105561) (lf 7527055287578597376016) (lf 91270269943834)) (node (lf 12416639129) (lf 1657395039200477232) (lf 8043699236229295472668) (lf 108862456643654))) (node (node (node (lf 25840603766799) (lf 134149948227598) (lf 25840603766799) (lf 25840603766799)) (lf 1679437) (lf 3178773) (lf 8043744288718243676218)) (node (node (lf 52228882915343) (lf 137449960325142) (lf 52228882915343) (lf 52228882915343)) (lf 67626072694811) (lf 3539297) (lf 88520215674894)) (node (node (lf 1433647) (lf 1071967772995338314) (lf 1433647) (lf 1433647)) (lf 15503794345) (lf 7526974227183351070744) (lf 137449758998554)) (node (lf 4094124077) (lf 69826975031351) (lf 7896026205547059920926) (lf 10805493842))) (node (node (node (lf 7674638256168252850312) (lf 93461307146260) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8781650092566125297862) (lf 3490079) (lf 9298140911126400680014)) (node (node (lf 99517413531813) (lf 1126010965704917014) (lf 99517413531813) (lf 99517413531813)) (lf 8389369885) (lf 3424633) (lf 1157555955648282638)) (node (node (lf 3288702993) (lf 134151559331878) (lf 3288702993) (lf 3288702993)) (lf 16846250155) (lf 6862900449926877265948) (lf 765703206922960934)) (node (lf 8523341883) (lf 9372081034555501134042) (lf 9371927861033094037534) (lf 74768535683080)))) (node (node (node (node (lf 172037) (lf 7305676339897124077576) (lf 172037) (lf 172037)) (lf 2105505) (lf 1056889) (lf 8855401021365870575662)) (node (node (lf 101165808427144) (lf 134151827439636) (lf 101165808427144) (lf 101165808427144)) (lf 14765719765) (lf 3473729) (lf 88519813021704)) (node (node (lf 11342766217) (lf 909820588183601178) (lf 11342766217) (lf 11342766217)) (lf 761937) (lf 6862891436130552741904) (lf 141298653020182)) (node (node (lf 1098981675520925860) (lf 1126008766682021958) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 69826438094895) (lf 8043591149838238384156) (lf 134151828414506))) (node (node (node (lf 42334217707533) (lf 90169349390348) (lf 42334217707533) (lf 42334217707533)) (lf 1646665) (lf 3416479) (lf 8043744286519220420662)) (node (node (lf 51129237069837) (lf 111055640674326) (lf 51129237069837) (lf 51129237069837)) (lf 5973385241) (lf 3227987) (lf 747686058225090572)) (node (node (lf 11068316686594672508940) (lf 1125991177314582566) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 9445732885817342951584) (lf 8043618164838932889616) (lf 108862456250394)) (node (lf 16711622809) (lf 2007283) (lf 9150566931048665137180) (lf 141300800831562))) (node (node (node (lf 1216014783430770703) (lf 1745010708) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 13758980237) (lf 3293463) (lf 9150566947541339553850)) (node (node (lf 122058542678175) (lf 134151558971414) (lf 122058542678175) (lf 122058542678175)) (lf 122060556427466) (lf 3309935) (lf 90170759168014)) (node (node (lf 61026049777679) (lf 16375906386) (lf 61026049777679) (lf 61026049777679)) (lf 136355549855944) (lf 8043492068447412797464) (lf 141298654019626)) (node (lf 4094009373) (lf 2039929) (lf 8855274911780210950174) (lf 134156391817326))) (node (node (node (lf 46732801155093) (lf 16374775828) (lf 46732801155093) (lf 46732801155093)) (lf 7583965263) (lf 3309863) (lf 8043744303011894837332)) (node (node (lf 1368103) (lf 16375529494) (lf 1368103) (lf 1368103)) (lf 14832804045) (lf 3187075) (lf 10804707348)) (node (node (lf 11879702701) (lf 1098987172138631210) (lf 11879702701) (lf 11879702701)) (lf 16980467917) (lf 8043492070646436053020) (lf 909818394999078950)) (node (lf 12819325103) (lf 1711438235534573660) (lf 7527055302971760164908) (lf 909801896485748744)))) (node (node (node (node (lf 40133852274697) (lf 8781559980984648679432) (lf 40133852274697) (lf 40133852274697)) (lf 598021) (lf 2105593) (lf 9371927869829187059758)) (node (node (lf 50029859676187) (lf 108859570569236) (lf 50029859676187) (lf 50029859676187)) (lf 1761367) (lf 3342661) (lf 891801246032773128)) (node (node (lf 6789194545579406164104) (lf 1071965570347876378) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1827025) (lf 6346391609265000529936) (lf 10805198870)) (node (node (lf 3825655861) (lf 16375529554) (lf 3825655861) (lf 3825655861)) (lf 131407411798191) (lf 7527109337371195686940) (lf 909835987185123398))) (node (node (node (lf 112711552868493) (lf 765688907970199564) (lf 112711552868493) (lf 112711552868493)) (lf 1663051) (lf 3547567) (lf 9372062982216054931510)) (node (node (lf 103364831715468) (lf 137447140966422) (lf 103364831715468) (lf 103364831715468)) (lf 16711885013) (lf 3391829) (lf 88520081948684)) (node (node (lf 11611234469) (lf 1071950180809293866) (lf 11611234469) (lf 11611234469)) (lf 16242262246) (lf 7600977371862391160848) (lf 10805198874)) (node (lf 67624059232283) (lf 136905641074869) (lf 9372080982320913285148) (lf 141300801126474))) (node (node (node (lf 927837191354318991) (lf 108856348950548) (lf 927837191354318991) (lf 927837191354318991)) (lf 61028197556295) (lf 3522841) (lf 8855419052257054507084)) (node (node (lf 270367) (lf 134151827439638) (lf 270367) (lf 270367)) (lf 137453853434058) (lf 3482023) (lf 1157518572252381198)) (node (node (lf 131403384938639) (lf 130852890525806) (lf 131403384938639) (lf 131403384938639)) (lf 1958123) (lf 8043699234030272217112) (lf 141300801503306)) (node (lf 12685107373) (lf 1153058410180837560) (lf 7600977379558972555294) (lf 16375881846))) (node (node (node (lf 10182981059645553156100) (lf 111061680865300) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 7583965201) (lf 3195179) (lf 9371927891819419615318)) (node (node (lf 161631833538599) (lf 93469494558746) (lf 161631833538599) (lf 161631833538599)) (lf 16980353181) (lf 3342715) (lf 91270269943828)) (node (node (lf 1532085) (lf 1098989371161919530) (lf 1532085) (lf 1532085)) (lf 16980517037) (lf 9371657643955939688476) (lf 1071947981584711718)) (node (lf 17114325175) (lf 9445872513900345000124) (lf 9371927868729675431980) (lf 1125974681820758024)))) (node (node (node (node (lf 110512261243017) (lf 76967290503180) (lf 110512261243017) (lf 110512261243017)) (lf 1459212463857270788) (lf 3219847) (lf 8043618184630142189620)) (node (node (lf 1270064574955225115) (lf 16375234580) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 65426780905495) (lf 3342663) (lf 1157555955245629448)) (node (node (lf 163831125229611) (lf 16375234586) (lf 163831125229611) (lf 163831125229611)) (lf 1810641) (lf 8043492064049366286352) (lf 10805493782)) (node (lf 8120639529) (lf 8855513644349823500462) (lf 9150422815860589019164) (lf 1071965573770756166))) (node (node (node (lf 112161729937549) (lf 1125976880844521484) (lf 112161729937549) (lf 112161729937549)) (lf 120410416455883) (lf 3326223) (lf 8043708259921224646714)) (node (node (lf 17044242358287) (lf 11006525462) (lf 17044242358287) (lf 17044242358287)) (lf 67626206978075) (lf 3440993) (lf 141303619878924)) (node (node (lf 12684992677) (lf 134153707487302) (lf 12684992677) (lf 12684992677)) (lf 16040911047) (lf 9372026932528314974224) (lf 16375881754)) (node (lf 16845889723) (lf 1135041812513849524) (lf 8043555122140730982430) (lf 16375234593))) (node (node (node (lf 44531361882121) (lf 7919026196) (lf 44531361882121) (lf 44531361882121)) (lf 131405532717255) (lf 3473693) (lf 9298122896727891165262)) (node (node (lf 1319071) (lf 134153706717206) (lf 1319071) (lf 1319071)) (lf 6241869853) (lf 3252619) (lf 1157536164438687758)) (node (node (lf 8781505959783715618958) (lf 765703201621360678) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 16846282987) (lf 9372080980121890029592) (lf 11007172726)) (node (lf 16980091061) (lf 68727731871803) (lf 8043744273325080887326) (lf 141304022384758))) (node (node (node (lf 1252030385236410391) (lf 137449960325140) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 1522266157846528083) (lf 3326251) (lf 9372081016405773746266)) (node (node (lf 126456052433063) (lf 130852890460186) (lf 126456052433063) (lf 126456052433063)) (lf 8523603999) (lf 3473789) (lf 16375881748)) (node (node (lf 1990843) (lf 93466407878698) (lf 1990843) (lf 1990843)) (lf 138554573144236) (lf 8043555121041219354652) (lf 1157562554328760358)) (node (lf 1564833) (lf 140204578693311) (lf 8043618181331607306286) (lf 134149545607176))))) (node (node (node (node (node (lf 73733) (lf 1071946880395362312) (lf 73733) (lf 73733)) (lf 2105529) (lf 2105473) (lf 8043708253324154880046)) (node (node (lf 84628054252200188107210772) (lf 891806189405683732) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1744981) (lf 3350935) (lf 725156514947497992)) (node (node (lf 1333096279248805896) (lf 909818389160312858) (lf 1333096279248805896) (lf 1333096279248805896)) (lf 14967038111) (lf 8043465042451602014224) (lf 11007172630)) (node (node (lf 16443187381) (lf 9224281872839343685702) (lf 16443187381) (lf 16443187381)) (lf 69826572574799) (lf 8855220867485170778140) (lf 141298653347882))) (node (node (node (lf 1155085) (lf 90169348931596) (lf 1155085) (lf 1155085)) (lf 126457663258823) (lf 3318163) (lf 9371864823832450269238)) (node (node (lf 33537051025429) (lf 91262015455254) (lf 33537051025429) (lf 33537051025429)) (lf 122060287959238) (lf 3342667) (lf 88520081489932)) (node (node (lf 128655344124075) (lf 91270471630886) (lf 128655344124075) (lf 128655344124075)) (lf 1777825) (lf 7600842263873569800208) (lf 141298384551962)) (node (lf 16711622839) (lf 1974511) (lf 7896134290838605381660) (lf 141300532691014))) (node (node (node (lf 43432789811215) (lf 90169483608078) (lf 43432789811215) (lf 43432789811215)) (lf 5167996941) (lf 3277077) (lf 9298122885732774887482)) (node (node (lf 52231030431771) (lf 891803990382395414) (lf 52231030431771) (lf 52231030431771)) (lf 67626072629275) (lf 3211631) (lf 141296773808142)) (node (node (lf 25841409253391) (lf 134153975922762) (lf 25841409253391) (lf 25841409253391)) (lf 16712081609) (lf 8043483061248158040088) (lf 141304022384666)) (node (lf 4094124061) (lf 1684415537923153974) (lf 7527109338470707314718) (lf 17247944786))) (node (node (node (lf 15944596496389) (lf 111055640674324) (lf 15944596496389) (lf 15944596496389)) (lf 8191291231262545068174) (lf 3211559) (lf 9371927887421373104206)) (node (node (lf 11544101029) (lf 16375234582) (lf 11544101029) (lf 11544101029)) (lf 14832853205) (lf 3449251) (lf 134151224279054)) (node (node (lf 7583703085) (lf 91267384623142) (lf 7583703085) (lf 7583703085)) (lf 15772246187) (lf 7526983236581629083676) (lf 1157518573862993958)) (node (lf 4228309023) (lf 9372081034555501134010) (lf 9372026940224896368670) (lf 90169080446984)))) (node (node (node (node (lf 1122313) (lf 7453250292487068925960) (lf 1122313) (lf 1122313)) (lf 9445588753034933305504) (lf 1056881) (lf 9150548926545760272430)) (node (node (lf 118759605141657) (lf 93466407550996) (lf 118759605141657) (lf 118759605141657)) (lf 16376332501) (lf 3506497) (lf 88519813054472)) (node (node (lf 101716168319113) (lf 93463991631898) (lf 101716168319113) (lf 101716168319113)) (lf 106390194915959185433296928) (lf 7600761199080276983824) (lf 108862456250390)) (node (node (lf 1499191) (lf 134153975251018) (lf 1499191) (lf 1499191)) (lf 1648386740367253550) (lf 7527091322972686172188) (lf 141303620124714))) (node (node (node (lf 42334217805837) (lf 134151425589260) (lf 42334217805837) (lf 42334217805837)) (lf 4899528713) (lf 3449251) (lf 8855401025763917086774)) (node (node (lf 85837127663781805736280084) (lf 130849265893398) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 5973286937) (lf 3277139) (lf 765700456734605324)) (node (node (lf 1351112876781576204) (lf 891806195714146346) (lf 1351112876781576204) (lf 1351112876781576204)) (lf 1925351) (lf 9297996761853464100880) (lf 141300532297754)) (node (lf 9150418326558640242840) (lf 2056435) (lf 9298140883638609985564) (lf 1071967772794011722))) (node (node (node (lf 95668115996815) (lf 11006033940) (lf 95668115996815) (lf 95668115996815)) (lf 990906280989769868) (lf 3408153) (lf 9298140900131284402234)) (node (node (lf 999903581619609742) (lf 891806189405683734) (lf 999903581619609742) (lf 999903581619609742)) (lf 137453853442267) (lf 3342703) (lf 141298251186190)) (node (node (lf 96218744414351) (lf 11006820434) (lf 96218744414351) (lf 96218744414351)) (lf 136355549855912) (lf 7600842268271616311320) (lf 108862658322502)) (node (lf 8389107757) (lf 1693423836756377656) (lf 9150422816960100646942) (lf 141303620681838))) (node (node (node (lf 10182836931263069331460) (lf 91270471270420) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 7583965261) (lf 3326247) (lf 9371909876321398472788)) (node (node (lf 30239724216359) (lf 137455329034262) (lf 30239724216359) (lf 30239724216359)) (lf 16980353237) (lf 3219847) (lf 10804740116)) (node (node (lf 11879702697) (lf 891806192627138602) (lf 11879702697) (lf 11879702697)) (lf 16980467885) (lf 8855148809891132719132) (lf 1157536166049300518)) (node (lf 17114325179) (lf 1711438235534573628) (lf 9371765739143089799212) (lf 74772293779464)))) (node (node (node (node (lf 40134926082057) (lf 134149546065928) (lf 40134926082057) (lf 40134926082057)) (lf 696397) (lf 2105585) (lf 9372026949020989390894)) (node (node (lf 50031738724379) (lf 111056177938452) (lf 50031738724379) (lf 50031738724379)) (lf 65426781003847) (lf 3211591) (lf 909815644542287880)) (node (node (lf 1400875) (lf 134153706717210) (lf 1400875) (lf 1400875)) (lf 2105567) (lf 6862900443329807499280) (lf 17247649814)) (node (node (lf 3825655833) (lf 137455329034322) (lf 3825655833) (lf 3825655833)) (lf 131407143362735) (lf 7822257242551085383708) (lf 1157536168196784198))) (node (node (node (lf 112711552966797) (lf 1098971776962347020) (lf 112711552966797) (lf 112711552966797)) (lf 181424653697099) (lf 3178761) (lf 9372080996614564446262)) (node (node (lf 120958896832669) (lf 93469494558742) (lf 120958896832669) (lf 120958896832669)) (lf 16711885001) (lf 3539285) (lf 141296640081932)) (node (node (lf 11611234445) (lf 909835987386449990) (lf 11611234445) (lf 11611234445)) (lf 1958119) (lf 8043735258429244735504) (lf 17247649818)) (node (lf 67624193450027) (lf 139104664330421) (lf 8043537107742221467678) (lf 1126010968322555978))) (node (node (node (lf 113261375897743) (lf 111055640641556) (lf 113261375897743) (lf 113261375897743)) (lf 43435743043599) (lf 3244315) (lf 9371927886321861476428)) (node (node (lf 270365) (lf 93466407550998) (lf 270365) (lf 270365)) (lf 6241869909) (lf 3506545) (lf 891801246435426318)) (node (node (lf 7010555477762724118670) (lf 1126030759733182574) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 2056427) (lf 7896134288639582126104) (lf 11007172690)) (node (lf 12685107357) (lf 2056315) (lf 8043699237328807100446) (lf 17248977014))) (node (node (node (lf 30238650343447) (lf 11006525460) (lf 30238650343447) (lf 30238650343447)) (lf 14027448525) (lf 3244331) (lf 9372026971011221946454)) (node (node (lf 127005875364007) (lf 108862657576986) (lf 127005875364007) (lf 127005875364007)) (lf 8523604059) (lf 3375485) (lf 108862456250388)) (node (node (lf 1990837) (lf 9224281857446180896810) (lf 1990837) (lf 1990837)) (lf 16174915757) (lf 6862945485923151052828) (lf 1157555957258895398)) (node (lf 17114325167) (lf 2089087) (lf 7896026214343152943150) (lf 74768535699464)))) (node (node (node (node (lf 92369178460297) (lf 76967558938636) (lf 92369178460297) (lf 92369178460297)) (lf 1630279) (lf 3227907) (lf 9371927873127721943092)) (node (node (lf 1270064576834273307) (lf 137447141425172) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 122060287959238) (lf 3195211) (lf 88519813808136)) (node (node (lf 102816082665643) (lf 16375529498) (lf 102816082665643) (lf 102816082665643)) (lf 2105565) (lf 6420241635954756255760) (lf 17247944726)) (node (lf 8120639513) (lf 9372026984762365821102) (lf 9297996768450533867548) (lf 1157555959406379078))) (node (node (node (lf 112161730035853) (lf 78066802130958) (lf 112161730035853) (lf 112161730035853)) (lf 128656686547147) (lf 3457297) (lf 9298086856935755857978)) (node (node (lf 34636696870935) (lf 130852890460182) (lf 34636696870935) (lf 34636696870935)) (lf 67626341195803) (lf 3473761) (lf 88520082243596)) (node (node (lf 11611185293) (lf 108862657970246) (lf 11611185293) (lf 11611185293)) (lf 16040911015) (lf 9372080975723843518480) (lf 17248976922)) (node (lf 16845856939) (lf 69827109511255) (lf 7600842271570151194654) (lf 16375881810))) (node (node (node (lf 82209907429036952849072140) (lf 137447140933652) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 113813078204559) (lf 3490077) (lf 9371909873022863589454)) (node (node (lf 1319069) (lf 1126008766681628694) (lf 1319069) (lf 1319069)) (lf 6241820749) (lf 3277175) (lf 88520216166414)) (node (node (lf 3288719405) (lf 891803991187963942) (lf 3288719405) (lf 3288719405)) (lf 16040943819) (lf 6198817663272125448220) (lf 17248321654)) (node (lf 12684992669) (lf 69827243499579) (lf 8855419026968287068190) (lf 630578716099051528))) (node (node (node (lf 1252047977422454807) (lf 891803990382395412) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 1522266157846528083) (lf 3391789) (lf 9372063014101892137072)) (node (node (lf 1384489) (lf 16375906330) (lf 1384489) (lf 1384489)) (lf 14967070935) (lf 3506557) (lf 17248976916)) (node (node (lf 133053390700724) (lf 1125993373518938154) (lf 133053390700724) (lf 133053390700724)) (lf 131957100478636) (lf 9297933718055750565916) (lf 891806195512819754)) (node (lf 2105535) (lf 1153061709118554334) (lf 8855274920576303972398) (lf 1125974681820807176))))))
set_option maxRecDepth 524288 in
private def p14816 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb42c0400f882e104418f820d0406003c03d80bb0b6501ee20b841100f610b427c84130d020744172840707e101ee2088417082a19fc20384e301ca156c158819f079d003e2098411082e1a0420a867f004e03942ad80d90562067c0078621031a01ec18f820d040602da0c6c417082203942ad80b30bce01e433b8325062e0a8a007c00f040e080c139818d03f3105420983ad138d048626a847281670c5c10681ff019901ee2d982e500d202cc0fc8086801f03940078411082e156c20b8411064a0c5c10381ff03260a8c03d40d186720d3a032c2310699003e00780650e1202261ad89c080cb1c2c20b84110e1a019436380890c2e266c131839e81131c2c38680650d8e104420b820b03fe0564131833d0bdd019620b8411041607fc021814702ae185a007c70b082e104410581ff08421b1c00781570aa21c32007c411082a105c33f80e50ab6067c15880d9080e0194007808908a610cc27583ce80cb104420b831703fe083421080d10bce1b1c388870b0652082c03281210a7a05140ae8047066e126a210c70b0bd2051438486250266054c073871901fe03c4234842109920e3a312c1ff041605640a2870b0e22105c2088337093609442f7c355073117a63858411082e185c090899b066e164e1aa839a82431c2409980eb02ea04822a8c1470c2d13961928329046501ee33b807b0039136e0a587768917130c229447f8ed61e040a4879e8167074405944518ef21c6c10381ff03261f5c0c8801c887f114427384bc886310c421f445b866e0e6a22ac4ef09b5113e134822a88870c3c1e78a07097910d620b841506520c941058207022a08cc19d834c885f105c20a833b021a0d3a0e7c4350885059e0b381cf025e0e944f3847e855707ec245842f09ca0f3a0a8c36102a109ce20b84150676042c1a741f988b613ec227419d8862134a072c325041a081c047401d8822105431a8325063e0074155828d0c55024616387ac806f05ac13a83a4803b105c20980e506f60df4208831f041a080c00e80370b25007620884150c6a105c31984130c6e101c192820d040e0b940e883f1068a13e40fc819d033e10b42f4855109a202441d2801d04e618921a2c1d105ca0f3c1f884e305c313ec27c426f868a0cd20b4c43508a9039607284150666104c4e3875a81cb05a407289ad0dfd05a620884170c66104c31b8407004e04fc2f78167039e04bc23f8483085a10c426884fd07e20c341d240e585c20d641998411082a105c31984130c6e101c194831f041a080c05d859305ca07441f884f9085a134435e83b9141e0e0c31380e504de17a40b483a48d7b1044101831f041a1af2170c33308221054209831f041a080c1dd82e10dfe1af635e80bb0b26029439f43a1812e0f743a342e1804e104420b8633082618dc2038325063e1d6c09f85ef02ce073c0978483052610c431584fd05c20fc21cfc3a1065e0e7a50fc7a904aa1f4a4d6c3ad135928761428a1b800212bc265842289db0cf4115443789da10da50cc2c1050515fe2088309065915ee2bd81c9038a15fa2bdc57b039e167a50bc1ff062e033a0edc1db142b037c05b4a1387560cd2508c4970445283e176824e8de71bcc378820e891312240fd4a0d822a282e19d80fc941310d42624a07885e1392502c0df05e600de01b80b8896b13ec25a44c18866130418745038906135427e45018a061402224c4ef0891280e4a882c31291121627d84848d570284256845789ba115a1c0c35707011aa635586a9041d1d863b08763041d28061b28334811b038404649ff86ae0cd24fec25704411d963b28767041d27ee19d833493f3091411c49ab846e26ac08d49f7894212b2279c4b909e5273e14c89cf044527d619e833493e70d9c19a49f186ce090a20ec221092e107424f823693df0d940df812693db0d7419a49eb89f6116a4f4c1fb09a6135424649e789f613424f2c4ad09e3137427849e3826600e2335c9ab0471112e265844a8cd3105c20984110cd60e2433446d58292053436a49e1863e0c5c1674477858a274a237c0ed082e104c208831f062e082c0ff847706ba0ebc1f283e7037e11bc1cc839b02ae0984166446f866e11da215c46f050a10ac25949df8012271400089dd935e115a4edc42b08f9109e23d84258002109c21249d9847626ac08e49d788de0894215849c8937105c20a834d069e08b407f822101e2126c25c846c93ab0cdc19a49d3852e274611289cf850a273624b84ef0955128626e84a088ef104c208835708ee0ebc1f2447788ee272e1ab87a3875e0cd223bc33108ee272c3e1447786ae104c208833107ce06fc18f8415064a11dc14683b888ef1f3c0d882bb0f1e266423b8421095a1e8c14249c1882e104c4e049cb8826272620a89c787720c9418f828c888b13b422249c5814a027a3d1c7d7052e0ce43d1411f823e0df24e1c4cb095d270609a837c937f08f41bd49bd829204624ddc14d01e926e63e882550f4d01d6052800900e926de19c8264936b105c209837a936708e44d8c001094226be26e841e80a7018c029461982520df21e2c3c50c3126b620a841303160eea4d5c47b135312e425249a789de125a4d2c4dd08ed268e39d87b105861eea4d0c0f5084211a24cfc667071219824cec4ef08cd266e38c81490e19054620b841102a20e6a4ccc1490239) (ReplayFast.packedGroup 6 0x1ec205cc33b067202e2048c5e701221cda2f3c2c505821cca2edc7bb0fa21ddc1928317040e07fc0c982a30bce1c6224cc3f90865063620b8413001e19e41ed864a8173063405c849788220cc41978413087706fc1f340b9831a02e42ed43c18826104432e865f07b2196208fc413082210ec216864907b2191a05cc411064a0c5c14f89e1066e02e43cf87a90c1e1e9a05cc0b9028a0cdc4f08325062e0a7c19884150826125c1e0811f13e2094424c87430f8e1f5c16283bb02ea10ea24cc5e90932089208fc3c1066e27841928317053e0ca4132811f0fa21ed43a187c704aa185e1618658823f0cdc18b83c1092e2784192829f0822047c21d89a3085a0fe4324411f81720cbc20b8413023d02e619b80b313c20c9418b829f06620cbc20a841308220ca4091812700ae013c0ba8265077609043eb803501721e7c3d4860f8f361cbc38883f9058a0a6c33a40b9864a0cc4209841507760c5c14f849701720fe422845e783220a6c31644c9882213243bb45b5882e10443e887b50f8e095416085e6892f0c5c18f82cf0662105420987dd0f960a5c2da89f104a2089424b84ef09560a0414383b90fb516d62da8a1f0f71181e4d8823a8bff1dcc23b87268b6b1f743e587470f72164616189d28173081c0ff8193063e080c10680b90eee1f4439d87190b6a1bec35d8191014a16422fcc3f907c517de163823a8bcf267c303443b8826104421d86448bb7063419789c10d9d13263b9872707f20a5c1628674893312641fc84dd09920e422e9c42508d916d63e885b3853a1c62257c3c10b6a1e9a1e0c4af0b650e2e20b8411078218120c6c18d07160cec10581ff040e080c237876487170cec1c545b58f360a6c38844af852e0a7438b4479800204744d2841e8717063419c832f08220cc420983e707ca0aec19b85b5036211bc3bd876b0ee60a5c14284af099611e408e838b13a516d62378776831b0cdc0c6833b0f161e4c3c883f90416081c10181ff0eca064c00e81910e1916ce3e382990e3d15d614f82970c2111fe14e85d888fb0b3c121418d86760632203c47d07c6121c27a418d841607fc19b81590406070420384110b6a0ce42ed847f0aea1ddc393818d0ef515d6128832f082e104c20885b30bce063c2e9860307f226fc2ba45d38a6a0fe41c889a1099116ce20984110e8606e4301860107b227842fe447f840607fc0e084110b6611fc2fb87770e4e0fe40dc85d3047a194416287728bef16cc12881490bd31cec23b87ba831b0fe40c645b5840e07fc3ee85b50672064c2f3c325062e0a841d145db865e278412145d9844a000424b84ef0835174e19789b48b7f13bc50845b58fa605243be43c387f20e421d1c41508220e8a1e0c65f0712196a1d1c3a307860f041df85f68787104420a83a3003a0f0c30844c789de131a2d9c7d102921dea2d0c9d701e910ee33983db0ce910b61ef83dd016d101e18f83170416080c0ff81c105a210b420387930f0a1cac16383370f1616841a0815908761e422d0c78b0f0a104c2088329062e1e0413282550b6a199c1ed8664880f0c7c18b82d1040607fc0e08337080e1ee43d8820b03fe0cec0ac843b0f69101e19c8407066e0c7c18b82d1040607fc0e084110652082c13285a10b6a0cec0ac89b90bfa180c1fc85808b43080c0ff81c1041614d40dc833b02b21d0c21dc3f90b41101e19b820303fe070419784170826082c1bd837d048a2814094811908f612e42528237080e10ec50f442d863e0c5c168820303fe070421687930f0a1cac16383370f160e2c2df85b30c7916fe1948317136d16ce1c584110cd20f6c333442d828a080c0ff81c1065e105c20983370b660dec1be8245140a04a420384a5097211ec08d853502920cec21645b3863e0c5c16887b90e661ec40dc814907161dbc2d985b58826104431e864107b218fa2d0c411016e18541ee86028aeb104c3e985350b41144e105804303fe056c11a831f062e080c0e082d10a2615d42fd863d029616022bac235063e0c5c168820d0086285c12c85810b96012c2fe4513846a0c7c18b82d1041a010c50b8413082214d40a582590aea182c304860707b6144a2d9c329062e0cfc1a082648b4317f41ec86008b1319ac08d458786760562203c235063e0c5c1688239046e1604203838b871a0e2c0074407882e0e841c385ff0b0e0f7c20345818e760b1c3e945358e7606e43e945258a4a14d402585188aeb105c20885db0bb20e242df443f87f21e4221dc34102b10f1605e804d000226bc21d43a38bf20f14307427984f20ba419642ef881e0e8a149c3b705de0fd205dc0df017507e600089dd013503960cf82b1061e10fc04340b788261044106831f0406039405b85b481cb07e42098411064a0c7c14986710aea01ac072457583f21bfa2aec14f024d11ce0a184728883130c220405f82d609d402f40e581ca1572057c2e503a20fc4057855b89fe117e261845e81a3105c20a80d08aa30eb419a453d867227fa219c4330b62168404c8574886710cc2e980950ca1148e19c83348a2702643a344f9863e0c5c1664473849e0e0a234c41708260d6c1be445393d20e92219c097012617921d0c41107421622216c77d0e4e1d9c210c1b902350e8620984110c3618541d08602880f025c3a3418d8372180a03dc07b0a2600bc291407b8056)) (q (ReplayFast.packedGroup 6 0x14c272401d803a09f426d40d78bf6035c08a460b8006101226dc4db0879045620a841701720d3c1a6801d06520c94119811308e5035e20a841701720d3c1a685fb0652164c18b8265003a13940898053022a1b5406b8750822b105c05c8415069a0d3c1c584e502261d2a06bc415082e02e41a7820b040e03b421e811500a6035a304c3571425181620b8413048a091c1c1813f0d7511ce20b841306520c7c105820308e517fe1ac824d047d17ee1ac801d0172105c20a841306520c941058203069a0df41bd834f0466093408981428b2702e420b84110b2517a60c589608bcf0a6c2464439884e046a019c0a5006610e420f44938252124a233c467023502762118447013907660ec816d041d176e19e82268b8b1adc35a820e8b7f1cdc39a820e8b6b13ec08c4497884e0462235c49708d515760c580e889df0cec2774513940e0f3a27dc12901cd13ce14b822289df042c07c44bb8976129a273c9db099d137e19c822689bb095410644d5800e107a269c007001a1f9a0d3c1a707a9132e15d89f8898b001421144c3847612fe4fb8282897b286c14044bb93b6046225cc19101e905460a8823888cb11940fd44af875e0d744fa44a9857608e224dc1470231124e07f80e68923088c247c9cd050112360428005090f020422584228907129c11b42f5800a10120f0c2f503c202ea23ec005084911de11d829504a208aa238c2c3044e08a41288295047627dc1fd446f81fe008a018c05b0006107c21c803088cf04a4075440b8b7e03521fdc2c30509039608b851281b30364072434588160d1206bc38508cd02be06b80ae82cf102c0b343cf881a0f3a058c0d701610fbe20483fa81b7102c1f7406181b601821d2c40f0749022e06c808a810f036404343f188160fc21f6c40b07d911962618464880b121c202444d8972113222cc4d50905114627d84a8888f132c22c443b8996111a21cc4dd08710c3e262830e885312f4187441b89760c3a0fdc48f03f5106624681fa8003106400044058852000206ac41b0001032606a80c881970354065429388260a4a02fc0db00bd00de2078036816b037c05a40cd81ba0332047c0e1011d100e208840487ab10541ea40cf81ba033a200c41108050ffe208840087eb10441ff42eb88260fd20edc2eb03b510d62738470885f07ec1878a0909210e8e0fd84930921057619e8263045505464fb8284803b00741b2843a803b0e2c0a8815d0f521e7c3d383f90f4e081c0ff81930c4200720aec0b9082a105c1a7815d04e610bc21a415d864a0c5c14f815d06ce0ca40a882650b6a0e8c27943c184ea0c3c25f84d509a600da0aec15d071702e420b841506520c941a6842f046505762288151062e0ca4135831f08fa11440a881ff0416057418b832904d60c9414f83c10fa611bc233838a87830f042da44518172114427781790ab9114624d8317063e11f41928317053e0944257845108de1df43ee8417040e07fc0c9860f08ee137a228c4af01720cd41d684510b670fe43eb44af82a21f4c2f487d089370544194831704ca126c05985b2893705442da84f307830c5c194815104ca0c9414f83a3878212bc24d82550745126e3da82970f590e8e1948151062e099405c83a3093516d618f8317059605443e987bb0f620b042ed45b3829e015a279c329062e09943dc8a1f062e0c7c1668325053e1ee43e5846f0c2e1d1a252c3e309e612922d0c35b026e0492233c27d04aa1b721e0c31f062e0f5c1658325053e119c3b782550781108e211800089df053c07e44af863e0c5c1eb82cb08220f0412a87b501220fe433a4477803a0e24317443d8172126a1dfc2c505050e6e05c83348543121c21e420d853a08920a8c4110172105c1b083990736054c21d820d142e0514128815108ee0c9418b829f063e0b3c25782a10f8e1f7438f8743017a0efa23bc6d90d961b8437584770dd110ee2098411075e10ea150c4af040e07fc0c98325062e0a8427784df0bfe1df2277c72f0e22188405e85c489bf1684312860e89930b14142441f883e000224bc4cb09bd02e619c80b8877f0b142ee40b9867602e21d1c317063e0b3c192829f082e10542088145074611bc04886630cc2199c1df83890fa10e8e1c583a30fa511be3d4861b0fb9119e316877a84fb189c2f3879e817302e40218329062e082c0ff827d0f4e1dec2338157066e09ac3e8825b08de104c05c8791028e1824208860b040607fc3ee83db038217ea233c27d0f4e02e40218329063e0c5c10581ff092e1f7419b826b02ba0b3c4f885b487470c7c18b82cf078109f61928317053e02e4021832f082e104c10581ff0992055c19b84db0746063c13e85b30c5618b44dd846709de11d4258c619023109f61d1818f062e0ca405c804304d60cc41978417082a104c20886050c1a18441c387770f3e1eec07a825708da1ec425c824309620aec13e828707721f3a26dc4db028e05343c544db89b61d9a316c76b052e1dca315c787052e1e02313c25904b61e5a312c1910e2e11dc38246218ed6064438844c98172010c10581ff09920cdc0ae461b852e1f2a307c77d03221c82264c20703fe064c26445b38b661e7a264c317063e27bc1678325053e02e41d1860f070a05343b584c90ef9183e18b831f13de0b3c05c804306520cdc13587d30f3e27c42f485e784ae) (q (ReplayFast.packedGroup 6 0x564072430f85261c943a283ad022e0c9c18c8205040208240fe83df0b7e0b043988359066a0c3c39c815902920ce43a085750e590c3e1ac89d4860f0d544ea42938e8a0eb41028201041207f42df82c10e620d644fd422587f20f2a0fdc35903cf093412040c18252038c06f80410d4e00b40148594810f1d1407182010642021c0f382eb075a08043a280e3010e045c102820903fa16fc160873106b20cd44ea833b0e721d04392815902920fe4294408781be1d14071820101c21444283852d0a760f6c29c80870526030429b408781c2038c28380df0a22021c29541e783ce0f741ec853083cf14bc1ef853e839f044c00f40d981c603740a2804e818f044c07340c5891e0892061c259029602ea060c06b0ddd021e03486ee80bf030413a816b085e07ec05480ad0882122c02f80bd010d03060b580c0817f05ac158819f03a202fc060c0c7018a03040fd84410916107205fc1d105ca09d40b582b1033e10bc18780c3017e073c02f80a501b1069e06e85cb01be07a40f384330c460c9c18c81fd060e069a216c0dd01be173c04a859c81af037406f80d68853037406f80e10a8602542a4441d80be029404344178b5a024c2f0441581260b942f1419781ba037c070854d0126151a065c077032e1194065441381ba037c1ef83db0111104606e80df07b2035e06b85d0834b03ec0118353034a023a203c28910f50c1e1ff81ff0805033618380cc87c30d9c11f415386c2054c09343d789da05ec2ed43a189920b143554277848209dc121439f86ae0eac1f983e8873b0964303439b83160eb41de438b85120a0a1c1c35f04850dfe14189e507c10d7614b82990e390d3607180dd00a10cce07180dd04be0142196c22d00410ca6396822f0d1d0c961028201041207f414485c4863f0804102820903fa1bca18ec32706320d04153431781c6038407f8013004a1a1a189c25100a10c261028201041207f435442f1827e03aa16fc231044d0aa628d80770a090a96154831305490b2e13882df08510ae60bb80ea827304f409c811e84fb097c11f41f584560e741cf835d03e907c61af8261047d068614c8280801f03ec0f881a1001d076618481d884f30d9c11f89f103db089c115817b85fe05ea0d4c2c1098505be092812301ce03ac0d481d303da05bc08f41a981d606a4073410f821e03a207ec33f02aa03f2139c1d7007107ae1a080fc8037021400d41d5824e075409140f9821a03e20bdc2b302f5068e1b381718682049c07c812303d6068c0b881d5023d094e383868d0213038c0708109003d08ce07180dd041f053c027420b81c6037407085570a0a011c2a541dd86fa0dfc0ee82f105d5081e1a0822684070c5418e82cc82ff062c0bf41ff86ba0cdc50941f5860a07660fa83fe811f0ae4047418d866e0e9c1ce400f801e07620bdc00f04f1059e007832c823f003c10741158576094412140e58292180a044c0890bc5035e04a859e81a315842de80970b7102e6058805f0862117205bc1b9023902ce11682208113193c04985ae806b04340ac401d84ae1072007c0e5003a051405c8417082a0ca4192820b03fe0d3c1a6800f071608cc0ac811301a209443a5843d0ea1003e07280b304e6047c20b801d022a009c01a81450826082c103820303fe1d343aa875f01ae11ec266811902520df41aa83570eb21d8404483f904a6003c0b380b681af091405c8325062e26a411b825101ad047e07280b304e61d6c209841706f60ccc4e44115806a11cc08a8273016503961ad8035082e104c194831f08d20dec09b824e81a302e420b84110bdd033e1aa8334817712ec11b40b3803a02e420b8411041607fc0ac815706aa098c1cc404d817a0132044c7590ebe0f0c3b14053880e047201ac035075a0d641cd403586b202e420b841100a61e3c01a87cf073209742fd405381121d6a01ac385003a082c0ff811702b617ec1ac801d028a02e420b841304be090c11582bb052a1f0c14284ad134a12c200ec01d06b2014a00ec01d017200d4048c35b066900d601a835700a700741cd4035806a1d8c01a801d01720cd41ab89ad0fb500d62c980350eb20ca42c9831700a609a40488251006a1ec43c583d70c0a04fc11b84a30942111c39d85350b02027c051803900c6135434e40918652164c0298251006a1e2c3d883d7082e104c18f86bb049e091c1c181290a6a26aa029c59307ae00d43c587b100a6039437240538166015a01ac05307ae105c209820303fe070427c8035085a0f6432983890c0100d6209818d071200d42fe405387ae080c0ff81c100a50196170841a80a7014c18f83d7062e0b2c19282a3023e1044048865103721d0c39b829b0e09014e3c789ad0e9900d61c483db0c250076209841706660df400e8035026a049c0bd80d10172105c20a820b040e01945064035803a00d413e825f0826105c199837b047a0eb41d7824d00a6104418f8317040607fc05d81c1019e0e84227814b0e5610fc219444f83fe0c5c06784110dd61ba424c86ca874307fc10181c1063e02ec1d085b30fb510fe21f879284fb0c5c192801d0172035e151822a806b105c209833306fa0dec00e859301720ca4192831f062e093c01a80b3009e0a8c22740538b260eb43e7401d8bf6045406b85930bf61e7c1c58777003a1b9420a841701720d34194831704ca) (ReplayFast.packedGroup 6 0x542b68027017e0e7c03d843305fa16640f18013018203842a3819f0562038c288840d01a601840b2816b006e15f400b808906ee036c2d282e104e20b8c20d4061881a034c155405d81ba037c01380bf073e005403d84330b3215b40f18013018203842a3819f0562103406981b508260aac01bc0df01c614442cc802702ca05ac2be8375002d005605f839f004e0c6406e80df03fa005401b83df01b100de0138015012e037407080df013215040098571033e0ac420680e30a1202fc1cf831901a607f402e856704e20b641e784e909d60674260803705ee15bc21983a70801017606e80e101be15042b8819f05620f3c06f80e301ba142427184e905c20674034857306e600dc2b740158026009c07180df085210b4158819f002a143402e80610b2a0f3c27184e905c2067401b859b06e6035c034c2db07d9018606e80df0aca0be4071850d0852067c158840d01a609c416c844280bb037406f80150aca0be4071850d004e10a4009842d033e0ac420680d3057a01742ca82710885017601382bd01ba037c00a856505f2038c2868429002610b4158840d01a6017427184eb05c2130413a859b06e60ddc06b857b07e101760138429002610b40cf82b1079d00560138429002610b40cf82b1081a038c06e80d3012a0b7428b801501ae017416382bf00c2171c1b983c10b990186138802b08361144124405d81ba038c28b80bf073e009c06f83cf09d2067401b85cd06e60dd402085c701a200b43604015804e10a4009842d033e0ac41a24013817e0e7c01380dd01be004c00a842900c2025403d843300ba104403485c900d61c02034c0dd076a1704034870080bb037406f8027073e0054030809500f610cc17b840901c6145c16e842901a60ec41d985c90b820ab4035819900b90186013801508520e7c07180dd01a6037c286856500f60be4219840900c20ec41d985970b160b5c156819900da017638082c7058a1be4145835903ce12dc25a86a502d2106c02e808a80c3037406f856503d20be4071850d0852038406b841105b60fb427b84fd0a0206741f78385006e166c1a4834701ca15da00ac39f004e038c06e80df01c2025c04c85090a8201ec21983df05ee079400a85730392036c27b84fd0a0206741f78385006e15bc1a4834701ca157a00ac0dd01c2037c2a083b1076615ac2b1806d0e01004e05f839f004e0c6407180dd01be07f400a81970026005c20783ff08660794065851102d600dc03084d909a20b8405681c9038602ac2d740cb881e009c0cb80e301ba034c04981c70a3a05ac01b84d909a20e8c17081990b860ecc044841507e102b606980df01b60e8c2d7819901570ecc2c6406181ba037c013839f00f610cc2b681e3032e034c0da841307620ecc2d4858d033201b424484850305004e00a80bf073e004a00bc0dd01be16ac04985de8027037406f8027063207f41ff8433032e038c07083a706920d1c01280610196004c00b853280c3037406f8579012616da00ac0bf073e009c06e80df00f610cc00a80f70c95005606e85cb01be009c05f839f00f610cc17e8409034e038c29680e10aa61664069816b04ea00dc26b84d9088202ac2f5834b0c7200541578061015a1302055c0130336018405583a281ef038c29680e10aa60e9c1a483470bd60396012801301971a8434f83f90d35030601380c10c99022601380dd01be022205fc0cb017d03661ff8432817f1f64013831901ba037c0fe80bf08021f3421983f90fa902fe3ec868504020c841758027064e0c6410280e301ba034c06f81fd01c20e9c1ff83d50f7e10cc16284130c9619342e585990aa614b405f864e81970ebc1ab831903fa0fac4ea8402819301d422280008183037406f8416804f009c1cf873c8173091c11c40b1874e0e62013c0270e520d6c09281350e4502be1aa83a708b5021e1308382804f01ec013873c80f70c640fe83fe804f0eb40728745004e021c0a2807a810f021c19b873902960f6430a4087866e1b2406c83db0c2901ee06f8745022e021c072802700f606cc0db80c10162032402180af06160bf417d85b10cf6199c05c839700521ce408c84e70721032610481fd02ae0cfc0ad40b181ba1d141938319040a080410481fd0bca0f642df8739067a1cb43a0829f052e1772057c0c101be032423082e113d602bc186827104ea0fc432a86790b560de405880290be5030610481fd0726161a057c0c908c6067434180d3041207f407080c10ab219ec0b580af01960e1431880f702b103063a283d9066e1ce2057c16b05dd01ee06e85cb0ca20bf40f4807b0c9605ac13a80af0192118c0ce83a4815f03742e5820903fa010c02380450c7a17f41cb815a80f7037c2cc80af0be20dd41bb864f0c760b940e8802b00f502be06f85990182073401483730c9e0b9403dc3f10ab602c2013c0e5010e009c149833506d20dac06085f0804f03940438745019e045c0d983db01be1a0c100820901c215642d8833500f619f417280af07e201a427f861f08be062c05880270052050c2fa407b81be038c1b6836f0cae010403d86a685271944325833506b20d54398873907120e1c4ec40e58e8a0814100820903fa0eb4149830f01ca0cbc19a83590e620b042df432f8e8a0cbc1edc73907b30fe43a0432f865e2752072c3070e4a045c10481fd0e72)))) (q (q (ReplayFast.packedGroup 6 0x77c440401b85120034262847d010a000425e843b0896270c23d8437052a01cc038838b0452072c0528095012e08b403e811b023a006c077819502c604bc0828435090105ae0b980d900ba0d5419a83ad02fa032c44d89910512068a0a8c15102d606cc006817706b20cd41d688ff00461ff20d9c15102d60a24003817706b20cd41d6825f123d05de47c891b123203ec0c58907048203aa0b5c86704e621b20a8c0d91236028e1d6830680b302c411a816b00b20cd40bb83ad075e032c0a8805d030606cc16189db03f606e44ac80231035016602c81b304ba06cc4ed818308e20d5c0fa81b9044608c43f889990fd10166145800d00320d5c0f981e680330a240068085098a135400084bd0876128421b829500e601c411582290302028c128822d046e006c00c8245048e03fc02c80e90076209a145c86b10c221b43778023001e062c3f2886301d6001c120c12902ad05ae11a80b102e601740b5828906aa0cd40bb83ad02fa032c0a8847103060b0c32181b90462206a0a8c91f124223fc14d82c105e20544123882a82d70d5419a83ad02d606b44364207913222844518197053606e442080bd074107ee0be83ad0236190c09482b9080d06b620281b2807f07ec126813f007e0bc20d3c30507e9060e161800709aa101425084b3035902c619c80b1034e060c4688359066a0eb446a41838482060c006828b05220d640eb8197066a0eb447788ed108a0b140dc8206852322ec07d81df11910a2e47088e904e70d642a8418390a6216442b835903ae065c42f883f058a06e40a58182848322b41ac8335075a22c2103c14b00a70fe402941a781620ce4145827305860e2c25684f1134a12cc14481a701b611c412382310482081c45b424185ea090414787f8840f22fc4608609118a06e410380b6851f062c1784273914a22c401186090fee22d417a82c104e50a2e429885906721bb4426847104621f8c003884f001e089e0ef88508307014c1fc885c81630cf41aa833502e60eb40be80d900ba060c06580b1115a234447281a3858a0a2a058c33d06aa0cd41d680cb030603640b9805d02fa0a3c0d18251044e08ac15982a3060a02c2147c853109a217c161828b8372190a0d1c1a7034622d20f6c3f303d90a0e50d83be83db0ef41dd80d303d909fe005840484fb09742594275929218244a34099874e0262139c4b3071507161f981c5073d09c61f983bc84bf0a6c25e425d801a1012124c0850101090601187de83cb008c3f5416f86b605ba06dc2c3097e036a0b5c00703ca05aa0f3c1e71205088e0d287e70d16003a103c38d07c507d611887f482df04d40b741f3858207be50d838a83470b040d141ed856a0a3206cc33d01b1066605e8199084507ae005842483d3052c23c41df82921094236847b03bd036612e80d904560c6419382a283cf008c3ff41e580461fca0f1c18f00c1077e08c849301e104b6096822a83b70d940934173875e27b2032c1b90385008e089823100ca008a07dc10b01f605cc07441d786c61e8a0e8c3af14010696118810d034901960328352801f13bc08580e9001e039a0e6c4ef021605142da41c9832203ca0e3c365142507161f281ef080502661318155013203f206cc35f01b1070e2138998836b052c1e241b3858612cc25381ad88ee0fea0d3c2c3034708ec4fb838a833f11b40794169884a05a20cec2a1099d066622380a0832f09f412f8333032d030619980c080f7097c199827880af01ec02b419783da090a060c27d04be081c060806c831b095c303403984e600e20c1c28910b500f601e89cd034105fe05a81d703be04920bdc00b001a20720b8c289111905b6006886e82d7003443d416988f6126a08ac5d9022a28720b2c2990815056e0df812481570b0c05541578292125a0a0c2c3080a12cc13f403d8532088a01cc039007a0bcc50a412d848608fc17f82e9059d008e118802281ef037c0718038807f076c01f40e5828204ec08f40db858608e206cc25d04860f5c11f40d783722662069c2e705da0902068c2310451033616189b281970a4418d828e818305ec12140bf84a217fa056c299097902ae50d828281330cf40fa409382e207aa02fc33700bd023e0d181ea81170d540c6408986ce090203dc1f3019901b61a0822a80d30ce416f4065835a023a030c3ad031605fc0d8846680bf0e9c1a7405d85aa0c441694037853a088a013c16d02ad005e09f80e6802b0c640fe83370805004e05f8015006e005c00981cd039607442f8861d0c9e0edc1bc8643042e18ea009c01501ba005c2e580df004e02fc1cf807b086607a400980c101c2154c0cf82b101c614b420680d300ba17c40b282aa80bb005400b80d3004e03742e580e30a5a00dc070855300260304206819f01be02fc1cf807b086607a4158805f0c960bf41ba8377011218ec17283f104e2019200bc037002600540608027032e0ac40cf8017068a022200bc027002a034c00980c1006e071c0cb819f01c60374049851d01be02fc1cf807b0866079402e8017081a0dcc1ba85d701a2010401581650d8210640dc845902590176206816b04ea114a01bc013002a030420680bf073e009c07180dd01a6037c07085990a22151c2b682b1033e01ec21982fd006e07140e481c30afa16bc2c68379076e16942d48513059500de02e80dd01be) (q (ReplayFast.packedGroup 6 0x1a92096c13f025904c6009820103fa0702097c427084104b6096824d0ea504b61958321046a093c092c13f0239048e18c80e301ba0cac027805102aa0992090c2bb0362004a08ec00f0ead02ee08e86e30da2052412a80ba823b095c06180bb028e1dd208dc3a7066e0d4208ac29b0501041e00480d4820b052407840fb87e60d5c1cf83e706020b9c16640ef81de240c47d82c111f103be50182c7058a250a069c0d300b903b624f84c70785035e442828912c9034e16782e907c101ce042800500e5034613b857f04850306162819880470ce401140b5867603ea058c33901a1029e0a281da812f0fcc1f24071887601c2049c0ab042e0332048c33b034902361ac80c080fb053c119835b012501ee08980e880370cdc0b9401987e60e02007c01b001e22cc00c88ab052e2134144827d0501006e00d82890036025c046809100f601f405882c3014e0e2a058c00f11c60a5c14080a7895a26940e6401b812e024403d800f0036215c42e859104aa216c42c833f0c11025e0538289012d029e048807b001e025c00680ab097a0a5c4714097811a0244069807c811b003c04b82890119025e007809700f602d204bc00d109d024600c800f10aa0a24006807b0156236203dc01b00f602c404b801b06c601f400780d3001a075c04880a7119902460ef8115052e0242069c00f0036214442d81ff10ba216414b81df0436085424840b18032003c04b801b014e237204bc0b1012e003400d8363001e045414b88c280fb003c0698853001a01f414480ec81a7006c06b836501a5035e03e80d681db02ac46840d7812e0a24006800f016b02ac45d4097801e023203ec00f003600641b180b501ae01f404b40a7831602b204bc00f10a6003400d8363014e235a03ec0190036003c1b180b501ae025c03e40d7919e034e09a815a816b003c05888b7012e003c42740b18032003c45c40ad86c60eac0f640a7852e0452048c33711d502061d5827080f70cec0eb400f80360d5c007803d807a0a6406b84bc801f006c00c807b050e0a2410d800f10e6224c1d581ff112202440ef85e904e101ee00c801b001e006400d807b05360a0425584b30892267422a8081022e101400680a6810302b40c884b901e609fc04083c90336058415883cf09d2048408380850162221a03dc0190036258c03d8895131624fc4b7800d03fe077c4c4400f81da0cec509800e80f7006403d40b190e6056c0998822815b02c44ad400f92c224f43d0800e8123024444340a984c2022a01ec21b042a00f202cc11309f5006e00d805901522194430886d075a15740c5828f060e042c075881f10d602d443140a9803202a40068289015a242c48b88f7075a15740c58307021603ac48a8241120902a6454884d1162229400683ad0aba062c183810b01d622bc12088a680b3006c054828900b22182054c01b015200640698299007a0684255845501de05bc11680e101c6008419440ef8152240c47f835b075a0cd41838901067623f4112819111e5034e396816f11ed02a6381816f1149006e00c801b011a02a406980a70436035e1098164814f006404680a701a7221c4398893075a15740c5828f060e042c0758823112221fc05ac1290016055a054c0190036023404880a90426273c162870102de21f2054c0190036023404880a7853200f410a84bc81231bdc0b78872811b213c42d807d075a15741478853060e042c0bd822710b1006e0068289003602b414480a7011a235c04888f0811b0a2400d800d0119029e00d8097851200340568289001a023438e816f1185023614b84bc80370a240068019012e006c046825f131a024616283bf037212b41bf8457134a271404f80b7023602a4053815f07e2140c097408d925e25c44b6855d077e044c25982f51019006e00c807b00320a2404b801b011a0e2c255845500ba003414d82a50cda032c1d68091066e0cec058819102820f2c4c383f91309006e1b382a500f6006c058833b01f627cc1d6893c81631da40b7892280f71e9403d409791be1c3c45c88dd077e15740b783ad060e12b408588cf11b6269406b88c6812b044c00b408d858a0b0c4c3407b82de24fa00dc29b03220a042558449133a115404084b901e60f24041814501fe0f340ea8123024e05e40ba81bb0c5206bc069828d064e04c408f4019867200640e8801b001a023404a836713e601ec09683ad02fa09440938145012e23041e2884a812f27cc1d688fe812b023400d828900320d6c19a83ad02fa16844a388ff105e091c06d408d80320d6c09a82b9066901f6376816e80b31bbc0b7401b80320d6c19a83ad02fa049409a887a80330ce4058801b0032016403e800d051202341ac8335075a097c4c0408d926225d4011818b0aba182440780eb05e2044402e8977010a04f4419808d058a02d4052854680fb2224139888c80b3243413989108033016400681ad11ea008c00c87fa80b32194438818303c9006e058805902a205ac03e800d0036025404b81d706b20cd40cb812d075a212c12881b512a5025e401894504ea06940dc81c31249025601180fb012a075c1ac8335032e04b41d687e104a206d440c4095902a077c404407d80fa0254011887504e621ea04ac7ed04e61fca03ec007012a21d407d807c812b075c1ac8335032e04b41d6884304a206d4103407d9132) (ReplayFast.packedGroup 6 0xd64013872d04860aec061801c804f012c353800b04a20424396402180060c84195804b049d004e0228423088e00ba001c003001600ea001c013000600ac1b1823f075e010c1b18030803b1014259806a8007000c015801306c6038c06e820903fa038411f8251001e1b7c19981f10f32101424e8221045a08bc34c8025006a013a001c02b002602241f080030576094400e800f0dbd0076022801d080a12cc0fe8201040a08242df838b0ddd00760cc83c50362029a009c0e301be008400986a7008204dc00e40138042004c12387308027008401580130006007400c873c802700ac01086c9080a129c014801d00321e343d982370472094415d8027002605140d88478805300ac0108405094e019c2548730804300ac022820501ba037c0fe80e10042107c22b804700060154123802d00521b0c05285670a8a1b9c03c8077038e168c2c7831d032500a602280bd005204d407b4055808a1be436d80a5005f02f404d8121013900b6366804501ba037c05e8567014a0c7a014c0e301ba037c016856700521462016c0e301ba037c017802d0a11011e015801d003200843d9827f094e02e416187be8043038c06f8021013e007402380410d66038c06f804101661a8c0508054816701140cc80a185861ad204fc021008a00ac07180df0006027c4f186a303320aec033409f81c6037c05b8308804306c4010402b81c6037c06280f50056027c0598047016e011407180dd0d821acc16380a103321a8c20284a7062617da050c00d0d49027e059802b01ea038c06f8047016e1a9a023c0e301be011c357402b8166002c01587310e8a091c4d982c10e6900ae05980c501760c6419082d10056027c07180dd001610142538313046d027e06280b306320c84168802b00161edc3d5804501ba03841628a1d0bae01e42aa402b808a002c07180e1048e1edc20f84570f560b1450e809f014200ac03c85068177002c02280bb048e1cc436d80bd03f2029437c40bb80160814100820903fa02ec39887450b7e0b044d940bb819a011406087ab01761f22060c0450332030416187b6819b1b6c06686de81770b1c0cc40b38632080419081fd01760b3c05941098186176202ac0e301ba101423c84a7028a08ec128805481ef038c06e80df0b761584015851481eb045c10081fd038202ea078c5510dcd00ee07180df001a00ec35240c5836202ea04ec0bd013902ee0a08012816f04dc02040b381120702022c00f0e29007e19c81c680230ce40e8400383a2000c1b2833101c6038400f400380060ccc0df8020800702cc05b80e301ba0c9c18c80e1054e000c23680f70176031415480e301ba083c0df89ef0026051415d805104a201142ec801101e102ee07b80e301ba083c4f78145017603d424686f481ef038c06e80c5037e004c38a82bb06262742001c0b300061092062c35d01761c52061c703053a1d0205bc0b30e1e038c06e820f0ed227bc0a280b708da12e43d240b788fa1bda059c0670d320d9418c8321059a06fc34683330d2a0a6407180dd041e1a4415d8127028a02cc21580f481671a340c8869e80d70a1439a4067837e004a001c003000a038c06f86a513c61bc2018c0310669012621380b6808b1dc44e88768804f038c06e80df004e149402285ed0052160a022c04500921752025c0e301be03dc096803a808f0074020402781c60374013804700ce00bc28a804b0a3d019e07180dd01be142c0258508808f037406f802d008e00ac2b0402780ce00ac013406781c6037c290802f0a1d0186343822f0d61007600e811d075e019c03081230039019e1a089fe80c300741938319065601841a082a300da09a40b9811c80c3007403082530d8a1c4c376870f0e2a095c002835d0bb10186092801d064e0c64153832b04ce042406f80b30176018434b86890d321a2c12b820b0b4e01ac06240618176018437c86c304ae019a030c0bb010a11f423d820b091a1b4c0c780610dcd02ee14c829d0f8902ce34a86d70f4a1bdc3cc80850536082a033c0070bb1008618c83210041007618c8321003a00861668012803b008407180dd009e00740288395072e016e0be8334804f037406f8585008a15a2010c14306320cac13381fd004e022c00ec143024a0c6410280e301be0804195820903fa03841328159069a04fc03387830f121d943bf86d30d5e00840a685850a4e016c0158693065a0072033c125027e0c64195814304ca0d3410481fd02b204a407180df00ce02ec059879d0eea1b8c35c8257028e030a059c0bb041207f40ac80e301be008405986d10d460524061c5850056149a059c20903fa056407180df01c204c408c85850a9e149c23a802b134e267435686b101e202cc18b406786320cac13280670f5d02ee05d86d701861e72033c0df01c21e543b686db04b605340b485850a9e019c37c4143823a04f61d7853c82630814100820903fa04c2092c201041204940a14131829605343b2402184aa096436b401f804209bc00f411d86320c841688130802b005409a811c80630c641958339066e09aa00ac32b064204b4127837106f200c411e8013040207f40e0817d002a272a018c13d040208240968129048a081407180dd03fa003c02886990dbe00c42e2414186320c841674015802a0f9209ec12d040208240a180e301c2073a099c00d0016))) (q (ReplayFast.packedGroup 6 0x7c01780a1008d00be017805712820284497814708f206e447b4047812e24dc0018287015623da00fc031008e012c0088065003e24d2032c097002225140a38079083e11e40b484a1014d012e0238011004221e447e8079009501560088078808f0cf40408031809a24f402384af009a24f402a8959006228640d484b304a2101403484d280ab251c026893d01b2011a026c055001e01341d5830700910136024806512a208d447d80ef009a063424f89a7042a27f2032c943066e0d7c2a84057866e0d842a84055801e2532028c09f001e014402a893900a70cf40294055801e22f4007894f00aa250c12b8877001a11fa02ac00f00920cfc1af805480a702044a6405180a200444244051809200bc048801111fa201c45f895512960a6c0288038809b095c2fb40478022254a01cc01110f100560498014805f004449d4015801e005404c801c804300444ab401d8022252a00ac01d1272007449f8873011e055407e818f1172179c00a8800803b01240aa807701f900461c2808f00a60044007801d124e2544010894301de00e4423802f129d00e60078385011e014c43b89510042250c0778047100a01744a783f9009a168409b8038809b23ec1ad8877105a05fc05280b10b61011e17a84a709ea02e441685a1036217e44a74021801e014c1c2808f06ce011c4a6401d80a60e14047834103a2003c1c2808f00a601f4423887712a200744a180ef004202444024021800a0e7200ec00f070a023c029807d108e0d0400e802111f622f40a28251129e0f0c0ce804c80a70e14047813d001e21dc4a88933001a23ec0298065124d014e0078951126623ec0dc8877001a023c02981e9108d014e046894f01de250c4a888fb0372022c0298251028a01b402b8a0a811f0124035c00f1271012e16281ee809302f4024800f10ee22f4006804b12860954047404b80960d9c04e404b801e22f44a7829d043e0a941b38877001a25441fc85d904a2012c4f8855101a600c406583010cdd01260358049001e22f443b83af001a101424e894f001e137404d894280930124035c00f12950126024800f126501260078951129e21dc45e88fb00d6003414e89270092102c0a2822f002a201205ec07912962554202849d052e13cc10984bc80e70a7403940938676272a047c47f129d022e03f895101de0fe40dc808e80d722f44a7829d00d5004e009808a80eb0a2403a4045808a024a012c0a5004902ee16381b913bd01ce0c8807280cf0e8c26c8066816f094411684de8117022c01d80348163069c05840b386b20cd203cc00d10f1018e0c884b900f2072201cc0630071029e09481b1014d02be176828c814f0e7c265801880530eac01440a1801a21ca04dc3630135027e0078846813b0ebc04dc04b0669025e02589ca805f0534017408f894a08ea044ca1b1431020e2e981c880d70fe40354081875a033a03fc00f11f501e60a280ff015e017c1fb83cd078d01de05781d9011501ce11284e1089a0922035c14900d501be005800d104901ae0c884b908d60f2a025c00f00d60cec4a7800f1272249c00788bd053a064443b800d00de20b40f5848d0816121c2368805045a020c025406f801e22f40078877001a02fc23f406b801e018619c835900ab15444a64051817a0214262844b00fd012e23781c8805b131421d8072805303ec0014015867603e2009c303060a0e62001c00307560fcc1dc835700a1000e1d583f307720d5c1bd83d100aa000c1f4806b002a092c101400387e60d5c1bd83ab00aa0c1c001824b062a0b340e2400380260fcc1ab837b000601541d583b907a200541648081035600a4030400387e60d5c1bd83ab07720f4402a80810356004c00a802d0276093c02583f306ae0dec1d583b907a20154001406b87d20c041f3406784da0e9202ac3ab060e0d5c1d5805480c30ba41668315049d00a60de802880ab0c4417481c4802700641ab83f306fa09ec1d583b900260e9c1e881c505d20052009c35707e60df41d583b9010206ac1d4802d06020f9c0de8012805b012c1cf83fd005901461a183348027061c0c48012804b0014012404f82e225ea025c3ab06ae025a01ac3370069011e19c8550808b086410d80da800f003400387ee80870c8c18d824e80830adc1ea403d8012032201dc1f707fd00d61d385ee8063101c4a6402f84b203b411d402d83a6004a001c00301a100ae001816e8053000c0724027800604e2010c00304f10076001808e802b000c0b34013823e000e001801506720c9c18c82a30451000e010801506720d6419980f1045a0084001824d0266091400e8405092a08740098027014a0c92013c021002a0ce41ac85510df9007600a833900420d642a8873c802b000c00a8027003a039a012c085098a10ec037401d804e0084001824d003a1ac407f810b004a1e92013c01d0e9d0096022876903d606440cf401d8042000c1268045002a038c0708133080a035424e899d003a031c013822d004a03fc086875d03921d22013c045006e1d7200ec01d004e0084001824d02660114202849d01c60374014822f0d161a7c052820d00260944028868880530114202849d006e00f43e24027808a0084001824d0266101424e802700c200dc35f40278042000c1268003002a0814100820903fa031c354401d8042000c12686a70016) (q (ReplayFast.packedGroup 5 0xcf40ae826302e6004a005c001003a002400080528013000403580010012025c0248035003d0026004800101460122004c001128e00044a6804500fd001e004803280030034003802b0001001e0c580ad075e062c1f983bb00060a3c01481bd008600641e980268003000401f800f00de001c0278835121e222c469803d030203a407f808312f9001e037801b00a100060038095001a001c00b804f0016006c02580d5080a00044d384b3088a04f401d81150099006e0208006802f001c03b8113002e017c0078046800f003c4bd8007003601460ef8992808f20ec02389928037006c006404d92e625e44be896b09ba234a006c02b00a2015c02883ad009a00341ac8059001e148c4b54059801e0144026800d075a02cc445897f10220cdc4be897900e6234a028c051007e0032028c04d00a2013c005806480a301344bd4041822601d4020404d801e0134147805080af062c03d405180a220f444f804d00da1572028c04d00de01440c580eb00ae21a2028c06f009a062c2ae80eb01fe04a421c806900f10136028804d113901460288059132d00c6018803c80b301bc48e81b900b210e2028c997113a01bc41d881711ce018c4ca400d80a200340078972801b003c033828f00a2222c0338835048e0034143839b03c225fc0c580eb121e01741bc80a5058e1692006c05100ce091c445800d031601f44b5808100462042040c2470c16125424180b7043901f6445800d080a125410e807b045e2042033c051111a01f40338051009e260c04a8a1909660bd4409407d80a2019c02789830582286425684a1017220da033c97b00a3014403e800f112d0146033807d001e227c1478825048e062c07588690252014203ec00f00ce0a3c00680670316157407580ff025201a421c883d00f306e4414406d81fe01a2033c00f113a01b4026c00d03be0132031c7c10f7a11f4033846d09c2018c4c94077830a043a026c04d132501b64c7899700da227203ac185022203a2036c83b01762472034c009020e10944ce847b03c603ca005c00b001a208201dc07b030225f4489888f00ea20e201ac261010e02a401a83010075010e02180ae80270d541d3801280cf1094266847b08da052408289bd07f211e41e18101020604ac1c781b700cd019648882831305017e089804080af04a4097404d827e0134178405183720b1c2c4404d86aa0e9c0ee40418236010402f404b801e234a023c00b03bd00c60c0807a805f249c00ac01500a1007e04f801f009a24e4029801c803f014400f8011125200bc0ff892a805f014400f804d1246004449480d9124a21bc49682c102da07ba00fc04d0062) (ReplayFast.packedGroup 3 0x200ac007801d00020d84004801e8003003c00880010026249c48488831196001c405800b000a03ac1788129106204bc052896900060032003c007012a20c2003c9671212220c4658007020e269c011895f006e0844018401380022574008c0b50029001e46588830022202c0128007030204a4075802e8023220c49380c70252001a006c08500e21312005c181110600b40c580d680070a1c00180d68013054c19b805a80030024005800f00020182005c0010012002c0068011007201544a2828901120ce4010860912a50036000801f0012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14816 : (runProg 6 (evenMask 217) (s14816,get4 s14816 0) p14816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h73 h74 h89 h98 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have good : Claims4 f s14816 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R Z6797 u18 18),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,(R u96 Z1650 96),(R Z3260 u123 123),Z5540⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z7219 u74 74),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3530,Z5871⟩,⟨⟨Z995,(R (R (R Z7409 u18 18) u77 77) u123 123),Z995,Z995⟩,(R u112 Z2430 112),Z3880,(R Z6230 u74 74)⟩,⟨⟨Z1307,(R (R Z7685 u58 58) u123 123),Z1307,Z1307⟩,(R u118 (R Z2785 u114 114) 118),Z5101,Z6460⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z6905 u74 74),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z3322,Z5649⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z7288 u74 74) u123 123),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R (R Z2237 u75 75) u105 105),Z3665,Z6026⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R (R Z7487 u58 58) u77 77),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,(R u112 Z2480 112),Z4805,(R Z6292 u75 75)⟩,⟨(R u96 Z1440 96),Z2838,Z5147,(R Z6590 u58 58)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z7049 u74 74),(R Z299 u66 66),(R Z299 u66 66)⟩,(R (R Z1922 u69 69) u97 97),Z3397,Z5731⟩,⟨⟨Z737,(R (R (R Z7317 u18 18) u58 58) u75 75),Z737,Z737⟩,Z2312,Z3762,Z6098⟩,⟨⟨(R u118 Z1141 118),(R Z7538 u18 18),(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R u113 Z2617 113),Z4904,(R (R Z6342 u77 77) u123 123)⟩,⟨(R Z1516 u77 77),Z3006,Z5236,(R (R Z6643 u58 58) u105 105)⟩⟩,⟨⟨⟨Z379,(R (R (R Z7188 u18 18) u74 74) u77 77),Z379,Z379⟩,Z2019,Z3462,Z5828⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7373 u75 75),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u48 Z2360 48),Z3856,(R Z6144 u105 105)⟩,⟨⟨(R u32 Z1206 32),(R Z7602 u58 58),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u113 Z2720 113),Z5058,(R Z6398 u18 18)⟩,⟨(R u96 Z1561 96),(R (R Z3130 u53 53) u57 57),Z5304,(R Z6745 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6810,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u96 Z1655 96),(R u48 (R u32 Z3274 32) 48),Z5564⟩,⟨⟨Z590,(R Z7230 u74 74),Z590,Z590⟩,(R u34 Z2145 34),Z3615,Z5958⟩,⟨⟨Z1018,(R (R Z7416 u77 77) u105 105),Z1018,Z1018⟩,(R u112 Z2435 112),Z4751,(R (R Z6240 u18 18) u75 75)⟩,⟨⟨(R u89 Z1340 89),(R Z7792 u123 123),(R u89 Z1340 89),(R u89 Z1340 89)⟩,Z2796,Z5114,Z6478⟩⟩,⟨⟨⟨Z261,(R (R Z6939 u77 77) u105 105),Z261,Z261⟩,(R (R Z1815 u67 67) u97 97),Z3327,Z5687⟩,⟨⟨Z678,(R (R Z7295 u75 75) u77 77),Z678,Z678⟩,(R (R (R Z2241 u75 75) u105 105) u123 123),Z3672,(R Z6046 u18 18)⟩,⟨⟨Z1095,(R Z7497 u18 18),Z1095,Z1095⟩,(R u112 Z2484 112),Z4825,(R Z6302 u77 77)⟩,⟨(R u96 Z1450 96),(R u118 (R u116 Z2879 116) 118),Z5173,Z6600⟩⟩,⟨⟨⟨Z310,(R Z7091 u18 18),Z310,Z310⟩,(R Z1948 u54 54),Z3424,Z5742⟩,⟨⟨Z748,(R Z7324 u75 75),Z748,Z748⟩,Z2335,Z3821,(R Z6110 u77 77)⟩,⟨⟨Z1161,(R Z7545 u18 18),Z1161,Z1161⟩,(R u116 Z2672 116),Z4926,(R Z6350 u18 18)⟩,⟨(R u32 Z1523 32),(R (R Z3023 u51 51) u57 57),Z5261,(R Z6650 u105 105)⟩⟩,⟨⟨⟨Z471,(R (R (R Z7195 u74 74) u77 77) u105 105),Z471,Z471⟩,Z2027,Z3501,Z5833⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z7392 u58 58) u75 75),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R u112 Z2376 112),Z3862,(R Z6164 u123 123)⟩,⟨⟨(R u32 Z1219 32),(R Z7617 u105 105),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u118 Z2763 118),Z5065,Z6414⟩,⟨(R u32 Z1582 32),Z3156,Z5362,(R Z6751 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z153,(R Z6822 u105 105),Z153,Z153⟩,(R u34 Z1723 34),(R u112 (R u96 Z3300 96) 112),Z5576⟩,⟨⟨(R Z617 u74 74),(R Z7261 u74 74),(R Z617 u74 74),(R Z617 u74 74)⟩,(R (R (R Z2187 u74 74) u98 98) u105 105),Z3619,Z5978⟩,⟨⟨(R u116 Z1030 116),(R (R Z7431 u58 58) u77 77),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u112 Z2472 112),Z4763,(R Z6260 u75 75)⟩,⟨⟨Z1380,(R Z7816 u58 58),Z1380,Z1380⟩,(R (R Z2813 u51 51) u53 53),Z5132,(R Z6488 u123 123)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6964 u105 105),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u116 Z1854 116),Z3335,Z5701⟩,⟨⟨Z695,(R (R (R Z7304 u58 58) u75 75) u77 77),Z695,Z695⟩,(R u48 Z2261 48),Z3704,Z6066⟩,⟨⟨(R u118 Z1125 118),(R Z7504 u18 18),(R u118 Z1125 118),(R u118 Z1125 118)⟩,(R u113 Z2512 113),Z4858,(R Z6318 u77 77)⟩,⟨Z1466,Z2984,Z5186,Z6616⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z7175 u74 74) u75 75),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1977,Z3434,Z5746⟩,⟨⟨(R Z775 u75 75),(R Z7335 u75 75),(R Z775 u75 75),(R Z775 u75 75)⟩,(R Z2345 u77 77),Z3827,Z6118⟩,⟨⟨Z1187,(R (R Z7551 u18 18) u105 105),Z1187,Z1187⟩,(R u116 (R Z2677 u114 114) 116),Z5001,(R Z6368 u18 18)⟩,⟨(R u32 Z1535 32),(R u116 Z3092 116),Z5266,(R Z6696 u123 123)⟩⟩,⟨⟨⟨(R Z481 u9 9),(R (R Z7203 u18 18) u74 74),(R Z481 u9 9),(R Z481 u9 9)⟩,(R u48 Z2045 48),Z3510,Z5852⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z7397 u75 75) u123 123),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u112 Z2388 112),Z3869,(R (R Z6178 u18 18) u74 74)⟩,⟨⟨(R u96 Z1238 96),Z7659,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u118 Z2770 118),Z5070,(R Z6422 u105 105)⟩,⟨(R u96 Z1603 96),(R (R Z3184 u54 54) u58 58),Z5459,(R Z6760 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u3 3),(R Z6878 u58 58),(R Z163 u3 3),(R Z163 u3 3)⟩,(R u50 (R u34 Z1731 34) 50),Z3317,Z5585⟩,⟨⟨Z634,(R Z7268 u74 74),Z634,Z634⟩,Z2204,Z3645,(R Z6002 u105 105)⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z7464 u77 77),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,(R u112 Z2476 112),Z4775,(R Z6280 u75 75)⟩,⟨(R u32 Z1425 32),Z2834,Z5143,(R Z6574 u105 105)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z6980 u123 123),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3375,Z5712⟩,⟨⟨(R Z721 u77 77),(R (R Z7311 u18 18) u75 75),(R Z721 u77 77),(R Z721 u77 77)⟩,(R u112 Z2287 112),Z3756,Z6086⟩,⟨⟨(R u118 Z1134 118),(R (R Z7532 u18 18) u105 105),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R u116 (R u113 Z2604 113) 116),Z4896,(R Z6334 u77 77)⟩,⟨Z1486,(R Z2993 u114 114),Z5211,Z6628⟩⟩,⟨⟨⟨Z353,(R (R Z7184 u74 74) u75 75),Z353,Z353⟩,Z1993,Z3446,Z5823⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7362 u75 75),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u48 Z2350 48),Z3832,Z6136⟩,⟨⟨Z1196,(R (R Z7565 u18 18) u58 58),Z1196,Z1196⟩,(R u118 (R u113 Z2713 113) 118),Z5050,(R Z6388 u18 18)⟩,⟨(R u96 Z1556 96),Z3108,Z5288,(R Z6706 u58 58)⟩⟩,⟨⟨⟨Z519,(R (R Z7211 u18 18) u74 74),Z519,Z519⟩,(R u112 Z2067 112),Z3522,Z5864⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R Z7403 u18 18) u77 77),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,(R u48 Z2405 48),Z3874,(R Z6202 u74 74)⟩,⟨⟨(R u89 (R u73 Z1292 73) 89),(R Z7669 u105 105),(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,(R u118 Z2780 118),Z5083,(R Z6440 u58 58)⟩,⟨(R u32 Z1636 32),Z3222,Z5529,(R (R Z6776 u58 58) u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R Z6798 u18 18),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u96 Z1651 96),Z3261,Z5541⟩,⟨⟨Z565,(R (R Z7220 u74 74) u105 105),Z565,Z565⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3531,(R Z5895 u77 77)⟩,⟨⟨Z997,(R (R Z7410 u18 18) u77 77),Z997,Z997⟩,(R u112 Z2432 112),Z3881,(R (R Z6234 u75 75) u77 77)⟩,⟨⟨(R (R Z1330 u25 25) u58 58),(R Z7686 u58 58),(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,(R u118 (R Z2786 u114 114) 118),Z5106,Z6462⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z6908 u74 74),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3323,Z5658⟩,⟨⟨Z671,(R Z7289 u74 74),Z671,Z671⟩,(R (R (R Z2238 u75 75) u105 105) u123 123),Z3666,Z6030⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z7492 u18 18),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,(R u112 Z2481 112),Z4812,(R (R Z6294 u18 18) u77 77)⟩,⟨(R u96 Z1444 96),(R Z2865 u52 52),Z5159,(R Z6592 u58 58)⟩⟩,⟨⟨⟨Z300,(R (R Z7050 u58 58) u74 74),Z300,Z300⟩,(R (R Z1923 u69 69) u97 97),Z3399,Z5733⟩,⟨⟨Z738,(R (R (R Z7318 u18 18) u75 75) u123 123),Z738,Z738⟩,Z2313,Z3763,(R Z6102 u74 74)⟩,⟨⟨Z1142,(R (R Z7539 u18 18) u105 105),Z1142,Z1142⟩,(R u116 Z2659 116),Z4910,(R (R Z6344 u77 77) u123 123)⟩,⟨(R u32 Z1520 32),Z3009,Z5242,(R (R Z6644 u58 58) u105 105)⟩⟩,⟨⟨⟨Z380,(R (R Z7189 u74 74) u77 77),Z380,Z380⟩,Z2022,Z3464,Z5829⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7375 u75 75) u123 123),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u48 Z2362 48),Z3859,Z6154⟩,⟨⟨(R u32 Z1212 32),(R Z7603 u123 123),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u113 Z2724 113),Z5060,(R Z6400 u18 18)⟩,⟨(R u32 Z1575 32),(R (R Z3131 u53 53) u57 57),Z5305,(R (R Z6748 u74 74) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z6811 u105 105),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,(R u96 Z1656 96),(R u48 (R u32 Z3280 32) 48),Z5565⟩,⟨⟨Z591,(R (R Z7231 u74 74) u105 105),Z591,Z591⟩,(R Z2159 u58 58),Z3616,(R Z5962 u74 74)⟩,⟨⟨(R u116 Z1019 116),(R Z7425 u77 77),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u48 Z2456 48),Z4754,(R Z6244 u75 75)⟩,⟨⟨(R u89 Z1342 89),(R (R Z7794 u58 58) u123 123),(R u89 Z1342 89),(R u89 Z1342 89)⟩,Z2797,Z5116,Z6480⟩⟩,⟨⟨⟨Z262,(R (R Z6943 u58 58) u77 77),Z262,Z262⟩,(R (R Z1817 u67 67) u97 97),Z3328,Z5692⟩,⟨⟨Z679,(R (R Z7298 u75 75) u77 77),Z679,Z679⟩,(R u48 Z2254 48),Z3699,(R Z6048 u18 18)⟩,⟨⟨Z1103,(R (R Z7498 u18 18) u58 58),Z1103,Z1103⟩,(R u112 Z2485 112),Z4833,(R Z6304 u77 77)⟩,⟨(R u96 Z1452 96),(R u113 Z2924 113),Z5183,(R Z6602 u105 105)⟩⟩,⟨⟨⟨Z320,(R (R Z7092 u18 18) u58 58),Z320,Z320⟩,(R u118 Z1953 118),Z3427,Z5743⟩,⟨⟨Z749,(R (R Z7325 u75 75) u105 105),Z749,Z749⟩,(R Z2342 u105 105),Z3823,(R Z6112 u77 77)⟩,⟨⟨Z1164,(R (R Z7548 u18 18) u105 105),Z1164,Z1164⟩,(R u116 Z2674 116),Z4931,(R Z6352 u18 18)⟩,⟨(R u32 Z1531 32),(R (R Z3025 u51 51) u57 57),Z5263,(R Z6652 u105 105)⟩⟩,⟨⟨⟨Z472,(R (R Z7198 u74 74) u77 77),Z472,Z472⟩,Z2028,Z3503,Z5837⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z7393 u75 75) u123 123),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R u112 Z2378 112),Z3863,Z6168⟩,⟨⟨(R u32 Z1221 32),(R Z7653 u105 105),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u118 Z2764 118),Z5066,Z6416⟩,⟨(R u96 Z1599 96),Z3157,Z5368,(R Z6752 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6826 u58 58),Z158,Z158⟩,(R u50 (R u34 Z1726 34) 50),(R u112 (R u96 Z3306 96) 112),Z5579⟩,⟨⟨Z621,(R (R Z7262 u58 58) u74 74),Z621,Z621⟩,(R (R Z2188 u74 74) u98 98),Z3620,Z5982⟩,⟨⟨(R u116 Z1031 116),(R (R Z7432 u77 77) u123 123),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u112 Z2473 112),Z4767,(R Z6262 u75 75)⟩,⟨⟨(R (R Z1411 u75 75) u123 123),(R (R Z7827 u58 58) u105 105),(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,Z2820,Z5137,Z6492⟩⟩,⟨⟨⟨(R Z272 u5 5),Z6974,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1866 u98 98),Z3337,Z5704⟩,⟨⟨Z697,(R (R (R Z7305 u75 75) u77 77) u123 123),Z697,Z697⟩,(R u112 Z2273 112),Z3706,Z6070⟩,⟨⟨Z1127,(R (R Z7505 u18 18) u105 105),Z1127,Z1127⟩,(R u113 Z2515 113),Z4863,(R Z6320 u77 77)⟩,⟨Z1475,Z2985,Z5189,(R Z6618 u58 58)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z7176 u74 74) u75 75),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1980,Z3437,Z5748⟩,⟨⟨Z777,(R (R Z7336 u75 75) u105 105),Z777,Z777⟩,(R (R Z2346 u77 77) u105 105),Z3829,Z6122⟩,⟨⟨Z1190,(R (R Z7561 u18 18) u58 58),Z1190,Z1190⟩,(R u116 (R Z2678 u114 114) 116),Z5007,(R Z6370 u18 18)⟩,⟨(R u96 Z1546 96),(R u116 Z3093 116),Z5267,Z6700⟩⟩,⟨⟨⟨(R Z483 u9 9),(R (R Z7206 u18 18) u74 74),(R Z483 u9 9),(R Z483 u9 9)⟩,(R u48 Z2047 48),Z3512,Z5855⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z7398 u18 18) u77 77),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u112 Z2389 112),Z3871,(R (R Z6180 u18 18) u74 74)⟩,⟨⟨(R u89 (R u73 Z1283 73) 89),(R Z7660 u105 105),(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,(R u118 Z2774 118),Z5071,(R Z6424 u105 105)⟩,⟨(R u96 Z1604 96),(R u118 Z3189 118),Z5499,(R (R Z6761 u58 58) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R Z165 u3 3),(R Z6882 u58 58),(R Z165 u3 3),(R Z165 u3 3)⟩,(R u50 (R u34 Z1732 34) 50),Z3319,Z5586⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R (R Z7269 u58 58) u74 74),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,Z2205,Z3649,Z6014⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R Z7465 u58 58) u77 77),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,(R u112 Z2477 112),Z4778,(R (R Z6284 u58 58) u75 75)⟩,⟨(R u32 Z1430 32),Z2835,Z5144,(R Z6576 u105 105)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z7019 u58 58) u105 105),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3385,Z5720⟩,⟨⟨(R Z723 u74 74),(R (R Z7312 u18 18) u75 75),(R Z723 u74 74),(R Z723 u74 74)⟩,Z2295,Z3759,Z6088⟩,⟨⟨(R u118 Z1137 118),(R Z7535 u18 18),(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R u116 (R u113 Z2605 113) 116),Z4897,(R Z6336 u77 77)⟩,⟨(R u89 Z1503 89),(R Z2994 u114 114),Z5213,(R Z6640 u105 105)⟩⟩,⟨⟨⟨Z354,(R (R (R Z7185 u58 58) u74 74) u75 75),Z354,Z354⟩,Z1996,Z3452,Z5824⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7366 u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2351 48),Z3852,Z6138⟩,⟨⟨Z1198,Z7569,Z1198,Z1198⟩,(R u118 (R u113 Z2714 113) 118),Z5053,(R (R Z6392 u18 18) u58 58)⟩,⟨(R u96 Z1557 96),Z3109,Z5291,(R Z6708 u58 58)⟩⟩,⟨⟨⟨Z522,(R (R (R Z7212 u18 18) u58 58) u74 74),Z522,Z522⟩,(R u112 Z2070 112),Z3524,Z5865⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R (R (R Z7404 u18 18) u77 77) u105 105),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,(R u48 Z2410 48),Z3875,(R Z6220 u74 74)⟩,⟨⟨(R u89 Z1293 89),(R (R Z7670 u58 58) u105 105),(R u89 Z1293 89),(R u89 Z1293 89)⟩,(R u118 (R Z2781 u114 114) 118),Z5091,(R Z6444 u123 123)⟩,⟨(R u32 Z1642 32),Z3235,Z5534,(R Z6781 u77 77)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6799 u18 18) u105 105),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u96 Z1653 96),(R Z3262 u123 123),Z5560⟩,⟨⟨Z567,(R (R Z7224 u58 58) u74 74),Z567,Z567⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3564,(R Z5943 u58 58)⟩,⟨⟨(R (R Z1011 u18 18) u52 52),(R Z7414 u77 77),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,(R u112 Z2433 112),Z4745,(R (R Z6236 u75 75) u77 77)⟩,⟨⟨(R u89 Z1335 89),Z7772,(R u89 Z1335 89),(R u89 Z1335 89)⟩,Z2787,Z5107,Z6464⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z6910 u74 74) u105 105),(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3325,Z5671⟩,⟨⟨Z676,(R (R (R Z7293 u18 18) u75 75) u77 77),Z676,Z676⟩,(R (R (R Z2239 u75 75) u105 105) u123 123),Z3668,(R Z6034 u74 74)⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R Z7493 u18 18),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,(R u112 Z2482 112),Z4817,(R Z6298 u77 77)⟩,⟨(R u96 Z1445 96),(R (R Z2866 u52 52) u54 54),Z5160,(R Z6594 u123 123)⟩⟩,⟨⟨⟨Z308,(R (R Z7065 u58 58) u75 75),Z308,Z308⟩,Z1924,Z3412,Z5738⟩,⟨⟨Z739,(R (R Z7319 u18 18) u75 75),Z739,Z739⟩,Z2314,Z3764,(R Z6106 u75 75)⟩,⟨⟨Z1148,(R Z7542 u18 18),Z1148,Z1148⟩,(R u116 Z2664 116),Z4912,(R Z6346 u77 77)⟩,⟨(R u32 Z1521 32),Z3018,Z5252,(R (R Z6646 u105 105) u123 123)⟩⟩,⟨⟨⟨Z404,(R (R Z7190 u74 74) u77 77),Z404,Z404⟩,Z2024,Z3465,Z5830⟩,⟨⟨Z920,(R Z7376 u75 75),Z920,Z920⟩,(R u48 Z2364 48),Z3860,Z6156⟩,⟨⟨(R u32 Z1215 32),(R (R Z7615 u58 58) u105 105),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u113 Z2725 113),Z5062,Z6402⟩,⟨(R u32 Z1576 32),Z3152,Z5306,(R (R Z6749 u74 74) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z6820,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,(R u96 Z1657 96),(R u48 (R u32 Z3283 32) 48),Z5573⟩,⟨⟨(R (R Z612 u74 74) u75 75),(R (R Z7235 u58 58) u74 74),(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,(R (R (R Z2184 u74 74) u98 98) u105 105),Z3617,(R Z5966 u75 75)⟩,⟨⟨(R u116 Z1025 116),(R Z7426 u77 77),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u48 Z2462 48),Z4757,(R Z6248 u75 75)⟩,⟨⟨(R Z1359 u74 74),(R Z7796 u123 123),(R Z1359 u74 74),(R Z1359 u74 74)⟩,Z2807,Z5122,(R Z6482 u58 58)⟩⟩,⟨⟨⟨Z263,(R (R Z6952 u18 18) u105 105),Z263,Z263⟩,Z1818,Z3331,Z5693⟩,⟨⟨Z680,(R (R Z7299 u75 75) u77 77),Z680,Z680⟩,(R u48 Z2255 48),Z3701,Z6050⟩,⟨⟨(R Z1119 u54 54),(R Z7500 u18 18),(R Z1119 u54 54),(R Z1119 u54 54)⟩,(R u112 Z2487 112),Z4854,(R Z6314 u77 77)⟩,⟨(R u96 Z1458 96),(R u113 (R u89 Z2928 89) 113),Z5184,(R Z6604 u105 105)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R (R Z7173 u74 74) u75 75) u77 77),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u118 Z1960 118),Z3428,Z5744⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R (R Z7329 u58 58) u75 75),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,(R (R Z2343 u77 77) u105 105),Z3824,(R Z6114 u18 18)⟩,⟨⟨Z1167,(R (R (R Z7549 u18 18) u58 58) u105 105),Z1167,Z1167⟩,(R u116 (R Z2675 u114 114) 116),Z4932,(R Z6356 u18 18)⟩,⟨(R u32 Z1533 32),Z3052,Z5264,(R Z6690 u58 58)⟩⟩,⟨⟨⟨Z475,(R (R (R Z7199 u58 58) u74 74) u77 77),Z475,Z475⟩,(R u48 Z2038 48),Z3505,Z5838⟩,⟨⟨Z936,(R (R (R Z7395 u58 58) u75 75) u123 123),Z936,Z936⟩,(R u112 Z2385 112),Z3866,(R (R Z6170 u74 74) u75 75)⟩,⟨⟨(R u96 Z1229 96),(R Z7657 u58 58),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u118 Z2768 118),Z5068,Z6418⟩,⟨(R u96 Z1600 96),(R (R Z3179 u54 54) u58 58),Z5422,(R Z6756 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z159,Z6859,Z159,Z159⟩,(R u50 (R u34 Z1728 34) 50),(R u112 (R u96 Z3309 96) 112),Z5580⟩,⟨⟨Z622,(R (R Z7263 u74 74) u123 123),Z622,Z622⟩,Z2189,Z3641,Z5994⟩,⟨⟨Z1036,(R Z7457 u77 77),Z1036,Z1036⟩,(R u112 Z2474 112),Z4769,(R (R Z6266 u75 75) u105 105)⟩,⟨⟨(R u32 Z1414 32),(R (R (R Z7830 u58 58) u105 105) u123 123),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2829,Z5139,Z6570⟩⟩,⟨⟨⟨Z289,(R Z6975 u105 105),Z289,Z289⟩,Z1871,Z3339,Z5706⟩,⟨⟨(R (R Z718 u74 74) u77 77),(R (R Z7306 u75 75) u77 77),(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,(R u112 Z2280 112),Z3708,(R Z6074 u105 105)⟩,⟨⟨(R u118 Z1128 118),(R Z7508 u18 18),(R u118 Z1128 118),(R u118 Z1128 118)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z4868,(R (R Z6322 u77 77) u105 105)⟩,⟨Z1476,Z2988,Z5192,(R Z6624 u123 123)⟩⟩,⟨⟨⟨(R Z350 u69 69),(R (R Z7179 u74 74) u75 75),(R Z350 u69 69),(R Z350 u69 69)⟩,Z1989,Z3439,Z5807⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7340 u58 58) u75 75),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R (R Z2347 u77 77) u105 105),Z3830,Z6124⟩,⟨⟨Z1193,(R (R Z7562 u18 18) u123 123),Z1193,Z1193⟩,(R u118 (R u113 Z2708 113) 118),Z5024,(R Z6372 u18 18)⟩,⟨(R u96 Z1547 96),(R Z3101 u123 123),Z5277,(R (R Z6702 u58 58) u123 123)⟩⟩,⟨⟨⟨(R Z484 u9 9),(R (R Z7207 u18 18) u74 74),(R Z484 u9 9),(R Z484 u9 9)⟩,(R u48 Z2050 48),Z3519,Z5856⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z7399 u18 18) u77 77),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u112 Z2390 112),Z3872,(R Z6182 u74 74)⟩,⟨⟨(R u89 (R u73 Z1286 73) 89),(R Z7664 u58 58),(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,(R u118 Z2775 118),Z5072,Z6434⟩,⟨(R u96 Z1605 96),Z3207,Z5502,(R Z6763 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z6901 u74 74) u75 75),Z187,Z187⟩,(R u34 (R Z1734 u33 33) 34),Z3320,Z5603⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R (R Z7275 u58 58) u74 74) u105 105),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,Z2209,Z3651,Z6016⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z7471 u58 58) u77 77) u105 105),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,(R u112 Z2478 112),Z4779,(R (R Z6286 u75 75) u123 123)⟩,⟨(R u32 Z1431 32),Z2836,Z5145,Z6586⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z7021 u105 105),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1899,Z3390,Z5727⟩,⟨⟨Z735,(R (R (R Z7313 u18 18) u75 75) u105 105),Z735,Z735⟩,Z2305,Z3760,(R Z6092 u58 58)⟩,⟨⟨(R u118 Z1139 118),(R (R Z7536 u18 18) u58 58),(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R u113 Z2613 113),Z4900,(R (R Z6338 u58 58) u77 77)⟩,⟨(R u89 Z1505 89),(R Z2997 u114 114),Z5217,(R (R Z6641 u58 58) u105 105)⟩⟩,⟨⟨⟨Z366,(R (R (R Z7186 u74 74) u75 75) u123 123),Z366,Z366⟩,Z2015,Z3455,Z5826⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7367 u58 58) u75 75),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u48 Z2352 48),Z3854,Z6140⟩,⟨⟨Z1199,(R Z7571 u105 105),Z1199,Z1199⟩,(R u113 Z2718 113),Z5056,(R (R Z6394 u18 18) u123 123)⟩,⟨(R u96 Z1558 96),Z3115,Z5298,(R Z6712 u123 123)⟩⟩,⟨⟨⟨(R (R Z533 u3 3) u9 9),(R (R Z7214 u18 18) u74 74),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,(R (R Z2104 u33 33) u57 57),Z3525,Z5868⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R (R Z7407 u18 18) u77 77),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,(R u48 Z2411 48),Z3877,(R (R Z6222 u58 58) u74 74)⟩,⟨⟨(R u89 (R u73 Z1299 73) 89),(R (R Z7671 u105 105) u123 123),(R u89 (R u73 Z1299 73) 89),(R u89 (R u73 Z1299 73) 89)⟩,(R u118 (R Z2782 u114 114) 118),Z5097,Z6448⟩,⟨(R u96 Z1646 96),Z3253,Z5537,(R (R Z6790 u58 58) u77 77)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z6802 u18 18),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,(R u96 Z1654 96),Z3264,Z5561⟩,⟨⟨Z588,(R Z7229 u74 74),Z588,Z588⟩,Z2136,Z3613,Z5954⟩,⟨⟨(R (R Z1015 u18 18) u52 52),(R Z7415 u77 77),(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,(R u112 Z2434 112),Z4746,(R (R Z6238 u18 18) u75 75)⟩,⟨⟨(R u89 Z1337 89),Z7775,(R u89 Z1337 89),(R u89 Z1337 89)⟩,Z2795,Z5111,(R Z6468 u105 105)⟩⟩,⟨⟨⟨Z247,(R (R Z6932 u18 18) u77 77),Z247,Z247⟩,(R (R Z1814 u67 67) u97 97),Z3326,Z5679⟩,⟨⟨Z677,(R (R Z7294 u75 75) u77 77),Z677,Z677⟩,(R (R Z2240 u75 75) u123 123),Z3670,(R Z6042 u77 77)⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R (R Z7494 u18 18) u105 105),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,(R u112 Z2483 112),Z4818,(R Z6300 u77 77)⟩,⟨(R u96 Z1446 96),(R u118 (R u116 Z2867 116) 118),Z5166,(R Z6596 u123 123)⟩⟩,⟨⟨⟨Z309,(R (R Z7088 u18 18) u105 105),Z309,Z309⟩,(R u34 Z1931 34),Z3417,Z5741⟩,⟨⟨Z740,(R Z7323 u75 75),Z740,Z740⟩,Z2315,Z3820,(R Z6108 u75 75)⟩,⟨⟨Z1160,(R (R Z7543 u18 18) u58 58),Z1160,Z1160⟩,(R u116 Z2671 116),Z4916,(R Z6348 u77 77)⟩,⟨(R u32 Z1522 32),(R (R Z3021 u51 51) u57 57),Z5259,(R (R Z6648 u105 105) u123 123)⟩⟩,⟨⟨⟨Z470,(R (R Z7194 u74 74) u77 77),Z470,Z470⟩,Z2025,Z3500,Z5831⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z7380 u58 58) u75 75) u105 105),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R u112 Z2375 112),Z3861,(R Z6158 u58 58)⟩,⟨⟨(R u32 Z1216 32),(R (R Z7616 u105 105) u123 123),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u113 Z2726 113),Z5064,Z6404⟩,⟨(R u32 Z1578 32),Z3153,Z5309,(R (R Z6750 u18 18) u74 74)⟩⟩⟩,⟨⟨⟨⟨Z141,Z6821,Z141,Z141⟩,(R u96 Z1658 96),(R u48 (R u32 Z3284 32) 48),Z5574⟩,⟨⟨(R (R Z614 u74 74) u75 75),(R (R Z7236 u74 74) u123 123),(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,(R (R (R Z2186 u74 74) u98 98) u105 105),Z3618,(R Z5970 u77 77)⟩,⟨⟨Z1029,(R (R Z7427 u77 77) u105 105),Z1029,Z1029⟩,(R u48 Z2471 48),Z4760,(R Z6258 u75 75)⟩,⟨⟨Z1360,(R (R Z7800 u58 58) u105 105),Z1360,Z1360⟩,(R (R Z2809 u51 51) u53 53),Z5129,(R Z6484 u58 58)⟩⟩,⟨⟨⟨Z267,(R (R Z6956 u18 18) u58 58),Z267,Z267⟩,(R u34 Z1822 34),Z3333,Z5694⟩,⟨⟨Z694,(R (R Z7303 u75 75) u77 77),Z694,Z694⟩,(R u48 Z2260 48),Z3703,Z6054⟩,⟨⟨(R (R Z1121 u18 18) u54 54),(R Z7503 u18 18),(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,(R u113 Z2511 113),Z4857,(R Z6316 u77 77)⟩,⟨Z1463,(R u113 (R u89 Z2937 89) 113),Z5185,Z6614⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R (R Z7174 u18 18) u74 74) u75 75),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R Z1972 u98 98),Z3433,Z5745⟩,⟨⟨(R Z774 u77 77),(R Z7334 u75 75),(R Z774 u77 77),(R Z774 u77 77)⟩,(R (R Z2344 u77 77) u105 105),Z3825,(R Z6116 u18 18)⟩,⟨⟨Z1186,(R (R (R Z7550 u18 18) u105 105) u123 123),Z1186,Z1186⟩,(R u116 (R Z2676 u114 114) 116),Z4971,(R Z6366 u18 18)⟩,⟨(R u32 Z1534 32),(R (R Z3078 u52 52) u58 58),Z5265,(R Z6692 u58 58)⟩⟩,⟨⟨⟨(R Z480 u9 9),(R (R Z7202 u18 18) u74 74),(R Z480 u9 9),(R Z480 u9 9)⟩,(R u48 Z2044 48),Z3506,Z5842⟩,⟨⟨Z941,(R (R Z7396 u58 58) u75 75),Z941,Z941⟩,(R u112 Z2386 112),Z3868,(R (R Z6174 u74 74) u77 77)⟩,⟨⟨(R u96 Z1232 96),(R Z7658 u123 123),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u118 Z2769 118),Z5069,Z6420⟩,⟨(R u96 Z1602 96),(R (R Z3180 u54 54) u58 58),Z5453,(R (R Z6757 u74 74) u105 105)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z6866 u58 58) u105 105),Z161,Z161⟩,(R u50 (R u34 Z1729 34) 50),(R u112 (R u96 Z3310 96) 112),Z5583⟩,⟨⟨Z628,(R (R Z7265 u74 74) u105 105),Z628,Z628⟩,Z2203,Z3644,Z5998⟩,⟨⟨Z1042,(R (R Z7458 u58 58) u77 77),Z1042,Z1042⟩,(R u112 Z2475 112),Z4773,(R (R Z6268 u75 75) u105 105)⟩,⟨⟨(R u32 Z1419 32),(R (R Z7831 u58 58) u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2832,Z5141,Z6572⟩⟩,⟨⟨⟨Z293,(R Z6979 u58 58),Z293,Z293⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3351,Z5707⟩,⟨⟨(R (R Z720 u74 74) u77 77),(R (R Z7308 u18 18) u75 75),(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,(R u112 Z2285 112),Z3715,(R Z6076 u105 105)⟩,⟨⟨(R u118 Z1131 118),(R Z7531 u18 18),(R u118 Z1131 118),(R u118 Z1131 118)⟩,(R u116 (R u113 Z2602 113) 116),Z4884,(R (R Z6324 u77 77) u105 105)⟩,⟨Z1481,Z2991,Z5203,Z6626⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z7180 u74 74) u75 75),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1990,Z3445,Z5810⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7341 u75 75) u123 123),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2349 48),Z3831,Z6134⟩,⟨⟨Z1195,(R Z7563 u18 18),Z1195,Z1195⟩,(R u118 (R u113 Z2712 113) 118),Z5030,(R (R Z6374 u18 18) u105 105)⟩,⟨(R u96 Z1548 96),Z3105,Z5280,(R (R Z6704 u58 58) u123 123)⟩⟩,⟨⟨⟨Z518,(R (R (R Z7208 u18 18) u74 74) u105 105),Z518,Z518⟩,(R u112 Z2058 112),Z3521,Z5859⟩,⟨⟨Z980,(R (R Z7402 u18 18) u77 77),Z980,Z980⟩,(R u48 Z2404 48),Z3873,(R Z6198 u74 74)⟩,⟨⟨(R u89 (R u73 Z1290 73) 89),Z7666,(R u89 (R u73 Z1290 73) 89),(R u89 (R u73 Z1290 73) 89)⟩,(R u118 Z2776 118),Z5077,Z6436⟩,⟨(R u96 Z1607 96),Z3211,Z5526,(R (R Z6764 u75 75) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z6902 u74 74) u77 77),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1765,Z3321,Z5646⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z7277 u74 74) u105 105),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,(R (R Z2236 u105 105) u123 123),Z3663,(R Z6022 u123 123)⟩,⟨⟨Z1070,(R (R (R Z7486 u58 58) u77 77) u123 123),Z1070,Z1070⟩,(R u112 Z2479 112),Z4799,(R (R Z6288 u75 75) u123 123)⟩,⟨(R u32 Z1432 32),Z2837,Z5146,Z6588⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z7037 u74 74) u75 75),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R Z1920 u69 69) u97 97),Z3395,Z5730⟩,⟨⟨Z736,(R (R Z7316 u18 18) u75 75),Z736,Z736⟩,Z2311,Z3761,(R Z6094 u123 123)⟩,⟨⟨(R u118 Z1140 118),(R (R Z7537 u18 18) u123 123),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R u113 Z2614 113),Z4903,(R (R Z6340 u58 58) u77 77)⟩,⟨(R u89 Z1510 89),Z3005,Z5227,(R (R Z6642 u58 58) u105 105)⟩⟩,⟨⟨⟨Z377,(R (R Z7187 u74 74) u75 75),Z377,Z377⟩,Z2016,Z3456,Z5827⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7369 u75 75),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u48 Z2359 48),Z3855,(R Z6142 u105 105)⟩,⟨⟨(R u32 Z1203 32),(R Z7598 u105 105),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u113 Z2719 113),Z5057,(R (R Z6396 u18 18) u123 123)⟩,⟨(R u96 Z1559 96),Z3121,Z5303,(R Z6715 u75 75)⟩⟩,⟨⟨⟨(R (R Z534 u3 3) u9 9),(R Z7218 u74 74),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,(R (R Z2105 u9 9) u33 33),Z3528,Z5870⟩,⟨⟨Z989,(R (R (R Z7408 u18 18) u58 58) u77 77),Z989,Z989⟩,(R u112 Z2428 112),Z3878,(R (R Z6224 u58 58) u74 74)⟩,⟨⟨(R u89 (R Z1302 u81 81) 89),(R Z7672 u105 105),(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,(R u118 (R Z2783 u114 114) 118),Z5100,Z6458⟩,⟨(R u96 Z1647 96),(R Z3258 u123 123),Z5538,(R Z6792 u77 77)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14816 ok14816)
