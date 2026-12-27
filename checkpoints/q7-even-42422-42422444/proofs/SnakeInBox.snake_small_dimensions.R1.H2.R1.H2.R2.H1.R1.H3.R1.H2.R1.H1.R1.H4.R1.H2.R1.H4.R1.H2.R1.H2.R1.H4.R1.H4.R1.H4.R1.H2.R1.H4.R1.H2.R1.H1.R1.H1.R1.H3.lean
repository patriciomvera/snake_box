import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s27440 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9371864818334892130348) (lf 1138821) (lf 1138821)) (node (lf 128655344124042) (lf 1157560360137310318) (lf 128655344124042) (lf 128655344124042)) (node (lf 131406606491791) (lf 7231871359099246788634) (lf 131406606491791) (lf 131406606491791)) (lf 1684415537855774774)) (node (node (lf 7526974222789667537028) (lf 8043744288718243676218) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1098981675520925860) (lf 1062927584632930318) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 122609976631495) (lf 8707745999584586399782) (lf 122609976631495) (lf 122609976631495)) (lf 140204310257855)) (node (node (lf 118209782210711) (lf 1157507577001721868) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325179) (lf 945840589646282772) (lf 17114325179) (lf 17114325179)) (node (lf 14967070935) (lf 9076743947946906239044) (lf 14967070935) (lf 14967070935)) (lf 3342663)) (node (node (lf 7010483411371519295630) (lf 1157559254988521498) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 114912455598217) (lf 1108016358136594452) (lf 114912455598217) (lf 114912455598217)) (lf 1080994218401956012) (lf 963886881576763476))) (node (node (node (lf 84122371432581) (lf 7896134300734210031662) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739076749) (lf 738665109035188232) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448521) (lf 7231871364596804927524) (lf 14027448521) (lf 14027448521)) (lf 16712130777)) (node (node (lf 96217938911371) (lf 9298140910026889052236) (lf 96217938911371) (lf 96217938911371)) (node (lf 1107986675685179542) (lf 9002749776382260445198) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8120901719) (lf 9224434977634488516646) (lf 8120901719) (lf 8120901719)) (lf 3416479)) (node (node (lf 972878685320454294) (lf 1157509776159227918) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 2105535) (lf 882796790993436692) (lf 2105535) (lf 2105535)) (node (lf 1827025) (lf 8781596046065551425610) (lf 1827025) (lf 1827025)) (lf 3539297)) (node (node (lf 99517413531813) (lf 1157540564095877158) (lf 99517413531813) (lf 99517413531813)) (node (lf 120410282221707) (lf 9076536757075279380502) (lf 120410282221707) (lf 120410282221707)) (lf 140203773255855) (lf 9371720692151699734552))) (node (node (node (lf 10403029131) (lf 9298086853637220974644) (lf 10403029131) (lf 10403029131)) (node (lf 131404458746023) (lf 8707745983091911983112) (lf 131404458746023) (lf 131404458746023)) (node (lf 981902380739748034) (lf 7748515306650433257508) (lf 981902380739748034) (lf 981902380739748034)) (lf 139105067229403)) (node (node (lf 82209907429036952849055752) (lf 9372026966613175435342) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1531963) (lf 9002893891570336563214) (lf 1531963) (lf 1531963)) (node (lf 52232909905995) (lf 1126008766681628722) (lf 52232909905995) (lf 52232909905995)) (lf 3490073)) (node (node (lf 120407194820747) (lf 141298384551956) (lf 120407194820747) (lf 120407194820747)) (node (lf 117111747322053) (lf 137447141163028) (lf 117111747322053) (lf 117111747322053)) (lf 958501) (lf 3424633)) (node (node (lf 1384489) (lf 141303753916466) (lf 1384489) (lf 1384489)) (node (lf 114912724082829) (lf 1098960780235522070) (lf 114912724082829) (lf 114912724082829)) (lf 9445818464107209818288) (lf 9371783744745506291740))) (node (node (node (lf 95117487743115) (lf 9371900852629469298742) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879653521) (lf 9224119711366920847372) (lf 11879653521) (lf 11879653521)) (node (lf 134154714497220) (lf 8781596025174830497828) (lf 134154714497220) (lf 134154714497220)) (lf 114852675792889672658288700)) (node (node (lf 679963) (lf 9372081028500401651824) (lf 679963) (lf 679963)) (node (lf 12685107357) (lf 747680004065902612) (lf 12685107357) (lf 12685107357)) (node (lf 1126021967331868874) (lf 1099009158747635762) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3506473)) (node (node (lf 1302559) (lf 1157536164975558678) (lf 1302559) (lf 1302559)) (node (lf 113263121064130) (lf 945866977925742612) (lf 113263121064130) (lf 113263121064130)) (lf 16040943819) (lf 3539327)) (node (node (lf 12416524425) (lf 1157562556476244038) (lf 12416524425) (lf 12416524425)) (node (lf 61028197523471) (lf 8707809041183276679190) (lf 61028197523471) (lf 61028197523471)) (lf 136905641320661) (lf 9372026940224896368670)))) (node (node (node (node (lf 9463472261) (lf 9371900847131911159852) (lf 9463472261) (lf 9463472261)) (node (lf 11879686309) (lf 1157562559697469558) (lf 11879686309) (lf 11879686309)) (node (lf 8781650092566125297806) (lf 882790193923768346) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 135805995245751)) (node (node (lf 7527046286980976582788) (lf 9371927876426256826426) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 65424633258007) (lf 5682272792713718054926) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211661586583) (lf 7748524314949199642662) (lf 118211661586583) (lf 118211661586583)) (lf 9445881521099197104318)) (node (node (lf 117659959230615) (lf 882794047046451212) (lf 117659959230615) (lf 117659959230615)) (node (lf 12819226783) (lf 747687700647411732) (lf 12819226783) (lf 12819226783)) (node (lf 14967038159) (lf 9076861041537218084932) (lf 14967038159) (lf 14967038159)) (lf 3293515)) (node (node (lf 8191210140627843072142) (lf 1157533966891794468) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14027399305) (lf 1126035154961088532) (lf 14027399305) (lf 14027399305)) (lf 69826572574799) (lf 1144052856904466556))) (node (node (node (lf 110511187370117) (lf 9371873826633658515502) (lf 110511187370117) (lf 110511187370117)) (node (lf 61026049777679) (lf 7748380183268449107976) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948557) (lf 8781397866791225835556) (lf 16174948557) (lf 16174948557)) (lf 9445854497302812229816)) (node (node (lf 927828394321764490) (lf 9298276018015710412876) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8120639529) (lf 891790796242960398) (lf 8120639529) (lf 8120639529)) (node (lf 14564384981) (lf 945863679390810162) (lf 14564384981) (lf 14564384981)) (lf 3383707)) (node (node (lf 32437673631771) (lf 141296774037518) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515697) (lf 1062940778772611092) (lf 1515697) (lf 1515697)) (node (lf 2105561) (lf 9076897073632771997770) (lf 2105561) (lf 2105561)) (lf 3285391)) (node (node (lf 98967590600869) (lf 1157560355305472038) (lf 98967590600869) (lf 98967590600869)) (node (lf 8634058123378647646346) (lf 7305658333195195957270) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1144046262788145326) (lf 9371864807339775852568))) (node (node (node (lf 1171595) (lf 9372080995515052818484) (lf 1171595) (lf 1171595)) (node (lf 3288702993) (lf 882782497342128140) (lf 3288702993) (lf 3288702993)) (node (lf 64327135158341) (lf 7453376408669798318116) (lf 64327135158341) (lf 64327135158341)) (lf 140204578660539)) (node (node (lf 7674566190327676371080) (lf 9372062998708729348180) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16845873339) (lf 7748542316153569624078) (lf 16845873339) (lf 16845873339)) (node (lf 67626072694811) (lf 1098989367538040882) (lf 67626072694811) (lf 67626072694811)) (lf 3359007)) (node (node (lf 981886983952629915) (lf 108862456250388) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 954875284611965122) (lf 1062957271447273492) (lf 954875284611965122) (lf 954875284611965122)) (lf 16174882985) (lf 3539321)) (node (node (lf 97318121824421) (lf 1157540566109143108) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306155323589) (lf 7453367393773962166294) (lf 130306155323589) (lf 130306155323589)) (lf 16846348531) (lf 9371900838335818137628))) (node (node (node (lf 112711552835723) (lf 9371909859828724056118) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482805) (lf 1062926485121548300) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 9224443983734231646244) (lf 65426781003847) (lf 65426781003847)) (lf 139104664527037)) (node (node (lf 46732801155093) (lf 141303082745889) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091061) (lf 909809593067159572) (lf 16980091061) (lf 16980091061)) (node (lf 1126020317460381850) (lf 7453376426261984362564) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3506477)) (node (node (lf 34636696838159) (lf 1157560354231730198) (lf 34636696838159) (lf 34636696838159)) (node (lf 40136939708425) (lf 1107996566926999572) (lf 40136939708425) (lf 40136939708425)) (lf 1925323) (lf 981891933230809140)) (node (node (lf 15772016813) (lf 1157560357721391178) (lf 15772016813) (lf 15772016813)) (node (lf 131405666967751) (lf 9224434968838395494422) (lf 131405666967751) (lf 131405666967751)) (lf 139104933028053) (lf 8043708250025619996712)))) (node (node (node (node (lf 13221601413) (lf 9372026947921477763116) (lf 13221601413) (lf 13221601413)) (node (lf 11611185293) (lf 945830694041583624) (lf 11611185293) (lf 11611185293)) (node (lf 7583965263) (lf 1062934181702942746) (lf 7583965263) (lf 7583965263)) (lf 1117028513516011702)) (node (node (lf 43433863553039) (lf 9372081006510169096264) (lf 43433863553039) (lf 43433863553039)) (node (lf 135802102669463) (lf 8707538820807587446798) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068439) (lf 9224263840848648126502) (lf 135804653068439) (lf 135804653068439)) (lf 1056889)) (node (node (lf 84628054252200188107210772) (lf 945844441829752844) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516145) (lf 909817289648668692) (lf 516145) (lf 516145)) (node (lf 14966972575) (lf 9224471022924181962820) (lf 14966972575) (lf 14966972575)) (lf 3490125)) (node (node (lf 270353) (lf 1157559255659610148) (lf 270353) (lf 270353)) (node (lf 1486237360290627659) (lf 738672805616582678) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 1648386740367253550) (lf 9371765723749927010320))) (node (node (node (lf 110512261177481) (lf 9298239972726016966702) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318524477583) (lf 891787497708077064) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948497) (lf 909817289648783396) (lf 16174948497) (lf 16174948497)) (lf 68727731871803)) (node (node (lf 1187857) (lf 8855401038958056620110) (lf 1187857) (lf 1187857)) (node (lf 12416639129) (lf 1071934784022134798) (lf 12416639129) (lf 12416639129)) (node (lf 14564368585) (lf 1107993268392067122) (lf 14564368585) (lf 14564368585)) (lf 3244303)) (node (node (lf 6107160603) (lf 1157554856136638478) (lf 6107160603) (lf 6107160603)) (node (lf 2105505) (lf 107756703334420) (lf 2105505) (lf 2105505)) (node (lf 1990891) (lf 9224471044914414518380) (lf 1990891) (lf 1990891)) (lf 3441009)) (node (node (lf 1368103) (lf 141300532297778) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 9076545764274534137878) (lf 42336231399437) (lf 42336231399437)) (lf 13577380161132323242032) (lf 9372080980121890029592))) (node (node (node (lf 1663115) (lf 9298077847537477845046) (lf 1663115) (lf 1663115)) (node (lf 7583703057) (lf 1107962482066096140) (lf 7583703057) (lf 7583703057)) (node (lf 102762974726248130400632852) (lf 9002902910864219226148) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9372081034555501134010)) (node (node (lf 188437) (lf 9150666042126304673878) (lf 188437) (lf 188437)) (node (lf 1126004373065261210) (lf 8781596013080202592270) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122610245066907) (lf 1071972167417741362) (lf 122610245066907) (lf 122610245066907)) (lf 3162407)) (node (node (lf 15944730714125) (lf 141301337702420) (lf 15944730714125) (lf 15944730714125)) (node (lf 954875284410613892) (lf 1126007667169984532) (lf 954875284410613892) (lf 954875284410613892)) (lf 16107765928) (lf 3277179)) (node (node (lf 11879653543) (lf 1157560357318737988) (lf 11879653543) (lf 11879653543)) (node (lf 936861435992506508) (lf 9002893895968383074326) (lf 936861435992506508) (lf 936861435992506508)) (lf 2007157) (lf 9372062967922403770396))) (node (node (node (lf 95118293082253) (lf 9372062982216054931510) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987297813) (lf 1125976880844259340) (lf 64324987297813) (lf 64324987297813)) (node (lf 65427317907479) (lf 909818389160411174) (lf 65427317907479) (lf 65427317907479)) (lf 2089087)) (node (node (lf 47830836387863) (lf 1157532865501102088) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341815) (lf 1098960780235292692) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 9076689904751377694788) (lf 8389369933) (lf 8389369933)) (lf 3350935)) (node (node (lf 87421577519247) (lf 88521021210650) (lf 87421577519247) (lf 87421577519247)) (node (lf 13490512069) (lf 1098993765584617492) (lf 13490512069) (lf 13490512069)) (lf 68727060930605) (lf 963877534855512118)) (node (node (lf 12550791307) (lf 1157559258746617938) (lf 12550791307) (lf 12550791307)) (node (lf 131405532717255) (lf 738675004639838234) (lf 131405532717255) (lf 131405532717255)) (lf 1117027414004367540) (lf 8855220876281263800364)))) (node (node (node (node (lf 22541666230281) (lf 7600977388355065577518) (lf 22541666230281) (lf 22541666230281)) (node (lf 15906218125) (lf 1125974681820758024) (lf 15906218125) (lf 15906218125)) (node (lf 7583965257) (lf 8707745992987516633114) (lf 7583965257) (lf 7583965257)) (lf 13872528070710259286072)) (node (node (lf 1216014783430770703) (lf 9150539935839179931724) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 135801968320663) (lf 7231817309306648477710) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 8781596026274342125606) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105585)) (node (node (lf 119307280507017) (lf 1157560353560641548) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564861) (lf 1098968476816801812) (lf 1564861) (lf 1564861)) (node (lf 761937) (lf 9002956972751445442630) (lf 761937) (lf 761937)) (lf 3408225)) (node (node (lf 1319057) (lf 141298384650278) (lf 1319057) (lf 1319057)) (node (lf 120410416455883) (lf 7748371183765775745046) (lf 120410416455883) (lf 120410416455883)) (lf 140203907735759) (lf 9372026932528314974224))) (node (node (node (lf 900812294115631236) (lf 7822338320538517733428) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12819226767) (lf 1071931485487251464) (lf 12819226767) (lf 12819226767)) (node (lf 133605092925651) (lf 1098968476816916516) (lf 133605092925651) (lf 133605092925651)) (lf 1702429936633724986)) (node (node (lf 26939175837705) (lf 8855419053356566134862) (lf 26939175837705) (lf 26939175837705)) (node (lf 16711622837) (lf 7453367389375915655182) (lf 16711622837) (lf 16711622837)) (node (lf 14564270233) (lf 1062958370958917682) (lf 14564270233) (lf 14564270233)) (lf 3490065)) (node (node (lf 120407194837147) (lf 1157562552718147598) (lf 120407194837147) (lf 120407194837147)) (node (lf 1663171) (lf 129749620244500) (lf 1663171) (lf 1663171)) (lf 958573) (lf 3211639)) (node (node (lf 100617059377319) (lf 141301337702450) (lf 100617059377319) (lf 100617059377319)) (node (lf 100344237589254090412032012) (lf 909809593067388950) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16175194321) (lf 9371657643955939688476))) (node (node (node (lf 42334217707533) (lf 8855364996966898057270) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686383) (lf 9076536751577721241612) (lf 16174686383) (lf 16174686383)) (node (lf 134704470319301) (lf 9002920925262728740900) (lf 134704470319301) (lf 134704470319301)) (lf 9372076526007534436538)) (node (node (lf 221207) (lf 9298239996915272777818) (lf 221207) (lf 221207)) (node (lf 8389107757) (lf 9003074035555431710734) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855819) (lf 1071986461069115442) (lf 138003407855819) (lf 138003407855819)) (lf 3309863)) (node (node (lf 103914386186381) (lf 1157516373765963798) (lf 103914386186381) (lf 103914386186381)) (node (lf 179226167279687) (lf 1071965570347876372) (lf 179226167279687) (lf 179226167279687)) (lf 16846266603) (lf 3416479)) (node (node (lf 11879653541) (lf 1157554859894734918) (lf 11879653541) (lf 11879653541)) (node (lf 1695823) (lf 8707773012386257649686) (lf 1695823) (lf 1695823)) (lf 8121131093) (lf 7600977379558972555294))) (node (node (node (lf 112710479093893) (lf 9371864826031473524794) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702859460773) (lf 78068681179150) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441748119) (lf 1098969576328544294) (lf 119311441748119) (lf 119311441748119)) (lf 115457138711701987074490430)) (node (node (lf 47832447049751) (lf 1157559253780561928) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243487) (lf 84665750994964) (lf 4228243487) (lf 4228243487)) (node (lf 6376087631) (lf 9224281871739832057924) (lf 6376087631) (lf 6376087631)) (lf 3211591)) (node (node (lf 122606218076303) (lf 1157536165243994138) (lf 122606218076303) (lf 122606218076303)) (node (lf 14564270279) (lf 1099008059235991572) (lf 14564270279) (lf 14564270279)) (lf 132507057627309) (lf 1144026468625399884)) (node (node (lf 102266259734666) (lf 1157559260491448428) (lf 102266259734666) (lf 102266259734666)) (node (lf 131405532717199) (lf 8707601877799440515098) (lf 131405532717199) (lf 131405532717199)) (lf 69827109511255) (lf 7600977387255553949740))))) (node (node (node (node (node (lf 1597573) (lf 8043708252224643252268) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 1157562559160598638) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 7748380193164053757978) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 136905775538391)) (node (node (lf 7527046280383705464964) (lf 9298122885732774887482) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499191) (lf 1071934784021889038) (lf 1499191) (lf 1499191)) (node (lf 135804653068499) (lf 9002893904764476096550) (lf 135804653068499) (lf 135804653068499)) (lf 9445881521099734106334)) (node (node (lf 100066162573463) (lf 1157509776025010188) (lf 100066162573463) (lf 100066162573463)) (node (lf 12819292335) (lf 1062934181702746132) (lf 12819292335) (lf 12819292335)) (node (lf 14967070927) (lf 9224317900536851087428) (lf 14967070927) (lf 14967070927)) (lf 3539273)) (node (node (lf 8191075032088930599054) (lf 1157560354500165658) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14564270277) (lf 1126030756914511892) (lf 14564270277) (lf 14564270277)) (lf 1135037413930401964) (lf 1117009268907638868))) (node (node (node (lf 92918464454789) (lf 8043708253324154880046) (lf 92918464454789) (lf 92918464454789)) (node (lf 130304812884109) (lf 9076536749378697986056) (lf 130304812884109) (lf 130304812884109)) (node (lf 16174948559) (lf 7305658340891777351716) (lf 16174948559) (lf 16174948559)) (lf 16712130745)) (node (node (lf 113811198697611) (lf 9371927886321861476428) (lf 113811198697611) (lf 113811198697611)) (node (lf 1107989974220062870) (lf 747675606824828942) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901717) (lf 9224443984833743274022) (lf 8120901717) (lf 8120901717)) (lf 3449251)) (node (node (lf 7969822190145161576584) (lf 1157515273717448718) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548473) (lf 891803990382395412) (lf 1548473) (lf 1548473)) (node (lf 2105567) (lf 9003074068540780544074) (lf 2105567) (lf 2105567)) (lf 3211631)) (node (node (lf 95119098552453) (lf 1157554857747251238) (lf 95119098552453) (lf 95119098552453)) (node (lf 8634058124478226456770) (lf 9224110709665224228886) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 1144046262788374734) (lf 7822230218754297856024))) (node (node (node (lf 1155211) (lf 8855392017465150701620) (lf 1155211) (lf 1155211)) (node (lf 131403384938639) (lf 639588116256112652) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089988771796639938) (lf 8707745998485074772004) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 139105067229371)) (node (node (lf 79724190736521) (lf 9372062995410194464846) (lf 79724190736521) (lf 79724190736521)) (node (lf 67624193450035) (lf 9076680867865308987406) (lf 67624193450035) (lf 67624193450035)) (node (lf 52232909840411) (lf 945866977925742642) (lf 52232909840411) (lf 52232909840411)) (lf 3391773)) (node (node (lf 120409073901723) (lf 10804936724) (lf 120409073901723) (lf 120409073901723)) (node (lf 112713432342661) (lf 891820483057057812) (lf 112713432342661) (lf 112713432342661)) (lf 565285) (lf 3449251)) (node (node (lf 22542605918217) (lf 141304022384690) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871749) (lf 1107967979624480790) (lf 130305886871749) (lf 130305886871749)) (lf 16577896691) (lf 9371846795140289593372))) (node (node (node (lf 112709673787531) (lf 8855401025763917086774) (lf 112709673787531) (lf 112709673787531)) (node (lf 16174686377) (lf 882782497342373900) (lf 16174686377) (lf 16174686377)) (node (lf 134154915848388) (lf 9076743930354720194596) (lf 134154915848388) (lf 134154915848388)) (lf 114852675792889672121417788)) (node (node (lf 679987) (lf 9372081032898448162936) (lf 679987) (lf 679987)) (node (lf 16980091067) (lf 82466727706644) (lf 16980091067) (lf 16980091067)) (node (lf 999919527894007962) (lf 1108016358136594482) (lf 999919527894007962) (lf 999919527894007962)) (lf 3375405)) (node (node (lf 17044242358287) (lf 1157540563022135318) (lf 17044242358287) (lf 17044242358287)) (node (lf 117661167575234) (lf 1062960569982205972) (lf 117661167575234) (lf 117661167575234)) (lf 1958123) (lf 981891931754414110)) (node (node (lf 6789194545579406164104) (lf 1157540566511796298) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912858300615) (lf 8781713111068560949270) (lf 114912858300615) (lf 114912858300615)) (lf 136905641320629) (lf 9372080983420424912926)))) (node (node (node (node (lf 11074084997) (lf 9371909854331165917228) (lf 11074084997) (lf 11074084997)) (node (lf 11879686285) (lf 630578717978099720) (lf 11879686285) (lf 11879686285)) (node (lf 8781650092566125265038) (lf 891797393312727066) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140204310192311)) (node (node (lf 1171471) (lf 9372026955618059157562) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 675618012786769934) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 8707755006783841157158) (lf 135804116164759) (lf 135804116164759)) (lf 9445881518900173848766)) (node (node (lf 963870386419859607) (lf 1157532865769537548) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 17114325167) (lf 90163309215764) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 9224434994127162933316) (lf 17114587351) (lf 17114587351)) (lf 3342667)) (node (node (lf 270367) (lf 1157540563961659428) (lf 270367) (lf 270367)) (node (lf 7969930299079227113608) (lf 693636809342795798) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 69826572574767) (lf 9371630615761105649680))) (node (node (node (lf 110512261111941) (lf 9371909855430677545006) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879702695) (lf 8707610875103090622472) (lf 11879702695) (lf 11879702695)) (node (lf 14027432081) (lf 9224119724561060380708) (lf 14027432081) (lf 14027432081)) (lf 2056315)) (node (node (lf 927837190414786698) (lf 9372062994310682837068) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8120639513) (lf 909805195020877838) (lf 8120639513) (lf 8120639513)) (node (lf 14564384969) (lf 1062957271447273522) (lf 14564384969) (lf 14564384969)) (lf 3293449)) (node (node (lf 50029859676187) (lf 1157533965415399438) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515681) (lf 1071947978161569812) (lf 1515681) (lf 1515681)) (node (lf 2105553) (lf 9224471026222716846154) (lf 2105553) (lf 2105553)) (lf 3309935)) (node (node (lf 94569275629700) (lf 1157562554328760358) (lf 94569275629700) (lf 94569275629700)) (node (lf 8634058124478159274122) (lf 7453232285785140805654) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1144045712696787118) (lf 9371909843336049639448))) (node (node (node (lf 13624270987) (lf 8043618185729653817398) (lf 13624270987) (lf 13624270987)) (node (lf 7583703085) (lf 945832893064839180) (lf 7583703085) (lf 7583703085)) (node (lf 46734814781461) (lf 7748524313849688014884) (lf 46734814781461) (lf 46734814781461)) (lf 138005018534075)) (node (node (lf 7674638256168252850316) (lf 9372081013107238862932) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819325083) (lf 8707773007988211138574) (lf 12819325083) (lf 12819325083)) (node (lf 67626072629275) (lf 1107996566926999602) (lf 67626072629275) (lf 67626072629275)) (lf 3408159)) (node (node (lf 981886983818403978) (lf 141300532297748) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 7822338331541218279556) (lf 1071964470836232212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16711753897) (lf 3187075)) (node (node (lf 101716168335525) (lf 1157554859760517188) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912724033677) (lf 7748515298953851863062) (lf 114912724033677) (lf 114912724033677)) (lf 16577880275) (lf 9371909845535072895004))) (node (node (node (lf 86321394720901) (lf 9298140897932261146678) (lf 86321394720901) (lf 86321394720901)) (node (lf 29140480991253) (lf 1071933684510507020) (lf 29140480991253) (lf 29140480991253)) (node (lf 47834326425623) (lf 9076897052742051069988) (lf 47834326425623) (lf 47834326425623)) (lf 1153060609606975676)) (node (node (lf 46732801187861) (lf 1157502079175065608) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992669) (lf 945838390622994452) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 7748524331441874059332) (lf 8389369947) (lf 8389369947)) (lf 3195187)) (node (node (lf 86441664234464075638292494) (lf 1157562553255018518) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12101460473106039078920) (lf 1126010965704917012) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1941613) (lf 1116999922052169780)) (node (node (lf 12550774923) (lf 1157562556744679498) (lf 12550774923) (lf 12550774923)) (node (lf 114912858267791) (lf 9003083047152732979222) (lf 114912858267791) (lf 114912858267791)) (lf 136905641074869) (lf 9372026945722454507560)))) (node (node (node (node (lf 13221798021) (lf 9372062976718496792620) (lf 13221798021) (lf 13221798021)) (node (lf 15906218149) (lf 1062924286098046984) (lf 15906218149) (lf 15906218149)) (node (lf 5436465169) (lf 1071941381091901466) (lf 5436465169) (lf 5436465169)) (lf 1144050661371592886)) (node (node (lf 43433863667727) (lf 8043708269816829296716) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015642742935) (lf 9002686725987477143566) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 8781559997477323096102) (lf 135804116066455) (lf 135804116066455)) (lf 2105599)) (node (node (lf 84628054252200188107210760) (lf 1157540562351046668) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 499761) (lf 945846087204503572) (lf 499761) (lf 499761)) (node (lf 17114587295) (lf 8781560015069509140550) (lf 17114587295) (lf 17114587295)) (lf 3391829)) (node (node (lf 1319071) (lf 1157560355171254308) (lf 1319071) (lf 1319071)) (node (lf 181424653697099) (lf 7231862349700968775702) (lf 181424653697099) (lf 181424653697099)) (lf 1648379043718479918) (lf 9371864802941729341456))) (node (node (node (lf 110512261243017) (lf 9372026949020989390894) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819226791) (lf 909801896485994504) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 945846087204618276) (lf 1728595) (lf 1728595)) (lf 69827243499579)) (node (node (lf 9346855575561) (lf 9150548944137946316878) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622839) (lf 1098956382189010958) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 1126007667169984562) (lf 16711885013) (lf 16711885013)) (lf 3293455)) (node (node (lf 50031738740763) (lf 1157555955648282638) (lf 50031738740763) (lf 50031738740763)) (node (lf 9445588753034933305504) (lf 108856349179924) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1925315) (lf 3457393)) (node (node (lf 161631296618535) (lf 111061479538738) (lf 161631296618535) (lf 161631296618535)) (node (lf 59928551710733) (lf 9224119716864478986262) (lf 59928551710733) (lf 59928551710733)) (lf 13577380161132323012656) (lf 6862900449926877265948))) (node (node (node (lf 1155085) (lf 9371864823832450269238) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 675616913275142156) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400518164) (lf 9076689887159191650340) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 9372081034555501002938)) (node (node (lf 221205) (lf 9372026971011221946454) (lf 221205) (lf 221205)) (node (lf 4094074909) (lf 9076743918260092289038) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356811) (lf 1098993765584617522) (lf 138003676356811) (lf 138003676356811)) (lf 3211559)) (node (node (lf 85837127663781805736280084) (lf 141303082745876) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 909835981346619412) (lf 1630279) (lf 1630279)) (lf 16644636840) (lf 3309947)) (node (node (lf 12416524455) (lf 1157562556342026308) (lf 12416524455) (lf 12416524455)) (node (lf 1062963875027697804) (lf 9076680872263355498518) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8389599349) (lf 9372080982320913285148))) (node (node (node (lf 112710479126669) (lf 9372080996614564446262) (lf 112710479126669) (lf 112710479126669)) (node (lf 93091568025198314593337380) (lf 7748515293456293724172) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426780905495) (lf 945847186716246054) (lf 65426780905495) (lf 65426780905495)) (lf 69827243729007)) (node (node (lf 47832447000599) (lf 1157533965012746248) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341791) (lf 1107967979624251412) (lf 4228341791) (lf 4228341791)) (node (lf 6241755165) (lf 7748542345840383574084) (lf 6241755165) (lf 6241755165)) (lf 3408193)) (node (node (lf 105014032031895) (lf 141297579343898) (lf 105014032031895) (lf 105014032031895)) (node (lf 110514274869385) (lf 1108000964973576212) (lf 110514274869385) (lf 110514274869385)) (lf 62129722466349) (lf 981891933365026870)) (node (node (lf 15772115119) (lf 1157560358258262098) (lf 15772115119) (lf 15772115119)) (node (lf 113813078204559) (lf 7231862351899992031258) (lf 113813078204559) (lf 113813078204559)) (lf 1135041812513849524) (lf 9297942734051098345516)))) (node (node (node (node (lf 40133852274697) (lf 8043699246124900122670) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390243469) (lf 675614714251886600) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416017) (lf 9002893898167406329882) (lf 5436416017) (lf 5436416017)) (lf 13872528070710125068344)) (node (node (lf 96216999387275) (lf 9298113888429124780108) (lf 96216999387275) (lf 96216999387275)) (node (lf 855785096552431766) (lf 738668407570071566) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 9076770979996205891734) (lf 9002956955159259398182) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3219847)) (node (node (lf 119309428007049) (lf 1157562552583929868) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564857) (lf 1107975676205760532) (lf 1564857) (lf 1564857)) (node (lf 729169) (lf 9003074066341757288518) (lf 729169) (lf 729169)) (lf 3440993)) (node (node (lf 1351717) (lf 1157532867514368038) (lf 1351717) (lf 1351717)) (node (lf 129206509478091) (lf 8707601875600417259542) (lf 129206509478091) (lf 129206509478091)) (lf 140203907735727) (lf 9372080975723843518480))) (node (node (node (lf 900812294652502148) (lf 9371864822732938641460) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16040583343) (lf 1098953083654127624) (lf 16040583343) (lf 16040583343)) (node (lf 133605361361107) (lf 1107975676205875236) (lf 133605361361107) (lf 133605361361107)) (lf 140204713140467)) (node (node (lf 44531361882121) (lf 9298140911126400680014) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416524441) (lf 7748515294555805351950) (lf 12416524441) (lf 12416524441)) (node (lf 16711884953) (lf 1071965570347876402) (lf 16711884953) (lf 16711884953)) (lf 3522833)) (node (node (lf 102814874558603) (lf 88520752545812) (lf 102814874558603) (lf 102814874558603)) (node (lf 1728707) (lf 130849266090004) (lf 1728707) (lf 1728707)) (lf 892997) (lf 3252619)) (node (node (lf 11678318759) (lf 141303082745906) (lf 11678318759) (lf 11678318759)) (node (lf 100344827939109294114897932) (lf 945838390623223830) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16175194289) (lf 9371720694350722990108))) (node (node (node (lf 42334217805837) (lf 9150512902146787754038) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686313) (lf 747674507313201164) (lf 11879686313) (lf 11879686313)) (node (lf 134704738771141) (lf 9076707901557701165092) (lf 134704738771141) (lf 134704738771141)) (lf 2072701)) (node (node (lf 417815) (lf 9372026973210245202010) (lf 417815) (lf 417815)) (node (lf 8389107741) (lf 9224434964440348983310) (lf 8389107741) (lf 8389107741)) (node (lf 120410684874907) (lf 1099008059235991602) (lf 120410684874907) (lf 120410684874907)) (lf 3326247)) (node (node (lf 103364831715482) (lf 88520752775190) (lf 103364831715482) (lf 103364831715482)) (node (lf 179226167328839) (lf 1098987168514752532) (lf 179226167328839) (lf 179226167328839)) (lf 15906726091) (lf 3441021)) (node (node (lf 101716168319113) (lf 1157555959406379078) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028197556295) (lf 8781559988681230073878) (lf 61028197556295) (lf 61028197556295)) (lf 66528305913909) (lf 9298077834343338311710))) (node (node (node (lf 112711552835717) (lf 8043708259921224646714) (lf 112711552835717) (lf 112711552835717)) (node (lf 103366442524836) (lf 882783596853755918) (lf 103366442524836) (lf 103366442524836)) (node (lf 135804250415303) (lf 1125991174495420454) (lf 135804250415303) (lf 135804250415303)) (lf 140204578889967)) (node (node (lf 100615985504407) (lf 1157560353292206088) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819325111) (lf 882790193923571732) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 8707809066472044118084) (lf 6376087583) (lf 6376087583)) (lf 3227975)) (node (node (lf 122608365592731) (lf 1157540563290570778) (lf 122608365592731) (lf 122608365592731)) (node (lf 119310502125705) (lf 1108015258624950292) (lf 119310502125705) (lf 119310502125705)) (lf 139104127393965) (lf 981897981551394894)) (node (node (lf 128655344124076) (lf 1157560360003092588) (lf 128655344124076) (lf 128655344124076)) (node (lf 131406606491847) (lf 8781388854094412939290) (lf 131406606491847) (lf 131406606491847)) (lf 69827109511223) (lf 8043699245025388494892))))) (node (node (node (node (node (lf 1597579) (lf 8855364991469339918380) (lf 1597579) (lf 1597579)) (node (lf 59926403915789) (lf 1157560360539963508) (lf 59926403915789) (lf 59926403915789)) (node (lf 8191291231262545068174) (lf 8707610884998695272474) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 136905775308983)) (node (node (lf 7527046286980976582794) (lf 9371909862027747311674) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 30239992635415) (lf 1098956382188765198) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976631447) (lf 9076680881059448520742) (lf 122609976631447) (lf 122609976631447)) (lf 9445881521099734106302)) (node (node (lf 117658348617879) (lf 738678858970333196) (lf 117658348617879) (lf 117658348617879)) (node (lf 12819292319) (lf 1098962979258581012) (lf 12819292319) (lf 12819292319)) (node (lf 17114587355) (lf 8781713136357328388164) (lf 17114587355) (lf 17114587355)) (lf 3195211)) (node (node (lf 8191210140627843104918) (lf 1157562553523453978) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 119310502109321) (lf 1108019656671526932) (lf 119310502109321) (lf 119310502109321)) (lf 1135039063399170220) (lf 1144034165206794330))) (node (node (node (lf 110510650499205) (lf 9150512897748741242926) (lf 110510650499205) (lf 110510650499205)) (node (lf 8707709976289488437388) (lf 747672308289945608) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448465) (lf 7453232293481722200100) (lf 14027448465) (lf 14027448465)) (lf 16712114393)) (node (node (lf 113811198828687) (lf 9298239989218691383372) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639543) (lf 7748380186566983991310) (lf 8120639543) (lf 8120639543)) (node (lf 8120901705) (lf 891820483057057842) (lf 8120901705) (lf 8120901705)) (lf 3482023)) (node (node (lf 972878685320454280) (lf 1157516373229092878) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1548465) (lf 909818389160312852) (lf 1548465) (lf 1548465)) (node (lf 1826977) (lf 9224434997425697816650) (lf 1826977) (lf 1826977)) (lf 3244399)) (node (node (lf 99517145063557) (lf 1157555957258895398) (lf 99517145063557) (lf 99517145063557)) (node (lf 8043708269824413548682) (lf 747680004871340054) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1144046262788374702) (lf 7527091320773662916632))) (node (node (node (lf 13624254603) (lf 9298113875234985246772) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 747674506507747340) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1089990970819895490) (lf 9002893903664964468772) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 139105067032763)) (node (node (lf 114908697043081) (lf 9372081009808703979598) (lf 114908697043081) (lf 114908697043081)) (node (lf 67623924949019) (lf 9224254820455253835790) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626072694859) (lf 1062960569982206002) (lf 67626072694859) (lf 67626072694859)) (lf 3440925)) (node (node (lf 837756402579759242) (lf 17247387668) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 117111478853765) (lf 909834881834975252) (lf 117111478853765) (lf 117111478853765)) (lf 16712081609) (lf 3473785)) (node (node (lf 10920724719606218145800) (lf 1157533969039278148) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 112713566560397) (lf 1125982378402398230) (lf 112713566560397) (lf 112713566560397)) (lf 16846332147) (lf 7600977378459460927516))) (node (node (node (lf 95118293049483) (lf 9150548930943806783542) (lf 95118293049483) (lf 95118293049483)) (node (lf 16174686353) (lf 891789696731332620) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 9003074047650059616292) (lf 1761367) (lf 1761367)) (lf 114852675792886373586534460)) (node (node (lf 29139004497941) (lf 141296371245064) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058221) (lf 882787994900283412) (lf 12685058221) (lf 12685058221)) (node (lf 1126021967331868826) (lf 1108019656671526962) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3391789)) (node (node (lf 34636696870935) (lf 1157554856673509398) (lf 34636696870935) (lf 34636696870935)) (node (lf 117661570228418) (lf 1071967769371164692) (lf 117661570228418) (lf 117661570228418)) (lf 16846250187) (lf 981891932828155950)) (node (node (lf 12550791341) (lf 1157554860163170378) (lf 12550791341) (lf 12550791341)) (node (lf 131405666967755) (lf 9003074039953478221846) (lf 131405666967755) (lf 131405666967755)) (lf 139104664576213) (lf 9371765736944066543656)))) (node (node (node (node (lf 13221568645) (lf 8855419034664868462636) (lf 13221568645) (lf 13221568645)) (node (lf 15906250925) (lf 7231763262812585050120) (lf 15906250925) (lf 15906250925)) (node (lf 8781650092016033906830) (lf 909811792090644506) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1144050661371822294)) (node (node (lf 25840603766799) (lf 9372080998813587701818) (lf 25840603766799) (lf 25840603766799)) (node (lf 101717107859607) (lf 7231799294908138962958) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 8781541983078813581350) (lf 135804653068487) (lf 135804653068487)) (lf 2105473)) (node (node (lf 117659959279767) (lf 1157533965281181708) (lf 117659959279767) (lf 117659959279767)) (node (lf 17114325151) (lf 882795691481792532) (lf 17114325151) (lf 17114325151)) (node (lf 14967038111) (lf 9003083072441500418116) (lf 14967038111) (lf 14967038111)) (lf 3391821)) (node (node (lf 270365) (lf 1157554857613033508) (lf 270365) (lf 270365)) (node (lf 1663051) (lf 8781343815899115896854) (lf 1663051) (lf 1663051)) (lf 62129856700463) (lf 9371648630159615164432))) (node (node (node (lf 92919001391241) (lf 8855419035764380090414) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702671) (lf 9076545756577952743432) (lf 11879702671) (lf 11879702671)) (node (lf 16174948553) (lf 882795691481907236) (lf 16174948553) (lf 16174948553)) (lf 69827377979483)) (node (node (lf 927837191354318991) (lf 9372081008709192351820) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639157) (lf 945833992576712718) (lf 12416639157) (lf 12416639157)) (node (lf 16711885015) (lf 1071964470836232242) (lf 16711885015) (lf 16711885015)) (lf 3326221)) (node (node (lf 6107144219) (lf 1157536164438687758) (lf 6107144219) (lf 6107144219)) (node (lf 2105529) (lf 1098969576328445972) (lf 2105529) (lf 2105529)) (node (lf 1712289) (lf 9003083094431732973676) (lf 1712289) (lf 1712289)) (lf 3342703)) (node (node (lf 98967322140804) (lf 141300398063666) (lf 98967322140804) (lf 98967322140804)) (node (lf 1679437) (lf 7748380190965030502422) (lf 1679437) (lf 1679437)) (lf 1974385) (lf 9372026936926361485336))) (node (node (node (lf 1269899) (lf 9297996782744185028662) (lf 1269899) (lf 1269899)) (node (lf 3288670225) (lf 1062926485121302540) (lf 3288670225) (lf 3288670225)) (node (lf 64327135158293) (lf 8707755005684329529380) (lf 64327135158293) (lf 64327135158293)) (lf 138004481663163)) (node (node (lf 7674638256168252850312) (lf 9298140915524447191126) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16845889723) (lf 9002920913168100835342) (lf 16845889723) (lf 16845889723)) (node (lf 122610245066955) (lf 1126010965704917042) (lf 122610245066955) (lf 122610245066955)) (lf 3522847)) (node (node (lf 981886983952621706) (lf 111061479538708) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 918844288368394372) (lf 1098986069003108372) (lf 918844288368394372) (lf 918844288368394372)) (lf 16644964552) (lf 3195259)) (node (node (lf 92919941079177) (lf 1157555959272161348) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886822541) (lf 8707745990788493377558) (lf 130305886822541) (lf 130305886822541)) (lf 16846315731) (lf 9371927859933582409756))) (node (node (node (lf 95117487743109) (lf 9150666024534118629430) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987412517) (lf 1098955282677383180) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426781003799) (lf 882796790993535014) (lf 65426781003799) (lf 65426781003799)) (lf 1153060609606910140)) (node (node (lf 1237015) (lf 141296371138568) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 1062931982679457812) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 8707755023276515573828) (lf 8389369941) (lf 8389369941)) (lf 3391797)) (node (node (lf 86441664369572614550798350) (lf 1157515274522755098) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 114912455614661) (lf 1062964968028782612) (lf 114912455614661) (lf 114912455614661)) (lf 8389533805) (lf 1135014320561684532)) (node (node (lf 15772115117) (lf 1157554860700041298) (lf 15772115117) (lf 15772115117)) (node (lf 131405666967695) (lf 9076897045045469675542) (lf 131405666967695) (lf 131405666967695)) (lf 1135043461982863572) (lf 9372080988917983051816)))) (node (node (node (node (lf 882795696314450053) (lf 9372080991117006307372) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 12684992653) (lf 1098953083653881864) (lf 12684992653) (lf 12684992653)) (node (lf 7583965261) (lf 1098962979258777626) (lf 7583965261) (lf 7583965261)) (lf 1144050111280234678)) (node (node (lf 1216014782356914191) (lf 8855365009061525962828) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 135802505322663) (lf 6051225688587089690638) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571270) (lf 9002920926362240368678) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105597)) (node (node (lf 84628054252200188107194376) (lf 1157554856002420748) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 466993) (lf 1062939679260966932) (lf 466993) (lf 466993)) (node (lf 778333) (lf 9002920943954426413126) (lf 778333) (lf 778333)) (lf 3424597)) (node (node (lf 1319069) (lf 1125990077601628196) (lf 1319069) (lf 1319069)) (node (lf 181425459003467) (lf 7305649325995941199894) (lf 181425459003467) (lf 181425459003467)) (lf 1648386740299874350) (lf 8043708236831480463376))) (node (node (node (lf 756688309946753156) (lf 9372080992216517935150) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11745419407) (lf 945830694041829384) (lf 11745419407) (lf 11745419407)) (node (lf 6107619411) (lf 1062939679261081636) (lf 6107619411) (lf 6107619411)) (lf 1702429936701104186)) (node (node (lf 26939175854093) (lf 9298122896727891165262) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416622761) (lf 1107963581577969678) (lf 12416622761) (lf 12416622761)) (node (lf 14564368537) (lf 909835981346619442) (lf 14564368537) (lf 14564368537)) (lf 3408145)) (node (node (lf 6107389979) (lf 1157559254183215118) (lf 6107389979) (lf 6107389979)) (node (lf 1614019) (lf 111055640870932) (lf 1614019) (lf 1614019)) (lf 1990851) (lf 3482023)) (node (node (lf 161631833489447) (lf 141300800766002) (lf 161631833489447) (lf 161631833489447)) (node (lf 59928551661581) (lf 882787994900512790) (lf 59928551661581) (lf 59928551661581)) (lf 13577380161132188794928) (lf 7526983236581629083676))) (node (node (node (lf 24740957921293) (lf 7896134305132256542774) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702697) (lf 693631311784656908) (lf 11879702697) (lf 11879702697)) (node (lf 119311307530437) (lf 7748542328248197529636) (lf 119311307530437) (lf 119311307530437)) (lf 9372081034554964132026)) (node (node (lf 417813) (lf 9372062999808240975958) (lf 417813) (lf 417813)) (node (lf 8389107765) (lf 9224317870850037137422) (lf 8389107765) (lf 8389107765)) (node (lf 122610245001371) (lf 1108000964973576242) (lf 122610245001371) (lf 122610245001371)) (lf 3227943)) (node (node (lf 85837127663781805736280076) (lf 141303216979988) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1468220762757857351) (lf 945864778902454292) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 136355549610152) (lf 3342715)) (node (node (lf 11342766217) (lf 1157536168196784198) (lf 11342766217) (lf 11342766217)) (node (lf 1062962225558880396) (lf 9224254824853300346902) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 68727597867093) (lf 9371765731446508404766))) (node (node (node (lf 112711552868493) (lf 8043699252721969889338) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593222676) (lf 738668406630416398) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748167) (lf 1062940778772709414) (lf 119311441748167) (lf 119311441748167)) (lf 69827243663455)) (node (node (lf 3691241495) (lf 1157540562082611208) (lf 3691241495) (lf 3691241495)) (node (lf 4228309039) (lf 738675003700232212) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 8707773037675025088580) (lf 8389369885) (lf 8389369885)) (lf 3440961)) (node (node (lf 122606218076311) (lf 1157532866709061658) (lf 122606218076311) (lf 122606218076311)) (node (lf 14027399367) (lf 1126015363751493652) (lf 14027399367) (lf 14027399367)) (lf 68726792233005) (lf 1144021519950659638)) (node (node (lf 15772016779) (lf 1157562557281550418) (lf 15772016779) (lf 15772016779)) (node (lf 131406606491851) (lf 7305649328194964455450) (lf 131406606491851) (lf 131406606491851)) (lf 1135043461982617780) (lf 9371729710346070769708)))) (node (node (node (node (lf 40134926016521) (lf 8855355985369596788782) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304007577741) (lf 693629112761401352) (lf 130304007577741) (lf 130304007577741)) (node (lf 7583965201) (lf 9003074042152501477402) (lf 7583965201) (lf 7583965201)) (lf 16712130805)) (node (node (lf 113809185431691) (lf 9298122895628379537484) (lf 113809185431691) (lf 113809185431691)) (node (lf 1107989974287311014) (lf 7231862345302922264590) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9076798002144061472918) (lf 9076743931454231822374) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3252619)) (node (node (lf 828750302635278472) (lf 88520215658510) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564849) (lf 1125990074983677972) (lf 1564849) (lf 1564849)) (node (lf 106390194915959185433296928) (lf 9224434995226674561094) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3473761)) (node (node (lf 3020234789) (lf 1157533967026012198) (lf 3020234789) (lf 3020234789)) (node (lf 113813212455051) (lf 8781388851895389683734) (lf 113813212455051) (lf 113813212455051)) (lf 132507191861423) (lf 9371648634557661675544))) (node (node (node (lf 900812294652559497) (lf 8043708256622689763380) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16040452239) (lf 1125974681821003784) (lf 16040452239) (lf 16040452239)) (node (lf 133605361377491) (lf 1125990074983792676) (lf 133605361377491) (lf 133605361377491)) (lf 140204713140459)) (node (node (lf 82209907429036952849072140) (lf 9371927887421373104206) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622825) (lf 8707745986390446866446) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 1098987168514752562) (lf 1794139) (lf 1794139)) (lf 3408153)) (node (node (lf 120409073885339) (lf 88521021014036) (lf 120409073885339) (lf 120409073885339)) (node (lf 1613893) (lf 134148203626516) (lf 1613893) (lf 1613893)) (lf 892965) (lf 3277175)) (node (node (lf 12215189671) (lf 141303216980018) (lf 12215189671) (lf 12215189671)) (node (lf 114912724082885) (lf 1062931982679687190) (lf 114912724082885) (lf 114912724082885)) (lf 16175177905) (lf 9371756723147742019612))) (node (node (node (lf 1207006484530069517) (lf 9298086854736732602422) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11879686289) (lf 7305658327697637818380) (lf 11879686289) (lf 11879686289)) (node (lf 118761551708356) (lf 9224281854147646013476) (lf 118761551708356) (lf 118761551708356)) (lf 68727732084845)) (node (node (lf 679959) (lf 9372081016405773746266) (lf 679959) (lf 679959)) (node (lf 12685107381) (lf 693636807732150292) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855771) (lf 1108015258624950322) (lf 138003407855771) (lf 138003407855771)) (lf 3424553)) (node (node (lf 846764701413228684) (lf 141297310908438) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 118211393167559) (lf 1107994367903711252) (lf 118211393167559) (lf 118211393167559)) (lf 1941739) (lf 3473789)) (node (node (lf 12416524453) (lf 1157559257941311558) (lf 12416524453) (lf 12416524453)) (node (lf 43435743043599) (lf 9076707893861119770646) (lf 43435743043599) (lf 43435743043599)) (lf 8389566517) (lf 9371864810638310735902))) (node (node (node (lf 112711552966797) (lf 9298086856935755857978) (lf 112711552966797) (lf 112711552966797)) (node (lf 1098981675520925860) (lf 909805195020632078) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 119311441649815) (lf 7453367402570055188518) (lf 119311441649815) (lf 119311441649815)) (lf 140204578824415)) (node (node (lf 118208171548823) (lf 1157503178955145228) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325103) (lf 891797393312530452) (lf 12819325103) (lf 12819325103)) (node (lf 6376054815) (lf 8781596042767016542276) (lf 6376054815) (lf 6376054815)) (lf 3260743)) (node (node (lf 105014031999119) (lf 1157554856941944858) (lf 105014031999119) (lf 105014031999119)) (node (lf 13490512009) (lf 1126029657402867732) (lf 13490512009) (lf 13490512009)) (lf 1135039063399416012) (lf 1135020368882270286)) (node (node (lf 128654538801290) (lf 1157562559026380908) (lf 128654538801290) (lf 128654538801290)) (node (lf 122609439662223) (lf 9002749782979330211866) (lf 122609439662223) (lf 122609439662223)) (lf 66528440148023) (lf 8855355984270085161004))))) (node (node (node (node (node (lf 13020250244) (lf 9371873825534146887724) (lf 13020250244) (lf 13020250244)) (node (lf 90673421238059478307602444) (lf 1157562559563251828) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8781587041621250719886) (lf 9224119719063502241818) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 140204310421687)) (node (node (lf 7527046286980775231620) (lf 8855419042361449857082) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424633258023) (lf 1107963581577723918) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 7453376409769309945894) (lf 135804116164807) (lf 135804116164807)) (lf 9445881521099733975230)) (node (node (lf 963870386419859607) (lf 1157515273583230988) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 17114325175) (lf 1107970178647539732) (lf 17114325175) (lf 17114325175)) (node (lf 14967070879) (lf 9003074065242245660740) (lf 14967070879) (lf 14967070879)) (lf 3244363)) (node (node (lf 8191210140627843104910) (lf 1157532867380150308) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13490495625) (lf 1126034055449444372) (lf 13490495625) (lf 13490495625)) (lf 1957999) (lf 1144046259834699888))) (node (node (node (lf 92919001325701) (lf 9298086850338686091310) (lf 92919001325701) (lf 92919001325701)) (node (lf 1433647) (lf 7305658325498614562824) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 8707610890496253411364) (lf 14027432137) (lf 14027432137)) (lf 16712114361)) (node (node (lf 783713206245908618) (lf 9372026965513663807564) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8120639541) (lf 882783596854001678) (lf 8120639541) (lf 8120639541)) (node (lf 8120901657) (lf 909834881834975282) (lf 8120901657) (lf 8120901657)) (lf 3547567)) (node (node (lf 1269787) (lf 88520215904270) (lf 1269787) (lf 1269787)) (node (lf 2105533) (lf 945847186716147732) (lf 2105533) (lf 2105533)) (node (lf 1777873) (lf 9003083075740035301450) (lf 1777873) (lf 1777873)) (lf 3260783)) (node (node (lf 99517413499013) (lf 1157559255793827878) (lf 99517413499013) (lf 99517413499013)) (node (lf 8634004080183119200394) (lf 7231871356900223533078) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1080995317913600174) (lf 9371765728147973521432))) (node (node (node (lf 10403045515) (lf 9372026952319524274228) (lf 10403045515) (lf 10403045515)) (node (lf 3288719377) (lf 76969169551372) (lf 3288719377) (lf 3288719377)) (node (lf 1089990970954113218) (lf 9224254832549881741348) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 140204578791643)) (node (node (lf 6493974569610265067656) (lf 9372026969911710318676) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12685107355) (lf 8707754993589701623822) (lf 12685107355) (lf 12685107355)) (node (lf 50033349713947) (lf 1071967769371164722) (lf 50033349713947) (lf 50033349713947)) (lf 3490077)) (node (node (lf 981871590655615114) (lf 141300398063636) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 117111747289221) (lf 945863679390810132) (lf 117111747289221) (lf 117111747289221)) (lf 16712081577) (lf 3506553)) (node (node (lf 10920724719606218129416) (lf 1157536168062566468) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 130305886871693) (lf 7305793441184017317910) (lf 130305886871693) (lf 130305886871693)) (lf 16443662547) (lf 9371864809538799108124))) (node (node (node (lf 112710479093899) (lf 9298122883533751631926) (lf 112710479093899) (lf 112710479093899)) (node (lf 1378133375436881971) (lf 945832893065084940) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 65426915254343) (lf 9076861023945032040484) (lf 65426915254343) (lf 65426915254343)) (lf 139105067245805)) (node (node (lf 46731190542357) (lf 141301337702433) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058205) (lf 891795194289242132) (lf 12685058205) (lf 12685058205)) (node (lf 1126021967331803290) (lf 1126034055449444402) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3457325)) (node (node (lf 52228882915343) (lf 1157555956185153558) (lf 52228882915343) (lf 52228882915343)) (node (lf 1646665) (lf 1098989367538040852) (lf 1646665) (lf 1646665)) (lf 2056427) (lf 954870335466537012)) (node (node (lf 11745468555) (lf 1157555959674814538) (lf 11745468555) (lf 11745468555)) (node (lf 114912858300559) (lf 9076861016248450646038) (lf 114912858300559) (lf 114912858300559)) (lf 134706483601589) (lf 9371864816135868874792)))) (node (node (node (node (lf 11074117765) (lf 9298140892434703007788) (lf 11074117765) (lf 11074117765)) (node (lf 12684992677) (lf 74770146295816) (lf 12684992677) (lf 12684992677)) (node (lf 5436465229) (lf 945840589646479386) (lf 5436465229) (lf 5436465229)) (lf 1144050661371822262)) (node (node (lf 43432789811215) (lf 9372026963314640552008) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802102669479) (lf 7453160223793056235534) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976533143) (lf 9076689888258703278118) (lf 122609976533143) (lf 122609976533143)) (lf 1056895)) (node (node (lf 13745439023113) (lf 1157536164304470028) (lf 13745439023113) (lf 13745439023113)) (node (lf 9371806279240076607646) (lf 891802890870751252) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587343) (lf 9076897070334237114436) (lf 17114587343) (lf 17114587343)) (lf 3457357)) (node (node (lf 270361) (lf 1157555957124677668) (lf 270361) (lf 270361)) (node (lf 50033081294923) (lf 6125057705276382412822) (lf 50033081294923) (lf 50033081294923)) (lf 69826438094895) (lf 9371720687753653223440))) (node (node (node (lf 110511187435657) (lf 9371927869829187059758) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040468655) (lf 882780298319118344) (lf 16040468655) (lf 16040468655)) (node (lf 14027399313) (lf 891802890870865956) (lf 14027399313) (lf 14027399313)) (lf 69827377979451)) (node (node (lf 927837191354310794) (lf 8043744299713359953998) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416639145) (lf 1062927584633176078) (lf 12416639145) (lf 12416639145)) (node (lf 14564384921) (lf 1098986069003108402) (lf 14564384921) (lf 14564384921)) (lf 3211535)) (node (node (lf 50031738724379) (lf 1157540562485264398) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105521) (lf 1125991174495322132) (lf 2105521) (lf 2105521)) (node (lf 1153043564894748832) (lf 9076897092324469669996) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3408241)) (node (node (lf 98967590576260) (lf 108862456250418) (lf 98967590576260) (lf 98967590576260)) (node (lf 59928551710789) (lf 8707610882799672016918) (lf 59928551710789) (lf 59928551710789)) (lf 62129856946257) (lf 9372062965723380514840))) (node (node (node (lf 13624369291) (lf 9371846809433940754486) (lf 13624369291) (lf 13624369291)) (node (lf 7583703081) (lf 1098955282677137420) (lf 7583703081) (lf 7583703081)) (node (lf 64327135043605) (lf 8781541981979301953572) (lf 64327135043605) (lf 64327135043605)) (lf 9372081034555501134042)) (node (node (lf 7674638256168252833928) (lf 9371927891819419615318) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16845856923) (lf 8707809036785230168078) (lf 16845856923) (lf 16845856923)) (node (lf 138003676356819) (lf 1062964968028782642) (lf 138003676356819) (lf 138003676356819)) (lf 3178789)) (node (node (lf 1286173) (lf 115459526115348) (lf 1286173) (lf 1286173)) (node (lf 954873085387358340) (lf 1107993268392067092) (lf 954873085387358340) (lf 954873085387358340)) (lf 16644964520) (lf 3219847)) (node (node (lf 11342766245) (lf 1157559257807093828) (lf 11342766245) (lf 11342766245)) (node (lf 1062963875027697860) (lf 8781532967083465801750) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1126035163149394130) (lf 9372026939125384740892))) (node (node (node (lf 112709673787525) (lf 9372026953419035902006) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987412501) (lf 1107962482066341900) (lf 64324987412501) (lf 64324987412501)) (node (lf 65427317907527) (lf 891803990382493734) (lf 65427317907527) (lf 65427317907527)) (lf 1153060609204256956)) (node (node (lf 30238650343447) (lf 1157515273314795528) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091037) (lf 1071939182068416532) (lf 16980091037) (lf 16980091037)) (node (lf 6241820701) (lf 9002902928456405270596) (lf 6241820701) (lf 6241820701)) (lf 3424565)) (node (node (lf 86441664369572614550765582) (lf 1157516374034399258) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 119310502125765) (lf 1071972167417741332) (lf 119310502125765) (lf 119310502125765)) (lf 68727060930637) (lf 1144021519816441908)) (node (node (lf 15772000395) (lf 1157555960211685458) (lf 15772000395) (lf 15772000395)) (node (lf 122609439695047) (lf 9224470997635414523926) (lf 122609439695047) (lf 122609439695047)) (lf 1135043461982863540) (lf 7600842279266732589100)))) (node (node (node (node (lf 1122313) (lf 7600878309163263246382) (lf 1122313) (lf 1122313)) (node (lf 15906349229) (lf 1107960283042840584) (lf 15906349229) (lf 15906349229)) (node (lf 5436448785) (lf 7748515301152875118618) (lf 5436448785) (lf 5436448785)) (lf 113643749955258445950812216)) (node (node (lf 1216014783430656015) (lf 9298086866831360507980) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 135802505322647) (lf 693632411296284686) (lf 135802505322647) (lf 135802505322647)) (node (lf 8191327264458147414166) (lf 8707809049979369701414) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105593)) (node (node (lf 101715094462601) (lf 1157559254048997388) (lf 101715094462601) (lf 101715094462601)) (node (lf 96718788214909369626001440) (lf 1071946878649925652) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778329) (lf 9076707920249398837318) (lf 778329) (lf 778329)) (lf 3318163)) (node (node (lf 1319065) (lf 1157562554194542628) (lf 1319065) (lf 1319065)) (node (lf 181425459019851) (lf 7453223278585886048278) (lf 181425459019851) (lf 181425459019851)) (lf 140203907735787) (lf 9371873810140984098832))) (node (node (node (lf 900803498022609028) (lf 9371765743541136310324) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16040452263) (lf 1062924286098292744) (lf 16040452263) (lf 16040452263)) (node (lf 120410953392339) (lf 1071946878650040356) (lf 120410953392339) (lf 120410953392339)) (lf 1702428837122097210)) (node (node (lf 26939175854089) (lf 9371909873022863589454) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416622745) (lf 1125977980355887118) (lf 12416622745) (lf 12416622745)) (node (lf 16711885001) (lf 945864778902454322) (lf 16711885001) (lf 16711885001)) (lf 3440913)) (node (node (lf 102815008792731) (lf 1157560353694859278) (lf 102815008792731) (lf 102815008792731)) (node (lf 1630403) (lf 115454224252948) (lf 1630403) (lf 1630403)) (lf 16242262210) (lf 3506545)) (node (node (lf 161631833538599) (lf 115459526115378) (lf 161631833538599) (lf 161631833538599)) (node (lf 100344827939109294114947140) (lf 891795194289471510) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16175194349) (lf 7600770212876601507868))) (node (node (node (lf 42333143965709) (lf 8043708257722201391158) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702673) (lf 738667308058443788) (lf 11879702673) (lf 11879702673)) (node (lf 134704738771155) (lf 8707773020082839044132) (lf 134704738771155) (lf 134704738771155)) (lf 9298289549712696230074)) (node (node (lf 679957) (lf 9372081014206750490710) (lf 679957) (lf 679957)) (node (lf 4094009373) (lf 8781713106670514438158) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356763) (lf 1126015363751493682) (lf 138003676356763) (lf 138003676356763)) (lf 3260711)) (node (node (lf 85837127663781805736230924) (lf 141303619682324) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 179225630408775) (lf 1062958370958917652) (lf 179225630408775) (lf 179225630408775)) (lf 16040960235) (lf 3391869)) (node (node (lf 97318121808009) (lf 1157540566243360838) (lf 97318121808009) (lf 97318121808009)) (node (lf 1062963875027648652) (lf 7453376400973216923670) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 68727597867061) (lf 9371783745845017919518))) (node (node (node (lf 95118293049477) (lf 9298077849736501100602) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702591025317) (lf 747675606019375118) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415315) (lf 1071947978161668134) (lf 135804250415315) (lf 135804250415315)) (lf 69827243663423)) (node (node (lf 5838725143) (lf 1157554855733985288) (lf 5838725143) (lf 5838725143)) (node (lf 4228309023) (lf 747682203089190932) (lf 4228309023) (lf 4228309023)) (node (lf 6376087639) (lf 9002920942854914785348) (lf 6376087639) (lf 6376087639)) (lf 3547567)) (node (node (lf 105014032031887) (lf 1157533966220705818) (lf 105014032031887) (lf 105014032031887)) (node (lf 114912455614601) (lf 1071986461069115412) (lf 114912455614601) (lf 114912455614601)) (lf 139104396091597) (lf 927853686511222860)) (node (node (lf 15772115083) (lf 1157555961956515948) (lf 15772115083) (lf 15772115083)) (node (lf 122609439694991) (lf 7748371185964799000602) (lf 122609439694991) (lf 122609439694991)) (lf 2023543) (lf 9371765739143089799212)))) (node (node (node (node (lf 1188989886728896521) (lf 9298077843139431333934) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 103915460010125) (lf 6125057697579801018376) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448525) (lf 747687701452734500) (lf 14027448525) (lf 14027448525)) (lf 136905775554777)) (node (node (lf 113811198713999) (lf 8855419052257054507084) (lf 113811198713999) (lf 113811198713999)) (node (lf 1107989974287310998) (lf 7453223274187839537166) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 9076798001593970114710) (lf 9224317884044176670758) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3350935)) (node (node (lf 972865490711134344) (lf 141296773791758) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1564833) (lf 91262820859924) (lf 1564833) (lf 1564833)) (node (lf 1827033) (lf 9224471024023693590598) (lf 1827033) (lf 1827033)) (lf 3514795)) (node (node (lf 1315079681447624741) (lf 1157536166049300518) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 129207314784459) (lf 9002749780780306956310) (lf 129207314784459) (lf 129207314784459)) (lf 140203773485263) (lf 7600770210677578252312))) (node (node (node (lf 9597722763) (lf 9150512901047276126260) (lf 9597722763) (lf 9597722763)) (node (lf 105015105872015) (lf 7748515291257270468616) (lf 105015105872015) (lf 105015105872015)) (node (lf 8929206034056162730178) (lf 7453367401470543560740) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 140204713140443)) (node (node (lf 82209907429036952849072136) (lf 9298239990318203011150) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622809) (lf 8781532962685419290638) (lf 16711622809) (lf 16711622809)) (node (lf 67626206978123) (lf 1107994367903711282) (lf 67626206978123) (lf 67626206978123)) (lf 3424537)) (node (node (lf 102815008776331) (lf 141297579147284) (lf 102815008776331) (lf 102815008776331)) (node (lf 5704884293) (lf 135247849472020) (lf 5704884293) (lf 5704884293)) (lf 958533) (lf 3408249)) (node (node (lf 12215238823) (lf 141303619682354) (lf 12215238823) (lf 12215238823)) (node (lf 130306155323595) (lf 1071939182068645910) (lf 130306155323595) (lf 130306155323595)) (lf 16174948529) (lf 9371765730346996776988))) (node (node (node (lf 1207006484530167821) (lf 9371873831031705026614) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16174686381) (lf 7748380185467472363532) (lf 16174686381) (lf 16174686381)) (node (lf 134154915848402) (lf 8707809048879858073636) (lf 134154915848402) (lf 134154915848402)) (lf 114852675792889672658419804)) (node (node (lf 417819) (lf 9372063014101892137072) (lf 417819) (lf 417819)) (node (lf 12685107373) (lf 738672804676943892) (lf 12685107373) (lf 12685107373)) (node (lf 138003407790235) (lf 1126029657402867762) (lf 138003407790235) (lf 138003407790235)) (lf 3457321)) (node (node (lf 103364831715468) (lf 1157533965952270358) (lf 103364831715468) (lf 103364831715468)) (node (lf 963883583378350274) (lf 1126008766681628692) (lf 963883583378350274) (lf 963883583378350274)) (lf 16846282987) (lf 3506557)) (node (node (lf 11342749833) (lf 1157560357452955718) (lf 11342749833) (lf 11342749833)) (node (lf 61028197556239) (lf 9224281846451064619030) (lf 61028197556239) (lf 61028197556239)) (lf 68727329169461) (lf 9371927861033094037534))) (node (node (node (lf 6346382602072256233604) (lf 9371873833230728282170) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 134153036562613) (lf 945833992576466958) (lf 134153036562613) (lf 134153036562613)) (node (lf 135804250415255) (lf 7748515307749944885286) (lf 135804250415255) (lf 135804250415255)) (lf 140204578693311)) (node (node (lf 118209782161559) (lf 141296639574028) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325087) (lf 909811792090447892) (lf 12819325087) (lf 12819325087)) (node (lf 8523603999) (lf 9002956971651933814852) (lf 8523603999) (lf 8523603999)) (lf 3293511)) (node (node (lf 122606218043535) (lf 1157555956453589018) (lf 122606218043535) (lf 122606218043535)) (node (lf 14027399365) (lf 1099009158747635732) (lf 14027399365) (lf 14027399365)) (lf 1135039063399415980) (lf 1144027568137027662)) (node (node (lf 128655344107658) (lf 1157559260625666158) (lf 128655344107658) (lf 128655344107658)) (node (lf 131405532684431) (lf 747682203894595610) (lf 131405532684431) (lf 131405532684431)) (lf 69826975031351) (lf 9298077842039919706156))))))
set_option maxRecDepth 524288 in
private def p27440 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a54439834110a615bc1c388f6909f049c18a86930d2e21c434c886f0d2a21cc346852b0a520cc4193846302b617443df861b1bde05443a085710ade1a8c3fb88530d6e0f5c03a879104a21b7e20e80c0862b245c349869710e21a6434a85290afa1b7c18a84a3094a2184427834108b937fe26589e29bfb094420e85b49ae70b5433243158dbe1a6434a89170afa15fc3498331064e35cc18a8df98f7e01f40af43158ad61a4c34b88710d3221bc34a88730d1a14a4198832d09ea0b6c3328def0eae0c5415482ab0d421f943d3872f024a16d40198419109d35ce349869710e21a5443985290ba217546b94def85b613d430d866513031cfc3ac87568dbf1a6434a89170afa15fc2b586930d2e21c443788730d1a0cc41938def0fca0aa41278df90dbe186c39f87410d421a8c3ab87310b6a146420e86650f220b6c03a89808dbf1b7c0cd86990d2a245c2be86930d2e21c429484a1094612944348861109e10e41a08dfb9ac2118a36fcdf90d261a644378def0fca093c34b8871055215ac346852906620cb436f861b0a36129c2da87a70e62049435180170dba071a6fcc6950d261a5c43885d310e537de09287a69beb14ac198832f1be91b7e349869910de093c34b887105521a5448b857d0afe15ac346852b06620cbc3a087450d461a9439886df0b6a071c20e80170f2237d603a80ce9bdf1a6434a89170afe1a4c34b887110e61dd41968deb1b5237bc41b4deb8b8e14da48bc327122e0cb434b85310d2a357c6f5402b8056001a48bc6930d2e21c434a88730ba6245c0cd856b0d261a64437869510e61a3402982210fee092c16c82070dca1b9c35086a50e5e1d7433285190b69245e6fa855b0a6215ac34986970d3221bc34a88730d1a14ac198832702be1efc27a82db0cca1d5c350872f122e17b46a58dbf0b0a214c0d084150fca093c2da4df58a621a4c34b88710d2a21cc41b85ef1bdf175c6f789169be706842a74df18d3215326f7c0530ad61a4c34b88710d3221bc34a88730d1a14a46f5819b04421fdc2c2824b05b2081c1e686e708c61a94430875d0baa13b43324deb8d261a5c438869510e60cb41938281106e37a62eb8991932237ac4ab49178d261dd4198832d064e37a448b4ded86620c9c0af498182be1efa48bc981122e1a4c193833102ba1efc0a889569bd3255c0af87bf009a001c6f48991050220dc6f5c26b137d37a6349852906620cb46b2800b10c2049407387a69bcf01340034de593c20f6c5014de3808e05326f0c6990d2a155c2be4ddf93da035c4a94ddd82e2051a6bfc041000d1b6e36d8d7f06b1376e24483649bb3011c0034dd792aa035c4f74dd592aa03544de4dd38d321a542ae857c9ba31a4c287852e827f0bfc09f81868d231a4425084f70a390d9619b83649b87109c6e14daf8a461a4c6d74dcf8642148c0c3413b8276001a6e6c0410105372e0ca815a9b930cec24b4dc7832a0b8417d83329b8b171429b4dc386820e2a485c3350842140c6d9852f073212c41a849099212242c1994dc18b920a7a6dfc34107a136f62b185a49b6710846d9852e9b770e641e94db9866a0d3a6dbc33506a136d62e1860e9b670dbc2024db1866e001a6d7c405081615842d2499783720a6a388c51f08091ba62788575040e0eec374871f0e21241e2ac8582920b096c17281a1120e24141994995932a265c19946ef832e368c29483328d8b055c13a86c50e861bba6d6c5c90a6d36ae2b385369b530684172827c823b065c08e4181832606026d3c5590a6d369629c8c569b47065c0914da183260bfc0c046af8d5e1d3c3824d9f866a14da3a9c7170ea5367629c8a689b3702646cccd8f0df5365e36987049b2b15a429b4d938ac614da6c8c0990daa363e39d86b09b1b0ce42b483aa9b171c141c9469d8abe14da347c6b10d3a1b540d9435f866e0d7a33cc68f0cf136263ac872e9b0f1a6434a8693118a162c45f4d858a56001c006800907ad360e19783270026004411249738b9625ca368c7170dfd1b3e36786d09a6700fc6994d519aa20d5a34fc69f0db5360636d835b1aff1a7c3804d7d8e9e1aba6bdc489021935e634c86970a9a153c1b381c106ae06cc6bbc6ff0e2e1b6269dcd3b06ad1a6e37c869b0e0a0e5a383c73b0e0d35d62a189909ae7117c4304d6b8d321a546b54d71867200441e283509adf1a6434a8d6e90b3163c2c588589adf084c2bf486d8d321a5c349887110da162442d4d6d86e215326b5c3c30af935a611481b69a67004400349738d2e1a4c19683210c1a183c245829a928b34cc4b980d31289359e07489569acb14a400984629ac71b4c375474b850a25a2367c74b0d9d358634b8695065a0c9c6afc27b0bdd35764bf80df1379356e061803f015520c62fe88c28fe71a6434a88310fe5356638b87089aaf0f6c6aac3971aa70d6c6a8cd470e09353e29d89cc9a9b1a5c34984870c19352e34c86970a9920c634c86950ae615d441849c78a76271a3f9c7f30ade1fc2417c539140920b634c8693105a20bc2c4839680bf08141d9815100bd352601f80069a8f1d3c37c4d4592fe279c26389ee917322f42c588b89a8714cc2988d418912111a69fc53913ed34f62b9857511b134ee1b3854c8da71d3c3694d3987b60d6a69bc6990d2608dc2d24d3581c6036c4d0829912c534ce06a80df127d) (q (ReplayFast.packedGroup 6 0x9ea0b4c68d0ae205a42a189ca826f005c196832f02721a4c10387e703c600046e98695115a1a64453852b06620c9c11280cf10021e4c2b8891500aa02cc3e3893102ba08d40fc8137014d081e34b81c1040d04e609c8860840f1a642a741398d2e1a6409c854c82d71a5c34a85290bde17d42e3845c82d3092c2b882d9040e16d46c486e4827320dc029819b0d261a544568699114e05a400b80310f260644128841d01821ad435086e5027220ec0d088010ae20b6410341398d2605a401987a900621e4c34b88ab0d2a22b42eb813882d320dc00786930ef21a5c4558695115a0cc419381690bae20ec0d0816b1afe056a0b5c52b06620cbc0448087007e03320b4c837001e014c0cd86970d2622ac34a88ad0a5614a4198832f065a05a43c980cd007e05ac3e3808709ea0b6c0d0883b054e09cc072885e84e70634362416b8a560cbc19880cd011620dc029819b1ba61a4c34a88ad0d32229c3468529065a0c9c0388801049615c416c88e911ee081c37186e70d521a94364875d024a254c0ad86650f52043c093851512ca05ac0b887dc82d320dc0078331064e02c40b481a10112020c020815a82d31a4c2948331065a20ec42f81398d2e1a4c45582a70d2a22b416a8699114e09440c88837001e066c3468331064e129c0b480e50f8e056c69b86a10dda1d5c1398139062e1bd435187410c3504e63498695115a1a3417987dd026e04e443c88a3058613ac33042f38d261de4179813b10f134de34b869311560a9c48bc68d04eb1cfc30d41698d2e1a4c45584a7054e1a5445682d50d32229c20e8251032220dc029819b0d1a148c198832104ea1bb435086b50d7a1bcc05e8111062e022c076816903121f72438c5631a6d21be2958331065e00c406748378d260cc41938861106e057c3e34869859e2512430c6990d2e153a42fc1250f5120de34988371076374c34a88ad0d32229c2958331065e06840d281df1002033c0a78792909f1a6434b81cf0a9d20de6e986970d2622ac34a88ad0d320cb419082690bae20dc4fc85ef1376170c2a789fb039e1fde3fb89a2906f1a4c34a88ad0d3215b445347f7853a1f9614381668fab1a5c34988ab0d2a22b419683270ba2175c3dfc28110751e4636187590d791dd62e882808e1f129c6f7433f865e0c9c19f81a70012089219fc52b06620cbc003833f034200e4030804901950cfe1978327008608920a7c14f040615c402a808912290c5634c86970a9e00cc2a64313801e001a0b3cd4b062a1a4c34b88710d3221bc34a88730eea059c429856f062621842ea89f90b620cfc4e545b18d2e1a5419683270bea0d44009827a86271efc19e86930d3221bc0b38853082a1a54439856f09e21a5c438868d065a0c9c2d8805307761c3438786a10d4a1cbc3ae85b50626092c12786650fee1f942e885d7106e1b7e0d082808b631a4c0b388530b62005c2958331065e033c36f87908f7f16c400b85290a560e2c349869910de1a54439816710a615bc18a8331065a254c092845d0f4e043c4b284890211059e0b383150f7e27e43ea83150d261a5c34a85290a4621842f685c30b8e27ec4f6884f13960dc44ec849508d221a2427c44b12a51f5618a81670f7e27e42d880170d261dd4295852906620cb41a08dc3079e254c092845d0f4e171c087853712ca0e6c6ed47bf8d261a5c438869510e614a42e885d510c213b61a0846282cf16c400b83150d261a64437869510e614ac29485711c061fdc6fa879109da0f5c029807d0f7e1f54430884f10be059a427c5b1002e1a4c34b88710a520cc419684a71bed059e34a869310e60b6c27a869910de107412881910d2e21c4346833102cd1f5634a869310e60b6c27a869910de107412881910d2e21c434683310baa128c0b3c61b0e7e1d0435086a30d861adc38d8155017a147409381670116373c3ea44ed8d261a64437869510e615c43fb8e030b62005c34b88710d1a14a4198832d064e0cf41a088610baa128c276861b0e7e1a843898453024a1e9c0738df88dbf1a4c34c886f0d2a21cc2b78315122a015c6f687be8dbb013c00345b1862a1a4c34b88710d3221bc34a88730eea14ac2d885710ade1fdc4298e030dbe245c1e783d7008a014c03a807d0f221efc0c8825109ea0b6c36e86b50d421b0c0aa8157109e129c3d38d851c01380e349869710e214a4198832d055638246fb406980d2001a36fc6930d2e21c443084a30d2a21cc2ea869910de16c42b788530ae21fdc18a868d065e0c9c30d87410d461adc36f8df511f21e4412885f50dba37ce6f982248dbf1a4c34b887110c2128c34a88730baa1a3430d87410d461adc34c886f0b6215bc42985710fee0c542958e030dba0e1c1eb46dd80a601d43c881910dbd16c618a86930d2e21c434c886f0d2a21cc34688f706fa0e1c70185b10e621a8c3a08e090dba21842ea84a30c351b76349869710e20c5447b8e0906fa0e1c34c886f1c0616c439886a30dba272c70384a70f4e00cc3f28543038d382615482ab0fca00cc3d34e07862a23dc1be83870d261a644378e030b621cc435187410d2e21c434685291c0b186c42fc5d108c516c618a86930d3221bc346852b0a4616d42d88415082210742c3885310be1e441eb80c30815380e12782510fca00c43c84e018a520cc41968124922f0c54349869910de) (ReplayFast.packedGroup 6 0x13d40c6869711be1a342ea84a30cca15ac051815708a6015c19e83d7026d028e34c86930a520cc419680e7014502d634986990a560cbc1988163019e1e64294832d11d6006c051c1250f59028634986990a560cbc1988163019e1e6401686a10d861a5447082db09ea063405083410272015c0aa81271289028642786930d3214ac197833102c6033c3cc802d0d421d5c34a88e109ea1a5c46f868d0a520e2c2a780a100aa015c408813703420f5c423856b0f8502862948331065a2404092845d08c612243718108805b1a54349869911c20b6c0c681630d2e237c346852b0a520cc419786bd0e7e02d4423802d0f5a129c15581130222005c07380cf118e1e6400c801b0fd6223c050819b0342204402a8e0504920cf41a08139082e1ba2050c68d065a0c9c051402d8a520cc4196812102c61a4c34b86990a560cc419780a10f32033c016802f0aa9028634986970d32237c05b88d301fa028415481410fd502863498699016a211c05b88d30de6063434a86930d32238416d868d0e7e1a5c46f84a101fa0c5c38c852906620cb419381250282028400580a38502174430d40a186620cb4294812501621a4c34c87870072001c34986970d32237c250869511c213d40c681630d1a14ac29180a10fc213f417c851d1066105c209813711820e84051839d06e61012050c6990d26148c19880fb02ce0bc417a888b1066028409f414186620cb42948125002e1a4c34b869911be128438c86b50d2a238427a818d0f0e1a340198027111e106c28e8691017e13f446d808b0fc2373c0a0800681fb1a6434987870a520cc4196824d0492091c3f588111066079c0928027000d02de34986990de61a5447082db031a1a5c46f868d01fa03fc3f08167054a0bdc18b86930d321a5c2948331065a049405b82a70f3200b42aa42a78d321a4c3c3824d0492091c3f588111066009c0f38006816f1a64349802f00661e6412687ea816b1bcc36586bd0d2a1a4c34c88e105b606340b1869711be1a342958331065e0a9c27587ad1156145c25084a511a6223c3fb80fd01fe1f840b382f7062e05bc04580cb0f3202dc34c86930a520cb4188824d016a1fac0b780330fc203f46d140b78d261a6434b88df1156129444784a111a6145c35e84eb0f5a0a9c37986cb0d2a238416d818d02c61a3448080fd01fe1f840b382f7062e05bc12680b70fd600cc47548ab8d261a6434b88df054e1a5447085d7122d217e346861a89d70a9c0c684a701ca04420b1c6950d261a64470869711be014c42f87ad031e129c15588ab108e058c4728331064e056c349869909d61e1c6bf4d379afe0cc4193815a82c71a64349885f0f5a359c3f088ab108e13ac3c38331064e001c01f80411a6e039449f8163123d1e4e0c78792915722ac1968327109e09ea6d7c6970d2636d26c4c6970d2a11642e385ec89d71a4c34c885f0f5a0cb4193800f002213ac6b9c27b02d513ae34a86930d32238434b88df0a520cb419384ea9acf1d7434c86930d2a23843c3869711be0cb41938007001e004413d88470bae05ac4c847d58faa2772472c7cf09ea03940ab879102211d76198803f0eb922ae34c86930f0e2394455800684eb1a8413a4d3782b61f3a474c32d064e0a02472c6990d2e0cbc196800f0012078c2a744eb88c60a0446384eb108d22ae0208944914f0df42a648a38d321a4c6de48798d321a4c2958daf0b51217e40086990d261e1c41bc043000d20062948331065a002409247f786620cb4294812087431a64349852b06620cbc19383d10742012c027839d11b6032c0ae8dcf11821e643e787e1011e04ac49047e78556185c08a87dd8e8e1c7c36047d591f20da44e747c78096001a0abc2db02ad103e34c8693082a103c46047c38bae35ca3dfc3690f851ea634c86950afd176634a869313f21a5c47185d911951e4e08a879102ad1ce63a787388ef325944dd832d06420a7c4fd828902cd1d760208dce8dc71a5c349832d06420a6c14e85c309261832030c061000d1aa634c86950d261aa437188e08e97150c4c64749937627ec19683210fed1bd606787988ddb27441d789e88dcf1ebc2fe87aa8dcb1a5c34a869311c617f446b46e38ae62052354c6990d261aa2364c9c10e9626a2362c6990d2e1552354c56f0aea2042352c6990d2e14ac294838b0a991456168820089d7175c6b341398d321a4c4538695115a15b46e989bb0272263434982f3107609ac4a942f3865a0c9c13d42d5870e0d320a7c6990d2e07542a74137826e04e46e986990d26229c34a88ad064e0cbc112880105aa1e4c0a78ded0f8d0b56349832f026e1de429583310587032c0b4c049000d04de09c8dd30d261a544568699114e1a5c198832f064e04dc0b48225100215c448a88f702be1f1c02a879304e7008c012855482d304dc09c8dd30d2e1a4c4558695115a1a64453868d0a520cc4196805300121f5447b88e5024a15c43d48801094e0aac036861b0f261d24128841d01821a9c35d41378272374c34b869311561a544568699114e1a342948331065a0c9c00b8137024a1ea425382ab02d21e4c036806b10021f1c2b889531bde03942e887be82d31a5c34988ab06620cb400b8529026e04943d4801100a6374c34a88ad0d32229c20e8169100201dc3e38273107605ac2eb80e512ad09ce1938139065a))) (q (q (ReplayFast.packedGroup 6 0x63434685290a4617446c486650eae1a8438c873f0c2e17dc24c88d308da11c448988f501761472051c0a10d2a1a4c34c88e102c61a5c46f868d0a5603f43d684a7055603c42e880a3026e0f4c2b58dee8147063434a86930d32238427a82db002e028c46380b5028205540b187870a560cc4197832700ae016c3cc88110196055c112824980920596005800682af0eb46e940f18d2a1a4c34c88e109ea0b6c00b80a3118e02d407e87ad0d2e237c25382ab01e20394423832d064e09fa0a0c6930d32005c05188c701fa1eb434a88e109ea0b6c05a869711be129c15580f101ca211c19683270282174413f41418d861a8439f86930d3203f43d6869711be129c155885e81f725e41d9890281e306340a040b5814200b407686990d2614a42918331065a0c8409381850fc204a4095888b11b6139c32680fa8147028401680ed0d2a1a4c34c88e105b613d434b88df0d1a14a42918331065a0c842ea84a30146049c0c287e10256236c27384e30c5610cc330875b0d461c5422880e701e1028e34986970d32237c34a88e1005a03b416d84f50a520cc41968156814300b407686950d261a6447082db09ea1a5c46f852906620cb40508127016a005c05188c702af03c4251818d0556039c0a0c1150f22054a051c0b501421a6434980a311b6136c027852908ba1a64349878701df003400340b7811e24c205ac6990d2602dc05a88c6816f1a4c34b869911be0cbc1908327065a00b407686ef0f5a0aac253869511c21a342ea8275016d02d634986990142013c3c380070d261a641978321064e0cb401680ed0dde1eb4295833102c6033c3cc80a10146236c26d80ef111e1b1400d88eb00aa015c4088137034602d4477854311e103be294834508b9028e34c8693014613dc469802d01da14a429184f911820c8419884fb0fc206241f984970142029424e85cb0f0e12f4222804f0ad207f41d480ef04260f0c6fd40ef8142013c0b186990d261e1c29583a907ae02d400340a38142049c2b480ef005a03b40b186990d2614a4198832d024223fc05187ac81df00b407686990d261e1c2948331065a0c9c09087ad01ca039c42388c704fe179c29b40a1805a03b434c86950d26148c198832d064206143f080a111b604ac07e87ad01de059c0a089850aca370432741418d2a1a4c34c88e1064e0c84315863105a2222a051c6930d2e1a6446f82ab094e1a5447082db09ea06340b1868d0a560cc419781530d861a8435e8719022a147400b80bb0de9028601680ed0d261a642948331065a03c43498699014615a405088c701ce24fa051c6930d321e1c02880a3000d03f601680ed0fed03ee05080f182421eb2050c6930d320c84291802d01da0cc40c287e10f0e14a407880ef11a6059c21b80a1093102e64c0861681471a4c34c83210a4600b40768331030a1f840b2818d0d2a238434b88df0d1a14a419680b901f6231c2ea84a30242028c3d6801701de039c3f381670bee0a7a07dc6930d320c8429180ed066206143f086970d2a14a4196832702421eb407888d3086e139424c845f0b92357a05cc02d01da1a64349852906620cb4005801302421eb407888d30146231c21b845c81471a4c34b869911be0cc4196802d01da14a409087ad055614ac1978163019e1e6434a88e105b6063434680b701461a8447f88ed0de602e418b40b58d321a4c0068343068e223c46380a301f502863048536805b1a54349869911c20b6c27a869711be1a341968327005a1a843ab80a1016a15ac3e186650eea211a05ac0fd005a1a840b186990d261e1c29583d707a605040288d85016e02d44638341111d0506349869902c60c9c19780a1044a204429580fd07a61e1c19880550f32055c06740fd8142058c34c8693065e0c9c09c8dd3044a2044354805b1229028601686a10eae1c3434a86930d32238416d84f502c61e1c34b88df0d1a14ac294852306620cbc050800b01fa05042b586650cc617442ea862b118e092409c857d1bc2156c231833d06e6100c460840f076e0eec1c7805711b61e642738dd90195092634c86930d2a238434b88df05b600b4350875709ea1a340a0856b0cca175446385d101fa14a4276414181421a4c34c81630f0e14ac0a083d302af01446c241418142002c09c814102ae028409c800b0d261a640b18787065e0cb41938321121224541d7890f048f0144003414182c61a6434987870a560cc419780570281055e050838701f905061618798827f1aa409c40fd8142077c36240a1805a1a8436186950d261a6447084f5031a058c34b88df0a560cc419780cf0f3203f42e885d7108e04fc0ab80551022068436286930d3200b435080b70142231a09fc6990d2602dc463852b065e0cc40b180cf0f321c3434a88e109ea14a4196813f024a118c3d6833d068204e402b841702820eea07ec6990d2600b435080b7118e1d5c361869511c20b6c27a868d0cca15ac07e80a1027d050635488eb034200643f5413f8d261a64198832d0a5204943d680e5108e14ac1978163019e1e6444786c5016a068402a881081fb1a4c34c852b065e0cc40b180cf0f321a5447084f5031a055c02b813707ae0d0444780fb8d261a64295832f0662058c06787990a520cb409288ed00361eb205bc6930d3214ac197833102c6033c3cc87570e261b0c34a88e105b6) (ReplayFast.packedGroup 6 0xcc4004815f0fa6063400580170ba21a5c471802d0d1a0cbc01480250f621e6c15584a704a2107430d87410e861adc39880c11bfa016e02a856b044a205202cc5d10d2a1a4c34b88e30d1a0cc42958529065a0c9c09287b11a96016c07681a7017205ac1c580590176003c13d40bb8d261a543d88789066214a41938d7f02b61f4c07388cb08ba1224003875d020902e634a86930d2e238c198832d0a5204943d884a705561744346861b0e8e1c7c360818f00b603b40898d4b0e821d0c38d873f0eb21c343c4852b065e0c9c19e8d89025202e41a088ad02ae057c06787d30f3613ac00c805710921fb405d80f082af00b420a86950d261e2434683310a460c9c0298d7f02b61f4c279851d07720e3427188dd0982130c4bd40b98d2a1a4c3c48d4b02521a342e88331065a14a409287b10d2e238c02d80ed034e0c9c465835101ce1f4c0af8067017104a61a183450b61016e6a586950d261a5c47185d106620cb429481250f620aac34684a70c361d043a1873102520dc4430805b06ba2314016841102d61a5434987890d1a14ac2948523065a0c9c190827b039e068414d88151b5e092c24c85b50b8e15ac3548537115a15a41e7405b8d261a54198832d0a5204943d8869700b504a66a586950d260cc41968529024a1ec4295838b1b1204a20a9c6970d261832094c5290a46125c34b869300b7016c2e1860c80b71a54349832d0642016a07ec3b507ae22b207dc2a905561fb401987b080b70a7c02d40b58b8e358202dc15710e5016605a80fb01fa0cdc34c86950d2614ac198832f064e057c02c81290272161407880a30196033c0b880070d26028c006802100b604ce2448104825302e409940f18d321a54078813881731a5c34a832d064e001c1a3801304f617d202cc0b5064e0cc40af812900b202e40b3832d064204cc14f85c30d2e1a542f683411be10166198832d0a520484193815f0d321a54349852b065e04e42c286a912a6259448a805900b6054c06788f7021e1e2a0a9c337001a0dcc1a6405b8d5227b44a986930a5211744e5844b0f92016c4044129816a03ec07e86990d2a148c19883211b1204cc09c85850d5224544e583b113ca136c0a38275031102e605a82831b5e02e46c4813302721aa434a8699025204ce29583d107ae156c3d441298b0a1de205cc2831b5e0cc4196852902420c9c0af80b50ba200b434b86930a46126405c815702a615c409987d102521f2a0a9c6970d26204c40581298bfa04a2099c2831b5e14a429184990ba202d4193833102be0cb409080b902ae063c07d8127066e1a6434b86950d261a34099815311aa039c07988c912ca11742c2834106c5055e34a86930dca04a446b41338d1a055a05cc02d0d2e1a54349868d0f421e743d787b10f5604cc16c84f5054a15c425080b90cc9069e0c782ab094e04443ee861a82a713d416d866502a61d7c38f86c682af0aac38741559382038c4f941418b8614da05ac0fd066e02d4097800682671a5c34986e6825f069c009816a825303cc4b440b5816a0cdc34b8695065a0c9c13d85f502d60d1c00340fb864e0c8407d82d101f60cdc2e2812f0b8a18ac2e88337025200b409c8415064e0cc40ae86990d2a1a4c34685850d52055c3e987bb09e2197c1258140825f14ac09481551b2a0f4a094c1ed0a6d03ee193833102ba03f419b869305ee0bd4188853103fe080407d831702520a9c109812e825304a43e687c102661ee218bc3370a560cc46e780a504ea0d841e88343000d0a9e34c869712da15341b882a6825f0cdc07e82f705ea0c4429880fb040207fc295832f064e0c841e982251b1a09d41f8884f048904a609487d70256222207dc3270662057401686990d2a1a4c09c83a90afa0c5c0ab856f025e03ea18bc02d0d2a1a4c3e987cd0f8218c42b789fc86230bdc17a832706620574349852b058615742b483d302720c44354897d02ae27f44f284cb0f990c46161855d0d2e1a542f783270d320cbc6f9412f91ba04bc44642f78d2a1a4c2e285670ca10bd629184e70ad21394178c5c705870cdc29b42a78a8625d213ac3370d2e1a5429583f3074a0eac298855b06c217b41a083d6849b0cdc2e38d4081fb012407e41638d4e1b3207ec04d01fa0144295832f0662032c193815d0d2605541e981390d52055c48a80590f19055e4be891502a2254a0aac6990d2a15742bf41418eae1a8439785b481fb14ac291805103ce228c20480fc826f0dcc01c4129825e04a43ef40fd866e1a6434b854f06c20dc429583d1016a06840b540b5865e0c9c05a40a380b21e3402d878e80b3015c02c87ba81430cdc1b8834e805b1a643498331064e058c016815f0f9d00b60b186930d3214ac198832f065a0c9c190802d01da028c06786ef0f321eb4050813900ae23ac08788fe81e31614354891481770cbc19381a1016b374c11240a18d261a5c34c88df065e0c84193832d005a03b405186ef0f5a14ac1988163019e1e64050869511c202d405d85d50bae231c4238dbf111e1b1400d88eb00aa1b7c40840bb8a56058c05083d30ad61a4c34b869911be0cbc1908327065a00b407680a30dde1eb415584a70d2a23843468dee816b14ac0b180a107a20f4c2b586930d2e1a6446f832f06420c9c196802d01da028c37787ad0556129c19880cf0f321a5447082db09ea)) (q (ReplayFast.packedGroup 6 0x225a060c2eb011902f612e80ca8177356439540b9884e14ba046c19502bd016600682d480ab14841e9402f89561424210852e805309b41388b32803701141d24019864e0cb429483310d261a543c480290032006c024802f08c6023402a88cb02be1f4c075884902ca0a0202ac019005e012400d80290d2a1a4c3c48957000e002c05e402f803600a434a86930d2e238c198852b0a520cbc193808d019e1e6c0c8805901da38043d882ab094e01543a186bf0222118c0af802e80b31a5c34c854f0d261a54198832d0a52048c3d880190d2e238c34684a7055601543a187410c3217dc30d80490f1202e402c800681730cbc196832103c608d414f81be80b300a434a86930d2e238c0d28d650175015634986950a560cbc198808d019e1e6c00d802d03220064045868d0d6e1cc402c80551bf902363498695011a006401f80b8811b006c004800f011902fe2e486508037006400d8049017d006e01486950d261a5c47183310a5614a4197832d064e0034008801302be033c14081250fa61e6c42487b101ca255c47685db0036232c1a28890817f1a5434980b98f12001a05bc6db0369023e11a8200805f232c07387d2803300640178d4b06fa0dc4046c0290d2a1a4c1988529065a0c9c1408125017a118c42487b112ae03a44654089820601340c3406786e2352a02dc5cb02a5015e2ae8d6e80ab014c34a86930a5615ac6f683d70fa6015c4564019805e1a5434986970d320cc4295832f00321e6c45380cc803300bc00c837d0032002c05881df0071006601780290d2a1a4c34b88e30a520cb4193801900a6003c02a889100b6255c1b884631196176c13f884880cb172c6a6405b8d2a1a4c029805511220cc41968529024a1ec40178029017e1f4c07388cb06e2118a02ac6930d2a0cc41968529024a1ec4014869711c600b400d80c111f2044c47640198d261a54198832d0a5204943d8819b00520c9c0af80670fa6039c07288cb1092118c00c8055102a06844304019867a1a54349869711c600b4196832111d6030400c88910fda0d0448280f0805f1a543498789066214ac294832f065a0c9c01780cd0f360194044812502be1ec43e9806701ce02e44658d4b1b8622b44278057000e016c07881e710f1022603286930d2a14ac1978331005e03343cd8529065a0c9c092815f0f621f4c05b80130172019e47f88ed0166247a032c02f0d2a1a4c3c483310a460c8403287e3030e019c6bf4081878a011404040658d2a1a4c03287d300a614ac1978331005e03343cd869711c600b4294832d024a1ec403380b7067a030444880fb00321fb4044891f1296023404781291af22554438894081f700bc34986950a560cbc19880cd0f3601943e980b70a5200b434b88e300a60cb409287b1067a030444880670d3223b4044854e8183129c20e82510322006c060836b0d761bdc38140b78d261a54198832d0a5204943d880290a560e2c23188911196006c07388ec80cf00a434a86930a5614a4008800f071602f43ea889080cb00a434a86930f1214a405b87e300ca019c00340b780521a543498789066214a42918321030e35fc033c01100f201dc231824b1029019634986950a560cbc198802f019a1e6c01686990a4601140328067080a20542c288ad118a15cc05b40bf8d2a1a4c3c48d36811300a434a8693065a0c9c3e980e701ca232c42483410502068404440b980521a543498331065a0c9c0af82810fa60394424402f8d2a1a4c34b88e31a9603ec6a58157070e056c3498695005e1e6c0c8801701721c7c35c80bf018203f439987350e8a1a5c471868d040e1fb401981df0f62129c05e861a81fb014c01686950d261a3429585b30b6a04a42b580fd138902e63498695005e1e6c6a5838702b6055c00b869711c600b434686e10e6e16cc2c3805b036207543f682a9038900be6a5838702ae005c01486950d261a5c47183310a560cbc0658031005e014c3f687b10552063c25380b9034e232c125881500e21f4c073818d022a0b4c36088490e3e23a4370819b038d092e3498695115a00a40168699040615cc2c285d8834f00a4294846281731a54349869711c6129c02980290a5201d403988150fa60b5c05c818d81ce13bc3c9415b802e00a434a86930d2e238c01683310a5614a4197851b0a32107420a879b115a032c018802f00ea01cc02987ed0f6220543e982a905ae1e4c07380b882af00b434a8693049e09443f680310f3504a634a86930a56148c2c383e108162312089c0290d2a1a4c294833d089e02e202dc52b0a460cbc190805a817b00a434a86930d2e238c294832d064e0a0423180bb9092176c46540b988c6232a02dc40b048a1a5434988c5005a20d42c6805a812323cc059890c80b71a5434988c50d3220d42d4809112650166128841d017900a62e886950d261a5c47186990d1a0cc419380590052352c05c815f0fa602ec3d882ab094e186c3a087430d6e1cc402d886f0a9d016e0c68017005a1a54349868d065e0c9c3cd803504a210746fe81df00b6030205dc31500b102e601486950d261e2441b402980b2005c2e886950d261a5c4718789005a1a643468331064e0034004816b02be1f4c0c680291122155420c84a5004e008c3d8879b0556094430d87410e861adc39880c11bfa01542b5833f102900a634a8693064e) (ReplayFast.packedGroup 6 0x13b41f084c3083308a46bc418d8a52148c24a804908a20ce423885290a4612541528699065a0c846eb829d031a26ac4e18a0909820a1c0b3841910c50636190832d053a0a942948523092a375c2288049064e193415484e505a21afc0c684c31b1a1b2611383d91af11936190832d053a09d432681668cc72184304c0070a9a17f62958529005617f2228c2a50a56148c193832108061144047866305a1114629182ab89c214ac1528403065a0c846eb829d0556105e4d589c314120a1c22842ab86420cb414e8609082e0f6c4f482ab1369105e2948523092a105c16a82a912891b1e4f4846913c51b161cb89b48d87012411a80ae811f012404746c18d2a26e44df89b51376131432e88ba8d7f054c35ec05104011aee19c83ab028602ba35cc64b0a6d11c611a8201064e0c8423882d08d6f159c35846618a46138c2948495065a0c8414f82d505ea22bc4f989e9098e260a207c52b054a148c20186950d260cc41978049046a02ac33181bb09c6103c2b3864f03fa14d4330440f8a56148c20189eb1bca148c2718529092a27ac4fa84c1081e261235ac2a51bad1ace29582a50a46100c294832d064226944d4899f13560f6c2b3829d05ea125419d86b18b9a14da17ac5190d2e1a4c17a46a98c721d4c38446918d2622dc339869113d11a9e2ae821903fd1a8e25183db12591a8621e85368d23105c332c35b097a1a6a331c32d064213e4319829e8cc3001c036865f8046033a326c67302a911c61968321046a13e414f817108e2001a319c04d046a0712125c52b054a148c201862b064e0c8420b818d094604441ed82d1125a27a402682350ce6092a304c5230c56138429484950986267c1ed841689f308d40df445182ce280c34c86970a56148c20189eb10b2379427c441b844e0712153c00701520a0614081578206182408240bf8d2a1a4c05f41538a4618ac270852b054a100c09584a307b626d44968049054e148c31584e10d2611444bc841b058a1624444412b8256055c0a946318d2a1a4c3bd877d0c5a1dfa0a9c6950d26054a30dc9bd050e280230cc049015d185e05980968bfb0d0c1c545e78a8214e44c48d6f13b1176e34b86930a52148c19683210536125c30942a5854a14ac34986990ac6168c29185a5047a1014028833907b221c434b85db124a26742fe84db0a9a0d9c1ab86fb0e761ac42f3822703ca05340b080988bfb21c42ed85fb9342038c4cc45e78d321a5429b857f0b8e268c29c89a68bb71a4c34c85630b46169411383d91af226c406a894a8b671a5434982cf09e61952152c8710b660a9218ac315024916ce34986990ac6169411385a307b235e42d945d9850611940c845b5867214da2d9c9b101be25da2d8cd91036d163638b86b28b0b11cc1ad451b935208a450045198d2e1a4c28c883102cd14662fc85ff10b5145e198852b065e033400480ca89f313e40c844fd89b60eaa27dc8170d2e1a4c41485fb104913e62fc885a89ef1ca439e44f58e521d42279c4df12890bd617a88b689db022c190832f048a148c295840b0a5212541b58dd707c2071a260c9e109822822261c4ed1351128e26184a313b513c61988529065a002c277c125020913b64ce8469134113ae339865d0031130e1ef83e113a9130623489f4894b148c295808b0816280c4ed89e7094a129e1ee8416894b276c23489ee89470f744f34471820a0a04053445380da0892127c171049e02a2228c4511bfe25ea228c4c9098a25e2169c2d31271056e0ad81570d2a059c0ad862f10d5106e34c8695005a236431788868833162c2c48190882f1a5434988b5116e18b4457418d8d2a1a4c0c68157110a18b4441441593de11ac4b3433f867e0d6a209c3110df5104639d8724881f131c45743b58d321a4c50089e913e60f6c26283b4827f27a44f28673027d0eee29c89fc87730eb42be43b789960e5a1dac8b91045063634a8693031a22021d0c53913e10a0640083310a560cbc140439d937a036c4b3438f9382036c4b4436b86420cb414e89db13c2277c4ce82ab13610d06143835b13860cfe37d83178ce60c4639d87250b290946190832d053a059c16c867304a10b664e080df13050b5e500847312cd0b5616a82d913bd0b5616b82d4838f1a6434981c710410bd642a85fb11650b6e34c869711a217ec43142d993ae11b44af42d788d211cc4b1427584ea2564364828913310b564f9846b12d10b4e190832d053a24cc492893712520aae33987e4855305c408642a782e20532152c96f01be2662140c021019d09d6364828705162572128c98501be270a127c3310a520cb408180210249092e4f489d50d2614a429181c512c21274239882a840f19cc2ca41c7916e162c45841c582e202ba0d3c7050b2a06863a78722832336040db418f93420a1c4dc418d919a18bc467415b8d2a059c425862d1099055e31986310031054e09588bd0c5e22ea095c6950d2621ec43f862d10f904a634a813910ee18b443a41158fe216243f74113850606da088c58f0b1a00b207ec97f0996280a07dc9e113fa0f741d988930f8a04ac3ec40f1865e0cb4193832113c227f44ca83dd076608143fc40eb8a560f4c29184e70d321a5447e892d124224e449884cb0766039a074c6970d2600642e988c281cf228444f85710ff5039609c86990d2a22542c487f90ae2)))) (q (q (ReplayFast.packedGroup 6 0x67617a89a90a3635e20c6c61b1349057e34a816710ba18b442b415386420cb414e8416821714ac1528523080600c419d8529065a0c84024829d017e139c085849d031a0c84196829d05520e7205fc321065a0a74024852b054a148c2018031067614a405f815f02a60636190832d053a0aa41c7827505ea059c1ed867313d5057e29582a50a46100c02480bf02be0c8419382d1033a094414389ab031a267a0ceca0913d206361ed812a82bf0c84196829d064e270c4cc89c1136a19cc1ed81670a3204ac13a834108360b4205fc321065a0a74024852b054a148c2018031067614a419389a51406186c0ad82d1017e054e24e810b849e001a05fc33b0d2e1a5422382a90b8e0b5c4ff88650ba6219a018c6950d26148c01885670216172405f864f059e16d4271410b8062054c08585670bce053c35289dd02ab0cd46e2410b8062159c0a9884f054a14ac291810b0672014435a815f08160e9c261815507c2248c29e893082ab042c018856706720144291852b054a057c20583ab02a6055435c85670d321a5c10081b90a9d05560af85230a560a942058529092a0bd40aa415f8216014419c80310ace054c11a808f037607f435c81d50672213c19783270752130c35283c50449042e0a9884f0a52148c24a80310ace18ac15286990d2e14ac201840f0d6a1a8c08584e3009a0b3c17b82010a9e06e417a815682170a940a980310c56159c20786b50d4614ac2918403109e14a424a86990d2e1a5434983310642195432782cf0b8a061c330854f029e042c0dc81c7076a11a40abca050a82264a085c3310a520cb4092810a82a714a429184950062159c152852b065a0c8414e815313b626c44ef899d050e25140b385b308060bd443685890bf20b6a0a9c153006213cc2b386950d2621a432a41538062159c190832d053a14a429184950c560a9434c8697065e1acc4a2804d059e0804122854d0a9e0aa41b381c105aa09d405b40318062275c07189b080631a6434b86930a52148c01885310ad215342a784e106ce07040ab860d0c1e119424b810105060a640af8153016e26aa0a9c2a502a6375a0afc6970d32153c2a68533066214ac2948327064207dc168802b000e051c1c5801102bd055e0ab80310ad20674152845102af14ac1528523006215a420186970d32153c2a685330a621a4c294804902ae18343078497020200ac0548007071600444374157809214ac1528523006215a420186970d32153c2a68533031a053c11a81570d49063629180310ad20aaa018c2a50d321a5c2958523031a00c4140840b04960ce402883a7062a0a6430481bc862b130c028884f0d321a5c34985290a460cbc19683270642125c309854f029e1a944cb83c5054f08940fe424b84961a640c68031054e0a6442781bf1b5e148c270852b054a0a042058695062a1a8c0a981e50afe1b0407183b5931615044f84315864e0cb413e89bd13de279c49989ff131e13141ee826d10790a9e29184e10a560a940c680310502102c34c86970d2614a41968321092e184c2a6854f06ce07044cb82a7140627d44b586a308d6071a153c6970d2614a429184970c2614ac20583150d46071c1ab86ff0e2e1b6415389b908d6257218ac9e7126610542534281909e0a9434c86970d2614ac2948523065e0c9c024823509f206ec0fe829903aa125c30685350a9a1a9414084031ad634cc1124281846a06ec0248157815634cc4374031854a055c50189ab006224e41f084188063055c4d5818d0062176c1da86c90501055e0c680310672050402882a50a56148c197832d0642055c2058245074e07f44308da9062a10741f089350a7224c42a0853f1ade0f0c54e441d8bf61a5c6bc82291b0e24d42e985dd107d0c5619c805110c2050415286990d2e0cbc19689ff0a9a00ac0f18d6f1a7d055e0188339031a176c1988529065a10740b88537062a055a139c6990d2e0cc4295832f03fa029c0368273019d107620e818d0bb600c41da83d9064e0c8416886bf044e35e42fd441d831a176c01883b507b20a944d28d79044e0a021dac05106720cc42958523065e0e9c1d584e502e2001c43080a900de197a140c05106720c9c190820105a205c42da80070502029a018c2a500620ed450189ab12721a8c20c43b5854a0c841978031048a148c270852b080606342ed86990d2e0cb41938dd70d7e1a8c1688631009a05042a6854f0056078c6b786c101c6268420c892e854f0a0c0da8d34806314ac1528523080606342ed83270642012401889ab13d637946bc8227040207141684031831a176c024852b054a148c20186990d2e14a419383211bae054c168817101520a9c29b83350a9a153c018838a854f05c429a82a6831b0a942958523031a102c260819d067201441d386990d2e198a0cec19d049727d407189c2833b0a9425286a30a461384427852b081614a424a83270642092c095863105aa1b1c168804d000e145c276841d13e6264c1da84c503ca06e4401819d0fd11076349868d0a5619cc234846f08ce006401688bd0f2e239c25f841d0a3a1c7439a87331bfa15ac2b8856f100e04e46c183ce89db145c17a81bd021227cc49b81d51002131447d891901661e52261c6990d2e14ac29483c30a9a053c1c544a58a46138429484951402129449944c1854a0634228cdd705a6) (q (ReplayFast.packedGroup 6 0x2f60cc80bc8103004404042a580260d3a00dc33900350a062138dbe819f066406740c983320322063c199018d03360cc80cc84fb0cd41a640cb8332032a0aec19502b909d619c83a68313064c0c4418583260612139c6990b81094619a834a849f0cec221424b867611020fbc33b087d07d619a834883df0cdc1b141ed866e0d820e3c33b0889071619d844683730ce41d1419d86720eaa092c1970249047e0cb811e8243065c090418d86720e920c3c3390751060e2ad8d6a82cf1a54337415f8d261a2a0abc6970c51054e0c98182829f064c0c3413f8d261a22095c6930d0d048e349868482171a4c34140fb8d2a19b207cc6950cd503ce02186a680b30cd402c40f180a23632074c171015102fe01f80c3010502de0b88de2816b011c0e2405b88d213146aa4031881a1484203402b80620cec01585cb1b5600c401585cb0676365402d89e1006200ac34b86930b96183c15286990d2a14ac291832d064e100c05f884f131226c405b855d0a9e053c07c80b513b206e44ee827d01d209b432e892b0946210202dc02b0062172c19d8d9500b503ae34a8a03131e27dc4e689ff12aa197422782711089016e34b802b0d2600c42e5860f0506016c23282a50d3214ac2918403017e213c05b855d0a9a153c0a780f9016a06e407480eb0d460d6c37c874f0dd61c143a680f10776281a078c33b01e2013400383451b0611140fc84bd05821b1431b82670bba2642078c523064e0c8427382d1025503ae193832d04fa14ac29184030d2a280c4de8933131e27dc4ff826d0946197442040e986760cc4295832f009202ac69980ce817f00ac4b98030816f00c401580918b96022619d8536805700c419d86b700620a9434c86950d260cc42958523065e00ac05b840b011224ac4ed89e113be19cc00c814f01f203346c489dd0cba27642ae857d1ad60f3425180910f2d0226291852b054a02dc205802b00621a6434b8331064e0224298855d0ad2153407c80bf01d2042c08080f1009a010c0fb81ef09ce03ac0ae83d3094604ac07d40f18062022429885690d2e1a642a6802b01f2042c232854f06ce157442785230a560a9405b840b0676001c2fe83450022360c079844501e21a8c09f84bd01f9042e19d8523088e110c27383451bcd03a601580bf00621a5c34c80890a9a0d9c07c814f0a9e15a42ae85310a4614ac15280b70816213c19d81bf03ea07a400385fd068a0044074844501e2119425e80f30d4604fc07ec69b06a902fe0448569065a0c8414f80be811300ac044805100620cec291852b054a02dc20583a7065e213c2618327064213f416881ff044a0f1407cc14f0d49022601585230a560a9405b840b065a0c84044829f01fa1a8c085846500620cec34c8697064e0c842a6814f0a6e1a9407c8367087a10e4000804d06aa0d4416886f9075a04ac3a78d8b13d5042e19885290a460cb4190814f01f201340c384ee81fb148c29582a5081624cc25182a5109e263c4f389bd0062148c1968327016a03e413e89ff009a09b427380fd107903e6018833b000e213c34c8697065e0c9c2a6854f029e1a942fe81b90022374c15340898a4602dc01583310a520cb419080bf037a075407c8125011103e615280b7005602fc0de80310676001c42781d501d2119407986a3037e089c291852b08161a6434b854d016a1a941b385fd00220d546e986fb0e761c94078820702ad03c61978327044a27ac49c80f1123503ce1528dd481d30cc4294832d024a042205fc02b0a4614ac15280b708161a6434b83310a520c8424e8189017e1a8c17a8a0913d225a434880e9097a0e5c382874f0df234ea074c3310a520cb40af80f301f2053c091879e817f148c295840b140224cc25182f4816f00ac018833b054a14ac291832d0642012411a84f9053e001c05b8569038e100c0e284e6816f13e411a804908e20404139402b854a0dac018833b054a14ac291832f064e0c8401580510ad202dc205824509fa145205bc02b0ad20144018833b017e0eac35080310056014405b80bf067615a427e832706420b440ff832d053a0cbc074827510c2042400380270346078a074c321065a0a740b3886d05b217e417a858905b502fe05b8321065a0a74015856900a200c419d8327017e136c1688201014a03a4350810c81d309d412840bf805615a4028803106761a6434b8663075102de0158031054a02dc26d8d5c816f0a944d2818d14060c84196829d0d321a5c193815b05a215342a78367038202dc23282a905ad00ae01882a50d321a5c34a852b0a460cbc196832108060674298854d0a9e0d9c0e0829d02a600ac25e810b048a0b4c251824b06ae1bfc38b86d9017e0bd427d8673086e08a407485ed134d02fe4d4851b036500ae1528153065a1a5c34c819d0a9e15342958523080600c419d8529065e0c9c05f82d3094604ac0fb81ed0056078c1c58d89002609fc0d740fb93d6261407d891a838f012434b86990a9e15342988031067614ac29484450056001c1a2838a833b14ac1528523080600c419d832f0642042c12282d30946054c0e386a1054a14ac291840306420cb4085829d05a6128c0ce424b9402279c28c8d54838f0c84196829d0d2a1a4c0af818d033a11941ad86f90e9e1c140e389e90a3620a4416862d104d071e19d84fb0ce608a40748deb134d) (ReplayFast.packedGroup 6 0x226c44c8de91071044607280570d321a5c1978327022208940d1854e8223039408a86f9000200ac19b86f3022207ac1028dab0ace07fc167864b025207c44b684c7131507c637c802b066e36ac2e280e5002616220f5c6f90d321a5425087fe82230cbc19683270642179c07280010df200ac19b86f31b56159c0ff82cf0c960444481411580561bcc03386ee8223131c09440e58df212fc00c802b066e1a6434a86930a56148c35b80070092013427183b503d607c409488a31a8a1024088811501ca15d42b988be897f00ac2958057097d162e19b86b680cb1be4032818b8d56062a2c4c53b0dfd15b62e48daa822304443f9869902221a2225fc067079d12862b687fc8557030c01b418b8a76274a0b6c567059e07fa0adc05702b6213c4c6415b80ae056a073c53f01cd056e2a180e780ce272a032c0570056019c07389cb00ca213c3a5406580ae039c0ad8065027327ec339874880cb039c015805700ca377a073c15b0a56015c0158067079e1a6434b854d06fa0cbc196854f0c561bcc29180190ce604e40f180e70dda1bbc03284e10dea1314108812881cf056c29580570056019c1e780190ce618ac291816d01ce1384032853b13a105b609c815b0a56015c0158067079e006433b86750b0e1a6434b854d0de61a54346832f064212fc265862d114a22a42c585af0b12207c44b8245014a0d7404587db113a062c0b684a1055504e60158067109e1b8a00cc019027104a634c86950e121fec407856f1019039e34c813901ce04a444f81e50b16206a384c2030d321a5469e80e682b700ac0ad86f900ce1b8e371853d130d056e37c815b0e0714ec01580670dff14e44e746e38a761be20adc6f90056019c6a7802b066e056c0c7c5c71b25056e015884f0dc636bc295805700ce0f3c31586f30d2a148c270815b098a1bd44f98139031e18b4428415b8056213c3718daf0a56015c03383cf0de61bfc094815b075e1bb44cd828713591bfe29580570056019c1e786990d2e15341be854f0c561bcc197832706420b44451823d03ca0334073816b0dde06946e646f980ae254c06a89ba8def004c0d546f580ae27b41d789c881d3011c07446f38de600aa353c5670d4d1bce02b89e500ce271a378c493053918be24481c482531a5409c88a10c5e04a2073c6990d2a039a377c32f065a0c9c19086ef076624241d786ef80ae272c1d889148107010c04140bf801202fa016c04903f90066016856f00311bae02784db030d1ba602881fe8dcf01141e282748dcb0d9c370c3dd0d211b7e108800f035501a600580688d9b02340a242ab82c60aaa363c00d04f91a8e143819080d307340d540578d56157402b86990d2a01a2224c6a3139e11244e4844d128d1ad616780f28307155c29b405780ae1b3436381830d691b3629f86c68d930d9421e80f08b471a6434983f10b451b1e36486c68d970a7c0de46b9867214ac291832f009606742728dd902e21ae405446c98306015c35046c78306273c02b8d748d8b08a40d946c1866e1afe2ae85368d77157410c804303f91ae601280ce8d67011c0a2806b014d1ab62e186b30d5a274235ac541130d1ace2e285c313a619cc4e846ad93360cb4190829d0fca26b2355c06700551a9e02682cf04011a961cc84e08d4711244f8844b12ad1126224844f12a101a62bf857d00560cdc29583d100f601a2350c32d064e35ca34dc3db0d2335441c941158d321a4c08a468b8ab23712344c5891039045634481150fe91a2608886990d2620142c588068d0f156c02283c704e91a162ab85a28d07156c13a466f8b42057a336c2e102b919ae009827c8cc70de40f784ad0a99198612c82728cbf0c240a7403380660aec092465d8b9a13740e3465586ce1542329c0d715f5193605780a90c6f095c067463187b60e4a314c2d50e15186e0868103095e0492304c4dd088117f619d8dd88bf7061405745f985ca094c19945e79226244419945db87660ebc53145d388922cb212fc25f04e5170606a8b468b6b035452545b389ee1b5a2b8c42303d914760e781ba8a37077428cc2770359145621580bc89fb003c6a444fb81c6035c58f44f383be0df42a844ef81aa2c4a1d3c387074d13b62448ddb03de10840f7844106f2111a261c5cd038e093c23a844689830fa420644a78566055a252c3e909470dd40f644718a76310217bc3dd05ed0a8e61680d516190a86151831b05410bde17b835688df0eb41ca446788b236da228c1e102ad111e267852e888b004413e444388b2093a220c5cd038910fe0e981ba8873074c14681bc883b0f6c1c987051a8e34e220dc42904e510662118272882f07440dd441581ae2cc2207c00d007110361b681ec880f0dc40fa43bb86e207b21dac6550a62194a1d5c0a70753109420143a7801a36e21aac3db06a90e9614581b6874712f41cb439d81c630ba1c7c0d7148d0e2e1b881ee86d70d9c1ac4363895a055a1b0c0d716750d461ee8d5307250d3e023834d82e2029a1a5c1bf037605dc1a4c2af053d0d1633e85a2839307240dd405d816601721a0c46507b20d92198c0131b6d0c5600981ae85ef0e4c1b383ad04f90bd61d9839285b70f741ad42d9809e1aea16bc04f09f904de006813685ab1bc435642d38e2e1aaa155c7210a390a9e19a8d3282db062c0b6416f831605ba060c0770181))) (q (q (ReplayFast.packedGroup 6 0x33a3ccc45b00ed1e561e181868f27158c11e82008f230a6434b44f187be08a4278478f83de10841b2478d8b92156432c478b830e107c0ce4789877e1baa3c3c5590b8a199c32b4251801a09423bfc33b1bd51df60008ddc8ef3144c095477586720b5c26d875f8a6207123aec239045a019209dc21901e60cd41e680110276021a222c41f0b9a110422281c68eb711e412547598ac20672152c33505491d5e0048d488ea70c8428181868ea317146d5474f86e21542378c32b03260c7c0cb81030de204123a6c199032602a23a5c19903260fcc05441338326065c09947498c3a17ba3a3c5cb0a6d1d1630e85528e87122c14e4741856a0ab40de473f808e05c4366473d86fa07b22f1c54f0572178c13f449f807600d4255842f00ed126e24f851f09351cee19d83370956125239bc51303111cd66d082ff029e121428381c48e6712c425481ee843f12041b2421b8436087c032473180960fcc13a472f8ac20fe413a4293852606fa394c42f01990736281840a80d30734005851d035a01a4392c1bd06060ab400c41e983d206a238dc71b0e471c8c1ef83e119691c8e66383dd19751c861868513029d14ae183852b02451c7e21280ce8d93079c11581e50d911c760ff8201041e082411980648e372ac455483db1555079e0e780010356079c28e4719839e0acc0de471783ca1472364c1cf03fa07fc34a81a904660ab4364471384221c4a38ac2130b011c4e0fe81ff02d61aaa387c21104260f5a386c56906060bec35e4709802601442b486a1035e06ac0ff82dd0d591c0e183812a8dff0c0409546f980a215a4335c66b0d191bd62808077095612a415246f3805e142415286ef895201da335c0131b6e061c33584b10a06108403b46ed8ad21a3407886e983da0d942f3c5010bcd1b8e10985828d57003c10886df0d321aac0d746c985ba0192355c2dd0d551ae62b181fc8d5f0b3c0a546ad8ad213b40fe82fd0d57095403246a1835e0ad40d541db8016076c0d546998422003c36f82b5035d007e059801e8d2f090c0df4695839e06f2349c55d041e0c9418c81fb03fe000402481ab039e0912346c05104e91a2620f84088d07143c09f466f8a1e19ba33bc2bb020514be02482350ac614bc047467584020b7c0fe460b89ce07122ffc1d5037517e6218826501961aec13945e7895602e22d7c3df072d168e0268567059e0ed432c81ff02921714176816701e602322c4c2170aeb0b240ff452b851e019209ec1bb0a560802042c21901e60214170813d1b9515ce02885690d7a14be0dd852b83fa0bec15784ea8a53080427581fc8a470c14080850d0311145e1828511006210240c48421020207ba278c3970d5e0262276c5690dd113ae12d82df00c9130e0e78552897f06640cb800b039a00d225dc1990326128611a80a688a715fc17480f8889308dc0df44478a1a054a222c4a9087b142403b43a189b2061a1a1c2ff0a0e050c0c240c984ba114a016c0cf0192095c01643338c0a129a197c55f1b890cb624585cb049d0c9e28583070c1604aa190c3c30d050bce25d82bf024907c613280ce83d713642e681c6834708dc35d418b879a11120b5c04303fa0bf40ff415b8b6e169a09cc5b70b0104be0e9828f0379006600c85f88223006427640eb8032130a073c019088d02e600c80b8805f006401740e58032242a040c0191b8d01ee00c8db280ef0064297406580320cca02bc20d03f900ae00c81fd037606fc10682af0665006603b801900ca0ce46d585c50056015c03d89f880ef006403283391b56171429c808080cf17fc2ca40198032039402b802b022205ac03389f700ee170c040c05713f2039c015407780ae04e2033c01900ee10cc0b580810b9e03ac01580670a761ab2075c02b0222019c6a7408182d6170c381407b80ce162203bc02b022205ac0728077137a26e42e385cb137e13ac4e0407780ca0144015816b0a620ce4291807707e603c413a81ed0d92139403d8dd902e21ae403780a880f700ac032807707e605ac36483650a52148c24c85c3074101de00c802b02220194028816b0a620cbc1938321048a07f410082d100ee1bac03d8db080ef03544a8401980ca014419c800700ca01440b5853100320804190832705a207f40dd8057065e360c03d81a30dd6089403680770b12377a00cc02b00ce00640ad816b0b86162200cc15b065a0c84040829f037a04bc015806500a205ac19c800700ce044407280570d321a5c294832d064e173c364827f08c6062c00780eb0a9a0d741258399003219cc417418b8056019c0b5853100ca015c295832f064e0c841eb86eb05a21ba40d18224810300ac032805102d60ce400382350a6214a41938321010207fc168812f0b9e136c24486eb03de092c1a18462825f00ac42780670d410206032805102d60ce400385170a62015c197832700f6061c0c586eb0b9e01dc097822480ef01dc040418b82d6015c291832f064e0c840a784e5087a13c4082880104490206032808104221a8203dc0571b0614ac03d83d682b7056c015416b80ca04a619c8d94822301942b085a281cb015c0c589fc80cb0194015833701ca04a435b81108253015c295811587a600441e7411181ca0444008852908ba003c37c86f30d321a54179816b089204541d78947139e26b413788430ade211208ac6970d2a) (ReplayFast.packedGroup 6 0xacc2f748db85ba09ea46ccdb70bce071a46bc509081122e63778db88ae30dd42b8854c8783094c1e048638452185a0cec04710c50106020819c9153012445c481d8086207244dc55b11351ac619c86b090b7010c42d42d98ac20b62400c565100120ae024882a90bf010442f46b786761ada3f9c0430fe51d4e2ad8752903f013c40f482d809e20b2297c04d115112ee25d852e91ab0f1c04287d0878305341848244833b0f0426a819c848f0ce4123408f8092001c299808e91a70cdc6a44349846e06ea047c4f90f52023c41582fb06912316117806490ab12ec02488548c9f199c327482b846a12ec41588c491a30df42a9425f885a097a40dc7a9097608fc0e9881a919f1cf43ff837d03aa14242a984ad0931233619c85651b89232e0ea81bc9173159c45c471380861c4a464c1df001606b2463c04903fd23163d48235047e14a2461c051042607fc321857e8e63012c1f9873091830ce43e34895912a195245fc667120d22f62db854c903b159c40e48bb8426199c2bf48718b8a21c232acd470da60d5c32a81b2917312ec11a808f0f5207f416681d309d5223e2e2888e903f159440f482d8aca20b211fc295047e06fa45ac429116922de2a988b584c609ca3a4c5c30e9122ce2ad81409163170c30e85ec915f14ec65c41a383461f4244cc55d113122b62a18c30914714ec45148ab8a7e30e2454c55d042e0b1c0ff48a78a7e150c61c48a58a7e2cf2451c53f19b522862a18c34913f142c085489d8b6e1542438c66710e119560e086549137086407987d1078e19142c148718be621c42f7489984320f1c2c045f58cd217d244bc581112b16b42c948938a7e2c6242cc66710b21e1a448c6d31ad1223e33385f2911b0a1c6b4488b844e056a444c53b16c51d2e2e1874a910f15740a04885842606aa441c53f18b11e8e0768017021e1e8a440c53f154121fe29f8b7090fb0f8c1f7807690f714fc56c48798a7e34aa43bc53f16f121d629d853f17c9196e32d857e90e7114c0d7487189661172437c50b027d1d2e22e874a8ff70de4312854c8e6307b439883648ec313dc3ea4679846e158c09e416f8b861d2a0b1c67902de058c3b0474b8c3a17c2398c74b07e61fec398486d842206ba435c61d0c1921a62b382008fe31fc42f7486788ba17c2432c37504e5218e032875d10c30b2c0fc485f858e08540fc485d88ca1f52392c51d039e06b439281aa90b7158c38948598c9e215e180815e903b1c4c108881c90ab08d409e48058ac22012358c5650d6109be1378c5090a30c2c2d08682909f08a404c484d85ba09fa425c28b167d211640b874104f50ff61fe83eb00ed210e24683fd06c9210626f87d0903f137c0c3419d833a207c0c3461987e61d2c376434386861862144c2890fa920fe1bc847b03dd017e1d9805f0c520e5241ec3dd1aa920e62888184906b0574170883385d607fa16cc779047a0fe416c4831896212d4155482f9b360d5a416c4df033901fe061807e90570a3c0df482986d20d5a128c38504a11fd63fa8038823b047401a48278612061208ec11d024212e401c482589521172411c50309cd208624481ee878301141e0807707c609d240fc3ef0781068e1e381a30d0d20760ca819900fd206e0e88064902f0b9416e84ec902b119430846cb863a0ca40e886ca90270c2c3074811846606fa407c2fb00c90f061e08076843f0fbc10f480d837e0d240dd480b85f6202a33bc2e11b9510f60ce878b08790a3614686770379202e17e81be88c7147c23147a3823e1e8a066c257019909c61388a8504d62aca404c47506f207ba2bac0430ae9088e185813e843b088c10e80648347140c0d18085084a102a403c0d714f109c6136827114f120161f886e9833a1ba413a480386f211f40f7480189b20e84222819c8fff0df40f747fd892607ba2bac2150ae91fee2f3819c8fe7082c11781fc8057157401546c985f60a7a0f9c1f30d911ab602886ac8deb0cd437a408580860212355c2fd0d551bce19a86f2827b04f40df47ed883e1fb2221c5c708851d4e1e187528277011c09d47958abe36b2016c79b005915ce2b981be8557002415547898ab61e5234bc55b0f11056e2ab815a8a5f14bc34b45898ace16221d0c565074112ee02484ba8943012425042d786760b5a3cfc5690fe5192618086488f3b0c143cf479385d61e723bcc0490f251d2e025874a8e6f0c343bc44bf861a1cda034c4bf00d10cce256833283e310c40f8416d809a05b235ec5690d7900ce25c80328ff312f423281c48fef06ac00081fe8feb0aec09047f380a2061a3f8c2ed01f51fbe13c81a88aeb159c2ba47ed884209f23f5c4110da91fa614c81be8fcf0adc13f464385c6190c07c4221801e08840d546498c921f96282813e8fc7059c6d380f88fc304fc095855702811f7e0c9819702091f7602281868cdf195c1da85c90cdd18ee31d8d9e8fb704ac3ecc5570b6e16923ebc5cb090e07123acc3f90eb11f5633986008fa3156c02283c7030d1f3e06a893c8f9b11643e5c5c7038d1f260ef81aa8f8b18742a647c38c3a153a351c4690d451f062b386568f77158c0a046a9858a132c1db86730d511ee639980768f63094c11247af8a02125a3d6c2b70f5712d409247a9846a06ea3d0c5630b4d1e7e080850d03091a362b4868c8f3b01f4046479b84ba)) (q (ReplayFast.packedGroup 6 0x1da4b8c6a110661ae24b7c3c3179525b62e282c292d7029c4a380ae92d319842aa4967809a13740b682cf0182052a23ec04d03fe07f416582c712cd0ebe1d786e086f711f41bd81ee8d5f013c26f86ae92cf08ac03247298e522f742448d168e53121c2458bd68b1f140c27044ff8b0a11cc37e84f705110c3612b8728830b0c340c24163855e0192049c4ff0126163c0b142bb8576078a4b2c527095a07bc20540cb84ae032a4b1c3bb0716200c284896187c601da4afc5030811257616882fd03f9256e185812a92b30354608495781be25560698b1e92a7150465e49519ada1d3c15e836307151e0e255807689d70bec275476b85c601923b3c33b0672141427045df8a22142408245d7857a01922eac5d50ece175c3c145d58bbe17543b547e186021f824a7c3831b71144e3128076829f141c0a741858a2606123bec77d1bb11936215864c8fc7107c6dd44838b96120c0e246418fc6190407c494d85ba0bf4032494b809a19e2342c5b70d09252622a80768cdf15a441686a709be0b3c3374947884a23e24a2c0df01a62c2a4a1c325063207fc0fc856304892016024817d02e20294100867505a10fce3c58489100a0fcc1f78727049525061f082290d1d24fe2108076926324c461c410382e2040a49ec285050e2bca49dcba9176211a45d6493992662e821f4c3e900ed24de1c18076926b14040e349338a862f4a0a9c153029d24c629f8c2c8b331664341492f8a762cc2496c0d516e124ae0718b3c92530b7c0a549278a8631b2492c5431641248e65583b11989131e2a184c69243150c67a491f864a0ca413f47cf8a060d9225ac105021a12d43e7485182e20412309cb2901aa31d2249cddb0c5e122440185030f1e01da0cbc2990926065a227c2c7089d065e1b281ef037e06f42a5819710a2184a48ec20b045607e22e9c3df0ba60e5a133c287036e358c133491b86fe09f245cc50904fa107c45c48239046071248cc5c7026711640994917867617346d34061866e002429681df00c224561be8038922314ec60e41338266093a372cdb71b720eb4372490f9b0206ca46cc2dd00c904ce09988d8906704cc41948b9826622e2377c1330ddd10f6099843c918b04cc46248dd82662372407c133101d1c9e0998726808304cc020472582661c9233cc1330cf121f6099887c833b04cc0ce485b8266216a389c1330e251ba609986e887fb04cc1fe480182662002402c13310090876099821c8f3304cc3cc421b8266086a38ec1330e39127e099849e8ebb04cc3ae45e78266179a295c1330a5507ce09981f2888b04cc2224529826614a2356c1330d5913ae09984ea8deb04cc37a46ab82661aaa379c1330de51c2609987088df304cc37c46ed82661bb22b9c1330ae504f6099813c8cd704cc335402b826600aa00cc13300310446099811081d704cc07540e78266039a05cc133017100be099802e81cb04cc07249078266374203dc13300f501de099807680cb04cc0324903877a240c482c00104e9240e1b683bd04f9101e1e184068eb3012c3ac464d80ea1e6a0bcc04702f21932480c46906a123fe0b882a90fbf04143e7c2b102490dce1b988208f9315646d6474d8c0612623a1c4870c111cbe1e18321000209f2378c3dd07250ede1ed83b68db70f0c2ad857c8a5b002c3e4452580961cba271c4650c2904ce4878132863f08dc35c41998b8e04a2099c133127604cc06a895a832f172430841958ac6367a099c19502660c7c4a1890101ae136c4db41938db606da099c31f0332064c099892709421bc42964133832a12f418f89b30326065c2718971009a04cc48344e3832a12f418f89b30a4a064c0cb81270266138a296c5250332064c29680490e9a029c11e840282670414232831f0266241218fc91102660c7c06a8948863f244409981950e860c7c3ef84651206000447f84bd0f9d1d0e0ca891106761d0c48a80068f9f03543e7891c922b1494026824709cd1d0e488874303291f3e41e894c832b24040c98195009a051a3a1c4dd0f9d0cae1e1827c863f24441958193063e065c3ef874302050d1e1a381c68d1f1a3c04b4913838606ca488c0e301aa253a3fec3710ff9165e30785970a99243e06d80d11285243625e85ae921715646cf4909800614da483c525032606540a38145059e1382482c83d135d240e26d890192021f3e06f87ce9203250c069897091ff14940cc81930a5a029c0548243080523f61b4869091f7142424c48f984c2033a0a9c3050212054a47bc41f07a11b7619c86dc91eb011400340bd88520f42038c07101790996218826491e70bac0fc48f1808608440fc41d78412075c0d548ef85960802407c2ad101d13d6103867309e90906120829291db0a640de48eb86fe1542462c50500ed20ce11d88c4898f20cc26384c919f120ce68184cb19e51ee625d842310aa15743d481d104e51c9e3dc840a8cc3108c2ce86608dc7157437143998732139a31cc0510ad207f227ac63909ea1c9a0e4c22b0391174e38281a1040d113e02688330289112e2258c7f19061134590444b8896174c593444b889e112c64d48e984ba01c41124839814e20e405548e7844a1574100426584ca032a1a2c3fb068923962db88e38b0223862be88df85da03e221ec4a908792376254850100ed236646c8db8872b0ec41ca45ef855a) (ReplayFast.packedGroup 6 0xc54350884c9a670f14027897c9a5734ac23a83e3135134ae20689a08173004422c8467017236e2692c52708be34761b681f5083e103223dc48d08f524fe1b888b69207240c25680770a120eea26cc9b109b224fc13e4d1786e2268a67cc7b110d117ee41380cf0c6e0c742fd4ceb8d1a1bd43cf435d996619cc656432b8ab6101c1e1890311ba1e240dc800106ba0caa4d2c5010a1206e2482c04b13491b1e0fa8db7084224121c0c3c907021b1a647c5c70305320e1dd880307f9318e1098314988b116415c4be98b9a01dc073848503892f8625f89e497af038c5f84bc78a7630d25d8c53b17791c0e29d8be88c0f181c3814ba98a7e2bc25ccc53b199d244629f8910934312044d04b8d899a01da4b7c3bf00ed18064b78be08b670a2c1d285b30c012b6e0698b6c95b303546544aa18a7614e429e8c449527035c59c48e786f201da0fcc30305f60c7418c88e703f1282613c8064940f157442a4941816625022ebc25b0bad1396025875907f202d4057817f09c92816116823900322534463412b8a1e04aa501c6730b211f3e24787ce9403015c03249ff87ba016a1b5c46506d5267e22187cd08ca267a47ac00911e91dae17e876a93fb0cdc6e44515842a010c4a1407580ea1452176c2ed0af61ec24fdc047015d27e656d8d1d07ba3492324c7a10c9127de25584968273155c09c48f5867223d21fbc3f700ed27d629d8b9a895f14ec58a436f86de11d40f742ef895e0aaa0b3c2ef02cd27ce113813c85ff0bfc05348b58aa622d42a648b7916e1532462c95d03fd1f9630e886b0c220c1c3f244b18962231202ac05509cd266601f88690aea1d724b2c31d1331230e2b488c28c9b158c32644b7896e25920d3c3df034d05e6290817891cb155c47248bb8ab222ea42cc55910b1011619c804485f30be44c4499381c2264a435c5c310d52476021891c8e2b157438a43458abe0d121ccc5030731075e00581d6903b003c40e44eb855e13aa4f8c3ff03d9191617186449323172c4c849ef896202e23f9c5630fe5219e2e2886690b3171442c49ed8c3a170c2f682e902dd27ae308850b0c1d27a61158056934f09f44d387c50c3a148445b49e7995614f461649b5936a23724f2c6150c1e26d428684ad00ed095e215863682d7095c0b5824493c710ac1e983cf00de36e24f0c5090a1616aa4efc53d15ad277606f8b04932f108c20444318862265a447c0a90802223a23dc47b00ed24960f0849e84db2494584415d85de0572014c26d197a00a461749db9876150c65849d98a862ed24ebcc4b0a8633aa49dc9cd18c509be49d826f191e11ac64e426f88da11cc644426d84de09ac1368b5a84df09bc58749d581ae2cca4e9cbb50a862e424e8c0d5139f038c5b949cd8a863402220c0e70881236e2a08d0c911f0fb403b485786160bf4328467f8a16215a15cc2b90d150b9632b85050ca10b3629383d085731714333888f0bda0ae433f800505ca15641068065059a1944434830b0031236628080768cff22fc2ac86670afe10a42e285ed0a261a2c00185590cce15fc2e285ed111e0ae42a385bd035619fc28288db0ca119fe32787870cfe23624e5c2a504f526ae2a18bc692c32e642a18bca8deb140c4b046f39356134403b42958df20ef437a86f301e10a3e14a828f00c9234e00488d289b3159426c81b88c7b0f0c19584b11b6d18ee31e863a939315a419c8746938f172c0e243138c3201442ad89030ea60c8420383f10e4d011602283128d5703cc35586ba938b0b34032464d847a01240fe864d015520e601f80c31071270e191821508f9270626d804f0dd6063429883ef07c6071c37781c4937f26fc06f80db171926fe5df80d9182526f614381b48ff70dc42a687fb0c422542325c7590c961de245cc3711171209e0548827015526ee19d85cb0305259e00089188d4b0cec0268967000d081610283b300b90be628f86a481270be404949b98cd201924dbc93d15c5247e48f81a88c8b191407d49b58a42149c24b49b39aa60e424d8c3bd00ed26be00085030a0e02ba131c61d0f8a154c13181e28c9f17142ac864e92070f8c481486f8c22183c180886e935b012c40049ab838a26a62408076885f108421780a8934f36e43e284290f3112462e1861d0c2211fc2488076934b0f9c13a48b983de22e40f648fb83de23ec0f649a388b2171c0fa83471b7103363be80cd016d0fee009872485e70424179861087d30fec1f4409f884a027a4d0c47500ed267e25e883c933b1404273499b85f60c140a24999929a0c240a249978856160234ec5cd06761a724cac53f1525264e06980d915d5069e0d385ae8e23149c388406383aa018a4c8c487131f07144c6c24f13170d943c785030e6601da02bc55d00ad203e16e880e9313140c20f8076930f12dc0ab48658aa621942a747ed84aa0ca418e85670a5112a600687ff074e1cf425485090fda01da065c371090e07ba04dc0451001018e0dd8335070e003402c80390856001c04d8063019526161ee83569307172c127847700ed260626d83c5077a013c22a807712fa25fe28685110ee925f60a68147019b0b84046409f813e03324bdc7d10d0e140c1e3801106561fb46db84b100ed0fc61f886ec92f30f7c1d8839292ef01344bac55d042622140ff81fd035e1a8412a894c92e707b41b2836f091e))))) (q (q (q (ReplayFast.packedGroup 6 0x16dc15e81570caa1c4444542db8abe367a033c22907ba351c36981a105b6019c6b447b38a8633ca337c20b00c9196629f8acc8caf14f4662460181ae2cd22ebcb6d0a762d1a2b2c3370305134e29e85411a4511c619b8d74888b14f456d43c5850635a21dac541199105762a08d06826b22742eb88bc81cb049c25e8135026204b432c86570e4205743d9409b81a629d203ec6b100fa0ed404d80e51136317c269847081cb0ed403e809b1136317c2b280e508e1026e1da807d05da36fc5fb407d876a19bc03e84df103e21041e2882d088a374a03ec5430cde137c416881f088a026c03e83b50672033429e80db0c0119be04d89ad1b7e0ed45f9807d813619bc26f881f105a01f4176466f813626b46df83b5181d026e337809b076a36fc3378a9d103e21041e28dd2953b150c2b280e5182d19be1768dbf076a19bc3588bf28cdf36fc1da86b1181d01f616786a702da029403e814880f3376403c877c876b19bc1da86af903e1abc03e816c9103220454e4de181ae2c2a6efc0e301ae0374571466f85da0ed66df876083230a14235819085db137c40f82cf0d4e05b4176866f06160ed2675c543154d1f7667585650fb9377600088b89baf03745da4dd581c633e62a184148c9b0fe4326852480af1624032875d00ad21a643481ff04a6091418c8cf899d736ac4d88cea9ba7150c67d4dd1851611cc0da4cfb8a7a33ea6e7c5431b9b14f45e64dcb8a8614f46554dc98a8632a267fc54319fd371e2a18d098a7a34226e1c53b167129be537814114d937065bf8141170136fe06f80e101a61ac459b4cff8a8233fa6dec0df01a629e26ddc53d155d36d629e8b389b67037c6d7c0d31661365629e8b6c947328e40c18a369a37037c49bc0e11b2924160b581fc8fbb149c1f883130fba24fa481ccad01b62f3a3eec90307151b9e2a185411581134e2b28011078a134a072c011078a1b9c3ee80e504f9192e2b283390c951e7e2a0853d1a35134e482879f04fa134c49b4649878601622d4c6490b5133b62a1853d19d936ae1f784d301e136a629e8ace9b4f037c06980d915c533c62a18cf099df150c2a08cee9b47037c6ca4da18a82334a6cdc53d199d36560698b369a33150468c4cfd8a8633f2325c64b0a6d1ae6024823d0d71364611485d29b1b12f43174be987022fa26c5c0e31805362611482068e9f110c3a787cc88f712341c58d2508f5144e2e185128c171e740bf860a9b0f1ea427c83eb11f21e742504d8592a20e2c45c83bb0846000428486790811144e30e85129b07038c5f94d8186fe1e0a6bfc76b102316dc2bf441781b62e2c56e402b8aba08d402484f90d7619d40fc802a846308c420b428f8b92369c002858913d204bc032828f10212bee06a8afa982730440c18c128a0b122c2824d79808635d6004800691a307544684d73875a04e22cbc5970891306e03b837507f919de2e58c1a810f00441e6821901e619dc0434d6f8a7a30426b5c4a906e2098a5c5c0d101aa2e2a68bc33b0b961afa60dc4870fca1f5a606c671082522560d0889492b32ffc06a8af68ca7194c3b0c0d701c62be2329c7610ca6306c60683350b8e1afc29e8959160526764d1899d0885306e2a08b051833035460a4c0d981e2fce06a8b0087330dc422c8d1707760e640fa4bd787b6016a57fc3350d7d245619a81828c8715741e6821901e6190c2c1476197e2035457a4451913a114445e474f897a11946ab40eb9a3a03aa303c6071379194e3a786530e9e305c5f9833b0a8214f460d86fd18311d3e2a18bd70a862fdc19d853b0a7e2fe45fe86fd8b8e1afa323c48904990c5e18b86d487fb0ff40f74607838222722cbc2370fb2181c0ad45138c1e27ac11181be891b18742e1838b0a2615c4097848d03a2165c3cc89ec8c771d8437e451387760e2c28483710e9e154c21185128b2f0a3c0328813037d13ce2db8c630426114a131c3350b8618740a082630aa60c6c15782b513d6183c2cb87490c7604fa04ec3e10452243a030c3370016001c00581df0e7a01842798915013a0992282c5cb06760a644e386150a0a139c323853682df27b413d816e931b2bfc606424d8b8e263412643fd87fa07b257fc0d515fd104e69c83db082522ce19c88b28feb061c3c583d6806f1fd401b4d67886e20926b2c4890495358e0f5824b09b62572595cc770a47035459544bf8a4612fc3064d61925a357e06b8cd2925b038c4964d5d81b62bc26aac543195d1e0e28087829997036c66549b781aa2a0a49eccb101b62f4a425c93d109626da1fec47507f9354e6178d518a863292085c50f021506d66c081b49a9f129403b4d4d982603846684d4b8a86329a0a9c541167904160a981049a93172c0e3843d138d181e287860690b3193c28788588fab084c4634341840e0d043ea4d4589121f7a1b6c36d07c607b26a0c3250489260e2e58983099a071a3afc75f0dd51cbe211842d0e5d00be22c8443005e07d269fc011010d237e2ad86db11be160269ec37f03e9238e2ad88e287ef0f9c1fb4d3b890a05fc25a49a58d1a03943cf4823971a01dc4d281c484a3115412845a78a62169a220c9a908821bcc411835e8fbf1f7c0864261802625da067c00d0bf901be130842b00de008c0674d3788aa2e3269acad115aa19cc56941f788b2171c0fb4463838a092c2e38462909b) (q (ReplayFast.packedGroup 6 0x5a41ff89f1009208f43d080ab03fa10b4012806d0f3508e61f5840c833f011c077419188b20e9a0b6c53b194d015e1e086a50cfe015c388840501c619fa033c0d51b29015e0c8867f0782019c352805701c633fa02bc6a500ae05b410186a7044e198413585430a7a29040e181b30d9e067a02bc5670b8a0b0c3538239059e1de402386b50a5e199c15c878700ae057c39f85ef136a189c30841918cfe0f0403382cf0d4a1a9c2b3804700fa03bc32083890bb233fc033804701de1a9c11382cf0ef233bc2a185410a7a343468383db0d6a14bc0c8873f17a117661c4804701de1e521c4c04701de1a941c484b11ba60b3c3bc804701de159c3538641071233b42e282270a8614f468283db03221a8c5e68d09016e193c2ec863f1161198629e8543169119463a2825f0f8512c629e89208713171416785670cce0ae43c386610ca20e24258467f878219fc38886a51a5a3682388c56702a919fe1e086a509c519f620a8ca88c9f1a943538567104a193a330c6a704720b3c3bc804700ae057c0f087448c9f05c4428844f022e1d72320c0470e7a234c052844f0d99179e2408c1a8b9303445db45bb81aa15045b345b18a86035406d8ae48b4716842a180d1176916862a18b308af72ee42acc0d11669135e6ea84d709c737546e444d78a861702238c541149d0f0603e865300ce0f0423880eb0d3a135c06f80d3166a2cec15383db148e054c62287cd08862ce425e8465076626ca26ec54116fd135e06f8ada88e306dc6d186528783150c6d98652877316ec11243a38a86236a1b1c53d0a8634120dbc0e10ca5059e2ba89c51331039629e8aec80cf0d8c0b3806701c6035407286530a8229fc26e87cd1509059e1e08363066a019c03e80e50ca6038c06a81b70ada06c40b38b72836f0ee40db82270d4d06de1ee8287036e16c436c81611ab2013416783a302990f061b1806700fa039432980e3066a0f040758751080b035454e43c1866a1a943a88d188033259400c436380ce035403380e50ca606c40718362877306c40b38b6086c704d40b3c4dd0d3a0f0209ac543168d019e0728653026a019c0b3832f8722366a0b3c2cf009a0cec2e684dd065e1f040b3814a85cb14f41724067826a2f6c072865303620d8c353816d0782094c1228303061636ec26e84bd072233440338d570b92138a1c8c53d15250d8e09a80e50ca606c42b3804d059e1a9c0b688690782094c10a84dd048a0c6c185836306eb275465b4363866e11c46e2864103c619442e48865130e0d8c2a8866106bd0d1606e8bbc85cb150466d428181ae2cfa09acbdb00fa039432982e5068a16dc2ac81350b9219ec6cf8375072904d61a985b7009a0b3c353816d0d6a14bc113823b026a0d9c14084050d0a10d42db855907ba20bc38881610e0a053425e863f07720e421bac5590cce21ac32787c50bce15f21a2c07d01ca194c5ed82e50b6e1a9c0b6852f047604d426b834506ea239a26bc6a7047605b42978135080a1a1433e8543194a0e0c1bf80768503156415c8667050215f2202c6a70b42108420284d70a22168a1cac5411aa90b96172857b15521c6c33f8ab10ab206c42e48d9f154e1a9c35a83c1044e290c25e88950e0a0e5233fc54102be2aca2bdc559066e371421ac54115650b962ac8d1306a600c417284350b92367c48b888b195110d621a8cd109ba182433f8d74886b06c403383c1809a0b3c35383c102d9019e25e84dd0b5e019c66a42e587ba15640d882e50b92367c6d68435195a1564353816d0d6a094c53582450762215c2bd8776886b0f7411488950e0a16bc16784bd086a30343c642e585ca057c6ba40ef866a03ba172c15f0a82150c6728caf009a11a419a80ef013a070c51d415f8cce17142ac82cf0d4e0b943288c5f02bd344e2ac8d131b7a36fc19b89171b8a36826dfccb709ba18244a9867f8f0e19fc3274dbd8ab217241618917196d35d62a08ce09a27344c696c0d702a5344e2ac85c50586275262fc5590b8a199c42b4bf781ee16c25f4c53d0a8234b25edc0e50ca61a9403e86018c02330a566c53d16ed2a4629d8aae921b0f7c1c940e581ca36f23dbc0df01b22a2a0a7c5cd0c5e1224267824f020a12d43d5831b029d1ed6546853b15211e562a0854319ed1cd6689849317b519b665685bf8a763362128c53b146d04c625a824e81cb037c68d869d1a3604c412880d30b9a03940e18b3b0abf1b1404e86d908ca356448681c481cb03940698a0e84a301f45fb413181be346c03e813104a203ac220c0d901a60e062a18ae481d7245c2e68d9f01960dc42af80eb08b211544a884410b7e10641dd4251826203640698ae68263346c2e6849315b504b62a08bd081cb037c07240e786761e52072cd1b00fa2b346d38bf707ba159c2e6833b1af2034c52385431662094407289b308ca093c0e2853d08aa039c1c08b3881cb173409384bd026204b407281c5038e1cd433684850dde1edc20f87b484a30eb41d9825117d22ce2033c0670e092fde0698b3497e7150c5e44acd959a12a456dc0d316652b360698acc915f22bc6524acd9a3617342b382c30a862d0a54ec54116e1176630e886b0bb2183a44ec5391971222e668822907ba06c435f8909112a0014382863112f20eb45338219120a020a388c3dd1a8e1c44420c36713091c461a9889d117a) (ReplayFast.packedGroup 6 0x30607a80ed090e173406081a701ea03b43a181110d3a26fa076c0f5122e04cc07a85cd01820e3407682210bde053c08980df01aa2bcc2448609160d088607a838d01d60882089cce317863634089422181ea03b4110811110ea2f4a110c0ed01ea0e34075814f81b6219466e40ed826603d42e680c1059e0e3411085ef01da0f14244862f0c12093c25e84cf029e115c089807700160ddc1af83d9084a0e5c01c870503821b4c4de866c878b1ddc06a8aed073314ec57240ed81da036c0688b390a761012110c0f5071a03ac11080f5022221d41ff422181ea0e3407580db109d04ce34e80f5871a04cc1cc863f01ea04cc2e584870182088438181a784521f5c25e85af034e1c1433886d3078a1852381c5cb0926032c5e7422181ea04cc09bc5cb09260cdc35f8874822708a42d784f10e0a058436981131af504ce1c6863f0cc218fc07a80c1059e04cc5e18bc5177e0f7c11482070e561cb42c68d590d3e025c48686c501620eb40e087030442294c4bc80b3176a04dc50d4703977a2ec429c8bb51782004c233413381ea0b3c381813301be0354469801312ee2b72099c7030c7e03d416780c110ee171c4488013026522465e78bd3062e2f5243bc7030c7e03d41e083fe8e0718fc07a80c1066e1c0c37e853f17d62fbc18b8bec8e071c0c29d8be3062e2f9a31fc9910c7d21ae2e58493066e060c43a463f81ea0cdc31f886b0b8e060c15c86470eed21ae31f80f5059e208c5e0853f01422ed2427c8a30cfd18fe44880f5059e035431f88230f822b9239fcb490a722d3231fc0d501ea208c5d445d98d5623dc38a45958a7621da1ffcbd10a722f3207ac0db07fe03042ca80d10fae12f407a8b3a8b2b0ffc07680c101b6034459d82290b2a212c6b4459587be1b5420885950bb219cc20643ff81da18fc06d873f07fe032c19b83ff0b9618fc0c180db0cfd0ffe167884f0c7e036c05083fe909f18fc06d80ed0e7f0ae4202467f995e14e465542b98b8e0ae2050c013014118fe19b80db01a218fc0c18dc28c7f03442e388a48b670344452437387be213a167c0c1059e015c2d9863f0cfe2e441b98c2c8cff0b3c35284a68c7f015c06d85b08b67030416780570b661734249891713e916ce06082cf00ae245c31f45b181a22c2a257c4af16190dbe19b8d92859f0dbc167859f871a0e66243859f10d50dbe167838d0b620dbc54d867f0a8617bc553436f818216c433f82cf071a191c2f783990a8630ec61e8c37172219cc1b7439999622ed4656835d06df0a2c1ef822917ee16ca15cc39906de0ae22d8c2cf0cfe16c432385c7071a0cdc2f7873e8b63191c1c685ef0b61234e06a8ae49123158c178467f866e063c167431787be08a418b888c81eb16bc278870501ea2242167c67f059e234c1e0812c91a70b3c06d83c1110122c60698652859f0b3c2db8441116204b646985430259234e5cf853f172522c616785b70882036c440c39512611b9e373888080f7376c03d88208eef2ec45da45b98b7226822cfc5cb090e0cdc29b83650f1e167a167c2cf02ba0f061e0838a859f0b3c0ae40a192a202841c585b90eed0576550889502ba310a44ac53f0a863192445cda715f121a65e080d1167912e625c810490cb14ec658459f8a1e167c204447d88fa311a42bc3ad12190dce24483730c12053a417cc6d0ccf035459040c1871a030428b866700d9208e6ed880307d11f5628b80ed00d9145e03081cf0d2a264415981bb1012145a2cec53b18ea15743bf853f18f1145e21c8ddb0c8e35140ab85170b3a153a159c695039e06ec18186cb053e0ab415981a9042608dc43247c38a621c4a3e0c01311711e86352865289b3115426c479b88aa208a3c6c42907a50f0669583c084fb269413e47878786237a1f9c3f31bb512362468d6a8d8f0ef4363477788aa26a23b0c4db1a6512de28f84b68ebf034c5c5475181c21d823a2c55d0fa91cf626d875e8e230cec6474641866e221a175c2eb11d1015e0cd80568bcf171c4c784750bcd00962b1802484db157409e40c1818209b41b8882100db190403643c181960f02379c99707751b3e39e8bb28883032c3fd89510732171c15cc4a50de509b606082b901aa09b215cc927183d093629d8c7481830e3440480c101960ae2060c0c10ca61104244824d0e221b3c06f8c2c8e23037c1ca444188820cec38885c702ea1b3e06f88a688fb150468841bd8a7a342a0bac0df01b22ed2060c38d067603040ba86bf037a0cec23e86cf0c7f036c5e3447d8e8a30b20dec38d018218fa0bac991101206f2060c33b009a001c4a5848909260d943c784390a6210244af847d02ea03040a3463f932220243a881bd8b8e06f42b88077090218fa3a8c33b0d7e150c6e580db1b991d1619d84930e7f036c367464f8912193c1b2473d81a22cba388c0d90d9f2e4c35f89f48d47150c640464f8f1e193a03dc37306de3514288807a8cff0e34333c8031bb60fa4330c4890f1e376c1c5864f92be118c20444a781be194a1c4c0db01aa2b7a0dec157094e074c0de42b987160eec15c83888c83036c06a8ae08c7f134423145ef87160eec22c84811a3a10222eccbc301a22cfa206cbc501a22d02202cbb507ff034459843eb87160f061dd838989021a242048423005e2542167c36f05730fa41dd406d974a034458f4025866e))) (q (q (ReplayFast.packedGroup 6 0x25b4135c5411935042e45c801107160eec1b8838d025a009416182f102161ea450384f904721ee447c893f0ff61284199861d02e223ea085c38b077614241b88025066e29fc34486f3081209ac0fa8d6d1a4a17842f5861d0bd21afc0858d3510922b3c41d856f108d0bc61c682c307b204b4012865308f6361c5698ad10d522b52161c3370ace22a42b6896d1b0907b606a8b2680cf022c0878371071a009419b838b03da142434486f3081207d46b68d250bc21afc03342b987a204e2087c4a70a86043a159c96b037509460128a10843f03540128b26827b150c63f411f8a86047a087c02518fe3104087802519f5043e012804d0aba14bc4f4813d0466019406d8439179501862548061025a043c20a85431bc1043e012810f195107e60268c08825b12a40964137911a365c486412d81c60184096802501aa150c589412d81c6047e01285c082271ffc465860511a1044603282330525043e2a18c32814314fc2a18c58806736bc60440258142162c01980250926200c6ed8531100a3512010c171008e376442882a9022e008414e8303014d04160b884b481db012442882a9056207e414e40a181da00964c8802480f7034c6004025814201ec01281050f8232c2082c3370a7e339437e8136804b01ec3e0803300f604b4150821f0142009415982b900c2202435b811f021604146638bb914662cd4666828b0225041603083371012047c35b821f021e2ed429d8bbd0dfa0412087c033004a0cdc1458111021e1bf42d9410f82220f5412882c307621e94429810f167619cc5a042c394d629c40898a4682232cc4517835d02210ae62ce8c6c85670cdc27e803280f70284159855d057201ec16142b980f60ae2161c3c518590ae6159855d01420bc41ca42b380f602844f3853b1141087e30c8032814301ec06d80d515ca02845d44181809208d427c843f03f20a7a0bac00f10d904b602482350f5213e4034843f053e202c18288f112d5049e0ad895b0d09044e3398111821e1e9a085c89f02160d92082c53f1781032e14f8177029902862f3803280f700cc1b883fc8067028403d81110912032c030880309721e3c410821f171a04146b287ad006606b2050c1270226028454b80db1511049e3db811381961f0403d833700a205d4093807b025a15a41f880cb02260604159813304260bc448842b380f601442b480cb09b6270416b878b0e260fbc1eb870f00ee14bc27684750e66358a0c0c07b07e2240c03d89c9127a060408982b3174e0d045da42b3830219cc03d8113024e15a406d8c6d181208a41d282d70daa0f641884181825a2f5406d8cb2824f01ec0288337024e05d625c8006824f032c03d83f1025a049c0898133042605d406c80df176104de29d8cdc826701442b4863909da0bf46a0895c825b1ac403d411381962644159411189b6013c6a183f281d71c840c083050c29028603d83f109b602843ba824b07c60fbc39340a180f6270423a848100ee0f8c21381ec80f703ac0508aab022203ac050807b01b62a3a088c0eb014204cc5478ab90c8e1962075c0eb0f82032a075c11101960284075836f0226171c1cd40eb81d6044406580a11792191c096811390b616dc38a84a507a103ae0888337014203ac06d853f0a7633246478cc481d70284075411186be02841a983c102221cd42e3853f1a4d04461e0835f0222044c15c8677026d0ae60508bdd0c8e14fc6944113822608a41f583c101420cdc16182b887d70f041af811101422f7c323887887830d7c050866117910e6e29f853b1a450d7e050833701d6036c15cc53f0a76332437e8cc48227032c28b80a118fa044c5d586470571044e3ea80ca8223028408889170266044a096ccf50a7233da075c0db194d032e096835f01d604b4050835301960e2c665872881d704b4075835f87e20f02075c5f7025a03ac1f5838b0b721102167c3e30945069e29c8cc4825b028409683f106be04b41f880a101b6069c5cb82cf187d0ae629f8c94834f028409683f109621e542e38564825b069c09682b907360ffc25c8b90834f04b415c800107360ffc0d380d917e10ffe1cd812d08ad0e6e09680a106bd069e26d839b0a621ba43c583ef0ab104b615c81a701b604b41ff434184520b0e143888d0daa1b5c20884f7068104b625c8b93025a14ec2e38b9b0ab60b0a1ffc0db0142193c5cb41a78572036c0d384b90a8614f409683ff179912e6000848909261e3c4108ddb0a620fbc1f984db09722e322acc72700ee11d4125439b9382136c4c782c3038e12041cd89ef03d9121e2ad853688af22046e583ff8ab60bc21e2c2c30b8e22aa1bbc9870a9d0ae612382b886bf22b465342b981420ae461883370442001a167c64711050ae60508337000e352c110c04d094d069e05081a709122fca0d3c98f0b8e1e52099c0a10265053e29d8c568267036c2ac4113979214ec5ec40f58a723202076c4890ffd030658c85391629028605080c10b8e1b02050c0c1071a02842f7864701d9030616787c10182028407a838d0cc2044a076c0c101ea1ed2050c0f5018202842e5849301962a342cf886a81430b3c07685650b8e028406080f501da15942e388230227265454640ed8d3a03d406080ed0572191c3da40ed81820b3c05080ec81eb030406d80d114f103b60768abd0a722b02076c53b10f5) (ReplayFast.packedGroup 6 0x266026897c80f30cac3c4898b080d01ae12880b4807312cc30640238b9a159c6cf40218bfa0134035817109420acc01187a8803b0f141f184d1003a0f8c19d802100f2026c61e8a9b0072295c04c8d79144102661ed836910520ebc37086fb186a0eb4208855d0d760864113889680730f6c4bc83b10e0a1b841a88d7d0da606841b3836908ca288401c8c1f06e635a40b080f7050604345c840398bfe075411380970132081c05880f7187600e40138b908137008400e83e3067a12a404d84ef1a2e16ba04dc4a7009a14bc29f833b0b3e1bf42494079813630c400e807907c5026e01083e308c6026c35d80f305fa02841228259113212bc62e40a1803a0f8c19d83530346028204dc46300420f8c04d84a9095e00841f18353090e1222257ca9f184a13642f7409b88c6008400e83e3067612a404d80a18dfa028204dc01d01360f8a243c0510aba14bc16b84db0d2e02340a3897f0815026e2ae809b095e037c29f833b090d12be29f80510aba0cec30c852f0dfa31ac2cf84ff173d026e1ec83e105ae026a247c56f0265118e00e814f07c615a41d5c33b0a7637ac44a41058ad2118a010c01d07c60cec2f383db020a30f45e3802b0042295c3ab86bb1442089c41486fb0822345c1038c3a80430f6c19d83b10d2210741b484651a2e28841c48021091104161c485e7095e18dc254810507c6345c1f1833b0eae0eac289410587c6179c257863709520e3432386bb01e6089c16084b50a260cb424781050c5d12d61ed86a9067e13d43298465097a05c425a824a8c8f0f8c68b801d07c60eac5118a590c7f0da431dc3b10d350eae1ed838d00920d4c354865301da05c42328485067e089c1d580b48c6f00ac25745e78bce0f8c00e8bc708aa229a304c67502fb05f416845e78bce0e222f7cd1718b5179e00e83e30bce17bc05045e787c61154257c01d067b0cf406a84ae8acb0cec3e3401d803a0f8c268c6a50911105611a896701de0a9c15984430f3a06fa00ec609003a1054151410586761d5c2458105065910561f1874f1a2e15921e5c3cb12350076304801d05450ace11a82b280d705c419d8dd90d861284212806b080613443be401d87c6105424483db009a179c27784a901de16bc61d8a21183e08a4178872b0e5a1b442c6869f130a025c00e86c48bcf01343a783890bce15922d7c0d51612136458d4565818203541d2441589120f8c2b28855082a0e222b2c3e307b60e341a9855d075215942d78c1f187a30ec2c28b908b5f0f6c31b85af09fe319c29c874f18d518de5d08b9b171e2e8c14385b90a7211942218b9e8acb0ea420a442f88f210ba1d4c5650bfa0a9c1d4462f9a76139a30cc4db1a91182625c860587c60d4c02885690c0a118c2444605871217be00d8488894b00bc2ce445586761bf21fec0510ea60f0c11c845507f91206008883688c7136c16b86eb0f16102c4bf85090ec2118a20ac0cf054e1054076848109a211e403b837f0949179e297859e82d715a40b545298a3e142428887de82d71f4410c83c70d7605ac0424293887215a402882930a5206ea2dcc63b1a71082e10581fc8b670ac442845b18ad221522c2c473051618ec2c245af81a22c722cfc9e9022310e40884133826608963d882250d7a0c74168430d809208d440d82c711e6052a0c5c011079a062c10c86bb061a020a23fc11908fe21422cec3210ea6162e3c3872f081515be2b4805106320c9412286748acb0a9c0c042ed8d5e0bb22acc50109c10ea60268235082a18cc0b880a7135e0ea228bcd9f07e6173a0b7c12f02dd136644687eb05e1006e00d84d8804f122c14c88ed004e0bca1c4c3890b622e42289c0d5163513de19d80cc89df2a6c06a8a74804f009c0844079867614ec03c88a6887b10f40e244d98676136c06644b988ae30c2243cbfd0b8e14ec2438bf880370cec26d801a89530dbc61e4079986a171c243401b80f21cf400d847907ed10be03b842f094b07d4251c42b131203a2249cb1901a22e7a247c48b138d12264a28652890311541538415086e23fa179c5cb0532122c17942f78e021c2c17b44759b32025a22bc0d5162111066c78d7d0df61c1417b4415866a03321d0c3c30ab617341d081eb0f36000429084d887ff00bc1e187890f0e1cbc5c68d3707fb0e0c0fa43f38a4e0e0c31288b687d70a6428943e387a20f5e6f08c3287a303540718b12878b30dc06a8b168783035458443a598720e6e29c8c3486df035458e436581aa03021afc0d501be2bd21a0c4db0f990c4630e886e85f30f84114833e85e30f846c4409b81362a52017c3c312ce00ba144c833140100be017832084d714e45cd42518c6e03a211cc55b00960fdc4b78274820308d427c818102020aca10fcb790b6e2dfa05bc0b70f9e1382065c047016e032a0f7c94b036d04b6071811f804a13bc033c11f01b603540338371004a2bac40181ef091e353a033c067025a047c06d80d504a2070c012821f16e61ff4575421f81aa015c0128287137a1b5c27b8b6f16ea21741c5410f840e3402033c10f00ce087c085cddd0cf1019e087802500ce042c64c8aa505e208e4246826a8473009464f82391172004400083bb07b20e2c2328371066e32743548653051207d439988dd019a23ea144cc9f07b20eb417c839312fa1c140b8873905122eb2178c0250ace)) (q (ReplayFast.packedGroup 6 0x2aec1898da8807b009419b803d027e2b142b480ff1586065c41f8141151a29ec4228ac108c209c40c640ff8dda0f642b982270a7a2af40dd8181153100f61f88025059e00f4506837107160eec4b18569062604a445b83ef08f61d32020c5430082055401280e3096901060aa802500460fc40718cfd0a86009401e85730dda027c07f8a730082037c60b40ff8dda0f6401280510ad227cc01e8a3f1a0602cc06d8097179616340cb872b021d00f601281130ffe0754465837d119e03fc01e855111ea09920ddc573045608cc37683f110fa14bc1bc84b700ca074c2a9418d889a1e8a020c573045608cc376856907e2270c020806506f212dc0e988d512d1060616284c909e9055605b813f804a0fc41b68ddd06e20e2c1dd896300f222dc1f784ad0932180c0944101804a0f8a073c3e912e50396008891881b30f0c40f40cf804a0e2c1dd8d2511ad008e01180cf1aa6008c067856701b2055465e40d98a8230ba067c0230586159c1a840238046033c5878373046e1a9c1ce40cf81aa0b0c01280cf020207bc05040cf867a01441768dab07e215cc1238bfb0cbe08cc11580d9173a0a3403285750b12039400a40a1867a2c5a011c0230586008c0508333019d039602886ed0ace0dec37a87f4819f091c00a889b0619028601182c3014102de01280d501c6047c5b040a18046159c4b6812d0f29008e03780230a860ea2037c0d501c62d5201cc0db01aa2b9a015c08f004200e4073801d014200ac2e5806f121603446da40a1811e008409f803901ce007401585cb0a7a27644858bbc809714ec5314039809600e4037c08f004204fc01585a2809700e40478021005630b400e853b137630d201cc08f004204fc01585cb007224541c4853d0a82028466d4039811e00840158039003a04fc025806f0a820284670406f8e9e03440a9404b977e15043a78bc0807300ac01c806f1862352c015806f1862023c01085cb122a195a01cc039011e008409f8da6807300ac0478021027e15ec015801d0042023c025823f0072372a025c8c1011e008411f80390056007402584db1add012e02585cb0906271c0e383470dde0f9c0c6402b894e036c04780210056039c00e833b0f92023c32e813f1b9e023c09f8459090d00ae015808f004204fc05b80db01aa26ec07240b7811e008409f802b016e037c06d80d50ca6033c1c0413f804e159428280270bf902de0158021011e036c06a80b705e60e0417980d501b62bbc3a7854115e102de047802101aa036c015823f05e62ba401c80e48143116405040398096172c2ad8d49099a08e409f852708ee00e44c1402b804200743c88388804322a40478025004200ac0dd8c2e805712ec00e8021030200ac2014021811e08d425d80b7071a17fc01084a683032154298808f097602dc1c682350bfe00840df80490302182c15943a981aa2d0a12bc0d5169907de1ed820683a3150429e8d30816f281c05b41a3867637ac1ca412f8ab61dfa05bc0b7025e15046d2412f80de023c01285410c0a074205bc0b7025e316429e8d22825f023c0378025025e0b94047853d01b62f9400d80df183904be3028c50816f02dc097806f0a7a12c40d188b116c504be05b806f097102de27f854303ed008619d8049000e08d421f84f9004a008405b812e83ef13fc0fb84b1011e00941d4841483ef023c0fb853d1b9603545a441f78676171c29b804b08b20fcc6b8806307ee0e7c0c6825703ee14344d8439f873e34f45c644ff811e0094268c01d06e512d6679811f1951023e454808e895f150429e88cd19b5068e153819f0345111606b8b3c88070a9c6e54373867a313a1aec53b19510c36466815c84870d746584231867a31a20ddc53d005632e2037c06f118104060808c32836f32cc6588bd7194d068e121812f834605c409741798a0605e20d1c1bf101a0c14097c04713f6029c4a381ba814308fc118812f13da0192047c0a1011e03de4c986528197047c690408f811e01246d880a10196210c11a857309c20c32065c235087e06fc0c080b7853e0b2c0d140a1811e08d42b98a070976028405b80cb0ea206dc66880f718c106de19e8d9b025a1eca07bc2350ae6281c09684b08197023c03082a701ed02de16380b6811f12ec1b9808f0196194c5038444819706dc047c4030196023c4158569095d100e2d88402895f08d418689af09c1032e2d882350195100e0248235097618cc0b880a7084a100c28f85030a12026406188fe89531ecc08f8dc8894315045c3449381c22be2231c53d16f906f62a181bc878b030c004811c8697030c0048034819708c40df843f0bfe0f141a586c90b1e032a1e2c04702e20f14231421d8ab60f1c10e437786ee1542037c04b07f2090c0378524843b08742c18581121216f44dc85ce88b7116c0fa447b88f6145a243c5410a7a2f9223dc5270c420e0c45b434b869627ea055c0d101b62cda037c0ab00de06ea231c14d0102051a12bc04b015e02a412b818c878b1564270851f11fd0cf62c3833c873b034c5fa4373803a0e74625433391a21ffc466833311950b0e3ee82c286a325b444040a5814a25f219ec01d07c60cae0128251961e035461741d18a723132082c04d004a04120d1c23510be1acc48e8177087e0192080c11f18a903de024838b08f60402050c7a903a2044204dc9ed01f5) (ReplayFast.packedGroup 6 0x157413842a3858e1452138c043079a03cc10c8d3f0b060b8407c404f809e0f4402783d6848320a40598474809f013c19541d3867615843a3404f84e2007412081d30ac20d7c027838885270fd4078428f805e0992138c01d048215840e98d9f0d3a171c61c839b04cb16dc3c3424183a609041328c57003a14e462c826d8b8e0652132c24104e209b40e9424183a60994138845704e2001c1e081d304e200744dd899f0482144a138c00703a609c4618899f074909c600e822b1862307c00e89bb133e158c138864314ae16dc244804d01de2884059828f0257089c100815b02561f62147c3dd012e1a3c6c781c10df621042a84271832a0072136c99f06c909962e682db0039074e19582a3040a171c0e988808483158c2db8241075a238409c42418de21b8438283670da6181a102c01d0113158c04441b7804a00bc2ad84a5078600046db88e30e5e1e6a0c4c53d0a822de2031c5070311001e03181b704820814003801d114e1c445e3424180c606dc0038205185a0074115801d0ac606543bf8597074908ae2e682da840b018c1f141d381aa224a0dbc00700c600744a584a6809f013c26d82d70dd61e2c1fa89810eb601da031c1d300c608140db81d300c6138a10ec0e30b810816031826483f3037c57d4079973232a2031c06300f106ee1c78a668157377c055415f8ebe222a06cc3ad0de1033e02680ee80f301e406781d302be0364388843482170f3447240d983a6057c6dd407983a6057c03c40cf83a6057c67580d9019e074c0af8ab1000e1d3c21a40d983a6057c67581d302be2ab40678007071a0d4c38d80d9156e016c55a854105662aca06cc33502be074c2a0853d15661a2c55740cf83a6057c67581d302be2aac0dd810b009e001c1a980d91b7607e406740d99556036411541bb83a6057c67581d302be001c08585410a7a2acc1368aae82bf074c102827102be155c0d18543040a074c33e415f84e208140e9815f036f0cec37e888082bf001c08581d3040a09c40dd8543071a32b465480dd176a22040af8cb3036e13142e182990c3a205441e41bb837609c410281d30a86329c2ad81a2837709c410281d302160a3c1498543194e32a40dd88b301ba2ed412086dd0872087400a429383a608141ca428f84e208140e9810b0a86001c6538cad19520ce42ad83e1072a06ec0a08cb3196211a419f82270526375a138c20504cb074c6e54205800e074c085820504e209944cf894b066a1a2c14782b307d602aa159c3eb1bbd0a3e19a868b009a14bc1478b3701a2167c5dd428f8b3e0a3a132c00704e208144cf8264851f103406e89ff178502ae0558bba851b0d9c4d34271840a0cd40e9810b04e2171c1a0853d0d7e3312138c0070216074c102826504e207e430042718c0209b61a9804f0ab61d4c190840b0d8e1cbc36d85e51b3d09960e9832e84a30d84668422b8a7a12bc662412b859604aa102c1d30216081402689e90a5e04442a08868840b0b940e9c2510a86099429e822b04a2074c003820504da1c443a789b684db0354540426581aa29ea128c1d3000e0814115899f0a7a150c06a823f86761bf45a4422b83a608142e3833b021614f411581290d7e12c2115c33b0682035437e8b62813718742e3809b0bd906ee2e2833909be20b40dd87c910b10816085853d01b60354071804d16da14bc2cf8aea83f3013c0f7c32107861d4c1f2807703ab0e0c22d415f8d4e08dc147815e83a7042c29e854101aa2de4026852f0b3e35720dfc0d501c62842085c653094e001c08581bf03a6034c2d041d3926e259c33c80d3166a1d3c59d41bf894e034c0a9410b894e15a40df810b0346042c25380e11b91042e2538007033215a41a9853d03a6233408541d381c2333a0dfc569094e06fc0d182e50d6201441ff41bf894e0e540288569000e0d4c0df8753064219e4205852708be1b1a0dfc4a705c906ee19c81978ac214da09fc5610efd040606f8d82818f037c20b403d8a862d2a013c53d16f1008e06f80d501c61e845804007800e09440808007837600f409f8023032e2ccc65a833b1552034c0688c0b176e013433c80070e4600c401380c709023542063ccc1009a19e465d8cbf0ce62aa45328543194a03bc51880b3030232e429789e9018e1e5c39b889f0a5604320ddc03d027e0dd20cbc03d027e008c2b485410a7a150c65e8cb9021632920c6c335090104fe09f803d01aa05562a0853d02a9060617a8629040905565ad845516ad04fe01e806e822708dc1a48449063e13ac100410f8b8e10f43e5410b8672014429b85970ea60c8420586c706fe1cbc2f0854c819f1e1c3a983210e5e16dc205404192c6377a01ec03d0082009403cc807155901060208079004a00f42548025066e0dc41c583bb0216033c28486890de607d46b685e10d7e366a03cc54300f2010401e810f194e131407080dd0ca607e45da894b032e32b465885d3044e09b46e5410f807a0cdc1b8838b0776042c06785090d1210240fa85710bc21afc1c84041807a009408780411b91043e01e804119f103fe1038cb0808315a416783f106e20e2c02083131b3e180c45b4079807a008c0128cd701ae2d02020c2cf07e200946ee837112c601e436588fb04e6198a01ec023008200f40718025023e2b2201ec54307e200f455f83f10626277a01ec025007a)))) (q (q (ReplayFast.packedGroup 6 0x13f428a405d80ba069c04a81db167a080c496421f8016091a101c1a700ba0fbc0d38b3d042618e420480a513b9076e02e81db012a0aa20edc05d012a069c0ed86b10825076e0d3805d012a104c02e80950ad201440d3809107de084c204863909da0294113895d102e0b8c0d4857f038216b40d986d5082214fc1e88b5114062d3a0ebc1d7001618e427681db129a06ba04ac1a7012a2cf449686f9052a092c4ee409580a20e240d380950a7207ee0718b38812f0ef44a48384812b1be40288389052a069c29c8b6d1672092c06f8b0280bb01740d382f50726017604a81a7167a038c04a81a7149e2d6c59e8b7100ba2d341f28563012214ec5bc821302721a7406d88f707d22bc202ec095034e2dc450a8b5b149e004c02e8b79042615746318885122e109422981c1150a250410f405d802602540d38b710676293c50a8b5b16ce2cf40d883b302d22a141ee80b305ee037c220809705aa2c14114805d009a0d1c5bf820312e1025604a81a703f60bd619f83ee83f70e4c04ac09503f60aa60d380e3083107ee0718013034e038457c853912ee2ce204ac1a703f6025418a81a7055214fc5a242a9834e0bd41f783d10a7e15745a38d17169e036c0fc82e9050e0c5c572852f0b7229ec23283330b660aa21becb490c7e2dda18ac53f1685025604a81fb0ac6069c20c83ef0a7e20445a381f90d3a14bc07c42e9968e07e43528b50858b14ec52441fb812a069c0098315058a1a8413f81fb0d260e74162831500261a8413f86930dee070419a81a70a722ddc5098a4d128205a454041fb812a0c5400986a104fe0ba40d886f703820b140d385630ef207ec1a3822710220df40d986d90b1a14e45b18a13149a2a041ee8616812b069c109809507dd0bd659a8a471676283c31f8b30812b084c0d383350026025429c8b63142629345bb8b5707b605a454080998882218a04ac013066a084c0d383c1032a14e45b18a13149a2db45ab81691502037c1ee844101661b9458180950876058404c41a7834e15a438980d705ea0fd40d383910426102431c80a501a630621c8c39101aa228a1c8c0d5072102962b48051014a04121c8c1a7195e0a5437c824b07210bd60d3805105ea0e241cd853f15b10e6e17981a7042618e40d884ed05fa10241228051071215a404886b10a7e0e6a052c4db014a0b5a1cdc0d509da18e417e81230ad201441cd824301a22ed400d8835181223140a8881705c61f4c2ee87bc88130ce40cb85b711850bd620480d505e9102606a81a7109e0a5437c824b0a72106a1cdc0510736298a149c4cd0525092e26d898104950fd606a8cd2834f069c6b083f5034e14fc06a867c87ff002c4ba43f5834e358406a81a70812004c4bb8360834f03540d34393802614b40ef88c9070e083c3f3803a834f069c355884f034e08440d88315058a1a6413f82a70a29069e0d38393072233245368caf0762009465e804d109e084c2ae897703fa002c51d83690c761b84670823d15650e4e0d383ff034e0e4c29f80328727069c01283f508561574109804d03fa089c352852f034e0e4c21a83ad01f21b8a21ac53f01ff32b465983db0c621c140d08d1701fd0e4e113823d1ae614fc55383dd07261c142db86548857213c0d3c1a701a63054009833b1bcd103e0778a3a834f004c0d3840f0426318c16286a10d2609fa212c2c5118d103e012889d034e004c19d8539198a29a466c83db01a630440b4804d155e03bc22082290c2e28da0d3c69d0ac613cc012889d034e14e40ca833b084a28dc1248075870e077c296805900ea103a212ca6900260cec0b48aaf07ba110437280b3012a10ec06981610132304220dc0d31821106629f8b30882f0cec27e441581aa038c5b044138a7e2d1a206c0e306bd01fe01f807e881314e406b8cce8117003c045838a88072a9c6ec803287ff14fc65343f58a7e32921d4c0d50c010df61d480d506f9058e3868162861b003c18641dd83ba06a21f7c5950e7d0fae43f8b4687d31a1409387370a16147c3ef43e789ee05c46b3813087cb2dfc50a863f16cd0f5e232841287a32d2c29f8b7e86bf03541af43859b6e36e41c289b0879b077c328852c86fb037c57e435f86fa0d7a1e0c53916710ea656d8c0a874b1724599439d8a722d5a1cdc3891b390e460698c14871f26c43cc894e87170e2c06b87511bb229e21c5c35f1bb22ab21c4c55b078619aa1c0c01312310df66ec8a7e86f7035c51a42cd859a11721b9c0e30b690b0e24585c7058607121b8c06b085603a21b2c3f9024d0d863a8835f86be2cdc0698c0e86bf035406f8b0086a7019400081730d9a203c30d43518832106c3464349809a2182056c73703e202b216dc04d10660b6a1a3c04d041e0b1c4a1433f842614b2187c30f029a1a04270433380921d7416d402d809202bc053842500590b6e10082db03f90cbe30a814d0c421eba18fc61f0be109061f08240861b086c0d542f58a72333a083c465020d069e0d38cc885e708240ec891e82b7056c28787d8833b1b7c10881d903390bb64198563009a25c410082db84120b2c03242cf804a12d2162c01310990b0e2e187e4806707e4019415f8a4e128a063c0c702bd04b60cd812c80cf066c033402b8056001a010c021000d023e04780068087010c482404f809e13ba159c4c51b2103ae22380ea84e3) (q (ReplayFast.packedGroup 6 0xb6c5b58a7d09b22d9202dc00b0d56002c001805d00b60cdc012868b0c821f04046807900c2273c0718b7516de0c5c53f4061966e2cfc5a08b3b056629e202dc00b00ba016c030845500dd0186001800b042614b402d805d00c202f400c808d00d601e40718373037e02c431f8b6e80f3084c074855d0e8a01240fe822d0eba28143b587ef0dc615fc16685470be901ae035800a80c3002c02e80130529016e005800300ba291c599821300b62cc41d880610d220da42968a0e80c30f741ed8a790d722cea02dc013123225dc2498b36801f009420a400b8006002c0078b450006002c444400f8006002c59a805d07021052005c00300c2002c02d800f012a2d2402e8b570422216c36f852d16ee070403c8a1307b62dec4148d771379003e02d80610006028c02d800301fe016c03080030202016c0058061000610cc29d805d01060c64007851b10b601e40fc819d01610256012809c80b7002c00788b90016018402e805b00f201bc40e8335001e000c071840d012a2dd426c8b7280b70174005800f1231002e03080030016009404e800b00b6018400180a3804a040202dc7c100170184001805b014629345ab809d16920ec402e833b0b8e364c1be8b771426002c1e6816916f604dc54040a380b6028c0018061020314ec0718b468147016c00180a301ff14ec5a140a380ba171c19d843300c2000c6c982c50146002c1e681690a7602c65a582e9169e136453d40a3876601742e3833b1b26028c29d80db08662d2c0fc82e9169e2b9420e84d908ca29ec1f3824e814701742e3833b1b2615b416180db0731016e030800300ba004c02d8919013b038c5b6405b80c2080c037820300c2000c0718013066a01740d88a4b0766016c5b9835f020204dc0dd8b6e80b70cd43dd805b16dd01860018b39125e004c45c809d00c2000c5998203166e20740d38bd7168102760018b3f00c201e402e4061800601843e08b3280c3000c0308b3f1672291c1d9801300ba246459b8469120210740708a7916760bb457c40618f82000c02e83350f762cec59c8a470766004c599805b851a1a6a001c00300c20cdc02e805b0d161aac3e0808d01aa0cdc02e868b004a1afc06b805d0032084c2ae86ab19ae3354668867301a6303c4bb804d0a5e07fc0fe82c1044e022c34f81b3015607040d4827706a616f42f1408b8e5a1d542c886350b5a196a02dc0d500b501e642d8175103a1f0c041831d0c3a022c04c88f080b7000c3e080250097035c03c400380061aac06a805b0752016c662816d0096000a04cc3031025022e2e1880f0621020e007851b04360c340d781d91411016e001881d01aa016c001800f00ba08440ba869910b61b7c13c81c10106022c65b80e1033a302a045c003001e084442d86df0382105c041ccbb15521c6c36282290d1e1b640588d5910ae020a02dc003042214b400187130a661aac007809900b6035c1c58a35199e0da41d7405b80ba000c34c817504f21b7c0ec80650132070442d82110d56003c045871b00b619f41b080ab04a20fcc1a48173013a0494181810680b72a9c5568ab70796016c06e8ab515160a5c248408b8e2614cc045409980061b7c0e0885b0f861aac04c84171522157c2df409980ba1b7c0e0885b0f86003c20b8919195a157c553404b801e076a00cc55d0b86050448480188007000c02580d506e9012e035809900060354457400381aa000c051804a81d309dc0ee40a3875201ae22a805c8097000c662809902da000e06a8002803300144ba40038032026402e804b0146084c05e800300d614b4128863b06d20dea035c04b0032028c02e8099017a000c1d8855d0426171c296806b0c7610741b480d101a6119450e8a1b038a04c4026814303fd01ae00c80990096028c02e80bd00060cec109852d0b8e0ec42ae856b1472034c068836918262efc34883d90e3603a4218806a80071574109805d0ba229ac53883db0a5a282c41486fb0e0e10441db8a55009a25dc0fe8003044e07dc53740a38132006402e80bd011b084c2db81390572176429084270f8a049a025c0990cfa0264531801900ba012c109855d017a00cc02689770a5e07fc0fe800b011a0b2c11380ff075a1c5468b81f10486048c051404b8096006205ec213117602f445f404b8e22017200cc0d5003100c610787ee8033035c04c805d0096034c00c8cab199e248c608833b009a0aa466c869b06d2059451b401981320d7404c81df01320f542ed82d50032002c29d805d0b8e32b4202841d08ca093c0e2813107ce12f40b084f1154d00660ef85db0a76017402685c7067606c4656840307b605a42af8229068e00c40e08819011a06b428c801903550b5616a80788377158c28d81bb068e0b6a176c51b03750b5602e82a98676063a0efc53b0065012e0258a688133035c06a809900ba004c0ef829592ee24641b041df9232333a04cc0d5013106ee35c820f05d9026610183750ad601740ef81bb04060ea406b8013066a28d414a8cd107b602641c542958026017428d83350362034c6078169068e0bb213fc0cf06c1077e0ef88c900b20e9c1c385eb0f1a15520ddc1bb0407004c0edc91900b9069e42d8b3a812b216c5b7405d812a038c0ed805d004a069c1f541db8f82017204ac05d034e2cf43e0841880bb01740d8871302ea1a64299827f05ba) (ReplayFast.packedGroup 6 0x14cc232849f095600a42a78193044e27842fc40938c4614d430889eb13fa046c492407f8a6a12fa014c3270f060cec19a8337104a1d2c07c80290eda1da43b785d50c5a347a039c33b0a6a0cdc03881d90c2227ac24b89f705dd01c615e82bf0695010e19d8069066e126c150804300e2010c19d806905420cd44b0833b066e126c19a807e80870cd449c833b00d20a8419b849b00e6026465f8c53050a010c3b8407386760cd449d403786760cd401b80730126037449d4099866a11ac3b8828513b5024e19a893880e70cec01b806905420cdc24d833500e201cc03fc07f13562e5203fc33508d21dc414389d280e70cec19a896080e30cec19a833705161dc4239846d13ad010e19d83350086273419a833708d633c2021c335126500de19d80690a6a0cdc0028043012600dc02780c31ab6029c0bb829b13ca1a9c19d80690536001400480eb00e100de0498043067601a429a8337000a002402b80370186356c0538177053603ac4f2807180fe1a0c1f68599066a14d4299833900ca0f1413d825b120e02fc41883cf0afe0c7c07c403780ae024c19d8069066a14d400285330672002404c829b13360c1c17d8305029a1384290851f0a020484306803700e601c408e85470c3a03da08ec3350a6600ec30e854501ef16040ae409980ae024c021833b0a6a0cdc002853317c2026407b820b00c903ae19d8535067203aa07bc33b0a6a001419c8159028e03ae27087670a02185204cc33b0a6a0cdc5f080570126010c002833905960c3a01bc0370a960472049c0430132013c0d3809281330cec29a8337000a030c41c80a7039a06144f2409380860264329853501d60cdc19c833b09d217dc19a80050a66076c100867505a20c043078615095a125c28484c70eca1d8c3b987850ef60a140494099866a14d4002853303b6080433a86bb05a20c04307861d0a8619fa021c33b01ee020c19d80690546026419d8069000a14cc00482a303fe20cc021817b0239026619d8535066e001412981e500ca0c0c184830b0131020e002853300121d7410a808303fd0266197809880ff0564494807e83b7001429982010cea07f417d866e810302040ecc2b1055e0d2a040c2fb0012020403282df00fd075e061800505ba074c4a682ff00c9074e15b82b5069504f619a813c839b00141818305014d055e0ab84c2838b084c2ae88728383072c3a081a8837f009456b8ac7157a06643a78aca83772a1406a8ab281630c4c1e183210f0e108c05841b9839e0724109855d0fee1a540d9c80f035106be1c08006835b06b400381af00261c9400341af922e06bc29d8a8101aa2aba0d7ca7b01aa2a9a0d6c1a7035729dc06a8aa2834f000c02b804e833b013c326815e830f0bf4122417b85fa09541224179837210ec22f417587f6001a0b6c1e50d1a03c42bc85a8808f011c0b6825d069905ce20a860082db02d438f834c82270144089416b83fe080410b883282cb08ec0288289042e01e42764125860204920b0c0071056008203ec00300f9057e19e8c2882930b244e240238ca6008c4aa414388c2126c225826f0f0104e60e98759099a0d92034c069011d00fe061803f02e2223a09bc3a7070e22f425984508263015c001801d009e08f435384a6824f03e4408412582b61f6a04ec36d0139041e153806a820308f43bc864b07f21d64272834281ff03fc06f8d8a81ff2ffc0708c72817b0f6c47e40b1830e073413a40a38a7a1a8a04fc05106421d4c1d0802f07fa162a042c6bb078e1f44343808502d6030c04f409d8ea61e642034095800608c2046c00307c5020e170807e80d703340bc84e080bb19a42bb89cb056a155202dc50100ee12740af8d3c8097067c02384f702e205e40988437085d003e0c8800b8f9a110c00181b11b02098a001c003008a000c02e81b10016006400780030016084c27682c10c72089c02e81d70e12156c19c85d1036222cc074807900b6012c035856f0d5a06a4134826716ba37045288a1704822a1a035c00300ba002c109863909da03a422a875d058e0d8202dc0d5001f0174001800b0362003c00cc3f1042618e427682fd0ab61cc407486ed0ade0914356887d0b7a0de42a8400f80ba000c0058455042618e411381d70e1201442ad805b148e2ccc59b8b31141e0da40078b3f08d2064c42580e115f214bc00c80e9106629e41208b3a80c3084c38484ed0c7222ec438825904ee253202dc00b00ba000c22a82130c7213b411381d70ab60184074806b00f2035c02d4079845e35fa035c1b10006002c109863909da0bf4007805d01d20a7422a822703ae1c24028855b0c9a08b43ae8a050ed61fbc16386e30afe07042a383bf0b5a17d43d5845d104a147c08485fb07b206cc36a84110b263532030c05d0006002c22a82130e1219f202dccb714ce28d466882411559003e005800311660172005c00f000601742b4800b00b6038c3bf8b6c8017003c6e1800a80b714ec005c00f0016012e001856900ba2cc4071877f168d00660b8844f005a1b3419981e501d1003e06a800f0016012a007c0030ad21dfc02e400b80ba000c2b4877f0e121be43c9820f0412004c28d8065001e002c1b0400f877a0e3a005c4d502f60b2c0a440038006016c59a800f0006016c5a98b35001601742ae8213003203a45b480df082a2634352852f0666))) (q (q (ReplayFast.packedGroup 6 0x15a410981ff03fa14fc03880e900f23264025852f018600bc028856904260e2463f853f00e20ffc514804514be07f4113819b003203a402f8333048206aa025c0c3005e01442b4821303fe25d4593838918fe14fc03883ff1452011452f8061012a07f417e819b1806012c462883502a2069419182e30e9202a42bf8019193a048c64c854900be19cc3df406180a20e24061802f100231fc0308072805f15a401781608187030c27d400b8396002a061c433005e023a060c0d3165102fe0698bfe8173150429e80710012297c4bd8c96816330040698b20815315840b2409f8012062202dc04900b5026e012809e807300e41d2406f80de0dd204cc71d02c1025e01080ec812b2cbc06a8c7a812709c45364087804a002402a8265013d01de0c7807080bf312c0018c8880bb2d3c5a488871699016e09d808680ab062406040278006009c2a080c0804f000c0138b18809701442b488c5102e06a2017c1c900a215a40dc81cf02260d440178695036613b2017c1cf0a9e1c5c38c871c8047008c5914001842615742db8811024e071419182e3000205aa011c0d518dd004606a8a44801f1504610400b8e32153a004c1990886171c22c800b126a0022005c00b0c5612ac23c802313390026008802f04da003c005862b12ce009424e80b900ee03bc1e4841f0f9a0e0402a8371004200dc0d5803f133e002452e8c8b0302289a017c4590f9a36040fa400f8b8e0654005862b0b8e116402587cd049e121400784e70362012c22a85c708b2093c23c84850f9a259c07780030022002c315802500ee016c1bf81f5085222d4475862703c6096c192802f139617ca025c023018d00be07d86451285008e00885c708b200941a089190f9a093c280849d0a4e12ac0fa805d02290046005862b08b2345c04d400f805e0fcc011400b88b2002c1c0816f0041002e007800b0b8e1164012833519222cbc00887cd049e03941c084bd08f229846158023007e267c3a781ab1946012c0c18c0700be3282011c459073e1dfa008c00b0d9e003e0058095188a116432e8025001e06b40088367054a268c3298007097a039401f899f0045004600883ad0125004600781ad012a311422c865d004a119c22187cd0662004423284bd0ca6001c01f802307ba03f2049c00f035a024c3708025001e025c0d7869d1919024e00780950125025e00780950126003c0d68c4508b219742e38025121a1c146a387cd049e03941c084bd08ca194c00383550045025622c81ea812705d401f400f81ca11642e387cd049e3604007402399162974591805f1845003e48c801312ce26b422c81f5188a278c3e687e30cba133c413832d0042008a005c0250006002c02b869d09a1002e012800b1982009400580d516bd002e0058459074e286406a8a3c8017024c0728459001e1c04005844306d607d2005c4590b8e002c02e81c707922364221405d870618940fa85ed00ba17c2005c5c708b2003c3808095049e11941ac836703ea0f4c29385c708b2003c38081c7012a005c0058025049e11941ac835b06ce267402d853d13f102562e38459066a00bc0cb877f07e60e7c0e340938b8e11640078701038e12f43858003066a0254127846506b20d9c0cb81f508de3172007c0030322003c049809706de1a7c0e189bd01aa2e2204bc0d51431024e049826d0129024e2e383350a7a1afc66f40838a7e03d2040c541006d01a61d0806880ff092c39e40738a7e01c2002c0051af101c659680d518f101a6147855b07861924017802507fa02c40db80010c7a36dc3c381790e5e102c294806c80c70a4c00688c1012e09f2021c1950bc222f201fcc7101aa2c9201dc14b00c60512002c5330e260012004c009190e0f7c646400987c20f74649400580120cec0348335000a010a014c1ed18e50016004833b00d213ec004833b00d2001409e804e800b0014194802900120cec03483350a6a0cdc01d86b90ef2075c038807304321fc40a14005867601a400480ff000a14cc01f807f0fe620cc477806480ff002419d8069066a010e26b815e807f0cec0348099054500a6004833b00d20cd4014804f01fe1ad40514029801200fc0e98071005201cc02181e10695010e19d8069066a0cdc08d8867028500a601f8117005100fe00285330106082c0b3402980120cec0348005069600a43f681670522040c07f4037803a308a004c337001200dc01f803b00ae30bc00e87790fe60524040811700fe00a201dc0a9047a020c01d8117005100fe01b80090086024c01f803b818614d405480830522045c311803b0446183a054c0c3000a14cc6ad8805014d026600285330646020c33a403f801200dc02184a708fe00fa049c4a700ae010c01b8009066e11fc01f84d080ff0d2c15585350cf6152c3074043806e030c004833b00d200a408b8119008601fc19d817106c101fe19d8337000a02a40868509092900a6061833b00d20d2c155803b0e7604240148043839a0a7201dc00502fe177c05440378676013c19a84d6806b087433e4029822e0abc0844009867601a429a8009006e0c6c1948323008601cc0d3862301260ac4157807f006a00a43068767013200ec2a74099834e001429982010d7607f416882eb028d00ee2cd8244805300dc004804300e6024c15882af00760d9c01a80c50c460ab414181a70646) (ReplayFast.packedGroup 6 0x32e466789630689006606a800a802700040058003003a004c00bc0d51b950056000807d000606c42474013801603540098009001a00040018d9b0039004e006800100060074005854101aa034c0688cd3182a006c5e0400d81ae002e00080030142003429e81fb0002000c050800d0016150c0718b308017002c000800301421504495800c8017002c028832107b2003400980dd0c9200040d880850ad2001c00180a11166005459d8a4715c62cfc5078469038625041b0890f14f205c4113802c802b038c0064013801600040068013000602842a1853d16ae01045a440138016000400180a10a86001c00986490069004e003806f0002000c00581b1010a0c4c00a82468017002c0038172801b002c0038001000602845b083390ad200340a08a9c801b002c0038b6100a2000400180a100ae2dd45b781b116e62cdc14385410a7a150c5b88b6d168e0274042864906422d5450883d9001a13640e180df15d629fc0da80171601003602b8b750b0a14f42a183d916da0c845a3400b800e000400180a1001600345b7801300022dcc02b8b7516aa0f6c2c28aeb071a14f42a18b6d168e0cd459b84d90d5229fc580804900b603bc035401380ce2cda006c00100060284005800d0026150c07184c5167e2cc45eb80dd1b222ccc5718c8314f1004e000805701c62d02006c001000602840068b59025a2cea006c00b1702000400180a100ae2e0c1c6800713fe2a0c024854316960cd407780e101ba194c0838aee8017000400180a1001600f400580010006028426e800b00020cd400180a1110e2b32005c0010006004c00c800b01c2033c329400b8002000c050800b001a004c00c8541098a0f6c07183970e0a351c1ab8367000606c41318b3c80330004003800309ae0282009c001000e000c0508135000e000400180a10a822dc42e18aff1b2900360008003014215040008003014200342a1853d00262d6c5a18b570b862bfa009c5430a7a17dc0008003066e01743fe848d01ba2bc2006c0070002000c5aa8b710c8212342eb400b8002000c05080570942000400180a100ae150c5a88335110e118a003c001000602842a08001000e000c0508543169a14f411f40078002000c050800909ba002400080030142001c23880010006028402b800900260094005800d000e006450a8b5b170a070c4a0808703762d9c1ed8dd115e22cf406f82870ca6005c0da40198002000c2a080a0802f119404b40139a2e002401380008017001c0048001004a0cec00180a100ae002c0b48059075a005c0098d17013d005e0008003036204142b7809b0265004e02b8541170e2d6c5b381bb170a1bc405d82f08017001c00480250676000400180a10a8228545ad8a4f038625040b481ba800f002400080030142015c13880548003000400381c90372073c0f387a90032008411981f30d2a002c04c806503d20b9c00982990076031a009c0070002073c0dc81c9053e005c1bb801304e5002e00581c08043000428e80068033001c00082370a39005e00080070392073c01881108027149c2168156800f0004003823500421fa40478025005600e2005c00b0e32097c261401182e201342b1823d0d7200b435d834f016a0bac20084e1028d0006000801109f62c9a008c0d70052000600080250045003e48b8d17024a1f62000c00f0676063c0088013001e01c42a080830d3a000461040118032005c0078563001201c429c8541012200bc01b80450d7208f401f80110b4e02b42d54045805e002403885410a72003c02780010c2500fe017800f0ac6024400480710a721de435c823d08021bfc01f82130c2500fe03885410a721f646134037832a003a017c22b001d0066009800f0ac60cec0488019031e1ae403885390a8200bc6108a1f026e309a017c213049228aa00cc02f0032171c03885390a82013c109808300ea28aa017c00f003217342e380710a721504027852d000228aa00cc089001d004e007833b0a7e01da008c2110432309a007c00f18ee148c007c00f008a004c03880090ccd003e022853b003200bc35280250a8600dc022800f007e0f6c04a804d0aba084c1ff81fd044e00441d88631017a1c140d08d17040e28b2008c6ab002101160128045006e004c0388009124d01160098071001231b4017804d008a0ffc1264045944a011429d86ab18e90116007803f06d218ec52d402f92ae2562009c02501022cac29f802f105e0cec0098168805f00bc2e680950b9614c429f80450a72012c63a8b1f04c202fa025c0df01aa2bdc1308b28808b003c01f83db0ba231b464286a918020134041821305e607f40c381fe805f0cec35f85390c25006606a8b28801f00bc00c800f00da012c4ac801b80360412007c019008a018c029800f027e0572029c21f0089012e0178956808b0114029800f018600bc2b48713033a02e405140458032003c01780510ad201140258c0509b61bac16b810f12fa31d403885110106036c4d8807f08f22eba025c02f001e0302022c02f00a200642b485390a7601c4004810f1642136c03d401981860062014c0d518e5003e061800f003300bc014400f825e00bc0288801001e00642a18025009e04e401b400f805e01c4034800f003300bc028856904260e2402281fd003211540388409014a14fc0584019818600bc028838918fe)) (q (ReplayFast.packedGroup 6 0x9fc00280090002000c619854119a6004400d80151986004c29e800f199d00560028a35155a00040018c33002a299c0c58d9a802b00141ee8001000630cc0e18057009a250429e80b319a2333c3478563025500460028001000630cc51a81c300122ab402b804d004a00440c68a670a7a02cc667855d0a5e0eec1ec85290d1e089c114820103fa005c37f801c802300140554009800a00040018c33033e002402b8b37066a03440838bba801700140068001004e0cd4010805701aa002c58080110a822dc429e801516d90046002800b0002015c19a800314fe364c2e780cf1422070c4de853d0db22db41698d590316003c5258b61003e047c1b3801b008603640fa400d804e038c010800d000a004c00080570a7a04a42e780d7001e2ce2006c00d004e00446ef84c11006039a008c00101c6008402b801b002200a406b8a7913fe2d02014c00502e5004600280010006194c026802100ae009c07780110155009e0028023006900961f880128047150c010c005011a000200dc00500dd00563bc823d02b61f843ec400f80a207ba004c0050202004a003c9d1000b008c00280330036001c2a18256800f00040048005002a009400383dd00560084019801b00ae03540058b7901de042c50a800f149d0026000800500060882002c0330002000c0028009167a009c02688b0804f001401580330012336c000801b00ae009c6708093002a009400383dd004203bc51d800f838602cc3478227001e0802013c0010036015c01980050012339c0038025002a000c11480270b9633941788d910e5a132c34f8653122601342074027800a00846cf4005804200a40024007800e00cc0dd80238b8e0024010833b1b260012010c01b0a7a158c00c80210ac6157401980230002006c02b8cdb05862ef2010c5630aba14c400380250002006c02b8015004e00ac5578cd919be008466e4027800e1574019801b004e00ac69780091b8d00ae29e801a804f006c015853d004d00ae2ae80010036015c01581bd00120742015c5630aba006c00a8001062e2fa40048362804f158c2ae8033003606ec2a181be800f00ac00385630031001e19d80070072001c0008003000a08f43bc800f02b9001e018802b0092000400d805701de0a9c06a80070d7208f43bc80270c1200b2018c02b0066008c01b80310076002406a8af0807700cc011833b17a200e60c7800480631574011801b1b9e0024243402b805600e4003402b8002000c00a80d30ca6012401980250046006c02b8039005600240778bc119ce338401882e502e20a9c672855d005a025c339822707ad00ae01580048073006c014823d0ef2002400782e48067150400d40258066006c01281548067035401940378a86006a019c025003600cc0048d50806700944a9801a8063006c68b82e4805f364c005402b8aba372a011c02301a2001a014c00100060cec0c78880804703442b180db00361dfc0a9401d8fb20ee42d2401b803a171c0008003040a006a00ec02301b600a40008003009e006c00e8779047a2e7c007826a8053000400d80230262000c00e8563009e012411e86750d721de419d816900522014053800f019100a605a817d015d009e1538046804700040018023185a002461c804f003600743bc823d0a72003c61a40238002000c027801b003a08f43bc800f0002000c00d801d0ac60eaa00dc00100060caa00ac0010006006c0118027009e005400e40278046000403e8027005200ac004826505c900ae01380230ad2068a014c0130045009e011819900460004013807d0006035404340278a86150412b40238046150c0138023005233d400484d2805314f4011402788aa008c1da85bb0047006c0008003009e007411e87790046002462c8539001e315a011c01b0002000c00e804f0ef208f461f800f0002000c0a7401b8002000c012801b189215042a18d15001233a200dc0130002000c00a804f0ad201f400d8025051e1dfc677401b8002000c00a804f004a1e7c0048cec802b000403e80030d721de411e82d907f2193416f816d1ab60892002c0150a86001400580d51959001600580d7002a150c00c8ca90122004c00d8ca50002005402b82430002015c6598ca707b632c42c28bb50676000c1ca85c7006600140108aa7012e03342328664804308a42e987f905f100166e5800100ae32cc35d80f30432001411382c1145e244c34f808a8037004c00a8001000600342a182ce802f00940658cd0802b004c0008003067a134405b8c368027000400185690026005c02740138016006400d80130a82357a009c013002a0084011802707860752013c01b09ad008e1fb823909aa03c2010c3610037004c0978013013600641ca4015802600541898543004a00d200ac01b002a002c00c802101ae37240828543006500860008013036215bc02885690006026c32483210ea60f0c20585270e5e1b1c21084950afa16042f4820d0aaa0aec0b181090155006e00080150026014403e80030b3a006c2a085430dce0e8c1ca847d09b2343a00dc00100fa006a00ac05100260054000807d0b3a002c00180d51101006e02880130b3a33ba00ac8b30027004c2b4800b002a006c29e873101aa32e200dc5690002000c00bc73109a1005600580010006013c00b80010016004c0c68015020a0354001804f0a7a) (ReplayFast.packedGroup 2 0x28d1b000a008c01a802100020cd400185410a7a001c2228001066a000c01085410a7a001c2e180d7005d001e0028cd3110e333a001c0e3000603540028a9d0041000e19a80010f760062000c00100060a040008006800700140008cd5000a03545b94001800a009c006800b181e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27440 : (runProg 6 (evenMask 217) (s27440,get4 s27440 0) p27440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h50 h67 h74 h85 h89 h110 h115 h116
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s27440 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5480,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u85 (R Z1094 u81 81) 85),Z6696,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨Z2023,Z7413,Z2023,Z2023⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z295,Z5738,Z295,Z295⟩,⟨(R Z1359 u74 74),(R Z7048 u74 74),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2226,Z7592,Z2226,Z2226⟩,Z3256⟩,⟨⟨Z557,Z6040,Z557,Z557⟩,⟨(R u96 Z1602 96),(R Z7195 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2428 112),Z7752,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3651⟩,⟨⟨Z771,Z6340,Z771,Z771⟩,⟨Z1857,(R Z7288 u74 74),Z1857,Z1857⟩,(R Z2783 u114 114),Z4652⟩⟩,⟨⟨⟨Z178,Z5560,Z178,Z178⟩,⟨Z1140,(R Z6795 u89 89),Z1140,Z1140⟩,⟨(R u112 Z2061 112),Z7491,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u116 Z3086 116)⟩,⟨⟨Z340,Z5809,Z340,Z340⟩,⟨(R Z1410 u89 89),Z7092,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2248 48),Z7626,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3331⟩,⟨⟨(R Z614 u74 74),Z6112,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1647 96),(R Z7217 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2474 112),Z7799,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3764⟩,⟨⟨Z920,Z6424,Z920,Z920⟩,⟨Z1906,Z7318,Z1906,Z1906⟩,Z2833,Z4965⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5630,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1192,Z6843,Z1192,Z1192⟩,⟨(R Z2131 u73 73),Z7524,(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3137⟩,⟨⟨Z379,Z5834,Z379,Z379⟩,⟨Z1466,Z7134,Z1466,Z1466⟩,⟨Z2306,(R Z7704 u89 89),Z2306,Z2306⟩,Z3437⟩,⟨⟨Z659,(R Z6184 u74 74),Z659,Z659⟩,⟨Z1749,(R (R Z7247 u74 74) u89 89),Z1749,Z1749⟩,(R u50 (R u49 Z2531 49) 50),Z3860⟩,⟨⟨Z989,(R Z6528 u89 89),Z989,Z989⟩,⟨Z1954,(R Z7350 u89 89),Z1954,Z1954⟩,Z2890,Z5147⟩⟩,⟨⟨⟨Z276,Z5692,Z276,Z276⟩,⟨(R u96 Z1244 96),Z6970,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2187 u74 74) u110 110),Z7548,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3181⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5871,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1548 96),(R Z7175 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2342 u110 110),(R Z7727 u89 89),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3514⟩,⟨⟨Z724,Z6264,Z724,Z724⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7265 u74 74),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u113 Z2719 113),Z3886⟩,⟨⟨(R u116 Z1035 116),Z6600,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1996,Z7378,Z1996,Z1996⟩,Z2975,Z5309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5493,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1122 85),Z6712,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2027,(R Z7434 u89 89),Z2027,Z2027⟩,Z3041⟩,⟨⟨Z299,Z5746,Z299,Z299⟩,⟨Z1376,Z7053,Z1376,Z1376⟩,⟨Z2230,Z7598,Z2230,Z2230⟩,Z3261⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z6062,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1606 96),(R Z7202 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2432 112),Z7761,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3668⟩,⟨⟨Z775,Z6368,Z775,Z775⟩,⟨(R u116 Z1863 116),(R Z7292 u74 74),(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2795,Z4732⟩⟩,⟨⟨⟨Z182,Z5565,Z182,Z182⟩,⟨Z1167,Z6811,Z1167,Z1167⟩,⟨(R u112 Z2070 112),Z7497,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3101⟩,⟨⟨(R Z348 u67 67),Z5814,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1431 32),(R Z7119 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2269 112),(R Z7690 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3341⟩,⟨⟨Z621,(R Z6128 u89 89),Z621,Z621⟩,⟨(R u96 Z1652 96),(R Z7222 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2482 112),Z7815,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3823⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6444,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1922,Z7323,Z1922,Z1922⟩,(R Z2838 u115 115),Z5028⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z5652,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u32 Z1215 32),(R Z6907 u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2144,Z7531,Z2144,Z2144⟩,Z3147⟩,⟨⟨Z401,Z5851,Z401,Z401⟩,⟨(R u85 Z1501 85),Z7145,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2314,(R Z7709 u89 89),Z2314,Z2314⟩,Z3460⟩,⟨⟨(R Z667 u73 73),(R Z6198 u74 74),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R Z1759 u114 114),(R Z7252 u74 74),(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u116 Z2673 116),Z3864⟩,⟨⟨Z1016,Z6544,Z1016,Z1016⟩,⟨Z1962,Z7354,Z1962,Z1962⟩,(R u113 Z2930 113),Z5177⟩⟩,⟨⟨⟨Z283,Z5697,Z283,Z283⟩,⟨Z1307,(R Z6987 u89 89),Z1307,Z1307⟩,⟨Z2203,Z7563,Z2203,Z2203⟩,Z3202⟩,⟨⟨Z475,Z5934,Z475,Z475⟩,⟨(R u96 Z1558 96),(R Z7180 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2346 u110 110),Z7733,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3533⟩,⟨⟨Z741,Z6288,Z741,Z741⟩,⟨Z1822,(R Z7270 u74 74),Z1822,Z1822⟩,(R u113 (R u85 Z2726 85) 113),Z4452⟩,⟨⟨(R u85 Z1072 85),Z6624,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z2009,Z7391,Z2009,Z2009⟩,Z2984,Z5392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5505,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1127 85),(R Z6757 u74 74),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2038 48),(R Z7439 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3049 u115 115)⟩,⟨⟨Z310,Z5788,Z310,Z310⟩,⟨Z1396,Z7063,Z1396,Z1396⟩,⟨Z2234,Z7604,Z2234,Z2234⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z588,Z6074,Z588,Z588⟩,⟨(R u32 Z1629 32),(R Z7207 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2436 112),Z7767,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3677⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6392,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z7309 u89 89),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R (R Z2809 u51 51) u53 53),Z4848⟩⟩,⟨⟨⟨Z186,Z5582,Z186,Z186⟩,⟨Z1180,(R Z6830 u89 89),Z1180,Z1180⟩,⟨(R u112 Z2076 112),(R Z7514 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3115⟩,⟨⟨Z353,Z5824,Z353,Z353⟩,⟨(R u96 Z1445 96),(R Z7124 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2279 112),(R Z7695 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3385⟩,⟨⟨(R u9 Z631 9),Z6152,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1657 96),(R (R Z7238 u74 74) u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2515 113),Z7847,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3828⟩,⟨⟨Z936,(R Z6500 u89 89),Z936,Z936⟩,⟨Z1931,Z7330,Z1931,Z1931⟩,(R Z2862 u52 52),Z5056⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z5678,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u32 Z1221 32),(R Z6915 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2159,Z7536,Z2159,Z2159⟩,Z3153⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5857,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R Z1515 u89 89),Z7154,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2334,(R Z7714 u89 89),Z2334,Z2334⟩,Z3498⟩,⟨⟨Z676,(R Z6208 u74 74),Z676,Z676⟩,⟨(R Z1763 u114 114),(R Z7256 u74 74),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z3870⟩,⟨⟨(R u116 Z1022 116),Z6564,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1972 u110 110),Z7359,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z2946,Z5191⟩⟩,⟨⟨⟨Z287,Z5706,Z287,Z287⟩,⟨Z1327,(R Z6991 u89 89),Z1327,Z1327⟩,⟨Z2208,(R Z7580 u89 89),Z2208,Z2208⟩,Z3211⟩,⟨⟨Z519,Z5992,Z519,Z519⟩,⟨(R u32 Z1573 32),(R Z7185 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2362 48),Z7739,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3613⟩,⟨⟨Z761,(R Z6306 u89 89),Z761,Z761⟩,⟨(R u116 Z1847 116),(R Z7275 u74 74),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2749,Z4492⟩,⟨⟨(R u85 Z1082 85),Z6644,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z2015,(R Z7400 u89 89),Z2015,Z2015⟩,(R Z2996 u114 114),Z5427⟩⟩⟩,⟨⟨⟨⟨Z158,Z5551,Z158,Z158⟩,⟨(R u85 Z1131 85),(R Z6763 u74 74),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u48 Z2047 48),Z7448,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3077 u52 52)⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5799,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1406,Z7072,Z1406,Z1406⟩,⟨Z2238,Z7614,Z2238,Z2238⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z600,Z6096,Z600,Z600⟩,⟨(R u96 Z1643 96),(R Z7212 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2462 48),Z7779,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3759⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6408 u89 89),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1899,Z7313,Z1899,Z1899⟩,Z2821,Z4900⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5618,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u85 Z1188 85),(R Z6835 u89 89),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2112,(R Z7519 u89 89),Z2112,Z2112⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z365,Z5828,Z365,Z365⟩,⟨(R u96 Z1452 96),Z7129,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2286 112),(R Z7700 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3397⟩,⟨⟨Z648,Z6168,Z648,Z648⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7243 u74 74) u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u50 (R u49 Z2527 49) 50),Z3852⟩,⟨⟨Z967,(R Z6508 u89 89),Z967,Z967⟩,⟨Z1946,(R Z7345 u89 89),Z1946,Z1946⟩,(R u116 Z2872 116),Z5072⟩⟩,⟨⟨⟨Z263,Z5683,Z263,Z263⟩,⟨(R u96 Z1236 96),Z6957,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2170,Z7543,Z2170,Z2170⟩,Z3157⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5864,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u32 Z1534 32),Z7164,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2338,(R Z7723 u89 89),Z2338,Z2338⟩,Z3505⟩,⟨⟨Z705,Z6244,Z705,Z705⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7261 u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u113 Z2712 113),Z3875⟩,⟨⟨(R u116 Z1028 116),Z6584,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1977,Z7372,Z1977,Z1977⟩,(R u50 Z2960 50),Z5277⟩⟩,⟨⟨⟨Z291,Z5724,Z291,Z291⟩,⟨Z1351,(R (R Z7042 u74 74) u89 89),Z1351,Z1351⟩,⟨Z2219,(R Z7585 u89 89),Z2219,Z2219⟩,Z3236⟩,⟨⟨Z531,Z6020,Z531,Z531⟩,⟨(R u32 Z1580 32),(R (R Z7191 u74 74) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2403 48),Z7747,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3644⟩,⟨⟨Z765,Z6320,Z765,Z765⟩,⟨(R u116 Z1852 116),(R Z7284 u74 74),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2776,Z4620⟩,⟨⟨(R u85 (R Z1089 u81 81) 85),Z6680,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z2019,Z7406,Z2019,Z2019⟩,Z3005,Z5473⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5483,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,Z6700,Z1095,Z1095⟩,⟨Z2024,Z7416,Z2024,Z2024⟩,Z3028⟩,⟨⟨Z296,Z5741,Z296,Z296⟩,⟨Z1360,(R Z7049 u74 74),Z1360,Z1360⟩,⟨Z2227,Z7594,Z2227,Z2227⟩,Z3258⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z6044,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1603 96),(R Z7197 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2429 112),Z7753,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3660⟩,⟨⟨Z772,Z6344,Z772,Z772⟩,⟨(R u116 Z1858 116),(R Z7289 u74 74),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R Z2785 u114 114),Z4664⟩⟩,⟨⟨⟨Z179,Z5561,Z179,Z179⟩,⟨Z1141,Z6804,Z1141,Z1141⟩,⟨(R u112 Z2064 112),Z7492,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u116 Z3087 116)⟩,⟨⟨Z342,Z5810,Z342,Z342⟩,⟨(R Z1412 u89 89),(R Z7096 u89 89),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2254 48),Z7629,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3333⟩,⟨⟨Z616,Z6116,Z616,Z616⟩,⟨(R u96 Z1648 96),(R Z7218 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2475 112),Z7809,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3820⟩,⟨⟨Z921,Z6432,Z921,Z921⟩,⟨Z1918,Z7319,Z1918,Z1918⟩,(R Z2834 u115 115),Z4984⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z5634,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨Z1193,(R Z6890 u89 89),Z1193,Z1193⟩,⟨(R Z2133 u73 73),Z7526,(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3138⟩,⟨⟨Z380,Z5836,Z380,Z380⟩,⟨Z1479,Z7135,Z1479,Z1479⟩,⟨Z2310,(R Z7705 u89 89),Z2310,Z2310⟩,Z3452⟩,⟨⟨Z660,(R (R Z6190 u74 74) u89 89),Z660,Z660⟩,⟨Z1751,(R Z7248 u74 74),Z1751,Z1751⟩,(R u50 (R u49 Z2532 49) 50),Z3861⟩,⟨⟨Z992,(R Z6532 u89 89),Z992,Z992⟩,⟨Z1956,(R Z7351 u89 89),Z1956,Z1956⟩,(R u113 Z2921 113),Z5156⟩⟩,⟨⟨⟨Z277,Z5694,Z277,Z277⟩,⟨(R u96 Z1245 96),(R Z6982 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2188 u74 74) u110 110),Z7550,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,Z3182⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z5872,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1549 96),(R (R Z7177 u74 74) u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2343 u110 110),(R Z7728 u89 89),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3527⟩,⟨⟨Z735,Z6268,Z735,Z735⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7267 u74 74),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u113 (R u85 Z2720 85) 113),Z4236⟩,⟨⟨Z1036,Z6604,Z1036,Z1036⟩,⟨Z2004,Z7388,Z2004,Z2004⟩,Z2976,Z5312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5498,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1124 85),(R Z6720 u89 89),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2028,(R Z7435 u89 89),Z2028,Z2028⟩,Z3044⟩,⟨⟨Z300,Z5749,Z300,Z300⟩,⟨Z1380,(R Z7057 u89 89),Z1380,Z1380⟩,⟨Z2231,Z7600,Z2231,Z2231⟩,Z3262⟩,⟨⟨(R Z563 u67 67),Z6064,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1607 96),(R (R Z7204 u74 74) u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2433 112),Z7762,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3670⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6376,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1866,(R Z7296 u89 89),Z1866,Z1866⟩,Z2796,Z4750⟩⟩,⟨⟨⟨Z183,Z5576,Z183,Z183⟩,⟨(R u85 Z1175 85),Z6813,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2071 112),Z7500,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3105⟩,⟨⟨(R Z349 u67 67),Z5815,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1432 32),(R Z7120 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2273 112),(R Z7692 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3357⟩,⟨⟨Z622,Z6136,Z622,Z622⟩,⟨(R u96 Z1653 96),(R Z7223 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2484 112),Z7816,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3824⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z6448,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1923,Z7324,Z1923,Z1923⟩,(R Z2839 u115 115),Z5046⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5658,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1216 32),(R Z6910 u74 74),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2145,Z7532,Z2145,Z2145⟩,Z3150⟩,⟨⟨Z403,Z5852,Z403,Z403⟩,⟨(R u85 Z1506 85),Z7147,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2315,(R Z7710 u89 89),Z2315,Z2315⟩,Z3462⟩,⟨⟨(R Z669 u73 73),(R Z6200 u74 74),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1760,(R Z7253 u74 74),Z1760,Z1760⟩,(R u116 Z2674 116),Z3866⟩,⟨⟨Z1017,Z6552,Z1017,Z1017⟩,⟨Z1963,Z7355,Z1963,Z1963⟩,(R u113 Z2933 113),Z5182⟩⟩,⟨⟨⟨Z284,Z5700,Z284,Z284⟩,⟨Z1315,(R Z6988 u89 89),Z1315,Z1315⟩,⟨Z2204,Z7564,Z2204,Z2204⟩,(R Z3207 u110 110)⟩,⟨⟨Z478,Z5956,Z478,Z478⟩,⟨(R u96 Z1559 96),(R Z7181 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),Z7734,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3555⟩,⟨⟨Z746,Z6292,Z746,Z746⟩,⟨(R Z1844 u52 52),(R Z7271 u74 74),(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z2734,Z4460⟩,⟨⟨(R u85 Z1076 85),Z6628,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z2010,Z7392,Z2010,Z2010⟩,Z2988,Z5414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5507,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1128 85),(R Z6759 u74 74),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u48 Z2039 48),(R Z7440 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3050 u115 115)⟩,⟨⟨Z320,Z5791,Z320,Z320⟩,⟨Z1403,Z7065,Z1403,Z1403⟩,⟨Z2235,Z7608,Z2235,Z2235⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z590,Z6076,Z590,Z590⟩,⟨(R u32 Z1633 32),(R Z7208 u74 74),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2437 112),Z7772,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3708⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6396,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7310,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R (R Z2810 u51 51) u53 53),Z4875⟩⟩,⟨⟨⟨Z187,Z5583,Z187,Z187⟩,⟨(R u85 Z1185 85),(R Z6831 u89 89),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2083,(R Z7515 u89 89),Z2083,Z2083⟩,Z3121⟩,⟨⟨Z354,Z5825,Z354,Z354⟩,⟨(R u96 Z1446 96),(R Z7125 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2280 112),(R Z7696 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3388⟩,⟨⟨Z634,Z6156,Z634,Z634⟩,⟨(R u96 Z1658 96),(R (R Z7239 u74 74) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2516 113),Z3829⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6502 u89 89),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1934,Z7331,Z1934,Z1934⟩,(R Z2865 u52 52),Z5062⟩⟩,⟨⟨⟨Z247,Z5679,Z247,Z247⟩,⟨(R u96 Z1229 96),(R Z6921 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2162,Z7537,Z2162,Z2162⟩,Z3154⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5859,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1531 32),Z7156,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2335,(R Z7715 u89 89),Z2335,Z2335⟩,Z3500⟩,⟨⟨Z694,(R Z6216 u74 74),Z694,Z694⟩,⟨Z1765,(R Z7257 u74 74),Z1765,Z1765⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z3871⟩,⟨⟨(R u116 Z1024 116),Z6568,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z1974 u110 110),Z7360,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u50 Z2957 50),Z5192⟩⟩,⟨⟨⟨Z288,Z5707,Z288,Z288⟩,⟨Z1329,Z6994,Z1329,Z1329⟩,⟨Z2209,(R Z7581 u89 89),Z2209,Z2209⟩,Z3222⟩,⟨⟨Z522,Z5996,Z522,Z522⟩,⟨(R u32 Z1575 32),(R Z7186 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2363 48),Z7741,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3615⟩,⟨⟨Z762,(R Z6308 u89 89),Z762,Z762⟩,⟨Z1848,(R Z7276 u74 74),Z1848,Z1848⟩,Z2750,Z4496⟩,⟨⟨(R u85 Z1083 85),Z6648,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z2016,Z7401,Z2016,Z2016⟩,(R Z2997 u114 114),Z5429⟩⟩⟩,⟨⟨⟨⟨Z159,Z5554,Z159,Z159⟩,⟨Z1133,(R Z6768 u89 89),Z1133,Z1133⟩,⟨(R u48 Z2048 48),Z7450,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3078 u52 52)⟩,⟨⟨Z329,Z5800,Z329,Z329⟩,⟨(R Z1407 u89 89),(R Z7084 u89 89),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2239,Z7615,Z2239,Z2239⟩,Z3320⟩,⟨⟨Z611,Z6100,Z611,Z611⟩,⟨(R u96 Z1644 96),(R Z7213 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2465 48),Z7788,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3760⟩,⟨⟨Z883,Z6412,Z883,Z883⟩,⟨Z1900,Z7315,Z1900,Z1900⟩,Z2822,Z4903⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5624,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u85 Z1189 85),(R Z6836 u89 89),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2115,(R Z7520 u89 89),Z2115,Z2115⟩,Z3132⟩,⟨⟨Z366,Z5830,Z366,Z366⟩,⟨(R u96 Z1456 96),Z7130,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2287 112),(R Z7701 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3399⟩,⟨⟨Z652,(R Z6170 u74 74),Z652,Z652⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7244 u74 74) u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u50 (R u49 Z2528 49) 50),Z3854⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6516 u89 89),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1950,(R Z7346 u89 89),Z1950,Z1950⟩,(R u116 Z2873 116),Z5101⟩⟩,⟨⟨⟨Z267,Z5684,Z267,Z267⟩,⟨(R u96 Z1238 96),(R Z6960 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2176,Z7544,Z2176,Z2176⟩,Z3158⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z5865,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨(R u32 Z1535 32),Z7166,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2339,(R Z7724 u89 89),Z2339,Z2339⟩,Z3506⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R Z6250 u89 89),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7262 u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u113 Z2713 113),Z3876⟩,⟨⟨Z1029,Z6588,Z1029,Z1029⟩,⟨Z1989,Z7373,Z1989,Z1989⟩,Z2962,Z5283⟩⟩,⟨⟨⟨Z292,Z5727,Z292,Z292⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z7043 u74 74),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2223,(R Z7587 u89 89),Z2223,Z2223⟩,Z3248⟩,⟨⟨Z544,Z6024,Z544,Z544⟩,⟨(R u96 Z1599 96),(R Z7192 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2405 48),Z7749,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3645⟩,⟨⟨Z766,Z6324,Z766,Z766⟩,⟨Z1853,(R Z7285 u74 74),Z1853,Z1853⟩,Z2780,Z4632⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),Z6684,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z2020,Z7407,Z2020,Z2020⟩,Z3006,Z5476⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z5484,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,Z6704,Z1114,Z1114⟩,⟨Z2025,Z7418,Z2025,Z2025⟩,Z3035⟩,⟨⟨Z297,Z5742,Z297,Z297⟩,⟨Z1374,(R Z7050 u74 74),Z1374,Z1374⟩,⟨Z2228,Z7595,Z2228,Z2228⟩,Z3259⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z6046,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1604 96),(R Z7199 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2430 112),Z7759,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3663⟩,⟨⟨Z773,Z6348,Z773,Z773⟩,⟨Z1859,(R Z7290 u74 74),Z1859,Z1859⟩,(R Z2786 u114 114),Z4708⟩⟩,⟨⟨⟨Z180,Z5563,Z180,Z180⟩,⟨Z1147,(R Z6807 u89 89),Z1147,Z1147⟩,⟨(R u112 Z2065 112),Z7493,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u116 Z3092 116)⟩,⟨⟨Z346,Z5812,Z346,Z346⟩,⟨(R u32 Z1420 32),Z7100,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2259 48),(R Z7688 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3335⟩,⟨⟨(R Z617 u74 74),Z6120,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1649 96),(R Z7219 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2476 112),Z7811,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3821⟩,⟨⟨Z923,Z6436,Z923,Z923⟩,⟨Z1919,(R Z7321 u89 89),Z1919,Z1919⟩,(R Z2835 u115 115),Z4993⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5636,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1199,(R Z6904 u74 74),Z1199,Z1199⟩,⟨(R Z2134 u73 73),Z7528,(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3141⟩,⟨⟨Z392,Z5837,Z392,Z392⟩,⟨Z1485,Z7136,Z1485,Z1485⟩,⟨Z2312,(R Z7707 u89 89),Z2312,Z2312⟩,Z3454⟩,⟨⟨(R Z665 u73 73),(R (R Z6192 u74 74) u89 89),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1753,(R Z7249 u74 74),Z1753,Z1753⟩,(R u116 Z2671 116),Z3862⟩,⟨⟨(R Z1014 u52 52),Z6536,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1957,(R Z7352 u89 89),Z1957,Z1957⟩,(R u113 Z2924 113),Z5157⟩⟩,⟨⟨⟨Z281,Z5695,Z281,Z281⟩,⟨(R u96 Z1247 96),(R Z6983 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2189,Z7558,Z2189,Z2189⟩,Z3184⟩,⟨⟨Z471,Z5874,Z471,Z471⟩,⟨(R u96 Z1556 96),(R Z7178 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2344 u110 110),(R Z7730 u89 89),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3528⟩,⟨⟨Z736,Z6276,Z736,Z736⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7268 u74 74),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R u113 Z2724 113),Z4404⟩,⟨⟨(R u85 Z1070 85),Z6612,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2006,Z7389,Z2006,Z2006⟩,Z2978,Z5362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5499,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1125 85),Z6738,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2029,(R Z7436 u89 89),Z2029,Z2029⟩,(R Z3046 u115 115)⟩,⟨⟨Z308,Z5752,Z308,Z308⟩,⟨Z1394,Z7058,Z1394,Z1394⟩,⟨Z2232,Z7601,Z2232,Z2232⟩,Z3264⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z6068,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1608 96),(R Z7205 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2434 112),Z7763,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3672⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6384,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1871,Z7303,Z1871,Z1871⟩,Z2797,Z4767⟩⟩,⟨⟨⟨Z184,Z5577,Z184,Z184⟩,⟨(R u85 Z1177 85),Z6816,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2073 112),(R Z7512 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3108⟩,⟨⟨(R Z351 u67 67),Z5816,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1440 96),(R Z7121 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2274 112),(R Z7693 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3380⟩,⟨⟨(R u9 Z625 9),Z6140,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1654 96),(R Z7224 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2485 112),Z7843,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3825⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z6496 u89 89),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1924,Z7325,Z1924,Z1924⟩,Z2840,Z5053⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z5661,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u32 Z1218 32),(R Z6912 u74 74),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2146,Z7534,Z2146,Z2146⟩,Z3151⟩,⟨⟨Z404,Z5855,Z404,Z404⟩,⟨(R u85 Z1507 85),Z7149,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2332,(R Z7711 u89 89),Z2332,Z2332⟩,Z3467⟩,⟨⟨(R Z670 u73 73),(R Z6202 u74 74),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R Z1761 u114 114),(R Z7254 u74 74),(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z3867⟩,⟨⟨Z1018,Z6556,Z1018,Z1018⟩,⟨Z1969,Z7357,Z1969,Z1969⟩,(R u113 Z2936 113),Z5186⟩⟩,⟨⟨⟨Z285,Z5702,Z285,Z285⟩,⟨Z1316,(R Z6989 u89 89),Z1316,Z1316⟩,⟨Z2205,(R Z7578 u89 89),Z2205,Z2205⟩,(R Z3208 u110 110)⟩,⟨⟨Z512,(R Z5964 u74 74),Z512,Z512⟩,⟨(R u96 Z1560 96),(R Z7183 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2360 48),Z7736,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3564⟩,⟨⟨Z748,Z6296,Z748,Z748⟩,⟨Z1845,(R Z7273 u74 74),Z1845,Z1845⟩,(R u50 Z2745 50),Z4464⟩,⟨⟨(R u85 Z1077 85),Z6636,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z2013,Z7395,Z2013,Z2013⟩,(R Z2993 u114 114),Z5417⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5508,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u85 Z1129 85),(R Z6761 u74 74),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2044 48),(R Z7441 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z3051 u115 115)⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5792,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1404,Z7068,Z1404,Z1404⟩,⟨Z2236,Z7609,Z2236,Z2236⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z591,Z6084,Z591,Z591⟩,⟨(R u32 Z1636 32),(R Z7210 u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2456 48),Z7773,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3710⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6398,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7311,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R (R Z2813 u51 51) u53 53),Z4878⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5586,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u85 Z1186 85),(R Z6832 u89 89),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u9 Z2096 9),(R Z7517 u89 89),(R u9 Z2096 9),(R u9 Z2096 9)⟩,(R (R Z3127 u53 53) u57 57)⟩,⟨⟨Z356,Z5826,Z356,Z356⟩,⟨(R u96 Z1450 96),(R Z7126 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2281 112),(R Z7697 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3393⟩,⟨⟨(R u9 Z637 9),Z6160,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7240 u74 74) u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2518 113),Z3830⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6504 u89 89),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1943,(R Z7343 u89 89),Z1943,Z1943⟩,(R Z2866 u52 52),Z5064⟩⟩,⟨⟨⟨Z261,Z5681,Z261,Z261⟩,⟨(R u96 Z1232 96),(R Z6935 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2164,Z7539,Z2164,Z2164⟩,Z3155⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z5861,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u32 Z1532 32),Z7157,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2336,(R Z7716 u89 89),Z2336,Z2336⟩,Z3501⟩,⟨⟨Z695,(R Z6220 u74 74),Z695,Z695⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7258 u74 74),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u116 (R Z2680 u114 114) 116),Z3872⟩,⟨⟨(R u116 Z1025 116),Z6572,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1975 u110 110),Z7361,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2958,Z5257⟩⟩,⟨⟨⟨Z289,Z5720,Z289,Z289⟩,⟨Z1333,(R Z7039 u74 74),Z1333,Z1333⟩,⟨Z2217,(R Z7583 u89 89),Z2217,Z2217⟩,Z3225⟩,⟨⟨(R u9 Z524 9),Z6004,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u32 Z1577 32),(R Z7188 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2364 48),Z7743,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3616⟩,⟨⟨Z763,Z6312,Z763,Z763⟩,⟨(R u116 Z1850 116),(R Z7277 u74 74),(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2754,Z4512⟩,⟨⟨(R u85 Z1084 85),Z6652,(R u85 Z1084 85),(R u85 Z1084 85)⟩,⟨Z2017,Z7402,Z2017,Z2017⟩,(R Z2998 u114 114),Z5430⟩⟩⟩,⟨⟨⟨⟨Z160,Z5555,Z160,Z160⟩,⟨Z1137,(R Z6782 u89 89),Z1137,Z1137⟩,⟨(R u48 Z2050 48),Z7480,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u116 Z3080 116)⟩,⟨⟨Z330,Z5805,Z330,Z330⟩,⟨(R Z1408 u89 89),Z7085,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2240,Z7616,Z2240,Z2240⟩,Z3322⟩,⟨⟨(R Z612 u74 74),(R Z6102 u74 74),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1645 96),(R Z7214 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2471 48),Z7790,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3761⟩,⟨⟨(R u50 Z896 50),Z6416,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1901,Z7316,Z1901,Z1901⟩,Z2823,Z4920⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5627,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u85 Z1190 85),(R Z6838 u89 89),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2121,(R Z7521 u89 89),Z2121,Z2121⟩,Z3133⟩,⟨⟨Z377,Z5831,Z377,Z377⟩,⟨(R u96 Z1457 96),Z7132,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2295,(R Z7702 u89 89),Z2295,Z2295⟩,Z3433⟩,⟨⟨Z654,(R Z6174 u74 74),Z654,Z654⟩,⟨Z1712,(R (R Z7245 u74 74) u89 89),Z1712,Z1712⟩,(R u50 (R u49 Z2529 49) 50),Z3855⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6520 u89 89),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1951,(R Z7348 u89 89),Z1951,Z1951⟩,(R u116 Z2879 116),Z5126⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5685,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1241 96),Z6962,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2184 u74 74) u110 110),Z7545,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,Z3163⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5868,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1546 96),(R Z7173 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2340,(R Z7725 u89 89),Z2340,Z2340⟩,Z3510⟩,⟨⟨(R Z721 u110 110),(R Z6252 u89 89),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1796,(R Z7263 u74 74),Z1796,Z1796⟩,(R u113 (R u85 Z2714 85) 113),Z3877⟩,⟨⟨(R u116 Z1030 116),Z6592,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1990,Z7375,Z1990,Z1990⟩,(R u50 Z2964 50),Z5284⟩⟩,⟨⟨⟨Z293,Z5730,Z293,Z293⟩,⟨(R Z1355 u89 89),(R Z7045 u74 74),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2224,Z7589,Z2224,Z2224⟩,Z3251⟩,⟨⟨Z545,Z6032,Z545,Z545⟩,⟨(R u96 Z1600 96),(R Z7193 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2408 48),Z7750,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3647⟩,⟨⟨Z767,Z6332,Z767,Z767⟩,⟨(R u116 Z1854 116),(R Z7286 u74 74),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R Z2781 u114 114),Z4644⟩,⟨⟨(R u85 (R Z1091 u81 81) 85),Z6688,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨Z2021,Z7408,Z2021,Z2021⟩,Z3009,Z5477⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z5487,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨Z1121,Z6708,Z1121,Z1121⟩,⟨Z2026,Z7422,Z2026,Z2026⟩,Z3038⟩,⟨⟨Z298,Z5743,Z298,Z298⟩,⟨Z1375,(R Z7051 u74 74),Z1375,Z1375⟩,⟨Z2229,Z7597,Z2229,Z2229⟩,Z3260⟩,⟨⟨(R Z561 u73 73),Z6048,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1605 96),(R Z7200 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2431 112),Z7760,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3665⟩,⟨⟨Z774,Z6364,Z774,Z774⟩,⟨(R u116 Z1860 116),(R Z7291 u74 74),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2787,Z4720⟩⟩,⟨⟨⟨Z181,Z5564,Z181,Z181⟩,⟨Z1148,Z6809,Z1148,Z1148⟩,⟨(R u112 Z2067 112),Z7496,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u116 Z3093 116)⟩,⟨⟨(R Z347 u67 67),Z5813,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1426 32),(R Z7118 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2261 48),(R Z7689 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3339⟩,⟨⟨Z618,(R Z6126 u89 89),Z618,Z618⟩,⟨(R u96 Z1651 96),(R Z7220 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2481 112),Z7812,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3822⟩,⟨⟨Z926,Z6440,Z926,Z926⟩,⟨Z1920,Z7322,Z1920,Z1920⟩,(R Z2836 u115 115),Z5001⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5649,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1209 32),(R (R Z6906 u74 74) u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2135 u73 73),Z7530,(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3145⟩,⟨⟨Z400,Z5849,Z400,Z400⟩,⟨(R u85 Z1500 85),Z7140,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2313,(R Z7708 u89 89),Z2313,Z2313⟩,Z3456⟩,⟨⟨(R Z666 u73 73),(R Z6196 u74 74),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1756,(R Z7250 u74 74),Z1756,Z1756⟩,(R u116 Z2672 116),Z3863⟩,⟨⟨(R Z1015 u52 52),Z6540,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1960,Z7353,Z1960,Z1960⟩,(R u113 Z2927 113),Z5164⟩⟩,⟨⟨⟨Z282,Z5696,Z282,Z282⟩,⟨(R (R Z1276 u17 17) u57 57),(R Z6985 u89 89),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2197,Z7559,Z2197,Z2197⟩,Z3189⟩,⟨⟨Z472,Z5926,Z472,Z472⟩,⟨(R u96 Z1557 96),(R Z7179 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2345 u110 110),(R Z7731 u89 89),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3531⟩,⟨⟨Z739,Z6280,Z739,Z739⟩,⟨Z1818,(R Z7269 u74 74),Z1818,Z1818⟩,(R u113 (R u85 Z2725 85) 113),Z4444⟩,⟨⟨(R u85 Z1071 85),Z6616,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z2007,Z7390,Z2007,Z2007⟩,Z2982,Z5389⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5501,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1126 85),(R (R Z6753 u74 74) u89 89),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2032 48),(R Z7437 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3047 u115 115)⟩,⟨⟨Z309,Z5785,Z309,Z309⟩,⟨Z1395,Z7060,Z1395,Z1395⟩,⟨Z2233,Z7603,Z2233,Z2233⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z567,Z6072,Z567,Z567⟩,⟨Z1624,(R Z7206 u74 74),Z1624,Z1624⟩,⟨(R u112 Z2435 112),Z7766,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3675⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6388,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1873,Z7307,Z1873,Z1873⟩,Z2807,Z4812⟩⟩,⟨⟨⟨Z185,Z5580,Z185,Z185⟩,⟨(R u85 Z1178 85),(R Z6829 u89 89),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u112 Z2074 112),(R Z7513 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3109⟩,⟨⟨(R Z352 u67 67),Z5823,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1444 96),(R Z7123 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2275 112),(R Z7694 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3384⟩,⟨⟨Z628,Z6144,Z628,Z628⟩,⟨(R u96 Z1656 96),(R Z7226 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 (R Z2487 u110 110) 112),Z7846,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,Z3827⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z6498 u89 89),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1930,Z7327,Z1930,Z1930⟩,Z2843,Z5055⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5671,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1219 32),(R Z6914 u74 74),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2156,Z7535,Z2156,Z2156⟩,Z3152⟩,⟨⟨Z405,Z5856,Z405,Z405⟩,⟨(R u85 Z1512 85),Z7153,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2333,(R Z7713 u89 89),Z2333,Z2333⟩,Z3488⟩,⟨⟨Z671,(R Z6206 u74 74),Z671,Z671⟩,⟨(R Z1762 u114 114),(R Z7255 u74 74),(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z3868⟩,⟨⟨(R u116 Z1019 116),Z6560,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1971 u110 110),Z7358,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R Z2942 u89 89),Z5189⟩⟩,⟨⟨⟨Z286,Z5704,Z286,Z286⟩,⟨Z1317,(R Z6990 u89 89),Z1317,Z1317⟩,⟨Z2206,(R Z7579 u89 89),Z2206,Z2206⟩,(R Z3210 u110 110)⟩,⟨⟨Z518,Z5976,Z518,Z518⟩,⟨(R u96 Z1561 96),(R Z7184 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2361 48),Z7738,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3566⟩,⟨⟨Z749,Z6300,Z749,Z749⟩,⟨Z1846,(R Z7274 u74 74),Z1846,Z1846⟩,Z2748,Z4468⟩,⟨⟨(R u85 Z1078 85),Z6640,(R u85 Z1078 85),(R u85 Z1078 85)⟩,⟨Z2014,Z7396,Z2014,Z2014⟩,(R Z2994 u114 114),Z5423⟩⟩⟩,⟨⟨⟨⟨Z141,Z5524,Z141,Z141⟩,⟨(R u85 Z1130 85),(R Z6762 u74 74),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u48 Z2045 48),Z7446,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3075⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5794,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1405,(R Z7071 u89 89),Z1405,Z1405⟩,⟨Z2237,Z7613,Z2237,Z2237⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z599,Z6092,Z599,Z599⟩,⟨(R u32 Z1642 32),(R Z7211 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2457 48),Z7774,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3756⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6400,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7312,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2815,Z4882⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5597,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u85 Z1187 85),(R Z6834 u89 89),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2110,(R Z7518 u89 89),Z2110,Z2110⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z359,Z5827,Z359,Z359⟩,⟨(R u96 Z1451 96),(R Z7127 u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2285 112),(R Z7698 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3394⟩,⟨⟨Z647,Z6164,Z647,Z647⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7241 u74 74) u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z3831⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6506 u89 89),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1945,(R Z7344 u89 89),Z1945,Z1945⟩,(R u116 Z2867 116),Z5065⟩⟩,⟨⟨⟨Z262,Z5682,Z262,Z262⟩,⟨(R u96 Z1235 96),(R Z6948 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2165,Z7541,Z2165,Z2165⟩,Z3156⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5862,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1533 32),Z7163,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2337,(R Z7717 u89 89),Z2337,Z2337⟩,Z3503⟩,⟨⟨Z697,(R Z6224 u74 74),Z697,Z697⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7260 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u113 Z2708 113),Z3874⟩,⟨⟨Z1027,Z6576,Z1027,Z1027⟩,⟨(R Z1976 u110 110),Z7362,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z2959,Z5267⟩⟩,⟨⟨⟨Z290,Z5723,Z290,Z290⟩,⟨Z1348,(R Z7040 u74 74),Z1348,Z1348⟩,⟨Z2218,(R Z7584 u89 89),Z2218,Z2218⟩,Z3226⟩,⟨⟨(R u9 Z525 9),Z6012,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u32 Z1578 32),(R Z7189 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2402 48),Z7745,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3620⟩,⟨⟨Z764,Z6316,Z764,Z764⟩,⟨Z1851,(R Z7283 u74 74),Z1851,Z1851⟩,Z2774,Z4592⟩,⟨⟨(R u85 Z1088 85),Z6676,(R u85 Z1088 85),(R u85 Z1088 85)⟩,⟨Z2018,Z7404,Z2018,Z2018⟩,Z2999,Z5453⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5557,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1138,Z6793,Z1138,Z1138⟩,⟨(R u112 Z2058 112),(R Z7490 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3081⟩,⟨⟨Z336,Z5807,Z336,Z336⟩,⟨(R Z1409 u89 89),Z7087,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2241,Z7617,Z2241,Z2241⟩,Z3328⟩,⟨⟨(R Z613 u74 74),(R Z6104 u74 74),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1646 96),(R (R Z7216 u74 74) u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2473 112),Z7795,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3763⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z6420,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1905,Z7317,Z1905,Z1905⟩,Z2827,Z4929⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5629,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1191,Z6841,Z1191,Z1191⟩,⟨Z2130,Z7523,Z2130,Z2130⟩,Z3134⟩,⟨⟨Z378,Z5833,Z378,Z378⟩,⟨(R u96 Z1458 96),Z7133,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2303,(R Z7703 u89 89),Z2303,Z2303⟩,Z3434⟩,⟨⟨Z658,(R Z6176 u74 74),Z658,Z658⟩,⟨(R u50 Z1729 50),(R (R Z7246 u74 74) u89 89),(R u50 Z1729 50),(R u50 Z1729 50)⟩,(R u50 (R u49 Z2530 49) 50),Z3859⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6524 u89 89),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1953,(R Z7349 u89 89),Z1953,Z1953⟩,(R u116 Z2885 116),Z5137⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5686,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1242 96),Z6964,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2185 u74 74) u110 110),Z7547,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,Z3179⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5870,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1547 96),(R Z7174 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2341,(R Z7726 u89 89),Z2341,Z2341⟩,Z3512⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z6260,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R Z1812 u115 115),(R Z7264 u74 74),(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R u113 Z2718 113),Z3878⟩,⟨⟨(R u116 Z1031 116),Z6596,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1993,Z7376,Z1993,Z1993⟩,Z2965,Z5306⟩⟩,⟨⟨⟨Z294,Z5731,Z294,Z294⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z7046 u74 74),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2225,Z7590,Z2225,Z2225⟩,Z3253⟩,⟨⟨Z548,(R Z6036 u74 74),Z548,Z548⟩,⟨(R u96 Z1601 96),(R Z7194 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2411 48),Z7751,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3649⟩,⟨⟨Z768,Z6336,Z768,Z768⟩,⟨(R u116 Z1856 116),(R Z7287 u74 74),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R Z2782 u114 114),Z4648⟩,⟨⟨(R u85 (R Z1093 u81 81) 85),Z6692,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨Z2022,(R Z7412 u89 89),Z2022,Z2022⟩,Z3018,Z5479⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27440 ok27440)
