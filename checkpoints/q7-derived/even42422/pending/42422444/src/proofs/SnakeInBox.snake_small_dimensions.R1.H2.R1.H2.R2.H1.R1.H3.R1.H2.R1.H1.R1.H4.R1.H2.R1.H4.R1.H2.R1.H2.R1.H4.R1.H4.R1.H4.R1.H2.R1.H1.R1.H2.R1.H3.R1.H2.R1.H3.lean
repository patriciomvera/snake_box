import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s31023 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 3359067) (lf 1171593) (lf 1171593)) (node (lf 11068316686594672459788) (lf 9298140897932261146678) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 121509793849541) (lf 1157562559026380908) (lf 121509793849541) (lf 121509793849541)) (node (lf 136355549610152) (lf 1125990074983956516) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 1187857) (lf 7896026197850478526480) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593222676) (lf 747686057956655112) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 46734814781461) (lf 8707556834106585333772) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576213) (lf 945866977925742662) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 101715094462613) (lf 6862999529118679597084) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622809) (lf 909808493555621908) (lf 16711622809) (lf 16711622809)) (node (lf 14564368537) (lf 738668411596603406) (lf 14564368537) (lf 14564368537)) (lf 9372081034554964132026)) (node (node (lf 105014032031895) (lf 9150566932148176764958) (lf 105014032031895) (lf 105014032031895)) (node (lf 1564857) (lf 141298385141798) (lf 1564857) (lf 1564857)) (node (lf 14967070927) (lf 9076680871163843870740) (lf 14967070927) (lf 14967070927)) (lf 3391773))) (node (node (node (lf 11342651529) (lf 3457393) (lf 11342651529) (lf 11342651529)) (node (lf 130303739076749) (lf 9371927876426256826426) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197556295) (lf 6567680476157833232392) (lf 61028197556295) (lf 61028197556295)) (node (lf 1639378441399271468) (lf 909818389160575014) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 114908697043081) (lf 6862891440528599253016) (lf 114908697043081) (lf 114908697043081)) (node (lf 6936804533563976614036) (lf 1157506477490077708) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307415701) (lf 909804095509413900) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147479) (lf 1126034055449444422) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738724379) (lf 9371864809538799108124) (lf 50031738724379) (lf 50031738724379)) (node (lf 16845856947) (lf 141297311072278) (lf 16845856947) (lf 16845856947)) (node (lf 121510733439131) (lf 882783596988366862) (lf 121510733439131) (lf 121510733439131)) (lf 9445872513900345131196)) (node (node (lf 1319069) (lf 8043708252224643252268) (lf 1319069) (lf 1319069)) (node (lf 46734412161093) (lf 107762944622660) (lf 46734412161093) (lf 46734412161093)) (node (lf 729121) (lf 738672806958759958) (lf 729121) (lf 729121)) (lf 3375405))) (node (node (node (lf 24740957921293) (lf 3539321) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288670225) (lf 8855401038958056620110) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 747672309632122888) (lf 5436465169) (lf 5436465169)) (node (lf 8855504637150434525356) (lf 1098969576329035814) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 98966516727957) (lf 7896107267041817853976) (lf 98966516727957) (lf 98966516727957)) (node (lf 135802102669491) (lf 1125988426924900364) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426781003847) (lf 6051198666989325418510) (lf 65426781003847) (lf 65426781003847)) (lf 1144050661371592886)) (node (node (lf 15944730714125) (lf 9371729702649489375262) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058221) (lf 882794047985975322) (lf 12685058221) (lf 12685058221)) (node (lf 9224362949183415074970) (lf 945833994456023054) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1056881)) (node (node (lf 3691372583) (lf 9372062977818008420398) (lf 3691372583) (lf 3691372583)) (node (lf 1646665) (lf 115459526115398) (lf 1646665) (lf 1646665)) (node (lf 9445732885817342951584) (lf 9076545766473557393434) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3440961))) (node (node (node (lf 25840603766799) (lf 7895891089861657165840) (lf 25840603766799) (lf 25840603766799)) (node (lf 168228903354419) (lf 9372062999808240975958) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948497) (lf 5682236762817187397644) (lf 16174948497) (lf 16174948497)) (node (lf 16443662547) (lf 945853785665323058) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171548823) (lf 6715326497336932417564) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655833) (lf 945844441963970574) (lf 3825655833) (lf 3825655833)) (node (lf 1777753) (lf 675618016813301774) (lf 1777753) (lf 1777753)) (lf 69827377979451)) (node (node (lf 8117414157133615890572) (lf 8043618172535514284062) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819325087) (lf 90170758578212) (lf 12819325087) (lf 12819325087)) (node (lf 16980353237) (lf 9076473705580984451092) (lf 16980353237) (lf 16980353237)) (lf 3440913)) (node (node (lf 97318121808009) (lf 8855392017465150701620) (lf 97318121808009) (lf 97318121808009)) (node (lf 129206509478091) (lf 141300801060938) (lf 129206509478091) (lf 129206509478091)) (node (lf 909383) (lf 1107970178648227866) (lf 909383) (lf 909383)) (lf 3457353)))) (node (node (node (node (lf 1368207) (lf 3408225) (lf 1368207) (lf 1368207)) (node (lf 11879686285) (lf 9372080996614564446262) (lf 11879686285) (lf 11879686285)) (node (lf 121509793849485) (lf 141304022384750) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941739) (lf 945846089083928612) (lf 1941739) (lf 1941739))) (node (node (lf 26939175854089) (lf 9371783738148436525072) (lf 26939175854089) (lf 26939175854089)) (node (lf 103915996995749) (lf 141296371548168) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762974726248130400632852) (lf 738667309400621068) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641074869) (lf 1107996566926999622) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 119309428007061) (lf 9371765730346996776988) (lf 119309428007061) (lf 119309428007061)) (node (lf 67623924949019) (lf 1157554856539291668) (lf 67623924949019) (lf 67623924949019)) (node (lf 9150562459341049888920) (lf 7748380186566983991310) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 68727732084845)) (node (node (lf 122608365592719) (lf 9372062969021915398174) (lf 122608365592719) (lf 122608365592719)) (node (lf 1548473) (lf 1157562554328760358) (lf 1548473) (lf 1548473)) (node (lf 17114587351) (lf 1098959680724058132) (lf 17114587351) (lf 17114587351)) (lf 3359007))) (node (node (node (lf 110511187435657) (lf 3178869) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026049777679) (lf 8855365006862502707272) (lf 61026049777679) (lf 61026049777679)) (node (lf 61029271330887) (lf 639585921259388936) (lf 61029271330887) (lf 61029271330887)) (node (lf 139104127639725) (lf 1098969576328708134) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7674638256168252833928) (lf 7600770210677578252312) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9002857884217955877012) (lf 1157509776025010188) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206549) (lf 1098955282677547020) (lf 134705007206549) (lf 134705007206549)) (node (lf 140204444672243) (lf 1107996566927294538) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 6107389979) (lf 9150566931048665137180) (lf 6107389979) (lf 6107389979)) (node (lf 4094124085) (lf 1157554856673509398) (lf 4094124085) (lf 4094124085)) (node (lf 122610245066907) (lf 945833992576876558) (lf 122610245066907) (lf 122610245066907)) (lf 2089087)) (node (node (lf 160531650773029) (lf 9372062976718496792620) (lf 160531650773029) (lf 160531650773029)) (node (lf 178126521466949) (lf 1062957275004371012) (lf 178126521466949) (lf 178126521466949)) (node (lf 1827025) (lf 801723204426416150) (lf 1827025) (lf 1827025)) (lf 3522861))) (node (node (node (lf 95118293082253) (lf 3342715) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702697) (lf 9150566958536455831630) (lf 11879702697) (lf 11879702697)) (node (lf 7583965257) (lf 9002758780282980319240) (lf 7583965257) (lf 7583965257)) (node (lf 8523751535) (lf 9224480013630762303526) (lf 8523751535) (lf 8523751535))) (node (node (lf 954862087519273109) (lf 8043735262827291246616) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 135802505322675) (lf 725162012908371982) (lf 135802505322675) (lf 135802505322675)) (node (lf 65426780905495) (lf 7748299121773691174926) (lf 65426780905495) (lf 65426780905495)) (lf 13872528070710259515448)) (node (node (lf 85837127663781805736280076) (lf 8043591150937750011934) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091053) (lf 1157536165243994138) (lf 16980091053) (lf 16980091053)) (node (lf 8389369947) (lf 1062927584767868942) (lf 8389369947) (lf 8389369947)) (lf 2105585)) (node (node (lf 12282355879) (lf 9371765743541136310324) (lf 12282355879) (lf 12282355879)) (node (lf 12101460473106039095304) (lf 10805428294) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16242262244) (lf 882790196742488090) (lf 16242262244) (lf 16242262244)) (lf 3547567))) (node (node (node (lf 43433863667727) (lf 8043483056850111528976) (lf 43433863667727) (lf 43433863667727)) (node (lf 133602945179827) (lf 9372063014101892137072) (lf 133602945179827) (lf 133602945179827)) (node (lf 185823237144659) (lf 7453124193896525578252) (lf 185823237144659) (lf 185823237144659)) (node (lf 16577880243) (lf 945863679390826564) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282224791) (lf 7600770212876601507868) (lf 12282224791) (lf 12282224791)) (node (lf 3825541145) (lf 141296774529038) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 6567734522651896659982) (lf 5973401625) (lf 5973401625)) (lf 1702428837122097210)) (node (node (lf 52228882915351) (lf 9371783745845017919518) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325175) (lf 1157554857613033508) (lf 17114325175) (lf 17114325175)) (node (lf 16980353181) (lf 693635713857699860) (lf 16980353181) (lf 16980353181)) (lf 3178773)) (node (node (lf 11342749833) (lf 9372026952319524274228) (lf 11342749833) (lf 11342749833)) (node (lf 128657491869899) (lf 1062964971585765458) (lf 128657491869899) (lf 128657491869899)) (node (lf 581671) (lf 7748380198661611896868) (lf 581671) (lf 581671)) (lf 3391821)))) (node (node (node (node (lf 22541666230281) (lf 3514795) (lf 22541666230281) (lf 22541666230281)) (node (lf 15906218149) (lf 8043708259921224646714) (lf 15906218149) (lf 15906218149)) (node (lf 121509793800333) (lf 1157562559697469558) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 801731997835083814) (lf 1941613) (lf 1941613))) (node (node (lf 82208726765350394861289480) (lf 8043708236831480463376) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 134702322573477) (lf 88519813742600) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307530389) (lf 8707610877302113878028) (lf 119311307530389) (lf 119311307530389)) (node (lf 9298276040563618513108) (lf 1098993765584617542) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7969822190145161576584) (lf 7896044218846057807900) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001394393267) (lf 1157509776696098838) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626072694859) (lf 7231925395697705566222) (lf 67626072694859) (lf 67626072694859)) (lf 68727329235005)) (node (node (lf 8191210140627843104910) (lf 9371765736944066543656) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515697) (lf 909824992068845618) (lf 1515697) (lf 1515697)) (node (lf 17114587295) (lf 9076707892761608142868) (lf 17114587295) (lf 17114587295)) (lf 3227941))) (node (node (node (lf 122893) (lf 3342709) (lf 122893) (lf 122893)) (node (lf 11745419407) (lf 9371873843126332932172) (lf 11745419407) (lf 11745419407)) (node (lf 122609439694991) (lf 5682263782215928414216) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104396091565) (lf 9002920926362240368678) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801155093) (lf 9297915701458217795608) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307680295) (lf 882794047046451212) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834406036) (lf 945832894944395276) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204444672183) (lf 1098993765584846930) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 120409073885339) (lf 9372062967922403770396) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094074909) (lf 1107974029086474262) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 1107963581578133518) (lf 138003407855819) (lf 138003407855819)) (lf 115457138711701987074490430)) (node (node (lf 125905692598437) (lf 7600959373956556062766) (lf 125905692598437) (lf 125905692598437)) (node (lf 116561924391109) (lf 1098986072023400516) (lf 116561924391109) (lf 116561924391109)) (node (lf 1810641) (lf 1107967979624644630) (lf 1810641) (lf 1810641)) (lf 3309875))) (node (node (node (lf 94568470151309) (lf 3441021) (lf 94568470151309) (lf 94568470151309)) (node (lf 11879686289) (lf 9372062995410194464846) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 909801896486158344) (lf 14027448521) (lf 14027448521)) (node (lf 69826438094895) (lf 945853783786176562) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47832447000599) (lf 9372026936926361485336) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322663) (lf 747686058359308302) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631447) (lf 9076464695083194810382) (lf 122609976631447) (lf 122609976631447)) (lf 16712130805)) (node (node (lf 103914386186381) (lf 7822239229252087496734) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523341883) (lf 1157554856941944858) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 1098956382189502478) (lf 8389369933) (lf 8389369933)) (lf 3416479)) (node (node (lf 10920724719606218145800) (lf 7822338320538517733428) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 119310502109321) (lf 134149076582470) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876133) (lf 84669777887258) (lf 1876133) (lf 1876133)) (lf 3260741))) (node (node (node (lf 96217938927759) (lf 8043492064049366286352) (lf 96217938927759) (lf 96217938927759)) (node (lf 133053390684339) (lf 141303082745889) (lf 133053390684339) (lf 133053390684339)) (node (lf 133605361361107) (lf 9002650696090946486284) (lf 133605361361107) (lf 133605361361107)) (node (lf 9224480056519836713138) (lf 1107993268392083524) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1253401) (lf 8855148809891132719132) (lf 1253401) (lf 1253401)) (node (lf 12416639145) (lf 1125988427059118094) (lf 12416639145) (lf 12416639145)) (node (lf 5973286937) (lf 693632415322816526) (lf 5973286937) (lf 5973286937)) (lf 139105067229371)) (node (node (lf 34636696838159) (lf 8043699237328807100446) (lf 34636696838159) (lf 34636696838159)) (node (lf 516157) (lf 91270270205990) (lf 516157) (lf 516157)) (node (lf 8523604059) (lf 747678906701889556) (lf 8523604059) (lf 8523604059)) (lf 3211543)) (node (node (lf 15772115117) (lf 9371846809433940754486) (lf 15772115117) (lf 15772115117)) (node (lf 59928551710733) (lf 1157559258746617938) (lf 59928551710733) (lf 59928551710733)) (node (lf 16712081609) (lf 882795691616272420) (lf 16712081609) (lf 16712081609)) (lf 3195219)))) (node (node (node (node (lf 1188989886728962057) (lf 3285391) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 97318390243469) (lf 9371900854828492554298) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 7748263089678137262088) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792233005) (lf 7748515307749944885286) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 79724190736521) (lf 9372062961325334003728) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025301) (lf 1157560353292206088) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319301) (lf 801717704183922700) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298262528114529304756) (lf 134148204118086) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 32437673631771) (lf 9297996768450533867548) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276699) (lf 801729254424723478) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357961242) (lf 8707664921597154050062) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 114852675792889672121417788)) (node (node (lf 270365) (lf 9371729710346070769708) (lf 270365) (lf 270365)) (node (lf 2105521) (lf 141299190448178) (lf 2105521) (lf 2105521)) (node (lf 761945) (lf 1107966880113344532) (lf 761945) (lf 761945)) (lf 3424553))) (node (node (node (lf 614415) (lf 3424633) (lf 614415) (lf 614415)) (node (lf 7583703087) (lf 9372026965513663807564) (lf 7583703087) (lf 7583703087)) (node (lf 122059751022734) (lf 693629116787933192) (lf 122059751022734) (lf 122059751022734)) (node (lf 130307497500845) (lf 945847188595556390) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516339658901) (lf 7822239225953552613400) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633159703) (lf 1157540562351046668) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 1125976880844750860) (lf 1761367) (lf 1761367)) (lf 140204310192311)) (node (node (lf 981886983952629915) (lf 6862963501421172195358) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107381) (lf 738678859909857306) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675210) (lf 9002920913168100835342) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105473)) (node (node (lf 125356406538405) (lf 7896134300734210031662) (lf 125356406538405) (lf 125356406538405)) (node (lf 5302198343) (lf 111055641034785) (lf 5302198343) (lf 5302198343)) (node (lf 2105561) (lf 738675005982015514) (lf 2105561) (lf 2105561)) (lf 3522871))) (node (node (node (lf 918828892453732493) (lf 3359103) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16174686353) (lf 9371927890719907987540) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 9002956938666584981512) (lf 16174948557) (lf 16174948557)) (node (lf 13577380161132188794928) (lf 1107983372787433522) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1252047979033067543) (lf 6198817663272125448220) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 9076653869361651925142) (lf 88520216068110) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 675618014128947214) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16712114361)) (node (node (lf 6936696433977169445004) (lf 7379535385880762466334) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4228243487) (lf 1107974029354909722) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 9224470993237368012814) (lf 14832853197) (lf 14832853197)) (lf 3547567)) (node (node (lf 11342766245) (lf 8043708256622689763380) (lf 11342766245) (lf 11342766245)) (node (lf 50033081294923) (lf 137449758998598) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443547845) (lf 909811794506760218) (lf 16443547845) (lf 16443547845)) (lf 3211591))) (node (node (node (lf 13892837519) (lf 8043564121643404345360) (lf 13892837519) (lf 13892837519)) (node (lf 64324987412517) (lf 725157614459142152) (lf 64324987412517) (lf 64324987412517)) (node (lf 133055538430163) (lf 666609718046916620) (lf 133055538430163) (lf 133055538430163)) (node (lf 68727329169461) (lf 1062957271581818948) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84628054252200188107210772) (lf 6862945485923151052828) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416622745) (lf 801729254290505748) (lf 12416622745) (lf 12416622745)) (node (lf 16711885015) (lf 738668408912248846) (lf 16711885015) (lf 16711885015)) (lf 138004481663163)) (node (node (lf 86441664369572614550798358) (lf 8043735266125826129950) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 499761) (lf 945847192018108454) (lf 499761) (lf 499761)) (node (lf 6376054815) (lf 801722102230433812) (lf 6376054815) (lf 6376054815)) (lf 3490073)) (node (node (lf 15704998060) (lf 9371900852629469298742) (lf 15704998060) (lf 15704998060)) (node (lf 100344827939109294114897932) (lf 141303082762348) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136355549839560) (lf 1062939679261245476) (lf 136355549839560) (lf 136355549839560)) (lf 3342675))))) (node (node (node (node (node (lf 1237129) (lf 3391835) (lf 1237129) (lf 1237129)) (node (lf 11068532865974057410572) (lf 9371927874227233570870) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130305886871749) (lf 141303619682414) (lf 130305886871749) (lf 130305886871749)) (node (lf 1117024664285675688) (lf 909817292064899108) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 9346855575561) (lf 9371765723749927010320) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740197) (lf 1157516372826439688) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135158293) (lf 693631315811188748) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028069) (lf 1062960569982206022) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 119307280507029) (lf 9297969746852769595420) (lf 119307280507029) (lf 119307280507029)) (node (lf 9150418326558640242840) (lf 909815645347594260) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16711885001) (lf 9002749776382260445198) (lf 16711885001) (lf 16711885001)) (lf 9298289549712696230074)) (node (node (lf 122606218076311) (lf 9298140884738121613342) (lf 122606218076311) (lf 122606218076311)) (node (lf 1564849) (lf 1157559255793827878) (lf 1564849) (lf 1564849)) (node (lf 17114587355) (lf 909808493555925012) (lf 17114587355) (lf 17114587355)) (lf 3440925))) (node (node (node (lf 13490135177) (lf 3482023) (lf 13490135177) (lf 13490135177)) (node (lf 130304812884109) (lf 9372026955618059157562) (lf 130304812884109) (lf 130304812884109)) (node (lf 43435743043599) (lf 639585918575034376) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057873101) (lf 945847186716409894) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 6493974569610265067656) (lf 7895909108658213191704) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 9002857885867424759972) (lf 725162012774154252) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771093) (lf 945832893065248780) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121147447) (lf 945866979804856394) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959676955) (lf 8043708243428550230044) (lf 3959676955) (lf 3959676955)) (node (lf 138001260109979) (lf 1157536164975558678) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733373595) (lf 882783599672721422) (lf 121510733373595) (lf 121510733373595)) (lf 9445872513900345000124)) (node (node (lf 1319065) (lf 9298122878036193493036) (lf 1319065) (lf 1319065)) (node (lf 1459212463857270853) (lf 141300398080068) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 106390194915959185433296928) (lf 738672809643114518) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391789))) (node (node (node (lf 42333143965709) (lf 3187075) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703081) (lf 9298122896727891165262) (lf 7583703081) (lf 7583703081)) (node (lf 5436448841) (lf 7453232278088559411208) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007368015970476) (lf 1107976775717994534) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 116558702772373) (lf 9371864807339775852568) (lf 116558702772373) (lf 116558702772373)) (node (lf 135802102669479) (lf 1157562552583929868) (lf 135802102669479) (lf 135802102669479)) (node (lf 47834326425623) (lf 6567707501054132387854) (lf 47834326425623) (lf 47834326425623)) (lf 1144050111280234678)) (node (node (lf 51129237069845) (lf 6862999530218191224862) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685058205) (lf 88521021374490) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956382669815962) (lf 9002956941965119864846) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105599)) (node (node (lf 100617059377319) (lf 9372080992216517935150) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453701) (lf 141301337702470) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925349) (lf 801725400765317146) (lf 1925349) (lf 1925349)) (lf 3473729))) (node (node (node (lf 43432789811215) (lf 5829873768000938803216) (lf 43432789811215) (lf 43432789811215)) (node (lf 168229171789875) (lf 9372081014206750490710) (lf 168229171789875) (lf 168229171789875)) (node (lf 1728595) (lf 6051171644292049518604) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 1098976173398802482) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282175639) (lf 6862900449926877265948) (lf 12282175639) (lf 12282175639)) (node (lf 8120639543) (lf 1062938032275816462) (lf 8120639543) (lf 8120639543)) (node (lf 5973401685) (lf 9002686725987477143566) (lf 5973401685) (lf 5973401685)) (lf 68727731871803)) (node (node (lf 1302559) (lf 8855274911780210950174) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 141298250596388) (lf 17114325179) (lf 17114325179)) (node (lf 14832803997) (lf 7231817312605183361044) (lf 14832803997) (lf 14832803997)) (lf 3457297)) (node (node (lf 11879653541) (lf 9298113875234985246772) (lf 11879653541) (lf 11879653541)) (node (lf 119860593524939) (lf 1157559258209747018) (lf 119860593524939) (lf 119860593524939)) (node (lf 909351) (lf 1125984577426145306) (lf 909351) (lf 909351)) (lf 3539273)))) (node (node (node (node (lf 1368215) (lf 3440993) (lf 1368215) (lf 1368215)) (node (lf 15906250925) (lf 8043681238323460374586) (lf 15906250925) (lf 15906250925)) (node (lf 130305886871693) (lf 1157560360539963508) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250187) (lf 1098968476817408036) (lf 16846250187) (lf 16846250187))) (node (node (lf 44531361898505) (lf 7896107262643771342864) (lf 44531361898505) (lf 44531361898505)) (node (lf 103915996995733) (lf 945844441561317384) (lf 103915996995733) (lf 103915996995733)) (node (lf 102762974726248130400518164) (lf 738667312084975628) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664461525) (lf 1126010965704917062) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6789122479188201341064) (lf 7379535384781250838556) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11584834534455804051482) (lf 1098966829697499156) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1794139) (lf 747675610851360782) (lf 1794139) (lf 1794139)) (lf 68727732084797)) (node (node (lf 7010483411371519295630) (lf 9372080983420424912926) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548465) (lf 882803394304573490) (lf 1548465) (lf 1548465)) (node (lf 14967038111) (lf 1107966880113016852) (lf 14967038111) (lf 14967038111)) (lf 3408159))) (node (node (node (lf 110512261177481) (lf 3228021) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702695) (lf 9371873840927309676616) (lf 11879702695) (lf 11879702695)) (node (lf 61028197523471) (lf 9002650693891923230728) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307900154029) (lf 1107976775717666854) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1220629) (lf 7822131139562495524888) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 747686058225090572) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 1107962482066505740) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775538391) (lf 1126010965705211978) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10404369013426501156891) (lf 9298140883638609985564) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4094124077) (lf 141297311399958) (lf 4094124077) (lf 4094124077)) (node (lf 138003676356811) (lf 1062927584633339918) (lf 138003676356811) (lf 138003676356811)) (lf 69827243729007)) (node (node (lf 160532187643941) (lf 9372080991117006307372) (lf 160532187643941) (lf 160532187643941)) (node (lf 117111747322053) (lf 1157554859760517188) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105567) (lf 909809593067552790) (lf 2105567) (lf 2105567)) (lf 3162419))) (node (node (node (lf 112710479126669) (lf 3375485) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702673) (lf 9298140911126400680014) (lf 11879702673) (lf 11879702673)) (node (lf 5436416017) (lf 9076545756577952743432) (lf 5436416017) (lf 5436416017)) (node (lf 69826572574799) (lf 882803388197666866) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1237015) (lf 9298113859841822457880) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 1157507577135939598) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415315) (lf 8707529813608332689422) (lf 135804250415315) (lf 135804250415315)) (lf 113643749955258445950812216)) (node (node (lf 85837127663781805736230924) (lf 9371756724247253647390) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091037) (lf 945844442769276954) (lf 16980091037) (lf 16980091037)) (node (lf 6241869853) (lf 9003074035555431710734) (lf 6241869853) (lf 6241869853)) (lf 3187075)) (node (node (lf 100067236446375) (lf 8043618184630142189620) (lf 100067236446375) (lf 100067236446375)) (node (lf 12101460473106039078920) (lf 17247879238) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1941733) (lf 909811792090808346) (lf 1941733) (lf 1941733)) (lf 3178821))) (node (node (node (lf 10671497359) (lf 6715326490739862650896) (lf 10671497359) (lf 10671497359)) (node (lf 102266796671155) (lf 9372081028500401651824) (lf 102266796671155) (lf 102266796671155)) (node (lf 185823505580115) (lf 7748272099076415275020) (lf 185823505580115) (lf 185823505580115)) (node (lf 16846315731) (lf 1062957271447289924) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429708439) (lf 7822131141761518780444) (lf 14429708439) (lf 14429708439)) (node (lf 8120639529) (lf 1098966829294845966) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 693632412638461966) (lf 8120901717) (lf 8120901717)) (lf 1702429936633724986)) (node (node (lf 34636696870927) (lf 7600959365160463040542) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819226783) (lf 141298250924068) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 9002704743684521541652) (lf 1826911) (lf 1826911)) (lf 3195157)) (node (node (lf 12416524425) (lf 9372062981116543303732) (lf 12416524425) (lf 12416524425)) (node (lf 1679437) (lf 1157554860700041298) (lf 1679437) (lf 1679437)) (node (lf 16711983305) (lf 747687705479266340) (lf 16711983305) (lf 16711983305)) (lf 3457357)))) (node (node (node (node (lf 40133852274697) (lf 3539297) (lf 40133852274697) (lf 40133852274697)) (node (lf 12684992653) (lf 9298086856935755857978) (lf 12684992653) (lf 12684992653)) (node (lf 130305886822541) (lf 5239505895649074839560) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930637) (lf 7748434242956652068902) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82209907429036952849072140) (lf 9371900831738748370960) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 134702322573461) (lf 141296371875848) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510330785989) (lf 747674511339733004) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298276040563618513076) (lf 1108000964973576262) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7969822190145161560200) (lf 8043618171436002656284) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685107355) (lf 1157515274254319638) (lf 12685107355) (lf 12685107355)) (node (lf 50033349713947) (lf 801718803695550478) (lf 50033349713947) (lf 50033349713947)) (lf 114852675792889672658419804)) (node (node (lf 8191210140627843072142) (lf 8043618178033072422952) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1515681) (lf 1157536166854606898) (lf 1515681) (lf 1515681)) (node (lf 778333) (lf 945837292990906388) (lf 778333) (lf 778333)) (lf 3260709))) (node (node (node (lf 221197) (lf 3252619) (lf 221197) (lf 221197)) (node (lf 12819226767) (lf 9371900864724097204300) (lf 12819226767) (lf 12819226767)) (node (lf 122059751022794) (lf 9002677715489687502856) (lf 122059751022794) (lf 122059751022794)) (node (lf 132507057627309) (lf 9076707902657212792870) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1243022086335823893) (lf 7822230218754297856024) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 30239992635415) (lf 88520081850380) (lf 30239992635415) (lf 30239992635415)) (node (lf 9002984002601856041108) (lf 1062926485256241164) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775308983) (lf 1108000964973805650) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 120409073901723) (lf 6862945487022662680606) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107765) (lf 1157560354231730198) (lf 8389107765) (lf 8389107765)) (node (lf 120410684874907) (lf 1125977980356050958) (lf 120410684874907) (lf 120410684874907)) (lf 9445881521099733975230)) (node (node (lf 125906229502117) (lf 8855337970971087274030) (lf 125906229502117) (lf 125906229502117)) (node (lf 125358017413317) (lf 1157559257807093828) (lf 125358017413317) (lf 125358017413317)) (node (lf 2105565) (lf 909809595483504662) (lf 2105565) (lf 2105565)) (lf 3326259))) (node (node (node (lf 112160656195725) (lf 3473789) (lf 112160656195725) (lf 112160656195725)) (node (lf 16174686381) (lf 9372081009808703979598) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 74774173237256) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 1062947375842639922) (lf 1974385) (lf 1974385))) (node (node (lf 47832447049751) (lf 9298275989428408090648) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 801729253887852558) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 5682272792713718054926) (lf 135804116164759) (lf 135804116164759)) (lf 16712130777)) (node (node (lf 121506572230797) (lf 7896026205547059920926) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228309039) (lf 88521021702170) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 1107963581578461198) (lf 6241755165) (lf 6241755165)) (lf 3449251)) (node (node (lf 10920724719606218129416) (lf 9298077846437966217268) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13490495625) (lf 141303619682374) (lf 13490495625) (lf 13490495625)) (node (lf 16443613413) (lf 1098962979258941466) (lf 16443613413) (lf 16443613413)) (lf 3293509))) (node (node (node (lf 113810124972175) (lf 9371657637358869921808) (lf 113810124972175) (lf 113810124972175)) (node (lf 133053390700723) (lf 141303619682337) (lf 133053390700723) (lf 133053390700723)) (node (lf 133605361377491) (lf 9224011624975863758860) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007157) (lf 1126007667170000964) (lf 2007157) (lf 2007157))) (node (node (lf 13745439023113) (lf 9150296715071022415900) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639129) (lf 1157507577538592788) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 9002704740385986658318) (lf 8120901657) (lf 8120901657)) (lf 139105067032763)) (node (node (lf 52228882882575) (lf 9371864810638310735902) (lf 52228882882575) (lf 52228882882575)) (node (lf 516153) (lf 141298384814118) (lf 516153) (lf 516153)) (node (lf 6376087583) (lf 7453232284685629177876) (lf 6376087583) (lf 6376087583)) (lf 3326231)) (node (node (lf 15772115119) (lf 9371864823832450269238) (lf 15772115119) (lf 15772115119)) (node (lf 59928551661581) (lf 1157560358258262098) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712081577) (lf 882795694300626980) (lf 16712081577) (lf 16712081577)) (lf 3227987)))) (node (node (node (node (lf 10268844169) (lf 3375473) (lf 10268844169) (lf 10268844169)) (node (lf 130304007577765) (lf 8855419042361449857082) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 630578722004631560) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1639378441600868428) (lf 8707745999584586399782) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 97316511015053) (lf 9372080975723843518480) (lf 97316511015053) (lf 97316511015053)) (node (lf 103915996881045) (lf 1125988426656464904) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 801717706868277260) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040562678857908) (lf 135247849963590) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 50029859676187) (lf 9371783744745506291740) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325083) (lf 1157522970835828758) (lf 12819325083) (lf 12819325083)) (node (lf 104576584825608357357895706) (lf 801718806379905038) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 114852675792886373586534460)) (node (node (lf 270361) (lf 9371765739143089799212) (lf 270361) (lf 270361)) (node (lf 2105505) (lf 1098976176418750514) (lf 2105505) (lf 2105505)) (node (lf 761937) (lf 6125012669280108625942) (lf 761937) (lf 761937)) (lf 3457321))) (node (node (node (lf 614427) (lf 3449251) (lf 614427) (lf 614427)) (node (lf 3288703017) (lf 9372062994310682837068) (lf 3288703017) (lf 3288703017)) (node (lf 5436465229) (lf 6125057697579801018376) (lf 5436465229) (lf 5436465229)) (node (lf 139104127393965) (lf 9076743931454231822374) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108525703317) (lf 9371765728147973521432) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407757334) (lf 1157554856002420748) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587207) (lf 9076897039547911536652) (lf 48934106587207) (lf 48934106587207)) (lf 1144050661371822294)) (node (node (lf 119859250954395) (lf 8043555122140730982430) (lf 119859250954395) (lf 119859250954395)) (node (lf 12685107373) (lf 747686059164614682) (lf 12685107373) (lf 12685107373)) (node (lf 8191345281055680184474) (lf 9076707889463073259534) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1056895)) (node (node (lf 125356406571173) (lf 8043708253324154880046) (lf 125356406571173) (lf 125356406571173)) (node (lf 5839069255) (lf 111061479538758) (lf 5839069255) (lf 5839069255)) (node (lf 1777825) (lf 738675008666370074) (lf 1777825) (lf 1777825)) (lf 3359035))) (node (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 9372026969911710318676) (lf 1466419) (lf 1466419)) (node (lf 14027432081) (lf 1107960283043577864) (lf 14027432081) (lf 14027432081)) (node (lf 1153054011597390000) (lf 1125997771565350962) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1252047979033116695) (lf 6346391615862070296604) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 9076653869361651826838) (lf 141296774201358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108004270019068054) (lf 7453160223793056235534) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 9445854497302812229816)) (node (node (lf 8117288054694580748428) (lf 7527109338470707314718) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8523341855) (lf 1125988427864424474) (lf 8523341855) (lf 8523341855)) (node (lf 16980353243) (lf 9224480000436622770190) (lf 16980353243) (lf 16980353243)) (lf 3383707)) (node (node (lf 11879653543) (lf 9298086853637220974644) (lf 11879653543) (lf 11879653543)) (node (lf 6107537483) (lf 141304022384710) (lf 6107537483) (lf 6107537483)) (node (lf 16443547813) (lf 945840591525789722) (lf 16443547813) (lf 16443547813)) (lf 3375433))) (node (node (node (lf 13892968591) (lf 7822230214356251344912) (lf 13892968591) (lf 13892968591)) (node (lf 64324987412501) (lf 1157503178686709768) (lf 64324987412501) (lf 64324987412501)) (node (lf 133055538446547) (lf 5682272791614206427148) (lf 133055538446547) (lf 133055538446547)) (node (lf 1675407239156768820) (lf 1098986069003452484) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 84628054252200188107210760) (lf 8043537106642709839900) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622837) (lf 882794047583322132) (lf 16711622837) (lf 16711622837)) (node (lf 14564384921) (lf 7453223274187839537166) (lf 14564384921) (lf 14564384921)) (lf 9372081034555501134042)) (node (node (lf 86441664369572614550798350) (lf 9371900839435329765406) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 466993) (lf 1157540564095877158) (lf 466993) (lf 466993)) (node (lf 6375989279) (lf 9076599806370551054356) (lf 6375989279) (lf 6375989279)) (lf 3522841)) (node (node (lf 15704998062) (lf 8043744286519220420662) (lf 15704998062) (lf 15704998062)) (node (lf 114912724082885) (lf 1157559260491448428) (lf 114912724082885) (lf 114912724082885)) (node (lf 136355549839528) (lf 90167336026148) (lf 136355549839528) (lf 136355549839528)) (lf 3391829))))) (node (node (node (node (node (lf 1368201) (lf 3318163) (lf 1368201) (lf 1368201)) (node (lf 90673421238059478307602444) (lf 9372026953419035902006) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713566560397) (lf 141303753916526) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846266603) (lf 9002920925262728740900) (lf 16846266603) (lf 16846266603))) (node (node (lf 26939175854093) (lf 8043618164838932889616) (lf 26939175854093) (lf 26939175854093)) (node (lf 101716973740181) (lf 801729253485199368) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 9002704739286475030540) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028053) (lf 111058056986694) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 101715094446217) (lf 6863008536317934354460) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 909808497246945300) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 747675608167006222) (lf 14564270233) (lf 14564270233)) (lf 9372076526007534436538)) (node (node (lf 105014032031887) (lf 9371927861033094037534) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564833) (lf 1107976778603741222) (lf 1564833) (lf 1564833)) (node (lf 14967070879) (lf 945837291111759892) (lf 14967070879) (lf 14967070879)) (lf 3473693))) (node (node (node (lf 13490266249) (lf 3506545) (lf 13490266249) (lf 13490266249)) (node (lf 8707709976289488437388) (lf 9372062984415078187066) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232104534031) (lf 7453124191697502322696) (lf 52232104534031) (lf 52232104534031)) (node (lf 132507057873069) (lf 1062940778772873254) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7674638256168252850316) (lf 8043483061248158040088) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857885867424759956) (lf 1157507577001721868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206597) (lf 1062926485121712140) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440148023) (lf 1062960570116702282) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 6107160603) (lf 9371900838335818137628) (lf 6107160603) (lf 6107160603)) (node (lf 16845856923) (lf 1157540563022135318) (lf 16845856923) (lf 16845856923)) (node (lf 138003542139035) (lf 9076680867865308987406) (lf 138003542139035) (lf 138003542139035)) (lf 9445872513899808129212)) (node (node (lf 1319057) (lf 9298140892434703007788) (lf 1319057) (lf 1319057)) (node (lf 178125984563269) (lf 909834887673495620) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827037) (lf 747680006213517334) (lf 1827037) (lf 1827037)) (lf 3457325))) (node (node (node (lf 42334217707533) (lf 3219847) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703057) (lf 9371909873022863589454) (lf 7583703057) (lf 7583703057)) (node (lf 7583965261) (lf 8707610875103090622472) (lf 7583965261) (lf 7583965261)) (node (lf 9298226494919463764140) (lf 1125991174495911974) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 116560313385109) (lf 7896134288639582126104) (lf 116560313385109) (lf 116560313385109)) (node (lf 135802102669463) (lf 725160913396727822) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003799) (lf 666610814874189838) (lf 65426781003799) (lf 65426781003799)) (lf 2039929)) (node (node (lf 51129237069837) (lf 7600869293167915466782) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980091061) (lf 141297579507738) (lf 16980091061) (lf 16980091061)) (node (lf 6241869909) (lf 9076743918260092289038) (lf 6241869909) (lf 6241869909)) (lf 2105597)) (node (node (lf 11745435815) (lf 7822239241346715402292) (lf 11745435815) (lf 11745435815)) (node (lf 40136939708425) (lf 129753177489478) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990885) (lf 801725403449671706) (lf 1990885) (lf 1990885)) (lf 3506497))) (node (node (node (lf 43433863553039) (lf 6420169578360718196752) (lf 43433863553039) (lf 43433863553039)) (node (lf 168229171806259) (lf 9372026973210245202010) (lf 168229171806259) (lf 168229171806259)) (node (lf 50033618231379) (lf 6124958620587021942796) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846348531) (lf 1107983372787761202) (lf 16846348531) (lf 16846348531))) (node (node (lf 14429659287) (lf 7379409283991684235292) (lf 14429659287) (lf 14429659287)) (node (lf 3825639449) (lf 1157554856136638478) (lf 3825639449) (lf 3825639449)) (node (lf 5973401673) (lf 9076473702282449567758) (lf 5973401673) (lf 5973401673)) (lf 69827243499579)) (node (node (lf 17044242358287) (lf 9150422816960100646942) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292335) (lf 909817295487451172) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 693635711173345300) (lf 16980353229) (lf 16980353229)) (lf 3490065)) (node (node (lf 101716168319113) (lf 9371900851529957670964) (lf 101716168319113) (lf 101716168319113)) (node (lf 128656686547147) (lf 1157560357721391178) (lf 128656686547147) (lf 128656686547147)) (node (lf 974919) (lf 747687702794911780) (lf 974919) (lf 974919)) (lf 3162443)))) (node (node (node (node (lf 91269532598408) (lf 3473761) (lf 91269532598408) (lf 91269532598408)) (node (lf 12684992677) (lf 8043699252721969889338) (lf 12684992677) (lf 12684992677)) (node (lf 114912724033677) (lf 1157562559563251828) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056427) (lf 1107975676206366756) (lf 2056427) (lf 2056427))) (node (node (lf 44531361882121) (lf 8043681215233716191248) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702859460787) (lf 1157540562082611208) (lf 134702859460787) (lf 134702859460787)) (node (lf 119311307530437) (lf 747674508655378444) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664461493) (lf 1062964968028782662) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7969714099905612644488) (lf 7527109337371195686940) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12685107379) (lf 1157559254585868308) (lf 12685107379) (lf 12685107379)) (node (lf 67626341195859) (lf 9002758783581515202574) (lf 67626341195859) (lf 67626341195859)) (lf 68727329366109)) (node (node (lf 8191075032088930599054) (lf 9371729708147047514152) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548449) (lf 97867339972658) (lf 1548449) (lf 1548449)) (node (lf 17114587343) (lf 909808495971876884) (lf 17114587343) (lf 17114587343)) (lf 3178789))) (node (node (node (lf 110512261243017) (lf 3277173) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702671) (lf 9372026963314640552008) (lf 11879702671) (lf 11879702671)) (node (lf 61029271330831) (lf 9076437670186895654920) (lf 61029271330831) (lf 61029271330831)) (node (lf 139104396091621) (lf 1125991174495584294) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 29139004497941) (lf 7895918115857467949080) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 1157516373094875148) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 1125976880844423180) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775538359) (lf 9224471026222716846154) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 102815008792731) (lf 9371927859933582409756) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124061) (lf 1098966829831716886) (lf 4094124061) (lf 4094124061)) (node (lf 122610245001371) (lf 78072708120590) (lf 122610245001371) (lf 122610245001371)) (lf 69826975227999)) (node (node (lf 160532187676709) (lf 9371756733043346669614) (lf 160532187676709) (lf 160532187676709)) (node (lf 125908377247941) (lf 107762944950340) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826977) (lf 82470754631702) (lf 1826977) (lf 1826977)) (lf 3195187))) (node (node (node (lf 112711552868493) (lf 3391869) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686383) (lf 9371927887421373104206) (lf 16174686383) (lf 16174686383)) (node (lf 7583965201) (lf 801715507845021704) (lf 7583965201) (lf 7583965201)) (node (lf 69826572574767) (lf 882803390882021426) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 30238650343447) (lf 9371900836136794882072) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968418983) (lf 725164211931660302) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748119) (lf 666610817558544398) (lf 119311441748119) (lf 119311441748119)) (lf 13872528070710259286072)) (node (node (lf 86322065875085) (lf 6863008537417445982238) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341815) (lf 1157540563290570778) (lf 4228341815) (lf 4228341815)) (node (lf 8389369941) (lf 9076861011850404134926) (lf 8389369941) (lf 8389369941)) (lf 3318163)) (node (node (lf 1384489) (lf 7822320306140008218676) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 134148203790369) (lf 14027399365) (lf 14027399365)) (node (lf 2007269) (lf 945840589646643226) (lf 2007269) (lf 2007269)) (lf 3195205))) (node (node (node (lf 11745239183) (lf 6862900443329807499280) (lf 11745239183) (lf 11745239183)) (node (lf 1089973376620331187) (lf 9372081032898448162936) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 185823505596499) (lf 8707502790911056789516) (lf 185823505596499) (lf 185823505596499)) (node (lf 16846315699) (lf 107759522070596) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429905047) (lf 7895918118056491204636) (lf 14429905047) (lf 14429905047)) (node (lf 8120639513) (lf 1157559254183215118) (lf 8120639513) (lf 8120639513)) (node (lf 5973385241) (lf 7748326143371455447054) (lf 5973385241) (lf 5973385241)) (lf 140204713140467)) (node (node (lf 52228882915343) (lf 7896107270340352737310) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325167) (lf 1157559255659610148) (lf 17114325167) (lf 17114325167)) (node (lf 6376087639) (lf 9076491719979493965844) (lf 6376087639) (lf 6376087639)) (lf 3293461)) (node (node (lf 6789194545579406164104) (lf 8043618185729653817398) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928551710789) (lf 141301337931858) (lf 59928551710789) (lf 59928551710789)) (node (lf 16711983273) (lf 9076545771971115532324) (lf 16711983273) (lf 16711983273)) (lf 3490125)))) (node (node (node (node (lf 40134926016521) (lf 3195245) (lf 40134926016521) (lf 40134926016521)) (node (lf 15906349229) (lf 9371873833230728282170) (lf 15906349229) (lf 15906349229)) (node (lf 130306960629901) (lf 5682227753418909384712) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930605) (lf 801732000519438374) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907429036952849072136) (lf 9298122862643030704144) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 101716973625493) (lf 1157559253780561928) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206611) (lf 9002758782482003574796) (lf 134705007206611) (lf 134705007206611)) (node (lf 9298276040563618382004) (lf 1126015363751493702) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1269787) (lf 8855274910680699322396) (lf 1269787) (lf 1269787)) (node (lf 16845873339) (lf 747686058896179222) (lf 16845873339) (lf 16845873339)) (node (lf 67626072694811) (lf 7453286324582622838798) (lf 67626072694811) (lf 67626072694811)) (lf 114852675792889672658419772)) (node (node (lf 1318945) (lf 9371864816135868874792) (lf 1318945) (lf 1318945)) (node (lf 2105529) (lf 945853789087875122) (lf 2105529) (lf 2105529)) (node (lf 778329) (lf 9076743921558627172372) (lf 778329) (lf 778329)) (lf 3309861))) (node (node (node (lf 614413) (lf 3375481) (lf 614413) (lf 614413)) (node (lf 855780697969049742) (lf 9371909871923351961676) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999913480378728590) (lf 6124994647185017716744) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104127590605) (lf 9224281855247157641254) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1243039680132481045) (lf 7896017195049270280216) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 65424633258023) (lf 909815644810723340) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002017000365523092) (lf 1098955282677874700) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310421719) (lf 1126015363751723090) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 102265185861787) (lf 8043537107742221467678) (lf 102265185861787) (lf 102265185861787)) (node (lf 8389107757) (lf 1125988427595989014) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855771) (lf 7748542316153569624078) (lf 138003407855771) (lf 138003407855771)) (lf 1153061709118423230)) (node (node (lf 98967590600869) (lf 9371846805035894243374) (lf 98967590600869) (lf 98967590600869)) (node (lf 125358554284229) (lf 1107993271278157892) (lf 125358554284229) (lf 125358554284229)) (node (lf 1810593) (lf 1098960780236013590) (lf 1810593) (lf 1810593)) (lf 3391797))) (node (node (node (lf 112161729937549) (lf 3506557) (lf 112161729937549) (lf 112161729937549)) (node (lf 11879653521) (lf 9298122900026426048596) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 909801898902110216) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279995991998988336) (lf 97863917420594) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1252030385236410391) (lf 9372062965723380514840) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 7010591510958326464662) (lf 882794047180668942) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568621101266) (lf 6051207674188580175886) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 16712130745)) (node (node (lf 103914386137229) (lf 8043600158137004769310) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309023) (lf 1098966830100152346) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 1125977980356378638) (lf 8389369885) (lf 8389369885)) (lf 3482023)) (node (node (lf 97318121824421) (lf 9371864822732938641460) (lf 97318121824421) (lf 97318121824421)) (node (lf 972891882211803272) (lf 135250735710278) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15906676933) (lf 1107970178647900186) (lf 15906676933) (lf 15906676933)) (lf 3342661))) (node (node (node (lf 113811198713999) (lf 9371702673355143708688) (lf 113811198713999) (lf 113811198713999)) (node (lf 1482805) (lf 137449759055994) (lf 1482805) (lf 1482805)) (node (lf 119861130461395) (lf 5682263784414951669772) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727597867093) (lf 909834884250943556) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 31337759301653) (lf 9297870667660967264284) (lf 31337759301653) (lf 31337759301653)) (node (lf 16711622839) (lf 1157509776561881108) (lf 16711622839) (lf 16711622839)) (node (lf 14564384981) (lf 6125057700878335901710) (lf 14564384981) (lf 14564384981)) (lf 140204578660539)) (node (node (lf 52231030431767) (lf 7896134291938117009438) (lf 52231030431767) (lf 52231030431767)) (node (lf 516145) (lf 909818394999078950) (lf 516145) (lf 516145)) (node (lf 6376054863) (lf 747678909386244116) (lf 6376054863) (lf 6376054863)) (lf 3408153)) (node (node (lf 12483674284) (lf 7896134305132256542774) (lf 12483674284) (lf 12483674284)) (node (lf 100344237589254090412032012) (lf 1126015366369067090) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16174882985) (lf 909817289648947236) (lf 16174882985) (lf 16174882985)) (lf 3277139)))) (node (node (node (node (lf 11342585993) (lf 3408241) (lf 11342585993) (lf 11342585993)) (node (lf 103915460010125) (lf 9150566947541339553850) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898083468) (lf 5460875831733246869512) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1639378441600868396) (lf 882796793812254758) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 114908697059469) (lf 5829873772398985314328) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702859460773) (lf 725157614727577612) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470319253) (lf 882782497476739084) (lf 134704470319253) (lf 134704470319253)) (node (lf 2023543) (lf 137447141654598) (lf 2023543) (lf 2023543))) (node (node (lf 3959660571) (lf 8043681221830785957916) (lf 3959660571) (lf 3959660571)) (node (lf 16845889723) (lf 882794047717539862) (lf 16845889723) (lf 16845889723)) (node (lf 121510733439179) (lf 9002812826777043746830) (lf 121510733439179) (lf 121510733439179)) (lf 139105067245805)) (node (node (lf 270353) (lf 8043618180232095678508) (lf 270353) (lf 270353)) (node (lf 9445588753034933305504) (lf 1157559256599134258) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 729169) (lf 693636810684973078) (lf 729169) (lf 729169)) (lf 3506473))) (node (node (node (lf 1155085) (lf 3473785) (lf 1155085) (lf 1155085)) (node (lf 3288702993) (lf 9372081008709192351820) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 738665113061720072) (lf 5436465225) (lf 5436465225)) (node (lf 9298240007368016167116) (lf 9224317884044176670758) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117110136316053) (lf 7822257240352062128152) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107957927) (lf 1157559254048997388) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106587159) (lf 5534689832924518449166) (lf 48934106587159) (lf 48934106587159)) (lf 1144050661371822262)) (node (node (lf 119859250970779) (lf 7379481342685233922078) (lf 119859250970779) (lf 119859250970779)) (node (lf 12685107357) (lf 801729254693158938) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029675162) (lf 9224281842053018107918) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056893)) (node (node (lf 1368103) (lf 9298140893534214635566) (lf 1368103) (lf 1368103)) (node (lf 5839118407) (lf 111059332055110) (lf 5839118407) (lf 5839118407)) (node (lf 2105553) (lf 747682205236772890) (lf 2105553) (lf 2105553)) (lf 3350935))) (node (node (node (lf 2080514063) (lf 3539327) (lf 2080514063) (lf 2080514063)) (node (lf 32439284441139) (lf 9372062998708729348180) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948553) (lf 5460875833932270125068) (lf 16174948553) (lf 16174948553)) (node (lf 16577896691) (lf 909824988646293554) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671562903) (lf 6420178592157042720796) (lf 10671562903) (lf 10671562903)) (node (lf 1515577) (lf 909815644944941070) (lf 1515577) (lf 1515577)) (node (lf 1108007568621101206) (lf 7748308128972945932302) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 2056315)) (node (node (lf 8117414157133615939732) (lf 7822257243650597011486) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819325111) (lf 1157562553523453978) (lf 12819325111) (lf 12819325111)) (node (lf 14832853149) (lf 5682272796012252938260) (lf 14832853149) (lf 14832853149)) (lf 3211529)) (node (node (lf 12416524455) (lf 7896161325630509187124) (lf 12416524455) (lf 12416524455)) (node (lf 1486237360290627659) (lf 1157540566511796298) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15369543845) (lf 1062934181837635610) (lf 15369543845) (lf 15369543845)) (lf 3408201))) (node (node (node (lf 113811198828687) (lf 9371756716550672252944) (lf 113811198828687) (lf 113811198828687)) (node (lf 64324987297813) (lf 1157506477221642248) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 693631313126834188) (lf 1744981) (lf 1744981)) (node (lf 1675405039931916340) (lf 1107993268392411204) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 84628054252200188107194376) (lf 8043555121041219354652) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416524441) (lf 88520618721300) (lf 12416524441) (lf 12416524441)) (node (lf 14564368585) (lf 7748371179367729233934) (lf 14564368585) (lf 14564368585)) (lf 9372081034555501134010)) (node (node (lf 86441664369572614550765582) (lf 8043744273325080887326) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 96718788214909369626001440) (lf 1157554857747251238) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523603999) (lf 882786895523250196) (lf 8523603999) (lf 8523603999)) (lf 3244315)) (node (node (lf 1417261) (lf 9298122883533751631926) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 1157560360003092588) (lf 130306155323595) (lf 130306155323595)) (node (lf 131956697792680) (lf 1098968476817080356) (lf 131956697792680) (lf 131956697792680)) (lf 3424597))))) (node (node (node (node (node (lf 1237135) (lf 3375457) (lf 1237135) (lf 1237135)) (node (lf 11879686309) (lf 9372062982216054931510) (lf 11879686309) (lf 11879686309)) (node (lf 130306960629963) (lf 137449758998638) (lf 130306960629963) (lf 130306960629963)) (node (lf 15906726091) (lf 9224281854147646013476) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898509) (lf 9297996761853464100880) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025331) (lf 88519813414920) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762089264516544363790356) (lf 9224065668171392303116) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104933028021) (lf 1098989367538040902) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 119307280490633) (lf 8043600157037493141532) (lf 119307280490633) (lf 119307280490633)) (node (lf 67624193450011) (lf 945844442366623764) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711884953) (lf 7453232281387094294542) (lf 16711884953) (lf 16711884953)) (lf 2072701)) (node (node (lf 122606218076303) (lf 9372026940224896368670) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105535) (lf 1157560355305472038) (lf 2105535) (lf 2105535)) (node (lf 14967038159) (lf 81371243003924) (lf 14967038159) (lf 14967038159)) (lf 3490077))) (node (node (node (lf 92919001391241) (lf 3539313) (lf 92919001391241) (lf 92919001391241)) (node (lf 1433647) (lf 9371864833728054919240) (lf 1433647) (lf 1433647)) (node (lf 61028197556239) (lf 8707502788712033533960) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127639757) (lf 91266847653926) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7674638256168252850312) (lf 6862900447727854010392) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9002839869819446395028) (lf 725164211797442572) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 76973196492812) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 1098989367538335818) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738740763) (lf 8855419025868775440412) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150620029082) (lf 1062938032812687382) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245066955) (lf 909805195021041678) (lf 122610245066955) (lf 122610245066955)) (lf 9445872510601273245884)) (node (node (lf 1351717) (lf 9372026947921477763116) (lf 1351717) (lf 1351717)) (node (lf 178126521434181) (lf 945863684692525124) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827033) (lf 747680008897871894) (lf 1827033) (lf 1827033)) (lf 3506477))) (node (node (node (lf 42334217805837) (lf 3244411) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702701) (lf 8855419053356566134862) (lf 11879702701) (lf 11879702701)) (node (lf 5436448785) (lf 747672312316477448) (lf 5436448785) (lf 5436448785)) (node (lf 9298240007367613317292) (lf 9076897053841562697766) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 116560313417877) (lf 7896161310237346398232) (lf 116560313417877) (lf 116560313417877)) (node (lf 105015642841255) (lf 1157506477624295438) (lf 105015642841255) (lf 105015642841255)) (node (lf 65427317907479) (lf 7453151216593801478158) (lf 65427317907479) (lf 65427317907479)) (lf 66528305946681)) (node (node (lf 85837127663781805736280084) (lf 7822230222052832739358) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12684992669) (lf 909815645750247450) (lf 12684992669) (lf 12684992669)) (node (lf 6241869901) (lf 9224317870850037137422) (lf 6241869901) (lf 6241869901)) (lf 2105593)) (node (node (lf 12282306727) (lf 7896026217641687826484) (lf 12282306727) (lf 12282306727)) (node (lf 12101460473106039095364) (lf 141303082745926) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1990891) (lf 882790194058133530) (lf 1990891) (lf 1990891)) (lf 3522881))) (node (node (node (lf 5301854223) (lf 6862891436130552741904) (lf 5301854223) (lf 5301854223)) (node (lf 102816619602099) (lf 9372063002007264231514) (lf 102816619602099) (lf 102816619602099)) (node (lf 1522266157846528083) (lf 639588117598289932) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16577880275) (lf 909834881834991684) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782161559) (lf 7526983236581629083676) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120639541) (lf 88520216395790) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 6051225688587089690638) (lf 8120901719) (lf 8120901719)) (lf 1702429936701104218)) (node (node (lf 34636696870935) (lf 9297996769550045495326) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819292319) (lf 945846092506480676) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 7748326146669990330388) (lf 14832738461) (lf 14832738461)) (lf 3522833)) (node (node (lf 12416524453) (lf 9298239976024551850036) (lf 12416524453) (lf 12416524453)) (node (lf 128657491853515) (lf 1157562556744679498) (lf 128657491853515) (lf 128657491853515)) (node (lf 974887) (lf 7453232293481722200100) (lf 974887) (lf 974887)) (lf 3293515)))) (node (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 11611185293) (lf 9371864826031473524794) (lf 11611185293) (lf 11611185293)) (node (lf 130306155323533) (lf 1126035157578367094) (lf 130306155323533) (lf 130306155323533)) (node (lf 1925323) (lf 7231925408891845099558) (lf 1925323) (lf 1925323))) (node (node (lf 44533509398537) (lf 9371864802941729341456) (lf 44533509398537) (lf 44533509398537)) (node (lf 99517816152213) (lf 1157554855733985288) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771155) (lf 7453232280287582666764) (lf 134704738771155) (lf 134704738771155)) (node (lf 134705544077493) (lf 115456103563334) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7969822190145161576596) (lf 7822257242551085383708) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916399648923) (lf 1125988427461771284) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909840411) (lf 9076545759876487626766) (lf 52232909840411) (lf 52232909840411)) (lf 68727329366077)) (node (node (lf 8191210140627843104918) (lf 7822230227550390878248) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105533) (lf 141299190120498) (lf 2105533) (lf 2105533)) (node (lf 14966972575) (lf 9002920916466635718676) (lf 14966972575) (lf 14966972575)) (lf 3195173))) (node (node (node (lf 900812294652559497) (lf 3309941) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12819226791) (lf 8043708269816829296716) (lf 12819226791) (lf 12819226791)) (node (lf 114912858300559) (lf 9224011622776840503304) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091597) (lf 909818391576526886) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 46731190542357) (lf 8043492068447412797464) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796951) (lf 801729253753634828) (lf 31339772796951) (lf 31339772796951)) (node (lf 8117540287063797563540) (lf 909804097925365772) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140204444672215) (lf 1062964968163213394) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 120407194837147) (lf 9372026939125384740892) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107771) (lf 1157559254720086038) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356763) (lf 1098956382189174798) (lf 138003676356763) (lf 138003676356763)) (lf 115457138711704186634616894)) (node (node (lf 99517413531813) (lf 9371765740242601426990) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276964864197) (lf 141300398407748) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1810649) (lf 1098960780235685910) (lf 1810649) (lf 1810649)) (lf 3277107))) (node (node (node (lf 112711552966797) (lf 3416479) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686313) (lf 9372026966613175435342) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 9002893888271801679880) (lf 14027448525) (lf 14027448525)) (node (lf 62129856700463) (lf 909824986230341682) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47830836387863) (lf 9150548914451132366872) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968418967) (lf 738678859104550926) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804653068499) (lf 9002677718788222386190) (lf 135804653068499) (lf 135804653068499)) (lf 13872528070710125068344)) (node (node (lf 121506572230805) (lf 7600878300367170224158) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228341791) (lf 1062938033081122842) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 9224434964440348983310) (lf 6241820701) (lf 6241820701)) (lf 3350935)) (node (node (lf 22542605918217) (lf 7600977391653600460852) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564270277) (lf 134151224066118) (lf 14564270277) (lf 14564270277)) (node (lf 1876165) (lf 1062934181703106586) (lf 1876165) (lf 1876165)) (lf 3227973))) (node (node (node (lf 13892722831) (lf 7895918111459421437968) (lf 13892722831) (lf 13892722831)) (node (lf 133053122248883) (lf 88520082333708) (lf 133053122248883) (lf 133053122248883)) (node (lf 120410953392339) (lf 639588120282644492) (lf 120410953392339) (lf 120410953392339)) (node (lf 16309182643) (lf 1098986069003124804) (lf 16309182643) (lf 16309182643))) (node (node (lf 963870386419859607) (lf 8043492070646436053020) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416639157) (lf 1107974028549603342) (lf 12416639157) (lf 12416639157)) (node (lf 8120901705) (lf 8707556835206096961550) (lf 8120901705) (lf 8120901705)) (lf 140204713140459)) (node (node (lf 52231030431771) (lf 8043681222930297585694) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325151) (lf 801732003941990438) (lf 17114325151) (lf 17114325151)) (node (lf 6376087631) (lf 738671707447132180) (lf 6376087631) (lf 6376087631)) (lf 3326229)) (node (node (lf 12550791341) (lf 7896107283534492270646) (lf 12550791341) (lf 12550791341)) (node (lf 42336231399437) (lf 1098993768604794962) (lf 42336231399437) (lf 42336231399437)) (node (lf 15369576617) (lf 801730898323456036) (lf 15369576617) (lf 15369576617)) (lf 3162451)))) (node (node (node (node (lf 40134926082057) (lf 3244397) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906218125) (lf 8043735281518988918842) (lf 15906218125) (lf 15906218125)) (node (lf 8707854109071898132676) (lf 6124949611188743929864) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722466349) (lf 882796791127900198) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907429036952849055752) (lf 9372026932528314974224) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 134702591025317) (lf 1107974028146950152) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330785941) (lf 9076545758776975998988) (lf 121510330785941) (lf 121510330785941)) (node (lf 9150688575524852891828) (lf 129749754937414) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 2080612379) (lf 9150422815860589019164) (lf 2080612379) (lf 2080612379)) (node (lf 12819325107) (lf 1157516373765963798) (lf 12819325107) (lf 12819325107)) (node (lf 67626072629275) (lf 7748434229762512535566) (lf 67626072629275) (lf 67626072629275)) (lf 114852675792889672658288700)) (node (node (lf 270367) (lf 9372026945722454507560) (lf 270367) (lf 270367)) (node (lf 1450145) (lf 1157554858552557618) (lf 1450145) (lf 1450145)) (node (lf 778321) (lf 1098959680724385812) (lf 778321) (lf 778321)) (lf 3326245))) (node (node (node (lf 221199) (lf 3408249) (lf 221199) (lf 221199)) (node (lf 3288719377) (lf 9371927886321861476428) (lf 3288719377) (lf 3288719377)) (node (lf 999913480378728590) (lf 9002686722688942260232) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104127590573) (lf 8707809049979369701414) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1243039680132513813) (lf 9297969744653746339864) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 65424633258007) (lf 945844441829752844) (lf 65424633258007) (lf 65424633258007)) (node (lf 9003002018649834291348) (lf 1107962482066833420) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 135805995245751)) (node (node (lf 119857371906203) (lf 9371702681051725103134) (lf 119857371906203) (lf 119857371906203)) (node (lf 8389107741) (lf 1157562553255018518) (lf 8389107741) (lf 8389107741)) (node (lf 138003407790235) (lf 909805197436993550) (lf 138003407790235) (lf 138003407790235)) (lf 1153061708849987774)) (node (node (lf 125355869667493) (lf 9371864819434403758126) (lf 125355869667493) (lf 125355869667493)) (node (lf 125358554316997) (lf 1126007669787672644) (lf 125358554316997) (lf 125358554316997)) (node (lf 1777873) (lf 1107967979624972310) (lf 1777873) (lf 1777873)) (lf 3424565))) (node (node (node (lf 112161730035853) (lf 3539325) (lf 112161730035853) (lf 112161730035853)) (node (lf 16174686377) (lf 9371909876321398472788) (lf 16174686377) (lf 16174686377)) (node (lf 14027432137) (lf 945830695921139720) (lf 14027432137) (lf 14027432137)) (node (lf 13577380161132323012656) (lf 1098976173398474802) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1252047977422454807) (lf 9372080980121890029592) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 9076653869361651925158) (lf 1157532865903755278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999917878962176150) (lf 6567716508253387145230) (lf 999917878962176150) (lf 999917878962176150)) (lf 16712114393)) (node (node (lf 121506572181645) (lf 9371765731446508404766) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341879) (lf 1157559254988521498) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 9076897040647423164430) (lf 14832853205) (lf 14832853205)) (lf 3514795)) (node (node (lf 101716168335525) (lf 7822347327737772490804) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663051) (lf 141303753916486) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 1125984577425817626) (lf 15906676901) (lf 15906676901)) (lf 3162439))) (node (node (node (lf 11745353871) (lf 9371720687753653223440) (lf 11745353871) (lf 11745353871)) (node (lf 29140480991253) (lf 1157502079175065608) (lf 29140480991253) (lf 29140480991253)) (node (lf 133055269994707) (lf 666609715362562060) (lf 133055269994707) (lf 133055269994707)) (node (lf 68727597867061) (lf 945863681269973060) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 84626873552489231146975240) (lf 9371657643955939688476) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416622761) (lf 1157516373631746068) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 7231862345302922264590) (lf 14564384969) (lf 14564384969)) (lf 138005018534075)) (node (node (lf 86441664234464075638292494) (lf 8043708244528061857822) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 499769) (lf 1157536166049300518) (lf 499769) (lf 499769)) (node (lf 8523604055) (lf 9076545763175022510100) (lf 8523604055) (lf 8523604055)) (lf 3424537)) (node (node (lf 15704899756) (lf 9371873831031705026614) (lf 15704899756) (lf 15704899756)) (node (lf 100344827939109294114947084) (lf 1157562557281550418) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16711753897) (lf 945846087204782116) (lf 16711753897) (lf 16711753897)) (lf 3293523)))) (node (node (node (node (lf 13490069641) (lf 3441009) (lf 13490069641) (lf 13490069641)) (node (lf 130304812884133) (lf 9298140900131284402234) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695823) (lf 6051171642093026263048) (lf 1695823) (lf 1695823)) (node (lf 1639371844329504812) (lf 9224254833649393369126) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 97316510998665) (lf 6715317487938654404632) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702322458773) (lf 725160913262510092) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771141) (lf 882782500161093644) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523817079) (lf 1108019656671526982) (lf 8523817079) (lf 8523817079))) (node (node (lf 6107144219) (lf 8043699236229295472668) (lf 6107144219) (lf 6107144219)) (node (lf 12550824091) (lf 88520752939030) (lf 12550824091) (lf 12550824091)) (node (lf 138003542139091) (lf 9076599803072016171022) (lf 138003542139091) (lf 138003542139091)) (lf 9445872513900345131228)) (node (node (lf 1319071) (lf 9371864818334892130348) (lf 1319071) (lf 1319071)) (node (lf 1613893) (lf 1157560356110778418) (lf 1613893) (lf 1613893)) (node (lf 1056857) (lf 693636813369327638) (lf 1056857) (lf 1056857)) (lf 3522857))) (node (node (node (lf 1946296333) (lf 3506553) (lf 1946296333) (lf 1946296333)) (node (lf 7583703085) (lf 8043744299713359953998) (lf 7583703085) (lf 7583703085)) (node (lf 7583965263) (lf 6567788562548890320904) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368016167084) (lf 1062940778907402278) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136348821) (lf 8043618169236979400728) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957911) (lf 1107974028415385612) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641470487) (lf 5682263785514463297550) (lf 52232641470487) (lf 52232641470487)) (lf 1117028513516011702)) (node (node (lf 1286173) (lf 8043564129339985739806) (lf 1286173) (lf 1286173)) (node (lf 16980091067) (lf 1157522971104264218) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029609626) (lf 8707809036785230168078) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056889)) (node (node (lf 3691323431) (lf 9372026949020989390894) (lf 3691323431) (lf 3691323431)) (node (lf 1468220762757857351) (lf 141300800766022) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1712289) (lf 747682207921127450) (lf 1712289) (lf 1712289)) (lf 3408193))) (node (node (node (lf 5301739535) (lf 5829855753602429288464) (lf 5301739535) (lf 5301739535)) (node (lf 1378133375436881971) (lf 9372026971011221946454) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027399313) (lf 5534662810227242549260) (lf 14027399313) (lf 14027399313)) (node (lf 16846332147) (lf 9002920932959310135346) (lf 16846332147) (lf 16846332147))) (node (node (lf 100615985504407) (lf 6641539521041959993372) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655849) (lf 1157536164438687758) (lf 3825655849) (lf 3825655849)) (node (lf 1108007568553951382) (lf 8707538820807587446798) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 69827377979483)) (node (node (lf 8117414157133615939724) (lf 7896044219945569435678) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325103) (lf 882795697723179044) (lf 12819325103) (lf 12819325103)) (node (lf 14832804045) (lf 675621312663830548) (lf 14832804045) (lf 14832804045)) (lf 3408145)) (node (node (lf 11342766217) (lf 8043735278220454035508) (lf 11342766217) (lf 11342766217)) (node (lf 120410416455883) (lf 1157554860163170378) (lf 120410416455883) (lf 120410416455883)) (node (lf 974959) (lf 1098962979259269146) (lf 974959) (lf 974959)) (lf 3424585))) (node (node (node (lf 927837191354318991) (lf 7600878292670588829712) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 93091568025198314593337364) (lf 725164211529007112) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135158341) (lf 7748326142271943819276) (lf 64327135158341) (lf 64327135158341)) (node (lf 1675407238955171892) (lf 1126007667170328644) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 84122774184073) (lf 7600842270470639566876) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622825) (lf 141297176854548) (lf 16711622825) (lf 16711622825)) (node (lf 16711885013) (lf 8707601871202370748430) (lf 16711885013) (lf 16711885013)) (lf 9372081034555501002938)) (node (node (lf 87421577519247) (lf 8855419026968287068190) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564861) (lf 91270270533670) (lf 1564861) (lf 1564861)) (node (lf 14967070935) (lf 882786898207604756) (lf 14967070935) (lf 14967070935)) (lf 3375389)) (node (node (lf 59926403915789) (lf 9371909859828724056118) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082829) (lf 1126029660020228204) (lf 114912724082829) (lf 114912724082829)) (node (lf 136354744303784) (lf 1107975676206039076) (lf 136354744303784) (lf 136354744303784)) (lf 3539285))))))
set_option maxRecDepth 524288 in
private def p31023 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3eac27988bb005a26442f481d09f6f0bac1768991005a22ea7d5c37b151e0f4c3a18749140a3eb47d9881f0ea620e43bb8a710e8e281c3a28a090e7216e42d986cf0d9a19cc33b8fab096e272407d80bd11753ece1bd87430e92281439c85bd0b6616ac32c8445087e11344f989f71106107404c84389f5b090c12289910056220a7d5c0cb0d3a0dec3a185b90b562f1c26e84c913fd3e161bd87430e9228143a28a09075627cc30983d3151d280e08a837b0e861d1c5038749140a1d1450487390b7a16e42d9839b071e02ac25b815d0ce624243678fa9028220e430a86130ea6266c4f98761083a01344418245078f113404b437b8b96182430887430e8e281c3a48a050e8a282439c85b90b6616ac31f863d1f0a0dec2cc859d09ce13ac27784f313fe27e44f888bb075612b42578673017602f44848693066e197438d84d9109a03fc3a88fa3103a220c122865886f73e143a487450c1218f430887430e8e281c50487390b7216cc2d58fab01560dec33986750cee27e44e484ad017a02fc1cf8403075622ec48489f10336155419b83c70ea21e0442681470e32045429d8a0317bb145428b8bdc878f1d0c3a48a0508921d1c50382ed03361ce42dc85ab0eea1f7441b80f9078e1b3406584c90d3a13644ff437b9f5602ac30887430e8e281c3a48a050e8a282439c85bd07360e647d689090332155419b8fa90e360dec17582ed109a21544c888bb0ea21d5c40e87870cb2052c224844d007a27c4441802d01513eb67d580ab0e921d14304863d0c7e18443a18747140e281439c8fad0d9e20dc41c883f0ea21d4c3ab884d103e1de47d988bb033603f40078fa311063ed6122844d0cb13ece3a2874314121ce405d80b913f227242a68fb186661c6a7d6c2ed05ce22ec05c89c89f573e143a487450c1218f431f87430b660e6c1c78fab1f5a3ebe484804f02c13eb630887430e8e281c3a48a050e8a282439c85b907360e542aa83370e363ea4426837b05d60bb43a88991117620740898659005a11244f84fab8e861d1c5038745141216e42d986730cea12c44fc4fa9866e1554367871b1f4f20dc7d2c84f10993e8e2de839b073201340544fa18cea13ac2a686cf1f3f122479d88369f0b3e147ce4f9b9f360ea27cec7470e9217ea1d1c3a31f371f543a781ac9f331e547c7c8050fa53e167c787490e8a182431f87430e8e281c50483951f3217243378f27139219dc30487490e8a18fc1cc83951db6085c55e80251f0a00240f64f998cc217227cbc83b10a13e563ac877a9f2716f42dc83d49f2306bc2fd4f8f8e8e1d242fc4f8d800e3c3a7c5c31f1f1319bc1394f878b720e6c1ca810f0006044a7c2caed0e8616f41cd8399152a029c04188829f0719b419182729f032f6c2108c089d7f176c3318ebe9eff09f40d64f7d8a2211aa7bdc7490e8a182431e4f798e8616342e04f77849e06bc0f64f758e7e139c2b685a29ee70df43668f470f813cae22b8f2a9e8b3d140a54f718b5610e27b7c3870b5606427b6c5cf076d3dae33482729ed3168c3978859100d3d7e0d0855d1ebd3d9e3da82809ecb068419e835d07393d8e2ee81b89ec317440dc4f5f8b0217027aec4fd09613d4e22885811eae3d4c2e083df09fa0eda7adc66505b13d661d5855f08313d5e2ab8559076d3d563df837c9ea7114421a496b87be10d249ec96b00ca018c49e496b92d601844d84f51838a08d27a7c6c10d7a199c26b4f4d8cba1af27a5c66904e13d263ac88128387070c16a4f478ea620e27a2c5a30f02213c4044f3d8a8a3cf27a1c84f0f453cf62b68f3c9e83163421c4f3f8342159c027815e9e7b138c23285a3090e202479dc84f0ff5203e3ab880f0b451e9e2a88619040a0fe43d387ed90221fb242cc85b10b11dc642287708efb20cc3be4f398b9e0ed279bc4ab05453cd62ee81ba9e67068c78785b907393cc60a582810f063cbe41d87b69e5b19942e44f2b87560f52794c65f1e193c9e0d78f2586820a8a789c6051e253c8e3028f218b96172278fc341049e0e7278ec5d70bba105a085c1a302153c6e30285c887c30f842e44f19852a075c0dc4f1581823c540634f1788da3ba677487709e2b14047874f138baa1722788c1a30a0a0442787c1a30221062e0cf836103153c3630685c89e17183c2e44f01866e3c02784c6690bba1722783c60f07d13c1630583e89e07183419081fa8e631cec3984f018e7a15541be814b0f7e213c3c04eff8e82195c77ec37d1042208c3e14efb893611e277cc66708f53bde427881c9deb1fcc423c833108d3bce10780509de319a42e44eef8cd209ba776c46b0fef1fdc33f874d105d3bae14f81ba9da7199c7694ee9908a1fc23cbc7cb10861eaa3a7c74f0f2d3b663a487451db13b9e20283b69dcb3af43f74edb8e921d1476d476990861da2771c6770cea3b861318ed508d53b7e40287f69dbb011455d47f590321fd276dc2110c7d3b66201863c9daf11b41328ed58fee20143d84ed38e8e1d0c1ca83870d761af426982d49da3050405b4ecf81622c32766c2b316653b2e3d58ec990861e32763c27904c53b1624d80c69d871d1c3a2849d0d211ebe40c87ae9d83007c0534ebf8e8e1d1414886928fcb1f941d247e7900a1f9a3f2c7e51d7b210c3e54ebb8756105a3ecc8450fb13ae635d82cf09ad3ade2f485e31795) (ReplayFast.packedGroup 6 0xf2c32c87df1076207a1bdc05b08c60e7c170819b0e921d1c3a287430e7216ac1cd8387031e04541e587db0fbe1f843ad87530eaa20043b0881f107a025432c889714d629a452f837b00e61b3c237870b0e22293c532856f0a310dee02d82e103361d243a187390ec21f0404a837d112e0d4c03889be82eb1d243a387450e861ce42dc85b31412281450389f713e2112427789f91f22255c45d819b05da0f1c4cd823f0c2a196440f87530eee1f7c0ba80fd0ebe0f2a0bac175007a1d0c4ab88bb13ee27c42de839b0732003c00980a9110505d63a18749140a27dc4f884490e8e281c3a28a09078e266c30a8739047e19644108755101a1f0c40f87530eee20743a887a30f023e441bd8bfb0cee272419a895711760bb40cd89f909de0e541c78205034e0aac05580bf01f205d448443c78e86255c45d8f9113f21d1c50389f713e20dec3a28a090b7a0e6c1cc8395071e27fc33b89c9078e27cc4d782ab044a02fc3cf8053001e005c053899100123dda4d7c7490e8e06cc0d786028f3f0dec3a18749140a1d145048613151e1d1c50389f713e215444ab88bb05da3e444fc84ef08921ce41cc8387007a1e7c32c8239048609144d789911106077c04c82348f3f066c2dc85b3103a207c3a887530fd21ddc1fc80fd0ebf0e7c05584b6878f1d0c3a38a0712ae22ec176819b13ee27c42778749140a11247b3879f007a013c0268909110609141e3875f0ec21d8c3a887530eaa1e043bb87c3101a05d407d479f9ece1d0c3a38a070e8a28244ff86771392255c45d82ed0e9228144fb89f109de11241bd85bd0b660e641c7841d044a0e7c0d381af079626443f1824303a61d643cf49ff8e861d1c503895711760bb47c88749140a27dc4f884ef08920dec3a28a090e7216f42d98bfb0d9e184c41e89f30eaa1f847b383cb13fe0e7c20e4f678e86255c45d89f713e2003c0098fa31105255e4fc87430e8e281c4fb89f109de0dec3a28a090e720e641c78fb31f763e1c05580bd01762724484833305ce1b3c4ab8837044a1d440d38f669f7727e43a18747140e1d14504867713923ee605e8f869f673e444fc87430e9228143a38a0706f61d1450485b90b660e6c1ca838f133618545fd8677139202f425b82ab0226173c7d6c1e9036d3e463a4874713ee3e124ffc03d0e861d245028747140e27dc4f884ef08921ce417686cf10721d4c4ab819b0ec224240248883048a025a4abc03d0e861d245028747140e27dc4f884ef0e8a282439c8fa912ae184c441804d13e527e64fb8f390e8a1d0c5048747140e27e433a8749140a27dc4f8837b0b7a16e42d9839513fe27cc20e803d1f5e2fec30a899b009a013c44189091f220bac17682e7132222ec4e480211f593ebe3a487471f0b17342fc49ff8c260e845d549f786f61d0c3a38a070e9228143a28a0913fe27cc30989f713f219d45fd8a03175617342fd869b0d22073413a86610cc62fac5cb848104c22c243d5829f0e962da43c681aa940717641db49f78e861d2450289ff13e611143a28a090c2615441bd8747140e1ce42d9839b071e3e141cf89f71106091432c881d0ea21fa41fc803d008624240b080bf0956272433b8bfa93ef1d0c3a48a050e8a28244ff89f30c26280c007837b0b7a0e6c1cc80a700da01bc4d789f70c9e2fe27d5c1af05553e16501800f1f2527fe501800f0b723cac3a18749140a1d1c5038f8513220bac501800f0e8a282439c85bd0b720e6c1ca89f90cea13ac2a686cf106e1d443fd89ff0c2a266c7d18883002222ec08980ab09160e7c1ea49ff8e8a1d0c5048747140e27e433a837b17f617344ff4f859f0a0dec7d58bfb0bde3ebc4ffc37b0e861d1c3a285b90b561a4432e866117fa2fac5e384d5098227fa7d7ca03001e16e47954fab9406003c3a18747140e1d1450485b90cea3cac4fc4f859406003c2de85b91f0a0f524abc7450e86282419b85550e9228142268245033a1d1c50387390736255a7c8c7450e86282419b85550e9228142268245033a1d1c5038739073619d427589578d9e20dc41c87510ea61e043b0880b0292024c2d1811502da016c7b789569f0b1d0c3a48a050e8a282430a899b1f66280c0078747140e1ce42dc85b307360e541c7839f075627e433a84eb0a9a1b3c41b87510ff6122c0558113117602bc7d7417581961d143a18a090e7216ac1cd83870aaa0cdc2d1814906fa05d408a818f12ad280e1bd87430e8e281c3a48a050e8a28242de85b90b660e6c1ca8fab0c2a184c4cd89f31f663e447c2841d007a01340278883121206741228555066e0f1c3af87510f0205240a580ab140613cc45d8f931f6f000c0874fb38e861d245028745141218544cd8747140e16e41ca82eb05da0b9c7db8991117627247d6cf7700163c3a7c8c7430e8e281c4fc84eb0e8a282433a8749140a3eac30989f30c2a266c1bd873907320e3c36788390ea61d847d68fa3152a220c2e682450d360f1c7c882249f5b1d0c3a38a0713f213ac3a28a090cea1ce436788390ea61d843a48a051f56184c4f9861513360dec2de85b31f5a0f1c1e9841c878f00f40268883033a0f1a7d5c37b0e861d1c5038749140a1d145048739151e0f4c7d68fb3103e1d4c41c8fb71f5627e433a84eb0d9d3eae3a18747140e0dec5478fb707a61d245028fad1f66207c3a98799178e)) (q (ReplayFast.packedGroup 6 0x7345398b6d05ce0ccc3a48a3902e6185439c85b90b662ecc2568a33035213ac2a6878d0f2a1b3c3a5874d106e20e43f787d30ea21d4c23683a5109a202c22487170a1a168a350c7470e8628ec3a28a3d00560e541c782a313aa19dc3a486010bf60f042e185c50b9e2ecc1d287cb0e961fbc35084b90f422fc4236850b07ce1bec5f1851118191a863a1802b072a0e3c15189d50e8e28ec3a28a3d0cee1d242fd85c50d7628d43508c0a8f4316f42dc85ab07aa0014001823f9da613720b9c02b10ee1d1c3a18a3b0e8a28f41ca838f02e608fc151887d17f508fe11f81cd040908fe43b802b16d21d0c3a38a3b0e8a28f43d08a330cea2fec3018a031f5e09d45d583c1047e0e923d0c87702e62e5c0158b690e861d1c51d8745147a11f43d08bab07520c2c3e582750cee09dc3a58bfb16121eac3f785cd0d26127432e865f17d62ff4600846908d61a9437182648f4321dc0b98b9700562da43a3874314761d1451e871113aa19dc13b8bfb09562c22388c395071e3cdc150437b87a60eca185c3a9047f3e640d542058b9a3e720efc7490e8e077c2fd4173840a08fc005800902e508fe43b8a8f00562da43a18399072a1e820b9c7490e8628e42de83990736029c44782450e72113432c88210eaa20343e1881f0ea620e443b8ae514e21d1c51d8745147a16ac1ca838f070e2ca47998193118625cc27982ed02e605c436785a30e220df2102c095007a00ac43b87430e8e1d142dc85ab07360e1c007800300021f6c5948ae503262fec4b985cd0cc60594349869116a20a4c7c388c3019a033c0ba8a3504ce135c237813c812b00ac43b87430e8a28f43a48a390e7216cc2d5839b07320e3c1c38225133e08fc30a833514e20814447837b089a248432c815f1036209408a875b0eae1eec3b287a5001e000c0008767012a2ca40c9825b063e25cc507817106151e9601588770e921d0c51c8745147a0e3c1cc8225133e1854102888f15762da41ca8a8f01062b9400487a183da2df40e789948ecf2e5c1ca8387000a000c5be82d516520ac61598174840b0e642de839b036702a40bfc001014905de3ac8766805700ac0bb85d1036d05de3a3817703661d2401585fa82ef3d84015c2b1007a069c3a187470e8a28f43a48a390e7200ac513844902ee267c0d885f882ef08fc30a8335040a196477b87a280571d0c0bb802b1296223a0bbc2b110ee1d0c3a38a3b0e8a28f43a48a390b7a16e41cd8399072a05dc33b867513aa28cc0d7899f0c2a2a3c02b80bf02262c2446180f300aa2ca400380a682ef0ac401e81a70e8e1d0c51d8745147a16e41cd83951296223c0bb892100ae155419b81af13aa0b9c0bf80ab015a24da0bfc1991e6105de2de83990736029c02d82b1007a069c43b87430e8a28f43a48a390e7216e42d98395071e01244cf823f0c2a0cd45388bfb151e08142ed87a10f4a06ec3ad8755053e1e2442981131612057438d88c301e604542c98b2902ee05fc4b9494b81020ac4107805492831ce4484c8370d9d0ac643b87470e8628ec3a28a3d0e9228e42d9839b071e0ac44ea8941129606bc484899f124218540b08bfb017e19d4519494b8ba23e724a0c743056227542e887470e9216cc1cd838f053e058449089090bf524de08988c292131d0c15889d510ee1d1451e8749147216f41cd8399035e07a44cf80a906f6223a441c5d10e921d1c0ec85fa85631d1c3a18a3b05ce1d1451e833304ea17443a48a390b7a0e6c1cc8395070e220c75f86930cba17ec0f481d901520b5c4478175033a091422686a3173e2e1c2f182b11dfd220e3a18745147a1d1c51d8677110522ee15a8174910717443a487470bf607645c185e3180521f633b89d490ef172c7bd4875874a21ce7cc81a88fc31d243a387450ba61a4c2e3863c8fb71d1c3a18a3b0e8a28f41ca838f0ce619dc33a89d514660aac05580bf017a248446181990aaa0cdc0a584f305da03f43cfc781109e1dd2385c9b700ca28c234dc7551041191e00480a68c87191c2e1864286f704fc0fe86150082016455d423986f608e234ac83d10461f82301c69b0b8a1a521bdc3c11f5d08e60658175019a01cc06880ab0b560e6c1c382390c060dec0c94603878202ac3a487470e8a1d0c1ca838f131626244bd867501622fec54a894b0b96180c0f482aa86f705d405587470e860e541c7837b054a00040048a8305722a641e3c6690d790dee0ba80ab01960334068807304720dec17087470e860f1c52e80b113d50f1e1e080cb01561d0c39c85b90b561c2c1e38659103e1d4c3ef883907961b34242869d09ba295a385c7490e8e2fec28cc5cb0bf10dee3a487470e8a1d0c5358a6914b619d40008a9480e71d243a185ab07360e1c224844b087a261c44b8a4f00e6064a11cc5b90b6612dc25882e10e921d0c2de85ab07360e641c3837b0472064c4c38243048a24dc439801d014d08e63a487430a32261c11c8245128201b443945198b7216cc25b839f0e921d1c3a183cb0fc21d5441e851914d208e412289c100e2226228cc5b90b561d243a187390d9e1b3434e83c709ba297a1e3c7450e8608e411f8243048a0f1c33b889b00e2270a1e3c743072a0e3c1e3807110fa21dc7d58874878f1d0c1ca838f135a26647d5898c86f70e7c2d5839b070e0f1c1bd8192878f1d243a18739130e) (ReplayFast.packedGroup 6 0x137426b84658cce11e221fc7430e8e1d2453487390b7a0e6c1cc80cb01fe039c07080a902ea262444c8355023605e6122865902f2206c42d8788825f1d1c3a1888f0e9229a43a58403073e153405587390b7a16ac4908465025e10fc2d1412f81561d2c1cf8403111e248423e85d5076a104c2d9839b071e165c097815f090d04be3a387430b7a16ac33c8a67025e26242bd850c825f16e41ca812f018624de01180dd1e1d19e63a387430b7a16ac2b7857314a2262403c8434890f153405587470e861ce42d985ab0cf2299c29d853f08c61b7424387191f2e1ff233cc47d01561d1c3a187390b560e6c1c38f3d0ae629844c4818f01c2030a286c43314a111962a680ab0e8e1d0c39c85b90b6616ac403880910161d6c3a887530f121e043fd884d0eee122c24387190cf2118c36e89eb0a72299c37185150a2211942868a25028e2d245308931025a135c05c8989019623540bc837301f124863a387430a9a1ce42dc85ab071e0dc419b832f066a24c451289a91e7e0454098812d14ce26242b989210b463cf4403880914c21d6c3a887890ff605e424380cb08c6135a490c7430e8e1d2453485bd0b5610fe21f844d14a222640378434911f0e7c2a680ab0e7219d4275848b0ff61ff43a88753106e214438d83770d9d1d2e23e887d0b961d2a43ec5d5076d191e2348ed504c105ce3a487450e8605cc3238a6a90e71d1c3a2866305261a4a3f0cf99074d1f6e2e386908f4b02a444b47678bb606e2347c7470e8a02ec05c8602848708143e9802b0e8e1d0c2dc85ab072a0e1c0028003048617142e987db05aa05d435e868f0f4a13743dd468f8ece1d243a387430d1e184c53447db8e8e1d143a185b90b560e541c3829304de180c16d849d09ae1aea347c003000a1d243a387430b7216ac1ca838705aa1d9c0ba86bd0c261e9426e87da8487000c002824300561d243a387450e8616e42d58395070e1a3c2e3865d0cc2198c31e84d505b61d9c0ba87a50f76184c53487db8d4a297a3ddc7470e8a1d0c53686a514c51a3e3a387450d2602fc34842438b9a090c7ce46478c2e26aa121c2430e921d1c0128f8484871a3c10287490e8e16f42dc86470bb6090a323c02b0c8e014c35087da8c8f1d1c3a485bd0b72191c3dd47db8e8a1d0c3a48a6b0b7a0e6c1cc838f0152089444d89ab008a185c55d468f840a16f42dc868f0186031c14f82930fb60f547d747db80560e641c7801b00a61a843b3822502e51a862e98f7a8d1f081401587470e8616e42d58399072a0e3c1c3849d0d1e1f8406087cb0fa6000c010801b09ae014c35085c50bb608940b986bb0ece0b6c13741738e921d0c0b946a18e921d1c3a2874307320e3c34981b90cc61a823e9c7490e8e16f42dc83d51f091f2e1cc8395071e0e1c002800b1e651a3e102868f0e971d2c22447bb87aa18023a5c7490e8e1d2c2fc47a5973e3b345c347a18e921d1c300474b8e921d1c385c0250bf51a863b3822502e7184c30c89a680571d243a381730b9a00ac10285fb0b7a16e47d7802507a911263a487470b7a16e4121c3d50bf108162558a028057090c0b98673012a00f401587470e8628ec3a48a390e7216f42d58399072a3e1c461819b09e61b3c41c87530ec20814323888f048a113404b8093001e016c0f681c508721c2a102c20502e5090e3a18747048628ea0b9c7430e8e28ec0b9824385d61a844ca41738e921d0c51c8745147a05cc30a899f012a090c024888f089a09140ce874b029a02ac224825b007a1d1c51d87390b560e6c1c387a1146613ac33a878d0d9e2d5c4ea8839107e02e43a9875711861d843bc80f90126032c0b2818f12e5090e01587430e9228e43a28a3d0e9602ac04a803d0e8e28ec39c85bd07360e6449080530332155419b814b0f02191c3a889950c021efc121801f014e01b403589b712e60d64175837c8e971d2c01587430e8a28f43a38a3b0b7216cc1ca838f05563e1c25889d5118628cc33b8ece8e97112412d802b0e861d1451e838f0e8e28ec39c85b307360e54337874b0b9e0edc24d8f870556230c4ea827109e60bb418f878d02ba02b4490474b8e861d24224825b012a1d1c51d85bd0b7216cc3d289950c020bac3a58a33096e1e84029801f07a91e8605587470e8628ec3a28a3d0e721e823d2c02b0e861d1451e844904b602543a38a3b0e7216e42d986a10e9628cc25b80ab0c8e014c3d0c0bb017e230c4ea84f30f19191e2de839b07320e5400e864703d91e3633b833304fe1d3636787b5109e20da3a5c02b0e861d1451e84630e8e28ec39c8395071e3e840558f870556230c05889d48d431d1c3a18a3b0b720e5417682e3118605d401080e31e1d11263a4874314721d1451e81730c2a00ac3a38a3b0e720e541c782a313aa19dc1738b6d173a09dc58686a1039a11242318fa11466126c5d988730751112635087470e8628ec3a28a3d00560e541c782a313aa19dc5b68b9d04ee2c3453982e70666025401e87390b7216cc2d58bf1089228d427386cf106e1d443c0884d0e9612b4519854d08ca052c38b8a3712421b740a6853c8e971d1c3a18399072a173c1d983d317a607b426084c318162cbc16986c088931a8401583950b7216ac1cc84b90892173c1d983d309ae002c0f644498e8e1d0c51d8745147a00ac1ca838f0546275433b8bf10d42))) (q (q (ReplayFast.packedGroup 6 0xbb4279819b007a1d1453587390b7216ac1cd8395070e20dc41f87510eae1e043bc847301f224bc0a6818f130e033c0668a5f02ea135c16a846304b63e843c6875994b602fc4f446798e921d0c2dc85ab072a0e1c26e82db07b3297c0688174825f0fd405587430e8e1d24534808f11a213cc0cd803d0e7216f42dc85b30b560e6c1c38193130e1d6433c87b9019e297c21a84d709ba293c333869d104204bc40d846f0936299420b802b07b210ec5ef8adf1e8a05cc031892f0092225a40dc08f0e8a1d0c3a48a6b0e8e29a452d80c30cea05345ab816515d904be05587430e8e1d24534808f11a20bb4279819b007a1d1453587390c2202e4097800f1036296a410c5bd0b66090c76185d30bb2105a3dcc0ab0e861d1c3a48a69011e234417684f3033600f43a28a6b0e7216cc2d58b2301f2207c3ba86730ea21e0442684730e2e24bc36e814d0a7e2c4428b8a648cf31d0c3a485ab07ea0e1c1cd8193130e02ac3a38a69011e234417684f303361d145358739104210143dc8a5f019e2b2c07c881f0eea1ddc33987510ea619e43e0892f029a013c0258b11134e225c0b5823d06f91ee63a187490b5602ac3a38a69011e234417684f30e7216e426b84dd08c61a743dc8673093a1b2c7cf8a5a8f7316f43dc8f711e0d206e07e83770eea19dc40d48218e861d242d583870736064c4c3808f11a2090c40f80cf14be16743dc83e2903f02ac3a187470e9229a404788d105da13cc0cd803d0e8a29ac59780f90cea19dc3ba8a5b103727a43a880bf0f0211cc49747b98e861d242d583870736064c4c3874514d61d1c53485b909ae11bc2998a5b0cea2d5c5768165165d1d663a187490b560e1c1cd8193130e1d14535874714d216f42dc85730af615e45328a4f14be135c21a846f0a660f7c52d82430cea2d5c0b68aec87eb02ac3a187470e9229a404788d105da13cc0cd803d0e8a29ac39c85bd0b7216ac1cd8399072a032c0058003000e03e43ba87770ea21d4c3c087e9101611cc497814d1ede261c0bc85a30ae615ec5328a4f086a0f7c1eb802b07ea0e7c1ea87a10e9707b42e885f882f31d0c3a485bd07320e6c05388970b7216ac220844b088e293c516802b086a10141ea408f807a1d143a1874914d61d1c53487390b7a0e6c1cc81791f0e10fc00180e301ca001c36480ab130e05d43608a5f014e24bc0cb82e306aa139c2bc86a5112e155419b8f011e8a023c54c470b8e8a1d0c3a48a6b0e8e29a433a867714b602f44f442bb90820aec3ac87b88d931d143a1874914d61d1c5348f8701761a3c52d86750d9105e61cc8395071e0e1c0bc8f328d931d0c3a3874914d2038c07281750d82297c3528c0a8d8f14f436e87168cf31ce42de85b30f022134239871b007a18fe308841c8a332f4c59787490e8616e42d58bf109ae11162618a5e86ef0bb436580fd107e0ca6408877881731d243a385bd0b7202e41ea8518817317543a487470bf2175409787470e8616e405c844514b902e609787490e861ce42de85b907360e641ca832910ee104c79580a914b6295c449819d089a091432c881d103e20843a887530eaa21343bb88390f8618fc4f283770cf202e417682e3119a05d40738f0e817302ac3a187390b7216ac366869d09ba032c07c80b9119919e63a187390b720e5427986c7119a3c3c05cc0b901c2039c492897b02ea0cdc1aa837c86ef1d0c39c863f13ca1b2438d8377066e1b3c49284f30cf11b263a187390b321554367892505da19e605c88cc8c7f19dc17387d30b321b3a239c33702950ca60978679065217542dc8473088b3cac7bd443b8e921d0c222843b149d11ce25c80ab0e921d143a187390b7a16cc2d5839b0732296c43e8403082602a4449819d089a091432c881d10421d443aa8781101a1c2c52c84770a7214ec30286fd022a04c44928555066e051a194c5d50e921d1c3a287430e7216e41ca85c70bf618f431f8ed91e563e8c52d8893033a11341228659103a207c41087510ea61d544268839101a11cc52b870b0e96296436e866d0dee3c9c50c89e5065219dc38a44738e861ce42dc85ab072a11cc26a869d0cd21adc793817513ca0b8c33b86c888e71d0c39c839508e619bc52c8f270a9227943e9c6771f611d2e3a187390b6616ac1ca84e70e16296429c866f1e4e279433b82e70d9d1c2e2a48f748cf304bc3a487470e8a1d0c39c85bd0b7216cc2d5839b0732090c2e987d30956100c2098a5b14ba1a44054865d0cbe198444984d50a72067422682450cb2295c52c88210a921d544068f7485632e745c18395070e0ac4597412f8e921d1c09785cb0e1617e2158c2d5056104be09785b90b7a0f543a487470a3116762de8f708a1b1ddc41d880a89c71d543b1443f8b7216ac1cd8395070e03747878001032505e63a3874900460084300412f8e9611f43a387430b7a0e6c1cc85d508260ed4447812f0336067446a8899005202a2097c7470e86223c23e85d5076a1d2c20985b9072a04bc2ca859d09c613b453088d5087e04540bc80231e1d121e3c4817a82f31d0c3a3874914d21ce42de839b0732032c07f80e701c202a40ba898911320d540bc443f8e86223c3a3812f09c6298427688d50b3a165423e85d50e96104c20185b30b560e6c1c7815f126210fc29d853f08e63c6a21fc7470e8616e42d58a67087e) (ReplayFast.packedGroup 6 0x22404284b6811308f41cf83ab0056111c3d340878e720e541c782ab010b19cc36740278e861d2401689e9106e1d1c53485b907360e641ca838f070e009c0878f33017a296c275808505d600844cb408587360e542dc810f0e161d0c3a3874914d200a639c86ce804f00943a187470e9216f41cd8399010a225c054802700521802042c7430e8e1d2453480e514be139c404878b0e8a29ac2aa8199004a1ce4042837305c605d47c380df01fe261c2bc85a302fa022c0438a76810b20dc3a187490e8e29a40728a5f09ce1ce47c3870b0d961a940718174805b1efc3c587750e8a1d0c3a48a6b066e0664012874714d21ce42de839b07320b9c11b88d106a6165427384ef14be28b404280e101ce261c0ba835506fa05f402d80a5112e00b4044408587320e541c7838700463cca016c7490e8616e41ca8375048202144cb817d005a261c0708f0e81131d0c3a4874714d20d4c2778a2d09ce297c2ca8775046e234417387bf0f161d1453583370332009439c8aa501c2039c4c3817506aa0df40be82410112265c0168a7686a71d0c3a3874914d20b9c3a28a6b0cee250219aca5f0d4a05d211bc2e7033213cc05680f882f71d1c3a182cd078d05e6411879a82e31d143a1874914d615542a6892f017e296a097c7470e863d32096c7470e8a12643308690811f20ec3bb40498f820df2012c7430e920094025800700da01bc527804916422cac2108b230c1e07dc02683e480931d0c3a48025011e2344025806b130e01bc527857b00da26fc1ac8009000e016c024874714d20bb4279819b007a1d1453587390b660e6c1ca838f070e19e4066869d02ea1b3416a8835106e1d6c3a887890f0205ec08a815d125e155408c8473144602b413389e880971d1c3a485bd07360e64053801f003a1802012c0490e861d2404788d10e8e16e42d98395071e012c0978171004a07a42fc85cd0b9e04b20b8c12f0e861d2444b808f11a205c4516801302f229ec54487490e8616f42d58439152610ac52741798e921d1c1cc839500121d2a0b8c12f00961d0c3a4889700921d1c534808f11a20bb4279819b0e8a29ac39c85b307360e541c7817100b6001c0048335149e110411b89bf00ee261c2bd817906ea08f44d38f7713d219dc05686cf125e20d40ae875b022a121a0bcc7430e8e1d24534808f11a20bb4279819b007a1ce41ca838701261d840bc875306aa0de211bc7430e8e1d24534808f11a20bb4279819b007a1ce41ca8387046e024c3b081790ea60d4c1bcc83902ea1b3434e82da866b05c4004805b025e1d0c3a4808f11a2225c025874714d20bb4279819b007a1d1453587390b7201e403d8987137e0d6411b8179012602442cb844701e600ac0be8f2b0f12296c3ad8675106a1b3a0bcc7430e8e1d2453482ed09e6066c3a28a6b0e720e543b087630ea61d5441c87c30d9e0df433b833513d23ddc4d341718b7216f41ea81791ee204bc3a18749112e1d1c534808f11a213cc0cd803d0e8a29ac39c8a4f02e226fc032823715d22b6c049842908421d8c56f8755080a203401585510b4505c61cc83871ea104be3a18749112e023c468819b007a265c0088241025e05c43a98761012e024402d817882e3090400887430e8e1d2453482ed09e6066c39c87770f3220e407d80cb03a21b340de869d0cf104be3a18749112e265c120808f11a2004402580490e8e29a417684f3033600f439c8001000600140b880970ec21d4c3bb8839025e03ea0b8c7430e92023c46887470b7a16e42d985ab072a0e3c22384410056293c21a84050bf617342e8812d855612dc4f480b114b5012e3a18749112e01243a38a69011e234417684f303361ce4025812d088e1104225802b149e28b41bc8997002203f453e8779000600140b843798b7a16e42d5802507aa1014219404b80921d0c3a3874914d2023c46882ed09e6066c39c8237048208f44df8997134e071402580fd14fa1de400181718eae2bcc41f812f8cf21a74366412d8e861d2444b80490e8e29a404788d105da13cc01e874514d616e42d98399072a1e340078013002228b44cb812d03da012c4d38055025e19cc33a8a5b075612da097c7450e861d245358335034e1d1c534808f11a20bb4279803d0e721b3c41b87510f460802025c00f072a0e643a187490022265c09681ed034e1d1c53482ed09e61d14535873900963ddc4f486770e9a0a02096c7490e8616ac1cd83870012002c0e28ac7032626fc030898680971d143a1874914d616cc1cd8395071e0cdc199832f125e27a4511815d1eee04b400481c5130e2b1c03089be80931d0c3a3874914d2023c46882ed09e600f43a28a6b071e02ac0258379066e0ccc19a892f13d2269c0a680bf1e7e01240158897088e1e340078013002228b44cb8f6d0bde1122025c0ab0e861d1c3a48a69011e234417684f3007a1d145358739073604bc2cd85550a9a15444978a5b0056053405f804f009627a44d388970cee08f41fa8f6f130e05c4367478d833603f404b877710761d820b8c19b107220fc3a987570ec21f043bc809306fa05c407c43f58e8a1d0c3a48a6b0e8e29a405f89e90cee23442dc80011e5628b47d78013152904be3a187470e9229a404788d105da13cc39c83f5025e00243c686cd0d9e1a743398679103d1e3605587430e8e1d24534808f11a2)) (q (ReplayFast.packedGroup 6 0xb4532811b0ae62aa402388d1019a05d404380ad13d206cc5ae860b0e021bec1338f5a83671d143a1874914d60e3c1c386dd0dc6288c0bfc267064d021e3a187470e9229a417684f30e8a29ac19b85550332009439c85bd07360e640a387810ea21dd440480fd0b46003c04687a4808f1d0c3a483870b56009c065839b031e261c2b9811b0e8a29ac19b85550332009439c85bd0b7216cc1ca838f021e02ac385814716ae1dfc3c382430eb61d5c40088550a361c6c36e86e30c22288c20e83270bb221ca016c02701961d143a1874914d60cdc2aa8199004a1ce42de85b90b660e6c1ca8047010e234408780ab0e16051c5ab878704861d5c42a871b005a18fa043c0470e861d241c385ab004e032c1cd818f130e1d14535874714d216e42d980cf019a297c0ba817f010e296c237853d09b2182c35b86fc810f0bb427983370aaa06643a387450e720e541c3847d0cea02bc5ab814715ea180c1498781010e0b620bfc0270e861d241c385ab01960e6c0c78987019a033c3a38a6909e6011c285874514d60cdc2aa8199060a183c06f8a5b0cea02bc5ab814715ea180c1498783167e1d4c76b87fd0911037e3a18749070e16ac01380cb0736063c4c3874514d61d1c53487390b7216cc27982ed019e033452f817508de136429e869d0d6e1b742e480df0ce619dc25689e90bba099c38840df866e155438b8fa70d95021e3a8869d106e1b2a023c7430e920e1c2d5802701960e6c0c78117130d00b619b85550e7216cc2d586730bb204b436340278e8a1d0c3a48a6b066e15540cc874714d21ce42dc85b3072a0e3c01387510f0221340168047010e18443e9871b0e3227a433986750556296c055870b028e234427982ed01f21ddc3a9880b01be269c315863902fe3b6425681b307be11bc5278a5f0aea168c220843d112e28b400f80b88367011c3a287430e9229ac19b80270ea221342aa8739010e184438c8395005a1d1c53487d313d20e3c38d8673055619d452d81990f0202ac0a3817f022a037c4d3862b073629941f4811b130e01e47b7417f822a1b7401287490e8616f42d985ab083214fc24d8bdd14c9037e3a287430e9229ac2aa8199004e1d443c08395005a1ce43a38a69109a021c30887d313d20e3c19b871b0ce60aac0558473004a16f41cd83990082037a043c047004e1d443c080250e921d0c2de85b3083a05fc5528003010a021c52d83ab145905fe0d987430e9200941c78399005a08944d385bd073601040ff889702fe2c4a0d9c7430e9200941c78399005a08944d385bd07362ca455d8041112e05fe00180a8808f00b401287490e860e641c7802b02fe08944d38173008e2aea0bfc02b005a009c3a8884d0f021d143a1874914d615540cc80250e8e29a439c85bd07360e641ca838f0c221a843e989e9055602ac239804301bf06cc44b402d805a175c7bd87490e861d14535874714d20cdc0138751109a155439c802d0c221c6c33a8a5b0bae037c01285bd1eb2181c76d402d81be00b401387510ff61d143a1874914d61554012874714d216f42dc85b307360e540bf841d073e0eac52d867509d6122c05580af1f6e23420bfc02d01be00ac012817d00062a920bec7490e86010c00f8896829717741db40df804e1d4442687450e861d2453583370aaa00943a38a690e7216f42d98a2d01be296c33a871b0c2203ec20e802b074205cc5d989af0c0503ee2ee83b481c3106c0b9802a81bf1d0c3a480df01561e8407089e9015a3e1c46840e1805a069c01387510f461d0c3a481af134e00043a287430e9229ac19b80250b7a0e6c1cc80a5112e010411e820081bf00b40d380270ea21ed43c087450e861d2453583370aaa0664012874714d216f41cd839908e6022c4f48081810202260bf889681031d243a18081008202244d3408b8cee0b9c1404089835e3ee4017402d804e1d443c087450e861d245358555033200943a38a690b7a0e6c1cc80a9112e0224339867713d2022c2398041134e06bc3d087430e92009c3a88085005a296a045c7490e86021452d85bd07320e6c01280a9112e1fa43c0874514d615542dc85b3072a02ac0458113096e23441cf83ab0056010c22380df07f102263a48743004e1d440428a5b109a1e043a28a6b066e155439c87170e361844044802d0115037e0b98a77035e00444cb408b8e861d241cd83950b7202ac08988d1015a27a42de8399004a02a444b8a2d0f42021c0d78041134d022636e87430e9216f41cc839b004a02a444b874514d60cdc2aa81990b6616ac23981470086045404a841d075628b404484ab093614f45f8851514c902263a187490b7a0e641cd80250152225c2dc8395022629f400988d0810b1d0c3a485bd07320e6c01280a9112e21343fd87810e8a29ac19b855503321d1c53487390b6619d4275871b0c220214239848b00860e7c20e8094810b1d243a185b907360e5405580af0109021e3a187490b7a0e641cd80250152225c3a28a6b066e15540cc85b9072a052c53b80ab0026021608988d0805b220c3a187490b7a0e641cd80250152225c7c983ab0056010c75b8aac804f1d143a1874914d60cdc0cc80250e8e29a439c85bd0b7216cc1cd83990eea20dc01689e9004e234427982ed01f603e400780ab015e02a452d88970022004c4cb8a2d010e069c0d789a70082) (ReplayFast.packedGroup 6 0x24bc0b085b9072a090c54a8029132e0044468802b8d923c3a014c38f004a16cc1cd87430e92009c4978161048600b455e85bd073202a444b8a9501062bb4014874514d6021c015402d871e00942d9839b0e861d24013892f02c21d14535874714d219d433b8758805716cc012838f07361d0c3a48027125e05841218abd00560e645fd822507e606c45d983b70936001c28c4029805600943a487450e86269c32181731db9009e01287450e861d24535874714d216f41cd8399072a0e3c1c38027019600a40548f33112e2344016802b008629dc079801300222a84516899704862af433b89e9008e190c0b98aba808f0e641c781af0bde3dec112402d8e861d1c3a48a6907320e1c1c78395004e032c0148f3311a20bb427985bd073600940548897005a1d1453583370aaa011c03986750cee296c4f480851eb228b43d0801314ee02e402080ab1f56269a039c5bd004a00b42d9841b0c221d0c3a3874914d20e641c3838f072a009c06580291e66234417684f30e8a29ac39c8fa8808f16f4012802d0b66106420d85d50c221d0c3a3874914d20e641c3838f072a009c06580291e66234417684f3073602a444b874514d60cdc2aa81990e7216e42d58673025a1c6c4268751101220dc365869d09b2297c26284c715722a3404685a2805300b401380cb0e8a1d0c3a48a6b066e1554012874714d21ce42de85b3072a0e1c007804714b6021404588d109e60bb405c80730ce600a404a8f59083628b430882390e3621343a888370d961a7400282da805306643a287430e9229ac2aa8337001e011c52d80850052052401285bd07360e64021808880e706643a287430e9229ac2aa8337001e011c52d80850052052404588d10e8e29a427982ed017202b44f480ab0b7216cc1ca838f096e0aac2ee8073005605f41d940738e8a1d0c3a48a6b0aaa0cdc007804714b6021404588d10e8e29a427982ed017202ac2dc85b3015a27a41ca838f096e0aac0cc8029029200942de839b07320eac04040298e861d24007804714b6022c468874514d6155419b80850e8e29a427982ed017202b44f480ab005a009c06580250e7216f42dc85b3072a0e3c3c087870ea21d5c3ee8855005219cc25884b7054a0e7c06f80950756106c516861104721c641338a230dc629942378a5f019e01cc1e540df8e8a1d0c3a48a6b0aaa0cdc007804714b6021404588d10e8e29a427982ed017202ac2dc85b3005219cc05689e9072a0e3c15584b70bba0e7c3c287550fd600b41f583b301be05f42de85ab07f210cc21d40df8e861d243a28a6b0aaa0cdc007804714b6021404588d10e8e29a427982ed017202ac2dc85b30ce612dc1ca80ad13d20e3c15585dd07d60ecc25882a5005a009438480df02fa2b0c306831f0a6a1c02014c7810ea220dc3a18749001e011c52d808b11a21d1c53484f305da00a206fcb4907e22aa205cc1990401022e042802d004e032c3a287430e9229ac19b8555033200943a38a690e7216f42dc85b307360e641ca838f021e1c2c05e80ab13d2051c3c187870ea61d5c3db885501161c6c0d38611044a0382042c02d004e032c01287490e8616f42dc85b30b560e6c1ca8387022a063c4c381190236288c532853f0a761be437b80df11a2043c385882109362af45d98be308320fbc0154047805a009c06587450e861d2453583370aaa1d1c53487390b7216cc2d5839b072a0e1c33a84eb010a04540c789870236299429f853b0dba118c38b88510ea61ff424480ab015e011a042c7430e8e1d2453484eb0e8a29ac33a802d004e032c19b85550332009439c85bd0b7216cc1cd8395046e234408780ab028e1e0c3c387530eae1ff442a848b0e360e7c20c802b04860fcc55e402d804e032c3a287430e9229ac19b85550e8e29a42dc839b072a00b408a8085001e02e452d823711a206cc087423789d6066417680af040303f43cf814683671d0c3a3874914d202e452d84eb0e8a29ac33a8085005a045419b8555033204fc39c80ab028e030c3c080210ea2265c41b82eb0d9d02e6042802d0e921d0c05c8a650a660454013874514d60cdc2aa8199004a1ce42de85b90b6606cc25784ad015619cc1218147083a1e1c308875710aa1c6a0d9c0cb0e921d0c2dc85ab07360e541c380010326135c4c38a5f019e2344087870b09561462042c7490e8600b401380b914ca14cc10087490e86021452d82370e921d0c016811503661d1c5348399070e0e3c1ca802701963ccc46882ed09e602e453285330a6e1d1453583370aaa066439c85b90b5603cc0a387810ea220dc36786cd0ce619dc34e89e90ce2136413483d8810b1d0c3a3874914d20e641c3838f072a009c0658f3311a20bb4279874514d61ce433a808505031d4448441b38e861d241cc8387071e0e5401380cb1e66234401680b914ca14cc2dc85ab09ae06cc52f80cf130d08de3a187490b7a0e641cd80250152225c2dc8a7700863cac04a42018e861d241cc8387071e0e540658f3311a216f41cd80250152225c2dc85ab145a004c54684d7088a2a2205cc50b017106ce2d580cb070e0e6c0c987490e8e1d0c2dc843f0012234426b86bb0cf102e60168027019604fc2d5839b070e3c1c09b80790325021e30880b8808f043c468402d87ae009c06580250e921d143a185ab07360e541c3818f130e)))) (q (q (q (ReplayFast.packedGroup 6 0x10cc2e38575057210a42f4837a825f16f42d583f50a1a002421c812f07ca002c1e3888308e61d243a387430b7216ac1cc8395071e0e1c26b86bb0d8217142fd81df0892070c202822503ed04be2bc83f50a1a0e841698883025e16cc2d585390b7a002421c84730bc20e3c1ca82a317322fb45f08ae918062dac288842304f227621d0c5b30b5614e42de83f50a1a002421c84730e921d1c3a185b9072a0e1c26b86bb0d8217142fd81c3087630245fb8b37098e130c1d0443b8b7216ac26b85bd087217845f08ae90876118221ec2ad04c90fd62f085e518090de62f08378878f1d243a385bd0b72172c20185f903be0f521bcc5b30b5614e42dc84d5180a1114574417582ea0de42f48b8886f30e1c1ca82d706f60de42108be5078e2e4a1bcc5b90b56135421e800707e90ae62d985ab0a7230245f68be10a220de415c459797b62f0c3a185b30b562efc29c843f0a222932286ceb70b2d11ce3a387430b7216ac28644298b7a16ac2198be71f0216ac2d9853b0b7213545f38bf708e610a45ae45978bc22e022bdc609042e07e2263c43f08422b7a1bdc5b30b561b7429c85b909aa131c5bb842108790de60038ae881c31d143a180e086ef0ddc1bd83788af3178460443798e8a1d0c1bc4575872a0e1c18f8273027a03a416d454d8a160f9a28cc7470e860e541c386bd0d7603b416a450d8cd23ae435e448b8e8a1d0c336848a89d7254c031888089cf14cc1f4447397b611cc60844c789ce2e1a21fc4c7087e2f2a273cb7309822dea263c42708562efa245c3210df9121e3848bd288e713045fb44458b5616f402d843918122f2c5f0844508c3108c21e4445979613045f6443f88462f8215ccbed180a2e042dc85ab072a0e1c16d84d905722caa21ec7450e86290c52286df147d10ee5f684c3165510a62898a3e85730ae426289fa88371cac37543f9839a18020bac387072a0b5c3a28c09170230145cc8bed056a13040ba89fd0dc21b7c76b43f587ea106c5eb43f587f20fd21d0c7490e860e844dc441b9786131459043f98982132459243f597e6130c59943d98dd63bd423643c78e5622ea1d0ca450c9a29021bdc6e50dc600921bcc377149a1b8452543778e8a1d0c5088a150dbe284a034c99d0dc22692032c06510e201a443c406580c6019449f4359936228ac3268a2886a7066405782e901f9012e07e83c900961dea1a5c6810d16172219ac25101490bae2c187368223008408842e788c2096405342b186961c92140c44f12d509a622b85590b81090e3a08656847f1d1417d86870db505860d0816084730cdc38c42378b9e0dea100c5d5076506ce27b858708a217020d8c27904fa35e20d7c661093a11e204ac2ed09e6168c28680f8804b025401287490e8e16f42dc8399072a000400483d50e961802070c6650df9025604a87430e8a0e6c1ca8025000e16e4000811111ae002407081af0bd22c5c0798a82835f2c840798a8881c32bdc2f48afe812b0e6c1ca8025000e16e400081110012173c3a487470b560e641c380ab035e025416d86690bf603840f684d7051e126c06240958e861d141cd8395004a001c2dc80010222235c3a38a09012a1d1c3a185b90b56135c26e866f0d7906be3a1874507360e5401280070b72000408888d700121d1c53685ab070e0b5450481af01a2298c11f84d6835f13cc176819b0e7203e458d8b170ef20ad4408883f0d9905f611881fa828f199c0704073880a014a025c7c90fc500963a287430b560e1c03980050b7a0e64025889b087208d401240738e861d142de83990736029c44d80730e921d1c2d583870c0210e47a880258e8a1d0c52980251386193c0d740738b3a1d0c3a2814711360e641c38a5300e605f40058235035f1d143a18a5313860194574417d8e8a1d0c5298073028e226c1cd85ab070e064c4c5806315d105ce412817190221d920a3c39b0b7a0e6476040738e8a1d0c01287470b7216ac1cc83870c9e270c11a87cb0392002c46b8a091e9e01ca096c245089a024a070c7470e861aea039c4dd00e5037e29983e6817312ac1da40958d8201ca045c65d011317342e440878bb63baa039c7450e861eec0398a62810b20443c340818cba1722039c0d11665011e33185c8805b17642e44029805224b448d812711ed00a6014896902362882015cefd0cb100a609081191309009e1848ed6804b1d0c3a3874914d20e3c01285b30736009c4978161015600b4015868f11a2066c014800f0e7213cc1bb869d0b7216ac1ca8387000a000c16d84dd066900ae014802d0b6600941c7839b0e861d24013892f02be16f42d58399070e00040028003014a2bb415885190326225c4c38063149e10d418f8533027900a60168025005200ac55e4029805200943a18749004e24bc1c785b3073605843a28a6b0e8e16f402386030956021c20e40478e921d0c1c780250b660e6c013892f02c202fc52d81710e8e29a434788d105da13cc014802d01561d1453587390b7a021c20e839f09160a043fd402b8e861d242de8399073600940548897005a2a540418aed0e861d242de8399073600940548897005a2a542d9838f004e24bc01588d10022265c0148161072a00241fa8007056207b414780c480571d0c3a48027125e16e41ca802a80531d0c3a485bd07320e6c01280a9112e00b42d9838f004e) (ReplayFast.packedGroup 6 0x2bc481480982362462403c3a9100b3e3c4174803835a1b26364846a9003101411b47fd83fa07da3fdc66f08f51fae2be835b1ed11fa623f865a8fcf23b406688a28fc7199478647df923e25c408c8a0c8fbb14d409b47d391b624ec09089388f97120c4f147c98c1a0c940fc47c78cde09c23e2c8470dd11f0e15982608f833e3c1d347838c1a1e0a3dfca1f023224aa3dec7e70f291eee7a3843e8f731ebc13047b7829a015a3dac1f907ce0c1428586e8804f145401347b39d9206b23d4c95f129a034445347a78dbe25a23d2c40507c91e8e20e83e68f43083c0db4419842e10623cfc7d10a221fd4235478b8cba1e2a3cdc3250af51e6675e83a68f1b12dc23b478b8ba61722233c47f08cd1e26304821703ed1e1e7d2843a82e70f1c0b9812c8f0b14442364783864a07ea3c0c3df0a711dfe18f81fa8ef7181c20583e48ef3130c35247778c0e0f920adc15b02be0d0c06247758aae14fa3b9c1fb07ca01f43b9424d849a0e523b9c36b03211dbe56a8ad70b811db62de8fa51ea91d962e885c88ec714d4399475d814e01523adc341048e0e723accab9156e0e723abcb4d16960e723aac47f0cfd094e12983948ea734441e28c208ea31c3c2a480ec8e9b0a44137429783ce0a5c3b3474b88fa142c235474988b60cd23a3c4850e8b0fb41d447438f2e098a175c7030dfa0da417546fb8e0a1bec19f838e85eb0bd41bc4739856e099239bc49708f11cd624c84768e6719ac23d409b81360142397c45907291c9e22983948e4b197c044472387a63ce2390c00b1b591c062f387208dff1c042e386fe8353073c0d447218bca177c713471f8ee2036a38dc7f508d91c662e78f39076613d42af85c08e2f13e41bc47158b9e1722389c27904c11c4622d80a68e170a6c0dd46f98dda172237bc4610f551b6e20883b68d9f0d9c0c946cd87da0e92365c3ed09020ea2364cedf0f291b1e1a4838e8d6f09dc34746a58902196a350c2790d1f0984340cecb035919e63e784870c4100b632f802c8cef1c1c329861a8ceb19b419182708cb711a477283a88cb3053409d4657829a031a025c4f1009506660cc8f44812b066c04a435389da0d4a088c2fd022108e639e82388cab0bdc78f464d8e7e1b3a321c73f0d9905260cc8148833b1cec3974091833a024231fc73d0e29025e0ce80968127067404945ef8e82196207ec19b01f903e60cd80f881ef066c07b45bd8e7a1c5a2dcc73d0e3516ce39e87128b571cf438c45a38e8219522cec7c90f51166e3de87b28b2f1ef43b945798f7a1dba2bac8050ed9146641187ea8a1b20ec3ef44c7909e200a245c8191059121e419881688e721143ae4461908620a2224c8130b45111640685a2887f202c2d1443b9012168a214c8070b450df63e2837c87eb1f0c1be42818b020a02175c74305d50ac63a282b0866b069419a412d833a04b21e3c7411f690e8627e8f2a87370bdc7bb439985ee3c9a054c1a50151028e0d280a2814f0694053415d83420572052c1a50149056e0d0815a82b306840ac415f8342057a0c9c19f0325063e0cf818e872b1d2432d41138346044a086c1a30219043e0d1810e871f1d1439343878e861cda1bcc7470db506360cf818c8323067c0c843778e861cd2173c7430e650ae63a2872483bf1d1439141c38e8a1c820bdc7450e3d05d60d282e6828f07441be87c1025f20ec3cc40ed86fa168c7a487c681c30df43e487c6804b1d143a1839b0b7a16ac1ca838f070e03b40978667028e134c012860d0916038437d808b0b923b4c19285310ba2063c21982a3001205d45908b8f17a62d145b18adb02ca09e421f894482eb17842de85ab01da00943a1812f0cce18343a286fb0a6210cc2458ed3001217242e585b30b9e105c1c7808b072a17441518b9917c22ba45b58bf9175e300c13c843f03bd0096076812f0cce1d243a285bd0b560e541c782b917962f6c0e1860f011617245e985d102ea2d8c01285e316e605ec5c782a3001209e421c8378838703b409787470e86199c35e874903860ddc15c812f038605ec5c7888316c62efc5ed80ed0cce1d142de85b3072a0e3c04585c917a60a8c2e585cf02ea09e45e3841717460fb44e941c383860ae63a3812f0e8603b433386bd0b7a16ac1c783870572183c286817b001210e4273832706f707240fd42b98e8e04bc3a180ed0cce1af43a4850d05720dde2e181c70bf50ae6097850d02f6220c0768667011617242e585cf0bc216cc2de8417071e0e54151874518122e645f08b6b17f22ebc601827907da1c244e941df87da273a0bac5cb0b9a121c5e340ed8e8e1d0c2dc85ab01da1834245812f0cca1aec35e84d705a61462097c3f5025d03b63a487450b7a16ac1ca838f01da2f2c5ed817508e62e3c0ef888316c60ae41bb84390c1e0f9404583c717a60a8c5e382790e1200941bcc9e70c96276a1bbc0ed05722b6c5e1817508e62e3c5ed8bcb0e921d1c3a285bd0b6616ac2198bbf0a72144421f859706ee291c5248a4b060a193477189bb17a607cc04542b98012077e07681c39796178c5b9417581da04be5e585df17ad03b63a387430b7216ac09785c701da05d4097860f06f105d62d5812f0e8e171c3a185b902ea03b635d86bd01da135a0bac0090b7216ac26a805b0b6604bc30785390b7a10cc0ba85ab0b6604bc30785390b7a)) (q (ReplayFast.packedGroup 6 0x2184066805f12e927d60cf81a113cb279413249d9956600c456c47e78fce281a43ac5e317911f9e33484630b7616b40d2819f0342068c2f48aab16de00c45688007026a135c58a8305098600fc76b47bd955e00c4569403f8fce00fc430461f8b7e16d438a85c90b961072118c2310c3e00dc019875990ea2a7230fc2310f7a1d644ec80310c3e00244fa8533140927d63de82310eb200c430f80090bd22de24ecca0f178121d600489d88c3f2b842998acc84631ef4118861f10ea14cc0028a1314062812275c4eb13e9280e30f82311426001401b85e915a121d60d081a500a207f41188ef3033e2b845b380371696228c5ca887513fa2796182813490eb06840d1827504ee030458346538e12121413e867e8c3f187c11887bd034a068403985bb0b5a16fc2da876f174e00dc2998b408c3f08c450985bb0f7a06940d080730b7e0f544f28ef314062b845b38be9151600dc1e28b4b0a6e014c0288bf507d607f41d288750f9e0734243861f0c42194c38485fd0b9a2fba501c231142616ec3de81a5034201cc2df83d513ca3bcc2988a03006e2b3c5718a7915e20f14029805107d607f41d288750f9e0734243861f0c42194c38485fd0b9a2baa501c5330a6216ec0d281a100e616fc1ea8b39169e2d6c501805300a20fac0fe83a510ea1f3c0e684870c3e188432987090bfa17345aa4a138f7a2b645e08037141f14cc5a142318f7a27ac1188a07141b17a42f08b7e94132e842f08bac940f2f242f18b70940b17a459d475987260e341cb83850eb214cc5534a03940614cc5e083c51515280e5a183c514fd27ee0d281a100a11ef63de81a5033e06844fd8add006200dc55a8b471de62d9409a88a3060a2e440d281a1034601440fe89fd04ea09dc0608b0293ff06940d0805293fb1a0413149fb8f7a00e457380391103178456c47bd834a06843de800900a6220401a89d89103002444049f984ee098a3dec0090f7a220401d8b3b0bd22d0a4fbc6d10d2527ce33385c88f7b00243de89d9006a22024ecc9d915551ef60d081a500a2085c00481a1033e04d400081a500a207f41f585ad0b7e16d428584171de60c940f781f10a7201fc20f89f317762d845b88a8703521ef41ee49f38bd217945c289f18cce1c524f5c1a5033e068403f83df00a527a65a185e516b1279e047804893cb069420588f693b7173436885fe8faf198c13747998f321f5a4ecc5e91565275611081ba93a70a3c7b049cf8a2a11b24e4c2a9061e0b62437c1350aba0582430c86f019a218226fc245089a090a26dc4df0b4e136a0c8c5910325062e0c58361032213442c2847a843f1454235421d8aba14f210dc21f04360aa210cc219043a0aa24e1c46913833b941d349bf8c163cb24dcc4c308d126de05a89b18af21f524d7c45f014d093622c824c8857083c0fc442783860e3c2d2855b070e1c12211c423084e10ac72744239cba108c72a49ad8ab60ae24d3c207134d26ae0fc81fb041a081c11782a8935307642e882fb0371269e10681d90ba207bc0e5835d03720bbc154492f8ba224ba4cfc20f133d26962e887e2933f07dc0fc88211289266e2c7813693331b54300499788fe22624cac20f042210724c8c60f131b0db41b181fa9317140c27f80fa9313183c1b2835d03f5261e37f87050cbe0e3a4bdc5dd0c1e24fc0dd81b703f20ce44a94973867e07e24b5c36905cd25a6307814b87ca17740a583e7076613f42c0855708a20e72484c57f1211251610787a1127625140dd495f8e1219fa3c3c7870b79252e0fc81f7036e06ec49f83391295251619c894492af0c9409d49538c1e23440fb894b86be251612482a89283159c0b0493f83760bdc0db493d83ca06e249dc20f0f420bdc0dd493989ea1372498c55f073924be0ec81b6925b08347798343037524961e283a4924316341c3401981e6006248fc5810b0e11ea48dc1fb067607da484c4f704d1240e30485c8862b0c540fc48f7842e015246dc2f11199235e0fd88cd03ed23562c5819291a3183c0fc48cd849e0cec15448c585e20aa245dc485074d22b60ec85fe9147067c0d0831f0269226644b83a89117067c0d0889915a600dc59e888b03de04d244bcee508d5222e0d281a100722e440188aaf00e600dc59e819f026e14cc02983df112e2e545c585bb0b5a06940cf85bf001600145c683d51632135c54283c5098624f444548998012225e5c685e916dd224e0d081a30185223e0d2819f0346231443080631159220e337847691032eec2f48b7490fb162c0c6487989ea21de2c3839c90e719b4138485b86c21614099818e909f0d1c0ae484d8152211612581f68edb182c1f345a18d660bd22cfc5990b3e168437083510ed9210e269866708ed20ee7a182028eef100c3bb4839869218ec15c48378a0e13ec36048358a0e043a419c625072920b6392838e905314c41f3482388260eca410c1f706be07e240fc5b10b5e169400484dd09ae199c40d88190aba158c23c481b8ab2157c23c481980ae014c12880a6902f16bc0ab84970eb7031c06182f91e1d0096012875a8e33009438c4269804a09a20d9c0250365204e0128f52902300947af4655804a19522e0c0251ec90e7601285c0855300941ce42a785520e24153420b841607da2a6c3eb0a99186e30e861b03fa0fac3da480d8f7e260a405c9e3116e) (ReplayFast.packedGroup 6 0x1c1c37f84f305da1cf42d68195070a038442086430d3a0e1a386c1a1033e01a42d6838517fe24741738029033e0684477857d0e7a06944348195142a249c122844d01c203b4420870d0c9928562df83970729247639e81a1034a21a40ca85bf0d3a190c42080e111fb08f412288fd04a6249a483c7070e62241c37f806903420694434819f11de284c54d8013002224742fb88fa942700040018af102ca2cd2483c5ad070a0e1c383819f034223bc398806903461aa435886af120e03bc0668b351303183438140698b5a0e1436e837700d1245e0d2819f10da09144b148af833e06844b2811b122d20260cf81a1101122860cf81a10346228408d88a6914b04b40a080f8904f24a408c89808f7704642aa89828e63067c0d081a3115e046445242438e7e0bb427987bb0c8501a62da838d0dba0ae40d2819f034216fc0148a0f12ce22145098243047a091403482531435090e0d089130b6a0e3436e82b9143e155419b819f12c215f41ad81a3117e0694442873b032a090c070885d0e62209c50d869f143a17c4505844b09e203b2413c19501c2209c0d284df1109090e0cf89610afa068c45f81a5110a1cec0ca82e905da264c50e85f3143611342fb824314162094278880e9427067c0d080290b6a0e3436e82b9141e259c2df8397072a192450d4a0f833e068437286e11019259e0cf81a10dbe20264048966940f0bbc16d4a05848e0892501c55d02b927d62ae884e861f0c3c13849ef8afe135a089c2f9017a140408949eb8c1e0f924f2c04f128102a612880a8894b1404256449f893e12941ce49d988060f9a4bac6650c0a1c123ccc799077d25b61f3844f07d1253e1fe80de91b7181432f871d0e05231618f828f04d609c42e385c50efe07e40dc824706ca083446248c189020e9c3e887f509b122a618f88d0911f139c299888b8b8e11ea43fc04f026921e6119822d055121ae13882ef04e5218620283e290bf085c3c4841300da0152405c2770ef306b4131876f83fa0c140fc47338c12175c4a546fb8c161bea335c35d0376236c3b344eb889e19ac40d866b0e6621e423c44d9890211aa26ac491099a11d21efc2c904e50f662358ef50dd10b5e3bb858107cd08c6307837f063a26444c3403f8462118c2da85ad007e14e429d819f03420c9409a403f807e0b5c16cc5e90bc200245bf403f8b7e16b421c803e85af281c16b800913b10b5e01f83df13fd019e0338031006e2a9a033ca9d00662b3201fc60f007d017e182826280bb11fc4e08466807f00fc3b7805f05ae16b411884630a1606940d083d900e601742e685b50e4a172429e866300ce0b642f38b1485b306940cf81a1098a11b43fc859b00a204d418287391115019e11881a5034201cc02e806705b20adc2f28b8c85b3179458f40678b6a16b411884630a7a06840cf850b00ce04d4182800915a62b242628ed685af17341c98385008e0b6202fc03f0462118c2dd85ad033e068c02f8231007e0f643b785cd08c616b42da84d50ef606940d0807308c616ec0cf838d0b6a068c29b813505720b5c33182670d32030425742d787260e1416b44d58e4a14f202ec4630b7616b41c9819f070a068c2758aef006e2d64451805d00be0b5e00582d680bf1354077405d806e2d6445185bb0b5a0e4c0d2819f070a068c26c82d91662019c02e877900be2184068885e80bb06940cf81a300ba034c4304779833e068c45480d112e9019e0d2819f00ce21fc02e894e80cf06940cf805f00ce21aa275cbb508c616ec2d68393033e16fc1c281a3000213541ea8bd5152e00240038779078a0b6c59889ef12da033446043d9911e08c423185bb0b5a0e4c0d2819f070a0f640188037157e2a9c4518aaf1016136416c8aa3098a0adc275480b8bce002c55543d98462067c0d0850b153a2bbc0198acd0a6e2bc409a830515ce1cac1ec84c115b11dbe01f876f101600244f285e513b1279655f803115de223e004880b90162f542f38b70901717a42f28b848ef313042618b308edf00fc2dd839306f20f941f5877b034a06840398ef30ede06940d08ef30ef601cc2dd83930b7e0e5c000800907aa07b435bc3950c0100fe1f283eb0462118c2dd85ad0726067c0d0838d0b6a068c285808b007e1c542e4861f095a17442e5876f13d627ec00481ef03fa001c5048135018614f4155887311161de435b476f8462118c2dd85b5095a0e4c0d0838d0346142c3b78bb115d600dc5aa88a30546032458587e7890222623b7c5b5071a0e3c11884630b7612b42d68393034216fc0d1850b132e1dbc5d48b5f006e2d0429b88a3176e2794151870904f203244058afa807f142c11883e507d619a40d281a10b6a16b423186650a7a00fc03989e50ef6223c3f349e59736265c5c5488f8b8a16ec1c981a5034216fc1cb800b00060f5477981ed072a17f23f3c4630b7616d40d281a100e612b41c681df0b5a0e4c0d184d71de60a8c06487e70ef22ec45db8b1d17522bec2618709090629523bcc997165a1de458547e7979e2f645d08bc516c211fc13c87bd8e123bb235bcb1f15fa2dc45b082b30d6d00fe33484630b7616b40cf81a10fce00243de89d90016135c44780311592130c23687f90b3627940d2819f0342068c01f488f93b22a7455184630b7616b40d2819f0346032c26184d708da223c3fc859b13ea))) (q (q (ReplayFast.packedGroup 6 0x19944904169833e068409c89e90026067c0d081390c1205a40fc821102ee2d1c1f389d90c72067c0d0813916822ce400986090b760e4c1c685b5072e0e143c585c916aa199c3348757095a2cf4151847f04f2277a0bbc19f034204e4009860916a616b41c2837702d2074c2df83d702ee10da0e9c19f034204e4009857b154e2d6c7838b4703a610845a141d3802606940d08891149a284449186e10082010c52589a10c7628ba0b4c19f034204e40b48acd033e068409c80130c122d4c0bbc17d0bc62cea0b4c19f034204e45ad85ad070a0ddc0bb80130af62a9c30481a5071a16d41cb805b046a1e2c0ef81690106001453f4177802618240fd4061834a067c4bb889100c226ea0b7c6691e4105b6303816b88160f9a0b4c1690dc61b7c4444169910e1b9444d41678b5a0e141bb41438b9a1b442fc412f8b9a1b442fd412d8c1a00b2009c1a1033e04e400980f996a617845a1409585da13cc7b9406986ee012602486e30dc22612024c7a712c1004e04a81a10092004c09381a5033e04844318a1511e2113412287410346227403485bb07260e342df85b501f20e3c47a8549065e04b401486ff06a22ffc60386130c96239c474812f09da13a427884f311d623b447288f307560de42f586ab07c2105a097c19f0346068444e85bb032a10a4076885905c20bb40ce88e111e61a7417a412d8b6a0e341c7892881f302540d080490026049c0d2819f0242218c50a88f1089a09143a081a3113a01a40ca867301f223d42a4832f0b7a215440784ed09d213cc47588ed11e61a2435788df00520b942cf40f98b6a0e3415c8095034201240098127033e048450a88f101f218344c340f98342067c2da838d0572197c0d28863089a068c44e85ad032a0e141c386ef0d3a17241a5868311d623cc2a28242812b012400981270342067c09081a3113a16b41c685b5070a15b42b8856f11da00a4474838706ee1ae435a809511c2182c2e48703071e1a2c34688eb11be032413680b104ba2be204ac5ad0b7e10ca009c049033e0684009811f11c5004e02488a1034a067c0ca81a1071a16d40d1811b0ae6219c07c80290e76285448a844d00260ae41c789870ce6182c04a88af0d0a1a1c48789010192151427680b108762c0c79d8513091102560d08049023628542b9819f01f200a439d85b5071a004c1c786730572261c30588a105da13cc2e186c5034a06844338915089a06542df85b50bf2193441f880f0a8e15144868ebb121d004e0d281a10092046c4338a15122a1134122819f01f200a439d80950ae62284034819510121bfc2a48bff002622bc17684f301da203c387883f0c99004e0d281a110ce284c54d80130022242c2fb88f881f30684024811b0b7e0e5c07c8395122903e604a8049023616b40d08385070e0ddc34e812d115e04bc2a489190dde03e2097c049114206940d0811b10ce11342b98195048504b62d68385070e06940d0811b10ce113412287410ae622840cf8195071a16d40d186b10d5e24140778911019a0b8459384e90da20e3c5968751101103e60d0838d0b6a15242a28919121e0d2c1c740958342067c1ad8981005101261a785bf072e01241ca8a1a8093068c1a788bf0092287427982ed025e068448981a5110a067c4b08195071a16d404a87bf05720e3c32f812d01f20cc44e5868d1e1904b60cf896103420d6c386802881f3059c226824501da0df40a1814502e20ca4096816501f1059e1228166812b091427982ed066e02540b3c16f02da05a41be81710652229204ac3370aaa113412284f305da03b4224816b02ce05dc096814101290126097834f034622fc0d08913034a22140cf896100d216ec1c98195071a16d4396804905d20b84172899313da272c2f986b1143600a4226857d03a60e3c1bc85f70f7e1a74505855509e21faa0e9c1a3117e0684489819f12c2065433986890d0e285c3df854f09da1e1a097c34f033e258403481a1071a16d439d873d14ea00a43df86ef105901261a783550e5a28640d188bf0342244c0d28885033e25840348195071a16d41cb837d1eaa01240b88329120e3e940978a0b1446264c0088353142e28841c787bf0be2155411c81d31436069c2268615012e267401e822494470d3c1aa872d1432288a1aac19f12c206841ad835500521ac44f6472d83420d3c489819f12c20e342da8331066e272c39687be9447068c45f81a112260694442819506fa241c2fb8a0a920f0ca40b884f1120d288633986850f7e15542de4a19834a22141208245132617cc50d491d833e0ba42fb893490bb16ec1c9819f10ba215c0ce869d06f219cc342891c8d5f16b41c286af070d279e0cf81a1069a0d444aa88fd8d6200a2420c2e9048200441be884102e223f2396c687071d137e0cf81a102321ac401481a510e2113419685bb032a08fc17a87bb13061bfc3398c0f0b7a214c42a869b101e1cb426f46b18b5a0e14358838693032604494c5ad070a24a24c0c38d0b6a0ae4386838e92530e1c1bb8665130124762de8982920f004c22580fd11fb050404b434f823a0d3a434c4c308d92106008824113ce03f21a7c1a1069e2104495469f8d3e0672420c5b5071a0ae41c7865f0e1a1834382470d8b5a0e14377808b070d0d3e0cf81a111de0d3c0d288690e6216fc197890712520bb4279870d11fa) (ReplayFast.packedGroup 6 0x239c31988f0811b067c0d0808e8093004409c8069008204840cf81a30342049c44e82ed034a218c39f8013032a02343e98049011f15242a388f50c76239a024c1390342067c0348041024e0654008873f0242069443181a3113a0bb404687d3005600a400985ad070a012447a86290c6e1be41bb408d865608f40704049802204e403480410242067c0d181a1024e227417684f3034a218c39f80130c22065419785ab01c22154122823d101e23c43e984470c66239a015c011027201a40208121033e068c0d08127113a0bb427981a510c61cfc0098611032a1b942b88351005623d42a4832f0b56215442b880f01c2111c226823d11ce23c431987d2805701041a88069002204e4090819f03460684093889d05da0694431873f002618440ca80490a8e239c317863b11e21f4c195802a8093004c09c806900820484093804306a215c43728011033e068c0d0889d09e61cfc0ca842910b21a7a021c1a1034a067c4318447089a239c31788f0808301a409c811f027202bc034401180d204e40098611034a067c0ca81a10346024c08d854b024221b44538965002217dc2f98959028a258c48b84f10e820f1c4128907101e0b842b888fd04d9004603481390126046c0cf812112ca068c45381a510da152c0098611072606540d0838512660ba41208011008219cc46d8167011a00a4404873b12ce0cdc2dc8a9b10a2215c0478f2f01c20d4c1ab895d04da1a244a180ad04fe03dc12d80cb000a0b52020c13900d2024c09081a3033e046c45381a510da00441208965002618442dd839303420de40a2816b012e00f402080430fa6256c31d862b0c3e202435486ad0d56199402487a901de2cd20b5c19f034a21b42dd81450346229c008824105d216d43b08171011e143441283530bde25744b185f112b213c41e5875f01f90516226844b12c617c44ac41198b5a16fc21c40ed837a067c0d08397070a016c114823511b9024e09c8069012602be0cf81a1024a238a049c069025204e2034c1a100d2244c09c819f024623ba034c139002618440d2819f015e1cc408c887101da05140348373060e279c17a84f301260cc43dd823910a2214c04784e302d603f40a08037012105ae09c80af0232067c0d288710e6203b40a2806906e6004c308830701261eec198823910aa241c4b788530d36004449a85f5078e0d3a049c139015e1cc408c80ed028a01a44f382f509e6067c0d0835100520694438832d002618442d681950b7e05ac1a7844d033a1f4c31d89710086154c11f882502e21fb4407809307ee109402d83d7086e25da11fc1a5033e21c422685ee833b113402082031e8620742f7416b8b5a0e1431683770fc60e1a0a2c1a5033e04e4057811910e2004c0d087410e7a0d3c4c1862f0c6225c402c804314dd03b60d2819f027202bc08c8871002616b40d08385047a09143e9834f0c4a18c40768377070e045e332870281db06940cf8139015e04644388245069e004c0d0823d0fa618cc4b880430c620cc437f80490af62b02034c19f027202bc08c832d0e6206540d0838d0b6a01a42ca859909d213b427984f112fa25e417a896f0d5e247401480e110ba1b74507868503bd01a60cf8139015e046439880130c22068403482e105da0b944aa82f512921ac401480ed06621eec37f8a0f047221544258859022e15dc4be86b305ce137c1a74117834a067c09c80af023221c40ca880f089a06741a7869d05cd03b600985bb071a16d411f868712ea077a034c1a5033e04e4057811910e20cb439880130c2206540d083f51eaa0df434d8907028a2104034811701da1eec2a987df0c5e00ac1a74117827202bc08c819f126a25bc0098611022e168c2fa834e822f016c0cf8139015e04642d685bf085a10e44bb4069832a02bc1968f55028a038442b83f509c606940cf8139023221c400986110b5a06841c281170126164c02080430fa61f7c31d83310b561b740344145834a067c09c80af023221c419680130c220684223844d0fbe0d3c31987d3008220ea08bc3f501da138c0a280928163199479140af8272067c08b896080570914226802a811b067c0d081390026236c1f080b10236059c01485710e760694436854b114219cc0ca81a30d0a1a1c064895d128613b405782e5011902c609c83e11142004c46d86730c2206940cf81950342068c43388e302ce15cc014873b06aa1a1434380c9121e24042a284ed05ca02c4046cb0f0a2e145458184890c0e05ac3ff8f3b153e3e5421d808d01f90d560cf81a111c60d6c2b981a510ce22840d1880912ce15242d9884b10a6216434d819d0d3a0f1c48a85f30be20d5447c43e18026236c33981390c2206940cf81a1034604840938863113a059c01486e50ae20d441f088f5065e18fc425885310b21a6c0ce869d078e23c42f985f106aa23621f0c19f0346068444e86850d0e032447588df01622c3a1a7c19f0342249c08c897e85cf067c0d081390b5a0e1417380290e6206940d185f30be200bc1f0834f0022005c44643e1833e068447d811912690d560178011069f2a6c54b872b15210bd609c82f514390cc609c819f0342203217ac19f0342209a136c139033e06844f6894d023624120b4c2790fee11a209cc19f034204e40b4826d02d23c8c009426d8cca27a20e9c6050c6a1be20bbc7030dfe)) (q (ReplayFast.packedGroup 6 0x19f415686c507ee171435f86bd09ea152a2a4c35b19ae0cbe27683a8812b17942e58657032e1e543d8882f0a9209e476381ab035a19f43aa8261065e08ec362873f055a0d3404a88b30a9e0fde6a683f70319153e2e286bf0d7a13ec2a5c58909ad152668a803b19d10b2e279826f1a9a34ec165874519ca13b63e887f51371051e2a085c50b96051c6978d2b0486344c27983c39a620ee62ef8d2c848709e412183a90faa1d3c2cd81ad1d8e0b7e0fe830511a1090e2e183eb07ce142c2358eed0fde18643d9418d84f211a40b487ef1d923af40d686190751051e00585450bca1784005839f0b8a170c0a38447095a13d428084ff031a346c13c81970f2a1ec441781ab035a0984131867d0eaa08ec156834d065e1cfc35f809507ee22d20cbcf8f1dbe13b20c6c5c509e6354a0a3c5e50bc2002c0a384c319c1051e0058657037a170c23487ef0ff23b2475e859b07520e9c1f583c507ce0f942c0818d0772090c13c816904c2098c0d581ad128e1cf41a6832f05be08ec0cb81468773171427980051859090e1cf80050ea503d62448541073e0df407a85cb0486331c6628ccb0e8a1f443fa89b9001632f2121c5cb048634e46978d4b07da1a9426183758016338a121c00b04fa172c2e282431a4e34ac66c83ed0d960dd435287d50f56143c2bc84f3016a344c0688260848709f4278874f1efe07f412183c30a1d090e2788579016e04fc05a85e50d4a11a41f585530fde016475e8461074e19f41dc84430486275c2b58455086903d62448541001603d46628cbd098611a43f78ebd074e0f140028c1c81eb0e7c1be80f51a5e151667184c308d21fbc75e83a7078a001461540f58b96171413e80f50972143c28c83c319b213cc68983750f56098415680d10d7e048445943759d7a0dd41d442e98b860fa44b68f4105d1146669584c319bd143e1fb8cd9098a34c21fbc5e5098633921e1c4b904fa171427884c3077615e42cd88c1016e143c08f8cd7078e334a07ac27d0b960f5c2e186a508d227741f587ef09b60f9c3b48ebd08c20dd434e89ef016e02d41d3867d1a56337c270855301ea0f0c32183f70a3220f22a1c4470959150667c84eb99fa13ac3e887f508d2002c2618cd48a1f171413d89dd04c20eec15689cd0bd61afa279c2cd04dd13c63fc87d509db11a41dd83a689d70e9c1e28005183d13a6681847f19f9137e22a8054896b354423f8d4085db17142e182ed0a620fa44b68f4089670c842bd4489889211362f4844b8bc634b2224cd0b0bc23412223c5570abe0f9a1eec3ed07b9032623e8aeb090a0322222c47d0b8a34bc23f84851a52331423b80c508f213ec072852709b9110607880c4885b15fc26e4429899a11da212c47d0b8a355c6a2848519a211dc06284790afe13ec07284dc88430c843e343f58a62065427583e887c33e3c1d443db87b611aa1e5c2790f850f1e18f827086fb12d42d784b286eb09f476484611efe18643aa43738a263b821b8c51500b90d6e68a83ed1a310d5e66d83ed19bd0d562e18d3306a634aa064c1a30342032456243538e1219fc417882b10623e3c24388470e9e0ea430d861703590d460fc834f90420c9a174c16d05d10d2e36a86bc85d317142e182e907cd025e1098096866310241ce432d8a7a0042195c279062b0c2428a8ee0860f1c243e287ce85eb33242428d4280570e2c19d833d0b860f9c1f2802b00b10bb6298819502da0ba620486fa85cf11fc2408cce8337183c3da409583360252172c35d1391012e0cd804a8487066c12142e18bb619aa16bc35f12890ac63078772811f113c047427f8cc21cd2136c40305ad0916054884c847f002c40f423d8c0e276205cc5d9017108e610887328407181c4a741d3848e20ca0cec5d111590656305882883230c7c09e4111834604420b8c60f07cd00a61b1802882d70d1c4f241678bae27520a2c36f032104e627c85a0824f17544114121860220d208dc5651071045e30781fa81ef15a415840e18cc61d32057c66f03860c341a28270815b0d242b082b8812f183418a409386720aaa047c5b10b6e11441d983b10bb212c2046c30d10f101a62a185a50a81012633482cf04dd011633186968087156c0ef4041867e1bc40ef402b88aa0294140805680531bd4009c58306ed00462d6819f03420e140098139005600a40088377070e181408b4011833e068409c802b005201a402081270242004c02180110a1e069443181670c0a1bb40e985c911ce18dc3e98059008a234455a40438dba059a008c19f034204e40158029002201a402081210346049c44e84f3034a218c39f80130c2216b40ca838500920dc4049804311ea16ac42a880f088e113422088e711e223a4311817706ed010e00980110e7e04e403480410242049c0cf81a303422274279804906e200ac0148093011e16741ba81a510c618440ca8043088a1a6c04688e7012e1f4c31883c711e1025e0228202811b18440cf81a10c5e02344784093833e06841c685b50a92151c2a288f511ce23ac31381d30696077a046c1a1034a067c1e388628093067c0d08139005600a40088069008204840d18127113a13cc39f80130b5a0e14024808d0fa60cac04785490a8e23d447381d306ed023e42b8611033e06540d084490b56010c47a408d834206940cf8863032a02342248447089a) (ReplayFast.packedGroup 6 0x1427482e9031a142c69f8519184e0f1402e44e9864213a47814425812e10921b8c4eb06e2002c1a9856b031b178468d8d4119c2130c0c6454b86820ce4468435384ea17142e1828506a62b8c26481fb09d3072413943538b8617841a98d5489930c5c2b943718b8a0a9c005839f06fa13240e182ab05f20af41398005063e138c6138d3f1a9e146467783c506e1138e2f08c29199a355467080f30e12232a264c30d06822342222c9b9078a2702212c2a705560c8415e827286af00ec67542f588b6105a173c7090dd1090e0d68621090e1e42120c1fd11a1088e18f81f881e334bc69582431a25033676a846881930a141908f0311a209cc04ac365004901662f48d30802b122400a85cb019211f42e280590cae033423b8479018a025427d857f01e212e42e285c3048214fc005800509ba3c3c27986d505861af437a81f903fa0b9c2d1822304f206b43c787930ee21ebc1ab82f51d8d0d5e675833f8bc233c217ac03b0246035c66d42e799f600ec673424189f60e74005824109b904760aa821300a10336274847d00b2195c06682f508fe33b401d8d34819b11f406282e50016001417380cd02e611fc13c811d19ba0cfc26d8d45056e13244e3433f8a9e1b4c36a8f0e85cf0b942e284f305cd0bd669c803b19e50b9e19f85e508fe355a172cd2f08fe34a2066cd1708fe347202cc2e705ea0b941cf80c908fa171423b847900b2033418185e5069734bc2428cc48607355c2428cd0838b16dc09cc41710310336172847d0b8a11dc0e3835708fa17141728477005611e417284d3099603242e285c3019a0014086811d027207e40fb8821062600a4115834b055104e608e85c303fa084c10489fd060a07ec0e2822f05521b54181411d8b860ab40e487fd0d1d033617284d30afe0e7c2e1844510fa14fc04b815d084a07f44fe8123023a237a02cc5c50f8e002c13782bd09e6033409c85af0b6e13dc02c42cb82620b2a222ccbf090a33ca216c36d0d7910960fc84250596105c02b442583f20b2c1fcc05708b601421f0c35d05510cc61ff833086eb35442428ccc85cf0b9423e85c508f2147429984770afe0b9c064833f06b7170c265839d07fe0f9422a8053109e01521abcd1d090a330a19fc4250bca111217acd03090a3302172c2e705e90b2e19e815c855f1bcc19f81de84b30fa44b68876848313ec2e183ff07ca001408881b308a62664787423f8b4a169c25b4059882e08fc1c581db0c02094c12c80590262057211fc35d05520b941888598838f001411f419586d6064a066c5c5001613cc2168594812b125c0ab80c68123092c053402b86ea333c13b8d1c802b172c1118489012a15042e18577000a00542a985b904f200ac2dd80910e8900ae2bb85b904f2154c0ca87d109160bb433f8709019900560158095091215041f085770a96170c2d1801501231f543a7859b035a07f416581f8802b15dc0e3854b0b461a7400585c50b860d6c33e86c50d7e1af426784cb002a072c0fd81dd02220d8c06081a111ad00561d384ef0d8a0f0400583a906ae0fac00281c506da08ac2d5837707f2180404b82af02ea0aa43218053060620f405d84e3131e21ec00a82410121152e13c85a287f30ea41d383eb07821804347817503fa01521f0c541000a15dc0e385a304f217142e181950faa1f443a7848b035a19f40fe86c510421afc35e84cf05da0dda0cac3a9074e0fac0ca83550bc20f1461441c7800a002c2e182d1058607240fb891b03f6082479985c1018103366ad85e51a6500ae11185cb0056122404a8541001600142bb8375019a152c2a985b906b619fc33e81c70d4634ec6168ce50e8a03cc4db41c784c21a3c3d8861907c103361cf857706ea00142e281c70b460d6c33e86c50d7e033411f83eb082e0c2c22b845907f10d6e2e188310e9e166c3bc40cd800a002c2e286bf019a132c08640cd800a002c1cf85c50d7e1af4265823f028a12dc4e888b3128e27140668356838f15dc1ba8005055a071c1ad867d0d8a168c130868f0f6207f47c783a9074e0fac1e0805502ea18022ddcd270bca34ea2dccd130bca347a2d9c1ab0f721e4a2d5c88115cd168e68985a18bc2346a1adc82f10623e3c2cd835a8b3f156c0bd435b875209841ad459d8bda1af22ccc53f0b4e15fc3c645958ff611e427a84b70b4a13722bec5a90a7d15ce1868572805700ac111cd2f02e717846a8402b891202542a0839f0b8615f4308840b0ef605b406f851d00560dd40b98005103205741c582230eb905ce2db845508a612dc4f0817310f5164e2c088f708aa10e2015c5c30b8a1f1c13782bd09e600ac16385490ae70aa411585728afb1504002857706ea0bb41aa85e1199a35246aa8c290ca60f143e0882e8aef17142e187c704de0af427982c7039215242b9c30d03ee0824154457185da0d542b7c5e10bca354a2b5c5e11a91154e69585e51a99152e66285e519a1152657785e515b1150667c850f8bc234021fbc7290d790dd613c827d1985025604a8d29028f17846a040f58dee19fa04ac4890a8203d40a385c50b9602546978d271a561d143ea87d10b361fd4005846b08d2142c289850f19d613cc0a6813b1a260b2e1828ec6812b172c04a8d391a961d143e887f513720dd204ac5c50b961794165800b0bca172c04a854904f2065c3d8882f04c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9e40198c7084af095c2f186b91c6a0c5413a81bb0066083c64746b98bc6183c019877884af178c12b8e351bce1454184831506560f6413a8e310e0e1ab632e89f684af178c08a84630a82270c32d83c107d61ee43da86d102861ae404585ff04ae1c342d885a90d591ed62f187b48f73181c3c587b59c520cac71647b38982270a3d4c60d0c6d1e9e2f18e968f1f1c1c0fe86448c53182c31445a38c16168a3aec75d1bfd1e362f08e2e8e73178475241e589860adc2b38129024a079439c45678986159c23645538aa61fc23c3c5e50bd21c94723477996e2267c64647739c4e177c71547618bce3a223afc4f50d7d1d36288874c8ebb177c6fd475788b21d423a9c5ff0ea3095c1ca474d912e1d123a0c5e11c891cfe2f18e9c8e7700dc39ac0091a651bbe303808a80831bbc2bd816d0ab60102377c60f042e1bba399c5e11c811cc632e86d10d211cb623f871f9d32178c71440f181e205b2380c7010e1e38aa388c5df1cb11c3e2f185e71d351c3630383948df719a478546f99d0a178c71046f79a621bd62f08d528de7145474542158c12085418981f88de3095405346ef88161912323c2b7098a191a06cc0f301b11bb6304878a8dcb09e416f432b88fe0caa371c27709020c52196c3850b6a0e34193832c8dc309ec18a46df8bc63a8a365c27d0f791a0e2c483768c9b19343418de085bf1d3c2cd81ad05be098a1e5c59b0795164e13a85928d731b440a185ff04ae1c9a35acb85133e325a359cad1133e31921fbc6d1055a0fda358c20d0e151abe540899f182d1ab629e83e2819b131406687388d570c9c00846a98cba1a5a352c033006e31ba34bc6d10d2d1a7e0a988188d3b083c043469b841e06ea34ac65d0da21aea346c60d03f51a2e36881bb0d2e02b43494687855221e418d81f48d0b0cc41ce852307c51a0e2f38dbe8cd709ec4af464d8bc6177c6e0463f86d20b5231cc565083918de4cf820f13f518d620f83eb13d518ce13d8dfc8c630ce4152440f8c861a541e44353881e0d4a317c53702d918b600a8c7087b73e3c76f83db075118ae09f80b68c5314dc1f34625806631a2311c5e3194d18862f18e548c3f00dc689461b8bc637ea30cc5df1bfd15361d4854d08d5185e241846a8c2b130c3f446138b9a3a9a2fac5a7032517ce0f2826487470fcc1d18ed08be3178465745ef8bc23a9a2f6c03718fd17ae2f08cb08b8311fc4dc45bd8ed21eaa1a3c34703f116ee76582628b73120c4dc44f1890213c22d5c5e11cc1168e29b83e88b3317a46f5459584ee06aa2c9c7070485079638f87ac836b079414a81b48aef1c243aa4573890a35d22b8c5e90bc238722b3c7f11dae154e3b881238246036a2a2c38b038d0f4625083d08a8337ec2f18de48a331784758450f8bca3492276c59b109113ae38489e287a30f441d844e9878a22ea271c3c508fe12d2264c3c5090212d627683a6884b0c840fc44158b4a16c421943f984fa121405a83a393620ea21bdc5e11ced0dd623f84811b11047e08f80b686e70fa41f2850b07d622621b8c4f5095d0d6e2d285af09ad0d5e02880550ace05721aac20903f10d4e20a839c8697053406143418b62157c40c43038b8a170c18b827306ca07ea174cd0d08fe34220e3c0510e22015a02ec2a30686030a00ac0150912172c02e40f18816164c3bd40af85f213ec787405d80ba02bc23e85c3038e2b641a580f1000a0d4c693824105460be4061814d06ad071e02e81c7015d03c600282410016171423b84790afe170c299853101e20a8c1c082f905f60bbc1bb832701861af446884dd009e16dc21c83e4838f0e7c2e2847d08ee170c2f085e505d20dd400281c704820d041a982a305f234dc061814d007633c2174c5c508fa11dc23c857f0a62152c17480f105460e0417d82ef06ee1af46a940f1912603c2174c5c508fa11e428e853308ee15fc18185ab06b502be2e582750b8602bc1748cf91a5e349c69587450faa1f443a7859b091606b433f81fd0e1234cc0fc830506423b1c2d142e98bc2354417485e1015e0e7c02e800b000a205c1208d0106820d54151838105f60bbc2f285e104ea171469b8d491aa630a41f686bf0d7a0f141d184cf03fa00ec1bb87c919e10d562e18353850a13241bd8f88868316fc0d0813885db0ce47c442e98b8a109405785e105d23402120c34306820fe412042e99a6e35246aa8ccd0e8a0b964028652815f017413a85c30a8202bc6978ad907ea0d52057c5e11aa202bc2f285e10a8201742e2854b05ca0a8c1768d5307020bec17786bf0d7a133c1bb42e58b8a13a41a940af8bc202bc6a8424187160d0c1a080a700a102be15385c5001617842a0839f00ba09d42e1854b084a02bc15582f905f60af400285711a92138c35f844709ea12da0cbc241035903c614285c50b861324468827303f60b1c012405d80ba0b942f084b480bb172c02e82750b8603c467c8d2f1a52349c69587450faa1f443a7848b035a19fc0fe87091a661f240fc8ceb060a0c841b985a281e3017413a850f0016051c0788d391a96338c276874481e317840788ce0831b0b340e540f18bc226e40cb87ef0f2a20bc75e81ad0cfe0ea430c8d48819314443de405d8b9601746a18d2f0016151202ec2750b8a017467c8ad91a520d540c680c901e106362e2842480bb002c1b884eb0b8a) (ReplayFast.packedGroup 6 0x1f1a06dc4c51e2e036a1a3c34702691cd67ab853c8e6304d4396c36704e51ca6106828903f2170c0dd42e183aa0b8238fc66f04dd15a62b4815e8e1b158c0ae42e1840e0b842e181b68d730c7c0fa42e1840e08ac0fb42918cc60a4413782e104e11ad633084770bb218d2359c66108f1074e0ec892f03a6072a357c05308aa01bc40c46ad81e602d234ec4f504b11a5e2ab84f50afe0e7231ac63507690fa6484840103660fa231ac3b7121211e2316c47f138517ce1da83b309ea24c22e0c40507650b7e12382de808f1734023459788fe087a2b3c29f0ecd154e03c813c8a9b05340e344bd9a9200c46594015807a00521fac60b07e912d62e686ac888317a438744258b9a1cc21dfc66709e50ba6306842484db181c13642df827a0dac11a425d8002178c62941e59956362c094c14d0269049617c82a28247179c65540d7883a0f8a020c45d04a5009e06b8123008200ec0f28027006e002469d40d7824601040f28027098604943758009000a00dc6ad80d718590496091804103ca009c16f8037001230b42718d568247048c020803b004e0b7c09485cd0cba09741e284c9096a11f434b8009024a0a7c01b8cc6824b009c09485cd0246002409287e305d10cae01b8d36824b009c0918009007600dc0928cfa85d300ec01b8d3c824b04a42e6865d0082009c09182df04ba0f1425a847d0d2e09d4261839f139e04943fc425d807600dc0048c2482530b7c09180410076009c004812909c600dc6124129801200dc69c4123804e0104261860f011604a42e8800503b22694004812308fe138c01b86b9185d04a6013860f0116010412e87e305be0024174832b09c604a2195c0371a050ba60908037006618b216fc005004d0976013804109860024002812309c60484094c037183d048e01b8c2b1ab2035e1e283bf139d009e0138041007617a40f28e330c1e035c6f685d100661ad206bc027008200ec2f481e51c66183c261812105d2165c3a7859b05be04a4405812304ba312c6bb83c5077e12d4236847d01ad0ba630787f9139e1e1c7244129806e000468741258da219742e685970e9e166c0d58123039a0ab409785ff0d7e117427b83d4804f010409280270cba173401d84c31e162dd401b80331a0e323c0008c43078a13246b9869d1bce270c23e87310d2e0d1413a829910f204a43fc89cf0fc638d2094c74f0b3606b413181fd060a07d2092c4c30566159c09481250be5009e0208027065600ec26182e90b82138c3f887f9097a310a06bc12501ad0cae01380410c1e17a4220847f09c600cc1958c3b0ba21aba220c0410bd21cca06bc5970b36098c06b827508810efe3f887ef0fb23af41df8635074912f63b8859b0566048e0918264804f0104013803b006e00042f48d0685d300ec2f48e30804f010430780010066009c1748615006e0fac0b8850b0ace0acc67a85d10d650ba602080270c1e00dc68186e918e1009e013812188fe0caa013c1a70986048401387e3006e18b2013c03708c60ba46ac82b3004d04860d38037097a048400a87e2897b0cac2f48c94819b173479440418a9a010426282b7006e009c06684bd0c1e1c9439a44bd8076002469340cd898a0adc01b84bd08fe03342a98468808315340208037001234c2375c60b0e491ba62e886368657183c1954121806e04846ac454d80821c020bec1fd0485010601d804102fa1be40048333806e349a0bec60b0e4a26fc2e883330a9a11fc0be454d8666182c2a6817c8dc7002467c454d8656002427644bd801234ba0bec00902f90cce396860b0e3e1504195c27905be087e3fc87d50a9904ae0f48f6082430c2410f80370ff2166c13282b319ea0cac686404180823a74090804180820ccc2e684bd025618fe23f8e98866701042e685d1066600240be832b09db00dc67c43338bc637941958e288083010474e8041066612f601b80091a590cce1848515025611f423f83331d3104ae184821f0ff2166c13282b31c4d0106020847f02563a2c75083f78cba3c2a095c04108fe11f428a830902563a1c199c65d0d2e1cc413a870704af098c0ccc4ed0dd104ae095847f1e16002432e817d806e34ba095c5e308fa032c12d812b097205f432e86d10d2e1afc35d82ef0c7d05f623f8e2882570c2428a847f08da009c3f987f90566211c2cd86e904c61c1c13a86ad1c51010602081218e76095a020c12b0156032c231839f0a2a0c2410f831507b21fcc3fc82750e0e211c2cd86eb04ca1ca415686ad06fa010425c80d101a61b0409088c9117a216c4554041862a09d428a830907b21c1c356812b0066178c13d86e3008238140cc8e30808305f4020819983b21ae20bec5e30a82183c3bc412b82fa0664095873a833306640be42578bc638b20ccc5e31c5a04ae25f84bd0a2a0c2410f831507b21fcc3f787f90e7a0ccc3be8ebd0b3609940698033025615541d483a7088606620bec2570e1a05f40ec86b91d1505f60be85c708d21fcc4238e8b0a2a0c2401386eb07ee1ed20bec4690ff2022c2cd87b51c0e3ab47638037060a05f469e47b5801200dc69c832b19f51c3602081d90e761ae618a82750371010630784690fe6211c04585c90082002435c8e010a2a0c2401b8d0305ce33fa35cc4690ff20b7c01b82791a5d010602080090d7200dc0198c628d7311a43fc82df006e)) (q (ReplayFast.packedGroup 6 0x1d603a809090ef0bbc08b88d113120092127c6b1037206ec12780a490eb08c43f34871818a0bbc02ec05d018921b61f9886783fe090a432c1370fe204ea431c14d0cae0014057485d83fa213a42cc0eb0279213e0fc81f706360c4c427485787160e4415148558a6e255a429cdf704f23a42425c5c50a66212c23d4851813a014a427c22b0149213620687b68e6f148439b481b90360bd20adc15b018502be05780c2909717142e185330b6a11e2422c4fb0185028e12880a29083053435744358a5a060c09b42818b020a041d883b708a2171421a883f88ee14740d0483b8ff616d43b3483984e221ac01248358cda3e0c04a83c69067092c4d7482d85e202920bfc33906ba05fa414c0e90d9d155617e81ec866f001c28341498aaa0cdc0a4482783860d244b9482589260edc24988238b8a11e240fc35d05ad205e19d831d863a0292409c32706be1e22404c661093a11da3ffc3cf1e711fd600181448fb7170c3ed45078602141c78747f186c2064a3f6c0231e21115e2af845701d9018e22d80628fd7199c267847a8fd30ce41af80a484031ddc2ea823d033e08023f3c60f0b4614dc19281768fc30f940cf83e68f8b123428287c30b8a0ed22d6c4990b591dae1c5837f046a07d23acce4104f2385238ccc3f189209e461d46b59afa36146af8d79004e3592355c7e103591a766c782771cbd1a5e24d829081ab1ab407980d50ed5044e08984d300ce04cc3fd45918b0a162c3fd436f8b220dbc30683768d0f0c7c139434786260d1a342c209045607d232ac44f0c6b0f341d941a58b9e0ecc20681a48be70e2417b815e852317cc23b401180220a422f9c0110c69174e00885f28b7f00443f445b580221a7212cc01104b116b600886b4812b004404a454980221a5a1f0c01107c10fa600883e88a7700443e2435380220d4a24fc0110d0910de008868687eb00441fa433180220cc2210c011093d0236008808c873b00444624219802208621c9c0111355086e008821a8473004411c438d802221e21c2c011134d0cd600888d685b300444a942d780222332154c011129509a600882d683e700444bd41b3802225a20a5c011029500960088024834b004438c41a3802209a20d0c0110365067e0088812823300447bc40f980221952076c0110739029600882a880cf0b3c7b54063809a02a2030c0a5066a211201fc5d901010046404801105b2152401b80f880230044306803e802303b401f80110232068c1c9838d00c2018c78482aa80c700b408c406181da00fc2108011823206940d0801100e6019a008c03f01da16b42da853b0642004201fc0ed0cd216b42df8385007e1fc47788f0b03e6067c21b85d316b62d2c5a38061159900fe1c2803f01da004408c876709321aac0d186691de23c2c0f881f3033e27ec50680628d5704640d18393071a0b341df8ef1055607cc032463d8806181c31e45d3806e00ec56e40ed81da0e162e7811881db16b41c685b5070a03b43338f0b0fc614fc355419f8b5a06940cf85bf0fd504660cf81a10ffe0462114c5d3102d04661148a09023227ec033c2d900cd1a6628887e6883319bc24e82930d3108a61148759083218a440f441984522e944ff8035156108a611485ad0b7e1fd44f542298fda08a441384190eb108a63f682288833067c0d087dd083108a601f803504522d1a407c399005d1fb616c8115101e019a3acc823104a1fb401b87589047203c41147ed8fda228c4128823104f203c55348258fda228c16c803d00cd208e3f688a3103f27fc558803316811fc600885ad033e06842da87f08fdb20243f640618b5a16d423185110a7201823f6c385071a0c9c3f6481d8ba6240a407c80f13fd205e3318902901f04644fd476d8e12090a298c53108061db2406c3c101f520260cf81a10fff00fc09b47fd8cda0c84139439786423e22031c06316862bf40a08ab2865b11bc0774229833e068409b41a38342068c24d80c28403100c10040ed8fc60cb2031cb71179216b40d281a10b7e0e5c1c28ad9087208d411480ed10ca018c47f432d8b5a0cb2032c1d9039501860d2819f00ca01823fbc1ed0bf910662d6819f034216d409b8135064a14e208cc419007e046220cc39f0b7e16d420c84168feb0b6421c411982320b6600487f505b22dc23fac5e910e9046608c8f068fe304d429e47ed807e00423f5c43300fd128e08184a301851fa625084a707390aee15d86428fbf140408644b18abe12c23e9c1d705061f4c0dc47d98b9e17fa3e2c5d10f891f4e2e2826e8e5b19bc1b0872c8f9f1da435647c59ec223340dd42ed859a0bb41df451f83860e3c28f85610ecd12560e189ad092a0ae23e1c4fb0a0211da087c501021d13ce33484f28f8317447d646f386ca0d7c1c0837f05560a84331827286230c44439451b8a36372c3798e808a37131c74a85171b99131e28985111bad10ee21d84c70a351efe2e685fe8f7b17740db47bb8006064a3b8c20f03e9078610381e1036d03563b880d48f73099c3b380bf02750d0e1a18160892b125435943e185de0f8204ac2ef05d2025478146e189061b823dac2c1050a09ba0afc0c1018a158c0af47878cc609c23bec1db0395043e05e810e8ef3183c18b822f03f51d9e33784788d3b111c34e473d8c1e07da089c84309a60b3c0248003022603ba39dcf89140e) (ReplayFast.packedGroup 6 0x18e2227c44f11750dc62378370929f17a474b494d9c4a252e2f08e3e91cf178462348c58cce11e42da8ef884af09e412b459f8f860432249c17b0b3e124c3b34349869226b40b848c180ea27aa445c5cb0c8922161c582348c83199c442852708f10d8e1b1837688a7222c06f427f88a61dda0d0c5d9093209fc0d083ae8c7b0c2413144fd89fa126c0d083b080871754303863d047a010c32042598926230424d8259126a236c22f8455118a0eca12cc48d09261fec12c88610342251a460c53310961fec473886083f30ec41db845103f122d621788b480870d2402144fd893623041db44f789fa13dc44148258a3a20924a4c9eb033e05c24a3c5c3076525162ee87a08c5718ac09d44758ab2157c23a418f80fe001c396818e928719bc43b409188b6024249ac48d080d24ce08d82b9068a3cd2498c47b08ea198411f492984f60acc2de46319e6a24fc31848df880a207c43d44f589ea237a48fce9d1d2e1c2474c48e58342170241fc0ed088e221216bc2d705b1208e07685cf0fc91fa624988230fcb124c36d435b880223920a2c14506b519de333869682ab05541a740d988da3ba406c426f84e60ce413744078a4e19da1fec40707fa03b23c3c031006e31d20eac1d503ae02922c9c29d014912c63548593084910ce1498786876b0ed425883b287bb0fb43f283dc83f317142e187e9086607e441f84788fd3171448f41f9888e13f40764025845a08cc01287e903f1249e01d803918c1048e49385e90245249e64b85df1925248e115830d01491ece27f88828cf311fc3d9451f8e8a0fb433c434d8cce004c23d43118a3e0d1418842e385160c3a15dc67d069a0b8c15d490b8a26226241cc5c50b860c0c41c44fb89f6242a490c45b12150bde17b87e88e93084c3b5404d809a1d2231dc3490c76281248ec2f90049246600d82f31e1d245e2e385c30016077436a86bf0b1217fc26bc4f709ad2456031807e922717442e58df891b30c5c3da80a4916b10c4076425786121c2428b8256865700ec19545bb84ee16ec2ca47578456071a3a9c99106ed17e62ff87570bf11a563a985f887130e441c4822506a102be05780c68cef1474076436987da1d141d2847d078219da009c6d10d2a1afc1b48012848f091c125835691231a3404b838c8fb3174414788b513a63bbc3ec81ba911f1b442e6812f0bfe11741ea415d870605723c0c5350f011cc6106888e86330c6439846d98b9a1b62068c0d10ab5207e29983e88ac317342b046558b9e195231ec5d50c791ca618687288d53173435447d985e2207a2adc5591121115e27e8456855f156c15747518da219742e68691068a1aa22c4c6bf0b121af2105c22b04151b660ee86d90bf5050e1d988d902861b442d487510fb124462f08dc48a9323a42a444f98bc237621adc6c30d7a0d6c474858b09f203b2487c60f0f4924362f08d22918f092c4108234908b13d44224633889e10e20d8c6331cae06c46f748b99b7e17846de46338c6609dc13c8d888c6718cc6b7470386da0d7c37e45838e06160c37e48ab86be0092069c8b9118e034c455490b8ab215fc0764677884a19dc0a140f581ea098a484c27903fe1a063408ec6920f14a4076490587a61c8c09581e9017a00ba480c2cf00ce134c014866f0d8514fe2bf84dd0b5e14fa41cc31f0efe20e40fc48ff85a20b0c05240af815e11da47ec287051a029247dc293093a031246ec27901ea3b1a3c7c5d508061ddc13688f88d9323743c786c891f30edc1d984510b7d1b263648f7e821f00bc17c810e84d3175c2bd82690f1123d61f6899688cf0fbc4cb43bb8d5606b41dd87951dbe119a479c669063e21da478c31f04d51a4e2e185c70c1a182407b8692909f0e24109884e91df14b443048d5829a01423c0c3250f0604f403b836b11a903462d385af0f01033e06780d112a123b66c08d951af635840138d6c91d70d9c05246278aca189c15c48e98b5216dc26b48e783420eca472c3fb01d9035e29385a90b4a20ec3fd86070b0e035a471c6bf0d7a0d8c34148e18b9e1a5a060c14d0181237e24980ec91bb120c13e8eec8d97120c36548db80a627d402a405f816e04fc02f813a91b30ed40a184590841235e21783e480fb163c03e8194919b1f0c19848cb8b161fc2464cee7080a23162e183e49183171423b48bf8a521faa45ec84107c922ee2af80ec80eb115403a47d785261f5a45ac28f1e9513ce14984f29167090415148af8bc230a2456c5e11899229e78e81b6914b0d741b3813482bb1fa41b58134814f083c30681f70f92025c1ab806d0496071c05385b102b9228e05282191143078c0db489d806e00ec44dc5e11a6d225e74488938bbe3a123e9c2bd0fa50ade141802481b70adc06d48878cda221a2b4c2bf050a09aa098c33d026215a2105c60904150f8619c83e09123160422780ec911f081c4c680a48a07140c1bc488d84920e441c1860d06691586368865d0d521584349488986ba06ec0dc82f105ad1d7e27f875e8b7b09842de86ac910f0c8443bc27110ee09ca406c5dd037606dc13a81cd0d5a006423e880c910b199c23c84770a3a132c07643e989363bec2e385c507ce0fa41da4429892210a2440c533080a0fec200849b091a03b443d887d8b16163c447487b827a04dc19e894087d30eac23c84750b8e0fa243cc3f31249))) (q (q (ReplayFast.packedGroup 6 0x238a024c2cf0092019c36a86d10125117e202814d108201cc40c87a508be251a0d0c4030e960682466c31f0af50abe157857a919319bc3e18491050a0312445c2750d8a19ea157c40b02da085c157888a910327ac0ad87c506b5209620383e3892219020d0c1a10eed096644083e283f3101412c81f911910ff630388b507fa0f9234fc66f12861524412809f0412149c01788cd00a90f8e45a83e28823104434f48cb8af21ab2448c48107b5221636a80a48d1b0e34346468b8fa60b1c34540b3827e02ca441c20f12e23bca1a7c60f0e7a23441af8885069d21be337859e859710ac165805690cf14cc41d485984ee18f2281c5030bf516ce3fd85b31105115622a88da90ab0a547b0468b85c20294144830d0f8d18c618f839d03221ca443744ef8bba18c2207c4ef081d0d2632e868a859f19a4167411b82360d221d9c9490765010e2018042904b0c3446c46338586245a123c38b048d17ce2c3863282bb0e040ae449385fa17ca188c31109251f761fd83b68f7708bc49147b58aca24ca3b1c53311bd0dc62ab837088a714cc229474b8802209236fc035124d1526307883a81c7038c48c450588de152220cc505126d0c8e2e6841881d30c8c07442f784920bda165c55d05951b2633487b48353069c0d4469d89061b221ddc47f07751a2e2e8868a828717340a1456d8e122012290c8390b9104e62d4813882a716940a9852110c90ad614c87ec835317a430686df0d3a1e0437f8981019a1a743a587c903fa06a42f186051d2e3a6423f83ed0ad906a64c080cd056a1a7400087c903fa18343cd85cb0bce178c3b181a90f2a00d464f8cb508fe0f6a3b1cf2d18b518862f486208dbf173c36f476193b60104097474b8bd21a7441a86208de711fc7cd452f8a5e061c09b46df9e5a110234ec9810c2e1a3e01d895c8d0309e434045838b9a0f4c0a1431d812e0c7444842df8062328215ac5e9089617a401c82b50b9e185c3b042b585be0ad4433861712f625742c185e90f0234a22c1c5830c2e25ec4ae85e90d1e14d232fc3250cbe1e0a347c3250f921e6c0fe8d2b07da1c3c66286590a16265c2f38d2f096234c22b6c2791f3514d601a8c6685bf0ad430b8976856b185c15a803912fd0ad601c861712f625742c182b50f021b7c13b87c903fa06b43ca8edf037a136428582de856b185c4bd895d056a1e0436f4469829a14d43b187dd0cb203ac46542b58c2e25ec4ae87bb0b06183419287830f92025c1aa82b504ea11a432c8129018214bc1b5819502020292234c27904b6033434e42b583fa160c30b897b12ba06f40d6868f0f2a0ad476f84690a8f196409484e50a160dac235891d08fa0d2a234c6dd160a2c046c8843b08fa215435486f3046910ee7c78edf07520e9c234843b08d5139632b874b0cb110ee2b6854709ca110c21d47bb8c2e00c401c89728f030c9429a87810ec51c76437813c8cbf196432f81288e070c943c18659025214bc1b587ba8dfb178c4a7465f8a5e0652302c5e30bd239b22c1c5e910b2261c01c8d1285bf0c943c182df0f910e1e38e865f0c0a0c943c185830dfa0e1c302865f0e3a1c0a42cc97b0c2e20d44ae478190b21e024c3c61712f625742f188351cb91aee0e6830a89ff13fc35d49838bd2260a4c0c5e9130125d62f48974930b0e2c42b815e9307178c6c349818c2e25d24bfc5e31ce925ee2f4897a92fb082405243af8baa0eba4bdc0370c2e25e601d8d268ec31834796876092ef178c69b49758bc63a124b9c5e3195d2156240847f1b1d189601d80370c491f9e2e783cf0b811c162f486ff8bc63a3a284c3a507520f0423e85088aa718a442a804f0f910c8e29b85a30646154a31dc41d0b4a10e22c6c5cf1e5903a629b85a30c1603a21b6c5370c520c943c187c90c761f9c1b686fe81d303a4336832312e6163438249739f060c8c367813c8e1f120413b8f9a81d314dc7c1832301d204f230dcdf1004e368230bc5e90e1e186a08fc11f0c2d01be20287a507ce01bc46d421f8902257c10f470f8bd21c3a4b8c8c703ed25be2f185e71cf9219e2f18d228e4b10143d283e70b9e067c1d9470f8c161c9443385e3110e1c3c33287151d3239540908e6c90171e543d8880a90cf178c1fa8e8e8efb245c26b8eef04de09cc155831712461df446c44d78b9e135a1f8c3f110cd25962f28de089af197436884d692c317944b04963893a1aa2176c2cd05da3e244ac83170daa076e052892303b606324aec4f912ba00244b285e112c525a616687fc92cf259c4b08dd492cf177c2f28dd0811319840444965807233aa4b1c03919e125862f08de089e313c44afc74f0b36202a402c745100a19fa4aec7cd1171256e2f08dbe8c4f022c10284ab0ea2189c21249598cd2238c139495784f211fc770495589021d32167c067059e238a481c6670ba524063328f2091d309d4024481589a624023e6c5e90bc6374228fc7cd102a0da2258c3ed096211f428f8f9b0e0e09d425a4095812a1ff2415c5d512051f3e423882a8ba7172c48140958cda0c8404a82708b131f3c3f744d78d7e162400588e909ae174a4a9c279056519e61e28678920324043fd4951878a0e9a3bac75105421aa2032c065115624ba27cc4f91b9516ce11f87748567073c15985b28e3f1c7c44487c6927b176c31b48bb852a24f231cc3e712da) (ReplayFast.packedGroup 6 0x19c42f98403047a1e3c285869d18ed17ce0908c9d0b9e118c13c860f01b6329438483b307d6090c42e82c30daa04662e783b30802183c30d88d90caa17cc08c86c08c8f0fac1d9446b81b600c46564333880617544f5817104da142c21c846b08fa1f7206dc0db066617b6689841b8072393a199c0db1a26236c0b2c0371b85036e19980db02ca0fd446d8df7083636e206dc0db02cb01bc67c40db99f218341fa88db1bee36e4459850b001636840b280db0b1a37fa21dc0310bd90cce306843b06661ad4323872518cd1ad646d897b0c8f0f5c49c43338876183437580050666191c6948cc5184609dc0058cd9101615d4356802d090634ba323c60d0b9e00b43f181b100723a046c18e871d12120c323893288771bac21d88db0d6a25dc69046b587ea236c30686b5043e253c69446b587ea236c35a443b8876348436ec0391ccd10ee375860d0dba251c19989311d022ee45de8d27090200dc21d880a9263251c3068039112334a4448880a866724dc4988332928f360c01c8cc48d6b002c35a46eb928e25cc375497f92f233aa4b9c00b0c1a25cc633865f19d600ec3928d2692e7002c4b988db12f700dc306872518f925ce01c8ca10cbe252601b895c928f00d449cc0310066252469346eb9272251c4b986eb1a423274005865f12ef00dc6e346eb92ee009c4bd88db02421bac6e9497b8196257432f8ca10072319a4bbc97711b6002c66c80371b3925de0058dab007233624b9cd291946002c32f894f806e37324a3c939006a251a4a4c8db19d5251e4a380311a41251e0188d291a4e04843758d2e9283002c66c4939926224dc1fa8332926f1e041fa895c9267002c6d54931807200ec3c08cea924f1c2445b4923869e37ea10ac2151bf51a562db8694912f1b8c44b491d8a161a7248dc5e10bca39f248cc79503591e962f08c548a5714ac3d249178bca178473248fd8bc239e243dc2ad09ad20a665387118bbe32aa325c64b1cd91c362f08c9e8ca319442f08710882b061c29c40cf882a033a328c6511ca9013e3eb804e8e0f178472e46e38bca1b862f08ea88db7178475146d78bc236ca06cc4c301b11b4e74986938bbe3a3a027c04f1bf517f62f086928a07140c2fe40138cba004a349c5e51d6519462f28e6480270dc4009464f8bbe3a4a325c5df1ce1186e2e785c10dad18664a0813a8b8316dc3698359879e1a52113c227136626d43258358844f089c1ac86510c9e28b22a0c70d0ecd034e18f86691e961a1c43582c901a508561a7804f0a81034e14688fd071a082435c404f869e034c1a7800919f2067c1a7804f11e61862069c0d31be9013e0278829069e33e410a819e8837002c30d421591b601ba027c34f0a820d3c027800919f200e46fa819f0407183c10a82030ec5067e01b8db880df00e46fa404f869e37bc6b78e011bee013c6dc86e11bfa106c6f885d900de33e401c80331bea32242e0890f033e22ca20dc6e11bfa1454184848109b20c541ec87f304ea1c1c423841b096a37fa037c34f009e36e40198c89007637d4307806e809f013c1a780050a810eae23e86ac809f013c1a780d30a81050e32e871502861b442c3847d075616f413a84b50d2602b402b45878bb21b6c21284af8ea20ae2069c0390dc5033e2c08538809f0d3c6f78e011bea245c4148541069e33e46b78df71be2183c027850b09b21fbc2308031191203c46fc85df0cd637fc0458dfc809f0d3c6b78df71be2120430781711e0e25b41f584390b4a169c2c3858f095e04dc43d804f0e7a0724005865b1b42043406780d2922f0d3c4148cf9116614b404789171911023e487808f0871245e1a7803119f122ce0b88405110300c46444829801220061a785408f7319bc18f8687078e1ee409485291051166624d88011d890d3e2f088b30bc216642f080091a0222042f08d010c1e1f5c10a834e910300dc6dd42158ec614cc0b642038c120854273853301be080c4a0813710fa10e2112c8df044920ce307876290470ffc46b46358c1e20ca27ac6670522069624681a51df214a441184cf881a18d20d2c4cf09ea0692419c53311890ff624d874b07d20a04293890f11010abe30482ae875f08f413684030a3a0ff424683cf075d1d8e29984e701be25b421c85a510fa161c3b18137083a053449847d78bc216642f087d71c06002441947d78bc216642f08e090fae002c0028da3187a245c2718e0a922f17842f28e0d11df183c04548c78c1e085c2058789118e23da31dc1711e0e25b431d42c5858a0292341c6830d791f5e2f087d71167380c4598833807234023ebc5e11be61f5c680860f0e4a0d3e0188c8a864f198c2904225869e2814112811707060c9a093c413024e085c3c4883300a909fe2d785a70a71010e021827f0871237e307837f071608d448d48db8aa60db236bc7150dae19c246cc9eb1e0e14b41ad47d78bc222ca073c7d71012039c47d47fb8ece24e43fd45b58b6a11ea26ac533029a135409b887d01d60cc4229416f8c0e05ba27ac3cd09e922ce00485989117134c77c458b8a0a13742c5813690332354035812890030d2c17c88b28f4b22d478246d78bb216dc1e786d70d290b4e16984d68cd7120c33545f99dde222c4ac449f8b9e101440087e70b82117c42083cd093e10c447742cf8b9e0f4c11b85830bf21b4c1da40938da2)) (q (ReplayFast.packedGroup 6 0x20615c8e530102022c32840819af2394472b82a70362120c1be84ea802f004c30f8dc28027001400b8081002602d4693897f001604bc24e880910c614d2097c01701b634cc04080b51a4e004c4bf800b1a5e09e401a8c6701ee05340aa8d2b072234841f6870902fa1532009c005002e036c04080b5198a308c4bf800b025e319c0a98cd901e609dc1e186671206167c0a285ad002602220a2cd2b1a6634bc153817b124d04be01a8d26816b020400b80b50c6a0f0a05ac01701b6020405a83fd1a4204bc696860f0bbe34c43338f0b01120052097cceb0066319a05acd33198a02d442c820319d502d63078d330f5611840448d2f1a5a177c698866712061c5469586531a41020600280db002e020405a8d29025e036c00b8d331a4e00d463380f71a56082c690874d08fa11fc32b834b1a5e09d414c81451f1e1b342e683c10016141c34a8f0e8417005c06d80f71a560534699800b028634bc1c882790192153423e81758cae0d2c17c8f24828712ac05c8657056a0d2a097c017010225fa05acd27007625746628d331a4e34a401a8c67001633641e180b51a421204448874d0c1234aa05acd331a52308c0938d2b0b6a34bc26b82ad0285020606d80171a5202d46628d3302ea04bc0408500825f319c696860f0bbe34c4097808b060a34bc4688279024207f4690878f0b9e34ac1d9870907d6090a0bacd291a660c240ba8c671a5a177c0978d3082eb34a40478d21004e2502097c60f011634bc09089091a421e3c69540b59a66183c10f8d2112be1fe44188d2d066634ac33585df0e2a34bc32e8d30802f001401c801705fa0b7c05a800b006e25740a6812f02ea06ae330849d015d05d60a680db01ee3a0c7458e8707221c242a681fd0d0206b418287910cb2121c423850b0c3a3a1432486e682ab05342d68598825f09d413c8657093a3a1a05ac2fd01b6005c16f8d8304ee002c6d5803712ba054c05a8e67025e0c142bd815501123a142ef8e8900270a843688013095e1f6a0aace831b0631446d580f31d160a9c743817b0e12121445b87df13c504be62882771cce27e42dd87b1039a15d4356889708fa121433384771d0e132c44740b59b0631446d580f31d160e7c2d68127016a0a9c743817b0e12043645b87c5021902b600982a0802f001401c80db05fa005c6c182df01ee02b474240f78c12082c10b857b0a9a05540e340ad85fa005c6c180db0a860b7c09785df1d12051413a82791d0e1aa42b084b501ee02b42a282b8828b1ec43ca863d035a098c4ae81fd060a1a142a6412f85fa005c6c18e8105be3e3c76f803712ba0534097827504f2195c2728e8708fa0c4c18d84ab1cce0ea41f580530f6e05d4128813f8db20292097c14d1d0202dc2e3800b0bbe3a243198f1504820a8c09787930f5e098c1308305055a0514094412f835a06ac0fe81cd025e235205bc0b703ee08ac2a640b783fa27f4182854703f5005e0028016816b3a0c0938e66802f00e42a7844f05fa036c7408c51006e257405a81270c12399c00b880a816b3a0c4ae8c511d0209dc05585b51d0e18ac73380170f2a1ec4405859504c2171c44b81cd055a18cc447875f0ee9005e24082770aea3e3c76f80b5016e0e9c26c813f002e142c09d83050b7518ae13b862b0f62098443d88968c573a1413b8575001636ac35685df08fa161c74445b584ee120c3358709105e03d47768575060a142c315454f85fa036c2a1c0391d15113e17e844e88d700d4653444f80720b7a17ec543089e0bf2150c6b3091e222c3f5888f10ca077407b8151054212d222ac6610b6a1aca227c60f011104be0ba812e85fb001406d846b0a86023c01b860f0c9e1ad40408dcd109e0534005828103fa08241808305063607bc4fe80a504ea030417e82f303950c0608b8659025214b40ca4081811e0204307800b06020534140845504ea030432b8f150212113a180c60f1ba2022c2ef8dd48103183c6e38e69029a002c140845504ea030478a830105e6192c2a780808d6b183c6c385df0116362a327c60f0d6a193a059c27713fa098c0fe87b1050215d4059464f9d1e022c32746b58c1e087c045864a889f11f41b98841089e03444cd45f3826e21f44324453880a14cc42584530fd2239443043918722215c78a441188be1f9c2e783b51dce0f342088f5c8a87036c23585f30a8600dc07886551ba6373c384860f1ba2177c6ea8667118a072628585270ea60664182811711a21a140e4822f0426221435e419983323b1a0cbc70904f2121432980f510620c143a781968cab03c4419454381b611ac2f98037000a140606d808f0c1e03c441385011d2237344298e8d0e12150c0a6828103fa090c1f586af13d5150e7348e911b0a0a9c1be848513c5140606d808f0c1e03c4413850104f204846e38e6b0e12150c0a684550501150e153837d0f9635f2280c60f1ba639bc10f8d89029a0a0422a82750182195c280854288ab07f44fe81ad060a1e5408b8edf0a8d0a063ab873c811f183c202890f011e0f9c06f828107fa115449a408f8c1e101448780050caa0f9c4208581011d19563078405121e00141f3861b8d5e160410e45f39d42183c07887251ce6048474a80370ec6375a235c0310c1e11ac045882888d711ac01b8c7d0be6328c31a88288be732a430780db08c6048464e85cf0e2a) (ReplayFast.packedGroup 6 0x11f46d98d8d055a09dc2de40cd8d061afa05bc017009e004c30780b70062183c04585e10bca32dc42780f1011e39f410f8d99117a053400583ff05020c041298209063604fa05bc08b0bf902d6066804e80df02c41c3404f80de013c05a8017002605cc44d87810bc230a42f285e104f21bdc6aa86670016240c6a4803518de02dc0868d22816f047c2b68ccd08fa02be0a680ae80df00e405a8013016e1e940378031021504362e784f4821709e400b804f016a004c3c08eab195e042c73a83c5021a3a9444b8667023e3634005814d015e0e440e3847d03fa1aaa08fc2e509d104362bd80f7060a3634131879709d1042e00b87811d5609e409381551d4a002c1538d8d0e1236cc0a980f302f6043205bc0b500de3a9a027c013016e051c00980b702e606f42f08c290216013c691410b802602dc2f0810b0233002c670410b802e02dc00980b502e6226c2f084c30bca09e46a985cf0fc635543c287ef0ff200d4764859b18de06b4763812703fa0c146a486850b6a153466640b7802602d405b80390bde1b6c0de85e11cea013c62a40b78072042c05b80b50026046436d812700261ce4009800b0dae005c00984c30bc23aac2da87091b1a05a40a6847d07220204109854c823318342f285e10b1a3aa2085c013016a00e401885f0816f004c05a80390bdd02d600b8013021602dc08f8119024a14cc09786350169049631a850e823318d408c411f824a059432a8533023e04be1e281710dca0fac09741658caa066a092c655006218d42f28cba816f042c00980b7024904be3ea83a4824b183c0b986e5121a165c0a340b7825e059408580170026049405b81210c1e1b9415787d50bc23abc62b8eb5032e24946c983eb117902de009810b06f6183c009801702160594097812504f21b9415787f9016e23f441885e11cfe19ac6bf4125833604940de817d009f0f1413c804f08fe138c33c862d0faa1f4425d859b09163b1c15d8712824b0484092419b80621c32097c0130a32004c00b810b025e067c009810b0336178400b80130c1e213c10f8d970102002c23e84451b69067e62c8c4f0c1e213c10f8c33117a020400583eb08fa0cbc61b419b8bc239ea097c031025d059600b8145828a18bc1b6414586da18a420485a30a6e182c04b832504620e3c0bb410b802e042c40f8202823317946ab410b802e042c10081450232350c69f8d47011e09e43848c6b03fe173c32382428233051400982010ad6004c00b810b040205140b982790026023c3728165106217842f281ff1aaa354c3508709055a19ec3628118828b004c00b810b028a023c0bec0310bd505160098017021608040a2808f0bc212f20a2c145002e080420880310216059613c80130dca20c42f285e1197232dc384866b0cfe19ec63c847d0d8a3ce408c800b05861fb443841458026005c0188411025f178465a41258062306208fc5e10062306a085c629080a0db206dc825118902ce01c8e5c802f005c0598911002502ce01b80170b42004a027c47f12a1005e009804f067e004c00b889c8057170c2e38696802f00ac02780170026183c1fe808907ea17846a886e50faa212413c8c291aaa348c3528309078a27f407883a503fa35241f58709033500ae027806f005601bc027800b01b6183c037804f002e002c009878f0166002c6a08ce10c1e00cc08586e50ff221a428583e7080a31ba085c60f0e4a31c2027c01300de00dc4ae810b126e183c0448de30c1e377c2f280311bc2320c0278667118a1c240e4410b802600dc4ae810b00de0494307811e824b002c6ed8ddf1872367c2718dc8821701bc01b895d0c1e00c43928c82816702e425585d90fc23b9c200812d07121fb40ad401780de005c195895c802f042c0378cf10216005c0378ccd001604941fa8c2919c23554079830901661a92092c00b01b7036c670410b9292005c037800b002600dc0858d6907ea183c01880891bbe372402781971bc5042e307810b186235746b38d6309c635ac2f2808b11d9042e3078ddb043e372200bc06f024a005c4ae802b807634da00bc12500de33c4100860f024a01bc005801707ea16b40478827071200ac153810b006631c46098c5f18da31cc38488b701e6317200bcccd002e17641d984050d49005e30780331aa2005c0974125929201bc00580130c1e080401b814507ea16b4047882707120a9c085878704ee00c46438c85190230540928c7a828b35a40058031028a17641d9840519050516307814512be1fe46ef85b91b3d0516392843a825f1c94635412581e6249a08fc08b12cd036e6a080271a4502d62f28c2c80df1784009404f990603c46ee401784ee120c40585751dbe047a009c005002633e4037801319f2005c6fb804f0caa2202027c013033e33e200bc60f002633e42768db90016005c0188c89029a213c1808281063607bc10480a51246177c6ff81dd11fe072a00bc463009d004e0098d13002e106a040c34b024a195a00bc0170026344c0b286550169005e00985ed002e0014009860f1a2602046e1803119320534427800b05020c040f78209063602940ee81cb07c20bcc06040b580623262040c0130c3d005e0098d130836004c307801701b6344c72d80b50a4600c464c884f01e2023c04040b58026036c72d80170c1e344c0b880311932213c078808f0812)))) (q (q (q (ReplayFast.packedGroup 6 0x183c01f414782e227ac2188734804b00940fb40b9828a25d438280b9027e05ec0a385e902a9051e2f181470bd23a6472a895318a5051e2f48dac817302e42f180010bd205a205cc1470bc617a42e7803b12ba0c7c01a80b9194d051e0a3817b92ea17a400381738bc605a601c8d2c807f00fc22041658636030408280a482ab04fc00081550e4611f47be80390ff2344c66c83cb1a5d055600080391a65051e0de800c828b189c22041258bc611aa02dc1a700b61bf208fc035194902e632c81291eae105202dc05b027e184405c811f0bba02d40d981f30d6201bc10380a5089a0e3421881890002245208fc1450c22177435881c3016a047c0a38125071a17a40aa80690a36178c2f486111caa247c2f185e9037a26f40e08a0105aa0d7450f83091ba105562f185e9016a1774358815308d625d20a9c7a1041e078c21b4125828e06f4092800c828f001c22641458bba1ac414781bb040e0e747b1869b0926029418b826b06ca09c42e381fa80b3179c02c413f837a200202dc03900b6005c2f485e312ea06cc20281398062329a097c52d063604f2096c207024f0c6c0524125846e1f0402689048233083c08c40b9895602e42b38205053e17dc3da8602823f17a439f4119836e078c2a640f7816a14ea078c34f042903660598de8816b079c42a40b38012004a056c5a50271028e1a78de4811f1824047409f86261d22047c5d5082615ec10b83b700ae19142b1833d03bd01f6334852080df0fec20085bf0ffe03b2016c4990b0d005e400801380de004c00b808f0059005e0378017002619bc1a788e1042901be016807d00260b3403780171bee0e5c176407d802e0d3a037c017002600b4005806f19ee33540028c1f19f2138c2228d03090213cc660406f88c61f5c166866904e6085436480a300dd00b600b834f0eb9005e0168013002e0bb40098969005b00b42b783c2805b00b403e8013002e0b347c5407d9292004c00b802d07ea02ca016c04f002e004c016860f10cd00b601b8966802f005c0168d410bc201f200cc09f11a9005e00c807d005a005c2f28013016a1bd200cc02d002e03dc03e802d0032005c00980ad1a76001461284c909c6331c2798d38815b179403ec017002601f405680b58cd20b34343868e815b00b4698802d077101f601680171a4d00b601c8017023200b2037c037063e2572016c06f005a005c370402d8bca00b2037c02d002e004c03780391d1100b600b80391125005e0168013002e179444385e101663aca00bc02d0026005c34980b31d2500b600b802d002601f4059856e80fb005c00980b3005a004c05a80ad006e2594005807d098236da05ac5e1005902b606584c3006e258403ec7790c1e1dfc454807d045607f4285852d08da064c3f783471d9202940d682bd04ea23c203ec60f0efe064403e8f06805b004c05a802c81471de430780ac805b0f0c00c8013002e028c01680170026006405185df0e41028e06580a30c1e00dc6ea88a90efe0c7c29081fd0cc63a7c23f859706e61d3c03e8f7f00620792051c0cb073e131401b84db0062177c6e88ca70c1e0c7c29080f10602198c413891f06fa0dd452a402d801636c200cc019005a243405180d9023301bc00940d98026028c05ac88701670b3433487790c1e2564777827305f602b63dd83350319028e01680191235023e33482cd0efa00fe33487148033004c00c8669059a1c54319827304de0c5c0ed4019805a006401f86f500721b8a01fc5e5005900660098019011e179437b85e1006232da016c03f1a420f0c00982cd0cd21a1c2e78ceb0df625e200cc60d0cda3c4c0168018810716140c9403f807e004c027806f8cd20b343438948809f00e444b403f802600fc334860f11e61c544bb403f8da600fc32580130c1e011c002808f0402209c00584db009e3a6c6d6891f18a6329c74b84c5010607fc44a80a31345013e04785df006232aa01fc0170dba004c336860d0e29006633683210c1a1ff417582c7084e0d144394017910e004e009834f000a004c00c85a10026006400b83d70bc202ca00bc0170032004c2f08e5d0b9a17941fb8e64802f00fc00c80170026013c456806f083e108c30784e680df17843288e5d1c9a199c29983c508f211ec23e84b90f31013e2d588ad0bc2393473184e3015900fe01c804f0032004c48b87070c1e00fa027c039009e004c00c806e815b002c6d4406f8e0e178404780311935013e00c8017002605143834019816a02b402780170026036408f806f115e24342f285e1078a198437b8119103a17340858d49093a123c28f8ccd111e11cc0e68018823f01bc45785e10bca1bdc6aa8d411a461974288811f0ba6352208fc3c50d9a0f743e883bd0e3501be2f285e10dee348c03787c91a9207f425840d9809e16b4009804f015a02d409688af0bca178437b8d411aaa0b4c31384d70a22338466682ad01b103de0058cda816b02b402780130bc234dc307808b0add02b601c8017009e02d42d6878101ee00c400985e10ce61b8c3098caf0dda042c24e80ac82171b4433086910ea2125207bc66110963c2a05ac039016902de13b83aa816b004c0278017016a02dc36d87a50dc600c408585e1195e002c6d98445099211f46c684250ea2053407b89ad05721694432410b8f4a17846578e75024e161c169862709ae) (ReplayFast.packedGroup 6 0x19c72a827b02b203343028e9707461f32066c15900ae059c2f185e900ce3954302817d1d2d019e0b384830bd2178c2318161194e00cc6e8811f03e606cc20086c70ba23c2c02b805d024619c403382cf1b5a24a46294067836607cc0b5840100cd030e0f9820d0366183c06180cd031b0d6c0f3898b079e1802033c43500cd05de30783250b4614dc3c186390c7608cc0bb417d87e6017a0b3c70502fa047a091c53710e9047e4ba85e90bc63a64091811f0bd2178c24285d10d3609d40cf412382ce047c0c685e90bc6015c0de81c9006a269409141c98392329c1f7846700be131a0e4cc991cb6070e2888466831b06342f480351945047e08f81bd00ba015c302820f0bba3cd4277893b0ee20a94496806d0e91047e08f81678bd2059a08fc239023e070c4d2896e838717743f181b1837a00d4091411f82c206c42f4811f04f6120c2f485e301923a720d8c18d0e09017e13d84850752265c3ea850b0af2166c02f418d80ae069c2f185e91caa3a6413d8975024a06343028485033e170c489842b0e8e0c143a1419f84d21ea474b891f10090636220810d0319064e2ee820f0d3624ec27781f5054a24b4036809e8323171c2e2863682c317a42f1816083030074028416180ae39520acc5e90c4502d64c4882c80af025402b40678ba206c4076898b06b1015e00880670472015a033c5d10301015e02b806700ba065c0ac406780ba065c0de8631016a058403382230efe081c1b58195014a0adc15f88f082c316942c281610371019e02e85c700ce11020acc5e90bc6050665380331ba101a618f87290b8e1a1c435819f05b5015e39481c300ba065c02b819302b2064403487cd12ea017428985e90bc6260c653891f028224aa0c9c7290c6206140c98207045a1ae20c9c1930149019e18f8631078e1a1c03386cf0b4a16141a181b8833f067c1c686b8832f083c39481c90b8620e418181f70272091c0cb41c98e52083c31b893b0f42171c0af835704aa029418b877106ca09ca0e0c31f0d0e21ac47541b9863e04ea0d8c5b7079a0ed20cfc669040e07c41ef80a48327174414181e7037106462f480570dfd044e0018001021d015e33780570322067c18f863110d61cb42c880a5040e1ae41c68193022611020cfc289061d066e3378f0a832306443e64197850602920c8c5e90066174402b8ca70076328437d871083031bec2204167806a32a202bc66f00ae057e41c831f0e5224ec343877102be0d94052405780ba015c2ee871f05120a0c0c8820f128a3bcc00e8255014a071c18b82330ee1015e02e81bd00ae04e44a1820f0e7a152c1418317071a091c11a405780ae083c1744057832e0044337805d0b66060426884cd02ce04e4107828906ae064440d805682cf059c11083530512064402b41978cde174438f8289032e0b2418b8272832f174438f82831145064650185408303060429f85b283031d9c11f87fa828b0dc427f84b6821f07a43e0812b07a608dc391804d021d04661cd87608153181c201814a80bb174408c814500ba00fc054818082af1c9c39789ea817f053444140a9841e06d413481550d621e8434d863705b2007405485c71de601540ab80bf082e15f423c41198232174402e817d12ea0604096818d80761f320c0c05d02fa04964ba85e9024905f6307813f088101be03785c88233174408c413f8cce1d9202ec1810e0a017409f415f840e06dc12481f48273174434d405d80ba1102096c20f029a026c358893b086d02d610683130ed502a618d814d02ba1dc202ec1390ba2000435882390bc617a40a281bd02fa01740c6863706a202a40dc815f0926093c1c6873103f60d7409640a9828a09d40c8405d8d62051402e81b9037602a405a80cc8273174408c85e30bd234b40f487a1027104662f185e90232374401b8d2c832318fc030418d8c1e374401d86f88233178c2f48d2d023204e20c4c6250dbe13e2096c8371f1903361c680ce8153171c054838105fe0bc406640cf83f604b40fb405d852a0a6c02e40a9871a033c103820f03e202940c280a8819f1cf4096811680bb0e3402e8153014a10dc18d8185022e02a609e8135019e157403f85390b5202a20c0c7d9088105f614f834882f708640db4169902e1a320aac6b103c222ec0524145934a110207bc0b50ba20d7c07b82f7115606da09fc605007f00fc0a281a9027d04be2d2812e828b05142204147800e36b20a2c03f0bba1f8a097c5a70a5502e6206885080e70604094406f8cce110201fc03f0b9e19dc220405b89ba11d201fc03f0472016a030cdd11caa0c5474e405b80b600fa02ec207114100fe0a280b90c1e018401f8405121e0f9c00086af117a10c410e403f8172018401f81bd00e6173c02e80c300de23e44f540c38b4e10c446c405d8b9e001c3c7860f0712051c1fd806f048a169c2188f0f1e0e161403f805d130a09341d087f680e70004030c0b90c1e05540308405121e0f9c2c080230b62028429e814d00e5008e2c083d10b7e20441d880230185018605c8155007e1e3c0de88df044a183c1e982370e4605a41fd84a10a5a018446c858f025e04f409b80bb005e07ac16b4155807e02e409f8155037a1e3c112800d0bd205a40c1852d027a0c1431185e31caa3a644848e9682d3173c03783b282ab183c202890f07ce117c30d403f8172)) (q (ReplayFast.packedGroup 6 0x178464941db8cde077c0ed887703a9077e337814d0632077617183c7063e0a144be881883b70c5c0e981d58d1e06ea0e9c1730a92183c4118407119202360528209011904f629481870279073601884488273065c147813883931ccc71440838276020c09a41bb8f1a38820dbc089014506ae7708e4a81c316dc1bc819c81b7175c78c821b01b606da032c65d096a158418786750571016602c848900ca004a02cc0e1000a0162070c0e100b3016422440e18cde004c3e980e103b21d942e885030356067427b845d07aa074c3de82c70436094a0d5c7170f660de2070c0130d1603820d0c1d9042206da0ccc5dd032224ec34d869702be0a92032c7d3059a0efc0328f8882ff388c4cb8e2881b7175c06d417b8b6e16a41ad814a82e70c3414587c6802b096c00a416b815e37aa0b4c23d08062472046c73d011a2342085c10b1bd5056602b8616821706a405740db83aa086c38540b18c820f8c24b80b101d902de1ff83e3066202c620387ea815f069c0598089802a00b670a85e11c21009e304857b042e25c408e88d51025005600a8027005a38bc3078169011238742ea823d0806010c3c7850b1c7235d434e86ef1c81022601680271c5e00540b489030dde022200ac027005a38bc3078169002a199438a860f1c3a022c1fa80899c82048471c4015805a38fc0138e2f0c1e05a472280151c3a02246ba87150116199c720810d1c7102260168e3f1c8a005470e80271c5e183c0b487150116173c3338e410b8238e438480b11b7e127c46c8c93121200c418280b71a150056013802d1c5e183c7138169002a35d42788e390c6a02246df8e4106121c2424288dc802b009c0168e2f0c1e05a40d3808b0eb23904384812110da38e464986670c6a036c7858dbf104600dc00a402d804e00b42f08e20805b05a401686650c1a178404587151c52385c09083f51c4500b60138169005a18242f08e210b96240c3778e231c52048470b823d0f1e100c2858158805b009c0b485e11c423894716860f005a385c0578e230b9e022c2e08e290e1202c46de88d9021a042c6b8410d8cd6257c418410b893e323401889091a0a0c1405bc07b022d02c61848515033102be7128e2d005a385c30789f0805b183c0458e2902421c2471186351b7a0c24462850b0331009e013802d0c1a24040b4402d805a05a401386650c1a02bc38a8e1c815f38fc0b483ed015e38e401d8dbf0f9207f425887590de63902057c781007636fa016c169004e02c42f0860d0cca1c547128e17005a0f5c3c0868e805b388c1f683d7007625743e481fd096238a413c86f2804f05a40b580271c4e369c016817f0c1239140b489031c72144426180350f0a324c0bd87f90af619742cd8305087a024a016cda71c8a05a471f80af1c3a00b471c84c30f0a00e43f787f91a161da4764859b006a324c05b87591c82098c0648483060a35d401d8dbf035a07f440c40b78c4e160c2c38d75016e311a016ce3f1c8a00d4649802d021a390412b8dbe815f38fc72280af1c72144426188f50f0a39043f987ef090e3af41b440af9c8a38fc1f68667006a324c05787591c8215b401d8709090a11f46df82431aea119423b81fd0f6e23542658920815f38fc2e6810b007211f424e8d0b0e8a35d400087d504ee232c623402782d2009c05785e10dda023c0d940af8bc238b470b89031c4614443768e2912ae119c0b9402782d60f5c0b480270bc238947168da5015e388c2e785c1035638a413c80c90e12120c23e81a11ae21c8c4ae875b029a06ce01a8c8c835738b431385831ae2310413b8035191a161c23e85891ef902be2f08e2d1c4a0f5c33388e11ae209dc0578e290e1206844ae810d07e232320d0c51706120662057c4990bb2042a013c16b07ae05a40cf85e11c4a38b46d283ed015e14443a688f5004e1a6423e8e2912ba35c471284250ea212c415c81fd03fe15943db8c8c815f388c333819f1c4a00e46828e2d07ae068471482790e1215b401d886d08fa12144ae8c8d1ae2000405741a19c4a0fb41eb85cd096207fc646803b12ba04941a6810b000235c4265847d111e09dc35d419f8ae2385a0bfce1d0c12022c047817d806a324a0bdc7591c820eec3b7895682d705ac01c80071a1505ce182857b191905ae2f0800700723412021c77704da14c40d083af008505a60d380b302cf026471385e51c85058664680311a0902662f0870080eb1e24205877b11ee231c04c807482b335c434e8e2882631904247883e8257053426a85330be504960a68001000e06aa04ec06b013a241c09b40e788660a4c191849d035e04c40634045893a0a4c2e688fb01ce000428380448247015c07840cd8e9614cc23c848d04b1018e307893c80af110406680570bb60fda02ec1f3041a081c14b80a5036610041fd838d00ba045c031836100fe10c445a84210ffd047e2ed869b0f52064408f83830da2048c3b883650859048e32e83e1012503364ba80570bb604943d480cc823f0a5c2ed821902f606ec0f1859280bb1f040f4812b0e460f4c129805c819b17a40b985e9024a015c2ed869b053a24ec1c687710322054c0bf80930bce00ec6ea405d8d121802012c025040e22340db40258c1a00941068168804b00940dd405780ba260c02b811f00cf183c3744057847217a42f18e990bd2178c0b380570906) (ReplayFast.packedGroup 6 0x30400d814d003a23543db80870136105c0528789053201c4256827f026d0076007800b06960064025831b0626030400d814d0412085c0528299095a16dc13f8417026e01ac0294019800a002c1a58003001e006c0a683410032085c05681e68033006c00580c1029a00141a58341001e000c0f484ad053e02cc0ae87b7010e009c20b4005801603041a58003001e006c0a68001000a027c0e0831b003a07a42568299014a082400c401d8b4a155c432400b801e006c005801d000203fc0828703013e04940e0401d8006003c00d814d003e085c00e865f015a219429c827f06821d6a00ec01f04260824007801b007a0074084802e803b00f400e80030016007c10485550a0e003c00d814d0eb6004c09b85570a7216a40114013800605343ad81870025012e00d86590252155c20a403d803a000c005801f04121554283814d064a14bc18e812905f204240098656805f09fc052831b0cb1004e035805300260e8407684590c01008e283801b029a09fc3ad83d5017a155c3df8204803f000c007814d11aa1edc0438013082e1e240368090803b000c007814d041e09a43db808701fe105c009c5af0abe1d6a005c14d01660024170820f01fe071a001c00300160072001c0130006003c00d814d0696030400f82090426085c0528299000e0d040e284ac803f0d2c001800f11aa1edc043855f082e1e240038090803b004c007815d029a040400e8325062602940f08209010e026c01384170ab2078a00ec0dd0251004e18d8072801f0534307801d001e04dc783896d0b1e10e2007c01d0c1e003c09981fb06aa10ac1b580130469003e2968523003a183c00d815d029a0d1c007800b000622f422f833109462114081820501de0bbc05f82a2801f007400f873d041e004c00681290636183c1a3801f0e7a082405282dd003a083c00980170aa61e244d681fd060a14b4291850b003605740a680ab001e0594082827501f20bec14c834b08fa141401789eb00a6028401180ed09c200f40e481ad0f22211c4018e3705ce38f201ec0511f3606b435584430f26122c2f485e7081e0f24025867d11a614344678e91179a2f446d78551097e10fa017c04d08ae00ba00fc12906360c1430783470a5a142c00e8553003605740a6803d022a02ac0f788d50f6e092c1f5840508160cc404880a5108a003c002810702ca0b7414c81b502e60d2c13a82fb002e11f400f804f00a317a40d58e68809f142418587d50fa217a40df859b0916097c7288e531cb615dc72b401f89c2072400f85091f360c2c3e8823b091619fc33e81d10f3a05e41948085107a03f40a486430d46227a00fce191dc2383a00ec5530c1e006c0a68001000e22f400e80d1003e04a4027806d03de0142027c9150e79007e03b885b022d006e0a6801b0a6604ac00ec13700f23c1a00dc01f0cb2053404184970922006c04e8053003a061c076845906a6061403b807900020e841f5805103fa002424e849b08fa0574192820f06ee013c0e480a303d61c643ac8279044e38441e28e0e809f006c00e8185029a020c24b8491013a014400f86590676082405283250012057400381730882199c36a88e2803f053404184970922006c04e801d00ee0144004815d000e05cc238846f10b6083c0fd836f0d8611040db401d829a020c24b8491003602740298051025204dc2ad81ef00fd006e041849d02ba053402780e50302036c02981e10036028400f801d01823c9417d82170d6d036e072801702ba02bc0278083030201340ca87f50936125c06d800302ba05cc0a68217082e16a4432847108de1b0c2204195893a12440ae814d025204dc19d8529034608240b280bd101d0606072804f0006020c24e8491092e05740a688d501fe021c0c0801f018203b429487eb0cb2162c19c847b0546171417d85fe824f06ec075c039089103960278083092e053410787b7010e0604453404f8106124424b849b029a039405680ed010e083c0418491092e126c0a680db01ca02b40768087001a11a424e815d024e030479282ef0702065407582fb06ee1b04220804f089106561968136824f040406e812906760496104812681cb085c46a87b701221e2206dc013000a039406d822107061532072c0050026020c24884970936053405680ed041e021e46a845b0f6d020e0ae8087024a020c1a5880901ca06bc33087c30222195c17c87ed0afe276c26e40878cae05341078ef3010e0a6c0c882690f6e066439b82f482bb07740a6831f0372057409485851152045c104821300ee06541b585690149081632b84a5018107c606e814d11aa03fc03581c71e1e0e0c2fa41eb9f36386c3b68e1e83d316bc2d381e78a7221920f2c1dd07ae05720f1c0dd026d07860a6805304a21eda0e0c14d0cb204a42c285390b5e155c2ac834b00a6037400d875a82bb053441a831f037204a42c285390aae15641a586570f6e0be41458209038202942e3815d0efd0776337814d063207743dc418f807206ea092c65706960be409280811e4a0ce440c40ff80362352041c081029a195c1a5837f0672090407f808282e7053445282d505e60bbc06040e7800230d206bc001073e035c0b9860f01ce389c2ef8e2b0d9202c41c688d7085e116c0c740e791ce15242858943060a039c0e483f50cde1d042f08c930ba638fc183887883bf))) (q (q (ReplayFast.packedGroup 6 0x16bc0184051803e002c016802b008e067c45c80d7006e1122023c00b003e183c002813f036d00c6058805b01d900b602a800b003e0fd403380310002005c30788c5016e02c4016852711be1d4c4f584510412011c34f8088808f183c05a86670b3a27ca018c0030016007c01882090426011c4f586af00a2003402a866709a6210c05d805d01de2624162405d82e2149c0c582b080ab007c00240518016011c00f860f11ae017a023c00b003e02dc002403180060fd430781f7104200c408e805506a20ffc2a4866f080e074c214800c806301b404888c0805b02dc05884df13d5003e2d285a90a5a1e8a005c00f003e388c007801f001500562e5800f003e00c400a8e131c72183c0164015801e007c0188239002a0362018c5cb003e0144785402d8bbe3bc471d400f803e003a009c1d70025007e03280b2801f003c04a807300620c7c182802d0c1e011c0e4801f0e1200942e5894c803f11fc1ec850b0a2a0f9c3268dbd07d6185400f88e91b3500c600788770cd20012016c00f033e183c2e780259de20012007c02d00ba183c03f85d10c6e0094646800f033e07cc0bd8207006211241ca80c30101003e307807f0ba218dc0128c8d00ba38940078081806636f202ec23900fd0096012844900ba00c40ef405d80ce01fa012c0250bc2001c6d34025800200940cf805d0392138c473405d8c1e022c002402580ba130c065807f03e6081c307814b0bba18dc0548113001a055c0618081025e06340124081839201cc4ad83090a2a273c3f9884705ce00cc648405d80fe02a402e80cb00fe043c006407f802a028a015c74b07d200ac24d881f0a4e056c3e2835b09fa0f92034c00900d101ee2e8815280f3173c2e040778322057a03ac5ad062101ce3a08e2c80e30254057406b8966023a032c2e10ba2183c0d08157125e07642fd838513520e4a031cdbd0076388446880f70e79017e058800480a705bc00240518cce0012022c04504d23792022c089119a01146de404f90be3414100818e808b01d401ec03b037500be01e804f037600bc714804500be385c0288e2500a6389a02fc5ad03f2072401781ba80a700046208d7101e6032c337859f007a06ec017803b07da38a46de8937078e0c7c34380d31c5a0a34143813d0e7625ac715872b071a1cb4461887f03e9014671385df120638aa017c673027200ba027cda5102a1dca017c66f039200ec01c8dbd1a0a000c41c83c7063e1a1c00380011ae209d443582ad1b4a3104155837f02a21cec09a802f02c6385c24280d4809b01346f280151c2101360e482691c4a384401d8dbd00061e046b881931c5a09ec70b804b8e121214402403d807a019c6f2403d8c1e01346de8037009634142e2803d10460fd471380af107607e44a185270a3a0d8c2ef8e2b02620514320404d800614cc06f83f508a635c40b6845507d638b470b8e25039212144038652809700ec710860f0c6e37940cd80ae807b076c057402f8cce0a4433381a5191a058401a80cd1c4100a6108892f0165008600380e6803f11fc4038754803b015c01f82aa801f007464683f30c220e7c23181771c5a007c6b8839d1c22003c08d802902e2142c0bf8899053e159c23e80c50c060584010833680530e7c00e861102ee38b400f8d71073a3844007820d0c1e00bc4b68029132a07bc0a78447019e0a54063402f873e0074308801f1ae232341f984630a16148c0bf8899083a0a7c2b3847d0b6e03140b08007022100a6307896d0276053c4ca401f803a32341f980ab0902007c44c88d10a16083430c8170803b000c6b88063003a0fac307820f059605c2007c8d10e7a0c1411c8e250052176c0e4847f0e120f6407a850b04f63c1c6b8800f191a01ec0e640298c1e0aa2013c3ef0035008e0f980350375007e24083a90faa166c182801d003606ec32d801f0cc603a471380990dde024c1338064803f12e47088265055a1a9c715865d0da21afa00ec1c9003606ec02f8e1101d238b424083a90fa2122c713809902de389432987090aee37942fc82750ba222247a5401b803a384400d80ea803b1a6441a8e2c803706cc00d800101561a640538e2c80373794387869903fa1f2471640198bc235d2009c9a90bf5002e2f08e38800b11040b34003803605340078003000a002c2538019025204dc192831b002614e200cc15d0006002c00c81830b7e21341078005007e02bc00b4019800a000c007801b029a197c0e0831b0fe2004e2d480131de617744a281550de1004e0028017000600fc0ae80ae8017000c0ae834b0cae0be400580dd083207c40a180fb02e9002e1a5865705f2000c002803f001e006c0ae814d025204dc1928313063609fc05281e10412103427d88d501fe00a4378809101c61ef40e581f702d6171c3618098800b002c007801b000600140e08313000e050c0a680b902ba061c03585bf1de60202005c003000e057400d8005001e002401f814d000204dc13f875b0016083c0db400b80060574004803f0f6e0eb409681b6800b1e0c19280770251000e007801b029a000c005834b0182001432f8783012e1e6c192838d0cb204a414c852500e212b402985b7082d001600580c10696003c0ae814d000a00640258313063600742d7855f0aae12a43db81e1026e0e6405282fb00250076007800b06960064025831b0626) (ReplayFast.packedGroup 6 0x11fc13c83db12310076307812101163a6200dc001002b1c140034013800e000400980110bc617a400a801b012a39b438289751d32070c74e401b802600143348293078e257401d8974802b004c2f485e312ea329c001868e8027001400385e90bc623cc6e8866910ee23cc2f485e30d9200cc00a8013194d00562f485e31a5a00dc3e64011807e001a000c0070bd2006c00a80250bc606f40028621012a004400089750df6212c4a180130281000600385e9002a006c0128001000e008c00a8621037a174c01389830bd2178c00288151b5a025400880571002314c0e7886f01e600a42d680751d32247c13e88b1116e07b41c5801c8053001c01180150c4206f42e9802713060f5c2f485e3000a3a5c02b880100360094302803b006a0fb44ae8ca707f2034c74c402787ae17a42f1803b006a25740f28ca6804b01646894023802a001c2f185e90cde395200ac0070bc6015c49180230036001c2f185e90029008e00385e30bd206f413a827904ee002400289631d31006e01c80370035007e003803f0015006e00c860f000e01bc003884b0f9900664ba8006802f00e400acd2d0002314c15981468017001c02b80f10016001c00a81bd00a6188200ac0090016001c0108015002e010c30240178012002c01080070c1e00542f485e30e0a18143c585cf02d23a6200ac60f000e240c10f87048017001c02b80f1002a003c0ac80090032005c00d800b003e3a3c4a180210066329c008801280431104003401f800e056474e85150d963a64477844080371e9c0034017802a003c003800b002d0066007800b1a5a003c0038015006e005e6e888f3088100560078007002a112c0078015003200240038057002e183c0de801b000a178c0458e971d32043401b870504061f3200dc00702b21cfa00cc00f0016395200ac00f000e002402b80f1002a09740034015800e188400382770566178c0a34013861a0c5c046401185821b544ac400f8bd2001a005c5e3000d00264c18007800e02cc0038009041e24ba004c007001e002c0048188801f001c170802903b217443d0800f041a0e1400880a5045e072c16883670026159c38e4013802217440ec85030082038412940118ba2004c4d480410339003e4978007800e00542ed801b001606ec011893b0d360a7401c807b0891001e0db8011002a003c003800b0376006c1938835063e18240398433033e00644aa894a8023002c0ea8021002a004404a80730cc6003c00581bb063e0f1c415886b051a028c1c6801f0d7100860058126802b0054007c00f004238e200ac0150035008e0058007037617840be40218bc2001a00dc007001606ec01d895a802b002c0dd8035002a077c0034015803600540038021014609a410787c900e6178400581bb1c3a255471f4021803602ac00a80a300ee064a00dc0070bc2324c0018d74802b002c0dd868f002a20d40d380070bc2042a00ac0070bc2002c0dd81c900e60054010803b12ba00d400d402188fe1e7c4a84015802a002c0dd802101d5005600581bb0392001c01d803912ba1124011847f0c2a111400a8609015e20e40124023801606ec03980070076257401a85e10037002c0dd85110392001c0578c930ae201ac0018e3f0d9635d2003c02f1b7a00b403980270036385c0078e230056002c0dd80071bca02bc18f8663078e21ac146801f00621ae200fc27503fa06b43ca8edf1efa001423e87230231001e00581bb000e083c0d940078036385c00581bb003e35c401187ad0f6211cc2ba8039089200040038c41101a3692011c02b0036385c79a829d04ea176449f80111c22002c0dd802304c63234182877100630e34075402f801600f2016c02d00e23792016c60d0056002c0dd893d0365009e00d8e17009e00b200dc01f1ae2003c711800b0376120400d8e25008a32341f78027121636f200dc3ed0076006c6de401f801606ec00f8003005900ae00581bb0366003c711800b037600ac70b803d1b7a000c6b8801b07da0114712402b801e388c0e4800b0376013c712802b1bca00bc708809500e614443658d710006007a017c1c900fe00ae0278e25001e388c00581bb0bba083c34d87a904ea01cc06484831ae2000c031400f801606ec075802b001e02bc017800f005b002c0d981ba8057003c00581bb1bca00ac708866f005a065c01d8dbd0a4218c4003872d00d100b6007800b037600ec1ce8dbc8057003c6f2800f04b6002c0dd8005006a323408f804c803f00ec6de401587da0004622400f8bc2003c00a80051c2a15c44818e3f003e072403f85d1134a01cc00581bb006a324c01d869b1b7e09d400185730ad9007e00285e1002a385400581bb00fe047c0be4015800a178400785710cde174c71f866f001606ec01d8dbf078e09d43c08073006a324c01c8003089235d4069804b0391003e007800b0cde001441580790b9e17840dd80351926133c3f280ed117e1a3a007c005001e178433388e11ae9003e2f0800502d6199c41580ab0b5a072400581bb0bba3c3414880731c7e385423e870904f603d41848dbf032605f2005c00f003e002c1fa8073002a183c0028047118a3bc42e7813f0116250c0cf850b10020724182802d0bc238940158d70805b38fc6ba802b85ce1f3c329400f801600b401580150c1e0144419853301be003c003896d083a)) (q (ReplayFast.packedGroup 3 0x1a005c01f0007000400a80070882004400580190006005c3474003800e178c001860d0c123a5c4c189551d39005e002800700fa1882009c0d312b9004630280068017000c0054005800a001c001800b12e9001600380050bc6003c001898304ee005a002c0030246001a001c003037a001a001c00700ae200401180070352006c2f485e30026004473680051caa3a6423f827900c2000c6538035003a1be2011c023000e006c2f485e30026004473680051caa007474286ed1d2e07fc653800300763742011c0070022181400385e90bc6004c72a8007003617a42f18005003a3a140118e990962197440e8e968047) (q (ReplayFast.packedGroup 2 0x1c00080050c4100060038003007e015c0788007000600fc004800b0022000c0038021000200fc167400b8016001c2f18019004211ac001801b0016006400a8511000e178c0088095007e015c0de8e9700921b2c01d800d00263a6200ac0070bc6025474e40118452000c03585d50c12002c00c8ef10362) (ReplayFast.packedGroup 0 0x1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31023 : (runProg 6 (evenMask 217) (s31023,get4 s31023 0) p31023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h67 h85 h99 h116 h119
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s31023 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3733,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R Z1116 u21 21),Z5700,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1955,Z6688,Z1955,Z1955⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7538 u99 99),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z353,Z4843,Z353,Z353⟩,⟨Z1333,Z5978,Z1333,Z1333⟩,⟨Z2145,Z6941,Z2145,Z2145⟩,⟨Z2978,(R Z7769 u99 99),Z2978,Z2978⟩⟩,⟨⟨Z594,Z5116,Z594,Z594⟩,⟨(R u96 Z1458 96),Z6201,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2281 112),(R Z7091 u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3155⟩,⟨⟨Z762,Z5304,Z762,Z762⟩,⟨(R u96 Z1644 96),(R Z6436 u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2429 112),Z7255,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3452⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3829,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1140,Z5746,Z1140,Z1140⟩,⟨Z1989,Z6737,Z1989,Z1989⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7597 u99 99),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z392,Z4910,Z392,Z392⟩,⟨Z1354,Z6036,Z1354,Z1354⟩,⟨Z2177,(R Z7001 u99 99),Z2177,Z2177⟩,⟨(R u51 Z3007 51),(R Z7795 u99 99),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z628,Z5164,Z628,Z628⟩,⟨(R u85 Z1510 85),(R Z6260 u99 99),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2328,(R Z7128 u99 99),Z2328,Z2328⟩,Z3206⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5483,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1723,(R Z6534 u99 99),Z1723,Z1723⟩,⟨(R u48 Z2467 48),(R Z7311 u99 99),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3527⟩⟩,⟨⟨⟨Z261,Z3864,Z261,Z261⟩,⟨(R u32 Z1218 32),Z5824,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2039 48),(R Z6809 u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2783,(R Z7627 u119 119),Z2783,Z2783⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5015,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1390,Z6098,Z1390,Z1390⟩,⟨Z2203,Z7039,Z2203,Z2203⟩,(R Z3050 u115 115)⟩,⟨⟨Z676,Z5234,Z676,Z676⟩,⟨(R u96 Z1556 96),Z6310,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2346,(R Z7154 u119 119),Z2346,Z2346⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u51 Z954 51),Z5585,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1818,(R Z6574 u99 99),Z1818,Z1818⟩,⟨(R u112 Z2487 112),Z7421,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3616⟩⟩,⟨⟨⟨Z308,Z4745,Z308,Z308⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5861,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z6886,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2927 113),(R Z7714 u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z545,Z5061,Z545,Z545⟩,⟨(R u32 Z1419 32),Z6142,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2242,(R Z7064 u119 119),Z2242,Z2242⟩,Z3109⟩,⟨⟨Z723,Z5263,Z723,Z723⟩,⟨(R u96 Z1601 96),(R Z6366 u99 99),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2386 112),Z7186,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3394⟩,⟨⟨Z1027,Z5634,Z1027,Z1027⟩,⟨Z1900,(R Z6616 u119 119),Z1900,Z1900⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7484 u119 119),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3759,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u85 Z1124 85),Z5707,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1959,(R Z6700 u119 119),Z1959,Z1959⟩,⟨(R u113 (R u85 Z2714 85) 113),(R Z7548 u119 119),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨Z359,Z4858,Z359,Z359⟩,⟨Z1338,(R Z5996 u99 99),Z1338,Z1338⟩,⟨Z2159,(R Z6950 u99 99),Z2159,Z2159⟩,⟨Z2988,(R Z7774 u99 99),Z2988,Z2988⟩⟩,⟨⟨Z607,Z5137,Z607,Z607⟩,⟨Z1485,Z6216,Z1485,Z1485⟩,⟨Z2292,Z7100,Z2292,Z2292⟩,Z3163⟩,⟨⟨Z770,Z5311,Z770,Z770⟩,⟨(R u96 Z1648 96),Z6448,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2433 112),(R Z7262 u99 99),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3460⟩⟩,⟨⟨⟨Z185,Z3842,Z185,Z185⟩,⟨Z1167,Z5764,Z1167,Z1167⟩,⟨Z1994,(R Z6744 u119 119),Z1994,Z1994⟩,⟨Z2769,(R Z7602 u99 99),Z2769,Z2769⟩⟩,⟨⟨Z405,Z4929,Z405,Z405⟩,⟨Z1358,Z6044,Z1358,Z1358⟩,⟨Z2181,(R Z7006 u99 99),Z2181,Z2181⟩,⟨Z3026,(R Z7813 u119 119),Z3026,Z3026⟩⟩,⟨⟨(R u5 Z638 5),Z5184,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u32 Z1520 32),Z6276,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2334,(R Z7138 u99 99),Z2334,Z2334⟩,Z3211⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5507,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6550,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),(R Z7349 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3534⟩⟩,⟨⟨⟨Z287,Z3872,Z287,Z287⟩,⟨(R u96 Z1232 96),Z5829,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2047 48),Z6815,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u51 Z2792 51),Z7632,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨(R Z511 u66 66),Z5037,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1399,Z6106,Z1399,Z1399⟩,⟨Z2209,Z7046,Z2209,Z2209⟩,(R Z3074 u52 52)⟩,⟨⟨Z695,Z5242,Z695,Z695⟩,⟨(R u96 Z1560 96),Z6320,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2351 48),(R Z7163 u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u67 Z979 67),Z5597,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R Z1843 u52 52),(R (R Z6586 u99 99) u119 119),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7449 u119 119),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3620⟩⟩,⟨⟨⟨Z320,Z4763,Z320,Z320⟩,⟨Z1284,Z5870,Z1284,Z1284⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6893,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2934 113),(R Z7734 u99 99),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u67 Z555 67),Z5065,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u32 Z1430 32),(R Z6156 u119 119),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),Z7071,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z737,Z5267,Z737,Z737⟩,⟨(R u96 Z1605 96),Z6384,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2390 112),(R Z7198 u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3412⟩,⟨⟨(R u116 Z1031 116),Z5649,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6634,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7494,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨Z158,Z3763,Z158,Z158⟩,⟨(R u85 Z1128 85),Z5727,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1968,Z6712,Z1968,Z1968⟩,⟨Z2734,(R Z7579 u99 99),Z2734,Z2734⟩⟩,⟨⟨Z374,Z4878,Z374,Z374⟩,⟨Z1342,(R Z6014 u119 119),Z1342,Z1342⟩,⟨Z2166,Z6966,Z2166,Z2166⟩,⟨Z2993,(R Z7779 u99 99),Z2993,Z2993⟩⟩,⟨⟨Z616,Z5142,Z616,Z616⟩,⟨Z1499,Z6236,Z1499,Z1499⟩,⟨Z2312,Z7118,Z2312,Z2312⟩,Z3177⟩,⟨⟨Z774,Z5362,Z774,Z774⟩,⟨(R u96 Z1652 96),Z6502,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2437 112),Z7270,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3491⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3849,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u85 Z1186 85),Z5795,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2018,Z6749,Z2018,Z2018⟩,⟨Z2775,Z7609,Z2775,Z2775⟩⟩,⟨⟨Z475,Z4950,Z475,Z475⟩,⟨Z1371,Z6062,Z1371,Z1371⟩,⟨Z2185,(R Z7018 u119 119),Z2185,Z2185⟩,⟨Z3032,(R Z7827 u119 119),Z3032,Z3032⟩⟩,⟨⟨Z654,Z5191,Z654,Z654⟩,⟨(R u32 Z1531 32),Z6286,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,(R Z7143 u99 99),Z2338,Z2338⟩,Z3236⟩,⟨⟨Z922,Z5543,Z922,Z922⟩,⟨(R (R Z1760 u66 66) u97 97),Z6558,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2478 112),(R Z7368 u99 99),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3560⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3876,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1241 96),Z5836,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),(R Z6848 u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2807,(R Z7698 u99 99),Z2807,Z2807⟩⟩,⟨⟨Z522,Z5053,Z522,Z522⟩,⟨Z1404,Z6118,Z1404,Z1404⟩,⟨Z2228,Z7051,Z2228,Z2228⟩,(R u116 Z3080 116)⟩,⟨⟨Z705,Z5251,Z705,Z705⟩,⟨(R u32 Z1576 32),Z6332,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2362 48),(R Z7167 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3331⟩,⟨⟨(R Z1014 u52 52),Z5618,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1859,(R Z6591 u99 99),Z1859,Z1859⟩,⟨(R u116 (R u113 Z2552 113) 116),(R (R Z7457 u99 99) u119 119),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3637⟩⟩,⟨⟨⟨Z334,Z4779,Z334,Z334⟩,⟨(R (R Z1305 u73 73) u81 81),Z5934,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2115,Z6898,Z2115,Z2115⟩,⟨Z2942,(R Z7739 u99 99),Z2942,Z2942⟩⟩,⟨⟨Z565,Z5069,Z565,Z565⟩,⟨(R u96 Z1444 96),Z6166,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2260 48),(R Z7078 u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3138⟩,⟨⟨Z741,Z5280,Z741,Z741⟩,⟨(R u32 Z1627 32),(R Z6414 u99 99),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2404 48),(R Z7218 u99 99),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3424⟩,⟨⟨(R u85 Z1077 85),Z5671,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1934,Z6644,Z1934,Z1934⟩,⟨(R u116 Z2671 116),(R Z7522 u99 99),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3823,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1133,Z5737,Z1133,Z1133⟩,⟨Z1972,Z6724,Z1972,Z1972⟩,⟨Z2754,Z7590,Z2754,Z2754⟩⟩,⟨⟨Z380,Z4902,Z380,Z380⟩,⟨Z1349,Z6024,Z1349,Z1349⟩,⟨Z2170,(R Z6983 u99 99),Z2170,Z2170⟩,⟨Z2997,(R (R Z7791 u99 99) u119 119),Z2997,Z2997⟩⟩,⟨⟨Z621,Z5146,Z621,Z621⟩,⟨Z1504,Z6250,Z1504,Z1504⟩,⟨Z2318,Z7123,Z2318,Z2318⟩,Z3182⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5430,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1656 96),(R Z6520 u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2461 48),(R Z7288 u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3510⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3860,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u32 Z1210 32),Z5813,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2028 u99 99) u119 119),(R Z6789 u119 119),(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨Z2779,(R Z7614 u119 119),Z2779,Z2779⟩⟩,⟨⟨Z497,Z4995,Z497,Z497⟩,⟨Z1380,Z6076,Z1380,Z1380⟩,⟨Z2189,(R Z7033 u119 119),Z2189,Z2189⟩,Z3044⟩,⟨⟨(R Z668 u69 69),Z5211,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1546 96),Z6294,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2342,Z7149,Z2342,Z2342⟩,Z3264⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5560,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u51 Z1771 51),(R Z6569 u99 99),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2482 112),(R Z7402 u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3579⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3880,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1247 96),Z5846,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),Z6866,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2866 u52 52),(R Z7703 u99 99),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5057,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1409,(R Z6134 u99 99),Z1409,Z1409⟩,⟨Z2238,(R Z7059 u99 99),Z2238,Z2238⟩,(R u116 Z3093 116)⟩,⟨⟨Z718,Z5258,Z718,Z718⟩,⟨(R u32 Z1580 32),Z6342,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),Z7171,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3339⟩,⟨⟨(R u116 Z1019 116),Z5627,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1873,(R Z6598 u99 99),Z1873,Z1873⟩,⟨(R u113 Z2556 113),(R Z7464 u119 119),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4821,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1316,Z5958,Z1316,Z1316⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6913 u119 119),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2965,(R Z7759 u119 119),Z2965,Z2965⟩⟩,⟨⟨Z588,Z5077,Z588,Z588⟩,⟨(R u96 Z1451 96),Z6190,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2274 112),(R Z7086 u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3151⟩,⟨⟨Z747,Z5293,Z747,Z747⟩,⟨(R u32 Z1633 32),Z6422,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2408 48),(R Z7239 u99 99),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3437⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5692,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1950,(R Z6676 u119 119),Z1950,Z1950⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7534 u99 99),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3735,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R Z1119 u21 21),Z5701,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1956,(R Z6692 u119 119),Z1956,Z1956⟩,⟨(R u116 Z2680 116),(R Z7542 u119 119),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z354,Z4848,Z354,Z354⟩,⟨Z1335,Z5980,Z1335,Z1335⟩,⟨Z2146,(R Z6942 u119 119),Z2146,Z2146⟩,⟨Z2983,(R Z7771 u99 99),Z2983,Z2983⟩⟩,⟨⟨Z595,Z5125,Z595,Z595⟩,⟨Z1463,Z6202,Z1463,Z1463⟩,⟨(R u112 Z2285 112),Z7092,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3156⟩,⟨⟨Z763,Z5305,Z763,Z763⟩,⟨(R u96 Z1645 96),Z6440,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2430 112),(R Z7257 u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3454⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3830,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1141,Z5749,Z1141,Z1141⟩,⟨Z1990,(R Z6739 u99 99),Z1990,Z1990⟩,⟨Z2763,(R Z7598 u99 99),Z2763,Z2763⟩⟩,⟨⟨Z400,Z4915,Z400,Z400⟩,⟨Z1355,Z6038,Z1355,Z1355⟩,⟨Z2178,(R Z7002 u99 99),Z2178,Z2178⟩,⟨(R u51 Z3008 51),(R Z7799 u119 119),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R u5 Z632 5),Z5167,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨Z1511,Z6264,Z1511,Z1511⟩,⟨Z2330,(R Z7133 u119 119),Z2330,Z2330⟩,Z3207⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5497,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6536 u99 99),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),(R Z7316 u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3528⟩⟩,⟨⟨⟨Z262,Z3866,Z262,Z262⟩,⟨(R u32 Z1219 32),Z5826,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2041 48),Z6810,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2784,(R Z7628 u119 119),Z2784,Z2784⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5028,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1395,Z6100,Z1395,Z1395⟩,⟨Z2204,Z7042,Z2204,Z2204⟩,(R Z3051 u115 115)⟩,⟨⟨Z678,Z5236,Z678,Z678⟩,⟨(R u96 Z1557 96),(R Z6314 u99 99),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2347,Z7155,Z2347,Z2347⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z967,Z5586,Z967,Z967⟩,⟨Z1819,(R Z6576 u99 99),Z1819,Z1819⟩,⟨(R u113 Z2507 113),(R Z7435 u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3617⟩⟩,⟨⟨⟨Z309,Z4751,Z309,Z309⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5862,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2083,Z6887,Z2083,Z2083⟩,⟨(R u113 Z2928 113),(R Z7727 u119 119),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u67 Z546 67),Z5062,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u32 Z1420 32),Z6150,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2243 48),Z7065,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3115⟩,⟨⟨Z724,Z5264,Z724,Z724⟩,⟨(R u96 Z1602 96),(R Z6368 u99 99),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2387 112),Z7192,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3395⟩,⟨⟨(R u116 Z1028 116),Z5636,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6620,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z7485 u119 119),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3760,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u85 Z1125 85),Z5712,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1960,Z6704,Z1960,Z1960⟩,⟨(R u113 Z2724 113),(R Z7561 u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z360,Z4862,Z360,Z360⟩,⟨Z1339,Z6002,Z1339,Z1339⟩,⟨Z2162,(R Z6955 u119 119),Z2162,Z2162⟩,⟨Z2989,(R Z7775 u99 99),Z2989,Z2989⟩⟩,⟨⟨Z612,Z5138,Z612,Z612⟩,⟨(R Z1487 u21 21),Z6222,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2295,(R Z7103 u119 119),Z2295,Z2295⟩,Z3165⟩,⟨⟨Z771,Z5312,Z771,Z771⟩,⟨(R u96 Z1649 96),Z6494,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2434 112),(R Z7263 u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3462⟩⟩,⟨⟨⟨Z186,Z3845,Z186,Z186⟩,⟨(R u85 Z1175 85),Z5767,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1996,Z6745,Z1996,Z1996⟩,⟨Z2770,(R Z7603 u99 99),Z2770,Z2770⟩⟩,⟨⟨Z459,Z4930,Z459,Z459⟩,⟨Z1359,Z6050,Z1359,Z1359⟩,⟨Z2182,(R Z7007 u99 99),Z2182,Z2182⟩,⟨Z3028,(R Z7814 u119 119),Z3028,Z3028⟩⟩,⟨⟨(R Z641 u9 9),Z5185,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u32 Z1521 32),(R Z6280 u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2335,(R Z7140 u99 99),Z2335,Z2335⟩,Z3222⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5508,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1749,Z6552,Z1749,Z1749⟩,⟨(R u112 Z2475 112),(R Z7362 u99 99),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3553⟩⟩,⟨⟨⟨Z288,Z3873,Z288,Z288⟩,⟨(R u96 Z1235 96),Z5830,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2048 48),Z6816,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2795,(R Z7688 u99 99),Z2795,Z2795⟩⟩,⟨⟨Z512,Z5040,Z512,Z512⟩,⟨Z1400,Z6108,Z1400,Z1400⟩,⟨Z2218,Z7048,Z2218,Z2218⟩,Z3075⟩,⟨⟨Z697,Z5246,Z697,Z697⟩,⟨(R u96 Z1561 96),Z6322,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2352 48),Z7164,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3318⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5603,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1844 u52 52),(R (R Z6588 u99 99) u119 119),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7453 u99 99),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3632⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4772,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5871,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6894,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2936 113),(R Z7736 u99 99),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u67 Z556 67),Z5066,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u32 Z1431 32),Z6158,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2254 48),(R Z7073 u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z738,Z5269,Z738,Z738⟩,⟨(R u96 Z1606 96),(R Z6388 u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2401,Z7199,Z2401,Z2401⟩,Z3413⟩,⟨⟨(R u116 Z1035 116),Z5651,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1924,Z6636,Z1924,Z1924⟩,⟨(R u116 Z2668 116),(R Z7497 u119 119),(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨Z159,Z3764,Z159,Z159⟩,⟨(R u85 Z1129 85),Z5730,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1969,Z6713,Z1969,Z1969⟩,⟨Z2748,Z7581,Z2748,Z2748⟩⟩,⟨⟨Z377,Z4888,Z377,Z377⟩,⟨Z1343,(R Z6016 u119 119),Z1343,Z1343⟩,⟨Z2167,(R Z6967 u119 119),Z2167,Z2167⟩,⟨Z2994,(R Z7780 u99 99),Z2994,Z2994⟩⟩,⟨⟨Z617,Z5143,Z617,Z617⟩,⟨(R u85 Z1500 85),Z6240,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2313,(R Z7119 u99 99),Z2313,Z2313⟩,Z3179⟩,⟨⟨Z775,Z5368,Z775,Z775⟩,⟨(R u96 Z1653 96),Z6504,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2456 48),(R Z7274 u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3493⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3854,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u85 Z1188 85),Z5801,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2024 u99 99) u119 119),Z6761,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨Z2776,Z7610,Z2776,Z2776⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4984,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1374,(R Z6066 u99 99),Z1374,Z1374⟩,⟨Z2186,(R Z7027 u119 119),Z2186,Z2186⟩,⟨Z3035,(R Z7828 u119 119),Z3035,Z3035⟩⟩,⟨⟨Z660,Z5197,Z660,Z660⟩,⟨(R u32 Z1532 32),Z6288,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2339,(R Z7144 u99 99),Z2339,Z2339⟩,Z3260⟩,⟨⟨Z927,Z5547,Z927,Z927⟩,⟨(R (R Z1761 u66 66) u97 97),Z6560,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2479 112),(R Z7373 u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3561⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3877,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1242 96),Z5837,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),(R (R Z6852 u99 99) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2840,(R Z7700 u99 99),Z2840,Z2840⟩⟩,⟨⟨Z531,Z5054,Z531,Z531⟩,⟨Z1406,Z6126,Z1406,Z1406⟩,⟨Z2231,Z7053,Z2231,Z2231⟩,(R u116 Z3086 116)⟩,⟨⟨Z706,Z5252,Z706,Z706⟩,⟨(R u32 Z1577 32),(R Z6334 u119 119),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2363 48),(R Z7168 u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3333⟩,⟨⟨(R Z1015 u52 52),Z5623,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1860 116),(R Z6592 u99 99),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2553 113),(R Z7458 u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3639⟩⟩,⟨⟨⟨Z335,Z4783,Z335,Z335⟩,⟨(R (R Z1306 u73 73) u81 81),Z5942,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2121,Z6900,Z2121,Z2121⟩,⟨Z2946,(R Z7740 u99 99),Z2946,Z2946⟩⟩,⟨⟨Z567,Z5070,Z567,Z567⟩,⟨(R u96 Z1445 96),Z6172,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2261 48),Z7079,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3141⟩,⟨⟨Z742,Z5284,Z742,Z742⟩,⟨(R u32 Z1628 32),(R Z6416 u99 99),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2405 48),Z7219,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3430⟩,⟨⟨(R u85 Z1083 85),Z5679,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1943,Z6648,Z1943,Z1943⟩,⟨(R u116 Z2672 116),(R Z7527 u119 119),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z3826,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1134,Z5743,Z1134,Z1134⟩,⟨Z1974,(R Z6727 u119 119),Z1974,Z1974⟩,⟨(R (R Z2755 u50 50) u53 53),Z7592,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z382,Z4903,Z382,Z382⟩,⟨Z1350,Z6026,Z1350,Z1350⟩,⟨Z2171,(R Z6988 u119 119),Z2171,Z2171⟩,⟨Z2998,(R (R Z7792 u99 99) u119 119),Z2998,Z2998⟩⟩,⟨⟨Z622,Z5147,Z622,Z622⟩,⟨(R u85 Z1506 85),Z6252,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2319,(R Z7124 u119 119),Z2319,Z2319⟩,Z3184⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5453,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1657 96),Z6522,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2462 48),Z7294,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3512⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3861,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u32 Z1212 32),Z5815,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2032 48),Z6793,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2780,Z7616,Z2780,Z2780⟩⟩,⟨⟨Z498,Z5001,Z498,Z498⟩,⟨Z1385,Z6084,Z1385,Z1385⟩,⟨Z2191,Z7034,Z2191,Z2191⟩,(R Z3046 u115 115)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5217,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1547 96),Z6298,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2343,Z7150,Z2343,Z2343⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5561,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u51 Z1773 51),(R Z6570 u99 99),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2483 112),(R Z7407 u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3589⟩⟩,⟨⟨⟨Z300,Z3881,Z300,Z300⟩,⟨Z1254,Z5849,Z1254,Z1254⟩,⟨(R u112 Z2071 112),(R Z6879 u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2890 u119 119),(R Z7704 u99 99),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5058,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1411,(R Z6136 u99 99),Z1411,Z1411⟩,⟨(R Z2239 u99 99),Z7060,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3101⟩,⟨⟨Z719,Z5259,Z719,Z719⟩,⟨(R u32 Z1582 32),Z6346,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2377 112),Z7172,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3341⟩,⟨⟨(R u116 Z1022 116),Z5630,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u5 Z1880 5),(R Z6600 u99 99),(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨(R u113 Z2557 113),(R Z7470 u119 119),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4831,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1317,Z5960,Z1317,Z1317⟩,⟨(R (R Z2135 u73 73) u97 97),Z6917,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7763 u119 119),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z590,Z5083,Z590,Z590⟩,⟨(R u96 Z1452 96),Z6194,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2275 112),Z7087,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3152⟩,⟨⟨Z748,Z5297,Z748,Z748⟩,⟨(R u32 Z1636 32),Z6424,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2410 48),Z7246,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3439⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5693,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1951,Z6680,Z1951,Z1951⟩,⟨(R u116 (R Z2676 u115 115) 116),(R (R Z7535 u99 99) u119 119),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3756,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1121,Z5704,Z1121,Z1121⟩,⟨Z1957,(R Z6696 u119 119),Z1957,Z1957⟩,⟨(R u113 Z2712 113),Z7543,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z356,Z4854,Z356,Z356⟩,⟨Z1336,Z5986,Z1336,Z1336⟩,⟨Z2156,Z6943,Z2156,Z2156⟩,⟨Z2984,(R (R Z7772 u99 99) u119 119),Z2984,Z2984⟩⟩,⟨⟨Z605,Z5127,Z605,Z605⟩,⟨Z1466,Z6203,Z1466,Z1466⟩,⟨(R u112 Z2286 112),(R Z7098 u99 99),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3157⟩,⟨⟨Z764,Z5306,Z764,Z764⟩,⟨(R u96 Z1646 96),Z6442,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2431 112),(R Z7258 u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3455⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3831,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1147,Z5751,Z1147,Z1147⟩,⟨Z1992,Z6740,Z1992,Z1992⟩,⟨Z2764,(R Z7600 u99 99),Z2764,Z2764⟩⟩,⟨⟨Z403,Z4916,Z403,Z403⟩,⟨Z1356,Z6040,Z1356,Z1356⟩,⟨Z2179,(R Z7004 u99 99),Z2179,Z2179⟩,⟨Z3009,(R Z7808 u119 119),Z3009,Z3009⟩⟩,⟨⟨(R u5 Z633 5),Z5177,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u85 Z1512 85),Z6268,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2331,Z7135,Z2331,Z2331⟩,Z3208⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5501,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6538,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2472 112),(R Z7323 u99 99),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3531⟩⟩,⟨⟨⟨Z263,Z3868,Z263,Z263⟩,⟨(R u32 Z1221 32),Z5827,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2044 48),Z6813,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2785,(R Z7629 u119 119),Z2785,Z2785⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5030,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1396,Z6102,Z1396,Z1396⟩,⟨Z2205,(R Z7044 u99 99),Z2205,Z2205⟩,Z3052⟩,⟨⟨Z680,Z5239,Z680,Z680⟩,⟨(R u96 Z1558 96),(R Z6316 u99 99),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2349 48),Z7156,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u67 Z968 67),Z5591,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1822,(R Z6582 u99 99),Z1822,Z1822⟩,⟨(R u113 Z2508 113),(R Z7440 u119 119),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3618⟩⟩,⟨⟨⟨Z310,Z4754,Z310,Z310⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5865,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2084,Z6888,Z2084,Z2084⟩,⟨(R u113 Z2930 113),(R Z7728 u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u67 Z547 67),Z5063,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u32 Z1425 32),Z6152,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2247 48),Z7066,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3121⟩,⟨⟨Z735,Z5265,Z735,Z735⟩,⟨(R u96 Z1603 96),Z6370,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2388 112),(R Z7193 u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3397⟩,⟨⟨Z1029,Z5637,Z1029,Z1029⟩,⟨(R (R Z1920 u69 69) u97 97),Z6624,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7492 u99 99),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u99 99),Z3761,(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,⟨(R u85 Z1126 85),Z5720,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1963,Z6708,Z1963,Z1963⟩,⟨(R u113 (R u85 Z2725 85) 113),(R Z7562 u119 119),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨Z366,Z4863,Z366,Z366⟩,⟨Z1340,Z6004,Z1340,Z1340⟩,⟨Z2164,(R Z6962 u99 99),Z2164,Z2164⟩,⟨Z2990,(R Z7777 u99 99),Z2990,Z2990⟩⟩,⟨⟨Z613,Z5139,Z613,Z613⟩,⟨(R u85 Z1497 85),Z6224,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2307,Z7104,Z2307,Z2307⟩,Z3175⟩,⟨⟨Z772,Z5339,Z772,Z772⟩,⟨(R u96 Z1650 96),(R Z6498 u99 99),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2435 112),(R Z7268 u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3488⟩⟩,⟨⟨⟨Z187,Z3847,Z187,Z187⟩,⟨(R u85 Z1177 85),Z5785,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1997,Z6746,Z1997,Z1997⟩,⟨Z2771,(R Z7604 u99 99),Z2771,Z2771⟩⟩,⟨⟨Z471,Z4931,Z471,Z471⟩,⟨Z1360,Z6052,Z1360,Z1360⟩,⟨Z2183,(R Z7008 u99 99),Z2183,Z2183⟩,⟨Z3029,Z7816,Z3029,Z3029⟩⟩,⟨⟨Z647,Z5186,Z647,Z647⟩,⟨(R u32 Z1522 32),Z6282,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2336,(R (R Z7141 u99 99) u119 119),Z2336,Z2336⟩,Z3228⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5520,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1755,(R Z6554 u119 119),Z1755,Z1755⟩,⟨(R u112 Z2476 112),(R (R Z7366 u99 99) u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3555⟩⟩,⟨⟨⟨Z289,Z3874,Z289,Z289⟩,⟨(R u96 Z1236 96),Z5831,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),(R Z6835 u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2796,(R Z7693 u119 119),Z2796,Z2796⟩⟩,⟨⟨Z518,Z5041,Z518,Z518⟩,⟨Z1401,Z6110,Z1401,Z1401⟩,⟨Z2219,(R Z7049 u119 119),Z2219,Z2219⟩,(R Z3077 u52 52)⟩,⟨⟨Z702,Z5247,Z702,Z702⟩,⟨(R u32 Z1573 32),Z6324,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2360 48),Z7165,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3326⟩,⟨⟨Z989,Z5610,Z989,Z989⟩,⟨(R u116 Z1856 116),(R Z6589 u99 99),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7454 u99 99),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3633⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4773,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R Z1302 u81 81),Z5872,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6896,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2937 113),(R (R Z7737 u99 99) u119 119),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u67 Z558 67),Z5067,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u32 Z1432 32),Z6160,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2255 48),Z7075,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3132⟩,⟨⟨Z739,Z5271,Z739,Z739⟩,⟨(R u96 Z1607 96),Z6392,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2402 48),Z7200,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3418⟩,⟨⟨Z1036,Z5658,Z1036,Z1036⟩,⟨Z1930,(R Z6640 u119 119),Z1930,Z1930⟩,⟨(R u116 Z2669 116),Z7499,(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨Z160,Z3811,Z160,Z160⟩,⟨(R u85 Z1130 85),Z5731,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1970,Z6716,Z1970,Z1970⟩,⟨Z2749,(R Z7584 u119 119),Z2749,Z2749⟩⟩,⟨⟨Z378,Z4892,Z378,Z378⟩,⟨Z1347,Z6020,Z1347,Z1347⟩,⟨Z2168,Z6968,Z2168,Z2168⟩,⟨Z2995,(R Z7781 u99 99),Z2995,Z2995⟩⟩,⟨⟨Z618,Z5144,Z618,Z618⟩,⟨(R u85 Z1501 85),Z6242,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2314,Z7120,Z2314,Z2314⟩,Z3180⟩,⟨⟨Z777,Z5389,Z777,Z777⟩,⟨(R u96 Z1654 96),Z6506,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2457 48),Z7276,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3495⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3858,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R Z1199 u119 119),Z5806,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2025 u99 99),Z6766,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2777,Z7611,Z2777,Z2777⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4985,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1375,Z6070,Z1375,Z1375⟩,⟨Z2187,(R Z7031 u119 119),Z2187,Z2187⟩,⟨Z3037,(R Z7829 u119 119),Z3037,Z3037⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5203,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1534 32),Z6290,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2340,Z7145,Z2340,Z2340⟩,(R Z3261 u119 119)⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5550,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1762 u66 66) u97 97),Z6562,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2480 112),(R Z7392 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3878,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1244 96),Z5841,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),(R Z6859 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2864,(R (R Z7701 u99 99) u119 119),Z2864,Z2864⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5055,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1407,Z6130,Z1407,Z1407⟩,⟨(R Z2236 u99 99),Z7054,(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R u116 Z3087 116)⟩,⟨⟨Z714,Z5253,Z714,Z714⟩,⟨(R u32 Z1578 32),Z6338,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),(R Z7169 u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3335⟩,⟨⟨Z1016,Z5624,Z1016,Z1016⟩,⟨(R Z1866 u99 99),(R Z6594 u99 99),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u113 Z2554 113),(R Z7459 u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3641⟩⟩,⟨⟨⟨Z336,Z4798,Z336,Z336⟩,⟨Z1307,Z5951,Z1307,Z1307⟩,⟨(R (R Z2131 u73 73) u97 97),Z6902,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2958,(R Z7744 u119 119),Z2958,Z2958⟩⟩,⟨⟨Z568,Z5071,Z568,Z568⟩,⟨(R u96 Z1446 96),Z6176,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2269 112),Z7082,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3147⟩,⟨⟨Z743,Z5286,Z743,Z743⟩,⟨(R u32 Z1629 32),Z6418,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2406 48),(R Z7223 u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3433⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5681,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1946,Z6650,Z1946,Z1946⟩,⟨(R u116 Z2673 116),(R Z7531 u99 99),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z3827,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1138,Z5744,Z1138,Z1138⟩,⟨Z1976,Z6731,Z1976,Z1976⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7593 u119 119),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z383,Z4904,Z383,Z383⟩,⟨Z1351,Z6030,Z1351,Z1351⟩,⟨Z2172,(R Z6992 u99 99),Z2172,Z2172⟩,⟨Z2999,(R (R Z7793 u99 99) u119 119),Z2999,Z2999⟩⟩,⟨⟨(R u5 Z626 5),Z5152,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u85 Z1507 85),Z6254,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2326,Z7125,Z2326,Z2326⟩,Z3189⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5459,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1658 96),Z6524,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2465 48),(R Z7298 u99 99),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3514⟩⟩,⟨⟨⟨Z247,Z3862,Z247,Z247⟩,⟨(R u32 Z1215 32),Z5816,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2035 48),(R Z6802 u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2781,Z7617,Z2781,Z2781⟩⟩,⟨⟨Z501,Z5005,Z501,Z501⟩,⟨Z1388,Z6092,Z1388,Z1388⟩,⟨Z2193,Z7037,Z2193,Z2193⟩,(R Z3047 u115 115)⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5225,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1548 96),Z6306,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2344,Z7151,Z2344,Z2344⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z936,Z5579,Z936,Z936⟩,⟨(R u51 Z1782 51),(R Z6571 u99 99),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2484 112),(R Z7414 u99 99),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3613⟩⟩,⟨⟨⟨(R u5 Z302 5),Z3886,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨Z1255,Z5851,Z1255,Z1255⟩,⟨(R u112 Z2073 112),Z6884,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2921 113),(R Z7708 u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u67 Z543 67),Z5059,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨Z1413,Z6138,Z1413,Z1413⟩,⟨(R Z2240 u99 99),Z7061,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3105⟩,⟨⟨Z720,Z5261,Z720,Z720⟩,⟨(R u96 Z1599 96),Z6348,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2378 112),Z7173,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3352⟩,⟨⟨(R u116 Z1024 116),Z5632,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6604,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2558 113),(R Z7479 u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3653⟩⟩,⟨⟨⟨Z346,Z4837,Z346,Z346⟩,⟨Z1327,Z5964,Z1327,Z1327⟩,⟨Z2136,(R Z6937 u99 99),Z2136,Z2136⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7764 u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z591,Z5097,Z591,Z591⟩,⟨(R u96 Z1456 96),(R Z6198 u99 99),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2279 112),Z7088,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3153⟩,⟨⟨Z749,Z5298,Z749,Z749⟩,⟨(R u32 Z1642 32),Z6432,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2411 48),(R Z7248 u99 99),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3445⟩,⟨⟨Z1095,Z5696,Z1095,Z1095⟩,⟨Z1953,Z6684,Z1953,Z1953⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z7536 u99 99),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3758,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u85 Z1122 85),Z5706,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1958,(R Z6698 u119 119),Z1958,Z1958⟩,⟨(R u113 Z2713 113),Z7545,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z357,Z4857,Z357,Z357⟩,⟨Z1337,(R Z5994 u99 99),Z1337,Z1337⟩,⟨Z2158,Z6945,Z2158,Z2158⟩,⟨Z2985,(R Z7773 u99 99),Z2985,Z2985⟩⟩,⟨⟨Z606,Z5133,Z606,Z606⟩,⟨Z1482,Z6206,Z1482,Z1482⟩,⟨(R u112 Z2287 112),Z7099,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3158⟩,⟨⟨Z765,Z5309,Z765,Z765⟩,⟨(R u96 Z1647 96),Z6444,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2432 112),(R (R Z7261 u99 99) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3456⟩⟩,⟨⟨⟨Z184,Z3832,Z184,Z184⟩,⟨Z1148,Z5760,Z1148,Z1148⟩,⟨Z1993,Z6743,Z1993,Z1993⟩,⟨Z2768,(R (R Z7601 u99 99) u119 119),Z2768,Z2768⟩⟩,⟨⟨Z404,Z4926,Z404,Z404⟩,⟨Z1357,Z6042,Z1357,Z1357⟩,⟨Z2180,(R (R Z7005 u99 99) u119 119),Z2180,Z2180⟩,⟨(R u51 Z3019 51),(R Z7812 u119 119),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z634,Z5183,Z634,Z634⟩,⟨Z1515,Z6274,Z1515,Z1515⟩,⟨Z2332,(R Z7137 u99 99),Z2332,Z2332⟩,Z3210⟩,⟨⟨Z883,Z5505,Z883,Z883⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6542,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),(R Z7328 u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3533⟩⟩,⟨⟨⟨Z267,Z3869,Z267,Z267⟩,⟨(R u96 Z1229 96),Z5828,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2045 48),(R Z6814 u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2786,Z7630,Z2786,Z2786⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5036,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1397,Z6104,Z1397,Z1397⟩,⟨Z2208,Z7045,Z2208,Z2208⟩,Z3068⟩,⟨⟨Z694,Z5240,Z694,Z694⟩,⟨(R u96 Z1559 96),Z6318,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2350 48),Z7157,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u67 Z970 67),Z5592,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R Z1839 u52 52),(R Z6584 u99 99),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u113 Z2515 113),(R Z7444 u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u5 Z315 5),Z4757,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨Z1281,Z5867,Z1281,Z1281⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6892 u99 99),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u113 Z2933 113),(R Z7733 u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z548,Z5064,Z548,Z548⟩,⟨(R u32 Z1426 32),(R Z6154 u119 119),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),Z7068,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R (R Z3126 u53 53) u57 57)⟩,⟨⟨Z736,Z5266,Z736,Z736⟩,⟨(R u96 Z1604 96),Z6374,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2389 112),Z7195,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3399⟩,⟨⟨(R u116 Z1030 116),Z5648,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1922 u69 69) u97 97),Z6628,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7493,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨(R u85 Z1127 85),Z5724,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1966,Z6710,Z1966,Z1966⟩,⟨(R u113 (R u85 Z2726 85) 113),Z7578,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨Z372,Z4875,Z372,Z372⟩,⟨Z1341,Z6012,Z1341,Z1341⟩,⟨Z2165,Z6963,Z2165,Z2165⟩,⟨Z2992,(R (R Z7778 u99 99) u119 119),Z2992,Z2992⟩⟩,⟨⟨Z614,Z5141,Z614,Z614⟩,⟨Z1498,Z6230,Z1498,Z1498⟩,⟨Z2310,Z7105,Z2310,Z2310⟩,Z3176⟩,⟨⟨Z773,Z5345,Z773,Z773⟩,⟨(R u96 Z1651 96),(R Z6500 u99 99),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2436 112),Z7269,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3489⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3848,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u85 Z1185 85),Z5791,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2007,Z6747,Z2007,Z2007⟩,⟨Z2774,(R Z7608 u119 119),Z2774,Z2774⟩⟩,⟨⟨Z472,Z4932,Z472,Z472⟩,⟨Z1363,Z6058,Z1363,Z1363⟩,⟨Z2184,(R Z7012 u119 119),Z2184,Z2184⟩,⟨Z3031,(R Z7823 u119 119),Z3031,Z3031⟩⟩,⟨⟨Z648,Z5189,Z648,Z648⟩,⟨(R u32 Z1523 32),Z6284,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2337,(R Z7142 u99 99),Z2337,Z2337⟩,Z3234⟩,⟨⟨Z920,Z5531,Z920,Z920⟩,⟨(R Z1759 u97 97),(R Z6556 u119 119),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2477 112),(R Z7367 u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3559⟩⟩,⟨⟨⟨Z293,Z3875,Z293,Z293⟩,⟨(R u96 Z1238 96),Z5834,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),Z6845,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2797,(R Z7697 u99 99),Z2797,Z2797⟩⟩,⟨⟨Z519,Z5044,Z519,Z519⟩,⟨Z1402,Z6114,Z1402,Z1402⟩,⟨Z2227,Z7050,Z2227,Z2227⟩,(R Z3078 u52 52)⟩,⟨⟨Z704,Z5250,Z704,Z704⟩,⟨(R u32 Z1575 32),Z6330,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),Z7166,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3328⟩,⟨⟨Z992,Z5617,Z992,Z992⟩,⟨(R u116 Z1858 116),(R Z6590 u99 99),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7456 u99 99),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3635⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4778,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5879,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2110,(R Z6897 u119 119),Z2110,Z2110⟩,⟨(R u113 Z2939 113),(R Z7738 u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z561 u73 73),Z5068,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1440 96),Z6162,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2259 48),Z7077,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3133⟩,⟨⟨Z740,Z5272,Z740,Z740⟩,⟨(R u96 Z1608 96),Z6406,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2403 48),(R Z7206 u99 99),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3420⟩,⟨⟨(R u85 Z1070 85),Z5666,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1931,Z6642,Z1931,Z1931⟩,⟨(R u116 Z2670 116),(R Z7513 u99 99),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨Z161,Z3813,Z161,Z161⟩,⟨(R u85 Z1131 85),Z5733,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1971,Z6718,Z1971,Z1971⟩,⟨Z2750,(R Z7588 u99 99),Z2750,Z2750⟩⟩,⟨⟨Z379,Z4900,Z379,Z379⟩,⟨Z1348,Z6022,Z1348,Z1348⟩,⟨Z2169,Z6969,Z2169,Z2169⟩,⟨Z2996,(R (R Z7787 u99 99) u119 119),Z2996,Z2996⟩⟩,⟨⟨(R u5 Z620 5),Z5145,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u85 Z1503 85),Z6244,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2315,Z7121,Z2315,Z2315⟩,Z3181⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5414,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1655 96),Z6516,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2458 48),(R Z7287 u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3496⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3859,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u32 Z1209 32),Z5810,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2027 u119 119),Z6776,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2778,Z7613,Z2778,Z2778⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4989,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1376,Z6074,Z1376,Z1376⟩,⟨Z2188,(R Z7032 u119 119),Z2188,Z2188⟩,Z3041⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5207,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1535 32),Z6292,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2341,(R Z7148 u119 119),Z2341,Z2341⟩,(R Z3262 u119 119)⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5558,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1763 u66 66) u97 97),Z6566,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2481 112),(R Z7393 u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3879,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1245 96),Z5842,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),(R Z6865 u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2865 u52 52),(R Z7702 u99 99),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5056,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1408,Z6132,Z1408,Z1408⟩,⟨(R Z2237 u99 99),Z7057,(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u116 Z3092 116)⟩,⟨⟨Z715,Z5257,Z715,Z715⟩,⟨(R u32 Z1579 32),Z6340,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),Z7170,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3337⟩,⟨⟨Z1017,Z5625,Z1017,Z1017⟩,⟨Z1871,(R Z6596 u99 99),Z1871,Z1871⟩,⟨(R u113 Z2555 113),(R Z7460 u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4812,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1315,Z5956,Z1315,Z1315⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6908 u99 99),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2959,(R Z7750 u119 119),Z2959,Z2959⟩⟩,⟨⟨Z586,Z5072,Z586,Z586⟩,⟨(R u96 Z1450 96),Z6184,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2273 112),Z7085,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3150⟩,⟨⟨Z746,Z5287,Z746,Z746⟩,⟨(R u32 Z1632 32),Z6420,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2407 48),Z7225,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3434⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5686,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1948,Z6652,Z1948,Z1948⟩,⟨(R u116 Z2674 116),(R Z7532 u99 99),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u67 Z174 67),Z3828,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1139,Z5745,Z1139,Z1139⟩,⟨Z1977,Z6734,Z1977,Z1977⟩,⟨(R (R Z2757 u50 50) u53 53),Z7596,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z391,Z4909,Z391,Z391⟩,⟨Z1353,Z6034,Z1353,Z1353⟩,⟨Z2176,(R Z6997 u119 119),Z2176,Z2176⟩,⟨(R u51 Z3004 51),(R Z7794 u99 99),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u5 Z627 5),Z5160,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u85 Z1509 85),(R Z6258 u99 99),(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2327,Z7126,Z2327,Z2327⟩,Z3205⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5480,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1712,Z6528,Z1712,Z1712⟩,⟨(R u48 Z2466 48),(R Z7303 u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3515⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3863,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u32 Z1216 32),Z5823,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2038 48),Z6807,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2782,(R Z7623 u119 119),Z2782,Z2782⟩⟩,⟨⟨Z504,Z5007,Z504,Z504⟩,⟨Z1389,Z6094,Z1389,Z1389⟩,⟨Z2202,Z7038,Z2202,Z2202⟩,(R Z3049 u115 115)⟩,⟨⟨Z671,Z5230,Z671,Z671⟩,⟨(R u96 Z1549 96),Z6308,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2345,Z7153,Z2345,Z2345⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u51 Z945 51),Z5583,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6572 u99 99),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2485 112),(R Z7419 u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3615⟩⟩,⟨⟨⟨(R u5 Z304 5),Z4734,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5859,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2074 112),Z6885,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2924 113),Z7709,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z544,Z5060,Z544,Z544⟩,⟨(R u32 Z1418 32),Z6140,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2241 u99 99),Z7063,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3108⟩,⟨⟨Z721,Z5262,Z721,Z721⟩,⟨(R u96 Z1600 96),Z6362,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2385 112),(R Z7179 u99 99),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3393⟩,⟨⟨(R u116 Z1025 116),Z5633,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1899,Z6612,Z1899,Z1899⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7483 u119 119),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3654⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4841,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1330,Z5970,Z1330,Z1330⟩,⟨Z2144,Z6939,Z2144,Z2144⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7765 u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z593,Z5107,Z593,Z593⟩,⟨(R u96 Z1457 96),(R Z6200 u99 99),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2280 112),Z7090,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3154⟩,⟨⟨Z761,Z5303,Z761,Z761⟩,⟨(R u96 Z1643 96),(R Z6434 u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2428 112),(R Z7253 u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3451⟩,⟨⟨Z1114,Z5697,Z1114,Z1114⟩,⟨Z1954,Z6686,Z1954,Z1954⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z7537 u99 99),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3715⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31023 ok31023)
