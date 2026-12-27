import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s20836 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 129753513033766) (lf 1138823) (lf 1138823)) (lf 16174686377) (lf 12765696389844770185290) (lf 3375457)) (node (node (lf 7600770206283894702214) (lf 134156391448686) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 12819325103) (lf 7449960491) (lf 9224011622776840503304)) (node (lf 30239724216359) (lf 8560262142083443769480) (lf 1684415537923154006) (lf 129751768203276)) (node (lf 103915460059301) (lf 131406606491847) (lf 3178761) (lf 91270471270436))) (node (node (node (lf 92919001325703) (lf 137450362978346) (lf 92919001325703) (lf 92919001325703)) (lf 65425170161703) (lf 14832853149) (lf 3178861)) (node (node (lf 936845489248256136) (lf 9003083075740035301450) (lf 936845489248256136) (lf 936845489248256136)) (lf 104466222612656) (lf 138554573168812) (lf 7305658325498614562824)) (node (lf 22542605918217) (lf 1679437) (lf 136905641238745) (lf 130851279847436)) (node (lf 8707709976289488486540) (lf 14027432137) (lf 3178789) (lf 108863060230186))) (node (node (node (lf 13624270987) (lf 9003083058147849257002) (lf 13624270987) (lf 13624270987)) (lf 12416524441) (lf 14967038111) (lf 3277175)) (node (lf 102265185861770) (lf 179225630408775) (lf 131957436039342) (lf 134149546344456)) (node (lf 128104447385737) (lf 130305886871693) (lf 17114816699) (lf 108861181181966)) (node (lf 97318524510351) (lf 14832804037) (lf 3473717) (lf 137452107808836))) (node (node (node (lf 918828891648401546) (lf 137452242026566) (lf 918828891648401546) (lf 918828891648401546)) (lf 4094074909) (lf 1621357445551554600) (lf 9298077839840896450600)) (node (lf 14966841503) (lf 57729259970569) (lf 2023669) (lf 9224434961141814099976)) (node (lf 95669055742090) (lf 43435743043599) (lf 140204578824383) (lf 129751902421006)) (node (lf 8781442908838841073806) (lf 5973401685) (lf 3293511) (lf 137455329034356)))) (node (node (node (node (lf 13355786375) (lf 8781532975879558823974) (lf 13355786375) (lf 13355786375)) (lf 64325524299813) (lf 138003676356811) (lf 3514795)) (node (node (lf 7600842271574514024582) (lf 137455329034356) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 12819292319) (lf 1941613) (lf 111059801817096)) (node (lf 100617059377319) (lf 58829979623499) (lf 16712130775) (lf 7453223273088327909388)) (node (lf 130304812884139) (lf 8781650092566125297806) (lf 3195149) (lf 130852890460196))) (node (node (node (lf 110512261243017) (lf 9002902914162754109482) (lf 110512261243017) (lf 110512261243017)) (lf 135252682408119) (lf 16980353229) (lf 3244399)) (node (lf 14295670941) (lf 1459212463857270853) (lf 62129856929839) (lf 7305676339897124077576)) (node (lf 57728185999369) (lf 59929625469003) (lf 1121530463204868280) (lf 7305793435686459179020)) (node (lf 26941189349415) (lf 14027399313) (lf 3326245) (lf 137450362978346))) (node (node (node (lf 42334217707533) (lf 127556503011396) (lf 42334217707533) (lf 42334217707533)) (lf 1414197357364871227) (lf 1585318752055656528) (lf 3277179)) (node (lf 119859250970762) (lf 113812943986823) (lf 62129856946281) (lf 7453367386077380771848)) (node (lf 8560118009301034123400) (lf 121509793800333) (lf 2072701) (lf 134149948997646)) (node (lf 131403519221903) (lf 1761367) (lf 3408193) (lf 137452242026566))) (node (node (node (lf 43433863553039) (lf 134153975529546) (lf 43433863553039) (lf 43433863553039)) (lf 12685058221) (lf 136904835670185) (lf 7231754255613330292744)) (node (lf 29140078370853) (lf 119310502125765) (lf 2007157) (lf 78074720927756)) (node (lf 26941055131685) (lf 61028197523471) (lf 140204310257855) (lf 137448483930126)) (node (lf 3288719405) (lf 16711885015) (lf 3195211) (lf 8781397866791225835556)))) (node (node (node (node (lf 891803995215036551) (lf 107763548586026) (lf 891803995215036551) (lf 891803995215036551)) (lf 134702591025317) (lf 1126021967399051466) (lf 3228003)) (node (node (lf 10035389090457605750792) (lf 9224416980828165046342) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 17114325151) (lf 13429788193594314408012) (lf 134149546344456)) (node (lf 819750800968704134) (lf 1486246157188972619) (lf 17114783927) (lf 7453250294686092181516)) (node (lf 130304007577741) (lf 5436465225) (lf 3162383) (lf 108862791794726))) (node (node (node (lf 900812294652502150) (lf 8781559999676346351658) (lf 900812294652502150) (lf 900812294652502150)) (lf 3825639465) (lf 6376054863) (lf 3375473)) (node (lf 14228553884) (lf 117111747322053) (lf 13503584177088541573166) (lf 9076563770976462258184)) (node (lf 128104447402149) (lf 114912724082885) (lf 13946306041455445885018) (lf 8781541968785162420236)) (node (lf 34637770743847) (lf 745557) (lf 3326247) (lf 1900648))) (node (node (node (lf 112709673787531) (lf 135253084520516) (lf 112709673787531) (lf 112709673787531)) (lf 12819325099) (lf 1810649) (lf 3506559)) (node (lf 1548445) (lf 117661570228358) (lf 132507192107217) (lf 9224263824355973709832)) (node (lf 58827026571307) (lf 8707800064226900869260) (lf 1139548161054572732) (lf 91268994875406)) (node (lf 105015105904783) (lf 7986667591) (lf 3195205) (lf 134153975529546))) (node (node (node (lf 87420906365063) (lf 130857453863016) (lf 87420906365063) (lf 87420906365063)) (lf 9298010295745849426076) (lf 136355079848104) (lf 9002641686692668473352)) (node (lf 1315079681447624741) (lf 128107668906183) (lf 1675407238955171892) (lf 8707502790911056789516)) (node (lf 59926403964965) (lf 114912858300559) (lf 3187075) (lf 8707773007988211138574)) (node (lf 11879702701) (lf 14564368537) (lf 3342667) (lf 111061680865316)))) (node (node (node (node (lf 1188989886728962057) (lf 129753781469226) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 16443154597) (lf 8389369885) (lf 3178857)) (node (node (lf 97316510998665) (lf 9003056054142271029322) (lf 97316510998665) (lf 97316510998665)) (lf 1564849) (lf 139104396091597) (lf 90169080578056)) (node (lf 100067236438150) (lf 119860593524939) (lf 66528440295481) (lf 108861046964236)) (node (lf 130304812884109) (lf 14027448525) (lf 3490065) (lf 134151559610406))) (node (node (node (lf 11476770955) (lf 9003056036550084984874) (lf 11476770955) (lf 11476770955)) (lf 16711622839) (lf 17114587355) (lf 3178869)) (node (lf 14564139161) (lf 14228750533) (lf 132507191861423) (lf 111059801817096)) (node (lf 97318121808009) (lf 130305886871749) (lf 140204713140443) (lf 8707908114877520871436)) (node (lf 61027123585067) (lf 7852433477) (lf 3260715) (lf 2015350))) (node (node (node (lf 112711552868493) (lf 129755660517446) (lf 112711552868493) (lf 112711552868493)) (lf 1126004373065261226) (lf 2900074) (lf 7527028273677414498334)) (node (lf 1302559) (lf 57729259987013) (lf 1085498367919587504) (lf 9076707886164538376200)) (node (lf 102816082665643) (lf 1695823) (lf 14093884496544365527102) (lf 107761669537806)) (node (lf 131404458746023) (lf 122060287959238) (lf 3162439) (lf 137454523727976))) (node (node (node (lf 96217938911367) (lf 130857722298476) (lf 96217938911367) (lf 96217938911367)) (lf 4228309023) (lf 7315742795) (lf 7305550239107557474312)) (node (lf 11544101029) (lf 128107668906181) (lf 139104664330421) (lf 107761535320076)) (node (lf 59926403915789) (lf 113813078204559) (lf 3350935) (lf 8781713106670514438158)) (node (lf 11879686313) (lf 1794139) (lf 3293523) (lf 93469628776486))))) (node (node (node (node (node (lf 1130630) (lf 130853024677926) (lf 1130630) (lf 1130630)) (lf 16174686353) (lf 138003542139083) (lf 3408225)) (node (node (lf 7600842263877932630150) (lf 135255903092846) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12819325087) (lf 8255266891) (lf 93467615510536)) (node (lf 161631296618535) (lf 8560262142083443753096) (lf 1684412239320891446) (lf 130851279847436)) (node (lf 95119232770189) (lf 131405532684431) (lf 3211529) (lf 1343524))) (node (node (node (lf 110511187370119) (lf 9224254835848416624682) (lf 110511187370119) (lf 110511187370119)) (lf 135802102669479) (lf 14832804045) (lf 3244397)) (node (node (lf 936845489248239752) (lf 9224444004624952574026) (lf 936845489248239752) (lf 936845489248239752)) (lf 1613893) (lf 131957301805228) (lf 9224119709167897591816)) (node (lf 57727112241189) (lf 59928820162635) (lf 136905641238713) (lf 134149814779916)) (node (lf 8707709974640019669132) (lf 16174948557) (lf 3195173) (lf 111062083518506))) (node (node (node (lf 1400971) (lf 9224443987032766529578) (lf 1400971) (lf 1400971)) (lf 16711622825) (lf 17114587343) (lf 3187075)) (node (lf 119857371906186) (lf 179226167279687) (lf 1144046262788145326) (lf 135249057988616)) (node (lf 128104984289417) (lf 130306155323589) (lf 140204578660539) (lf 111060204470286)) (node (lf 131403519221931) (lf 16443482325) (lf 3359035) (lf 111063962566726))) (node (node (node (lf 918828892453707914) (lf 127556905664586) (lf 918828892453707914) (lf 918828892453707914)) (lf 12685107381) (lf 1621361843598065704) (lf 5239505895649074839560)) (node (lf 122608365592719) (lf 57730333745161) (lf 2056437) (lf 9224443968341068857352)) (node (lf 102266125508746) (lf 61029271330891) (lf 140204578693311) (lf 130851414065166)) (node (lf 8781505959783715651726) (lf 5973401673) (lf 3342663) (lf 137455463252086)))) (node (node (node (node (lf 11208351879) (lf 7453376409769309945894) (lf 11208351879) (lf 11208351879)) (lf 1387141674337476644) (lf 14967070923) (lf 3539297)) (node (node (lf 1187857) (lf 137455463252086) (lf 1187857) (lf 1187857)) (lf 17114325175) (lf 68727060930637) (lf 127552476479496)) (node (lf 96218610196615) (lf 1486237360290627659) (lf 16712130743) (lf 91268860657676)) (node (lf 130303739125901) (lf 8781650092566125265038) (lf 3244301) (lf 93469628776486))) (node (node (node (lf 756688309946753158) (lf 9076689890457726533674) (lf 756688309946753158) (lf 756688309946753158)) (lf 3825655861) (lf 14832738461) (lf 3285391)) (node (lf 12080873624) (lf 178125984563269) (lf 69826572574767) (lf 7453250292487068925960)) (node (lf 97318121824421) (lf 59928551710733) (lf 2056315) (lf 8781532961585907662860)) (node (lf 26941189349391) (lf 16174948497) (lf 3162407) (lf 1605700))) (node (node (node (lf 1206988891270283277) (lf 129755526299716) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 12685107371) (lf 1827037) (lf 3416479)) (node (lf 1286173) (lf 117661570236615) (lf 13577312605488510795824) (lf 8560172030501967134728)) (node (lf 8560118009301034107016) (lf 130305886822541) (lf 68727732084845) (lf 135249460641806)) (node (lf 105015105904807) (lf 5973401671) (lf 3473729) (lf 127556905664586))) (node (node (node (lf 1215997190170869775) (lf 135253487173706) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 16980091061) (lf 136355549880520) (lf 7305541231908302716936)) (node (lf 160531650773029) (lf 128106595147973) (lf 66528305913909) (lf 7231763265011608305676)) (node (lf 59926672416811) (lf 100949364644900102929432590) (lf 1148555360443547838) (lf 7305793436785970806798)) (node (lf 3288719401) (lf 14564384921) (lf 3244363) (lf 93469494558756)))) (node (node (node (node (lf 1122313) (lf 108863060230186) (lf 1122313) (lf 1122313)) (lf 16443187381) (lf 6241869901) (lf 3260771)) (node (node (lf 79724190736521) (lf 8781713137456840015942) (lf 79724190736521) (lf 79724190736521)) (lf 1441185969646010416) (lf 13429788193594314407980) (lf 135249057988616)) (node (lf 100067236446375) (lf 120410416455883) (lf 1144050661371592886) (lf 8781415867995595816972)) (node (lf 103915460010125) (lf 7583965263) (lf 3244303) (lf 111061815083046))) (node (node (node (lf 900812294652559497) (lf 9002920928561263624234) (lf 900812294652559497) (lf 900812294652559497)) (lf 12416639157) (lf 6376054815) (lf 3457393)) (node (lf 1253401) (lf 116561924391109) (lf 13503521126143666798638) (lf 9224137723566407106568)) (node (lf 128104984289447) (lf 130306155323595) (lf 13946297033705294348346) (lf 9002902897670079692812)) (node (lf 25841409253391) (lf 745559) (lf 3162411) (lf 1933420))) (node (node (node (lf 95118293049483) (lf 137452107808836) (lf 95118293049483) (lf 95118293049483)) (lf 138001528610987) (lf 1810641) (lf 7895981161854204739600)) (node (lf 1810589) (lf 1646665) (lf 132507192107185) (lf 8707773004689676255240)) (node (lf 1342130966160048171) (lf 8707854109071898132620) (lf 1139548160517701820) (lf 7231871352502177021966)) (node (lf 131404458746027) (lf 12618104422856315822150) (lf 3227973) (lf 137452510462026))) (node (node (node (lf 96216999387271) (lf 134155988795496) (lf 96216999387271) (lf 96216999387271)) (lf 4228341815) (lf 1117024664621220008) (lf 9224002615577585745928)) (node (lf 99517413531813) (lf 128106595147913) (lf 16980582645) (lf 9002650696090946486284)) (node (lf 59927477723179) (lf 131405666967751) (lf 3219847) (lf 9002920913168100835342)) (node (lf 11879702697) (lf 16711885001) (lf 3457359) (lf 129753378816036)))) (node (node (node (node (lf 84122371432583) (lf 130853293113386) (lf 84122371432583) (lf 84122371432583)) (lf 1098981675520925860) (lf 14832853205) (lf 3211625)) (node (node (lf 114908697043081) (lf 8781713139655863271498) (lf 114908697043081) (lf 114908697043081)) (lf 1548473) (lf 132507057627309) (lf 7231862342004387381256)) (node (lf 1384489) (lf 113263389532298) (lf 136905775554793) (lf 111060070252556)) (node (lf 6936768500368374268044) (lf 14027448521) (lf 3375389) (lf 135251071254566))) (node (node (node (lf 13624254603) (lf 9224416965435002257450) (lf 13624254603) (lf 13624254603)) (lf 12416622761) (lf 14967070879) (lf 3277173)) (node (lf 118759605084296) (lf 1630279) (lf 140203773255855) (lf 127552476479496)) (node (lf 128104984289445) (lf 112713566560397) (lf 16980599003) (lf 91268994875406)) (node (lf 61026049810447) (lf 14564368581) (lf 3309867) (lf 2048122))) (node (node (node (lf 112711552966797) (lf 130855172161606) (lf 112711552966797) (lf 112711552966797)) (lf 4094124085) (lf 1908841) (lf 7527082322370501181480)) (node (lf 157236471513119) (lf 40136939708425) (lf 1085498367919390896) (lf 9224281838754483224584)) (node (lf 96218878664843) (lf 44535523139655) (lf 14093884494345342271550) (lf 108861181181966)) (node (lf 131403384938639) (lf 135254830153943) (lf 3211591) (lf 135255768875116))) (node (node (node (lf 113810124955783) (lf 134156257230956) (lf 113810124955783) (lf 113810124955783)) (lf 8523341879) (lf 7315742763) (lf 7453124191697502322696)) (node (lf 12080971941) (lf 119310502109321) (lf 1135043461982617780) (lf 108861046964236)) (node (lf 97318390292645) (lf 131406606491851) (lf 3482023) (lf 9224434964440348983310)) (node (lf 11879686289) (lf 6241869899) (lf 3473751) (lf 107763280150566))))) (node (node (node (node (node (lf 9597689991) (lf 137450094542886) (lf 9597689991) (lf 9597689991)) (lf 1482805) (lf 14832853195) (lf 3473761)) (node (node (lf 7600842271574581174410) (lf 137454926381166) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 17114325179) (lf 8255266859) (lf 1114120)) (node (lf 161631833489447) (lf 1663051) (lf 1684415537855774774) (lf 137448349712396)) (node (lf 130303739125925) (lf 131406606491791) (lf 3293449) (lf 107763145932836))) (node (node (node (lf 110512261111943) (lf 8560181056392919564330) (lf 110512261111943) (lf 110512261111943)) (lf 135802505322663) (lf 16980353237) (lf 3342701)) (node (node (lf 14295474329) (lf 9224444023316650246252) (lf 14295474329) (lf 14295474329)) (lf 46734412161093) (lf 138554371571884) (lf 93467615510536)) (node (lf 57727112241161) (lf 59928551710789) (lf 1121531563521802424) (lf 135249326424076)) (node (lf 8707709976289488437388) (lf 14027432081) (lf 3227941) (lf 127554758180906))) (node (node (node (lf 1663115) (lf 108864805060676) (lf 1663115) (lf 1663115)) (lf 16711622809) (lf 14966972575) (lf 3219847)) (node (lf 119859250970780) (lf 179226167328839) (lf 139654017433774) (lf 137448081276936)) (node (lf 128105521160329) (lf 114912724033677) (lf 16846119099) (lf 129751902421006)) (node (lf 97318524477583) (lf 16443416773) (lf 3350935) (lf 129755660517446))) (node (node (node (lf 918828892453732493) (lf 129755928952906) (lf 918828892453732493) (lf 918828892453732493)) (lf 12685107373) (lf 136905372803273) (lf 76974940848136)) (node (lf 122058542669966) (lf 99135164195684672269221896) (lf 2056439) (lf 6124958620587021942796)) (node (lf 102266259726474) (lf 61028197556239) (lf 140204310388959) (lf 134149948997646)) (node (lf 8781505959783715618958) (lf 14564384981) (lf 3457353) (lf 91270471270436)))) (node (node (node (node (lf 13355835527) (lf 8781541983078813581350) (lf 13355835527) (lf 13355835527)) (lf 1387172460931514421) (lf 16846151899) (lf 3162467)) (node (node (lf 9346855575561) (lf 8560181070686570725444) (lf 9346855575561) (lf 9346855575561)) (lf 12819226783) (lf 62129722466349) (lf 129751499767816)) (node (lf 100616656707719) (lf 1486246156383649867) (lf 136905775308983) (lf 7231871351402665394188)) (node (lf 97318390243469) (lf 1712209) (lf 3293453) (lf 1359910))) (node (node (node (lf 900803498022609030) (lf 9224263843047671382058) (lf 900803498022609030) (lf 900803498022609030)) (lf 3825655849) (lf 6376087631) (lf 3309935)) (node (lf 14228357272) (lf 178126521434181) (lf 62129856700463) (lf 8560054936911655288840)) (node (lf 101716168335525) (lf 44535388872717) (lf 68727731871803) (lf 7453376395475658784780)) (node (lf 61026184060971) (lf 6107619413) (lf 3211559) (lf 1622086))) (node (node (node (lf 1207006484530069517) (lf 130855037943876) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 138001394393259) (lf 1827033) (lf 3359103)) (node (lf 156136825651229) (lf 113263121064070) (lf 13577312605488242360368) (lf 8560181037701221892104)) (node (lf 1400875) (lf 8707854109071898132676) (lf 139105067245805) (lf 137448483930126)) (node (lf 96218744414351) (lf 7986683991) (lf 3522881) (lf 129755928952906))) (node (node (node (lf 1216014783430656015) (lf 137452510462026) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 12684992669) (lf 136355549880488) (lf 7453115184498247565320)) (node (lf 160532187643941) (lf 110514274869385) (lf 1675407239156768852) (lf 7305550241306580729868)) (node (lf 33538124898341) (lf 114912858300615) (lf 1148555359906676926) (lf 8781532962685419290638)) (node (lf 7583703087) (lf 14564368585) (lf 3260747) (lf 107763145932836)))) (node (node (node (node (lf 40134926016521) (lf 111062083518506) (lf 40134926016521) (lf 40134926016521)) (lf 12685058213) (lf 6241869853) (lf 3309923)) (node (node (lf 97316511015053) (lf 9224434995226674561094) (lf 97316511015053) (lf 97316511015053)) (lf 1564861) (lf 13429734148749316948012) (lf 137448081276936)) (node (lf 95668787273862) (lf 113813212455051) (lf 2039929) (lf 9224137725765430362124)) (node (lf 130304812884133) (lf 7583965261) (lf 3293455) (lf 127554489745446))) (node (node (node (lf 9597722763) (lf 9224281857446180896810) (lf 9597722763) (lf 9597722763)) (lf 12416639145) (lf 14967070935) (lf 3482023)) (node (lf 12416393353) (lf 13691846853) (lf 13503584176538449985582) (lf 107761266884616)) (node (lf 128105521160359) (lf 114912724082829) (lf 13946306040904549089338) (lf 9224263826554996965388)) (node (lf 61026049810471) (lf 185823505596500) (lf 3195179) (lf 1949806))) (node (node (node (lf 112710479093899) (lf 111063962566726) (lf 112710479093899) (lf 112710479093899)) (lf 16845889723) (lf 1777873) (lf 8043555114444149587984)) (node (lf 14832345229) (lf 44535120453701) (lf 132507192074449) (lf 8781559980984648679432)) (node (lf 1342130966965354539) (lf 8707854107422429315212) (lf 1139544861982818492) (lf 93468018163726)) (node (lf 131403384971407) (lf 135804250415303) (lf 3293509) (lf 129757942218856))) (node (node (node (lf 113809185431687) (lf 135255500439656) (lf 113809185431687) (lf 113809185431687)) (lf 4228341807) (lf 7449976939) (lf 78074452492296)) (node (lf 98967590600869) (lf 128107132035269) (lf 16712114357) (lf 93467883945996)) (node (lf 59926403964941) (lf 122609439695047) (lf 3252619) (lf 9224281842053018107918)) (node (lf 11879702673) (lf 14564270233) (lf 3162451) (lf 8560172045895129923620)))) (node (node (node (node (lf 92918464454791) (lf 134151828045866) (lf 92918464454791) (lf 92918464454791)) (lf 1499191) (lf 14832853197) (lf 3228009)) (node (node (lf 936828446616682632) (lf 9076861044835752968266) (lf 936828446616682632) (lf 936828446616682632)) (lf 1548465) (lf 139104127393965) (lf 91268592222216)) (node (lf 26940786663461) (lf 119860459298954) (lf 136905775456473) (lf 127552744914956)) (node (lf 8707709976289488486564) (lf 16174948559) (lf 3473693) (lf 1392682))) (node (node (node (lf 1171595) (lf 8781713122063677227050) (lf 1171595) (lf 1171595)) (lf 12416622745) (lf 14967038159) (lf 3211639)) (node (lf 14698373277) (lf 47834058006599) (lf 139654084813006) (lf 129751499767816)) (node (lf 101716168319113) (lf 130306960629963) (lf 139105067032763) (lf 93468018163726)) (node (lf 61026049777679) (lf 16443449557) (lf 3326251) (lf 108864805060676))) (node (node (node (lf 774704907479523466) (lf 134153707094086) (lf 774704907479523466) (lf 774704907479523466)) (lf 8389107771) (lf 1621361844068098120) (lf 7527091329569755938856)) (node (lf 12819095695) (lf 57730333745223) (lf 1085498367650955440) (lf 8707908112678497615880)) (node (lf 837765199746654346) (lf 52232104534087) (lf 140204578889967) (lf 111060204470286)) (node (lf 131404458745999) (lf 135254427492550) (lf 3227975) (lf 134156391448686))) (node (node (node (lf 113811198828687) (lf 135255768875116) (lf 113811198828687) (lf 113811198828687)) (lf 8523341871) (lf 8255299691) (lf 8559928836122088685576)) (node (lf 12081004709) (lf 128106595131529) (lf 2023543) (lf 111060070252556)) (node (lf 97318390292621) (lf 122609439694991) (lf 3514795) (lf 9003083042754686468110)) (node (lf 16174686381) (lf 6376087627) (lf 3391835) (lf 108862791794726))))) (node (node (node (node (node (lf 11208302727) (lf 8560172046994641551398) (lf 11208302727) (lf 11208302727)) (lf 64325255864357) (lf 16846135515) (lf 3490145)) (node (node (lf 7600842271574581174406) (lf 135256305746036) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 12819292335) (lf 7181262891) (lf 108860778528776)) (node (lf 161631833538599) (lf 50033081294923) (lf 17114800375) (lf 90169349013516)) (node (lf 103915460059277) (lf 8191291231262545068174) (lf 3178765) (lf 108862657576996))) (node (node (node (lf 110512261177481) (lf 8781541985277836836906) (lf 110512261177481) (lf 110512261177481)) (lf 104465954168998) (lf 14832803997) (lf 3211631)) (node (lf 14295670937) (lf 1459212463857270853) (lf 1957999) (lf 7231889363602151653384)) (node (lf 57727112224777) (lf 42336231399437) (lf 1121531562716496056) (lf 137448349712396)) (node (lf 1433647) (lf 16174948553) (lf 3309861) (lf 130853293113386))) (node (node (node (lf 13624500363) (lf 111063828348996) (lf 13624500363) (lf 13624500363)) (lf 1531963) (lf 17114587295) (lf 3244411)) (node (lf 119859250954378) (lf 118211393167559) (lf 1974385) (lf 7305793433487435923464)) (node (lf 6789194545579406164104) (lf 130306960629957) (lf 1144052860663316666) (lf 130851414065166)) (node (lf 131403519221927) (lf 1098999269854716100) (lf 3375425) (lf 130855172161606))) (node (node (node (lf 1171471) (lf 130855440597066) (lf 1171471) (lf 1171471)) (lf 16980091067) (lf 132506789159081) (lf 76974940848136)) (node (lf 1351717) (lf 114912455614661) (lf 16779231476) (lf 6272532573176966791180)) (node (lf 1417261) (lf 52232104501263) (lf 140204310388927) (lf 135249460641806)) (node (lf 8781505959233624260750) (lf 14564384969) (lf 3162443) (lf 7231871364596804927524)))) (node (node (node (node (lf 13356032135) (lf 8781559997477323096102) (lf 13356032135) (lf 13356032135)) (lf 12416622757) (lf 16846119115) (lf 3195235)) (node (node (lf 10035389090457605750796) (lf 9224263857341322543172) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 17114325167) (lf 68726792233005) (lf 130851011411976)) (node (lf 100617059360903) (lf 1486246157188956235) (lf 17114783959) (lf 93467883945996)) (node (lf 130304007577765) (lf 5436465229) (lf 3326221) (lf 107763280150566))) (node (node (node (lf 900812294115631238) (lf 8707773023381373927466) (lf 900812294115631238) (lf 900812294115631238)) (lf 8120639543) (lf 6376087583) (lf 3342703)) (node (lf 14228553880) (lf 178126521466949) (lf 69826438094895) (lf 9002776794681489833992)) (node (lf 92919941079177) (lf 59928551661581) (lf 69827243499579) (lf 8560181039900245147660)) (node (lf 26941189316623) (lf 712789) (lf 3309863) (lf 1654858))) (node (node (node (lf 1207006484530167821) (lf 134153572876356) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 16845873339) (lf 1827025) (lf 3383707)) (node (lf 1286285) (lf 117661167575174) (lf 132507192107241) (lf 8781541966586139164680)) (node (lf 32438747504683) (lf 8117504253868195217548) (lf 139105067180221) (lf 8781388847497343172622)) (node (lf 131403384971431) (lf 65426915254343) (lf 3178821) (lf 130855440597066))) (node (node (node (lf 1216014783430770703) (lf 129757942218856) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 16980091053) (lf 131957033337000) (lf 8781280757807751200776)) (node (lf 160532187676709) (lf 128107132035271) (lf 1675405039931916340) (lf 8559928838321111941132)) (node (lf 24741897609229) (lf 131405666967755) (lf 1148553160883421374) (lf 9224263827654508593166)) (node (lf 7583703057) (lf 16711885013) (lf 3293515) (lf 108862657576996)))) (node (node (node (node (lf 1188989886728896521) (lf 127554758180906) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 134702859460773) (lf 6241820749) (lf 3342691)) (node (node (lf 114908697059469) (lf 9224444002425929318470) (lf 114908697059469) (lf 114908697059469)) (lf 1564857) (lf 13429788191944845393964) (lf 6272631650169745866760)) (node (lf 100066833784966) (lf 120410282221707) (lf 66528440393833) (lf 107761535320076)) (node (lf 130303739076749) (lf 7583965201) (lf 3457297) (lf 129753513033766))) (node (node (node (lf 1155211) (lf 8781695107665167712298) (lf 1155211) (lf 1155211)) (lf 12416639129) (lf 14967070927) (lf 3506545)) (node (lf 14563877001) (lf 14228717765) (lf 140203907735727) (lf 108860778528776)) (node (lf 128104447402121) (lf 121509793849541) (lf 17114833147) (lf 8707773006888699510796)) (node (lf 34637770743823) (lf 1744981) (lf 3244331) (lf 1998964))) (node (node (node (lf 112711552835723) (lf 127556637229126) (lf 112711552835723) (lf 112711552835723)) (lf 16845856939) (lf 122060556402896) (lf 7527028272577902870556)) (node (lf 14832607389) (lf 48933166964805) (lf 132507192074417) (lf 9002920909869565952008)) (node (lf 1342130966965370923) (lf 8707854109071898083468) (lf 2089087) (lf 8707628892800135020558)) (node (lf 105015105872015) (lf 135804653068487) (lf 3342661) (lf 130857453863016))) (node (node (node (lf 96217938927759) (lf 137454523727976) (lf 96217938927759) (lf 96217938927759)) (lf 4228309039) (lf 8255283307) (lf 78074452492296)) (node (lf 98967590600869) (lf 114912455598217) (lf 16443416757) (lf 1146892)) (node (lf 33538124849165) (lf 131405532717255) (lf 3318163) (lf 8781695092272004923406)) (node (lf 16174686383) (lf 16711884953) (lf 3277139) (lf 8781541981979301953572)))) (node (node (node (node (lf 110510650499207) (lf 135251339690026) (lf 110510650499207) (lf 110510650499207)) (lf 65424767508519) (lf 16980353243) (lf 3309929)) (node (node (lf 936845489248256140) (lf 9224434997425697816650) (lf 936845489248256140) (lf 936845489248256140)) (lf 1515697) (lf 138554573168844) (lf 7231871349203642138632)) (node (lf 31338833174565) (lf 119860593516682) (lf 136905775456441) (lf 129751768203276)) (node (lf 8707655931444491223180) (lf 14027448465) (lf 3359007) (lf 107763548586026))) (node (node (node (lf 11476787339) (lf 9224434979833511772202) (lf 11476787339) (lf 11476787339)) (lf 16711622837) (lf 17114587351) (lf 3252619)) (node (lf 14698373279) (lf 1468220762757857351) (lf 139654084812974) (lf 130851011411976)) (node (lf 128105521160357) (lf 121509793849485) (lf 17114816731) (lf 1163278)) (node (lf 97318524510375) (lf 134705007206597) (lf 3391797) (lf 127556503011396))) (node (node (node (lf 918820095555379338) (lf 135253218738246) (lf 918820095555379338) (lf 918820095555379338)) (lf 4094074925) (lf 1621361844068098088) (lf 7896125290236420390952)) (node (lf 14966579343) (lf 57729259986953) (lf 1085497268139327664) (lf 8781713103371979554824)) (node (lf 102266259734699) (lf 61028197556295) (lf 140204578824415) (lf 127552879132686)) (node (lf 7010555477762724118670) (lf 135254830145734) (lf 3260743) (lf 137454926381166))) (node (node (node (lf 6420178585566483398790) (lf 137454792163436) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12819325111) (lf 7449960523) (lf 9002650693891923230728)) (node (lf 1368103) (lf 7969930299079227113608) (lf 66528440148023) (lf 127552744914956)) (node (lf 130304007577771) (lf 131405532717199) (lf 3547567) (lf 9224443971639603740686)) (node (lf 11879653521) (lf 8255135819) (lf 3318163) (lf 111061815083046))))))
set_option maxRecDepth 524288 in
private def p20836 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22c44598153034e0f444ef89d713aa001c34349df824e03aa4eec9350e65276e10e811893b30abc1d6830e93af003c4eac11513a7046c07549d18b1a16ea4e7c1db0229273616682d305550a4e0a9830d092a069c14949cb85a60d6416649c982a612544e3c1a7098e13024e2c5a70b76263a4e1c23d0541232619288c9061926ee2e9860f092d26b62bc898f81d626360a988ab823619460d381148c97059c07e46458a2e262c31e85028afb15f43284643898e12f231fc3ad0b59122e28b84ed0916117231dc35906190afe15f8639861a0b4c315c321056917d62fa82ae8c4700dc06780c68c370cac18646198aae140230ac9bb098a0fe44c745ff86c20b122e2c0cf01610c5e20e831680430904010458f8b8a163a2c6c5ff0b1916162ff85848bfb192c2fe46118c5618ea307c63f0c45162e31f858a8c1b191430d45838c8a160a302c6430c71180e321861888b3185422c44498c0a1122300c6030891173623e88aa8b6f0fb430045ad890e0c3a2d0c039135915fe023831e8527131c1ac84c084430a4c224857f0b9906a60d487b2843f048c0b8893a835306a422c86110c7e16dc0a9815702d605cc4c68221043e171a0d4c78302e2116430786110c1a191431f86430b5a16dc2d081550352040407541a982e206c40d48105023e03bc12d85c7852609242e185c69383171c14949bf8706003416849bd806a024c03049bb8a8e152424984c7097d2346241848508ee20ba455c48108ea20fa314c48307a20ffc46841e788b222ac31441e183c20a640f349b9864a0aaa4dbc47f061926d616089b38bb6168a49dc93b01d526c6306845892eb00fc4ba49af88fe236a4a8c03f12a126b60c58162928b251416049ab92860aaa4d4c03f02c518d616c85fb87720ab22cac5ff0b2917562ff85d5055d17ce2f986350bf5190631586408c9318ac32449a78012000a4d2c11b11dd268e16289a18bb616d24cfc32511c52676077893b88b224ec2d0499b88ea184a4ccc63f0c51265e32185a101d522e61e888b8932b173c1574647864e0aba2bac5750c8d264e23e88b881e3048c07849918bc20b12309c61308b123c647881048c4f1914313498f86b20c424c6c8f1020d185e30b84589317183c22c49898b6a054a484c4871211261e16c82aa916f116445b82c0930b07ec04f462d88fe12cc18685ef0c59008601080ba87570eac10180a093070e8420e845693030ea404f497f83da132a27cc4f9084b10942a8497d8896113c1a9497b87ce10f44bcc39b08ad25de24e82b8920b06c44824975839a05924a7c94f055918de01c80028c130cec01d805e8b3318dc304859892e70f1415b431788220c5c001497185da0ad24b7c03d11a525b601f800292d70104001464f808225422cbc321093d15ee2bd85968b3f193c2cf4969808e000a31ec6450c79259e10e850492cb022c00b49638076000a4a0c9410559258610c80ab004203ea4afc3c50571256e4ad82aa92bb0bf415a495b928203b24acc03f117d255e003800292ab22dc22c4953843203f246fc45911be0c324a8c00b0005253e4a080ea8c6715ec31945e58c6a17924a6c01d0005252e0a080f892930114001405780ae000a4a3c2c3128b0ab44a1c8c70bb122be45781548ae315c42d080ee9283169c49fc5ff0ba924f615585cf88b2173c49dc6430c1924e60218002926f00f40644935806e000a498c0170b5616063218580925f00f4001464d8886115a300c3a11261156e224855b0c9a1802210c421125d24ce0f881a092630ac417f492f886e115a492c39b086e24a44928457062624b61f682b892570e9c26f49298836107415c45c98b920a4a456c459115a054a493c4c9096524961cd845705d20e1a305c2c90005181e01b805c8aff15fc305420b84e6082a2bec57d0c0e1122491c44d070d1936327864c8417096c11582931246082a2dfc64b0b7d248e2df864b0b9124862348528923f07e413480f3033524761a5819c923709a410d491987da0e841588302922f07642b084c4922b158425f4913801e000a488c20f121f04b407d490b8156242c058490d8482242e1f880ba92130c3446bc8d702a9241e1fa80ba91df116447781028bbb01bc2c9c5dd0c7e164a2e1c64f0b85241626685cb852618cc31a85ca920718fc323490185d60b2a47fc03903060172310c6430c4123de47b82c08bc317fc2f048fd8366055a47dc10301da16f647285aa8af315e42de48cf919e0b022d8c5790b6123e62d882c50af2178a47bc5e10bfe16ba46dc8db08b117ae31f85ea8b5315e42d448f591ca16ca2fac8c70be917e62ff85f88bef18ac2fb48f385d611aa478c45911df16b4322860e91db0ce424f48eb824603b2474c2d90581239e19588e291cb190c2d045878c86161a471c47911c315dc18748df915617aa46ec093000a00d404148db8c2a23662f783109193232415548d78b7617be2ff85ee8aef17bc22c85770c29235601a88d3801a000a468c311058a233e2ed85e8919b0c94465c30f055e23262f388c78c86173a462c0350126020a461c11b020515ce2da85730b5a040a460c035117f001400148bd806a000a45dc325055d22e622c82c5116f183c2edc6450bb522d622c88ad02ad22ce31f85b68aeb15d4458c61108b122be22c88ad8b6e22ae31f8610915316d4453c6450b59) (ReplayFast.packedGroup 6 0x69c24483050de60f4415f835913ba130414984d502ce03e423382b7056a108c49a83528de706a40d385770ffa06cc497875a89170eb4245463f86c20c32245c48b091227243c681b3000600f43a3448b8916069c37988b1116617ac3078a0f08b2178431f876b05861ec416c87aa8ed722c42f58459127e1df4422473387f2259a31fc3d10e5e1ef4153c459127e22c42f589f5054e0d641708687118a1bea153c3250c7e0a9a379c8b10bd6116449f85e10916122407a878d03661ccc37982c30ebe0b643ac473383660f44379c77d0ed5122e24480f509161e32375c3d10585122e49781a91162183c2f588b3034e1224182848b056a0c841868a2305260d641a281670982275407c448b8eee130425f839b14090eb60d481a7075a15dc24486eb0de61ccc0d9848a8c770e74166448b89121bcc27e88b108b217ac49f863b061a0d6416682d105a60bc44dc848b0ed91cce4e688088de70c1428c89f905d610f415b82b508460e641a988bd07111bae0d481a70aee11244fe81b3089222c422c88b30bd6183c49f8a0f0e6613f437983830dd527f645884590bd624fc3fd877d864a270c2d6457782620452224c57708910eb63da848901ea0eb43c64777925608040fe80f8875b06cc1d689cd034e1ddc497876c8eef13f43bb8459116217bc459860f141e1baa3bbc3830de70b344fe82d08dd724d437543ad8366069c37983ad09fa22c42f5830d06b20b3416882e90ec6122e01e808908820f6a1d6c1b3131626c43068605091624bc3bb83ad0ef91bbe19082b9078a1bba379c1a90de6122445888b30bd6183c186829306b2059c16684c101f208044954a23836622c445985eb0c1e283c37446f38656138c4c589b10c1a1814377c003126a00f437983ad0ddd288631189d9027f04fc10780fa943f032c0274753874a2612386c32b064a1c3445e8752943b05d40264a1b82ea1d3a500ca010be12866186848d096518be2bc862e8e671ccc4fa4a1786e6179250ac2390a49284e16d89b88c730d8431c82c0879f0b5c1e782c294230c842d64a0f82ea0cac14949cd864a2732506c2eb056927364fa845906b224fc4e64a0b8b76272e49f85ef0556272c1864a09848614924ebc8e508b9156645884590bd624fc2ac49c387620aba328c09500b9117e0678623015a02c41278255138506a60d48782879b22c44c588b30bd6183c31e815302aa069c1238119043a14142ab84af0956282418843238452044a0d6c5e1058506a60d4845f02e211642f788b10c1e22cc0a984ad02aa06b40dd81b905ca26c4472898b0bb6275c07580ef023608c412d8323079a002c4ff8740879b05c445888b30ca2054a191c32306520f3411049d7834e275a504c3f90a8e15242494a078992118222fc45f0f6a05c445888b30c1e11642f78293064a1eaa099c1c7026604524b3c2470c4518562ca85ba88bf06a430a845b02e214ac4b38459116217bc459860f061a054c0aa8495092e09d40f6839308bd280e17e82b692cf06a430a8a030642262c4b385db001e0ad416982c30f5928162af838694070f2450183d10f59280e00789f8896313244c584591162189c2f788b30c1e12c418781570922155c1fc82470a92151a500c57902a518ae17682b68bcb0b9c166451985d60b3222fc4cd04ba18c42e1824888bb0484075444985d60b341ac862a86c706ec0a942e587fa0d8c188412986520c8c11084490a32179422e845f02520b924ffc35f058912b618684ad092927f626283e70abe0f6a4fdc1b3020d27e617582ce93ef255416149f5864a237a4f9c2b7056a0f9421184568c5718ac18641a983521e324f8c12511dd27be16983b7056d278e45881b31166054a2bec12111dd06a6244852b0351156615783b1061d140e0d9815284f7140c280827b0afa15624eec321060e0ae41db83b4939303d43da478785be0b0a399c359059a0b4c4dc47298606113c1ed463b86560c9449a872a89170c844af40f58f6222c445984590bde262c31e860d0c2a03d44f181a702a605d40b384e301f2046c31d8517126a1c8a1d6c32105720ad41db82d3091503d63c383d113621814458860f116611642f7893f09c627744f7830f061a0eb41ac89c902ce05d449a87290e660a9c28b82e109de03d433549ef86560c9449a872893bb0f444d886051162183c45984590bde262c30689dd061e0c341d68359126a27240b3817501fa1ccc102851709dd2776190832b05720ad41db82d3091627723c3c3c908b217bc16883590f0d27ae11a822893b3093c4f5490f8422243a397c3d1111a1cbc22c893f0bde27624f6c3a5014127ae12a82a08e5f0cac49a872e93d3085407e49e78abe12f23fbc1c70faf04ac08a40f5825e081407a4789851203923c3c3b306211d3e046804c8c2b18543c4800b001e001c3eb898b1362176c472868f13ca1d3c3fb87870bfd27960b889de8f13259c3c4498f82e2263a30ac7b10c2a1e0a3c3c3d10f0d18ee280845f0aae131c246863b0979278e08c8115043a14142ab84c5097e27861ce89d58402137a30ac9b111ca22c430788b308b217bc4c5863d0bb605c40aa8153048e069c4ef89e10c2a259c00580070d0e0b141ac8361098a155c27185010a2e19fa4b3c8b1116605c40a981a7136223944ea4615801e185408c855712cd27864d888e502e2)) (q (ReplayFast.packedGroup 6 0x2b860c18a4715b62b8407e4aeb834e0582574c00102c6058407c8ae381fa18941318ae295c3098c5704ae784ae031a572ca5302c22b8e1408ae183e60a82312c0fd047603e22c7c58f0c492b7e09e80fa95bb0b841554adb8306291c11d80fc95b3003c1664ad7811a005a56ac3a709b92b4e0978acc95a3002c0ed8118959f215c16d8848959b03e4565c26901f52b2609880f8958f003c1684a9583020a7414a815f02c600fc07e80f903ca09ac0988a9486ab011c18d435186aa114c1a84ac5888615b22c8c5810b212ab616d82aa895f110c2574975807e07340058aad12e92b0e0b2826502c12b060df820103fa2afe08a800102c12af60e781608e1b04dc3864abb87ce260a55cc36506212ade021825701912ad60e78a129557003c5554ab3849a058a558c41d069d2aae08a8aab02c9297e0c58a5e955f0cdc1748456955b0454555c161155309fc11a8aa0954f11040724aa5888a0392551c28301c92a860fc826505412a7e4a983c693af275c2d544f984d6126427c82b8953b1284251826b153710a42a844b9873a12e40fb84dc95330b6423082c1152f178430f4a95894a2a4e2508a9187461372547c1cf02ca000408c49e1897e13144f08114951b013400b85830b112a2e45385db058613fc082450d8a1a2852544c3e507b524861218920810700f40414a8788f6054a542c33906352a0e137849d0aa52876271855493a305d450e89d102a52a060e78a2694ff0d2c15a4a7d80720584140816294f7133c53c828f097929e626784c094ef018c02f81fb014129d605880ad047a02ea539c4cf094529c61dc87aa82ff05fc0b049a193420b02537c321096b0d6418d41e783ce12d2536c359058129ae19d895c94d3046c07d4a679316183450340f588f203d22cec25702c515ee2bd859c94cb0ffc4704a63824a040a530c1e7124d28060ba8a0094bf00e40304a5d864e237a52dc00f022d296601b80cf00c5295e16c88b694ab00144974a53808e058a528c04702c9293e01d833b0635293623c88de919f0c844674a4b83b61efa524c00f059d291e0c180f8948b06f44774a43800e04bc0184a41801a0b320b9c173092d28fe30289b0947728ec2504a3d8246040a51dc167064228062438a009473048c07585bd8b7a040a51bc2570b412806500830c946b11f422c4a338902054a518c5e1058128be19082aa945b06f40814a2b87720ed2514c009059d289e0c5803902c128960da8102944700dc4d34a218b9e0ab246cc8d90b75286602388d29427010c12b816493fb0c4c20849db890e237a4eac98b0c1a118a4d5c35f08fe233e467830c915b002c45e488d836a22b23dfc12f0e191ef619088de8e5f00ec1a0831a8e1b001c08a46f382de24ea282c2d90a091b964a182c08a0b26ac16044b185b224f2257c4bb0add112613681a0879b003c08c42e587da0f9416542e3899212540b9c60f116103d60d480f502e61bca153c2d308dd06e645888b30bd626644ea4173826215dc0d384488103022404081f5014505ae1e882c4825304bc08840f58de61b9407a88b1133217ac17183cd025228641af87bd096104a617183cd02e605d40b580f51316183422c85e1116217ac0d481a7037204a4186835f095e21144ed80f5131618f445889dd0a0a1cbc153875a82530b9408a811b025e04a4256c3d113fd0b8e386817501ea22c44ee89fc82530c94246888d0d8e281c1718128879b03d4458860f0bd622cc0a983cd095a0f443dec3250f791c3607a898b0c1a22c430785eb1166054c1e681a7095a0f2408a8325059e046c1698a070f7d1bce37286f30e1912c625888568de703d40da86f28e1b03d445889dd0e1a05d44fec9fd00051c3645889dd0c1e17ac45981530e1a12b2507c35f0619281606e81d701111bbe2c785f08dcb1bbc07a81a9000622c44ee860f0bd622cc01b803d140a059c0ba80f9023604c437281b511dd28160a981a7036a12b42bb832b0dc91bbe07a88b113ba000c377817513fb00dc01e86e88ddf03d4458860f0bd622cc0a984ad13ba26c4302898b0c1a0cac37749dd933217ac45983650376275650c8152901306cc404448f82ce03f41028321091e273615c83b709e127261ce84de93730d6416249a5812a052248ac26903e20a8215fc12f01f10a4e0ec891481eb03d43da41338a2e118a07ac2930de604cc14980f5057e06a44588459116624fc0a9816701f204c40a0869d14261fea15fc1a907a222c422c88b30bd6183c2f085f902a6283c15f816713ba03e42d6813102760fe4510870a82670a4c379813292cf059c4d280f8918b0ee427848c382a6059c46180f890132694224477d8eee080415a876d8746137a379c9a50352112607c8167115904ce0d480f50eda11244fe813302620764379811688931db40d484fd089204c40ec811701f608cc114476d835215dc4fe844988921ff2379c0fb01f208cc13482a081eb122407a878c8a0307f426d448b916211642f585e10c710a4e14987b4875b050407d42938352069c24583ad08b2262c2f0863d05261bcc1e886eb058a0b4c1ac84c50aae140428a847102821a1416d87aa8ed71d6416d86768de70eb42458293034e22c445985eb0c1e283c0d486f306b2130426b87bd0df60c942d683f914411bce4fa8844852711642fc85e11162183c2f588b30352) (q (ReplayFast.packedGroup 6 0x35606a8a76918706d44614c21830603f260fc2ef09b530761508b4f04a205723dfcad30f7e04bc15f811701f607c41438b3d0541306e1c181a2948715dc09880fb148603e260cc3a11655305e59e8914982b0e0c0ed84c0945f0b4c5174c138752017a466c4791199263e23d898e98230a3c25d8ac4924f11d44934c0f82e2054a606c32508f2272a605c9cb0b4d30262078b72980f06cc51e4c0587ae300e1c082d0980311fc22c4bff881e0c725f4c12317d12ff623d881482972f34204840317a1020e1c181db139e2ff40a5808297fb0e0c0ed89cf0106009c1664bcd863e2f3418e4abb850e077a189c31f06360c4c56c8abb158d2fee1ea82ce939307f44e44bf984a605925fbc44d01c929b62c685a691bb29b446e426d84da058a2bac4770aea14ca5fac1fd09bd261e19789868bbb17741604bf388f605525f8c40f063d1b9616d86e497df022c01749c582e2271225ac321096a0b025f6c2d90bc6175c5f5c2c114de261a5f4c0eb15d628f25f3c1a714252f9608c82350229052e0ff814a97c7024c02e48c58a9623125f0cbe110f2120440c4be188ea11ec40d4aad90e211d443746e58dca2ab20a5c115023208d40a54bdf85b60b024a7c3b9129d2f761dd82fb0565224e23b847d11252f6e0e7811897b305f40b14bd7864226525eac2d306b22b62524c2d307922922047c08f08c119f609181210cf92f4e06780ac97a300ec5cf845706da0c6a5e7c453084629da5e6c375173d27b602e89ed00c52e36134819c94bf0d0452f872e8b9f173c5c641c7838e044a5e5c4770b9d2f262c285a68a67152c29945a5892e183c2d24bc78902185a5e2c34d14ed2e7e19a8b9e97870b6c16149eb823227ac08a4b3788a62cdc5954bc1800e045a5dfc00712692ef623a847d0ef52eee0898bb9851a03925dbc47508b12ed60fa80a0956700e45594a81839e2b0a52fc4371502297c1cf838a97671d7424387549763073c08a4af186ee0c7c578831a975f0b6c1564bad8836108c18e4311890e0c425d5c2ad12861baa575c16715d52ea600482f3059d2e9e1928ba3076223825d2c3af05592e8e23c832513292ace0c38ab29743069c2624b9f867e115a5cecabb063d2e6e17283c6973302ec4838b9787d60b2a5cac4871011298623a8a6085c711d41714a6788ea299a0dcc479037127d623c89f4930304bc4c04ae5808e2b92570c28115c12abe1738aae95572aac1e64af595ea0c6a4eec47913b906a623c81a896eb0e645ba408f83de023a5a4c33916912e4e0e58114972306145744b2380762c8a4bac97515a12a2621a8a88971f05d45434b5f839e1312186c48706192d4e01f8b5e96770a445a9492185222cea286c3f312410fa61f4850c8b3b010c2ce4a8388522a0a545ca8b08c52e3617082ac9717011c18e4b89899e11b25bac39b0569023e1cb808f0b322dd25c3c41f0aa12e160f881de9707065c07c44cd83da13325c0c18502bd2dfe4d8860509e12df601d831c895f12bc2a3488d890222325bdc4cf16f214dc24f4b79899e12fa5bbc37f063d2dd60f784ca96e700ec1a0831c96e3146c236459f88ee167a5b7c4e10ad512be27284ae8adf15bc272856c96732ce422b4b6d83e206925b5c16f01d52c7e5ae8b1e96d30b644fb4b67837612042594b6583f6028a5b1c3f1078d2d8619c831c96bf07540b24b5d859e0e6c1684b5b84de2d660f8819a96af0c741cc831e89f3128c27c84a494530bb45144b55876e02c25a9c4470ad52d462408458969f07440e082a0969b0ba415b4b4b88ea26c25a4ca85086e0c725a3c29504a62c2450e4b4585d611ba5a1c13108dd2d060bc80ea967f11f447748d7839e13022dec1210b7a11722cfc54b02e5166e2d6848711ad036e06680db0b3e166a59ec23b0466045a599c2e10a2e0ab45998462810f065c07e4085810a000404341a385e60024166419f833e0a740d1402b806200ac1f383a908ad23a61b488e8941f11fc50743df83de0e5c26643dd87be11341ee4b3b888e039259cc3ed07ca0b3a59bc44b08a60e2259ac195031e0a820c6c18d03260a82599c93f0c3d2cc6020837906350b1e1638b2f92f60ad421182b6965b2b5431d84dc925724ac31d84de9657003c56c82d107ce0c0a25cc1f709722b5456c49cf8016273a4bbc97709f52ca61bf831a964f001c09782bf0f7e1fdc07d81d913022452592c39f086e0e2a591c341032e0182590c12f000e15dc07d82bf1487045c1438233122926060038981047a03ea4c0c02b1302290a58fc303059d2c5658a8b1d963a0d941b48854963b219c1b0885a9637107c2a94b1182f62c4258cc15915912c5e0b18165030205ec0e582a0962b1d8c3ad835f0eb9056e098800101f2056c2bb4b13826208fc07d4b11830204c40ac811304fe03ec11982a0961b060c5864b0f873a12e40b0817b030a137a586c16102c629f45704b0188522c02585c183030a0d5a584c28f050a2942583c3f307de0ada582c28704fe294250eca1d0a8d2c0e023862501fa03e40b1826315c92c06541855304ce058a57fc28b0ad52bf622182850ad52bee0238af506a92be625e84c503ee137a57bc43508ae0f9c1f282b692f725ec21e82b707ca115a57ac2b9063a0ad41f68437083625e2579c3550afe2bc616682d1157710d455d4aef864e0aaa576c1850949) (ReplayFast.packedGroup 6 0x9040a44cf58c4a317c0b049b585be26d44ef4bc99792005a614c59d1852284a679c2a1042a03444854cf1856a0adc1cc8c8699df0cbc4ca4ced864a1c02675c0c31546031a674c037019e188c46a8aa30185339e17782ca99cb11ec0ba88ae99c70d842824a3f8086058c0b08251049628fa670c29d053e086a66fc25716a5337623c8325096130061af8a311801256e170812712b5336e1908bfe99b3178449f8cd7858229be53782aa95cf01142078ae6896b262c25885db09690126093858111ca0122034c5830bb60b7c03482c099ab025c02f4a4d86c2293251fc1bf0541261e51f84ee835b116416f81ac92870b644c389430585334e1f580ac80d301a400b4cd1819e31f21c8c3a9003e02821b5c39106d5333e1208146999b10dc1c44b5b851e15aa2ccc49f16b6128a1efc267054107be1ef859903dd332e12182a08ab709941508253034112ae25583950ab53326100846715a90fde17c82b6848b09141fb80ba96cb008c4834acb88460e8422b4527874a2d92219c1fd09360684565819e872f0fdc122852486d710c41b540db8866036a0f7c39703dd1436234850d09c2149a663c26305020a82662c3ff11b5330e007811514b603ec07c8c17850e305a555c0431555330626784bc997f2a145b08925192d32f65f88a13081e095c2574cbb8a5a0552164c2c907360c025d0c0010636249418e455786762bd229ac9550dd5055e29a81570aae2e824bcc3f312f132e61eb82d0996f1ad416c86b68d43048c34f82d90d4132d656786b50d6e0b6435d4acf959e32ce16f82e110891e6e3c883d10f3532c664382b686e70dcc22b494186960ae2216c94101dd0e3e425832710c90c1e216838f060d07be0f78090986310dc168426d849609b2608c4e51822144a617c39911a30bd415a45df985e2344618847910690c262ff85d90bbe176c46385f713160abc1848a2a91f323e40814b33824a2cca656ccaf0a3224040008cac995f0b9c19882b4995b31dc18f460b86720004542860b056932ae19c82b896ef01045bb4b6580b22d92654c0f9056a126c237498580822d22040c03d01be0202275c09f130a13aa536ca6d0e9d15762ae84c4994f0ffc1874b2980822ca2154c2db055132960c280f8994711fc477461b88f2186a650c4791135327e09089310209327609080ec993705c40b94c9982de117264bc339056932561fc80c28b1316243a74c9385d60ada500c32b03662802648c1750b3d323e0988112991b121c0a94c8b8a0622a44fd436389020d8a46cc8d902a528e60d98a38991306cc0814c8787760f0422b4c85817202ba641c1f9029125ae002896a953310f41ed4a1585b2251a465c327119525fe07d8aa101f91f5e1f98a148c6707fc0514601852e119429384e10a5117f6135855088030e641a7835108521282183c307082618042fe840086d70af41b545c1822a089a275c1f502c112a601c818302b912360bd8139827203e2231c1f9089108be09182d90a0a2a6424682c1128a0e542ec85e30bb6239430185b101da118c082810304be08bc275820d0b8218cc4bf84a913151236282848d1531071600581c50fad32062c2893f00320ab405983b7015d23ee09088fa98bf074c62f4c7f958212fa59ccb3907150f9e023816084db010c13680c087bb0f741ed83e705992afe0958abe8223002c0884abf82f606fc55f41f7850e07dc15049e78702279a63ec05f073e01d453b4c7b899e31e6251849f04de109263bc41b07ca10d422b4c75864e0c3a298c3ff090614c2639c2590506030a31dc2ef0c7611aa638c1f117a131be0d981bd10352bae090845d15d6040a636c21901f531ae1bc8bf088572d5c215835698d3033c4f64c1d807a30725e6c03717992b4e0038ad293a311ec4e847bf800e1efa4c0c29f130130be23d8c2e914b11ec4524bd980722f625ffc04517fd2fc60228bf09893010c624402f812600140174bd181920a340f24bcd97a2102c5e64b9787ea2e5a4c1c2f11305319e06780c098cb08f410d4c6387f203225e8cbcd080a2f42630c4c5161f2c3c25f4c5f83860a8262ec2011255316e19083188093277c024801698b30ddc1684bc1826e2f02586c03916192cc60208379001a2cc2259c4b3054d315e0d3811097d7133c235454d8a9a1282153c5db114e0b04153810297d30c7c29f84bc97270b645f485e1127e2faa569cad3025e0afc0bd8b9298ab06142ce4c5389e6128226dc3a309b52e4e5c982a098a311c426dc20109b5313e1bf8a788a6711dc2994a5f94be2dca5f4c5a70b5e2fa244bcc4f112e12044164c4f890a11f441347a18f4212143e44c4d8b622fa2625c47f09062212624c1890496058a623c19712a531161cf8c4383fe0282620c481090a1f7a61fc51709d930f6243847f103530ee24384830f5130e6267846e854f046c153453d831616845b983410a7a1292259c4c70965020e04184cf182930de5ce8911054130d60d38a789867061455e441f883e127a452c48509022292418c83508fa20c2618cc2f11a220fa44dc89b090611fc452489b913e11f444d4c2f890a121c44f4701864e1c02616cc2d090611f43e74c2d8fa611fc3ef4c2b953a03f2614c167034e28e2613c47511452cc61668b3105a130963108492973b06044f44aab839e2aaa598c379173a2cc2611c3b91101)))) (q (q (ReplayFast.packedGroup 6 0xddc5f845f5877217d45154c5982421a6a613c8110eb206cc3fd4be9824a11825ccc23d17312eb640b86a514c61fe25d0c37714f233042678ae117422d6c29b8be9093e0004199833d059a0bc422b4ba186ee33045d0850f18b12e861bb8cc1099e2b84000831f0636260c2838bea95c30ddc570843918b2000418f4a4985d6292415b4a8d97420ad2524c3771959290628f8145171126b6095812d05410fa60b785a9135908e61f482391a060b3a322c9d5149219123f0c3b90fc126a60468a8c922b07e466545ff87a217fa0f3c47f03cd226e520889b08ee309a0e8cbad07da115a0e0c1c103a2245466389a88df31be467686fc9a77048c0d988ee936726cc3c34bab87722eaa0bfc17f054134e624289b0927705c423d893a9a6f011420780c89a6b0b6c2fd48ab915633ea683c1a719f5302e2d385af15d52dae1938c0b16d50f7e14083de96db08ec663489f830e00e40b1475380b21d4a44ac26f093a2db23bdc77b112a0d8444f409d874a0272682c341165133f60238b7716520dfc5a981d5017e058466bc5270109334e5a4893498cf00dc63342e185c22b5a668c00f059a33f41674cb7878a02ba659c54f094132865ab831d067a115a642c37d08ad31fe0928a2498fb0cec5944c7786f6115a30ac61500d931461ee82d097f70ba45fd4c4d86762ffa317c3650c5d29860de8a60920f16a462644db814e083c48382b688d711c426d846a945b04945164c3798a211aa545c2df024a183454544d789ae11b21a8c35106a6137c2118a02981f04c452d4b2f801e278651482ed0bca2cbc16645e596ea1792184c29913c109e61dc830881b709e406d4b61830234125a4c03719a129962418a64967332cc65b4081889e02024b6c00d12d92c9e0008c7c89f313e407e4af788f6303a565c20f190918061f986008107002c0414a4b94962c9a39bc73715952bce5c8896894830c1465041bf837e31fa1c1c38314812b2e20e8d06950f0fb456548c38902230a4e2c47b138929f655f8c368a4729fc1a581971706332425143a9837e05fa09ac1350a4611b2013c3a9004e310a498cbc70af20d8a25cc4b91a55171e150818d1a1509d6498810283d705c42d385bb01d603bc0aa8a87046207ac10482750b8d0f661ec8c7683c307840fa8a7d03c91b760b886dc887f10f421f84c48eaf05bc0bc8756805b0f94669402b805600b2570c43d087e12f246cc16f1119172e24388d889970f5422b409f8b96132a015c45707d6027c04e81ff005528561dc8a14949b0dfc5f84a19824205bc4544993881a115a4bdc281122924b62288455069d1b2e0fe84dc8d3f1a6c36581230d3d100e21b840306da115a3cbc36913251e5617e8a03075a050405380328f232bec198833715ee25ec2bf478f844a088c150462b867224b464b460b86722a145a4805689df01040068af0896b2be426283ad129607c4107821518be068202bc2b9056a0e6c64340519432011c3058caf16c22d245428cab15e6106c59c402591821cec25a878f00ae1e442778793004a000401c878b0c560b4c15a8051056d18ae1b08487116d009625a878f000618ac3cb8a7f004a2e0a315c8c10e7612d43c784ef0f26015c3c884790c560c84526462b896a1e3c02b879111821cec277879306c20ad416988b689df12d42ab878e896b2c343c58ae10f2600ec4a680030f2e00243c8847b096a1e544a583ad0282059c102847b096a1e5422c88b11362178449f860f0c0a335c169847108de145427a84c70f32125415284ee896b0b6425a40578c5625c417680090006014602b805101fa029c0164ae195c2288c3c84ae191821cec243836113ea11643cb85e1032e0b044a582d90f29253601d8b83129a2c8a2d0c5a115c2289a699c253054134c616f88b69a5f0fbc1fb4711889e1c422b9c1b30ae6140a696c3a9056934ae007811496e307f45b84d29819e181a454ca25115228ca5aac2eb08d60fbc64943a187420fcc17f4aa786ea0db46438cf1155e0ae2317c1bb06c618bc49349fd8b0e231c02782af01962d523fac17119191f9e1468aa68e6f113422889fc8d43049c350471186f62be234dc69b0fea04943f346ad8242048c35647098e221cdc0b8870887b3113c22a83d893ff17a42ed89fe9a4f0cc422b49478772251a692c0cf015526ee197817913760aba691c32114ed348614b829b04b1347e5db836913212a661678a99059901f6222807d177134761d189f29a370cc46434d1999a20c6a662c4831989155e01d855686e70e041b94d1789060d846624d15884e0f1a224c44912150a2608b80fb022a043c07c427f84fe0a2406049e1998e0a34060428b83b2278414581189a2708541504d11825a088c0894d0f85b21baa328c0350ca134363978341032e2c8c1bf83ab0945342e09d80f89a1300dc06447bd86c21ef415c492388aa248a55cc47f1571052e01d814a9a0f10dc1cc84569a0b05ec1508285051e0592681c3f30a49307e2388c1f08d92ea65d48a0312e2068c1f28423087a30bc22b4d018696257267fc295053a077a4fcc361058114664fc851905d633f621e8cf093430d8c1b489a0828f07cc0a3829703bd275628b89d499f705bc6464af386ee2bca519c1b51465305e07d8031014e0ada087c10f182d33e60218ae3830a32940b18ae302c133de62f8a128293) (q (ReplayFast.packedGroup 6 0x157c1cc8386990b0dd43d74c3589ca1d9a4dbc365136d301e16989d497f306f46514bd989ca1ee25e5cc5f17f20a82536c71910261adc42f8d0103522162292c2bb18722fac08d82430a4a29b40814ae786c2176c57382d313f12b9e15d8c3917d6133c1218525054e29b64918c34943311e45e548f990c6301c40a44b386d206f4259472b837a1bee23f857c8ce302ac68a80ae8cd330e448a8bea8977121c0b789e286eb1e0c3348bff06760dd425d87ab17fe0c845f883590dca230434244bb981203fc25d879d0e7e0f8c3d943758cd22fc420783750f5912ee5ff833f081e30245f88ab304ae284c5a38bd9143a12ec0f2437586ea33a2337cbff15ce016c2ce46698f0623e4020866917e22ffc526840f06420ce4337894900f6030c06586710ded1b3e23d86168ce305bc027858d0f662edc3da466f851e1e72334c8f900822fc45ff8a4d051e0d6436788bf0cde204433486b514322132334c72b18ee19a2337c3210dca1bec536866f0902138c4ca83b90ce129b619086e502de223435f46fb86421b9435246cf91f22fc41bc86fb11f20a3c02088bf17e20de45268a6d02de1b3c09088a910b51b3e44686ce94db2fc41bc881293af16a45f648f991f21bda4d1c16f0242275c64448f9851e29b43ce873f09ca2ffc1908bf106b20114207816f0f720f440b589a30bb21ed42c3837b009e032c6754895824223e2147c40f17fe095c509859d112a32f4147854680a301442014a6d97fe0c840228c850f5a0b2c39f89a714d932165f88045081e1eb41ba879d04ae284c5dc80c894db06cc53687210cce12042be4a6d82de236435f8a6d08b9100e642840285c304941704d3f85b63362201c9ff080532b66568c929a5f1c94270872294630da453049a386d2268c51943e382e20f8a0f0c1e102c1014622a82cb00a228c2656caa719592bde0d98af69493048c23d8a489a4f11d430b49258676293c5be89250569332e267859916f504ce1698132998f06d424088ee99770104305493b824624ea642c375081215fa63bc481036a15f262ec00912c531660b78a38982b00fc0ea816098030d7c4d74bab85be30025cbc9070c2d023e24384590bc226c430188e50b02049c16f89e5002e300437989f9011d12b64aa84ac95fb25d45cb4a8f839e2eac53c8b7915fa2a3a467c3c512e60ae416988ce83730d7c0dc49cf87be133c25049b39366277a2f8c5f118e9119e1b28cc48707003c1c18c1508ce273a615c3e9178d0c461af83108c330d64169861897d30d845ef4a0986be33124fbc57917e5189e0068518857b0ffc22c893f0bf217ec46d82bd145516960bc85a501d512ce31384b29307260c4ae49ef87a227dc4f783b481670adc5f58c390776282200cc0b30b0a006245ac48308b217bc45a85ac96ab04944784b45968a23cc5aa8a0896770d7c31449e18012278245ac171197605ca297c3ff133d0a9624186130bee0ffc1e88535076a0a9453241e7836a120c45a88db0a5e079a517cc39145e29ca044cb3b01112f2e192863e976b08146404ba387722e8a5c3c321170d2eae5bc851114f12e8659a8c2a92ef08644a983c512ed2e6608d8b88972f133c0e788d70bca30bc1c34b8782ce29ca5b7c4590bc227ce1e88bc28faf30e43eb8b88805308644b98029196d27362cf854b064227322f2c56516f10b3e1768009059e17941eb89f2952f2a5c375478787a20b7c3c38a97952e04ca50ac3d114292cfe14d890a872f0b6c5d5403180620e5c23844ed8c2213b256fc20f15bd18665f58cc10a2a18624e3c1bd167d17ce1ac89c685ef0bec17b43e388f6278a1b5c3e306d510c614c829d04b10f4e131825886d710c415e836b0be60f4a57fc43d08ad298e0b8816f0e3d23de16f88f714c514462218510930f0ee44c348f595ee23d44f247778eee0ad22c8c59100d90dbe18c836f18ed2bc61d38c9686e30dc4642426f8946127c1378b8689b3325c26c4ae5807632fa570c355124a2e2a541c86d0a9621922a9c3a5176909ae541855304d603f2134c26903412abe5848b6e946334bc5184aa185ce0ad2544caa115c929260b8857289970f5c2654a3185d630da17bc2f708ad27fe19b8d2688070d542018b8a93a310d421e831893070c84532495b830a03f2403c9ff141d1a7e5db8369146117d65b384c709450dde0228405063d0c4e36284770d790b2e1bb83130afe102c4ad869f06ee0c4c2bf83f906aa107419088070546260c16583c90bea1edc2708ae107b62a241d18b9717a60d5a4adc69f06ee0c4c1aa832112d200244038cc70d0a1eec3d887b317962b7234fc377062615fc1aa841d064225a4004880705462e841998b911996115c1728b970d0a1ec43c180af040a256a189c3130f391a6e34d869e900f0ddc022831f080a0c6c20589d10f551a6e34d8c59024e201a189c31306ee2f341728b9717a514462888afe93a30ddc6578a49155e115c16583d506722fa2277c0b1173202b2189c377008a0c4c4e884ef0f19274666387ba89df13bc0d98377008a0c6c1908af10012121434286f7011a27443d98ba113e21ec2277c4ef0e7d119e2338c5c9a7b10e43884be9998e0ddc57083a315f1271e53189c717d1332e226843506060b2a570ccc706ee130425e8ae116b50cf619e833308ad2be657c8b5b0ad6130414c876c998f) (ReplayFast.packedGroup 6 0x24d437d87fb0ea21f94385816f0b560c9c4e585a70b7603bc67d8155046206ac0db825b1382170c53282488df7121c00489350f561bdc37d878298531e74606c043134d2fe624386fa80570bb40048a2900560b32570c21915c100ae21e8a9908aa00aa5eac32714c92f160b7893087d7185c379857902362f12015c3eb08a200aa5e8c32f05c52f166838d2a976711fc23c887881af035c0634ba7920e1ec25c3ca7916b6330254dc487090a21b22ccc5991536128237cc2af19de1be25b6c7d3114711dc3e6483196da20c424088a296f7340c2364b7188fa30ac37b4b6d890a20c25b5c1ff13d92bde2d785bb11852b9e07d8c8301f92b86058846381f6118c07e4823890e120c4114a6d890e11fc2418842949306441c84a3b88f2120c43f462f82ea18ba51ccd1301f928be19389b1118e237c5ea82aa8c8b003c08c8115043a046c3224a1f890e20620abc35902ad282e24386b286a30e8c1a840b392e602ca500cae10569276e19c8c78935f00dc6344309852e0c2226cc331057110a656a84d884d710a413548f9886a30c2014c02918d922ae19c84a4912b253468641f383e62db2018c0e70061143643484e110d5055e242815683d711ec0f544ab8486143213ec27d0955217e1758d1d14191bee19385ab141622aa36ac44f178919a61098b648b2f00fc0b2437595161ae2018c66906ea00c464285970f3a00f445f808f0d09165e2cb87b086eb0dd4334c59718521ec21bac59700620dd43ce87af090e1eb400688bd0f621bdc331c1230de518b627288508bab11fc23c86de8b2f165c2ce81671426069c018825716a60dd452a85d50b7a18b42f4c5ff0d7d1756018859714aa284c0d3825716a60dd42ea86270d6e215437d885a8bab00c42cb84e314aa16740b38a13034e095c5a9803d06ea17a446a862d0cc611fc42686bf11021c8460583b9064e1752331c9b111ca117435a86670ab30c9c2ac462d8b7a1ae2256c47f095917fe23f835f86be0eca2f4c5bd0d6d16d663380711a51165e2cb879d190a121c018803d117e189c34281210f5a16d44d888ef11ca069c1d9845d06b205c453c87b28b6b331c3da45ab890e2daa2cbc7ab0b5600c401e8685190a16d416d879d090e14d42ac8321064e165c09080cf14b2017c0b3808b179211722dac79d090e16d42eec559064a1eca2dac4870062156419083270f5a23546658c770e4116ae52a80308b2f1394392457d807a103406f80c28767262c46d85db07660b1229cc3f90a4b163450f80c689af229c4728aea898f0e3c38f44bb8daa11d4369440189ca21aa0a1c14316e1087e53f834b043d09e633e86f30cc5087e17a8a7683371394361401f94fe0d2c00f805e8097095c509862318ce10345dc40318062066c3af804b18521d52025c3750062012c0cd875d0ec211e410f875e8337012c1ba82791852066c4328a491029012e025873e86171714692834b16c50bc6263862c84f300c43d8404b809600c43d8819b833630a43ce419b890e34ea025c03106ea1d744318c2910c6048c47c88150b5e16ac51c8c59127e23940b3871b01da081452c85c506420d2c1db82af108d00c664280310096066c39f84e50f6611e468a87b88337284c0d380430f6611e43d688ef033604845d48684833711e447781210336269c35a419b88f22e9a025c031190a012c0cd827908f234541f182ef89ca207a13cc8190352139443e41a9890e3452025c031190a012c0cdc7550ec206a461a404b8062321402587b30f3a2bdc0b885b311ca11740cd868480971394025419b97522bdc2dd81a3001224d41ac8c0d14021c5a025c859102606a442f4031990a0dd4018804b09ca0aec13c804304ae284c2ce8c49034e074c0b3866905a6138c0cd8cc105de1d9c3b283d1128e16f43ac82fd0ced0bbe26783610bba2b9c06c85e901920fe429c8597061509e613c87671766138c29a898b05a6229c292427986c2138c57385b50bd209e40d9848702a62e1c186427986c20aec40f881d0bfe0f442f182790b62204429282fd19461a940d3889480971cfc2728375190a00c4267804b0086095c509859d1892074c33487ad13ce0bbc1788457080e034c063419b87360e1c2068445156d012e1ba8c850062133c07f804b09c62d143ce81b30336130453d8cbc83370d6425d8cff197a135c12a828d0802059c0cd85cb006e318a200c4cf14e61284200853b1a1112ee2678b7916f614dc51d404b902606cc243857d0976278c22c88ef14da059c49f811b145e2112018c0310ec6012c3ad84e50ec611fc2568766809711fc4c58617114e16a4025875500862bac4d38676809711fc30b8579036a31dc67d867714461ba2018c04b006117d60218257142631c42ce404b89ca012c24385f50e57345444145f5890e12b43dc404b8f6a03fc23f84ad103e010c12b8a130b3a07c460083f917a100c601884870366012c42d857d09761afc511872080970d94243888d13b622c40b38321133217d2018c4e501fe00c402182571426167451b81a702ce07c40f2828d019203041fc80cb0e56269c02588db11de0d9409086be809711fc39086bf181602342c6804a8e572c544d7885a8063206c40984e30e561a945fc82f30012046c0184d1592aa17fa65ec4cf170a077c2a684d783e60a7c26b8d031871328e5bc8a7916f6))) (q (ReplayFast.packedGroup 6 0x1260218abd15021ebc0e7802b057627040d28ac103f206fc260851102250056015868500921ecc00a87b480931ecc3ce806900561a1402487af057627043da869f176e0b4c2c687b109ce1eec15a832108d6147c51f81670b3e1d3c391404985760b7c09389e50d3e270444288810e4211dc2a589b100921692034c02b013a2ad4177843d00d2161c25788650efe21ba2c3c58709ca21ac3bfc045081e2fc45ff8b5706f60cdc22b865385f233c22c3c4e510e912be23d84590bc205ac1ac8bf10f5d01a616f812700d221ec2728a970fb510f640c881517e22ffc272835906420cec40f870f02d602340bc85d90b0e0132177c6b90d7a1a945f884e508f60d6445c86c2813b00ac15d877f05de0534257886710f22fc45ff8171124a0cc404e84e50e42067c1c58883011a10f41e88652895f005425784e507a21f6a177cae51032206c68f83d105dd2b9619f886510ce347c200c3d1080127ce4f2833f10321a7c40d49e590ca1a7c433477f8d721af435f833f1a4e1a942bc8ae506c51de63bf84770ef1268623d84969323033c53b461987a205ac30c86ea8aab11642f08b2f0f9d14f60ff8d28895f0da44c88b50867f0a3c29e8bff067e2fc42078ab31426095c5a38555095d265e242847b10fd23d642689f3110523261b082db119118564348d35108d01a609389e511ea01a42d1401582e20d8c4d086150b6600544cb4ae582de05c43338ae50d7918561b481bb0c2a0d8a537c2db0bc6175c5378bde925f24bc43b4b2f86d22f7a593cd3f176d00ae015878295bb2f4c63285c4805700ac3d64669878a25cc2e2866917a52aa60e78bb117b62af45548164951b00ec68c4a35935e28460ce8b8d167d277e14f8ce11215270601d833b149e255c4b18b7d164e10dc05e89c1039e29423c3c321140117c61fa830087b7011c65f402b8e7e175450889df07b617c43c3802a8ddf1bbc3a747878f0e1eaa508c9df07b6003c3dd896305961ed40078b70805700ac2eac00f126900ae4ef8a1107b600ac2ea85f1829a003c2f845d593be28441658485029a003c2ea82cb178a1ed2015c02b0dee121451a8a2880570b2c242802b0e2e2f14426402b80562cba4efc9df0f3928a60d5868493bf003c49c402b93be00aa508c3db0f75277e6578a2909960cdc4b8498f88ee11d437143db87b61e0a0f5c93f03d50fae1dc89de87d30c8454643db8f5a138c39f84e507d20f6c1f5800f126a003c3d58bf90ded0fae1f483db0f0e0c140d5800f126a263c1f586c310ea1c94093816f011a334407582d317910fae2438add07d61c740938c0719a10ec61db83b114220ae256ec3050356121c1f58666931f121c1f5872287d30fa416587ae87d3263c3d783db18121ed42408bc7001e0fa2563c045134d263e1ed814d17c2003c4588617116616a44c787b2956f2134425817106c51f5e09b87d71781087e01b80cf043d2aae1908adc91f317141f88d248fcf0ce45ff442b881e2ffc022842b018d04ce08d81328f0f003c28c43db8f5a1e7455584e50f0e095c5098043001e0f6c5638b5d00fa333455b43dd90d217ec42343db8fce032447c83dd07b611546664c378f6a11d43d94c35881e2fc4061844519d529b616c87d8931b12fc28884c0914b1c6c0b7898d0de517362e688a48bab1c845368bc681af101c4ec80d68977175425d449782e2125a4efc4e310b922ae61e848110cd1ce60b7873886e310241b846cb91561b2c47649d793ae277a618c79d09021ed2615c84d09022042612c81f184a2072614c34b12bd27de0b889f70d9d309e3548add104922464488add0da1309616f8127152d306e61d8c1a8be31eec37b87af17de29b41ff85f098372a6c40a4bef8f3a2dee24287ba94db1e741f4c3e90ded20c6536883096eb037c2084b6784b2098c59f4b2f8d0a1bdc51aca350f612a164428485103528d609386f2914b229451a883c94d72dec2374a35914a11dc4214a0588fa120441049cb801628121bbc37706ae0c6a25ccb350945080600784b904022cb24e0ca4f16ea0e2a4d5c0731a51255616d8327135524be66c8a3490bf0ee4677479787a21e5a3fdc04312ad1fb6228844d08211f960238295053a079456147878cde0a3a3a8c3550afe102c4ff430d85b60c32385c04512ad1c1e66d82aa8df72fc45ff835906421b922d5c95517bd0d260b383488b27002c497406d8b2601b21b8c04106e20c7a264c4c90b5514862908c368be734e42a58c248b9729ac2ddc33b19a6293a2d5c36916cd143e092878682ff317c0bf438385be0e0a1ebc96b19f90e0e2f982c086930c842cf430d99b21162164c04106e20cf418d40d980022a1431582c9192d035601b834901a901ae06c806a85e7000428c423186e624041eb850f10be12f20dbc345190d0576125815c8107020c1c141ab8f5e068e4f081a3035600240018c29036e24d401e8231172a1ba2118c4870ab106de0048003007a2e543ac41a38356002449a8c29036e08c437b878303460d64193830d0bce161c179800902de16ac026811b17dd08c60d18359029a03fc3f68717006205bc42983ff0b96309c0da8c1b109906de2438009126a08c42ac8487001224d4383871d1a7606dc374423190921fb43318716835706ac597878c835706ac3df878c835706ac0dbc03d134d06ae61484870012) (q (ReplayFast.packedGroup 6 0x31b44af821908d209ac27d4707836611ec4b389e28bc7324c1e08caf154e178a372c0f9027626ba2b9c0fd01f6059c08d8572857b120c15e40d78536035a290c4550a41035622980d4803f000400f4147802a051a36dc13f12fd1b5601e89ca8d97086465b466993020052041c083002912ae2c9801483c30fcc255403980720782320c82d059e1aca0abc3ff090a185c3098cc50af219240ab462d8772233230cc44b0da9079e1b281e68bd30f145a685e88c2b104467445e9954e1d422f3c93514fe0d2c067803700be292452c428f819e277c1478a348bc7132c48045d7868e0f0415c45d3941a324c5a2897d0746321a214c03b134e16ea212c2cb19560ce44ed8a0d085206a414e8424892f314c5c4433d867a125a2c7c24b113d155624387ea8a3711341bd87508a17280468d82b689bf159438844af86c2236a20fca2b07f2316c4e1433d86f6133c5c48c3907e625e419e841f194101b65ef808d00d9125e2bf8b8708723302237c331066e0fde64383f708ad049e19c812687bb29e45bc837b161215aa1d9ca3b16d9026604c8d28875319a449a431b863e0c6c69e833115f10d7e1b083b2855b0ab42418a0a855b1b6c24286aa845310ec07241bf887610420d4c8ed15e21b2a09bc4df11ad04d62688300802b00543c1402b977a1de200ac73f03520054003872b06be00ac1d4870b0f5606fc3d88bc10e1a133c2378287026a04dc11441bf85b2125c2ec85db118e262c1568c1b09c60f7424381be892f0b644fc87ae88eb175c2f182c385b22e94161439d8f72343c3d841a980560e7415d8b1503521eba09bc1370a362e22237c13717821f5c2858b88885b11dc23a888486bf0ea400a802b06be1c2c3d587b3000e1e744e285ef14321eba1afc02b002a001c216872b07221ebc1af87b4885b011c4ab43a98e7e0054216804900561fec003843d126a0ea221ec5110f5d10b600a800700560e745df87fb07360ea624588b11166229440a439d8e1600521cdc39b08f2287a1cdcbfd10c90e465d9877e867f30f4455881485df05bc384428f869629fc01b8c29019e24d44ef839100bd07ae1a5812798f60ae200ac0150e7d02764908c66802b00ac04e8361002a049c342821f0b55049e00a8127005602741b08685156a0b6c4a284e3037e121c2d541bf8772207200ac0150f55049e0158015013a17a409381bf18960d842d541bf89c60b6c1b085ab08fe308c4a2412786c206fc426409d813a005401581270d0a0a3c0f587af0056027437d84e105de01145f7830c85df011455e8a8f02ce275c3d841eb8d0a211c02284e309c2214c42883d105de204424282bb0a6a116430981eb159d0bbe55e8a8f02ce26cc424428f802a049c34287ab0f5e00ac04e828f0df60114537830d0b522fbc1d48c49157a073c3c7816713a6044a147c6fb09cd07ae2f086410c31049e04e801500561a1409387ab0aaa01141864127805607ac16d812709c610f40228d3f09c2169c1478321055617442ed8b2f11e90a3e02282db05760c6c18e840b07160e6c1ce84a302ce275c075811b08de24bc438412785b6049c3da836908fa1f844a2412785b60aec0938bdf0bb2231c383861483d700ac15d8847109a30ac23e8a5f051e214a04ec015005602740f587b308f223243d541eb8d6a1af419284791a2a18fc36185e7118e22ec27083b90d81027600a809d09c61eac34287b30f7611dc01582db0a6a13843dc409d8056005404e868503d61ebc3d582ef0f66163c16d87bb0f3a1edc53885fb0a9626ec2e9893f0dee183c4e28a8d0642125a177c7ab008a2af40e781670f761ecc16d84770a6a1ee43db8a71129e152c4dd842d02361bdc1028113019e088c48541eb805614ac55a82ef10d2219430a81eb10290bbe0158bf117fe0d6419086e5156a204442584af0c59027604e801500561f6c3cb82ef067e0bbc22c85e117be0b141e884e110a10bbe27082ee8fb7138c04e477f90ca11d4433409d802a00ac04e877f0f2f0da43da477f8d0a0cfc22c85e117be1eaa19fc89b008a0cfc23e847710f10cfe429887f164e221204ec2bb024e0cfc04e8be108b222c42f088b317be2adc408433f8d6a1b0435c86bd0d7e0ee45ff847517ad02760a6833f13e60b6c42340158056005404e84e306c2087c467472b80862aa210fc4830f75027604e821e8b4b2814542443d90ce11f4436421f802a13840158015043e10f44b982d30b4a1bbe29a87b88b4b163c0218939157a073c54081650cd209440d2829f03f20c8a2c7c997104211dc40c4587911611dc43e443d92e60b4c1f487b506d222da1f4c7b308ee1eea177c6c50d7e1e5c361421f89c60052093c35917e22c7200ac127005600541b08305043e306c1d9421f85de0d8418282bb0086087c55e84e702ce2bf434289b50f610bbe1b08a3b0765087e1b081a9837e1ed2093c12709ca00ac00a8361037e0fa421e81a905de144468a8875103e087c6658725064205bc377863e8a23121c3ce41a98d4a06a4361443d987a1caa1f4cab50f6906fe23f83b2824f00ac00a81bf09ca0fa4243812687d3206440f84791a290bbe0478c24837f2ad45d981279a2a2f6200ac015013b01243d7406982de1c6a024c045197d00563d98685002a01a402487af0f3a1edc2dd86f7008a1eec001854b07d205c44d0858f0e9d) (ReplayFast.packedGroup 6 0x1f52153c78302e21b3c1f185a9051f117433a421d995a0bac4b98ba90c4e0a3c64983c105d625cc506897d06a633c41d1890111e614245a2412783c2175c09f835d07ee0a9c4c28339192e049c15c84f918f227440b38b3508ca139c2b48513043a1e746208c8b0e7d0a9e3ce8a9b027e07842eb87ad054e0c463d787bb0f6a2bdc2f7831086eb20243ae435d86862342188c3ff06210a9e26784e717420a5453d85670aa20d645bc84a1034e059c153898883c325cc63681e112ed0d4623782b505720bd4643417386a205cc19c895f084905ce1a882cb166217340b9435192de0d4217dc00d05f50d4660d83498f3a0ca6404873e85f726fc50b84cb09cd09ae1ff85ac83a3262c40488a70cee1d8c63f875e82e720640a4c8090ec104960ea80e38bae29e45bc8385185e194c326402981fe12240e887830052049418280e3029209ac57d8b0307ae0c840b382fb0b3e05cc171887285f721dc171888484d725ac07f848900521eec23b898b114e1e7413586850f6231fc3da427d90ae1adc63f885a84d72ca41908c7d0f6e324437b414981fe1224014812502922c0c0b38afb06420bea071c0ff091200a4092813f04d62bec5818b9d08de05ec1508329169e0df4071827d19ad0ca607f8489005209ac0928b0302ce2bec19080ff091200a417dc7690b3e1d92135c0ff091200a4092826b02910bce31387ac84d7122407f80290f761edc23b86170af21e742e586f702ea167c519832116521ed20a4c48901fe00a43b280ff091200a409287690eaa155c37481750b3e0c840228af4805300a41358148824b04943dd87af161a0bea13ec14105fa001460b420b84823492092c27d041612242ef82f30e7e295401e898b0bb6229c30687ad024a1e8c3e5868918fe0e0c3e741259316183445385db024a1e943418bab07061e9a092c3ff116217ac4c5858305f616b406783210f621a1402f812505be2592179c4890bbe1da452a898b10c2176c453860d0fa61a543ec8bab07061f7a13ec20b0f7609f417987af05f7299419586f685e700f452a813f019e242c10a85c701ba319c061824707f215d43db427d8912177c3aa875d0c2617dc4d886051162240c30785eb11660ffc5328cc506520ec43b2875b076a152c24789ef06ba0f2c249853104fa3232105c96f0e7d07463c182f303a2082c17d83490052139a1a4c707091203fc0a48349060a2bec581832102ce0d4423b88610d8a161c43b850f11110d46386859f13162174439888715161b021a4c707069211dc4c5877910aa21ac1ba886286930d2443642fb8f061c1c3ce42cf903e1a9440e850f1025082e0e882f30f06082c60680ff0292139a105c7830912082c2e682cf00120bb460b811b18de23ba167c4890f060bcc10585cd0e0e262c453858884171e0c38382f301fe0b2c4f08149041620520a4c95318da1b2c0fc814884171e0c1798707041620820e8c2f30f060b3c17d846909c213b45ce81d106a2123456f82a109222bec3c88b051612142c289844d0a51124642a88671462218a1a8c47706a22bec581832102ce167c286435188ee262c45385e3092205ca0e8cb9d00ce12240e8835108ee262c30688a70bb6215435c838310c513b617d84e10e0e13b432086431462206a321c8290922209a320c839092220da2c4c0ff18de2eb2276c4890e0e11a4276881509be145628582b505720f0417b450b866e0cc417b8cb089db0bec23b87071316183445385db0d4a204c1c1881685f711a417d84ec89fb2c1c29441d1973a2bec0238b0309be0cc428589ff03a22fd41fa80af041e317c5b084be85f7019c244887710da21845188afb16062214190833706620cec0b384df08ae1c9c28582d305f61b1409289a889db1c1c41044698e0e11a41a4435195be12341508b0d18be159c25f83510eed0d2623c848b10c10b3e3c182f309da14542c48477069213f427082cf0a19178e44c88a1145a1b5a286c6c110e622040de89f089fb13f4165850c86930d243d74589859e1c1c436870d059610b228ac2cf09c21c1c244851508ee262c4538589106620e435782cb145a21022c4c491102a0b2c40d4515857620d4320883b059604942e68a45108513b627687bb00ce0ffc1678a6511ce0c8415a82e70dee010c4c844ed8f060bcc383882109c20b3c105c81d07fe11e43c186a5102e27c45aa81af136229942ba8605091e082c4e642f38f060bcc276446388c6242a276c48904d6139a234c4790ef10bce3c1848904d61c1c3dd871105e611a2235c04708160944064434995f60d24581446989fa019c384846909da11ac0b944ed88ee1244434885d0d822bec58184b306420cec0b385891a5d12464cd89c70c22046c07d80f9040a059c4e6417388ee219c4408afb1606152c190816702e511ae5ce813f0f2911a623b881d102620542a589b113161884259881b008a2bd4190846f092215941bd864285e71c44244826b0e0e0bac6498a0d05e6178c1db83bb078204fc244881510d22a0c5ce846910ce11ac4cd851509d91c463dd87070e211e5662f804319ea05943c7c17b0eff0944150471188ee1c443bcc48b10260ffc4738b0d0e311c46506832107fe238a386c82110da1b1457d8b03161a22c419081670e4e162c3a7470992ba252c3a9879488d3317c1b98cf516c21312135c3c512e6))))) (q (q (q (ReplayFast.packedGroup 6 0x11c3058783014a026c237805706a9026e226837d0ea1023e294802b8a26139a011c0190056023c19d8a4f16fa258c011809b019e1822011c43717ba321c21082b3004602b2047c0090032011c015860b0f0603fc05987e5011e02963d88c37172d023e02382fd12ba280c04783310776102c2758751088a11ac06480c3014a00cc0a28a88816700243c18019008e182c3dd87b30a3611dc30b808f174d00ae00c80090f0616ec0d480470c1600ac30b80b30d8a1af4360866702f21e1c2cf402b80560c4c216812110f2271c43f41a980120064165812482e7185c05989070d99023e2378a00803305cc00c87830012023c4ac87cf185a1f4c3a189c71316048c3e58ba909661f0a047cc2d011e1a220b9c0090f0600640b981ab0f76120c45885eb12b20ffc0da8ab914121d020b9c7bb0f6a06f401f88d3090605cc0d441bd87fe120c45885eb15721cfa0dac7471a2e1f1a0d4ca090d0d05ce0598616803300643d7412784a2349405a82a08033006400487830f76120c3d886170086241a092c0ff028d03565fd8c05142e115a059c5a90b622baa00cc0b300121e0c06a84e1078a280c4b982d31926215443682f5024a175c1fb80e3034e006435c4125824a1b6436984770a690496451808e8033048447d8103040a16bc00c80ae81ab02cc4af832101a9038e53c844316f102ce3d780090f06139c07180b305fa280c1e0812514760d745f583f70a3e17946248c5e824b02cc52a898309161d32059c0b301fe049c51d8125028f004449c4127811e1a12071c4e70f5a02ce64983bb078208c2047c6170b6226c4472804315d5002607f80090912175c04781e102e6049c07183390c5632ec64b82b909f231e40c78af10352115c1bd836f13a210e405984e681c71e740478009091205cc3d683110f3a023c004848902e6049c60d81e108b220242f787af0e7e1eec0f3826a811f023c3ce40b3898a2aec0ef86010a25023e047821d0011023e3c18009011e02cc0a38831036a038c0de896f0f5a2824390866310e106d653f8941069600d41dd80cf182607ba0a3c0b3011e1e0c00481b503d6257c190814714ca06f20f5c009011e02cc0da87830bae0bec0f58c1b01c507ae0de83ff090e23840f3c321056a0ae463c83bb09a2295418041bd890e1c9c3318876836b29fc4a0834b18520eec63c84d103dd02ce0478783040e02cc0a3c86d090a038e43186630e3502ce24382090e7d023e0048783011e02cc41880e303da0bcc04740e39a0206d43e78c770d1102ce047862700120d742eb83f70f06133c0718385097a069c2b284e70166257c16982fd0642306c06a88550a6a23bc09086d881ab29943dd408f8f06002407f81471062179c04781bd01aa236442d41bd837a257419081e6811f2ea4047414786ba175c1fb84cf03d60f146148a030492110c5bc8cff028e2e242798b59094109262678a7b14f22e140a3849683d7133c0f584e70bca33fc5ac8598835306a456a829d0aa1087665d8048841334ec4f1816f0dfd081e2f3800883df2354460830083db06f44ae832114aa079e45885eb03ce236450786fc83cf1f3c2458746837b06f434788d90cda282433941bd8242331c379870281ab1cd439686ed03ce1cc2047ca0d064226c430b88e50b62023c532868919321bf2047c08f0dc62364339408f824228943ef4009801200a607380290f6500263ce87b300121e0c04783e312d61cfa047c1710d9e16a40dc40098f3a1e0c06a80090f6624ec1f18a550ebd002606a80090f0606f43e2808f10c906f62ef89b111ca05c40dcc45d0d09023e346808f0fa9035606a879c833f1d54245881481ab035452a87830bbe035417e89730012257450183c1037a25f41a98411071a0e940cf40d58f0600242ef80d509c225cc169895f064207b40f781b9041107be4d888e502e2117435b85350d8507b60f788591316176c0f686eb113907be4d888e502e20f8c14740d58bbe00243c182070372035442c886508b217bc4c585db0c721d820cfc95d0642067c2ef81ef0bbe185c0f685790ee20bbc28141ef92ba0c84009845b02e20f8c36789f7193626c4446857904ba18840a98495036213340f786310caa170c2968248840f177c10382098d1a26c44728a6308b9081e0b886cf0b52117434486cf0af21a5445a832b0cc906f64ae8321037a1f340f6c4590bde09ac3bd88de837b26c431083e3134206f43b9854b0ee906f6470873313ed06e60dc87cd036b11642f786170af222f401a80cf036a091c0aa816714b234a41908071192a16b20dcc1710c2e15e45f98247036b188c633892916e903564d888e502e20f8c06a845d036a19e40dc867a81ab185c2bc89b10c0a239422d817107c6117433f86810cf617cc2cf89cd0fea0e540f68209040e2412004c0d505962cc410e878304f20a9c00486ad0b9a26c447788e5037a2d040758757107e271c41e41bd8e2606f437342a78852035213cc0d516620b2c2e6821d0f0610a413c800980120bb44b889a7062a0b3206ac21d0f06177c0d582a701aa1ab44d888e50e1e2d0440c42a7854e08740d587830bbe25bc13cc27905d619f437986f085d7278c69d873884f326c4472817107c6117413c40d5854e288c46a80cf01aa00dc3d486150f4629942278d22854f288c46a8783043a177c15387451a76) (ReplayFast.packedGroup 6 0x262c2ed81f313ea131c46f41f390aa05ac435406d80da07bc3ce896f03e6081c24384810f5e09ae16587b484a706ac35c4207840e202409d8676840f13942718459101224fc3b2876707722ccc157875f0642081c5ff83270eb907ce4b7832917c20b2c1cd413b958e06aa036c1ef00da07cc12983eb1026121c5ca898b08b2185c3ad88a7127e15e409d88570b9e1adc12e86470e3109760cb8092827704ec461885a84a707cc03681ef0f3a121c5ca898b0c2e156445385791186094c4c585db09ca0e72129c13f040e04ec39080cf010e065c328821504930a844ec823181ba319a103c6e9032e252c37241f383e601b2049c0931a5107ce182839b0bba07ba07accdd0ebd01b60f781f300da03d43ce87af12d6081c2408a4d0f6903d609d80f50082138c4b584e50f3a1eb410e84810492220207ac81510ce0cfc07a406d83de01b43d684e309ca1ec416c87b7128e0f443dc409b9316116440485db127e0b0c3af406d83e607bc07f813f0f3a1ebc0e4806d0eb62024240809b10b501b627184e5027e08c4240806d02821ed40d4cc391a062e22036c4e309ca04fc07f806d0137133c0de8b79013606a41468d3680db01b4124c6bf072e220a118c98b08b220242ed893f0bf21d9c3b283d11372107a036c7650e461b0444081b306d201b2103c0410c2e26c410e85b1118e215c13e86b715562ca20f9c1f303de081c5f08a4d0735081e103804112d61eb410ec4591a7e1a12103c85509c626c446386130bee262c2ed852b10d2139443583d1079e0b145158307138507ce0f781f3040e07ac1944207902e204c16c84e5103e0f444a384e3103907ce0f7879d03d60024404898b0c2626c43ad875d0bb617dc46384e50ece0f4429a82c50ed60d641d6841f04321d920f7c0090f5507b63e586fd0d120b843a141e7831a03e20eec257085507465ce848d15be0a820e4c8950e5e2c8c5928b7283532cd468581de827704fc0d48561166a03e407e813b1a2506f62b08537166a12820d4c05116f1026e09f82810db607cc4bd80f880a304fc0ee81c9166a28e200cc40f17fe01145f88b570716111422580c3019e0d5a004c01901e2002200cc019001201440f781c116620b2c55389e1080606f45f081d080a3002400c80ff195a0d4422581e70351006604d81ed003200fc46987ac803307b402887af0032081c10e84790f6607045ce85d71722256c1b98a17041e0b4422b8c5f087d08760f680510f5e00641038009173a284c3ca81a7041e29a44774207840e082623f87b4840f070400480ff0bea0fe4203840d11c2115c1908aa080332e7404d88570412006400488570d6e087423c8206843b2f9c4f842098eb62c5442d8a61040f33e442c405183da2e7400480ff09c6026c09f84e500a22154586871919f21e5442c85f507f2239a0f6c1ed12de07be04d87ac83db10f41a441d19316229c0e885890ea907061dd8b4c80a32c345a28a0d0a3201442e9849b15d106f66578cab0672321c2048318828f094c2b081d3097e02cc26a8387089610dc50e40f5837a185a04dc009013603c601887828137026c004819f013603d4078800909c6051c52a87b70f721ec42878684828f175c004813f06ba0fdc20680df126e09544ec8b351a1503d6078800909c6026c15d852b01ea052466f8147007e2bd419b83311606079c0bd850b190e0adc2f880af041e07042ad8596828f0e443d9898b08b21bdc3d787b90f6e1ec431e85ef0656238430d84ad07a214d428b83fd07f60d6c16e827a81eb03c400484e301360aec07a804115ea0cdc19881e706a2142c6438147056e0b4c37781eb88f61eca0f3c44d06e103d6078800907361e7437b87af0f6603d43dc41bd8af216c446141b592820d2c0cb80870152018a0cfc0cf0afa05cc52a8179990e00a20b9c035068a33520a4cb9d027e02b45a782a104a6165a04dc00900621e0c04d8b0d0bce31340bc819f02921cfa04dc0ff001200c43c1817304ae010c2ce8cf90136059c0da86e90ec21d7423c88e7065614e422c41b581fe0024018878309c605cc67c8b9d09ca026c0da81bd09162ecc23c8cf710fa21bc43d8adf0a1e1af20dec0ff001200c43c1893905761c2400841b5973a21ac434886507a2347c4338cf715be04fc35c850f10c505ce0b9873e81eb03d40ba88e719ca0cac22c800107f2091c292417381fe0024018878309c60aec07881b5008a182c5f881a906b206f40b98be110121e720dec2bb028e1c1c0d9886f11ee1af20dac00900621e0c3d78b950f39026e207809b0be906a63848011129105e62ab839a8293002401887830e0e155c1ba81490ae61ef41a5819714fe2e0c054802700c905ce28a8409089a113c225837b0abe0dbc19c84b4828f0b3c40b40f189ca0022059cc5f098900a65e984db0b89006656f87948013002400c8cf900520062056c17b1a15029625f84c507460e1a04dcafb06622e7428d879513fe321c565405781c211aa011c01112d1006600c8009008e182c3c18023078a25cc4af84d905a62c0402b8b3107ae026c4b5830107ea0fcc27d82050426070452883e702ce02b405e857f06b202943e4889302e5029616085d90bc223940788aad08b1026e04d846e80af03fc2f4814712be0cdc4b983c5008e182c50182f7014a0dec270831a80470064004802307ae)) (q (ReplayFast.packedGroup 6 0x2ae150818d0271026e1bf8b77189e33040d3843916b6141c5cc8102810f0d1c1df82b880c312143624057931e1b8423e86de80a31f04242879e8043214c4258575109d00660f7805100c225b400c8c0d030634a44d781ff01f100660288061181a25b400c8cf90042021c09f820f01f6090405783b700ad021e00c8051173a00840568043013631b408d808711dd026e00c8051173a0084056879500c233e44b6800901360ee43f087d10fba119c3a4409b9362231c37c87b2804301840288043000625b400480ff05962ba40bd8021052e083c0f280fb02ca090405780ab084e02f418e8b57161500860288061059633e45ce80b3034e0084636811b0206229c61b898a80430504030805119f22e74606896d003200242708021052e189409f820f01f608d448a8241015e02ac33883b7084e2e6c1ea8513158a0b2c02bc3b3131626c42c188c703da33b41574021803201445ce8021015a010c270898b114e015c07d811b0206021e0d380f480af081467c8086804301445ce879501fe33e40308c0d09c2010c001800901662ba40bd815916c20a8402b8b05051a0304069802115ce081461b808780320522010c087183e144c07983d5004219c2043c5090a3a115c1b68ce680c3014404380610306033c3288b9d15b63072030c08700a225643d6801900a2021c092803f15c6051c04d83b308b201843d78ced14c904965ce813f0249051e0288b9d010e00fc571809b19fa049409f87ad186e262c2ed839c810f021c56f8051173a026c00c8795028e02b40f98c2119f206fa0f9c051010e07440f982510086033c18484a883e700640288b9d010e2b7c0a380ad0f2a33e404d81bf9316176c58a820703e5051e0288b9d010e2b7c3ca81d104a233e40598a53161a069c0b381bf075a03ec08d81030b62051c23a87b0837f00641028219037d077655784bc82830064273409b80a205044ac814100a22e740e881dd15be0eb407e8185013603ec08d821d034e040c2d785e10f621eb439f88e90f69087602180f483f32a7426e8a9108a617f457641dd843208140a08adf00a22e7400c8cf90f2a06fe61b81499362181410e87b68283014400c8009010e05042708b9d01fa03ec01f8ae3024a0a5c09f8243048208d4057867108aa11341f28bf50a2615b40ea8cfd09820d641d987ad14ae16ac345414180a2021c1078215024b2d3c01f80f582ca1e3c0b040b387ce1e3c52840ad99f21e5444d409b98be159c05989c9097d021e092805080c317840df86eb0fc501460f7879d029231b408d821900c20064028814112d6331c04382cb17de15cc04d875a810f16940564051843200640288087132e13842b9873f16621a143dc8b6f0f590146636811b12a6059c10c801909c203d40ee873f17de2cc43dc87ad11520f443da8b6900a21ec20eecbef0ae503d60fc81a1053603d20a4c1ef0f3a00645bd8061029207743ce421d8f7623143d941dd92d60ca20dfca6d0f9105263ce801916f61e7403088090f6e1cfc3428b3108b224fc2fd82db0f5901460288c4e80c3006403089530292065c2ef806d02ce08640ee86170af2055412385c50392319c1e181be83bb006403089530292065c0048811102a2084297881882931ebc0a481ef17aa1bda0a4c7af0f3a121c00c80090e4e1564429406180c21e740ee87af02921edc10e80871706081408d83ff090a26c46628b9508b2261c46385f90bf628ac66388f109fe0daa10ec3ff0c5a1eca0eec79d00c205240ee821d003222240cb848700320ee45ca8459127e1da446a825d14b221843628321055108763ce806103ba0064444848700320ee422c893f117621fa0eec01910d90726067803718e6188a036c215032603f2030c1dd0392002400c8823029208740368279032e2e0c31280ff101229943ac8321006a26f44d2806084f3002400c882310120ffc5328321109e09e4105c20f041603ea036c21d03ba072400480191046052413d819714ca0c84539806c84f7077410e83ff027e07240048019104605244048a650642213c13cc84b0eb215d41238c6714b203740c6421d803200243e041dd8012211a0e4c0090f3d05263db81ef0f5e1bdc1dc80191836232c1ff87ba81eb247c22440758392258c3978075164502b62b9876280db185c2bc898b114e230c426401980da2c3400c8af30012077200cc01900da25b403681ef19f202b45ce8a130f2a069c10780fb0f5e046c47784790f6502b65868cf9072202b443285590e3d02b607f85f507f2267c3d7401980da07bc056801912d633f44b48af3008e2c340a48ae902ce051c61b821c803301b40568af312d22ba4023817b173a03fc07a8bcb0031051e38c885910ae2f4442d40198012006207acadf002102b60f7806d015a00fc5718009161a052407a814712a608640b382790e322164193847913fa26c213cc7b308f20c9466e89b113fa1c720a3c0f5028e21645d1885c828f051c38f838f10de12c466f8bb2828f11e466e887310be1c7207ac85510c6219438d832f0a0a250c258835907a20e4443581d50ab902b60f7806d19f22c3400480ad028e03d442c886f0ec21c7c1c78ce281eb11e413c80f50eb509e61af85590e31081e1c88b1511be27d43804147961a215443188650e3610044a140ad973a2c3409f80ad054213940a38391162a) (q (ReplayFast.packedGroup 6 0xc407f80230026019c00887a1020e258c011806b0062002402882db02421bd40468c9f04ea005c13b81af0b0616042d185d10bb2117464e8baf05562f7c5e1817704560f8420b832d06ce0882083c0ff0046004c0828067002201ac01884851346258c382410584d601ac018847d0f75040e5dc81648203008c0098c27090a224207bc5bd004503a602b80f7095503462a78195042a03441384061847a090407d405780ae018401d83e8819b169c2d7845d02a2040a030c1eb0f39015e1cd83b3019a0e4402b80610ffe0ecc06680e91766015e0e7810100ae15040b24101839e2afc000815b17ca0a2c08382a10302057a074c47900c22002066c0610956033425587ff00c30ecc00c803101d21fc2011c023090604f2011c0230f5d015e2558abd039e05945888b0f16bd008e030805700462c34255402380461e3202bc0230f1a0184023810109562afc07b811100ae2af40e7810514a2113c1bd8b11026d04460978ad301f619a411981cd022103de55f8047186606141f38a53163204741ef812d01ee08440fc411d830a2a4c5764105808e041455e81cf14a22c4409c8b0916c234442b540578202015a011c13d08ee1ecc030811d0f56006403080470f0605145c98101028e008c09d87b0828b051c16587ac8277011c0a28a41027629445618068828b011c1ee813b028a0cf209dc1d3008e05fc0c4814914a5008e0a382cb027603fc0118060829f00243634147827a11f43da413d82021eea09dc101043e04ec3d7406996f20a140bf81451712147c034413b80c20f5c09d813d00ce051a09ec101027a11f4362413d80c233f4347413b88fa018401f8101117e1a52080c0610076040209cc04718c1047665d83da820304ec08e81010032018409c813d194a033400c87fe82770404030813b173a33da09fc0190f1904ee080811d003208243ff41398202047400c869c823b04040308abf023a04e40838b168273018455a8101025a01843df84bb1722061408fcb3d01ed047603081010f7e000408e812d194a2ec425d411d80c204040ad80010f7e2afc083811d02be2e040c084bb05160a8208ec061157e072c0e782a1152a12ea083c24d1a65040608380f1020212ac3ff410188fe12ac08087e8820f03c4030878d020b25d400a41018062200a074c4790fe5033623c880080c3018400c8bef006215540308019190a2fba04fc2d902462fb466c85a90b62187c47580eb147a0414230822b045e097c0f482770726027a049c0090d4d018604980610d0611ec34640938f1a024c3df80148127024c327878c80c31e3425580930f1a193c024878d012601d40668a4b01d2018435240e981260334165878d00ea292c04384e30d6a066c36086b7142a1aea066c78d0f7e1afc24086a481271e340668092810f139404340e3935a2cd44f440cd890e024435240938f1a1ae4048c7bf0955021e09884e317122c4c0d4407d810e243c668800f142e0ba43fb8457180610fc0ec8b3502720a82037c13101f632a45c48b1309ea340a034c0e30ad62de202ec6a3055a00bc359404d86f60114205831e80772fc412b8a1300fa34da01cc18b007234a201ac2cb145100be035802f0c2e16a401d82cb006a013463b8c9d01d21d8a026c05d005e00ec0268c5d0d09017601a802f00760b2c035816f01990136017813b0ccd00ee03586170b5200bc01d8a29193a03a439f403b80d607bc30b85a9006200bc01d812118ee117437988ef029e235438d872102ae1c9a01dc1ab0d8a1ae4532832711aa199a01ac96f005f1eb40f7806b006a13a4017804d020e00ec02e404d9362239422c804d11820244342404d89d200bc02088bf009a05bc1868666809b26c447281b8805f00bc026803700b9013602689e300de01a2026c75d009a1ba2017c11d005e059c04989b111ca11642f7803114b2024419086b9027e1b12017c9b111ca22c4459845d01d6054c080802f0d09047608e816f0ded04764d888e5116222cc07580ef02a622bc08f811d0362096c10685bf0b91033646c89e30ec500d60f7806b006a11644d888e5019a00ec048812500bb017439f412592d61a12066c0cd020f1bdc0b789e30e7d03364d888e508b224fc02088bf011605bc0dc408b8e4634d4333403583de01ac22c89b111ca022c06681070eba00d445f80910d71041e01b805c819b07bc035808b006226c447284590122033401b80cf00ba041c3b482bd0ec9041e4d888e5116222cc017812502ce03ac0808c8c819b1b1415e86c0811726c4472808b0e3605bc4f1845d0eba295435c408b806201bc0268727057a1c8a037c98b114e22c445984590bde16542f081b313c60d8425789f90c7e23f44fd8c8902da05a40378413085e0b5c16a8273045a0882035c0190f05017606788b1116611642ca81b313c623f40b3824700ba319c045806a8123048416d8bb5193901364d888e508b217bc2c6816f0de62974193804d009e31d422e80ef023a0d6c048841504c215ec06640e98366278c07488ee805f262c47885db114e046c083802f034e0b4c46e41498386273a0a3c96b0ec505063af876305c61d8209fc483194d04e610b80fc824b00d45f14075929a01d205ec2a109a612e203ac07516462e0c39788d5188901fe06e807e81670d1c27c40af92521042056c833106a20bc2a5847716fd) (ReplayFast.packedGroup 6 0xdc0b3817d02b213144018365100202d40938a770642059205ac20501de23945a54079807224d45e985c5047a2d9415b4077807200840678037118201e405a80c300ee1fb41e08a74816b008401c893500f2073412583a9019e05cc06f8071190e23fc56e407780ee00e403c802112a200243c980cf11aa00dc06183f9082210dc21c84c5100630043fe4077804224d403c81cd02b226aa01cc021019e00dc05a8bd31a4a00e40258a13156628dc12b8b4f0c46319c109840700ee0f1c02f8455069900e605a8d25040a2f4c01c842314b2059c0c180988073008405a8bd3007202fc128824b1a4a033c01b80db1a5229640fd8651069a0a84513821300ee0f1c3f680c281b7008405a8bd3007202fc128824b1a4a033c01b817d03160a8410983c708aa1fb41a6821f018502660ad85a901de1e0a01cc099016a2f4c01080cf006e2f3c01c818b0c32074a01cc0b51a4a00dc067809917a62f3c01081e3078e0864255821314b207ec0b080390699026605a8d2517a600840678037118224d42c781cd04a202e40f183c704260a840be80988173112c20d8cea816b008405c88c1126a058c05a804b0b1e07fc0e640b98042033c01b820d031602e4025861919d610443f68bcf14e902fe3118c6708362dd205cc0b900f3284c12b8c6700f218da05cc20d030e05f401080cf01720edc2e28a75047a1fb415082510c4502e605c88d503ea02fc106817d199e059c01080cf01b61fb453a841b0822113c10b815b0b521e0c0cd80eb0d421ec206dc0b9019e00dc061821f064205b205cc8d503ea02fc106817d199e0084067803701720c8402f80970422036c10bc2450fda0bfc238421183ea02fc10681670421036e10e80c2817323540fa80bf041a05f4667818702ce0914067803701b6188c061825101be0a8411e80b90b8a085c22b8423043f017c10ec0710c6d085e01b809700be16dc1d1847304231a6c0ad85a901d61e1206dc021019e036c3f68a7481b708340c3818b163607d405f817d199e09140df8021019e029c1f8841b07b21044227843b086e10e41a682ff18ce0564262850108e61a6c32d86570cc2197432f865904c2106406d420d8042033c6948a5903f6040c1a68a270aa601cc31b41f58042033c0c185a114b207ec0b1834d020711442118a74817f033c01b84ab12a22afc0c1816313d900860678037041a008431180c30afe0a0c5524021841a00dc2058021017e040a010cc6704a209b4202820d0cde258c01083e7030605f400a82a103ea004454685bb179a1cdc05c8bd3077a2e6a0facc6704da00841f3817d03061e0c0b38207024d00ce3a98a87006500866338251048e09b420583f9041a19bc0ac8d2914b207d4190833b06822e7c2a982a1016e049c1098bd3076e05b4010420d8cde258c067803712d62a3410687370422319c10b807302b2181a10bccd707cd084603c80bf14a10836061807b0afd08264ef8a10840f08140a841ff82fa1dfa0fdcd29074a29620fcc309022507de12c80c083e717145b18d2483db033c01b8d2902c601c44f680bb05322fda0f5c0370c0e247402f41e9827a05920f2c0cf14e9078e228844d03a7104467541cf819e00dc02f81fb14b1073606780370c46319c21d841108a2106c20e8bd300be006c53a41c3877205b20b1c0371a52006c0014161808605840b1824b18bd06fe067803704fe089c11b82331a4901864948992805f018405d4013802600ba0d6c013035906e6009885e8367004c24541b1802612ca0d7c0130ab106ae0098a2e8353004c322419b802628820c4c01314ad06160098d3082ff004c457417b802627520bbc0130f7905be009853482db004c4ca4169802623820b2c01311bd057e009863882b7004c30b41578026184a0aac0131361054e00988b082a3004c4ce414980260c3a0a3c01302a9051600981528183031c11480c0827b04f44058365101904f61b48361101d04e649080c8820b003c0988c0f020a15da09bcb1f0e522a62099cb37001e2cac1c4844d15fe2c7a08fc1e1002904760098458820b07dc5354057802a04c402b80e1820a296a062c0e10189044600a8cc3025a33446648ba0820f04b44d68b351965041600a8d2b050e078c0c780f881c7244459a80e301f10406009893c81ef0c0c54c40f198322b62074c12d023d033666881331985027e009898a8137033c2e28d2507e20f1c225840519d5015e0988ca480a301b40e44041803203c2009c04100ae0144288801280af0824009405180ae12ac5c8872a8027004c3d7402399a20ba417384ab198604b42eb80e308ae158c0ec83730989004e0118013059630c201dc08b0e2d008e3d78057008a182c00987ad00461eac37d8bee802700ec02880130ffd01460218057095606145c88abf186605840b181cb1632047413383df135a047a01dc041007603a2020c0130f19005e255878c8027004c00b84830f5d005e03580310f75004e011806b0026011c60580171a7e07ba00bc1050f59004e082806b0062015c0098017090a014449f8041112e1dbc6828b2900121cd4190888f02de040407b81a7189d010600b8051004601040228d3e80a3008c03581210199010603580310012014200bc105002601ac018802300ae12242d287a10e7a129c020800900a234fc04f85af01361e92009c10500d6)))) (q (q (ReplayFast.packedGroup 6 0x108c0b1845701be028414f80ba8053188c1278011003a00a42718adc8053188c12a824f006e033c061801f03f629646948011084600a4150821b04060ef42a68457069a11145f84029803e2964211821317ee0f1a00ec037019e030c00f801d1a51007e010801f052a00a43118255039100a600881670f06081c010801102ce00a41fc802f0876319c12380330642007c14a8299033a0d2c2e283b7007205b442340398b3605b44084033803e00bc21d8c67048e11342278011004200dc067829700be00e4692804b006629da025c8c1017500e60b382050072004c0a887ea807312ac3fc81470b6615c43c1402f819e00dc0178451083610745e9805f03ca00ce00d8934805f00a40088021003e0a5414c819d005e095463380dd0bce138c016c297052a004410d81f280530044010801f052a0a640ce8297019e00dc4b18b7306821cbc202840b00be2d241cf801b08ae2f4c69283bd1235007e01080cf006e00a4060826504b230d400f8059064200a400884ab019e00dc060826500420964020873b048e2e140b3879300660fe40618ceb088a00b42f383a903d608240fe8a23098204f448487f8805b033c01b80290042004425581670182091c13282590082007c190879300660fe4675844d089600e41a6819109c60f1c22f401f807200a400884ab019e00dc06082650042096402081bf0f06059c02f81cf14ee06741508a23126a006c00f8bd31a4a0edc05c8205047e084c1e3844d005a33ac1fc85430a2603bc3cd85a70bf20ed201cc029019e00dc060826500420964227854519d500ce2cd87f8805f008420881c8805700c4008878280530044012820502ce0262012c8c10022008406785c511f200941e1890b053e0a6c0ce84e304b2319c05f80df0591009646080110042033c1048199004a040c18540258b8a0084067803700be025c0128935190e01c42be825918cd009601b80cf00be171447c83c70836030c00ec0711269004606780370022007406180dd004a082c0c64025803a188c0678011006e030c06e802111822d9c127819f14b219444a981030542083c0f9401d804a004446080190042033c01b83f9003a1134206843b086e319c123802914b2254c190806d04b21b543c98799009606d43c580eb0b5900a600e843b18ce091c21b840d07f2004446080190042033c0b381970326096414b86d5121608643cc878b028e02d42dc401d80222304067801d08a2106c53a401d805629640088029012a0074012841108ae23e410789d904620632015c0110052025401288c1083a149c208806d0c4a0922014c01d004a004446080cf006e181c02f8197083a00e41a6401d80222304067803708a611540b9809700be0e6453a801d078e34944868c6c804b004406780370052102c012833519a9009601280298022258c01080cf006e030c028807b17e1009600889631182101422b8a8d0022193c00c88f904321e6420783f900ea258c39b801d00e2319c12381531206018a00ec0cf0c0e004401b820f031a037418480848023008406780370052009400e860700be065c0c981c9083a00ac1a6801112c6102c4b08b9f03e602dc079803317a500ae20e844f066a1042008c037019e007402f80290c0e065c01080250326072420e834d0056258c00881f7052e09fc48580f303f100ae01b80cf003a017c01080250c0e064c0e4840b173e1cdc17284ee803b00940148021019e00dc01583a50ea6254c028841d03e6085403b801d144600ba03bc02b004a0084028841d0ea60e9401487ed069a2a7c5c18bd302c6310a025c103153e29d200ec02b0ea6254c1d280250052008406780370136085400e870b005f07dc14c80a0803b00ac3a98963003a0042015c1cf005602842278455005d00ae010802514b2064c0e48029019e00dc511893512ae258400d81f7037e2f4c05c83c707de0f642738513050a0272012c02b006e255c00c8024803b007407c402b8052033c01b802b0096114422a8a7719d6103c1a6819717062dac694404b805600be01480cf006e29d4675841b078e08646368d250482242a015c029019e00dc225844d081a030c2228a7517e20f1c6238618805301b4014802b00721134206862304aa00bc692820f031a0a8429e81e6807300dc0678179068a34b402f402b80da2b7c05582550c46101c20682f7056e06dc15a402980da00840e480290b76102c28a4029804201b40e48037126a033c0e687ed015e096421a8439052e09fc014870912c2023a014c02900da008449a81cd04b20a644d78167019e00dc0e480af089e29dc1908297048e0fe40da83b7078a242c102817f02d202b2010c0cf006e008401c807700f20f040158c670186095c1288411089e036c01c8079078a00ac6338257006e033c06183f9048e01dc2f38009004212ac3c9879900960c840a480eb8bda02d63248063900214cc402404b806e033c01580c3004200e403c83c118ce095c2088439086e113c05a8062805701dc49a8021019e012c0e682511546113c01580db91fe291c0e88c42805701dc0108039126a012c0e68aa3088a1104227824b124201e41e284ab037e02d4015821b03da3492015c079007201dc1e28021126a073412580cf006e0a7c4f68127047e00aa05ac0770f0600e400484ab00421e4c39d89350096073412585e7019e) (q (ReplayFast.packedGroup 6 0x2b34134893305320c8a02fcc8f1592069c0b3814480b306241b0873e8037006c40940578e9622fc349405191821c82011c01702aa135c04f40178f1a008c53e8016804724e4000878d002e0a5c0e5802301e9012e03e80828047010c0114041808a0dda01ec0f3022e043c08a403b8efa12fa01cc0190fd500ae0158722806f0a7c14d81a10c4900ce4ee861c804706040ae401f8f1a004c3ce401d89561e02006c8b302a5000e00682bb0006007c00e84ab0022008c3df808709c6139401980370f560ee40aa819b118e0b6c04583270d7100de0e18851109a211c1e888068067220439188690d822554427400d80821e34001801f0956004462a8131010e1394271800d17e2008c1bc80e0801b04c40068cc3108900360988033001a1eba019ccc30e31003619381310f7e070c42e8881001e303c69580e10472069c006846d06b20bc2011c00302622c8400f8bff0046126c07c40218fe21a640d187ee8007000c00ec0410f19000e00e840f17e22ffc19984ab000600cc48880e30c9e276469b844505220e2c2a3849905250076271801d09561efc01040298bc2047200ec4ab005200740ca84e50066007c3df800f006e0a8409b859308aa00f40994037825a330a014c4ab006600a2010c4e50022008400f8155118e00ec3db4021803e008200ec0370072007402588810bfe21a2025c4e5006e00e40aa88c7003e12ac15f8011007700ec0aa88c7013e176c0258849035e218a025c2bb167218d43758850803b007c255801102ae027c30885db0f6e038c07e801d122e08142a4835909e20ebc162403989560afc2728011003e00e425180210402003c01e80e9017900f60ec87b90f6206a43db402190ae1c6442288551672008201cc01f0642000c42b88451672040201bc0d1095500ce0c7802f825603e2006c00d01023142001c4ab09ca138c007801f126a000c0988087181e015c11c803d18d60714236863b069e126c06b80e90209000e00f84e5001e24d404880f10732003c0018045125a03da011c13116860e842364021864e040200ec299094a128400e8a910ac2151a00fc009002e04fc00f80230042007c3df84e500de038c1dd8037052604d415a402185720d1c1a182b7003e1efc272806f005e04b409589d900420c04030845713ce157c24c85468043007c017812b025a27643df82b90686250431984e50fce11345a680330072012c0ed802113d5012e5a68923098a07640714039837a158425b89ea80670004005810b014a14fc09c402f8572250467c80f908660a4c071401f89ca138c00f8a43159204c41ae8001031e03ec65482f900c200bc15c849b122229aa017c0a9018e00a648889d8803f007c2c9873f0fce1efc01782bb0a46012c01c82b9056a00cc16983ed00520c0408d844f0f122eea01cc7e70a46012c38d801f0b261cfc3df802f064200dc01c811b01f2059c3a7858b02a500de0718255006d012e00f859303661cfa019c0330002007c15d87bf056a0fb418083a701c6127c12a853b019100ce144812b00662a44083812d13b2046c00f85930e7e1f9c3df802f0a4600dc01cc2b702ee0b4c01440378686321c20680c50ac602a42a3849d01f900ce144811b003e139429187e70b261cfc27187bf005e0ad4169802c805f00dc0d986b8803f1efc00f802f1486003c35b402f803e1efc2728033005d00de2c9873e80671a1c345869302aa180c066402f803e1efc2718690803f1efc271852309ca007c0078cd11986146416982e71992046c09580a3020e008439f802d8f6e00ac56b8583013d00ae392817b0e3900a60aa858115ae1c6a010c03d03ae01fa00fc7e710aa33e442d801f14862b2400581670e7e24c4409401f99f2139442d87bf09c605540ad81530c0a15e42f585930e7e26dc19082b9056a0edc1f68301074e128c24f81670a920d8c4148825187e20aa00ec4a509420e8c558401b80261ff2008c021003e34a40fd801d00360044692802f02c6319c21880a100520a5c02540298022007c6928163019e00bc010801d16ce319a008c01b003a007c0fd8a591a520084015841d08ae10ec6338d2107a60a64008816300960282008c01d004200ac00f81fb0036296420e84570876319c0088d2104c6086c27b8bd28037007400f8a5908a2113447c802b0fda0cec014801b18ce00cc5e983bd005a0392019c01b18ce007400f8a59089a23e40158039062d006e014801d003e296422688f900560c5c69480110042348413183d304360a641de89af00362f4a014c01d003e296422688f900560c5c0088021005216d45e98d2104c60ef410d402b803a00843118263039100a61fa88f9014e004400f88c1040a113400e8a591a52008439b87ed062e0d042da807304c60f4c56e8285098a148404c815b0b5200a43c180ed0d5a048c09086dc805312ac3c1878b02e2200200ec011003e296400e840f07f20c842558783006205a43c9401d803e07ec52c8d290022033c01b80c3005e007446a8a2319d202841d58103089a33842a6814b07520d3200ec037019e030c017862304aa093c00f802b003a00a449a803317a600e611e81ec8067004425580210e76007c52c833b0bce00bc19081fb190e0f141588447088a338410d81df047608fc01984710ed900ce3c984c303d100be00f81fb14b234a42e28d2511f2) (ReplayFast.packedGroup 5 0x462608381007900060488017000a004411282230956038c00e8cf308c604ac01780f90b82059c000815302fe162c12380c1019602a415c8321009e1bda008c7ad0e7e06cc3d78011009225240868036803b018c2554019803a00643d587bf000a008c0718003004204c463684e7044a003402f40218022164c39f802118da086408d811d0062027c2ed811d004a1eb465a805919021ae2010c155118e04740088031004a00843d740319292011400787ad196a3362012c6f703561eba011c011009a005c6368219121e04bc23140218f5a32d4577808a803b04fc00cc01d0027004c0024017829a0016002879d03de005a002c0210f3a1a140028023002e30343d68019008e2e4c4b5809f0f6a1cfc0d887b080331ebc00c8c0d0bfe1eb200cc005002e30343d680230062219c0d780510085001600b80190f06005c020803f02b6241c0028c1502ce05441028b53035e1ec41288035004a199a01ac017035e30545a9826503aa00fc01888c100d200e2002c041182a2d4c13281d507ae00d400b8005007e00c400c86b910c62304034871b034a21940a181b910d1010602b87af002e00d43d6804717261ec400b80310082004402e86670d82070c0dc83210d7a2e2c267826e80bb04ec026c6f70f6606e43db4041802e00d43d68031054604742f0801109c20174361804d02d62abc1ac8cc100810176270813b00820d640b587b8808315fc020840b09aa077202bc0350f5a005c01880438e7e345c3dd40398e4e14bc38f40218f3a00843ce802380d6005a010c0430045006e00789488013334417382c718220f32002c12500ae006c01080050012256436440058042049402b801b007e00e400288bf00321a6401886c4800b14ac3148b3b06b2002401f86b5109a00140ea8089098900e60928057003625640a780218022049402b805d0d1200e43358021064e2994368403980321a64018803880bb049402b8959003500e615281af0e4d008600c80310041006e009806700ba23043d1801301fe006c01c8031054a01b202ec013003203fc35486970d5600c4152805c80cf004c52a809280af295400980670d6200fc02b406f966a1394059402f895607c4017401583b2005201bc4ab0012005c01b40658012005c1e281e115c10156255891101c615bc00a821508c5014e66882e7038200f622b8c8701a629d201dc22503b2159c01d8112804f22b46618cd1004e0704489800f12221efc029803d00aa29d448c806480ab02a402a82b880a703f4029890a80db06bc38a401595a200544d681c7054101665f480590d75018e0368911135a079a030c1bb124d00de01b80f901f6))) (q (ReplayFast.packedGroup 4 0x47401580250b0a2b5c39f400989561efc00080091972014a003c005095624440008119034e00540a282150c95000e0028017000612ac007800700161cfc3d689110002056c0d985790f5e017c06c84fd0f621ecc16f81ad0d3e05bc1e487b50f72144c2ab84df00760152001c0070d0900062c9873f0002006c3d78005003a000400885d5037612ac661811b19a20b4c0078a4306ca000c010871f0e3a00cc5034021811a164456b4003803a12ac00080110baa330c66884a702360b4c0078a430006047c0888225005900762558001003600442ea8cc319a2129c08d82d3001e290c3df82530d76199c00e86bd0006047c08882250049007631780048023004400084ab001e290c01340118046007401180210002006c2558cc30236334416987bf002221e435f8867065626a2008c001001e12ac5218cc3025624ac0848cd105ce0ba43df8010804b1aec360817b0d85008e2558001198604b4095800f1486000c0118b2d0096139c06a822500dd00862558001198604240958cd105ce0ba40078a4302ce008400184f9068e115c0118a91087e300a011c0010956330c084898d0f69008600284ab0002330c084812b19a20b9c174800f14861efc495801d02ea004443c401d8002003c2558a43198604ac495810919a20b9c17487bf0e42) (q (ReplayFast.packedGroup 3 0x243d6800b001a001c0008963162a04740a985e10bde266439f800502be2194431806110cd000600580090f5a12ac0018a430002001c00782d3056a0c8400887b3000a04740a9858d1332005438e84c90e41005600284ab171e286c0d381bb02521afa008c0050dd21d840ba8140801f001400786e90ebe1d8c3b08a67171e046c62b400f80521eb43cb82c080170024255800301c60a640ad8579000e00140ad8579023a17843d684ab0e7e06cc5218001012204640d3814502ce002c64b8863162a061435c400b8f5a0b4c56a82c109460ce458a4009895624440018a4309fa00043df8a5b19a2009c004811b05a6) (ReplayFast.packedGroup 1 0x261e3425580e70032005c00f80010956257c1e289530432019402d80b08003164c25580031486))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20836 : (runProg 6 (evenMask 217) (s20836,get4 s20836 0) p20836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 24] [63] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h75 h89 h105 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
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
  have u10 := (R u41 (R u9 (R u1 Z415 1) 9) 41)
  have u11 := (R u41 (R u9 (R u1 Z421 1) 9) 41)
  have u13 := (R u41 (R u9 (R u1 Z424 1) 9) 41)
  have u25 := (R u41 (R u9 (R u1 Z426 1) 9) 41)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u57 := (R u121 Z2893 121)
  have u16 := (R (R (R (R Z6249 u11 11) u25 25) u75 75) u89 89)
  have u80 := (R (R (R (R Z6250 u11 11) u25 25) u75 75) u89 89)
  have u64 := (R (R (R (R Z6251 u11 11) u25 25) u75 75) u89 89)
  have u128 := (R (R (R (R Z6252 u11 11) u25 25) u75 75) u89 89)
  have u74 := (R (R (R (R (R Z7177 u10 10) u11 11) u25 25) u75 75) u89 89)
  have u77 := (R (R (R (R (R Z7296 u11 11) u13 13) u25 25) u75 75) u89 89)
  have good : Claims4 f s20836 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7583 u25 25) u89 89),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u96 Z1245 96),(R Z2319 u13 13),Z3758⟩,⟨⟨Z348,(R (R Z7727 u25 25) u89 89),Z348,Z348⟩,(R u96 Z1600 96),(R u49 Z2694 49),Z6747⟩,⟨Z941,Z1869,(R (R Z3020 u51 51) u57 57),(R (R Z6927 u11 11) u75 75)⟩,⟨Z1126,Z2020,Z3351,(R (R Z7307 u11 11) u75 75)⟩⟩,⟨⟨⟨Z175,(R (R Z7642 u25 25) u89 89),Z175,Z175⟩,Z1378,(R u112 Z2378 112),Z3810⟩,⟨⟨(R Z404 u80 80),Z7812,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z2782 u114 114) u117 117),Z6809⟩,⟨Z992,Z1924,Z3092,(R (R Z6988 u25 25) u89 89)⟩,⟨Z1145,(R u112 Z2067 112),Z3488,(R (R Z7334 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z7682,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1456 96),(R u112 Z2434 112),Z3855⟩,⟨(R u77 (R Z665 u73 73) 77),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z2836 u115 115) u117 117),(R (R Z6836 u25 25) u89 89)⟩,⟨Z1031,Z1960,(R u121 Z3144 121),(R (R Z7059 u11 11) u75 75)⟩,⟨Z1177,(R u74 Z2180 74),Z3568,(R (R Z7361 u11 11) u75 75)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z7704 u25 25) u89 89),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1531 32),(R (R Z2651 u50 50) u51 51),Z5388⟩,⟨(R u77 Z766 77),Z1834,(R u121 (R u113 Z2921 113) 121),Z6877⟩,⟨(R (R Z1091 u81 81) u117 117),Z1990,Z3252,(R (R Z7123 u25 25) u89 89)⟩,⟨Z1197,(R u48 Z2243 48),Z3649,(R (R Z7396 u11 11) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z7593,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1325,Z2335,Z3763⟩,⟨⟨Z352,(R (R Z7731 u25 25) u89 89),Z352,Z352⟩,(R u96 Z1604 96),Z2734,(R (R Z6771 u11 11) u75 75)⟩,⟨Z967,Z1879,(R u121 Z3028 121),Z6951⟩,⟨Z1130,Z2027,Z3373,(R (R Z7316 u11 11) u75 75)⟩⟩,⟨⟨⟨Z187,Z7657,Z187,Z187⟩,(R (R Z1409 u75 75) u89 89),(R u112 Z2388 112),Z3821⟩,⟨(R u74 Z504 74),(R (R Z1734 u2 2) u33 33),Z2791,Z6820⟩,⟨Z1009,Z1932,(R Z3104 u128 128),Z6992⟩,⟨Z1149,(R u112 Z2074 112),Z3496,(R (R Z7342 u11 11) u75 75)⟩⟩,⟨⟨⟨Z263,(R (R Z7691 u25 25) u89 89),Z263,Z263⟩,(R (R Z1489 u13 13) u25 25),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3870⟩,⟨(R u77 (R Z670 u73 73) 77),Z1798,Z2841,Z6840⟩,⟨Z1040,Z1968,Z3158,(R (R Z7065 u11 11) u75 75)⟩,⟨Z1184,Z2189,Z3615,(R (R Z7369 u11 11) u75 75)⟩⟩,⟨⟨⟨Z310,(R (R Z7709 u25 25) u89 89),Z310,Z310⟩,(R u96 Z1556 96),Z2674,Z6721⟩,⟨Z894,Z1846,Z2946,(R (R Z6890 u25 25) u89 89)⟩,⟨Z1096,Z1996,Z3256,(R (R Z7127 u25 25) u89 89)⟩,⟨(R u32 Z1203 32),(R u112 Z2274 112),Z3663,Z7497⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),(R (R Z7633 u25 25) u89 89),(R Z139 u75 75),(R Z139 u75 75)⟩,Z1348,(R Z2342 u105 105),Z3769⟩,⟨⟨(R Z378 u16 16),Z7786,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u96 Z1608 96),(R Z2755 u50 50),(R (R Z6776 u11 11) u75 75)⟩,⟨(R Z983 u81 81),(R (R Z1897 u5 5) u33 33),(R u121 Z3038 121),Z6974⟩,⟨Z1137,(R u48 Z2035 48),Z3382,(R (R Z7323 u11 11) u75 75)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z7663,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u32 Z1424 32),(R u48 Z2406 48),Z3826⟩,⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z1749,(R Z2809 u51 51),Z6827⟩,⟨Z1019,Z1951,(R Z3126 u57 57),Z7005⟩,⟨Z1159,(R u41 (R u9 Z2090 9) 41),Z3506,(R (R (R (R Z7347 u11 11) u25 25) u75 75) u89 89)⟩⟩,⟨⟨⟨Z277,(R (R Z7695 u25 25) u89 89),Z277,Z277⟩,(R u77 Z1506 77),(R u112 Z2477 112),Z3885⟩,⟨(R u77 (R u74 Z703 74) 77),(R (R Z1817 u97 97) u115 115),Z2869,Z6855⟩,⟨Z1046,Z1973,(R Z3207 u128 128),(R (R Z7096 u25 25) u89 89)⟩,⟨Z1188,(R u41 Z2203 41),Z3633,(R (R Z7374 u11 11) u75 75)⟩⟩,⟨⟨⟨Z331,(R (R Z7719 u25 25) u89 89),Z331,Z331⟩,Z1570,(R (R Z2678 u114 114) u115 115),Z6728⟩,⟨(R (R Z909 u2 2) u50 50),Z1852,(R (R Z2971 u50 50) u57 57),Z6896⟩,⟨Z1102,Z2007,Z3318,Z7147⟩,⟨(R u96 Z1229 96),(R u112 Z2281 112),Z3670,(R (R Z7514 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R Z7638 u25 25) u89 89),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u74 Z1353 74),(R u48 Z2364 48),Z3793⟩,⟨⟨Z391,Z7805,Z391,Z391⟩,(R u96 Z1645 96),Z2774,(R (R Z6795 u25 25) u89 89)⟩,⟨(R (R Z988 u81 81) u115 115),(R (R Z1918 u97 97) u117 117),Z3061,(R (R Z6983 u25 25) u89 89)⟩,⟨Z1141,(R u112 Z2058 112),Z3397,(R (R Z7329 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z7675,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u96 Z1446 96),(R u112 Z2430 112),Z3842⟩,⟨(R u74 Z607 74),(R (R (R Z1763 u66 66) u97 97) u114 114),Z2823,(R (R Z6831 u25 25) u89 89)⟩,⟨Z1027,Z1956,Z3134,Z7022⟩,⟨Z1163,(R u41 Z2144 41),Z3522,(R (R (R (R Z7351 u11 11) u25 25) u75 75) u89 89)⟩⟩,⟨⟨⟨Z289,(R (R Z7700 u25 25) u89 89),Z289,Z289⟩,(R Z1514 u89 89),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z5199⟩,⟨Z724,Z1821,(R Z2888 u128 128),Z6861⟩,⟨Z1070,Z1977,(R Z3235 u64 64),(R (R Z7118 u25 25) u89 89)⟩,⟨Z1192,(R (R Z2237 u75 75) u105 105),Z3642,(R (R Z7387 u11 11) u75 75)⟩⟩,⟨⟨⟨Z343,(R (R Z7723 u25 25) u89 89),Z343,Z343⟩,(R u32 Z1578 32),(R u49 Z2687 49),Z6739⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z1858,Z2991,(R (R Z6922 u11 11) u75 75)⟩,⟨Z1114,Z2016,Z3328,Z7163⟩,⟨(R u96 Z1238 96),Z2295,Z3704,(R (R Z7567 u25 25) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R Z7584 u25 25) u89 89),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,(R u96 Z1247 96),Z2329,Z3759⟩,⟨⟨Z349,(R (R Z7728 u25 25) u89 89),Z349,Z349⟩,(R u96 Z1601 96),(R u49 Z2698 49),(R (R Z6767 u11 11) u75 75)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z1870,(R (R Z3023 u51 51) u57 57),(R (R Z6928 u11 11) u75 75)⟩,⟨Z1127,Z2022,Z3352,(R (R (R (R Z7309 u11 11) u25 25) u75 75) u89 89)⟩⟩,⟨⟨⟨Z176,Z7651,Z176,Z176⟩,Z1395,(R u112 Z2385 112),Z3813⟩,⟨⟨(R Z405 u80 80),Z7814,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1712,(R (R Z2783 u114 114) u117 117),Z6817⟩,⟨Z993,Z1927,Z3093,(R (R Z6989 u25 25) u89 89)⟩,⟨Z1146,(R u112 Z2070 112),Z3489,(R (R Z7335 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z7684,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,(R u96 Z1457 96),(R u112 Z2435 112),Z3866⟩,⟨(R u77 (R Z666 u73 73) 77),(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z2838 u115 115),(R (R Z6837 u25 25) u89 89)⟩,⟨Z1034,Z1962,Z3147,(R (R Z7060 u11 11) u75 75)⟩,⟨Z1178,(R u74 Z2181 74),Z3589,(R (R Z7362 u11 11) u75 75)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z7706 u25 25) u89 89),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u96 Z1546 96),(R (R Z2652 u50 50) u51 51),Z6713⟩,⟨Z770,Z1838,(R u121 (R u113 Z2924 113) 121),Z6880⟩,⟨(R (R Z1093 u81 81) u117 117),Z1991,Z3253,(R (R Z7124 u25 25) u89 89)⟩,⟨Z1198,(R u48 Z2247 48),Z3651,(R (R Z7397 u11 11) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z7597,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1328 u10 10) u25 25),(R u77 Z2336 77),Z3764⟩,⟨⟨Z353,(R (R Z7732 u25 25) u89 89),Z353,Z353⟩,(R u96 Z1605 96),Z2748,(R (R Z6773 u11 11) u75 75)⟩,⟨Z968,(R (R Z1893 u5 5) u33 33),(R u121 Z3029 121),(R (R Z6960 u25 25) u89 89)⟩,⟨Z1131,Z2028,Z3375,(R (R Z7320 u11 11) u75 75)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z7658,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u32 Z1414 32),(R u112 Z2389 112),Z3823⟩,⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R (R (R Z1735 u2 2) u33 33) u50 50),Z2796,Z6821⟩,⟨Z1016,Z1934,Z3105,Z6997⟩,⟨Z1151,(R u112 Z2076 112),Z3498,(R (R (R (R Z7343 u11 11) u25 25) u75 75) u89 89)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R (R Z7692 u25 25) u89 89),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,(R u77 Z1500 77),(R u112 Z2472 112),Z3875⟩,⟨Z671,(R (R Z1812 u97 97) u115 115),(R Z2864 u64 64),Z6842⟩,⟨Z1041,Z1969,Z3163,(R (R Z7066 u11 11) u75 75)⟩,⟨Z1185,(R u41 Z2191 41),Z3617,(R (R Z7371 u11 11) u75 75)⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R (R Z7710 u25 25) u89 89),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,(R u96 Z1558 96),(R (R Z2675 u114 114) u115 115),Z6722⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z1847,Z2962,Z6891⟩,⟨Z1099,Z2002,(R Z3260 u128 128),Z7128⟩,⟨(R u32 Z1206 32),(R u112 Z2275 112),Z3665,(R (R Z7501 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z7634 u25 25) u89 89),Z141,Z141⟩,(R u74 Z1349 74),(R u48 Z2350 48),Z3771⟩,⟨⟨Z380,Z7787,Z380,Z380⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R Z2756 u50 50),(R (R Z6777 u11 11) u75 75)⟩,⟨(R (R Z984 u81 81) u115 115),Z1899,(R Z3050 u115 115),Z6978⟩,⟨Z1138,(R u48 Z2038 48),Z3385,(R (R Z7324 u11 11) u75 75)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z7664,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u96 Z1440 96),(R u48 Z2408 48),Z3829⟩,⟨Z565,(R (R Z1760 u66 66) u97 97),(R Z2810 u51 51),Z6828⟩,⟨Z1022,Z1953,(R Z3130 u57 57),Z7006⟩,⟨Z1160,(R u41 (R u9 Z2096 9) 41),Z3517,(R (R (R (R Z7348 u11 11) u25 25) u75 75) u89 89)⟩⟩,⟨⟨⟨Z281,(R (R Z7696 u25 25) u89 89),Z281,Z281⟩,Z1507,(R u112 Z2478 112),Z4807⟩,⟨(R u77 (R u74 Z704 74) 77),Z1818,Z2870,Z6858⟩,⟨(R (R Z1065 u5 5) u17 17),Z1974,(R Z3208 u128 128),Z7097⟩,⟨Z1189,(R Z2214 u11 11),Z3635,(R (R Z7376 u11 11) u75 75)⟩⟩,⟨⟨⟨Z332,(R (R Z7720 u25 25) u89 89),Z332,Z332⟩,(R u32 Z1573 32),(R Z2680 u114 114),Z6730⟩,⟨Z920,Z1854,(R u121 Z2973 121),Z6898⟩,⟨Z1104,Z2009,Z3320,Z7149⟩,⟨(R u96 Z1232 96),(R u112 Z2285 112),Z3684,(R (R Z7517 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z172,(R (R Z7639 u25 25) u89 89),Z172,Z172⟩,(R Z1355 u89 89),(R u112 Z2375 112),Z3794⟩,⟨⟨Z392,Z7808,Z392,Z392⟩,(R u96 Z1648 96),Z2776,Z6796⟩,⟨Z989,(R (R Z1920 u97 97) u117 117),Z3080,(R (R Z6984 u25 25) u89 89)⟩,⟨Z1142,(R u112 Z2061 112),Z3451,(R (R Z7330 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7677,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1450 96),(R u112 Z2431 112),Z3847⟩,⟨(R (R Z616 u75 75) u80 80),Z1765,Z2833,(R (R Z6833 u25 25) u89 89)⟩,⟨Z1028,Z1957,(R u121 Z3137 121),(R (R Z7055 u11 11) u75 75)⟩,⟨Z1164,(R u74 Z2177 74),Z3524,(R (R (R (R Z7352 u11 11) u25 25) u75 75) u89 89)⟩⟩,⟨⟨⟨Z293,(R (R Z7701 u25 25) u89 89),Z293,Z293⟩,(R u32 Z1520 32),Z2628,Z5343⟩,⟨(R (R (R Z747 u11 11) u13 13) u16 16),Z1822,(R Z2890 u128 128),Z6862⟩,⟨Z1071,Z1978,(R Z3236 u64 64),(R (R Z7119 u25 25) u89 89)⟩,⟨Z1193,(R (R Z2238 u75 75) u105 105),Z3644,(R (R Z7390 u11 11) u75 75)⟩⟩,⟨⟨⟨Z344,(R (R Z7724 u25 25) u89 89),Z344,Z344⟩,(R u32 Z1579 32),(R u49 Z2688 49),Z6740⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z1859,(R Z2998 u114 114),(R (R Z6923 u11 11) u75 75)⟩,⟨Z1122,Z2017,Z3335,Z7166⟩,⟨(R u96 Z1241 96),(R u41 Z2300 41),Z3721,(R (R Z7578 u25 25) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),(R (R Z7587 u25 25) u89 89),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1307,(R u77 Z2330 77),Z3761⟩,⟨⟨Z350,(R (R Z7729 u25 25) u89 89),Z350,Z350⟩,(R u96 Z1602 96),(R u49 Z2699 49),(R (R (R (R Z6768 u11 11) u25 25) u75 75) u89 89)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z1871,(R (R Z3025 u51 51) u57 57),(R (R Z6931 u11 11) u75 75)⟩,⟨Z1128,Z2023,Z3357,(R (R Z7310 u11 11) u75 75)⟩⟩,⟨⟨⟨Z177,Z7654,Z177,Z177⟩,Z1404,(R u112 Z2386 112),Z3817⟩,⟨⟨(R u74 Z498 74),Z7845,(R u74 Z498 74),(R u74 Z498 74)⟩,Z1723,(R (R Z2785 u114 114) u117 117),(R (R Z6818 u25 25) u89 89)⟩,⟨Z999,Z1930,(R Z3101 u128 128),(R (R Z6990 u25 25) u89 89)⟩,⟨Z1147,(R u112 Z2071 112),Z3491,(R (R Z7337 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),(R (R Z7688 u25 25) u89 89),(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,(R u96 Z1458 96),(R u112 Z2436 112),Z3868⟩,⟨(R u77 (R Z667 u73 73) 77),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z2839 u115 115) u117 117),(R (R Z6838 u25 25) u89 89)⟩,⟨Z1035,Z1963,(R u121 Z3150 121),(R (R Z7063 u11 11) u75 75)⟩,⟨Z1180,(R u74 Z2182 74),Z3613,(R (R Z7365 u11 11) u75 75)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z7707 u25 25) u89 89),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u96 Z1547 96),Z2671,(R (R Z6715 u11 11) u75 75)⟩,⟨(R (R Z775 u75 75) u80 80),Z1840,(R u121 (R u113 Z2930 113) 121),Z6888⟩,⟨(R (R Z1094 u81 81) u117 117),Z1993,Z3254,(R (R Z7125 u25 25) u89 89)⟩,⟨Z1199,(R u112 Z2269 112),Z3656,(R (R Z7490 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z7601,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1330 u10 10) u25 25),(R u77 Z2337 77),Z3765⟩,⟨⟨Z354,Z7735,Z354,Z354⟩,(R u96 Z1606 96),Z2750,(R (R Z6774 u11 11) u75 75)⟩,⟨Z970,(R (R Z1894 u5 5) u33 33),Z3035,Z6961⟩,⟨Z1133,Z2030,Z3378,(R (R (R (R Z7321 u11 11) u25 25) u75 75) u89 89)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z7659,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u32 Z1418 32),(R u48 Z2403 48),Z3824⟩,⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R (R (R Z1736 u2 2) u33 33) u50 50),Z2797,Z6823⟩,⟨Z1017,Z1937,Z3115,Z7001⟩,⟨Z1152,(R u41 Z2084 41),Z3500,(R (R (R (R Z7344 u11 11) u25 25) u75 75) u89 89)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z7693 u25 25) u89 89),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1501,(R u112 Z2473 112),Z3880⟩,⟨(R (R (R Z694 u10 10) u13 13) u16 16),(R (R Z1814 u97 97) u115 115),(R Z2865 u64 64),Z6850⟩,⟨Z1042,Z1971,Z3189,(R (R Z7067 u11 11) u75 75)⟩,⟨Z1186,(R u41 Z2192 41),Z3619,(R (R Z7372 u11 11) u75 75)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R (R Z7711 u25 25) u89 89),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R u96 Z1559 96),(R (R Z2676 u114 114) u115 115),Z6723⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z1848,(R (R Z2967 u50 50) u57 57),Z6892⟩,⟨Z1100,Z2004,(R Z3261 u128 128),Z7133⟩,⟨(R u32 Z1210 32),(R u112 Z2279 112),Z3666,(R (R Z7512 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z160,(R (R Z7635 u25 25) u89 89),Z160,Z160⟩,(R u74 Z1350 74),(R u48 Z2352 48),Z3773⟩,⟨⟨Z382,Z7790,Z382,Z382⟩,(R u96 Z1643 96),(R Z2757 u50 50),(R (R Z6778 u11 11) u75 75)⟩,⟨(R (R Z985 u81 81) u115 115),Z1901,Z3052,Z6981⟩,⟨Z1139,(R u48 Z2044 48),Z3388,(R (R Z7326 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7666,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1444 96),(R u112 Z2428 112),Z3830⟩,⟨(R u74 Z605 74),(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z2813 u51 51),(R (R Z6829 u25 25) u89 89)⟩,⟨Z1024,Z1954,(R Z3131 u57 57),Z7008⟩,⟨Z1161,(R (R u41 (R Z2104 u33 33) 41) u57 57),Z3519,(R (R (R (R Z7349 u11 11) u25 25) u75 75) u89 89)⟩⟩,⟨⟨⟨Z282,(R (R Z7697 u25 25) u89 89),Z282,Z282⟩,(R u77 Z1508 77),(R u112 Z2481 112),Z4808⟩,⟨(R u77 Z706 77),Z1819,Z2872,Z6859⟩,⟨(R (R Z1067 u5 5) u17 17),Z1975,(R Z3210 u128 128),(R (R Z7107 u25 25) u89 89)⟩,⟨Z1190,Z2223,Z3639,(R (R Z7383 u11 11) u75 75)⟩⟩,⟨⟨⟨Z333,(R (R Z7721 u25 25) u89 89),Z333,Z333⟩,(R u32 Z1574 32),(R u49 Z2682 49),(R (R Z6732 u11 11) u75 75)⟩,⟨(R (R Z930 u66 66) u81 81),Z1856,(R u121 Z2976 121),(R (R Z6920 u11 11) u75 75)⟩,⟨Z1105,Z2014,Z3322,Z7151⟩,⟨(R u96 Z1235 96),(R u112 Z2286 112),Z3697,Z7525⟩⟩⟩,⟨⟨⟨⟨Z173,(R (R Z7640 u25 25) u89 89),Z173,Z173⟩,Z1360,(R u112 Z2376 112),Z3795⟩,⟨⟨(R Z401 u80 80),Z7810,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u96 Z1649 96),Z2780,(R (R Z6807 u25 25) u89 89)⟩,⟨Z990,(R (R Z1922 u97 97) u117 117),Z3086,(R (R Z6986 u25 25) u89 89)⟩,⟨Z1143,(R u112 Z2064 112),Z3455,(R (R (R (R Z7332 u11 11) u25 25) u75 75) u89 89)⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z7678,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,(R u96 Z1451 96),(R u112 Z2432 112),Z3852⟩,⟨(R u77 Z654 77),Z1770,(R (R Z2834 u115 115) u117 117),(R (R Z6834 u25 25) u89 89)⟩,⟨Z1029,Z1958,Z3141,(R (R Z7056 u11 11) u75 75)⟩,⟨Z1167,(R u74 Z2178 74),Z3525,(R (R Z7353 u11 11) u75 75)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z7702 u25 25) u89 89),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u32 Z1523 32),(R (R Z2649 u50 50) u51 51),Z5354⟩,⟨(R u77 Z764 77),Z1826,(R Z2891 u128 128),Z6869⟩,⟨(R Z1089 u81 81),Z1988,Z3248,(R (R Z7120 u25 25) u89 89)⟩,⟨Z1194,(R (R Z2239 u75 75) u105 105),Z3645,(R (R Z7392 u11 11) u75 75)⟩⟩,⟨⟨⟨Z346,(R (R Z7725 u25 25) u89 89),Z346,Z346⟩,(R u32 Z1581 32),(R u49 Z2692 49),Z6742⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z1860,Z2999,(R (R Z6924 u11 11) u75 75)⟩,⟨Z1124,Z2018,Z3337,Z7167⟩,⟨(R u96 Z1242 96),(R u41 Z2306 41),Z3735,(R (R Z7579 u25 25) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z117 65),Z7591,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1322,(R u77 Z2331 77),Z3762⟩,⟨⟨Z351,(R (R Z7730 u25 25) u89 89),Z351,Z351⟩,(R u96 Z1603 96),(R u49 Z2700 49),(R (R Z6770 u11 11) u75 75)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z1873,(R u121 Z3026 121),(R (R Z6948 u25 25) u89 89)⟩,⟨Z1129,Z2025,Z3372,(R (R Z7311 u11 11) u75 75)⟩⟩,⟨⟨⟨Z186,Z7656,Z186,Z186⟩,(R (R Z1407 u75 75) u89 89),(R u112 Z2387 112),Z3820⟩,⟨(R u74 Z501 74),(R (R Z1733 u33 33) u50 50),Z2787,Z6819⟩,⟨Z1005,Z1931,(R Z3103 u128 128),(R (R Z6991 u25 25) u89 89)⟩,⟨Z1148,(R u112 Z2073 112),Z3495,(R (R Z7339 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7689 u25 25) u89 89),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1466,(R u112 Z2437 112),Z3869⟩,⟨(R u77 (R Z669 u73 73) 77),Z1796,Z2840,Z6839⟩,⟨Z1036,Z1967,(R Z3155 u117 117),(R (R Z7064 u11 11) u75 75)⟩,⟨Z1181,(R Z2183 u105 105),Z3614,(R (R Z7366 u11 11) u75 75)⟩⟩,⟨⟨⟨Z300,(R (R Z7708 u25 25) u89 89),Z300,Z300⟩,(R u96 Z1549 96),Z2673,(R (R Z6720 u25 25) u89 89)⟩,⟨Z883,Z1845,(R u121 (R (R Z2942 u89 89) u105 105) 121),Z6889⟩,⟨Z1095,Z1995,Z3255,(R (R Z7126 u25 25) u89 89)⟩,⟨Z1200,(R u112 Z2273 112),Z3661,Z7491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z7608,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u74 Z1347 74),(R u77 Z2341 77),Z3767⟩,⟨⟨(R Z377 u16 16),Z7740,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u96 Z1607 96),Z2754,(R (R Z6775 u11 11) u75 75)⟩,⟨Z979,(R (R Z1896 u5 5) u33 33),(R u121 Z3037 121),(R (R Z6971 u25 25) u89 89)⟩,⟨Z1134,(R u48 Z2032 48),Z3380,(R (R Z7322 u11 11) u75 75)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z7662,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u32 Z1420 32),(R u48 Z2405 48),Z3825⟩,⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R (R (R Z1737 u2 2) u33 33) u50 50),Z2807,Z6826⟩,⟨Z1018,Z1943,Z3121,Z7003⟩,⟨Z1154,(R u41 (R u9 Z2087 9) 41),Z3505,(R (R (R (R Z7345 u11 11) u25 25) u75 75) u89 89)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R Z7694 u25 25) u89 89),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u77 Z1502 77),(R u112 Z2474 112),Z3881⟩,⟨(R u77 (R u74 Z702 74) 77),(R (R Z1815 u97 97) u115 115),Z2867,Z6852⟩,⟨Z1044,Z1972,Z3193,Z7091⟩,⟨Z1187,Z2197,Z3632,(R (R Z7373 u11 11) u75 75)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z7718 u25 25) u89 89),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u96 Z1560 96),(R (R Z2677 u114 114) u115 115),Z6727⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z1850,(R (R Z2970 u50 50) u57 57),Z6895⟩,⟨Z1101,Z2006,(R Z3262 u128 128),Z7144⟩,⟨(R u32 Z1221 32),(R u112 Z2280 112),Z3668,(R (R Z7513 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R Z7637 u25 25) u89 89),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1351,(R u48 Z2359 48),Z3774⟩,⟨⟨Z383,Z7793,Z383,Z383⟩,(R u96 Z1644 96),(R Z2759 u50 50),Z6794⟩,⟨(R (R Z986 u81 81) u115 115),Z1906,Z3054,(R (R Z6982 u25 25) u89 89)⟩,⟨Z1140,(R u48 Z2050 48),Z3395,(R (R Z7327 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z7674,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,(R u96 Z1445 96),(R u112 Z2429 112),Z3831⟩,⟨(R u74 Z606 74),(R (R (R Z1762 u66 66) u97 97) u114 114),Z2822,(R (R Z6830 u25 25) u89 89)⟩,⟨Z1025,Z1955,(R u121 Z3132 121),Z7011⟩,⟨Z1162,Z2136,Z3521,(R (R (R (R Z7350 u11 11) u25 25) u75 75) u89 89)⟩⟩,⟨⟨⟨Z283,(R (R Z7699 u25 25) u89 89),Z283,Z283⟩,(R u77 Z1512 77),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z5079⟩,⟨(R u77 Z707 77),Z1820,Z2873,Z6860⟩,⟨(R (R Z1068 u5 5) u17 17),Z1976,Z3211,Z7113⟩,⟨Z1191,Z2232,Z3641,(R (R Z7384 u11 11) u75 75)⟩⟩,⟨⟨⟨Z334,(R (R Z7722 u25 25) u89 89),Z334,Z334⟩,(R u32 Z1577 32),(R u49 Z2686 49),(R (R Z6737 u25 25) u89 89)⟩,⟨(R (R Z931 u81 81) u114 114),Z1857,(R u121 Z2982 121),(R (R (R (R Z6921 u11 11) u25 25) u75 75) u89 89)⟩,⟨Z1112,Z2015,Z3326,Z7159⟩,⟨(R u96 Z1236 96),(R u112 Z2287 112),Z3703,Z7535⟩⟩⟩,⟨⟨⟨⟨Z174,(R (R Z7641 u25 25) u89 89),Z174,Z174⟩,Z1369,(R u112 Z2377 112),Z3799⟩,⟨⟨(R Z403 u80 80),Z7811,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u96 Z1652 96),(R (R Z2781 u114 114) u117 117),Z6808⟩,⟨Z991,(R (R Z1923 u97 97) u117 117),Z3087,(R (R Z6987 u25 25) u89 89)⟩,⟨Z1144,(R u112 Z2065 112),Z3460,(R (R Z7333 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z7681,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u96 Z1452 96),(R u112 Z2433 112),Z3854⟩,⟨(R u77 Z660 77),(R (R Z1786 u33 33) u51 51),(R (R Z2835 u115 115) u117 117),(R (R Z6835 u25 25) u89 89)⟩,⟨Z1030,Z1959,(R u121 Z3143 121),(R (R (R (R Z7057 u11 11) u25 25) u75 75) u89 89)⟩,⟨Z1175,Z2179,Z3564,(R (R Z7356 u11 11) u75 75)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z7703 u25 25) u89 89),(R Z295 u66 66),(R Z295 u66 66)⟩,(R u32 Z1530 32),(R (R Z2650 u50 50) u51 51),Z5384⟩,⟨(R u77 Z765 77),Z1828,(R Z2892 u128 128),Z6874⟩,⟨(R (R Z1090 u81 81) u117 117),Z1989,Z3251,(R (R Z7122 u25 25) u89 89)⟩,⟨Z1195,(R (R Z2241 u75 75) u105 105),Z3647,(R (R Z7394 u11 11) u75 75)⟩⟩,⟨⟨⟨Z347,(R (R Z7726 u25 25) u89 89),Z347,Z347⟩,(R u96 Z1599 96),(R u49 Z2693 49),Z6745⟩,⟨Z936,Z1866,Z3009,(R (R Z6926 u11 11) u75 75)⟩,⟨Z1125,Z2019,Z3339,Z7169⟩,⟨(R u96 Z1244 96),(R u41 Z2312 41),Z3756,(R (R Z7580 u25 25) u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20836 ok20836)
