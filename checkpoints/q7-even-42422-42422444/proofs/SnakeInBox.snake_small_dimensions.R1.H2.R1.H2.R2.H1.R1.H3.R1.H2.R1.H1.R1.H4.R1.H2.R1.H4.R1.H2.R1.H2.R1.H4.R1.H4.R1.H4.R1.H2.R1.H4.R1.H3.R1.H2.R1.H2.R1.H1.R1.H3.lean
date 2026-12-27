import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s36679 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227975) (lf 9002902911963730853926) (lf 155653)) (node (lf 131403384938639) (lf 7895918118056491204636) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858300615) (lf 9150566947541339553850) (lf 114912858300615) (lf 114912858300615)) (node (lf 1957999) (lf 738665112927502344) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 3187075) (lf 8781596046065551425610) (lf 13892722831)) (node (lf 34638307680295) (lf 8043555122140730982430) (lf 34638307680295) (lf 34638307680295)) (node (lf 1761367) (lf 1125988426656464904) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863540) (lf 8781388846397831544844) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10404369013426366930962) (lf 6863008529720864587792) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4094124085) (lf 7822230227550390878248) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139083) (lf 1157560354500165658) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658288700) (lf 9002812826777043746830) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11544101029) (lf 6641611576436974796824) (lf 11544101029) (lf 11544101029)) (node (lf 1671368) (lf 8855274920576303972398) (lf 1671368) (lf 1671368)) (node (lf 761937) (lf 1157540566511796298) (lf 761937) (lf 761937)) (node (lf 3408145) (lf 1071941381092376602) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40133315338245) (lf 3359055) (lf 7453376416366379712562) (lf 40133315338245)) (node (lf 11879702673) (lf 7600833263271384809500) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125297806) (lf 8043744299713359953998) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485263) (lf 9002812823478508863496) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7674638256168252850316) (lf 3473791) (lf 9003083080138081812562) (lf 7674638256168252850316)) (node (lf 1107989974287311026) (lf 6863008537417445982238) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 135804653068499) (lf 1157540562351046668) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204310421719) (lf 9224173754562449391628) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10478164998020239958042) (lf 9372026932528314974224) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16980091061) (lf 8043618178033072422952) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029609626) (lf 1157560355171254308) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138711704186097745982) (lf 1107963581578444814) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1384489) (lf 6863008534118911098904) (lf 1384489) (lf 1384489)) (node (lf 1477229061658451976) (lf 9298140893534214635566) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1777825) (lf 1157560358258262098) (lf 1777825) (lf 1777825)) (node (lf 3277083) (lf 9002758795676143108132) (lf 3277083) (lf 3277083)))) (node (node (node (lf 110512261243017) (lf 3408225) (lf 9076743938051301589042) (lf 110512261243017)) (node (lf 133603213615283) (lf 7600896313666168111132) (lf 133603213615283) (lf 133603213615283)) (node (lf 16174948553) (lf 9298239994716249522262) (lf 16174948553) (lf 16174948553)) (node (lf 16175194321) (lf 9224317867551502254088) (lf 16175194321) (lf 16175194321))) (node (node (lf 14228553884) (lf 6862891436130552741904) (lf 14228553884) (lf 14228553884)) (node (lf 12416639129) (lf 7527172388865490616350) (lf 12416639129) (lf 12416639129)) (node (lf 5973286937) (lf 1157536164438687758) (lf 5973286937) (lf 5973286937)) (node (lf 13872528070710125068344) (lf 1071933684510982156) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 6375596047) (lf 6715326495137909162008) (lf 6375596047) (lf 6375596047)) (node (lf 12819325087) (lf 9372062974519473537064) (lf 12819325087) (lf 12819325087)) (node (lf 16980353243) (lf 1157560355305472038) (lf 16980353243) (lf 16980353243)) (node (lf 1056889) (lf 6567788572444494970906) (lf 1056889) (lf 1056889))) (node (node (lf 163831125229612) (lf 7896107267041817853976) (lf 163831125229612) (lf 163831125229612)) (node (lf 129206509478091) (lf 8855274924974350483510) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911047) (lf 5682227753418909384712) (lf 16040911047) (lf 16040911047)) (node (lf 3424553) (lf 9076689887159191650340) (lf 3424553) (lf 3424553)))) (node (node (node (lf 94568470151309) (lf 3441009) (lf 945864780647383110) (lf 94568470151309)) (node (lf 103915996995749) (lf 9371927859933582409756) (lf 103915996995749) (lf 103915996995749)) (node (lf 1744981) (lf 137449759055994) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 9002650696090946486284) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5972893705) (lf 9150296708473952649232) (lf 5972893705) (lf 5972893705)) (node (lf 8254873627) (lf 9150566932148176764958) (lf 8254873627) (lf 8254873627)) (node (lf 52232909905995) (lf 1157516374034399258) (lf 52232909905995) (lf 52232909905995)) (node (lf 139105067163867) (lf 7305649321597894688782) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 270353) (lf 6862945483724127797272) (lf 270353) (lf 270353)) (node (lf 1564849) (lf 9298122878036193493036) (lf 1564849) (lf 1564849)) (node (lf 8523603999) (lf 945864784204152902) (lf 8523603999) (lf 8523603999)) (node (lf 3416479) (lf 7453376403172240179226) (lf 3416479) (lf 3416479))) (node (node (lf 103365905588388) (lf 9150548914451132366872) (lf 103365905588388) (lf 103365905588388)) (node (lf 13758980237) (lf 9372062982216054931510) (lf 13758980237) (lf 13758980237)) (node (lf 136355549610152) (lf 9076437670186895654920) (lf 136355549610152) (lf 136355549610152)) (node (lf 3309875) (lf 1125990074984267812) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 2483134469) (lf 3375433) (lf 9224281855247157641254) (lf 2483134469)) (node (lf 1071953480082833550) (lf 9297870667660967264284) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122609439695047) (lf 9298239979323086733370) (lf 122609439695047) (lf 122609439695047)) (node (lf 69826438094895) (lf 9224110701968642834440) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 927837191354318991) (lf 3309947) (lf 1071967769371443274) (lf 927837191354318991)) (node (lf 7986405427) (lf 6862972508620426952734) (lf 7986405427) (lf 7986405427)) (node (lf 52232641470535) (lf 693631317086257164) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023543) (lf 6567788564747913576460) (lf 2023543) (lf 2023543))) (node (node (lf 120409073885339) (lf 9297996761853464100880) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094074925) (lf 9371756729744811786280) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356819) (lf 891802890870751265) (lf 138003676356819) (lf 138003676356819)) (node (lf 1153060609606975708) (lf 7748524301755060109326) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1324087980348211239) (lf 7527055291976643887128) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1468220762757857351) (lf 9298077843139431333934) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 106390194915959185433296928) (lf 1157559258209747018) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522833) (lf 9003083049351756234778) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40133852274697) (lf 3277139) (lf 9002902918560800620594) (lf 40133852274697)) (node (lf 16174686381) (lf 6862972507520915324956) (lf 16174686381) (lf 16174686381)) (node (lf 5436465169) (lf 9371909873022863589454) (lf 5436465169) (lf 5436465169)) (node (lf 140203773452463) (lf 7748524298456525225992) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 417811) (lf 5829855753602429288464) (lf 9224471030620763357266) (lf 417811)) (node (lf 1515577) (lf 9297978755151535980574) (lf 1515577) (lf 1515577)) (node (lf 999917878962176198) (lf 1107974028415385612) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 140204310192311) (lf 8781541968785162420236) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12684861595) (lf 6346382606463792283672) (lf 12684861595) (lf 12684861595)) (node (lf 1564735) (lf 7896107275837910876200) (lf 1564735) (lf 1564735)) (node (lf 6241869909) (lf 891803996489564198) (lf 6241869909) (lf 6241869909)) (node (lf 140204578824415) (lf 9076897040647423164430) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 97318121824421) (lf 7822239225953552613400) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490512009) (lf 9372026949020989390894) (lf 13490512009) (lf 13490512009)) (node (lf 1925351) (lf 135250735710316) (lf 1925351) (lf 1925351)) (node (lf 3440925) (lf 7453286336677250744356) (lf 3440925) (lf 3440925)))) (node (node (node (lf 24740957921293) (lf 3514795) (lf 1107983372787744818) (lf 24740957921293)) (node (lf 133053122248883) (lf 8855274910680699322396) (lf 133053122248883) (lf 133053122248883)) (node (lf 50033618231379) (lf 9372081014206750490710) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846332147) (lf 1125974681821478920) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838675987) (lf 8043483056850111528976) (lf 5838675987) (lf 5838675987)) (node (lf 16711622837) (lf 9150485867354883948574) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 141296774512654) (lf 16711885015) (lf 16711885015)) (node (lf 16712114393) (lf 9003083041655174840332) (lf 16712114393) (lf 16712114393))) (node (node (lf 122606218076303) (lf 7600770210677578252312) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325175) (lf 9297942734051098345516) (lf 17114325175) (lf 17114325175)) (node (lf 14832803997) (lf 909824992068845618) (lf 14832803997) (lf 14832803997)) (node (lf 2105593) (lf 747682207786909722) (lf 2105593) (lf 2105593))) (node (node (lf 19998916654) (lf 9298059816646293913624) (lf 19998916654) (lf 19998916654)) (node (lf 128656686547147) (lf 7896134305132256542774) (lf 128656686547147) (lf 128656686547147)) (node (lf 15503777959) (lf 630578721870413832) (lf 15503777959) (lf 15503777959)) (node (lf 3195179) (lf 8781559996377811468324) (lf 3195179) (lf 3195179)))) (node (node (node (lf 918828892453732493) (lf 3539313) (lf 9224317901636362715206) (lf 918828892453732493)) (node (lf 16443154611) (lf 6715371534432717832222) (lf 16443154611) (lf 16443154611)) (node (lf 1531287651155116117) (lf 1157503178686709768) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 66528305913909) (lf 6125012663782550487052) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1269787) (lf 6862963493724590800912) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 9298239963929923944478) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626341195803) (lf 1157533966220705818) (lf 67626341195803) (lf 67626341195803)) (node (lf 138004481663163) (lf 8781388847497343172622) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1319057) (lf 7822176175558769311768) (lf 1319057) (lf 1319057)) (node (lf 1548465) (lf 9372026947921477763116) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 1071965573770756166) (lf 14967070879) (lf 14967070879)) (node (lf 3522821) (lf 9002902905366661087258) (lf 3522821) (lf 3522821))) (node (node (lf 846773498580074636) (lf 9372062965723380514840) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989769868) (lf 8855355991966666555450) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 137454927306954) (lf 7305604282303086018568) (lf 137454927306954) (lf 137454927306954)) (node (lf 3359035) (lf 9076897052742051069988) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1630345) (lf 3195211) (lf 9224317884044176670758) (lf 1630345)) (node (lf 3288719377) (lf 6715371533333206204444) (lf 3288719377) (lf 3288719377)) (node (lf 122609439694991) (lf 9372026963314640552008) (lf 122609439694991) (lf 122609439694991)) (node (lf 1648386740299874350) (lf 747672312182259720) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 44531361898505) (lf 3416479) (lf 9003083075740035301450) (lf 44531361898505)) (node (lf 101717107957927) (lf 8855220868584682405918) (lf 101717107957927) (lf 101717107957927)) (node (lf 7986667603) (lf 738667313360044044) (lf 7986667603) (lf 7986667603)) (node (lf 69826975031351) (lf 9002758782482003574796) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 981886983952629915) (lf 9371864802941729341456) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8389107757) (lf 7896026211044618059816) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356763) (lf 909817293339967524) (lf 138003676356763) (lf 138003676356763)) (node (lf 1153060609204125884) (lf 909805197302775822) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 161631833538599) (lf 8043564126041450856472) (lf 161631833538599) (lf 161631833538599)) (node (lf 118211393167559) (lf 9150512897748741242926) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105567) (lf 1157562556744679498) (lf 2105567) (lf 2105567)) (node (lf 3326231) (lf 9224470999834437779482) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9740205152083120300036) (lf 3424597) (lf 909824988512075826) (lf 9740205152083120300036)) (node (lf 1466419) (lf 9371729701549977747484) (lf 1466419) (lf 1466419)) (node (lf 7583965201) (lf 9298239990318203011150) (lf 7583965201) (lf 7583965201)) (node (lf 8855513644349823500462) (lf 9224263824355973709832) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570453523) (lf 7600743184681767469072) (lf 1126030756914511980) (lf 5570453523)) (node (lf 3825639465) (lf 7600896314765679738910) (lf 3825639465) (lf 3825639465)) (node (lf 1108007568553951430) (lf 1157515273717448718) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9150697582724241866934) (lf 7748542315054057996300) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14832345229) (lf 7526974227183351070744) (lf 14832345229) (lf 14832345229)) (node (lf 8523341883) (lf 9371864816135868874792) (lf 8523341883) (lf 8523341883)) (node (lf 6241820749) (lf 945847192018108454) (lf 6241820749) (lf 6241820749)) (node (lf 140203773386943) (lf 7305649328194964455450) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12416524455) (lf 9297978751853001097240) (lf 12416524455) (lf 12416524455)) (node (lf 14564270217) (lf 9371765743541136310324) (lf 14564270217) (lf 14564270217)) (node (lf 958573) (lf 1157559260625666158) (lf 958573) (lf 958573)) (node (lf 3490079) (lf 9002812838871671652388) (lf 3490079) (lf 3490079)))) (node (node (node (lf 42334217805837) (lf 3342701) (lf 9224443991430813040690) (lf 42334217805837)) (node (lf 64325255864371) (lf 8043681221830785957916) (lf 64325255864371) (lf 64325255864371)) (node (lf 1522266157712302098) (lf 9372063014101892137072) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 16577880275) (lf 9224479997138087886856) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691241491) (lf 6346391609265000529936) (lf 3691241491) (lf 3691241491)) (node (lf 1531963) (lf 8043708244528061857822) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 1157559254183215118) (lf 14564368537) (lf 14564368537)) (node (lf 69827377979451) (lf 6051225688587089690638) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 999887088878043278) (lf 8855148807692109463576) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 9371806279240076607646) (lf 8043618180232095678508) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1826911) (lf 1071954578654478386) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 9224119719063502241818) (lf 3227907) (lf 3227907))) (node (node (lf 7315234853) (lf 7822347312344609701912) (lf 7315234853) (lf 7315234853)) (node (lf 59928820162635) (lf 9371900852629469298742) (lf 59928820162635) (lf 59928820162635)) (node (lf 16712081609) (lf 5682236760618164142088) (lf 16712081609) (lf 16712081609)) (node (lf 3326251) (lf 945846088949710884) (lf 3326251) (lf 3326251)))) (node (node (node (lf 43433863553039) (lf 3309943) (lf 1126008766681940038) (lf 43433863553039)) (node (lf 134702859460773) (lf 7822176178857304195102) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443416787) (lf 801729253485199368) (lf 16443416787) (lf 16443416787)) (node (lf 7852433461) (lf 693631315676971020) (lf 7852433461) (lf 7852433461))) (node (node (lf 50029725442067) (lf 8043555114444149587984) (lf 50029725442067) (lf 50029725442067)) (node (lf 138001260109979) (lf 7379472340983537303592) (lf 138001260109979) (lf 138001260109979)) (node (lf 67626072629275) (lf 1157540563290570778) (lf 67626072629275) (lf 67626072629275)) (node (lf 9372081034554964132026) (lf 7453232281387094294542) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 3557105701) (lf 9150341748868272947224) (lf 3557105701) (lf 3557105701)) (node (lf 1515681) (lf 7379517380278345973806) (lf 1515681) (lf 1515681)) (node (lf 17114587343) (lf 1157559257941311558) (lf 17114587343) (lf 17114587343)) (node (lf 3211529) (lf 909811794372542490) (lf 3211529) (lf 3211529))) (node (node (lf 4228243495) (lf 6420178592157042720796) (lf 4228243495) (lf 4228243495)) (node (lf 61028197556295) (lf 8855364999165921312826) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930637) (lf 9002704737087451774984) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408193) (lf 7748434242956652068902) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 108862792384648) (lf 3342667) (lf 1125991174495895590) (lf 108862792384648)) (node (lf 7583703081) (lf 7895963154052764991516) (lf 7583703081) (lf 7583703081)) (node (lf 131405532684431) (lf 9298140910026889052236) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735783) (lf 7453286321284087955464) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 82209907429036952849055752) (lf 3539325) (lf 1071972167417954386) (lf 82209907429036952849055752)) (node (lf 135801968418983) (lf 6862999530218191224862) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748167) (lf 801717708143345676) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775538359) (lf 801717706734059532) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 33537051025421) (lf 8043744265628499492880) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107357) (lf 7379535391378320605224) (lf 12685107357) (lf 12685107357)) (node (lf 138003407790235) (lf 90168611405860) (lf 138003407790235) (lf 138003407790235)) (node (lf 69826975227999) (lf 9002956941965119864846) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 15503532199) (lf 6715425574329711493144) (lf 15503532199) (lf 15503532199)) (node (lf 14430101703) (lf 9150548926545760272430) (lf 14430101703) (lf 14430101703)) (node (lf 2105565) (lf 1157555960211685458) (lf 2105565) (lf 2105565)) (node (lf 3490073) (lf 7453232293481722200100) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11342651529) (lf 3490139) (lf 9224281861844227407922) (lf 11342651529)) (node (lf 1378133375302656018) (lf 8043600157037493141532) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 14027448465) (lf 9372026969911710318676) (lf 14027448465) (lf 14027448465)) (node (lf 1974385) (lf 9002920909869565952008) (lf 1974385) (lf 1974385))) (node (node (lf 14295670941) (lf 6346382602065745772560) (lf 9224480056511715786868) (lf 14295670941)) (node (lf 8120639529) (lf 8855274911780210950174) (lf 8120639529) (lf 8120639529)) (node (lf 5973401625) (lf 1157522970298957838) (lf 5973401625) (lf 5973401625)) (node (lf 66528440393817) (lf 8781596011980690964492) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 4228112411) (lf 6198817661073102192664) (lf 4228112411) (lf 4228112411)) (node (lf 8523341871) (lf 8043744278822639026216) (lf 8523341871) (lf 8523341871)) (node (lf 6241755165) (lf 1071947981584711718) (lf 6241755165) (lf 6241755165)) (node (lf 9445881518900173848766) (lf 8781388854094412939290) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 12416524453) (lf 7896044216647034552344) (lf 12416524453) (lf 12416524453)) (node (lf 181424653697099) (lf 9372026952319524274228) (lf 181424653697099) (lf 181424653697099)) (node (lf 2023655) (lf 1157562559563251828) (lf 2023655) (lf 2023655)) (node (lf 3227943) (lf 7748524313849688014884) (lf 3227943) (lf 3227943)))) (node (node (node (lf 95118293082253) (lf 3309935) (lf 909835983628353606) (lf 95118293082253)) (node (lf 11363716799950966136882) (lf 8043744272225569259548) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 119861130461395) (lf 88521021857818) (lf 119861130461395) (lf 119861130461395)) (node (lf 16309182643) (lf 7305550241306580729868) (lf 16309182643) (lf 16309182643))) (node (node (lf 1252047977422454802) (lf 7600770206279531741200) (lf 1252047977422454802) (lf 1252047977422454802)) (node (lf 8254906427) (lf 9371873817837565493278) (lf 8254906427) (lf 8254906427)) (node (lf 1794139) (lf 1157562552718147598) (lf 1794139) (lf 1794139)) (node (lf 1702428837122097210) (lf 8781343811501069385742) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1318945) (lf 6346436649659320827928) (lf 1318945) (lf 1318945)) (node (lf 466993) (lf 8043699245025388494892) (lf 466993) (lf 466993)) (node (lf 6376087583) (lf 1157560356110778418) (lf 6376087583) (lf 6376087583)) (node (lf 3293443) (lf 801725403315453978) (lf 3293443) (lf 3293443))) (node (node (lf 90673421238059478307602444) (lf 9298086838244058185752) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124504285802504204) (lf 9150666024534118629430) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 136355549855944) (lf 7748272096877392019464) (lf 136355549855944) (lf 136355549855944)) (node (lf 3506477) (lf 9224317882944665042980) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1216014783430656015) (lf 3449251) (lf 9076897071433748742214) (lf 1216014783430656015)) (node (lf 31339772796967) (lf 6862963501421172195358) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777877) (lf 1157540562082611208) (lf 1777877) (lf 1777877)) (node (lf 139104933028021) (lf 7305649320498383061004) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 50031738740763) (lf 7600842263873569800208) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004373065261210) (lf 7379481348182792060968) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 104576584825608357357895706) (lf 1157555956453589018) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084845) (lf 7453286324582622838798) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3557072901) (lf 7379472332187444281368) (lf 3557072901) (lf 3557072901)) (node (lf 2105505) (lf 9371765740242601426990) (lf 2105505) (lf 2105505)) (node (lf 778333) (lf 1157560357452955718) (lf 778333) (lf 778333)) (node (lf 3211535) (lf 8781596019677272358938) (lf 3211535) (lf 3211535))) (node (node (lf 7449468943) (lf 7379409283991684235292) (lf 7449468943) (lf 7449468943)) (node (lf 61028197523471) (lf 8043744288718243676218) (lf 61028197523471) (lf 61028197523471)) (node (lf 8389500973) (lf 6567779555349635563528) (lf 8389500973) (lf 8389500973)) (node (lf 3522881) (lf 9224173768856100552742) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 17314234372) (lf 3260743) (lf 7748542329347709157414) (lf 17314234372)) (node (lf 131404458745999) (lf 8043492070646436053020) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300559) (lf 9298140900131284402234) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574799) (lf 8781388844198808289288) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11745353871) (lf 3219847) (lf 9002956974950468698186) (lf 11745353871)) (node (lf 4228309043) (lf 9297933719155262193694) (lf 4228309043) (lf 4228309043)) (node (lf 48934106587207) (lf 725157614727577612) (lf 48934106587207) (lf 48934106587207)) (node (lf 1117027414004367540) (lf 9002749775282748817420) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10404369013426501148690) (lf 7896026197850478526480) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4094124077) (lf 7896017203845363302440) (lf 4094124077) (lf 4094124077)) (node (lf 121510733373595) (lf 1125988427864424474) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672121417788) (lf 9076599803072016171022) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12080971941) (lf 6715398552731947221016) (lf 12080971941) (lf 12080971941)) (node (lf 1736904) (lf 9150422825756193669166) (lf 1736904) (lf 1736904)) (node (lf 1056861) (lf 141300801044554) (lf 1056861) (lf 1056861)) (node (lf 3440913) (lf 1098962979259252762) (lf 3440913) (lf 3440913)))) (node (node (node (lf 22541666164741) (lf 3539279) (lf 7748524321546269409330) (lf 22541666164741)) (node (lf 16174686383) (lf 8043555121041219354652) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125265038) (lf 8855401038958056620110) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485231) (lf 9076599799773481287688) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7674638256168252850312) (lf 3506559) (lf 9076870056433054236754) (lf 7674638256168252850312)) (node (lf 1107986675685277862) (lf 7896026205547059920926) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 135804116164807) (lf 141296640294924) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805995245751) (lf 7453376395475658784780) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 85837127663781805736280076) (lf 9372080975723843518480) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12684992669) (lf 7527172394363048755240) (lf 12684992669) (lf 12684992669)) (node (lf 9224362949183415074970) (lf 1125990077601628196) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 115457138711701987074490430) (lf 1125977980356362254) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 22542605918217) (lf 7379517368183718068248) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399367) (lf 9371927869829187059758) (lf 14027399367) (lf 14027399367)) (node (lf 2105553) (lf 1157562557281550418) (lf 2105553) (lf 2105553)) (node (lf 3293467) (lf 9076545771971115532324) (lf 3293467) (lf 3293467)))) (node (node (node (lf 900812294652559497) (lf 3440993) (lf 9224317890641246437426) (lf 900812294652559497)) (node (lf 133603213631667) (lf 7822257242551085383708) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027399313) (lf 9372026971011221946454) (lf 14027399313) (lf 14027399313)) (node (lf 16175194289) (lf 1071931485487726600) (lf 16175194289) (lf 16175194289))) (node (node (lf 116560313417880) (lf 7600761199080276983824) (lf 116560313417880) (lf 116560313417880)) (node (lf 16711622839) (lf 7822320294045380313118) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 945844441963970574) (lf 8120901657) (lf 8120901657)) (node (lf 16712130805) (lf 1098955282677858316) (lf 16712130805) (lf 16712130805))) (node (node (lf 6375858207) (lf 6862900447727854010392) (lf 6375858207) (lf 6375858207)) (node (lf 17114325179) (lf 9372080988917983051816) (lf 17114325179) (lf 17114325179)) (node (lf 14832853149) (lf 1125991177113255974) (lf 14832853149) (lf 14832853149)) (node (lf 1056881) (lf 7305658335394219212826) (lf 1056881) (lf 1056881))) (node (node (lf 163831125229612) (lf 8043681219631762702360) (lf 163831125229612) (lf 163831125229612)) (node (lf 129207314784459) (lf 9297996782744185028662) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911015) (lf 6124949611188743929864) (lf 16040911015) (lf 16040911015)) (node (lf 3457321) (lf 9224263839749136498724) (lf 3457321) (lf 3457321)))) (node (node (node (lf 112160656195725) (lf 3457393) (lf 8781596043866528170054) (lf 112160656195725)) (node (lf 12685058227) (lf 9372026939125384740892) (lf 12685058227) (lf 12685058227)) (node (lf 1531274456747122770) (lf 725156514947497992) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 68727597867061) (lf 9076437672385918910476) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10330573028833030774792) (lf 9297870661063897497616) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 94905178124558541550665754) (lf 9298140884738121613342) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626341195859) (lf 801729254693158938) (lf 67626341195859) (lf 67626341195859)) (node (lf 139105067163835) (lf 7453223274187839537166) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 1319071) (lf 7379454317788934766616) (lf 1319071) (lf 1319071)) (node (lf 1564833) (lf 8855419034664868462636) (lf 1564833) (lf 1564833)) (node (lf 14967070935) (lf 1157540566243360838) (lf 14967070935) (lf 14967070935)) (node (lf 3449251) (lf 7748524308352129875994) (lf 3449251) (lf 3449251))) (node (node (lf 96768634421388) (lf 9371909843336049639448) (lf 96768634421388) (lf 96768634421388)) (node (lf 121509793849485) (lf 9372080996614564446262) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846282987) (lf 9224011622776840503304) (lf 16846282987) (lf 16846282987)) (node (lf 3326259) (lf 9003083054849314373668) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1170955695131000837) (lf 3457353) (lf 945847188461338662) (lf 1170955695131000837)) (node (lf 1071961176731410574) (lf 9371657643955939688476) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405532717255) (lf 9372026955618059157562) (lf 131405532717255) (lf 131405532717255)) (node (lf 1648379043718479918) (lf 6567788562548890320904) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1187857) (lf 3342715) (lf 1098989367538319434) (lf 1187857)) (node (lf 4228309031) (lf 7379481342685233922078) (lf 4228309031) (lf 4228309031)) (node (lf 6376054867) (lf 1157509776025010188) (lf 6376054867) (lf 6376054867)) (node (lf 69827109511255) (lf 7305658327697637818380) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 120409073901723) (lf 9371783738148436525072) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094074909) (lf 7379517376979811090472) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066907) (lf 891802896977936420) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153060609606975676) (lf 891790798793261070) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1324087980348211239) (lf 7600842268271616311320) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 179225630408775) (lf 7896134300734210031662) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827037) (lf 1107996569813041226) (lf 1827037) (lf 1827037)) (node (lf 3211543) (lf 9076870025646728658970) (lf 3211543) (lf 3211543)))) (node (node (node (lf 40134926016521) (lf 3293523) (lf 9076689894855773044786) (lf 40134926016521)) (node (lf 11879653521) (lf 7600842270470639566876) (lf 11879653521) (lf 11879653521)) (node (lf 7583965261) (lf 9298140911126400680014) (lf 7583965261) (lf 7583965261)) (node (lf 140203773255855) (lf 891787500258377736) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 679955) (lf 6346364587667236257808) (lf 9224480037820018114642) (lf 679955)) (node (lf 3825655861) (lf 9371765731446508404766) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568621101266) (lf 1157560353560641548) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9372063017957968363734) (lf 9002902897670079692812) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14832345243) (lf 6420169582758764707864) (lf 14832345243) (lf 14832345243)) (node (lf 4228341815) (lf 8043681228427855724584) (lf 4228341815) (lf 4228341815)) (node (lf 6241869901) (lf 1157533967026012198) (lf 6241869901) (lf 6241869901)) (node (lf 140204578824383) (lf 9224470993237368012814) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 101716168335525) (lf 7896026202248525037592) (lf 101716168335525) (lf 101716168335525)) (node (lf 1712329) (lf 9298276001523035996206) (lf 1712329) (lf 1712329)) (node (lf 1990887) (lf 141303753916524) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 7748434241857140441124) (lf 3473693) (lf 3473693)))) (node (node (node (lf 42333143965709) (lf 3539297) (lf 1125997771565662258) (lf 42333143965709)) (node (lf 133053390684339) (lf 9150422815860589019164) (lf 133053390684339) (lf 133053390684339)) (node (lf 1522266157846528083) (lf 9298239996915272777818) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16443662547) (lf 9003083039456151584776) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691241497) (lf 8855139796094808195088) (lf 3691241497) (lf 3691241497)) (node (lf 12416524441) (lf 9298059819944828796958) (lf 12416524441) (lf 12416524441)) (node (lf 14564384921) (lf 1071945231530573838) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812229816) (lf 9076870017950147264524) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 122608365592731) (lf 7822131139562495524888) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819226783) (lf 9371729710346070769708) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 1157536166854606898) (lf 16980353229) (lf 16980353229)) (node (lf 2105585) (lf 8781397861293667696666) (lf 2105585) (lf 2105585))) (node (node (lf 1417261) (lf 9371846792941266337816) (lf 1417261) (lf 1417261)) (node (lf 128657491853515) (lf 8855364996966898057270) (lf 128657491853515) (lf 128657491853515)) (node (lf 16175128777) (lf 8781280757807751200776) (lf 16175128777) (lf 16175128777)) (node (lf 3244331) (lf 9002920925262728740900) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1171471) (lf 3211639) (lf 1071965570348187718) (lf 1171471)) (node (lf 12416622757) (lf 6862945487022662680606) (lf 12416622757) (lf 12416622757)) (node (lf 14564368595) (lf 725164211529007112) (lf 14564368595) (lf 14564368595)) (node (lf 8389566549) (lf 6567734521552385032204) (lf 8389566549) (lf 8389566549))) (node (node (lf 32437673631771) (lf 7527046280379342618640) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276699) (lf 9372026940224896368670) (lf 105015911276699) (lf 105015911276699)) (node (lf 67626072694859) (lf 909815645750247450) (lf 67626072694859) (lf 67626072694859)) (node (lf 9372081034555501134042) (lf 9002749776382260445198) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1351717) (lf 7895963151853741735960) (lf 1351717) (lf 1351717)) (node (lf 1548449) (lf 9372080991117006307372) (lf 1548449) (lf 1548449)) (node (lf 14967038159) (lf 1157555959406379078) (lf 14967038159) (lf 14967038159)) (node (lf 3547567) (lf 9076689881661633511450) (lf 3547567) (lf 3547567))) (node (node (lf 1433647) (lf 9372080980121890029592) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 9298077849736501100602) (lf 1695823) (lf 1695823)) (node (lf 8389533805) (lf 7453178234893030866952) (lf 8389533805) (lf 8389533805)) (node (lf 3506491) (lf 9224471005331995918372) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1368207) (lf 3244363) (lf 1071947978162143270) (lf 1368207)) (node (lf 3288702993) (lf 6862945485923151052828) (lf 3288702993) (lf 3288702993)) (node (lf 131405532717199) (lf 9372081006510169096264) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735787) (lf 9002758780282980319240) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 44531361882121) (lf 3441021) (lf 9076897073632771997770) (lf 44531361882121)) (node (lf 135802102669491) (lf 9150368773764572102686) (lf 135802102669491) (lf 135802102669491)) (node (lf 7986733143) (lf 1157515273583230988) (lf 7986733143) (lf 7986733143)) (node (lf 1684412239320891446) (lf 9076545758776975998988) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 119859250954395) (lf 7896134284241535614992) (lf 119859250954395) (lf 119859250954395)) (node (lf 8389107741) (lf 8043600163634562908200) (lf 8389107741) (lf 8389107741)) (node (lf 138003407855819) (lf 1157536165915082788) (lf 138003407855819) (lf 138003407855819)) (node (lf 2089087) (lf 9002920913168100835342) (lf 2089087) (lf 2089087))) (node (node (lf 100617059377319) (lf 9150368770466037219352) (lf 100617059377319) (lf 100617059377319)) (node (lf 127007486189767) (lf 9298086850338686091310) (lf 127007486189767) (lf 127007486189767)) (node (lf 1826977) (lf 115459526328402) (lf 1826977) (lf 1826977)) (node (lf 3408153) (lf 9224480007033692536858) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10268844169) (lf 3473749) (lf 8781560004074392862770) (lf 10268844169)) (node (lf 32439284441139) (lf 8043591149838238384156) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448525) (lf 9372026966613175435342) (lf 14027448525) (lf 14027448525)) (node (lf 9372026984762365821102) (lf 7748542312855034740744) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12147990681) (lf 7895891089861657165840) (lf 1108019656671527020) (lf 12147990681)) (node (lf 3825639449) (lf 7822257243650597011486) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 747686058359308302) (lf 1777753) (lf 1777753)) (node (lf 9372063017957162926262) (lf 8781559983183671934988) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 8117414157133615939724) (lf 7600761203478323494936) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228309023) (lf 7822347321140702724136) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 1157540564095877158) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099734106334) (lf 7453223280784909303834) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 97318121808009) (lf 9371765728147973521432) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646729) (lf 8043618184630142189620) (lf 1646729) (lf 1646729)) (node (lf 892965) (lf 1157560360137310318) (lf 892965) (lf 892965)) (node (lf 3522847) (lf 9076599815166644076580) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9887797112474236461060) (lf 3211631) (lf 9076897060438632464434) (lf 9887797112474236461060)) (node (lf 64325524299827) (lf 7600977378459460927516) (lf 64325524299827) (lf 64325524299827)) (node (lf 1522266157846519826) (lf 9372081028500401651824) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 16577880243) (lf 5682236762817187397644) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838725139) (lf 6420178585559972954128) (lf 5838725139) (lf 5838725139)) (node (lf 4094124083) (lf 8855364983772758523934) (lf 4094124083) (lf 4094124083)) (node (lf 16711885001) (lf 1107974028549603342) (lf 16711885001) (lf 16711885001)) (node (lf 68727731871803) (lf 7305604285601620901902) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 999903581619609754) (lf 9150296712871999160344) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 516157) (lf 8855274919476792344620) (lf 516157) (lf 516157)) (node (lf 6376087639) (lf 1157555958064201778) (lf 6376087639) (lf 6376087639)) (node (lf 3252619) (lf 7305712378589747757082) (lf 3252619) (lf 3252619))) (node (node (lf 7315365933) (lf 7896134288639582126104) (lf 7315365933) (lf 7315365933)) (node (lf 59929625469003) (lf 8043744286519220420662) (lf 59929625469003) (lf 59929625469003)) (node (lf 16712081577) (lf 6051171642093026263048) (lf 16712081577) (lf 16712081577)) (node (lf 3391789) (lf 8781596025174830497828) (lf 3391789) (lf 3391789)))) (node (node (node (lf 43433863667727) (lf 3375481) (lf 9003083073541012045894) (lf 43433863667727)) (node (lf 16443154597) (lf 8043537107742221467678) (lf 16443154597) (lf 16443154597)) (node (lf 1745107) (lf 891801246032773128) (lf 1745107) (lf 1745107)) (node (lf 139104664576213) (lf 9224065668171392303116) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 50031738724379) (lf 9297933711458680799248) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844221082) (lf 7600833269868454576168) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 104576584825608357357961290) (lf 88521021685786) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9298289549712696230074) (lf 747675610717143054) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 2751766533) (lf 9297915701458217795608) (lf 2751766533) (lf 2751766533)) (node (lf 2105529) (lf 7600878309163263246382) (lf 2105529) (lf 2105529)) (node (lf 14966972575) (lf 1107994367903711265) (lf 14966972575) (lf 14966972575)) (node (lf 3178765) (lf 9002920919765170602010) (lf 3178765) (lf 3178765))) (node (node (lf 3154436111) (lf 6641539521041959993372) (lf 3154436111) (lf 3154436111)) (node (lf 43435743043599) (lf 9298086856935755857978) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930605) (lf 9076491713382424199176) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440961) (lf 801732000385220646) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1122313) (lf 3391821) (lf 9003083055948826001446) (lf 1122313)) (node (lf 7583703057) (lf 8043537106642709839900) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297862) (lf 9372026965513663807564) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735759) (lf 7748434226463977652232) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 97316511015053) (lf 3359103) (lf 1098993765584830546) (lf 97316511015053)) (node (lf 135802505322663) (lf 7379508364282998194206) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415315) (lf 1157522970164740108) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204444672215) (lf 8781451896792614846476) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 51129237069837) (lf 8855419019271705673744) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980091067) (lf 7600896320263237877800) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675210) (lf 141298250907684) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138711704186634747998) (lf 9076743918260092289038) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 12282355879) (lf 7379508360984463310872) (lf 12282355879) (lf 12282355879)) (node (lf 1035945575865450695) (lf 9298122879135705120814) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1810593) (lf 1098993768604794962) (lf 1810593) (lf 1810593)) (node (lf 3522841) (lf 7748380198661611896868) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13490135177) (lf 3539291) (lf 945853785531105330) (lf 13490135177)) (node (lf 1378133375436873746) (lf 9371765730346996776988) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 14027432137) (lf 9298140915524447191126) (lf 14027432137) (lf 14027432137)) (node (lf 62129856946257) (lf 945830695786921992) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12080873624) (lf 6420169578360718196752) (lf 12080873624) (lf 12080873624)) (node (lf 8120639513) (lf 9150422816960100646942) (lf 8120639513) (lf 8120639513)) (node (lf 8120901717) (lf 891801246435426318) (lf 8120901717) (lf 8120901717)) (node (lf 66528440393785) (lf 9002956940865608237068) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 6375596059) (lf 6346391613663047041048) (lf 6375596059) (lf 6375596059)) (node (lf 8523341855) (lf 9150548923247225389096) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 1157555957258895398) (lf 8389369885) (lf 8389369885)) (node (lf 2105473) (lf 9002749782979330211866) (lf 2105473) (lf 2105473))) (node (node (lf 11342749833) (lf 8043618169236979400728) (lf 11342749833) (lf 11342749833)) (node (lf 181425459003467) (lf 7600896327959819272246) (lf 181425459003467) (lf 181425459003467)) (node (lf 1892551) (lf 1126035157578367094) (lf 1892551) (lf 1892551)) (node (lf 3260711) (lf 891802893421166628) (lf 3260711) (lf 3260711)))) (node (node (node (lf 112710479126669) (lf 3342703) (lf 8781560015069509140550) (lf 112710479126669)) (node (lf 11363716799950966136868) (lf 8855419025868775440412) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 133055269994707) (lf 91270270689318) (lf 133055269994707) (lf 133055269994707)) (node (lf 9224480056519836713138) (lf 7748272099076415275020) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1252047979033067538) (lf 7895918111459421437968) (lf 1252047979033067538) (lf 1252047979033067538)) (node (lf 3959840795) (lf 8043735266125826129950) (lf 3959840795) (lf 3959840795)) (node (lf 51133398278219) (lf 738678859909857306) (lf 51133398278219) (lf 51133398278219)) (node (lf 1702429936633724986) (lf 9002704740385986658318) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 270367) (lf 6420223625954293252120) (lf 270367) (lf 270367)) (node (lf 96718788214909369626001440) (lf 9371864818334892130348) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604055) (lf 1157562555134066738) (lf 8523604055) (lf 8523604055)) (node (lf 3318163) (lf 9002812833374113513498) (lf 3318163) (lf 3318163))) (node (node (lf 97318390243469) (lf 9371873814539030609944) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432139) (lf 9298239977124063477814) (lf 14027432139) (lf 14027432139)) (node (lf 136355549855912) (lf 639585921125171208) (lf 136355549855912) (lf 136355549855912)) (node (lf 3195187) (lf 1071946878650515492) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1216014783430770703) (lf 3473785) (lf 9224471024023693590598) (lf 1216014783430770703)) (node (lf 3825655859) (lf 7379472335485979164702) (lf 3825655859) (lf 3825655859)) (node (lf 16443482325) (lf 141296371859464) (lf 16443482325) (lf 16443482325)) (node (lf 136905641074869) (lf 7453223273088327909388) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50031738707987) (lf 7895990169053459496976) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126003273486450842) (lf 6715425583125804515368) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 121510733439179) (lf 1098966830100152346) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 7748434229762512535566) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10773132750418941878276) (lf 7527046284777389129752) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 9445588753034933305504) (lf 7527109347266800336942) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778329) (lf 1126008769299300422) (lf 778329) (lf 778329)) (node (lf 3244303) (lf 9002956948562189631514) (lf 3244303) (lf 3244303))) (node (node (lf 61026049777679) (lf 7526983236581629083676) (lf 61026049777679) (lf 61026049777679)) (node (lf 100948774286038799349235726) (lf 9298122885732774887482) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315497005) (lf 7305649318299359805448) (lf 7315497005) (lf 7315497005)) (node (lf 3547567) (lf 7748524314949199642662) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 872488965) (lf 3293511) (lf 909818391442309158) (lf 872488965)) (node (lf 855780697969049742) (lf 8855148809891132719132) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131405666967751) (lf 9371927876426256826426) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574767) (lf 9002749773083725561864) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13892837519) (lf 3244411) (lf 9076743951245441122378) (lf 13892837519)) (node (lf 3691405351) (lf 9371720695450234617886) (lf 3691405351) (lf 3691405351)) (node (lf 5973401683) (lf 1157503178955145228) (lf 5973401683) (lf 5973401683)) (node (lf 1135041812513849524) (lf 9076536751577721241612) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 102815008792731) (lf 9371765723749927010320) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124061) (lf 8043591156435308150824) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139035) (lf 1157562553523453978) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792886373586534460) (lf 9224173755661961019406) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12081004709) (lf 6862972505321892069400) (lf 12081004709) (lf 12081004709)) (node (lf 1736908) (lf 9297996778346138517550) (lf 1736908) (lf 1736908)) (node (lf 1056857) (lf 1071967772794011722) (lf 1056857) (lf 1056857)) (node (lf 3457297) (lf 1107970178648211482) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133852209157) (lf 3195219) (lf 891810590002561074) (lf 40133852209157)) (node (lf 11879686313) (lf 9297933718055750565916) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092016033906830) (lf 9150548944137946316878) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131407411798191) (lf 9224173752363426136072) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 7674638256168252833928) (lf 3539327) (lf 9224444009022999085138) (lf 7674638256168252833928)) (node (lf 1107989974287311014) (lf 8043600158137004769310) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804653068487) (lf 1157555955514064908) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310323415) (lf 7748524300655548481548) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10478164998020239958028) (lf 5829873772398985314328) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16980091053) (lf 7600959370658021179432) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956382669815962) (lf 1157562554194542628) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204578889967) (lf 9003083042754686468110) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 10920724719606218145800) (lf 7527091320773662916632) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14564270279) (lf 9150666020136072118318) (lf 14564270279) (lf 14564270279)) (node (lf 1712289) (lf 141303216980076) (lf 1712289) (lf 1712289)) (node (lf 3375389) (lf 9224119724561060380708) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1155085) (lf 3473761) (lf 1071954575231909938) (lf 1155085)) (node (lf 102266796671155) (lf 7896044218846057807900) (lf 102266796671155) (lf 102266796671155)) (node (lf 16174948497) (lf 9298276023513268551766) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011731607728) (lf 1098953083654602760) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 2080579603) (lf 7822122127965194256400) (lf 2080579603) (lf 2080579603)) (node (lf 12416622761) (lf 7896107270340352737310) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 1157540562485264398) (lf 14564384981) (lf 14564384981)) (node (lf 16712130777) (lf 1107962482066817036) (lf 16712130777) (lf 16712130777))) (node (node (lf 86441664369572614550798350) (lf 7379409281792660979736) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819292335) (lf 7600842279266732589100) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 1157562554328760358) (lf 14832804045) (lf 14832804045)) (node (lf 2105599) (lf 7453232287984164061210) (lf 2105599) (lf 2105599))) (node (node (lf 19998818348) (lf 8855337958876459368472) (lf 19998818348) (lf 19998818348)) (node (lf 129207314800843) (lf 9371846809433940754486) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781959) (lf 6567671468958578475016) (lf 16577781959) (lf 16577781959)) (node (lf 3506473) (lf 7748542328248197529636) (lf 3506473) (lf 3506473)))) (node (node (node (lf 112161729937549) (lf 3482023) (lf 9002956972751445442630) (lf 112161729937549)) (node (lf 12148170917) (lf 6346436652957855711262) (lf 12148170917) (lf 12148170917)) (node (lf 12544308438262711230546) (lf 1157502079175065608) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 8121131093) (lf 9224011624975863758860) (lf 8121131093) (lf 8121131093))) (node (node (lf 14563877001) (lf 9371657637358869921808) (lf 14563877001) (lf 14563877001)) (node (lf 103916399648923) (lf 9371927861033094037534) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909905947) (lf 1157522971104264218) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578791611) (lf 7748371179367729233934) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1319069) (lf 7527028270378879615000) (lf 1319069) (lf 1319069)) (node (lf 2105535) (lf 9298140892434703007788) (lf 2105535) (lf 2105535)) (node (lf 14967070927) (lf 108862456561734) (lf 14967070927) (lf 14967070927)) (node (lf 3482023) (lf 891797395863027738) (lf 3482023) (lf 3482023))) (node (node (lf 103365905588364) (lf 9298140881439586730008) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027432077) (lf 8043681238323460374586) (lf 14027432077) (lf 14027432077)) (node (lf 16040943819) (lf 6051225685288554807304) (lf 16040943819) (lf 16040943819)) (node (lf 3391797) (lf 9076870031144286797860) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1171593) (lf 3490121) (lf 9002956955159259398182) (lf 1171593)) (node (lf 8781505959783715618958) (lf 6420223628153316507676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 113813078204559) (lf 9298276008120105762874) (lf 113813078204559) (lf 113813078204559)) (node (lf 13503584177088541343790) (lf 7305658325498614562824) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 9346855575561) (lf 3375485) (lf 1107996566927278154) (lf 9346855575561)) (node (lf 7986470967) (lf 7600842271570151194654) (lf 7986470967) (lf 7986470967)) (node (lf 65426781003847) (lf 738667307118895116) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827109511223) (lf 747674511205515276) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 102265185861787) (lf 7600977371862391160848) (lf 102265185861787) (lf 102265185861787)) (node (lf 8389107765) (lf 7600878305864728363048) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356811) (lf 891802894830452772) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445872513900345000124) (lf 9002902898769591320590) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 161631296618535) (lf 7822203197156533583896) (lf 161631296618535) (lf 161631296618535)) (node (lf 179226167279687) (lf 8043708253324154880046) (lf 179226167279687) (lf 179226167279687)) (node (lf 1827033) (lf 1157560357721391178) (lf 1827033) (lf 1827033)) (node (lf 3227927) (lf 9224443978236673507354) (lf 3227927) (lf 3227927)))) (node (node (node (lf 40134926082057) (lf 3342675) (lf 9224263847445717893170) (lf 40134926082057)) (node (lf 16174686377) (lf 8043564128240474112028) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 9371927887421373104206) (lf 7583965257) (lf 7583965257)) (node (lf 9372026984762366017742) (lf 8781541966586139164680) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3422773267) (lf 6862873421732043227152) (lf 1099009158747635820) (lf 3422773267)) (node (lf 3825655833) (lf 7379535385880762466334) (lf 3825655833) (lf 3825655833)) (node (lf 1108004270019068102) (lf 725164211931660302) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9372063017957968363702) (lf 9076689873965052117004) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 121506572230797) (lf 6862891440528599253016) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341807) (lf 9150485872852442087464) (lf 4228341807) (lf 4228341807)) (node (lf 8389369947) (lf 909818394999078950) (lf 8389369947) (lf 8389369947)) (node (lf 140204310388959) (lf 6125057707475405668378) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 11342766245) (lf 8043600154838469885976) (lf 11342766245) (lf 11342766245)) (node (lf 14027399305) (lf 9372062977818008420398) (lf 14027399305) (lf 14027399305)) (node (lf 1990891) (lf 137449758998636) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 801730900873592868) (lf 3490077) (lf 3490077)))) (node (node (node (lf 42334217707533) (lf 3178861) (lf 9003083062545895768114) (lf 42334217707533)) (node (lf 133053390700723) (lf 9297996768450533867548) (lf 133053390700723) (lf 133053390700723)) (node (lf 12470404365078758055954) (lf 9372026973210245202010) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16443662515) (lf 9224443968341068857352) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838725145) (lf 9297861653864642740240) (lf 5838725145) (lf 5838725145)) (node (lf 16711622825) (lf 7896125284738862252062) (lf 16711622825) (lf 16711622825)) (node (lf 14564368585) (lf 1157555955648282638) (lf 14564368585) (lf 14564368585)) (node (lf 2056315) (lf 9076897039547911536652) (lf 2056315) (lf 2056315))) (node (node (lf 122608365592719) (lf 7895918115857467949080) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325167) (lf 7896026213243641315372) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 945853789087875122) (lf 14832738461) (lf 14832738461)) (node (lf 3195139) (lf 9002758790178584969242) (lf 3195139) (lf 3195139))) (node (node (lf 7315267629) (lf 7600977376260437671960) (lf 7315267629) (lf 7315267629)) (node (lf 128657491869899) (lf 9150512902146787754038) (lf 128657491869899) (lf 128657491869899)) (node (lf 16711999689) (lf 9002641686692668473352) (lf 16711999689) (lf 16711999689)) (node (lf 3260715) (lf 9076707901557701165092) (lf 3260715) (lf 3260715)))) (node (node (node (lf 25840603766799) (lf 3252619) (lf 1098987168515063878) (lf 25840603766799)) (node (lf 16443187381) (lf 7379454321087469649950) (lf 16443187381) (lf 16443187381)) (node (lf 14832804051) (lf 738678858701897736) (lf 14832804051) (lf 14832804051)) (node (lf 8389566517) (lf 7305604284502109274124) (lf 8389566517) (lf 8389566517))) (node (node (lf 50029859676187) (lf 7600833256674315042832) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001528610995) (lf 9298275992726942973982) (lf 138001528610995) (lf 138001528610995)) (node (lf 50033349713947) (lf 1157536165243994138) (lf 50033349713947) (lf 50033349713947)) (node (lf 9372081034555501134010) (lf 9076536752677232869390) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 24741763391493) (lf 8043537104443686584344) (lf 24741763391493) (lf 24741763391493)) (node (lf 2105533) (lf 9297969756748374245422) (lf 2105533) (lf 2105533)) (node (lf 17114587351) (lf 1098987168514752545) (lf 17114587351) (lf 17114587351)) (node (lf 3383707) (lf 9224263834251578359834) (lf 3383707) (lf 3383707))) (node (node (lf 3288719399) (lf 6198817663272125448220) (lf 3288719399) (lf 3288719399)) (node (lf 44535523139655) (lf 7896134307331279798330) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194637) (lf 7748326140072920563720) (lf 7584194637) (lf 7584194637)) (node (lf 3350935) (lf 9224480012531250675748) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1630351) (lf 3260747) (lf 1098969576329019430) (lf 1630351)) (node (lf 7583703085) (lf 7379454319987958022172) (lf 7583703085) (lf 7583703085)) (node (lf 131406606491847) (lf 9371900864724097204300) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507192090831) (lf 9076545756577952743432) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 82209907429036952849072140) (lf 3473789) (lf 9224471026222716846154) (lf 82209907429036952849072140)) (node (lf 135802102669479) (lf 9297942726354516951070) (lf 135802102669479) (lf 135802102669479)) (node (lf 7986667591) (lf 747686058225090572) (lf 7986667591) (lf 7986667591)) (node (lf 1684415537855774774) (lf 7305712370893166362636) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 119859250970779) (lf 8043708236831480463376) (lf 119859250970779) (lf 119859250970779)) (node (lf 12685107381) (lf 9150404808059149271080) (lf 12685107381) (lf 12685107381)) (node (lf 120410684874907) (lf 945846092506480676) (lf 120410684874907) (lf 120410684874907)) (node (lf 69827243729007) (lf 945833994321805326) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 11745435815) (lf 9297942723055982067736) (lf 11745435815) (lf 11745435815)) (node (lf 13893181639) (lf 9371873826633658515502) (lf 13893181639) (lf 13893181639)) (node (lf 1810649) (lf 141301337915474) (lf 1810649) (lf 1810649)) (node (lf 3424537) (lf 6567788577942053109796) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11342585993) (lf 3359063) (lf 9002920932959310135346) (lf 11342585993)) (node (lf 11289668611578937106450) (lf 6863008536317934354460) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 14027448521) (lf 9372062995410194464846) (lf 14027448521) (lf 14027448521)) (node (lf 9372026984762097385646) (lf 909801898767892488) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14295474329) (lf 8043465042451602014224) (lf 1126034055449444460) (lf 14295474329)) (node (lf 8120639541) (lf 7896044219945569435678) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 1157516373229092878) (lf 5973401685) (lf 5973401685)) (node (lf 9372058511608756486326) (lf 9002920912068589207564) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1302559) (lf 7895909108658213191704) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 9150512894450206359592) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 91270270517286) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099733975230) (lf 7748371185964799000602) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11879653541) (lf 7379535382582227583000) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 9371783757939645825076) (lf 1663051) (lf 1663051)) (node (lf 958501) (lf 1157562559160598638) (lf 958501) (lf 958501)) (node (lf 3309861) (lf 9224173767756588924964) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9887797121270329483268) (lf 3244399) (lf 9224471013028577312818) (lf 9887797121270329483268)) (node (lf 64324987412517) (lf 9371864809538799108124) (lf 64324987412517) (lf 64324987412517)) (node (lf 120410953392339) (lf 9372081032898448162936) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315731) (lf 6051171644292049518604) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838921759) (lf 6862900443329807499280) (lf 5838921759) (lf 5838921759)) (node (lf 8254890043) (lf 9150512888952648220702) (lf 8254890043) (lf 8254890043)) (node (lf 14564270233) (lf 1157560353694859278) (lf 14564270233) (lf 14564270233)) (node (lf 69827243499579) (lf 7748326143371455447054) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8191210140627843104910) (lf 9297870665461944008728) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 516153) (lf 9297996777246626889772) (lf 516153) (lf 516153)) (node (lf 6376087631) (lf 1157559256599134258) (lf 6376087631) (lf 6376087631)) (node (lf 3260675) (lf 7453286331179692605466) (lf 3260675) (lf 3260675))) (node (node (lf 7315234829) (lf 8043708241229526974488) (lf 7315234829) (lf 7315234829)) (node (lf 59928551710733) (lf 8855401025763917086774) (lf 59928551710733) (lf 59928551710733)) (node (lf 16174882985) (lf 6567680476157833232392) (lf 16174882985) (lf 16174882985)) (node (lf 3440941) (lf 9002956954059747770404) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1215997190170869775) (lf 3408249) (lf 9076870049835984470086) (lf 1215997190170869775)) (node (lf 9002857885867424759972) (lf 9150341752166807830558) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416787) (lf 1157533965012746248) (lf 16443416787) (lf 16443416787)) (node (lf 139104664576181) (lf 6125057699778824273932) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 32437673615379) (lf 9371720687753653223440) (lf 32437673615379) (lf 32437673615379)) (node (lf 1126004373065261234) (lf 6641611585233067819048) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 104575551798932480008470554) (lf 141297579819034) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9372076526007534436538) (lf 9002758783581515202574) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 3557138469) (lf 9371702677753190219800) (lf 3557138469) (lf 3557138469)) (node (lf 1450145) (lf 7896026214343152943150) (lf 1450145) (lf 1450145)) (node (lf 17114587295) (lf 1107994370789785670) (lf 17114587295) (lf 17114587295)) (node (lf 3244301) (lf 9076707896060143026202) (lf 3244301) (lf 3244301))) (node (node (lf 7449468967) (lf 6715326497336932417564) (lf 7449468967) (lf 7449468967)) (node (lf 52232104534031) (lf 9371873833230728282170) (lf 52232104534031) (lf 52232104534031)) (node (lf 62129722466349) (lf 9224065665972369047560) (lf 62129722466349) (lf 62129722466349)) (node (lf 3473729) (lf 9002812839971183280166) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 13745036271621) (lf 3457357) (lf 9076897053841562697766) (lf 13745036271621)) (node (lf 11879702701) (lf 9150341751067296202780) (lf 11879702701) (lf 11879702701)) (node (lf 8191291231262545068174) (lf 9372062994310682837068) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735727) (lf 801715507710803976) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 114908697059469) (lf 3383707) (lf 1108000964973789266) (lf 114908697059469)) (node (lf 855785096552530086) (lf 7600869293167915466782) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 135804250415303) (lf 891801246301208588) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672183) (lf 9002812825677532119052) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10478020867438799962124) (lf 9298140877041540218896) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12685058221) (lf 7822257249148155150376) (lf 12685058221) (lf 12685058221)) (node (lf 8191345281055680184474) (lf 1157555957124677668) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138711704186634747966) (lf 1071934784022609934) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15503646887) (lf 7600869289869380583448) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 9371909855430677545006) (lf 1646665) (lf 1646665)) (node (lf 1777873) (lf 1157559258746617938) (lf 1777873) (lf 1777873)) (node (lf 3195163) (lf 747687705345048612) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13490266249) (lf 3318163) (lf 8781596032871411892274) (lf 13490266249)) (node (lf 102816619602099) (lf 7379535384781250838556) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174948557) (lf 9371927891819419615318) (lf 16174948557) (lf 16174948557)) (node (lf 13577380161132323012656) (lf 8781596009781667708936) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14228357272) (lf 6641530507245635469328) (lf 14228357272) (lf 14228357272)) (node (lf 12416639157) (lf 9297996769550045495326) (lf 12416639157) (lf 12416639157)) (node (lf 5973385241) (lf 1157533965415399438) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445950812216) (lf 9076743917160580661260) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 52228882915343) (lf 6420178589958019465240) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325111) (lf 9371909852132142661672) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 1157559255793827878) (lf 14832853205) (lf 14832853205)) (node (lf 1056895) (lf 9076536759274302636058) (lf 1056895) (lf 1056895))) (node (node (lf 6789194545579406164104) (lf 7600959361861928157208) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 181425459019851) (lf 7896044233139708969014) (lf 181425459019851) (lf 181425459019851)) (node (lf 1892519) (lf 1157562559697469558) (lf 1892519) (lf 1892519)) (node (lf 3309863) (lf 8781541981979301953572) (lf 3309863) (lf 3309863)))) (node (node (node (lf 112711552868493) (lf 3375473) (lf 9002920943954426413126) (lf 112711552868493)) (node (lf 101716973740197) (lf 9150566931048665137180) (lf 101716973740197) (lf 101716973740197)) (node (lf 133055538430163) (lf 17247862817) (lf 133055538430163) (lf 133055538430163)) (node (lf 2007157) (lf 639588120148426764) (lf 2007157) (lf 2007157))) (node (node (lf 1252047979033116690) (lf 8043492064049366286352) (lf 1252047979033116690) (lf 1252047979033116690)) (node (lf 8254873651) (lf 8043744273325080887326) (lf 8254873651) (lf 8254873651)) (node (lf 67626206978131) (lf 1157515274522755098) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204713140467) (lf 6125057700878335901710) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 270365) (lf 6641584554839210524696) (lf 270365) (lf 270365)) (node (lf 1564861) (lf 8855364991469339918380) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 909835987185123398) (lf 8523604047) (lf 8523604047)) (node (lf 3326211) (lf 9076599809669085937690) (lf 3326211) (lf 3326211))) (node (node (lf 103915460010125) (lf 7896161310237346398232) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 9372026953419035902006) (lf 114912724082829) (lf 114912724082829)) (node (lf 131956832010408) (lf 8781289765007005958152) (lf 131956832010408) (lf 131956832010408)) (node (lf 3227955) (lf 1098968476817391652) (lf 3227955) (lf 3227955)))) (node (node (node (lf 10671497359) (lf 3506553) (lf 9224480031222948347974) (lf 10671497359)) (node (lf 3825655847) (lf 7527046288075924013086) (lf 3825655847) (lf 3825655847)) (node (lf 1810645) (lf 1157559253780561928) (lf 1810645) (lf 1810645)) (node (lf 139104664330421) (lf 7748371178268217606156) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10404224882845128286226) (lf 8855220860888101011472) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1126004372998078618) (lf 7379508369780556333096) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138003542139091) (lf 1157559254988521498) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 801718806245687310) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 99517413531813) (lf 7600833261072361553944) (lf 99517413531813) (lf 99517413531813)) (node (lf 14295867593) (lf 7600896323561772761134) (lf 14295867593) (lf 14295867593)) (node (lf 778321) (lf 1157562556476244038) (lf 778321) (lf 778321)) (node (lf 3293455) (lf 9076743924857162055706) (lf 3293455) (lf 3293455))) (node (node (lf 131403519221927) (lf 7600770212876601507868) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364644900102929465358) (lf 9371909862027747311674) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792233005) (lf 7453223270889304653832) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162439) (lf 891803992932794406) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 2483101701) (lf 3342663) (lf 9002920926362240368678) (lf 2483101701)) (node (lf 1071961176731410598) (lf 9150296715071022415900) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 114912858267791) (lf 9150666026733141884986) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856700463) (lf 9076536749378697986056) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13892968591) (lf 3277179) (lf 9224317903835385970762) (lf 13892968591)) (node (lf 65424633258023) (lf 6715398556030482104350) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401671) (lf 725164211797442572) (lf 5973401671) (lf 5973401671)) (node (lf 1135043461982617780) (lf 9224110704167666089996) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 120407194837147) (lf 8043618164838932889616) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107771) (lf 9150395800859894513704) (lf 8389107771) (lf 8389107771)) (node (lf 122610245066955) (lf 1157516374705487908) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067245789) (lf 7453376396575170412558) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1368103) (lf 7379481339386699038744) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 9371783754641110941742) (lf 1630279) (lf 1630279)) (node (lf 729121) (lf 1157555959674814538) (lf 729121) (lf 729121)) (node (lf 3490065) (lf 1125984577426128922) (lf 3490065) (lf 3490065)))) (node (node (node (lf 22541666230281) (lf 3227987) (lf 8781541989675883348018) (lf 22541666230281)) (node (lf 11879686289) (lf 9371720694350722990108) (lf 11879686289) (lf 11879686289)) (node (lf 7583965263) (lf 9298122896727891165262) (lf 7583965263) (lf 7583965263)) (node (lf 140203773452495) (lf 7453376393276635529224) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 221203) (lf 5756068777307456864272) (lf 9076897078030818508882) (lf 221203)) (node (lf 1107989974220161190) (lf 8855256897381701435422) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002144061571270) (lf 1157559254048997388) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310323383) (lf 891789699281633292) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10537361549) (lf 6198808653873847435288) (lf 10537361549) (lf 10537361549)) (node (lf 16980091037) (lf 7822320299542938452008) (lf 16980091037) (lf 16980091037)) (node (lf 1810525) (lf 1157522971909570598) (lf 1810525) (lf 1810525)) (node (lf 140204578889951) (lf 9076870019049658892302) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 10920724719606218129416) (lf 7600878297068635340824) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1646791) (lf 9298239972726016966702) (lf 1646791) (lf 1646791)) (node (lf 9445732885817342951584) (lf 141303619682412) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391773) (lf 7305712384087305895972) (lf 3391773) (lf 3391773)))) (node (node (node (lf 15944059559941) (lf 3490145) (lf 1098976173398786098) (lf 15944059559941)) (node (lf 1089973376620331187) (lf 8043618171436002656284) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1728595) (lf 9372062999808240975958) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 1107960283043561480) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691192339) (lf 7895909104260166680592) (lf 3691192339) (lf 3691192339)) (node (lf 12416622745) (lf 8043681222930297585694) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 88520216379406) (lf 14564384969) (lf 14564384969)) (node (lf 16712130745) (lf 1125976880844734476) (lf 16712130745) (lf 16712130745))) (node (node (lf 105014032031887) (lf 7526983234382605828120) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819292319) (lf 8855220876281263800364) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 891810593559330866) (lf 16980353237) (lf 16980353237)) (node (lf 2105597) (lf 7748380193164053757978) (lf 2105597) (lf 2105597))) (node (node (lf 19998916652) (lf 9150485864056349065240) (lf 19998916652) (lf 19998916652)) (node (lf 119860593524939) (lf 9371864823832450269238) (lf 119860593524939) (lf 119860593524939)) (node (lf 16577781927) (lf 7305541231908302716936) (lf 16577781927) (lf 16577781927)) (node (lf 3162411) (lf 909817291930681380) (lf 3162411) (lf 3162411)))) (node (node (node (lf 112161730035853) (lf 3506545) (lf 9076743949046417866822) (lf 112161730035853)) (node (lf 134702322573477) (lf 6641584558137745408030) (lf 134702322573477) (lf 134702322573477)) (node (lf 1531287651155091538) (lf 725157614459142152) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 8121131061) (lf 6051225687487578062860) (lf 8121131061) (lf 8121131061))) (node (node (lf 972878685320454280) (lf 6715389541134645952528) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 138001394393267) (lf 9150666011339979096094) (lf 138001394393267) (lf 138001394393267)) (node (lf 52232909840411) (lf 891801247240732698) (lf 52232909840411) (lf 52232909840411)) (node (lf 138005018534075) (lf 738668411462385678) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1319065) (lf 7600815246673852039192) (lf 1319065) (lf 1319065)) (node (lf 1548473) (lf 9371927868729675431980) (lf 1548473) (lf 1548473)) (node (lf 17114587355) (lf 141300532609094) (lf 17114587355) (lf 17114587355)) (node (lf 3514795) (lf 8781541976481743814682) (lf 3514795) (lf 3514795))) (node (node (lf 103365704188044) (lf 9372026936926361485336) (lf 103365704188044) (lf 103365704188044)) (node (lf 14832738445) (lf 8043699252721969889338) (lf 14832738445) (lf 14832738445)) (node (lf 16846250187) (lf 6567734519353361776648) (lf 16846250187) (lf 16846250187)) (node (lf 3424565) (lf 9224443983734231646244) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1368201) (lf 3162443) (lf 9076743931454231822374) (lf 1368201)) (node (lf 1071961176664227982) (lf 6641584557038233780252) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131406606491851) (lf 9372062984415078187066) (lf 131406606491851) (lf 131406606491851)) (node (lf 13503584177088541343790) (lf 7748380183268449107976) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 26939175854089) (lf 3391869) (lf 1126010965705195594) (lf 26939175854089)) (node (lf 7986405415) (lf 8043564129339985739806) (lf 7986405415) (lf 7986405415)) (node (lf 5839151175) (lf 738678858970333196) (lf 5839151175) (lf 5839151175)) (node (lf 66528440148023) (lf 8781397853597086302220) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 119857371906203) (lf 7896125277042280857616) (lf 119857371906203) (lf 119857371906203)) (node (lf 4094009373) (lf 7822239234749645635624) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 1157533966891794468) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153060609606779068) (lf 9224263827654508593166) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 161631833489447) (lf 7895990173451506008088) (lf 161631833489447) (lf 161631833489447)) (node (lf 179226167328839) (lf 8855364992568851546158) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827025) (lf 1126010968322555978) (lf 1827025) (lf 1827025)) (node (lf 3277079) (lf 9076897047244492931098) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9740205143287027277828) (lf 3391829) (lf 7748542335944778924082) (lf 9740205143287027277828)) (node (lf 16174686353) (lf 8855220867485170778140) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 9150666037728258162766) (lf 5436416017) (lf 5436416017)) (node (lf 9372026984762366017710) (lf 9002902895471056437256) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5570256915) (lf 7526956208386795044880) (lf 1108016358136594540) (lf 5570256915)) (node (lf 8120639543) (lf 7527109338470707314718) (lf 8120639543) (lf 8120639543)) (node (lf 1108007568621101254) (lf 738678859104550926) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9372063017957968232630) (lf 9224263826554996965388) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12684861581) (lf 7379400274593406222360) (lf 12684861581) (lf 12684861581)) (node (lf 4228341791) (lf 9298059825442386935848) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 1157536166049300518) (lf 6241869853) (lf 6241869853)) (node (lf 140204310257855) (lf 6567779565245240213530) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11879653543) (lf 9150404799263056248856) (lf 11879653543) (lf 11879653543)) (node (lf 1777865) (lf 9372080992216517935150) (lf 1777865) (lf 1777865)) (node (lf 16242262246) (lf 141304022384748) (lf 16242262246) (lf 16242262246)) (node (lf 3359007) (lf 8781451909986754379812) (lf 3359007) (lf 3359007)))) (node (node (node (lf 42333143932933) (lf 3309933) (lf 9076870038840868192306) (lf 42333143932933)) (node (lf 1482805) (lf 9371783744745506291740) (lf 1482805) (lf 1482805)) (node (lf 1522263958689046546) (lf 9298276037806919712880) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 16846348531) (lf 9224470989938833129480) (lf 16846348531) (lf 16846348531))) (node (node (lf 5838921753) (lf 9371648630159615164432) (lf 5838921753) (lf 5838921753)) (node (lf 16711622809) (lf 9371864810638310735902) (lf 16711622809) (lf 16711622809)) (node (lf 16711885013) (lf 1098966829294845966) (lf 16711885013) (lf 16711885013)) (node (lf 69827377979483) (lf 9224470992137856385036) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 855771900802187406) (lf 8043492068447412797464) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 17114325151) (lf 9371765739143089799212) (lf 17114325151) (lf 17114325151)) (node (lf 16980353181) (lf 141299190431794) (lf 16980353181) (lf 16980353181)) (node (lf 3219847) (lf 9076545766473557393434) (lf 3219847) (lf 3219847))) (node (node (lf 3020201997) (lf 9371864807339775852568) (lf 3020201997) (lf 3020201997)) (node (lf 1679437) (lf 9371873831031705026614) (lf 1679437) (lf 1679437)) (node (lf 15503794345) (lf 9076428662987640897544) (lf 15503794345) (lf 15503794345)) (node (lf 3309867) (lf 9224281854147646013476) (lf 3309867) (lf 3309867)))) (node (node (node (lf 43432789811215) (lf 3277175) (lf 1107994367904022598) (lf 43432789811215)) (node (lf 12685058213) (lf 7527028273677414498334) (lf 12685058213) (lf 12685058213)) (node (lf 14832804051) (lf 747686057956655112) (lf 14832804051) (lf 14832804051)) (node (lf 68727329169461) (lf 7748326142271943819276) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 32437539397651) (lf 7895981161854204739600) (lf 32437539397651) (lf 32437539397651)) (node (lf 138001528610971) (lf 9372080983420424912926) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626072694811) (lf 945844442769276954) (lf 67626072694811) (lf 67626072694811)) (node (lf 9372081034555501002938) (lf 9224110705267177717774) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 3020234789) (lf 8855193843688383250456) (lf 3020234789) (lf 3020234789)) (node (lf 1515697) (lf 6863008546213539004462) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 1098987169387544646) (lf 14967038111) (lf 14967038111)) (node (lf 3178761) (lf 7748542322750639390746) (lf 3178761) (lf 3178761))) (node (node (lf 3288719375) (lf 6346391615862070296604) (lf 3288719375) (lf 3288719375)) (node (lf 44535523139599) (lf 8043708259921224646714) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584194605) (lf 693629116653715464) (lf 7584194605) (lf 7584194605)) (node (lf 3375425) (lf 7305712385186817523750) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1630375) (lf 3293515) (lf 1107976775717978150) (lf 1630375)) (node (lf 3288670225) (lf 7600815248872875294748) (lf 3288670225) (lf 3288670225)) (node (lf 122609439662223) (lf 8855419052257054507084) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192090799) (lf 7305712368694143107080) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 82209907429036952849072136) (lf 3506557) (lf 9224480033421971603530) (lf 82209907429036952849072136)) (node (lf 105015642841255) (lf 9371729702649489375262) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151174) (lf 801729253753634828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775538391) (lf 7748434228663000907788) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1286173) (lf 9371873810140984098832) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 9371765736944066543656) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855771) (lf 1157540563961659428) (lf 138003407855771) (lf 138003407855771)) (node (lf 69827243728991) (lf 8781596013080202592270) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 12282306727) (lf 9371729699350954491928) (lf 12282306727) (lf 12282306727)) (node (lf 14430052551) (lf 8855401021365870575662) (lf 14430052551) (lf 14430052551)) (node (lf 1810641) (lf 1071972170840522834) (lf 1810641) (lf 1810641)) (node (lf 3473689) (lf 7305658340891777351716) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13490069641) (lf 3359067) (lf 9076707909254282559538) (lf 13490069641)) (node (lf 1378131176279400466) (lf 7896026204447548293148) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 16174948559) (lf 9372081009808703979598) (lf 16174948559) (lf 16174948559)) (node (lf 9372022478413690945710) (lf 8781559980984648679432) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14295670937) (lf 5829873768000938803216) (lf 1126035154961088620) (lf 14295670937)) (node (lf 3825541145) (lf 8043618172535514284062) (lf 3825541145) (lf 3825541145)) (node (lf 8120901719) (lf 801729253887852558) (lf 8120901719) (lf 8120901719)) (node (lf 2039929) (lf 945832894810177548) (lf 2039929) (lf 2039929))) (node (node (lf 2080595983) (lf 8043483061248158040088) (lf 2080595983) (lf 2080595983)) (node (lf 4228243487) (lf 7896161319033439420456) (lf 4228243487) (lf 4228243487)) (node (lf 8389369933) (lf 141298385125414) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099197104318) (lf 738675008532152346) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 101716168319113) (lf 7600896311467144855576) (lf 101716168319113) (lf 101716168319113)) (node (lf 50033081294923) (lf 9371864822732938641460) (lf 50033081294923) (lf 50033081294923)) (node (lf 1958119) (lf 1157560360539963508) (lf 1958119) (lf 1958119)) (node (lf 3211559) (lf 7453376408669798318116) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9887797121271134789636) (lf 3285391) (lf 7748542346939895201862) (lf 9887797121271134789636)) (node (lf 11363464596172608782372) (lf 8043708243428550230044) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1089990970954121427) (lf 88520216551438) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16846315699) (lf 6567680478356856487948) (lf 16846315699) (lf 16846315699))) (node (node (lf 1252030385236410386) (lf 7526983229984559317008) (lf 1252030385236410386) (lf 1252030385236410386)) (node (lf 4228341811) (lf 9298086841542593069086) (lf 4228341811) (lf 4228341811)) (node (lf 16711884953) (lf 1125988427059118094) (lf 16711884953) (lf 16711884953)) (node (lf 1702429936701104186) (lf 693632415188598798) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 999903581619609742) (lf 9371657641756916432920) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1056829) (lf 7600977387255553949740) (lf 1056829) (lf 1056829)) (node (lf 8523604059) (lf 1107983375673507890) (lf 8523604059) (lf 8523604059)) (node (lf 3285391) (lf 7748434236359582302234) (lf 3285391) (lf 3285391))) (node (node (lf 59926403915789) (lf 9150512885654113337368) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249052440094493458444) (lf 9298122883533751631926) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16711753897) (lf 7305550239107557474312) (lf 16711753897) (lf 16711753897)) (node (lf 3457325) (lf 9076743930354720194596) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1216014782356914191) (lf 3424633) (lf 9224444002425929318470) (lf 1216014782356914191)) (node (lf 1499191) (lf 9297915704756752678942) (lf 1499191) (lf 1499191)) (node (lf 16443449557) (lf 945844441561317384) (lf 16443449557) (lf 16443449557)) (node (lf 139104933028053) (lf 6567779557548658819084) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 50029859659795) (lf 6715398548333900709904) (lf 50029859659795) (lf 50029859659795)) (node (lf 9224227824150620029082) (lf 6715398561528040243240) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357961242) (lf 1071945232335880218) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 7305712371992677990414) (lf 2072701) (lf 2072701))) (node (node (lf 3020201989) (lf 6420241640352802766872) (lf 3020201989) (lf 3020201989)) (node (lf 2105521) (lf 9150404811357684154414) (lf 2105521) (lf 2105521)) (node (lf 9371950412022486253726) (lf 1107994368642302022) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3293453) (lf 945840591391571994) (lf 3293453) (lf 3293453))) (node (node (lf 4228243471) (lf 6862900449926877265948) (lf 4228243471) (lf 4228243471)) (node (lf 61028197556239) (lf 8043735281518988918842) (lf 61028197556239) (lf 61028197556239)) (node (lf 8389501005) (lf 6125057697579801018376) (lf 8389501005) (lf 8389501005)) (node (lf 3506497) (lf 9076599816266155704358) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 22541129293829) (lf 3490125) (lf 9224471006431507546150) (lf 22541129293829)) (node (lf 11879702697) (lf 9371702679952213475356) (lf 11879702697) (lf 11879702697)) (node (lf 8781587041621250719886) (lf 9372081008709192351820) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507191861423) (lf 8781451894593591590920) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 7674566190327676371080) (lf 3441023) (lf 1126015363751706706) (lf 7674566190327676371080)) (node (lf 9076653869361651925158) (lf 8043591150937750011934) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976631495) (lf 945844441829752844) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775308983) (lf 9076599801972504543244) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10478164982626875817996) (lf 9371927853336512643088) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12685058205) (lf 7896044225443127574568) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675162) (lf 1157559255659610148) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138711704186634616894) (lf 1098956382189486094) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1035927981531660455) (lf 7896017195049270280216) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12101460473106039095304) (lf 9150566940944269787182) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2105561) (lf 1108000967859552338) (lf 2105561) (lf 2105561)) (node (lf 3244315) (lf 8781397866791225835556) (lf 3244315) (lf 3244315)))) (node (node (node (lf 110512261177481) (lf 3375457) (lf 9002956961756329164850) (lf 110512261177481)) (node (lf 133602945179827) (lf 7527109337371195686940) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027432081) (lf 9150666042126304673878) (lf 14027432081) (lf 14027432081)) (node (lf 13577380161132188794928) (lf 9002956938666584981512) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 14228553880) (lf 6715317483540607893520) (lf 14228553880) (lf 14228553880)) (node (lf 12416639145) (lf 9371783745845017919518) (lf 12416639145) (lf 12416639145)) (node (lf 8120901705) (lf 909815644944941070) (lf 8120901705) (lf 8120901705)) (node (lf 13872528070710259286072) (lf 9224317869750525509644) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 4228112399) (lf 6641539518842936737816) (lf 4228112399) (lf 4228112399)) (node (lf 12819325103) (lf 9372026945722454507560) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 1107976778603741222) (lf 14832853197) (lf 14832853197)) (node (lf 1056893) (lf 9224110711864247484442) (lf 1056893) (lf 1056893))) (node (node (lf 3959808045) (lf 7822320290746845429784) (lf 3959808045) (lf 3959808045)) (node (lf 120410416455883) (lf 8043618185729653817398) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577847527) (lf 5239505895649074839560) (lf 16577847527) (lf 16577847527)) (node (lf 3326247) (lf 9002902910864219226148) (lf 3326247) (lf 3326247)))) (node (node (node (lf 112711552966797) (lf 3408241) (lf 9224281872839343685702) (lf 112711552966797)) (node (lf 12416622771) (lf 9298140883638609985564) (lf 12416622771) (lf 12416622771)) (node (lf 133055538446547) (lf 141303216980001) (lf 133055538446547) (lf 133055538446547)) (node (lf 8389599349) (lf 8781289767206029213708) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253401) (lf 8855148803294062952464) (lf 1253401) (lf 1253401)) (node (lf 67623924949019) (lf 8855419026968287068190) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626206978075) (lf 747686059164614682) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204713140459) (lf 6567779558648170446862) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 270361) (lf 6715371531134182948888) (lf 270361) (lf 270361)) (node (lf 1564857) (lf 9371873825534146887724) (lf 1564857) (lf 1564857)) (node (lf 6375989279) (lf 1157536168196784198) (lf 6375989279) (lf 6375989279)) (node (lf 3350935) (lf 9224173762259030786074) (lf 3350935) (lf 3350935))) (node (node (lf 846773498580074636) (lf 8043744270026546003992) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832738507) (lf 9298276005921082507318) (lf 14832738507) (lf 14832738507)) (node (lf 136354878521512) (lf 9002650693891923230728) (lf 136354878521512) (lf 136354878521512)) (node (lf 3277107) (lf 1107975676206350372) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11745239183) (lf 3539321) (lf 945866979670638666) (lf 11745239183)) (node (lf 7986421815) (lf 7895981169550786134046) (lf 7986421815) (lf 7986421815)) (node (lf 2007253) (lf 1107974028146950152) (lf 2007253) (lf 2007253)) (node (lf 1135043461982863572) (lf 738667311950757900) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10404368998033204142098) (lf 9371729694952907980816) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1548349) (lf 7600869298665473605672) (lf 1548349) (lf 1548349)) (node (lf 121510733439131) (lf 1107974029354909722) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329235005) (lf 8781451897892126474254) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 98967590600869) (lf 7895981166252251250712) (lf 98967590600869) (lf 98967590600869)) (node (lf 14228750536) (lf 8043618181331607306286) (lf 14228750536) (lf 14228750536)) (node (lf 761945) (lf 945866983227408458) (lf 761945) (lf 761945)) (node (lf 3375377) (lf 9224317877447106904090) (lf 3375377) (lf 3375377))) (node (node (lf 131404458746023) (lf 7822131141761518780444) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929432590) (lf 8855419042361449857082) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788193594314162220) (lf 7748371176069194350600) (lf 13429788193594314162220) (lf 13429788193594314162220)) (node (lf 3211591) (lf 8781541983078813581350) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p36679 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4e440884c8f1f442c1dd427d84fa007c24bc1f3051743e40e2427d803e007409b81f323060a2c13e8285022e023c0b08005000e072c1878497024a1e9c3b087f106b6160c64891211931160e04580608af309cc0c24497826e0074000801f03e6460c13b8285051e09f4145878f01b212041878007000a058404781cb022e022c2c1852f06b61fc43b087d303b206343db87b90e9e1d4c3ce88250ef6040c03d82d105c2125c1fc848f0b6201842bc824d0c9a195c32c90a88af33a6c74f8ea11d3a1b0c32785bf0d61125e297858306b61fbc3b688350a6a15fc2bc800108a2125a3c7c1f3003e1e3c3ab87bb031946163f287e70ec21d8c3f887a906b6160c09251838002062406b91818f7645fe42b878e98631d2c3a38745186e1814618517b86ee0d942f28206a27313bc87550c18ca244e2332c6650bc6430432b917b0b5d45f68b0838a900b20f4402517b8b6e19928bcc1f3039145de892879e8ebf1d7c3e851758f9e1d6e00187598eb61d628b9c3bd22df442c0e45113a2260e2a8b5c75f0f7d45a63df838f228b1d7c40350c18cca178c3a3874506da0d94860864f228944de4418778a1e744dc0c850c18cca178c3a5874521e60d9433285e30e8e1d141b690c105e61bc28b1c74b0e9217642ed839d03420e2c0c69161900a20f43de50c187d64584332874b0e9213648b1851308160efc860916922d636848b7874f0ffe0e2c1ce91718b6e17628b7c82508a245b62308384a2d7178c3a587490e8e1d14143916b0e9e1f6c11d82d10dda16ac31781eb03221ef43ad880521a343441c5516b8e961d243db87ff031e0e2c0d0839d0bc145a686086650e961d246bc8ce9050e0b6c5ef87db0e9e16dc2ed87b7229d458e1b286650bc61d1c3a285990b220db48b1851ca2c319942f187470e8a0db41b291610c9245128b3c45322cb43841c751638caa45128afc5b70b5d454e2f191518e961d14879c5b70c5943ae246838f218643863ff90d991062092409c86d102519963a3874521c2199437886eb0cae45425efc287047519963328bdf21c216bc324865722c133d632b85ae8ccb43642d591530cca43cc86947cb87c20e12332d0e10e8e1d142d586ed22a61d2487890fd05a213643328cfd218a1f2c3a9882722be430a332c2d109b216c40c3836506ee081c3a4874719ea43ac05781f50f961d4c41384510cca19ac5d5515397be454c8b0cd550b62353a8a9c7470b561d2423f867e97bf43843a3874517be16ac8a986ec979718243028bcaa2bf16e46db848d0b7635c28aec287091a450a8adc6630cc2456611c914108a1455e41e882aa2ab01346515153846245461b6836505e5451e42b882897bf43648a386490c9e2f7c8694bd98e961d243a28be117b2180c5e6514b874e17625efd14b17be369c0c3823106ca0dcc14f8db70e961d243a3859f0b2217641d384a71ae212345ea85eb17ad2f7e860914b030e08c41b28373053e13643a5874917be1d5c3dd85db229f06840c7514d83ea07125efc7490e8e1f7c414823717be11428a5c2871b6e45262d88daaa28f08c487087470e8a0db41b2914585e61bb2860c0b12181450e229823b228320ac41e87e0a27f07ec0c850d9a1c21d1c3a286550a264364376513d91061f6a89dcdb307e235e289cc7490e8a0dcc1b2829d0d592f7e334866f17bd44de3db874f0fb608ea89ac5b31a3d44ce2dd841aa26316d46d3512f84aa08e23b9c8810ee544b623980c0a2031d243a39100a257215c3ef51298776449e0018813224b21b43a850ef806e028a86cc2d109b20db41b282f321b243bc891c473070944861328184a1df361c1e783bb102e1d6c3e78da521de446c884511f8b7236ca86cc5af06da0d9417982d109b2436288ec6911759441e3478c34a20716c46b850d9a20e446c2dd90d9218a440c3e783f12231446e3a4874704ce1a0288cd1050779441e88190c50f9e1d6c40b81f506da0ddc0f0818706ca081c1dd83bd07e243ec2dd8d66a1f71d2c3a3910721f5442e3e79105907a205a87ac23d0d5943863a387450b5a179c87a86ef220a13642d685a90e961d248708cf51b4a07d488c83bd1022205c3a7875b0f6e1f3c87582db1a9e442c126511987ee0fc466480151acd445e1de9115871e444e86f8810a1c344142cc85910a3a061c1b28377040e16b43a4874721c216c48808db0a2230b6c11d51098b6236c2870c4d90b5207d4884874f0f6e1d2c3a490e0a21f072c0e2510d83420632870d0e10319442e13b90e1031544263e48811038a0eec883c74b0e8e17d42fe8ba6a20b16642c8851d0b5a440e6c187490e8e16c46c4910188e219fa87dcb490be22d1a87ac2d10b521d243a590f521fa438487d50ff8b6236da87ed0d71b6143ee0fa90c521f31f2487bc74f0f6e063286cd0d91ae143d62d6836d06ca0bcc879c7490e8e43c61348680a1df43140e390ed83a23472875d0c51b4943a62d490e78e961d241bb83730bb2176c1d981bca1cb432c0e450e38f9e0722870c1a10bb5437e44187fea1bb21b43e550db83221d4c3dc50d98b62359a86bc5b11b4943562fa85fd1895434e6ce85b11b2943461ce85d8a19f07d486290cd8322432e3e490c991061eda863c3f1071d43160fa81c8a18702bc22950c1815a33c285fc5c70d5942f66cc81f51a6542ee21682190c79) (ReplayFast.packedGroup 6 0xb1415f893f1282349417c91d694ef0d9c1af82cb23c60be4535479f8206209c29cc86d0f3d09f600d801d23d204dc010800502c2024400f819d23ee251449c827d0d9a045c05e836506ba11f423f85390e1a0c4c4aa427d803600748f48117017629dc18a827c94ef1b3407482f904fb0b844a1419d826e03a400e801f00d60014003819d04fa0d7c8ee811723ce0dcc1b78367022e0b1c16582cf14ea299c06091fb02fe11f423f8e830cc61c4453b51fb8306077a29cc47d06fa11fc4a38539024a1eac3b2881d07b21c444aa85f1193717544a8427d8036001c00281610122007c00e802104fa06748f48c9b06ba045c09b91f7127225148fd80bb23fa045c05d80bd23fe480623f8274a3ff06b449d837d0baa251c4a885f51d1947f61328e8723f239d28fdc01d003647a409b801f000e00140b080910042067413e8c9b23ee24e408b91fb02fa3a1c73a80bd23f211fc2c151fb803647dc08b80baa3f30bb414b8657049947de80884d123a713541c14c9b826e01ac64d51858bae254a64dc117230a24e44a291f7017647e464d831504de47fc4a14c9b81d2474c64d91fb23fa0dec0d491ff85b639da8fec2db192d47ee16d8e8899370b6c64d51f9817624ec05e826504c6324c647837b06fa08b44a389510bea39fa8fbc0bb23eb089418e817d23e7324c647837aa3c305f40ef5185822e40448f084b309a2135426b84cb14f62b145618ac9061e14d43a081250f4e1ea43b08763108220c424284629a4b0c2c8c24d239a4634941bd51f182ce40442cf837aa3df05f40f051ed824a096c3d488790fcd47ae32785aea3d303a40358163029e03a48ed80f323bd160e0be831d04e906760ce8117026e03a400e801f011e05840358005000e160c1af836723ba0bcc8eb91e323cf24e48f2c2c50175478e18282a9058e0b2c1608a6714d24616119832b230a095a2c1c583022e04dc010801d003e022c00d806101d201ac8f1835d06c207828f1d1dd23c202ec49c831d044a07828f0c1672022167c26884d5018229b48e1c31d044a0dea2c1d1c3022e160a8efc36300d605441a5858d0ad215cc808899100e227528eec163029d476e1b1806b02a20d041a5858d0ae640448ecc9b700e226128e9c2f323a6053c4a190871559475e53582cb128547563d6835b0ece1fda395c5e30b8607fc3958636a3a7058c0b38942a387045c8e1826b017647361658182a387022c08b8063003601ac00f801d004203a409b819d03ba470c18281db02c200146c7827302fa47341b291d1239e1cfc29d81250f5a1d9c44b87030b621c028e8c54b0e21473e4b99087165d47368e6814f06f624e42cf9010a39b058c0b38938a39716f42d751c9a062471e2d89034a387471c8e1835f06e209ac0a780bb059629aa8e3c2f3237a0d7c6c7817d14da421c49c51c5867a0bca8e1cd8f02fa25848438b18a37f09ac0d581829b1f02ec6c780c095172a2c843893ca1b33fac243c5b11fc106762438117026e0074003801b0002067432986570cb246fc7f68fd90922036422990d90f1546fe13280bb0182060c1658d8ea34f1e843bcc8570f9906762438117026e0074000819d0ef201c48d34779803a022c000877904ee035c3c5874f0f92204488791be8ef3022c000824d05a2040c3d087570f9a20548df82d10ef146fe03491bb879e0eea8d2cfcb234316c47e3419da342121c13e81170116018403181cb026e007400383e11f323f3c00b8fb7234a07148e181f9033a46647e451a5800e00043e487cd0e9e1d5c3c587a101b2035c081849504ee0b4441a51a1890e04dc00e8001234209dc06b878b0e9e1e7408182d1212f09941254d8f89a24042243cd8f090e01c40798117212d442e13280baa12f022c030806303960f3c804c3b92216071a6c7c48703d609f408b808b000e006c84b865700c6363c1f08fce9b1f195c80485ab1b1e08fc8dd500987c240226c7c3e12012363c0cf8265035602ec8d280c0a12f121c079827d022e04dc00e808b000e00040308063039646fc84b91c3849a0c5c0f583e11f3207840fc82251f9247062e1819ea37f045c0458061039603cc09b801d0002468484bc27701ae1e2c3a787c9038d421e0b384d501cd40460b380e68ef3072c0e044878a5e03cc13e8117026e007404881610116001c000806100c6072c0e087c90e9e1de43c5807b01b2035c13b84810aaa13641f0848709da0fcc84386570cb2404400b9068a10f117c12482651f36344600b8fb8890f121c8d086530cae196484b8491210d121e7cc8d11002e121c7db51bd82c60d040a751bb832e060a8dcc5c70b8a00628dbd0d90f6d46d64098826a367000408186d90f4646c641e8888a35f16c474c51ada19220428d5d0e108a546a62e085aea34f0ef48c3881105a21d3c126878b04ee035a8d2c4d101cd468e03d87b9091721b43bd4485891612142c451a184ca09228cfc5bf0b5d46763ff874f10220ee28cdc89d0fd146662f185aea32f16dc39286b4a32b1cf42ae8722a3271cf4391519191221e9a8c7c7430c7a46361ad886310ca1fd28c5c47308b94626328845ea30f000408187a10eae20541de4885904e13ce4368884890f123c24384f30b1220dc44e883ea3070e9c1cd50f984ca09a47414c998ca616ba426c85d113a208241ac245049a194c32b82651fd9)) (q (ReplayFast.packedGroup 6 0xa32249d1d50239118e29385430a92253c4a5828d8aa6118a0cec32b0925053e0b08091011e007c00e8021026e06740a7806b01d20d7c8ee828d1272251400d83d786de0d7c0358357127a01c44a481b10fa90d5e0ca8204851b0d9c15480e9000e000416382cb05820b3c4f68a6914ce29d405a8a710cd212ec0fb83090602299407e84670f3a29bc3a785310f1609f406c41f78e82096c3f287610fe221d41ad828d0d79053e1eb87d706ba04dc00e801b000e00140b08091011e007c01080e9033a07dc0a7892502ca251449c80b91296480c49d8357128e1f64188920512aa153c09947d98fb2326a902c08b06ae006c003801d00420584048808f003e03a409b819d03ee053c49287d706ba0f5c901806486af04dc00e801b000e0584048808f003e0084074819d03ee053c49289390fae0d741eb9203127602e44a5894500d60d5c9028949072a1f540cc8195151606fc000894301fa0d0c3ce89570e9e1cf43c580d90ab6482c21d841d08460f04906c5d50c5d4816194894502c201c45458345069a25044ab85d50bae25444a98603055e463a1abc01b000e0584048808f003e007401080e9026e06740fb814f124a0f5c3eb835d02ca15340999203127602e44a5894500d600041ab8303128603f41a1833f0f3a255c545874f00e21e2c4a480d9072a156c902920b8aca253c2948462a40b10ec1f0841ca40702e407491e7870a119e0b2854d00be04ca1ebc01b000e00140b08091011e007c00e802101d204dc0ce81f7029e25143eb893f24122a2c038894906ca0d74492816512720f5c49d83090baa254490191e7026615242a6894b0fb2251a1ebc7d706ba04dc00e801b000e00140b08091011e007c01080e9033a07dc0a7892502ca48144a5920f0266149c2a1854d0a9e253c4a3895524161cfc337920d0da61c0444988950ec61d94418881d08ce13b41eb520f826e00740a7801b000e0584048808f003e0084074819d03ee48144a589450fae48245458071129210d41b2892502ca0004098805f128e14c4905920d05a2483c4ab83510e7a09dc06b878b0e9e1e7407f855708c62534263856b0b4d118e25a84490b12118c909c84124232244417520f886a0d9419483490ae225042d3849309a61d044a9520d865200044a180fd067a0d0c3ce894112ae1d3c155873d0f160d6c06c87f7096a156c423c767108e1622904c33f2412250a905c5310fae0ca40a7801b000e00140b08091011e007c00e802101d204dc0ce81f700020d5c180894301fa0cf41a1833f0f3a25044ab8a8b0e9e01c43c580d9096a156c3488589107e21043b687611136206c38f83d709e2461a902c7d706ca04dc00e801b000e0584048808f003e0084074819d03ee053c4928165128a24e40358549099a48141689209151601c44a484350faa169c0cb857106a148261948345069a25044ab92078e7a124a902c01b000e0584048808f003e007401080e9026e06740fb814f128a1f5c49c806b0002250c07e833d06860cfc3ce894112ae2a2c3a780710f16252406c83950faa120434881990bae06b423986b31f82123c7eb47d7826e007400d8007000a0584048808f003e0084074819d03ee053c49287d7063e05944a2893900d602e44a591f5127607641bd821f151601c490289488fb314c42fa87d8a40b06bc3eac395003107663a387490e9625544a989510a660c4433084bb0be611a40ec883110f21f528fad1f523bf017c1c247d7826e007400d8007000a0584048808f003e0084074819d03ee053c49f8945127224943eb82ff06460c9c097893b12aa207c4a3837d129606143378e830bae1a1a40fc5370bfa1f660ec83d90fb2212440f47d782c2023c00e8137033a006c00380050122007c01080e903ee053c49f91df124a05944a2893906f60894116821f1276254454583090e8601c44a4920323ce04cc29385490a9a153c4a5894712aa19bc2fe81d90e0a1f5c4328894a3cf059409891e6a4071d0c18480010aa215c42b58957129a0ce430291ff01ae1e2c3a7879d037e03f28ffc2ab0d2247f61ad919323f31fbc8f4c89d1135479e21a85a723c7133405f51df800e000439d87450e8e1d244ab895512a60c3433182b504b61f943b087f106b60cc419a80fd01ae1e748edc8830f15349639d87450e8e1d244ab895512a60ce4561c30d056a29de3318a76829f006c00381610122023c00f801d004203a409b819d03ee01ac0b1814f02a20d1c1a5834f23b6477c194835d0b1615a42b78573125604cc54d8ac10e7a124c4998acb1586256c03889669597261c03889bc958702e436a8361003a001c00d8ac3037a173c2eb86b308b21f2c56291f915920b6c7d94ac98d1a1a444f04ac59fb213b47e74ac3803629ea249c301055608cc1ad849304ad2b064cb807113b52a6e4c18071134d29ee0d683a7003124ce4c08071133924ae4958071126507de0358167202212cc2c685950b3e134426a84d7099605445368ac515862b244fc874101662a6c33482b503ee09f4298853315822b2c193837b02660ca402f8a7b061229de12d835b09271f9444887f084fb1d04234882f0ec2210443a858909261af20fbc225043e29ec545830904b61f943b087f103ee0d6a0cec13701d2007400f808f02c201ac0028007033a1b3413e82a906be0d9c8ee8a771272) (q (ReplayFast.packedGroup 6 0xca41ae836512f225140368987069a0cfc1a2870d0e9d25e608289330332053c0358005000e006c4bc8a7b1ccd25e605e808b06c20d741be91ef00d124ce08280ba906b16b4355443781aa269a0ccc10501ae053c010801d011e05840358005000e10dc4a2892f00da04fc0a0806f130e26f405d883512f205f466e8198906b087c187811d0f4a1e9c3b6876111361fc4102820b0326180431589a313961cf48c9827f06b510de08280d7029e00740028007086e02ea3f7c4350fd32bdc2d34437811602f421b8c871916399c137826506f639ac10f81a91cd20a7414287d7928201b44c14437886e1f5c66e4437833210da3ebc17d086f0df4034419982fa336c8e1414b802e1072083c45908b619542904105803647da06bc14f003a007c047809102c201ac002800702c6035c08382a906be47740ab85510ad215bc2b98575029604140cc897512da25ac4b0873d06621b5421b82c3057a25c44ae868b06021e2e38f8485a3f20d6a21bc9750e7a25ac146896912be067405c895c83330dbc1af806b058a0afc16689e906ae05844998a9b033a47620a5c06b02c60d7c0ab85750ade15a42c5855106e60d9c0b091e5124e25d44b6896b0e7a14bc146811f12d21e943d3876d0ec220dc4208589090a12dc27b89710d9a1b3c3c58972820f035c010801d003e01ac00d89e5068e0d2c083896312b601c44b38573086a0e5421191c10031041e3eb89e5069e0d2c1a3834106ca0d7419480d702c6008400e808f0122058403580070036052c2b98151020e06644e589b5130e268c3a789c30e7a1b542ab812b086e169c25987e9138e1a3415788350e3e226c3b687ef10e60d6c35e83030cba160c4bc47e9899e13244df828d138110de2ab873d086e2714302872111361db442e863c833310d41ca841d084617943ea81992419052e4f2834f06960d1c06b814f00420074035800700362a6c5658ac10fd215bc0a585d715921abc495ca7b1e791fa600e80d713ca0d2c0038161011e0d048ec834715360d3c560873d033a24cc0108acb0fae0d940b1806b000a054408387e9098e134c56486af024e133426391d91d0a0e940be84591d5a25f475e848f037e263a3f4c7e9087624aa582c6af23721ab43288397095124ae05c83848fd304ac2d347d793ca0d3c1a5834706820d9419480d702c6053c010801d003e023c0b080050fae258c493897512c2257c4ad873d060a01c408e89670f4a1e9c2b984350eda1d843f487f106b60abc13d897105c6134c36a86d10b4e25b42a089728faf27941a7834706820d941ae832901ae058c0a78021003a023c0b0806b000a1f5c386892b0ae62c140a8492b869e0d2c1a38341065224aa386c92f139626d44d1873d060a04743d287a70eda1d843f487f106b60abc13d89c705c61b3436a86d11386272433c85410e192c165848b049623124414489aa9613133405e4b05886a2c142d34b078c8e1ab2582c1130a7a02f2495c16115362b2c56091d912561cf4182811d0f4e1d843f8835b055e175c4eb807113251d3e3a789ca95ef0e9420e4a1f883a108c50cc5e50c5d279606b81630042007400f808f012205840358005000e006c8ee81570b1616442b4856f0ae615d450c8105143e27944ba896d12d61cf414680b912d1279618f837b00d6087c56589e50bae2bdc11f8b01035e0a92580d1b90d55279610f91d915820c7c54d85d7159220d409389e50d5f1abc2d586b293cb3a7c742828503523a4a41ac24d106a193432b86d50da21c344f24a1f82c2287c4ae897512ce258439e8071033a256c4af819b15eb0a741528a6f8ca6092a50fca1f02c229bc10f893323b2067454d8af515ef065c14e4af58496194c0cb82a494df04a41bd4a1980d6058c0ab85750ade15a42c8858b0aa2035c0a7801d003e02440b080050fae2864493897512da25ac39e852f051a047c4b487a50f4e1db43b088371082162424284b709ee25c436686d50d9e19ec4b08973062a1c3250cc06b02c6055c2ba80d70042007450c8a1f8e7a27a42eb89ca94330014047801d0042053c06b87d7143201ac8ee816302ae15a40894a1980d6058c0ab85750ae615bc2c8855102c20c541bd8225043e2b2c560892b0bae25f4187811d0f4a1e9c3b6876111361fc450c8a9b047a0a8414e82f50b8e287632786aa94330cd4564919306b607e4157899292fb25dc038897c93d31cf43a089e894230b7411d4a0f8ed6212a3ebc0d701751e2e33b870c8e9f1cf4391c9a3133606744da40d782c604d400f808f012205840358007003647dc154835f06de0b1c16582c1059e47740ab85510ad215bc2b985750e46035c08280b50e9e1e2c0ce8b1316220a34587478b963e2c841468b1c8e9f2c14580828d1605035e00f872301ae044a391c73d0e822d0206bc2d1029e007400f808f012205840358005000e1d3c39180d7023a287c50c8a0f14220cd48ff86010415035e00380010f4e1ea43b087630fe21f9c1ad87d704ae0a0c06b823b227a1e2a3ebcb09066a2bea391c3530fae287c50c8a11143a1a3425b820b0c021c8c44f8a0d8d7e1f663b188768faf0c2c5828b07160614bc25b879d823e16243d3889110811d3e0b0874f0f3a0c2c08e87a70f521d843b187f10fce0d6c12b8283162e0ce457b479d942e01c4506474f95ea01c457f428d8a52) (ReplayFast.packedGroup 6 0x58403587e9086e1cec3a3874901721e343a989d713b22744495c4bb125d1e363c687490e8a1abc49589ab13c62b244c0492b8e921d1406a89b3135e1a2c4bb892a8f1726a406a89dc886f087c18f816506f60d3419f83450bae27a421b875313b626dc4d389d70d1a0abc05c89d109761e2c4ea85430ac6169c21d89cd0a62252e2c48a0d108510de18f8165043e0dec1a6833f068a175c4f48437086a090405c893b135627844f189b913ba277c25d8ac90f1524ee06a89a9051a26b23f4c14100da058403589b5023e263c05c898d096a1fa439d87470e9226544c9892f8cc214cc493c589242611a23f4c4350482264414687410bae264a0ecc06b13ca07623c5c73d0a521b54293c5890e3e47a441f41d982c201ac4da81d90b3e131c26984cd129a254c4a58741051a253c0b287ee83b310d408f894d0bae254c3a080b912960a344a7824106ca07648fa893a85570e540cb8018848305944b740d98036001c0028091011e007401080d70116041c0a7816100d6036409f814100de149c3c584b30b3e131c26984cd124e10dc3c6821f02ca1fa44d589e113ba0aac3a08669033a07dc4dc82ff04811fa610f816501aa26bc4d48741056a2584334828d06f609f44d685310fd2269221bc9d30f1a10da3c5c21f125e1e2c21a85d70ea61e340b28975135627843a0819d13720c6419f837b0e8a1abc4f1868d130125d606a89af12c225d43a289b30d5e1a2c4c0cd0112ef049c655497582ca0dec1a6833f136626843458463135a25be2a18a9a92c30ad43a082ff064e0d6c4d887f10cc61d844abc7e504b51e2e10f81650f1a269c15589570bae275c3a0819d136e0c641bd87470f1627624abc34d067e276c90389b6925f26743a98927933e03544cc878d868a249a3a9c4350ad60e4425484af084619442dc86250b5d149e036816100d626d44c085270966131c26984cd131e264c4c68741056a19a4146827d132214c44bc89888a4f10d40368141027e058403585d713261d0415a811f131e03543eb87530a4e1d1c4ca878b861a29da293c1650a4e169a3a9c5430a922644146898c8a4f12dc15a87410aca15c44c889970d16118c4c2892f044a25dc184835b141a1fca231c2b50e821e2a08fc4350ad60e442578527083a108c2dc87450e96286206cc01b000e0014048808f003a008406b808b020e053c0b0806b127e047c0f5821f2412249c4a091850116059406b801d011e058400380010e820ad40ce8463128601ec18c877b06f61d4c3a3878d12aa03641868663096e07da493c21f0aa3064c1024463856a1d040b2819d12860c641bd87450e8e1d2c4ab895512a20cd4346830d0c0612148ca411f82c201ac4da8a8b23c6059449f8d250bae254c3a084350a4e253408f855108c6169a2a8c2b50e8215442b28571129e255c3458339124e24bc4a1878b86021b543c5492f82ca0c6419e837a924f0ce415a8741044a08b449d8951061218148fe4527886a05942b585a70a92124e2a68384823f24fc0b28d250bae254c3a082b5086a253425b811f129619a413e828d0a4e2a6c4a7411f92a625044a6868f086a05942a485a70ae21abc495812714f63a12083d087016a0e0a082c1070a39022e06b814f0042007400f808f02c2001408282a90116047c4b18a6d142a0b1c167813f15fa2584596411f85520b1416582cd133625144978975138d022e082836f06be0aa406b814f003a007c047816100d60014003801b023e022c49c892700da04fc037895b12ce095c249830b12ba0af4164895f04160354315896b098e15ac1c88b05095d095e3a0874312e217444b7408b86e60dc41548161011601ac16382c1059e095c09f806f13862b043f7810e95832b040c18e669583018c1be80c0942f0d9c1af82f305f2195c12449c395fe2cd44b08a1684af27b45338a7514d20c2c3a0811d0f4e1ea43b087630fe21f9c1ad828304ad25d609f896186161d04249479d80e201bc49e411f820a0b2c8f2410581ae053c010801d003e02440b080050036041408f896314da285480881410966134426b8b27165a14d43a0879c823f041406b814f003a007c0b0808b00d60014003801b210e24e4036813f028201bc4ad811f12cd090619f837a833319242d7411fa10e249c0cc8241023d226e10e81e4848302f42668939072a043c3ea819b0aca257c23980d5095225aa08fcc871916399c644818303021fbc1378265043a25b41bd8e6b0a5e0d3419f8345023e25d44b0895f0f4a1b54144876d11361c7a0ccd087138602f2082c0d7004200740358105033209044a2806d130e087c08689c5867e0d5a499c7ff071909064e289330332041406b8021003a006c1204a9b8aca169a120c0bd00d60434087833f048226d64da870c8fdf10d42b2897d0fde169c1df84cd070927164998199020a035c010801d011601ac00d80bd13862714086821f000e001418a8205035a47ca4f2c21f14f606540de49c5936a1c3408680bd00d627124e5c5910b260dea4e2c10f0483159418a8435072a10741e285cf08fe29ec2d7824104e9270e1be80628fd3159421a836506c614fc1df87e8936b01c40378a8a92fb14f429f838492f310ec1ca8565077e10723a7c34d067e0d143a7470d929201b44c543298fe20d6a0ccc10501ae053c010801d011e058400280070332)))) (q (q (ReplayFast.packedGroup 6 0xc4431f885f0ec2223c382853b017228ea312c7490e8e1d2c03f85d90b561a042de85e10cba1d4c3a2837706e60db4048817d003607a431280450e8a1d2c5ee874917c201fc5e284bf085a1cec15d86c110ee1d8c09e815f0f0628ec02c89050436026209ec0450e8a1d2c5ee874917c201fc5e284bf0e8e2f8c39d8635027a17c4482805d178d1d4e03f838288571d2c3a487470cfe16ac2ec407f8ede0e143a2874b17ba1dbc5e3842b0e8e2f8c2f885370e922f8439d807f120a086c31f885f0ec2206c1ec804b147602e423f8bb10cc6369a03fc7450e962f743a38be30ede2f1c2f887530036168c1bc8377014601fc0408b79179e0f5c3038da4827b1d1c3a28be3062614ec3a58bdd0862086c0b0874917c21cec1bc86c110ea21dc3b087630f4e1e0c4218123012a1624074813d00d6022c555476f8e8a1d1c5f1876f0e922f8439d837d17a2198425d85330f171b0443a8761105e11a20a1c7470e8a2f8c39d859106f20d9429d83130b12048c1ad814301d2054c55547538ede1e2c3a9476f8e8a1d245f0859f06e60aec3c6901113651d4e3a2874917c22f4425d874717c619843a58bdd0ede17c45e385f3169e1cec1bb836d0d8221dc3b187830766154463e890504361a1c33f87530b5612cc0f44753808a017448281610ea51e3615c82bb162e01044d9478b8e8a1d2c5ee874717c60df45e385f10edf0ecc63d4753886202623a7c21b086218fa391c30d0e0918d6189853b0d821c1443a86339122223a312c0b7136515462d1837906ee017405245498cc212ec29986c108ca484443a44d58ed61e6a259c17d0bb5124e07986d31a09118e6dc82dd1aa910de65181cf1a350f5e31a85a90c65053e32a814e8727195c178824c855736940fa8d36855335f41f88db4851b193488d427d85ba095e05891428483114c0fbc0031052215c3aa41d98b7e18b20cec2f1021905fe3a587490e8a16fc41a862c82ab22043b7414f8e8e1d1437585170cc9047e3df8107a28a0e3206cc28521e5035e2758450812308940be81bc811f16443a28a1e81170d942c88154803f008400e801f011e02440b0806b000a001c00d80d7011603641548373020e047c49c896300da01bc4ad896704ae053c4b482ab0966131c269896b12e20354146895f12da0af44ae866904fa14c44bc8964829f10d41b981650a9213342d3856b0725047e083816100d60afc08f81d9027e0504037814f134615444de414f859a0afc16282a9029e05fc0ce82410f1626ac4cf89e1097619a40fb830912fe0dbc1b3835f040a06ac8ef81de8483131c3a9419d859a0afc162836f133a269c4eb8741033a27144db417f890203543c589a7133226bc25d866904fa1d04298893b12f226920a7c2cd057e0b141b981650a921334120817f086a1d4c2d389ab133e27842b887410d5e278c0ce868d029e26e20bfc17f13a509062668549059a0afc162837302ca120406a89a7133226bc21a82410b4e26b42b886af13661a2c23189a1029f053c0938e85072a06ac00c41d980d60b3415f82c506de058449f894112a61d040ce89c523ad05fe1cb8436829f0afc1628a16823f0afc083806b0f3a1f5c386814f00da03544c3898f098e047a0a7c10707ae2512083c36f06ce0aa40b082c705960b04167814f028201bc0bf8afd16162cb43a0819d163202d459384bb0cd207dc184810715e105fe16782c105960b1c1b982a909aa02d40bf84350482124c0ec8b0316762cdc59c8741097619a42948926892703545898afb161e2c5429484bb0cd209f20bfc36f06ce0aa459a8aff161a2ccc3a084bb0cd206740fb8b1b0612041c579414f859e0b0416582c706de0d9c1548a6714d229d43a0819d016a475c53884bb0cd207dc1848a65020f285c09391fa81b3022c06b814f0042007400f808f012205840358005000e006c06c81071272258c036813f028201bc4ad896702fe124c39d87470e92473c4b880b9125625a2249c25701720aac263839392d603544af819b0fa905fe4ae817f0e761d1c3a491cf158625c20bfc95d12c610d40b2825702fe25a415584b30b1a131c269896b12e2035414682b50cd2257c4b6827d068a14cc298897312ca0c9c1df837b083a10841c9862503fa16bc15282ff8ca60a72155c969086a09040ec896d051a25aa0bfc963099a05fa0ecc43502ca15ac24985a682ff258c21a81650a92169c2b5896b01aa257c1a281d906f608740bf82ab024e11cc73e83a7091e39e2155c4731e6a123c1d38f3083b3258c17f8323064e25648e7881f06fa2592083c16502c201ac8089087016602d4259858d0b2a16742cf84d7099629b457e8b27165a2ca4036806f0cd21d0415a80d5051a2be4592827d16162cac2998531068a2cbc5918327077e0dec2108105043a18ac0fe812702fe0a9414e8e830c9a2c0206cc08b02ca035c010801d011e02440b0806b000e006c08380d9128a01b409f814100de261c4de821f03b20c7c155837b068a268c2a8c0d513820e6421bc19500310aae39d87470e9227244e380b9125626fa0ecc21f02ca266c3a781d906f61cec3a3874913922b0c4e341d98e9e087c18c832713921cfc2a8872281b3006c00380050122023c00e802101ae022c083814f00d603640ec8437098e2794036806b136a263c06a82ab0fad10de0378141027e) (ReplayFast.packedGroup 6 0x1d2c3a2859106f20d941ca8015186631a40ab806f15d504fe2db85da81171d143a5874718a60db40458313061a0c445318bb916d2049c05c91e681171d143a4874b18a225044f382bb098601143a38c530e760de40a185810a7614cc29b8a631872050409380b900be016c5dc8b691242198c109842b01162bac09f86c092cf057c07180990f2a21e43c1413f82be21dc3b187830fe6025409f835a88571d1c3a2874b18a61d2462880b91772198c4f3800d06fa3044215802918f9050e3a287490e9631444a089e70576130c39d8967002a004c0a186bf0a931a244b541438e8a1d243a58c511282279c15d84c302be01143a38c530e76167c2c8837906e60d9443a87610f4e255c531812702a62bac06680cb188601fc254829d088e08c42a4814312db30e405c8bb892d71d2c3a2859f0b220dcc1b284af054a25a662180cf00fd259e3a2874b1282279c2cf859106f20d940ab8aeb019a310c1cb84a9095e1944880847312821d1c3a2874b18a61d246288c39017a198409389668733033462143978e961d142d1837906ee0e6400883971866028c6088921005201bc634496799fa04dc66849658e8e1d143a58c530e9231443308663187202dc5dc496383f234ea4a0c37706e60db41b291f10e961d244a049618a3e1b34380495f9ae21d2c3a2859f0b223674254895d891e310a4adc2bb0d7a038c43e879990921e624accd2b03ea35aa4abc31302491c8e33187228faf355469e837306ca1f5a4a9c5a306f20ddc04080a08ecb1d943c249458b3e16441bc837306ca40440068156928300ec01c85e0927f1db43d78144927722743d749398d2a1f6c435c88310d524be05887490e8e1d1432386ab0d5a1a042408277049e24ae2279141046d24466a7837306ca0a846d58905851201fa448c18f016222063dd912b046d21860dd8182903f359c6ca848d1b551d4e3a587470e8a1d4c40f8c528fe31d243a387f08f1b353c6d5837306ca1e3205ac0a5124102ce3a48747016a02cc34348358b121b043ec8842903f17d45b5481b84e602ec01c81828ea71d2c3a2875290170ddc1b9836d06ca47c23f4c37706e60db41b2800f23e11f966ac82851a811e063a587490bc11d4e2f885fd16d110ae3a587490e8e10ac2ec80b90f01096623f83848287198c18682590d821f94448887482831d2c3a28c1b0e8e307c2f583850282050c3a48745183a1d1c60f8753176e198c23f8da68ea70dcc1b692008dff0ecc1c041418ea61bfc00981408dff31ec0a18d1b0e8a0ddc1b987e882831d2c3a28c1b0b460ddc1bc80a31222086c39d84310c7e218c3b288450fea21843b18877199231743a48c1d0e8e307c2c8837306da0d948f88157139e2b3c26182bb028204fc36085890dfe0d6a3a9c79b008a1d243a3801b0ea6369c3f8c64d21e11fa60de8d3703462cc23ebc29d050a01fa3c4c76b0f111e6e1bb81430e8a1d1c60f874b18360db40f48b5b0be610da0a1c74502861e6a3c0c5ab0d01050e0a187450e9230743a38c1f0f02198c3308bb7182a05f405c80668f03050c022816b0e921d1460e8747183e1e0448887d714aa019c29d831302fa2edc15a815d23d91f5e0a187450e8e307c3a58c1b00b22d6c2f985791b4d1e063a28747183e1d2c60d878102fa2d6c2f982731b4d1e063a28781176d1efe43a86c08f031d243a28c1d056a1d1c60f830d0e96306c218821b02c2050c022816b0e7616441bc836504b61f943b087810fe202541ad806b027e055c56741438e921d1460e8747183e1d2c60d87bf176e1f5c3f4817d02862d6c52a85f31b4e02e43308c148fd31d143cdc749183a1d1c60f865f0e961d242ed87450fae1efc5db879b04ca35523ebc7450f7e09cc5db41438e8a1efc5db8747183e1d2c60d85a306f20ddc0be81bb16b602940a189108fab1d2c3a485bd035a176a3dfc7490e8a30743a38c1f0e960dcc1b2824f0cc61efc6d3828d0d02353c2d586470bb636ac0d6878d8f1a34da3dfc7450e8e307c3a585eb18351e6e118837306ca16f42dc8d3d1b6e1e3614f876f850e01fa3a9c7490e8a30743a38c1f0cc619845db8c15017202dc52a89cf02ba14ec189812509860aec07186258f4e22443c945518eca218a0a1c117039617cc0248069194504f62dc86ac80ff1d2c3a487470e8a1cec5f18bdd17c201fc5e2842d097e04f44d9815f057615445a782150be618fc43087630f2a038c0a180450e8a04f44d9807f178a168c1bc8377003600a4052890482871d143a58bdd00fe2f14216874917c21d1c5f18551169e17cc39d82150c7e218c3b288450fea217c3b087a70c4a369c3318bb1027a26cc15d815f0ea612fc05c8143147515463a2874917c201fc3a38be306ee0db42a88663176207843a5874902fa17822a8c7450e922f8409e89b3057618943a58bdd00fe2f1425f842d0e8e2f8c39d8da70d8217c443d8bc70eca202c1d08745027a26cc03f8bc5003600a42a88904827b1d4c3a2874917c201fc5e284bf0e8e2f8c39d837706da1e343b780b7016a2ec451d830d056a1b0409e887503d21d840b589568edf1d4c3a2874917c21d1c3b78be28f1b18943a987450e962f743a48be10e8e2f8c5a785f31b4e1dbe33180b7176118963a987450e962f743a4807f178a10b43a38be30e7619742ec85ab0d0218945a782150be6)) (q (ReplayFast.packedGroup 6 0x298c3a38c530e923144330866312d9041e3a2874b0b460ddc1bc808b014a248408382590e8e314c3a48c5102862ee43318c7d194e02346688259070a11cc00a895e820f0504045874b0e8a2da43a991548127022c3a387450e96314c3a48c510b460de41bb837306da0d9408380a523e224844f380930282012c6328027167e096465386631772050c3a98ca282870ddc1b691e08127168c04580930b320fa2083c7450e96006c0a18c3903ae279c3a38c530a760c4c0a9874918a2130c08341d782a6024c3a387450e96314c189853b02ba022c3a48c510e76168c2cc837706da259405b8bb902421ea43d687630ece1f9c44b825b0e0a05ac0f4897282a7024c3a587450b3216441bc836501d2054c57580ed189a11cc28e414381261d1c3a2874b18a60c4c29d874918a21cec2cc859106f20d9433084bb028603a40a98aeb01da3134290851d0d9a111c38088930ec60fea0a1c7450e921d2c62884bb0e8e314c33083130a76057409087a90ec620c4234410782ba0aec07186250241024e3a287490e9631440838c3909761d1c62986610286024c07483130a76057408b873b024202f43d380390ec22cfc43a82b90d81041e0a180930e961d140838c4d0a2a1d2c3a2859f0b220de41b2800d0022055c2548aeb188603344f3896508fe257a0a1c74b0e8a024c07481d71872050c3a48c5106ee0d941b6837323e2279c15d84c3020e313428a85190e8e314c189853b02ba1cec2cf859102421e9c3b088750d821afc32e86630d122ee432d84ab047e25a20ebc7450e921d2c628837706ca0db41b991f113ce0aec261874718a61cec3308537105d050e3a2874b06ee0d941b6837323e2279c2d18379011602944908093020e313428a859f0b22075c11a8027167e0c342e784a90286310c0668aea846b1d143a585a306ee0de404580a512423194025837d0f35075e3a2874b06ee0d941b6837323e2279c2d1837901160294490859f0b223044014830d18f212a44ae8c74820f1d143a5859106f20d9408385550ab230cc575808502ad041e26c8093022e043c07483b50e8e1d143a58c53062614ec0ae81210f4a1db441b84f5088e041c2d485ad028716441b2837902ae1d2c3a487450b3e251400a801313ce12a4355896a820f16441b283790126045c0878157010a0f3205ac15d09f220dc3b687a50241024e1da808b0e961d142c8837906ca054c5758107189a03b42ac8c8b0286279c3a287490e96314415d84c30e8e314c189853b02ba022c39d85a306f20ddc09087a70ec21e4c42080e30b12006c04980b482871d143a583650b220de40a98aeb0ab203b43a38c53062614ec0ae836d12ca048467e87a50eda20dc27c86cd0da6302c3f882f6820f1d1c3a2874b18a60c4c29d815d020e050c4f38965024233f43d68767112e25820a1c1070e8a1d2c1b2859106f2054c575874718a61d24628859f0b3203340658c4300fe050c0eb8c3908aa147c25585e70d461bb20ebc2bb09860c4c29d815d0e921d1c39d837306ca11843308cfd02421a1c13487a7046a0a820a1c7450e960d942c8837902a62bac06580cd018a1d2462884c3020e13643a38c53062614ec0ae82d103ae050c61c866119fa048434382690f5233943b1914307f720c423241078e8a1d2c1b2859106f2054c57580eb1816075c08341438e8a1d2c1b2859106f2054c575859f019a032c621807f08aa050c25542358ec21a2443a86bc83af0db41b285e705f1041e3a2874b06ca16441bc815315d604dc045837706e60db40eb810702820f244a9892100963214006801323e231940de897113cd041e1da874b0e8a0efc0838c3283af04dc08b859f06e6075c11a901112ca206c66842358e961d1405385a306ee0de404580a1124204dc642804700061d543ab87df01d6045c4f380bb0196093c13282351971075e3a5874506ee0dcc1b68365001a005400991f113ce0334065896b188601fc0a1c5b90d4616ba083c7450e960d942c8837902a62bac0758c0b014e04ec09b808b0b460ddc1b9836d03ae223444788930eda1d843b188211082041c0068013014a47c40de892113ce2cfc0a18780820f1d1c3a2874b18a614ec0ae808b0e92314439d85a306f20ddc0508c85196224840048429000616241fd875d096e12fc08341d78e8a1d2c1b2859106f2054c575808b0e8e314c3a48c5106ee0db439181e916d225844ba8bb90cc6347c0eb8ca692c30c4c29d873b0b32164432e879512c125d63a2874b0b3e0dcc1b68275047a01fc06589e7202202dc01d83828e471d1c3a2874b18a60c4c29d874918a21cec1b9836d0e461c145dc865d04ea08f44b2807f0196279a4b9c3e90ea6050212dc663056a096a4b8c027167d20be3a2874b105e1d1c629853b0e92314433084bb08d1049629d815d024925be621868f00fd25063a487450b8e0a643f9c6530d591f0e43287c28a671d1c3a2874b18a614ec2998a63017230e23dfc7490e8a2c1a3cac7490e8e11c4325867e8b0321e43ca45498fe60d6a29bc7610f7d00de1028ba8806b1d243a585a306f20ddc0518037006a17821ccc74b0e8a168c04783d6872f1d2c3a4917086230ddc1b28356861b1d2c3a2859106f20d9400a815715d60e5c1cc4143842e009c3a287490e96314415d84c30e761f0443b8143034a1afc0c385488287) (q (ReplayFast.packedGroup 6 0x214e4418852928b36cc0fa8d4085531d243a285a30b2236d46a28dbd03ea16ec20d8d7d05522e445ca868d0d1624be8b481908f5b1d143d68b94924316ac2cf8591095e117a47ecdb70f2a368247acc3b0da230f2449c5ab06e60d94152824c911b12041c748639a6e36ac1438d4e8fd31b543698038816702cc2cc47b3906230b43688c2a8b3316642c8852106da0d9417c85b70f6636446c3837706ca16f42dc820710c636323d9c5bb0fd216dc2cc85910a420db41b282f90e8a168c1bb841b111a20c42de85b9040e44ec5bf8b870e2a1eca447cda507e2359a446c36d06ca0be41bb87af05c216f42dc82071a02218e38a882e8fd316dc2dd87490e8a168c2cf859106ee0d9420d82a90b7a16e41038dbd17222e5434584af171502ce1b6836505f216dc05985990b2214846c88ced1b0e0b840fa81071a5e1fa441840b38b6e16642c8852106da0d9417c85a30166218c447888d020e44cc418488d8e961d1c6d287b316a22ffc2f98c0290631d1c3a28bef17ea1b3c5f940b38b6e07ac2cc85910a420db41b282f90396218c44781c70f9e20f440b888d0166119c418488d91260ef43d984f11119224e3a587470e8a0edc6028bff180618242f88da4911f1ebc170888d83ea16f467048638b6e36d40fa85bd1a8920c63a3814117d61b3c5f3482f8e8a00e45d186d3170d20863a487450072206e32f8bac901b180c47e806f1521202e5a3860316891f5e3a28b5f0b460ed42cc83e90e962d5c5ae8b450c0a1f5a3f4c5a30b22170c2e4841a8fcf168c2c8879308411f5e65283d51b491e3e5a886d116c9181e3c781c681670ed42cc85910a420eec1dc87b30166041e3048607006d02ce3a581070c062e0451786d501651ece67c84f11b691ebe67c82e11b691eb61f885bb19791ea60378071151d1e9e60c8c170be62d623c9c5a90b4616443c985c108391e6e05381370ef701ec00191250ef51e4e3a5874506ee0d941eb862d0b8608123c5c15d056e038a3c3c029042601244b346738ce616ba050c22701411e1630583b9220a21623c0c5670e711db65bb911d17311dae86581c28ecf111411780a2864f0c9c3874763887614fc2d347578e8618f23a9c747059219e4365470586261c0a351c93b111918962c5858f07d11786263856b086a169a25bc15d060a03cc0904475800645dc07e43798c9611d422e413d8c9e1bb2073c11f031d00e61bc83730072167c00680e700260e543a587490b220ddc1b285e1027a0a942dc86530bb61a8c0de84a904ca11cc05f413d8e8a1d1c1bc83730072167c00680e713d60e545f184b70e921d142cf8591095212bc32c813c8bc31d143a3837906e600e42cf800d01ce27ac00983950b220d9414e8be3019e312425484af097f16e4860439f8b76452a1cac3a707290e5e32886a285730ae40d343958e961d242dd85d886230f84031408f8a2a129a01cc7470e8a16441b28395001e004400d80370e92023c609842d0e961cec2d18377006a17844918039043627ac1cb863d0c02108c1068310872f1d1c3a2874918aa0aec25f8037085a1cec2cf859110c6219c432884910f6203435f839f0d12125438243958e8e1d140478c1306f2168c2cf859106ee0dcc1b280a312460e5400b80e702ae27ac577802918d201b41cb820d175d0e563a287470b460ddc1bc80a31246023c3a587490b220d942f0839708460c440ca820c86231d1c3a28c37006e2ebc3038624811f1d2c2d18311072a1d4c2db808f0e961d241bb836506af0d5c2ed46258e8e1d1461b874b175e0f5c0388ccc86231d1c3a28c370ec618943ab89230e960de42cf859106e60d94073815713d62bbc0378c69199a009c1eb831116851d8e3128037084e1d143a387571246086c0b0873b06f216441b2801b02ae2bbc037863d012e219c3b0c8490f0d1d5e1bc85a306ee43ba312c7470e8a00dc3a4859f0b220ddc1b286010c0e2ebc10687e90336003c00b89eb17c62c1431247538b4616441ca84228e47086c21880948e0b12bc62446a38e921d142dc86aa8c4b12bc25b45cf88fe0e0a29bc1bd0bb514ce32384f58b7216ba08ec16100de157c04a877f0f0a227443287af0f5605141a9811c896f1d1c3a280cf1891124e323892f08cb118433f442b90921eb21fdc6470b5d054e0a98a61149e03e4505415382a62afc0768c04861b16ec2d74235846a0b8416d8d5a84b71dac3d942359a0a0b7467241d78572463431f415381e603ac57241078e8a041c518414385c2071a083c7470e8a2ebc5d18493170d02ce0798d048127024c467805111e9024e025804d144d022e1d38382806f041c00887450e921d2c628809314c6050c01b80b313ce057c083801b0e76130c4ad86890b3e16441b98365001e0a94257896e806f041c0a1808b06f21d143a585a30b220ddc1b2800d001e0284668815712422bac0368036820f050c0458153020e329a0a9c7470e92054c23f868682a71d2c3a2809314c602e461c85330e92314405989e70576130c0a1873b0f15041e3a2874b0b460ddc1bc808b014a24840a18c7d011a33443a2874b0b460ddc1bc808b014a24840a18c7d0126298c40589e7004e2cfc0838373002610ac3eb81bd04ca02fa083c7450e96168c1bb83790116029449081430b3e0dcc12c8c7d020e2cfc013901113cd050e3a2874b0126) (ReplayFast.packedGroup 6 0x1d1439d85a30b3e16441bb837306ca129c14f85b7084608344b1868f1af235046ac8da11b660fe45c58b73172a2e44241848904f20a0408486bf0d9a21dc38f8879113d20ae6be89811b790aa62dc82a88c6b34ac1fc8d3a855f261c4bb8d6a8553023c03585ab0b521d1c3a285a30b3e16441bb8365094e20ac6bc8d411b4208142db84231b660fe4154848302121bb4178866482131d1c04781f317261d245c88745172a1d2c5c7873b06da0d946de86d10d9e2df48bc8b8d05f204243e48a2b11061edc89f865f055e17ac31a482b8b3e1644253808f00d6168c1bb8365040a16dc21189630d1e09dc4158979131e44fc3db88830f92071440f8991051a264c1fc910293271d2c3a38b8f0be62e4a415c68f04ee16442d1808f00d6108c2d585a90e961d243a3874517162e5c5ce8b9b1732180c69d8d6b1b3206441f987bd1b0e20f41e6882b09b2112c23086610cfe36c24b1c1f312c5264640f81c503a2345c2468d0e931f34ac2468d32931b0e3c4c4d0df0f91261e1fb83f91abd26161478d2a930312346d149799ad612346cc497787e6361a4b6c74b0e8e00dc62586d117fd25a68be819091eb1d1c3a288f50fd22ff43678bfa8fcf1f9c1c7485590da21524afd1270779251627690ea927f1c54490c039120b17ac01b48f58e8e1d1447a8bf890c716c46ce482f9a760a146a9482983221d6600187590f791f9e400871510da2154308476f892a36ca1f6c3ed0ede35e21f6c49507d91f9661a8b910c0a30ba154c74b0e8a0aa45c5408f8b72023a3d8c1cf038d023e2de808e8f5b2f243468c248f271d2c3a48c3f0d1a2f523b7c4911ac51c5e247897088cb1a3412b408f811e11942dd85a90e8a16ac3a386ed0dd613642db871705a21dbc178866519c2350469587931a5e144c69980af091a114c41488570f9a072408390ea8f270fc48b983bd0556205c41e87cf0b62071c69e81d1051a341a3b7c37706ca081c3a585a30b220dcc1b6829f05e6146420d85c900fe2f2c4af8b732276363238bc2d11a7636cc332814f05e236646a9828704ae123400a8d6a8c7b0fac0f583d68b9325a43f282891a4d11963a285ab0b521d1c04786eb09b21bb4168837706e60d941028cb519aa19940a7851905e2331466087e70f260a7c65c8ccd050e095c0fa87ad0d162f62047c5bd011d0fb62478da083db20141c7410b8db62214229408f8b7616e404740b3904a114a047c36506e60a941bb83650b6e081c0f6808f016616ac3a587470e8a167c2c8824d07da12bc08584650d1e35e42e48da10156123c5ce8b971736180c36791668b9316ac28a845e88cb16442cf84af0b561d243a38745128a256408381f50e2a00e44b68495071e30a462387ff077e220c22f8825217a197c0558d3d08ca113a085c5910b3e12bc074874b0e8e1cec62f8d6b1a7636cc3478495051e07c403f8bd517ae1c5c3678bd30a2a042c6cc8aa30156114c0a288250f62220c42487ff0f6e219c1c690bb031d0fb62cf8591127e36f4257868e811f07b42db80b306ee0dcc1b2808f0b921714103829f07da00541b28373053e333465a8cd519721c543b743ed8b8a17242d4859f0b22336449f8dbd081a1a3c1e685150955023e2de85b9016616dc0f6836d06ca0bd41bb820712420fb41b9829f120a023c6ac82dd10c618f2047c59f0b221c54347808f105d24161b28373053e16dc4a281f51209248649f85b90b3e16441b98365053e36f434784a70a2a24821f6cdb50b720dcc1b2829f1b66167c2c884af07d9222e083874b0e8a2fc43028bf483db16f40f647d18fa21b6c3f6888a9127072c0e341ed8b720d941b682f9112607b24bac7150c22436c42a497391061edc4b5c19112cb09dc12641ed86ee0d942db820706da0be405983b506e60a7c11a896503da218c4a2896b1a7624166938715120925c61c7896f80061ffc441874c92db00dc01c81410be20aaa431c36506e60a7c3a587470e8a2e1c5c28b8116de1b3c5bf83bf16f617c4431496b86ca0dcc14f874b0e8e25140fa8d53050e2f0c5e085eb1b4907b61b28373053e1d1431e894503da34ec38a810717e918f63a587490e8a2df45c38b8317022dbc34686031b6507b61b28373053e1d2c39d894503ea07b46a9828700fe2f045dd8717084e18f442683fc92cb351449f89649267220c4994969851e1f924b2cd051b7a356c0568961850e43ca059c0b30b7a16e42db8d871a5e07d41bb8365040e36342dd895f8b3e16441b98365095e0a9434740b38b7202ca4aecb810da22e9a4adc7470e8a2e545c989538da21b3c8b9493f9b6a07d46a240b38b7a02ca42ec7150c211db624a828917911a3e3a487450d1d0fb66b58d53092a0b741448bbc855330a43028c22816702cc2db87490e8a168c2cf859106ee0dcc1b28207055216ec20d84af054a0fb442e868f8eda1a3c346868b16e91a3e3a287490eda01fc3478b9c90bb0dcc1b282a50b22167c25787470e8a44ec5b98b9517262e2c3f286cf01aa224c5c6810b15190fb61b98365054a16442cf84af0e8a25144ac895311260fb40838715092a30a21f6c0e90e961d1c39d8c5f1a7607b40f8828f092a01fc5ea8bd717921c5c36783ed17a618f4085885d127e2a8a4a9c74506da0d9417a895303ea041c38a8d2705ba2fd24a9cd3b1aa60a1c16e84951779))))) (q (q (q (ReplayFast.packedGroup 6 0xac6003875a83e316dc2f186010d9a33d40cc89cf0b6612442d88fb1050e293c7df81f10561293e67a81991f6200541d38eeb141a07cc4c891b7032128ee1478190939f16dc2f181990b66287a4dfc127021912ee26c83bc856302c414387df03220b5c3de82b122ae0e744e741f181560a3c2db860103d607c425d88250e9a113c2308383073a0ecc1c680e7056237e4401802322fe036a270c4ed101a209441390df10260e3442583ba8977437c43589bf071d0ac614380b1071a039c401912b228e21bc11b899108a61a5434982b109c21c7425d86c10fb2227a4e7c9cf070528c60f98190945f43340e24a1f8b623e8250cc383070213142a285a6942f17742ec82cd142b13243654a0f873a2836230838293d743740e249e985a245e24b2c2d112c9279e168824693cb195c4f1c5e3235127860f981c493bf0edc4eec38508c2112a4d2d157220a13b405789a493b706840c049d987e644541dc49d787020e141ce8461071a43844c849d58eb627463f08236939f11844c843d389ae02fa1e8c3b9077a0f4c1e884e10ff12736394862c90eb21d4319870093930f9c1c249c7868e055a4e2c08d00a9270e26c8840938309a443649bf87d61a543898636937b0ef48da880c937313b440689b7a36a0eea4dac7770f9d26ce1928710936307ac0e249af811a00143a8877500a925e616d89a892af0b6c499c239038e093c0e58184913b0c5c0f24883908e228a436c65705e2092a432c9790719215e1dc884b873a21261e78380908b24cc3a6484390460ffa420c127022520f61ea83b890731f8c40c480d89da430a3fdc3f3071d0cd634a84530e26136437a4219866a47fa0ebc21903ad1e1e21787868f3b1824406411d88520472386c79d0e191ace25f86b28f1712f43c547938f2600da382c73f0e091c860ae89568d831d0436046bf8e821afa091c15d024504860ae81208e3f1cf438f471d8e7a1c8238dc73d0e351af639e871c8c7f1d0435e409982c2026204ac1610129057e3a1863e81c7057c07147018e7e1c02381c73f0e05002e3fd800a8fdb212441c40038fda000a3f1c7ed0fc51e463f687908f4720f43d14777907a1dda40ec865103920de44e88368f43215c3d0477590da1dd23b8c8830ee116264258588907f21142c447f7908616223fac8410b111da641f858886b71fdc1ad475d8fea0d6a005c7690015000e3ae80028e9b1d34001414582b6051204bc161012d26062f389808f031d143c043278e8e0c9a050c16901411c8e0b08722896f14bc25b474f8e861d3a1ccc08f073102461628090935b1d1c8e84583858a160a43cc107186102960b480a4813f05a404f40a382d2028a099c1650265055e0b181568c8b1d2c32247118e8e1c4239cc7450e711b2e3a486ca82a3058c0a847378e8a1cda39ac7450e691cce3a287328e1f1d1c387470b8e8e1c2a384c7470e111d9e0b487668f7f023c3df44678646119a3e0c8790f8126a611d8779038d1fe61ad8589141e1fe24d3c35b0ff61fe23efc23b03921de63bc87de934b0eec22889a3879e45b24cfc461133b1364228499b877a46d42294425891a13ac88b441f81624572107c4250b1e107a104c20906c2083a3ffc8830ffe434203fc5910b46108c6d98ccd055e01fa4ccc07f020e1a3a4cbc64b0b5d263e4c78d3a932b064c2ed499387c207a24c8c0b1089d0a0632a85ae80ff01fc3a487450501205e36d91b1102d20c63a38745184e2fb43688c288eab1d54001413d8e8e1d1409e47b390621fa43a387450f65263e6a982871b65261e046807893031d1c3a285190c9e1baa4bcd0df0fb51ace04787490e8a167c2c8837306ca0a7425486b292ef34dc4adc5b11a79245e3378c4491ff023c8b1488789de11423dbc4ef08a51ebe13b8481125d1df68d181908ccb20f43be4635892a0e3a2ccc4ef2185053e551806f1205042656c806d122d01fe3a487450212441c03f41098d161a445e6408f8b7a053c08485bb011d042608485ab0b521d1c3a2836d06ca1bb4375851705e5023e04785b712c616442d1806b08460ddc1b28205021216a43a3874506e60db417a859912ee0abc5ca8b9316fa1b442dc8dbd053e23fa2ccc36d06ca0bd404785b712c616442d1806b08460ddc102874b0e921d1411a8b7d17022e0c5c386350c061a344bc414f8b760424047806b0b5616a43a387450b4616442db8423029e25dc2cc85170dd516662c885a3011e01ac211837706ca08144b182af0b7216646c6895b1b7916662c885a3011e01ac211837306ca1a2415288fe829f023c2db89630b22168c035842306ee0d9410285ab0e8e1d141b6814f110e0be42dc824d04ee18d45ca8b9316fa16643688dbc8c6b023c4b1863503221edc44187c90cca35f41fc8db48ccb19943d782e107f233a2332c963039116663a38745172a2e4c5be86650da235144978d7c829f023c2db8963021216ac2d487470e8a0abc2cc86ed0dd6053c16884d922e634ba2ccc08f0b6e258c2cc47518ea2000a4bcc5b7223d25de28a83cc91ff2dcc3a48745172a1a345c84887821216ac2d488778e8e1d1428986ea90df215c43747ad90ae221a084c5bb021119963a48745172a1a2c5c844898a321992084c5bd02110aa647f806f152d0a063d68c2884f325e46d9420d80e201cc46d41098b720aa4047806b0e92) (ReplayFast.packedGroup 6 0x10de21b81d103aa324a5f0c7151b612ef65de863d8e961d140e2863d07792f76143892e97b345bc1dc4bd5800a45d2591c0b122b126060d08b228de31bc41dc462d811e1d2c3a2837706ca081c10284130c5904f61b68365027a260417948778caa21da5e9c13700f52f46047874b0e8a102c31647d18fa207225e7c7ad0f992f363ea8206979707ec0c6495d8e961d1c4ae4bbb8e8e25b43028bbb16fd2e562d183770022028a154c03f014504263a2810905522e52084c745020e04225e4c6330fe92eee3028bba978f44643e74b5d8faa347a3f2cb5d0e961d243a287e4978b180c5d34bbd8fd2071a5ddc6d117412e066a28dbd050e356a5becb7d0e961d145c08b869773368438a8da29703180c5c04bb7802e06f25d6c3f707e232f25d2c1f903ea32d2405c74b0e8a202a450c55111412d7e16886ee96bb041c3a587490e8a2e943018bac90172d744058b4a96bb041c3a5874516ba18145af4bb185ba26a21acc62b0e7105860b0883f0fee1d942c0809706b2038a5d7c133063e02fa5d4c53d0a410c8e19181e49737195428b845c973325bc1c54b97873a17724b0c0ad12c12e461f883b8971b0fc42fd4b7b87e225c25bbc18116eb060c0e5824f1615258616d896096df15c420d4b6b87ee2da60fc85fa965b02c45964b5b8e0218cc19441f184ee07c25a7d175038d2d1e02b87750ea12d168d683b8968709cc0c185d70d051fae17184f70fda1faa5a0c4810a2e2b2a59fc289015208ea4edc1cb13b52cee11281e496731d543d080fe966f09cc0c14b35863a08741bd4b339942327c1bd4b3199e233bc1bd484d909a1d5a597d17503892cb61438236965716c467d4b298306060412781cb046e1de40e24b2784521912591c24f03052c7e2d89064963721bc3dd4b09891a0e32242c4850e392c1e40983ba95ff118422841b9837209ac0c140a1887e02824abc0b1134a1f3c3f0895680ab075402a4af984961b8c3424509815a255a011c02315f216cc59185b10d122c1c2fd83f107ee2bfc2848fbe95ff195400a8b1f1dd61ef41d38471220a2bfa583c65503ea07e458d8b0700263bac284c4710a112c1e7d08b0708e22c22591cb230bf60fc41fb8fb9164b00547724b2383ea07e47cd80131dc92c7e51d8b1a963b07d40fc8b1b1dc2004c7cb4b1b802e005476e46f18de22062583cf971f420fc42388b070771299616d87de8bf729942f685fb0c1607143af885a963307ac0e44b17a2561d5224cc65508ba116c24c8ad8962b029c00145098caa117422d83830a120ebc2574b138dea1bac18d8710961f0c8438842c385861b2a586c3f310ad2c2e0e38b058ef208e257cc5b315f216c4582865515f63ef47f1847108ba136458383bb16130f3c1c24b079022437c22d848115452c1601185b30b623f543248fd3054f16dc8cc42a3854e0d7c151485790ae0e2a581c5e30b6e0662580c0ad05b62f7a57fc45d06fe13648dd4afb8bc619548af4af98b662be432a85b10b7616bc2f18afa95fb11c41c14afb9fc611c40454af980463f4c2f185c103322bde2d88fd495e70e9c1c042cd859a1b2a578c39d07012b6627e85090b4d2b3e23883849597195422f4ac1813601824dbc9b708a507c61278236804716cc01181f1002e2b04248801315963b841f8919d218d2b2e1fb81f914c92b2621e86449583008c2d981f1002e0f3c2488013070a17ec2308ac10156113a561c2f110812b06412882721be437486381c503f23b82536c3bd04a346d422841f18b66008c2de801714da004c1288fbd1dd227641f980ab079e07c44b842518046003c0098a6d0d1216cc12881d5002e072c2de85e319ea06642fd89b914ea2b044ec83d0958339e47988aab824e29ee033806107ca028a53ac5bd06c20dbc0fe81af14d30a840cf4251804616f42d98a6d14ea004c12883cf14d2276477485e303320f462d88eea84a3008c53a8a6d0b7a16cc1c2838108c20e7412881f1071a201c16bc0ab00050946011800f002629d453685bd0b663ef46848d0d1bf629ec77085e3015633d42278fa7104a209c416828923b6437440987e3135208dc06e80db038a0b5c169825100e603840f783d095470e3454dc39d07052a2e389869483e307c41c08825073a437c1c68a6894f73ef47df8a778bc6066253ac017004529c61d3884894db008c2de85b3091a005c534cfbd0bc60664533c5b11f7d29560878165025a169a4dec4ed1379277e33287ce93871b2c2ed43b783ee113a0f8c00122da113a011c1f114aa16cc01181f5076e12444ef89c314ce1f224e1c9b903ea07140e481d505a217bc3c283f11cf23cc453489c3077529a64088a67a19228ea4efc1f5079e17ec2f681c50f921f3c429915713be182a225c3b307050ede0fa84910b620edc2258a6587721e1440c85ef0de31d7c0e2444b874e0fdc00a838308fe3baa1dbc3cf0bf617b40e287c90f9e214c8ab860b076e112c23083a706fd1bbe37885ad0ddd008e2d98a651f7a16c47f185cf091a0e741d9838d1c06200c40390df22fe45ac14780ab01b6063c011874c94cb16cc2d88fe314c70e9c2e74a5583e216cc7cf849114aa3e5c1f890c71002204c1dc85b1149e3e8252ac0151dba0fdc05583a710920e0c1dc846114aa2052530c1f9038929568a3844e949f0f3c12c49cf88660e021c4c3f10711)) (q (ReplayFast.packedGroup 6 0xbfc2d7810706da07841ab880b03a2341c0fa8191178a1b44872414185fe09f404785af020e1c540a084bf8b6634820a0c2ff020e1c5414690fe820f180401a874506ee0db41b28037007205042f983c1078630b45b3810703c22f345d1427d8b620bfc04787490e8e1d1413e86ab097e19fc3408461049e1e546ac82dd164623f23cac08f0e8a1d243558601006a0ddc1b983650e2a00dc01c81410be61e5414f820713320f042d74795806a023c3a2837706da16bc1e1807f16cd09f613e892105fe167c2c8871511fa111c1ca84a6897f0bfc49f8db684fb120417f808f0e921d1435682770f2a355413e8d9d097e1f5e2d98b5c8f2b1d2404787450d5a0d941b9879505391eae4ae80368f2b005c2cf85910f2a12a22e4c0350bca43b21abc03507820f141ab42ff9b5e17241ca8d7d1b5e023c3a5874906ee0dcc1b683650bb20e742d98d230f2a0a343d58da31ab61ef417f880510560e323dfc3e10dfd1eae3a4874b011e176c0d087d5051a35140c782770f7e2e023d3c1d50389149e2b0833b0a4d1e4e30186050de11ba6374810c8edf280406589348d67145c087463d93de2a040798a788bdf01bc03686f08b9316c46dc453788560482279ca2700ba233a249c1230e461d943d5439981521f7a1cbc7d51a35050660a814086af1d2c3a3835716b22d942f88b6286af072c3a5874721aa1e9a17fc08f0e921d1c24942af89e61b6211ac2e1039105fe2d98d0e810712541ab4035872a020c01a837706ca0abc0bf81eb040e021c8a885ad039607143e490c906da0ddc0f0808f0e961d243a385db034205f4340818d12ed05fe157808306da0ddc01a81e103960e5c047874b0e921d1c3a282ff073205fc31783d70bc616b40428081046a200429b85db02fa1a048814537811e1d2c3a490d0846b0ddc1b6803503ca072c1cb90dd1026071c31e83b905a213641e78115070a018c11a80b904950fb6340895a82ff0e641cb82ff011e1d2c3a487470e8a168c2c8841b02fe25642ed85d903420e741f6838b1002437440981c7077a0b4426c87e90dde35121f6c1f5105d05fe3a5874702fe2e4a1ccc397011e1d2c3a4874507d60f5c2ed85d903420e741cc8d2b12b20a2a1ccc3f112a50bfe3a587451ace0bfc1f583d7111d0bfe3a5808f0e9217641ce8d370e8a23fc1c582ab100218bc2f190dd10262ef46d742af810600d40e58397011e1d2c3a485a30b220ddc1b28205083a0e6415781c50f92437c86485db0bb206841ce87d7178a2eb40bf838b1acd05fe37885f1171d020e1b68377006a01fe3ea81e0806b05fc3ea817f002e020c01a808f0e961d243a2859f0b22176c0cb819500fe12bc25486510d5901fe1cc85a30b2210743a487450d5e30644cc807e82ff05fc04790e6855f2e945f1417f872a06040dd8019010700d4047874b0e92167c2c88013002a00340bf8181030a068404185d9073a0abc35984ae855f0dcc1b282ff054a0abc3c983ed06ae17bc69b43ed86e60d9417f82a50f261d1c6b389850be62f5a1abc28f01cd0abe6a08d7901ce09942e4417f811e1d2c3a4837706e614da041c37306ca004c24082ff054a00541cb85a30b2205fc1578083083625643b781f513323502041c17f002a1d2c047801309020bfc1f68745010618ba157c74b0e8a1a3c6a08d7911fe0fac1eb913a82ff0054009848105fe0fb41b28377040e021c8a880838b5a2d2a01ac37706ca0abc0c28035002600540068357040e021c04191510b5a25fc240817f169925fe2cf83732022023c3a487450b222d2435684af12fd2d261b9836504ca0a721abc035001a00542cf874b011e1d2415781810bb20e741b99011002606840c2874506ae2d2431783d70b5a02145fd86b384ca1aca5fdc59f0b220dcc1b284af054a25fc5a6c3ed169711cc22d497f94fe25fc0658b4c9693168c2c8841b12b2202c4a9cd3b105f254c0738277105e0a3c3f98db292a7120417f876e86af0e5c2d18591038a1f2486483570836202c3ebc18d1a750d5e3a28b4b0e8e2d24047874b0c5e0f5c2f183eb0de2254c87d8dae806b0e5401a42af811e1d2c3a4837706e60abc009800d0a6d0abe047874b0e9200d460d85da806b023c3a5874906ee0d9401a8357073100d62d18591083a0e5c1bb8365183e082c6668da5055e00d43eb8bfb00c90e5e1cb87d51a2616cc6c14397872a309c0f58d2f011e1d2c3a48396984f34bc6c1808f0e961d243a28c2b072a357c0fa85db0bb2361c0d0839d0c5e0f5c2d683eb0716201c8b5818f04ee1ab46c682871a9616c461390e885ff023c3a4874506e60d9435782ff0d5530ae697808f0e961d241ca83979abe176c2ec81a1073a06343de8805071a120424784951b020e5c6c64c298c9a16ba613c28d1b11309660180eb14bd308e27882e122e51e9e3a587470f4d307e2d1859106ee0d94210820b10153076093806698370ddc1b98bb780222eda60ccdab03a234825e2c0390e961d1c5e28b92982f049c0604c15806e17c401c4c138e2a042a4efc9df00f5304655a8aa1019e250a605c6cf157d2df64458b7c97fb0f841e445f58bea17cc5f54bed873a2fb25fdc3cf199a1bc44b187d517eb16cc68e4bf18dfa1fe25f6c3f311eb444c1dc42798b22167c253827911ea36d25f3c5fd03891fce04787490e8a1fca5f1c9631999) (q (ReplayFast.packedGroup 6 0xbfc01c8035020e16b43a58745011e00dc317862d05ba353c326827d1b4d00e601a81070b5a1d2c3a2808f006e18bc31687d500fe041c2d68037006a2f440bf81070b5a1d2c3a2808f006e18bc0f5915107d61d2401c407f820e16b43a58745011e00dc31781eb006a45441f58bd10e92359c01cc1c90ffe1f2201bc10702821934323807f007200dc2f58910848713641f583cc828301fc01c8037028217ac6d3414185fe01fc01c824306ee0d9437c8141051a09e213ec7d50b6a346a13cc07f1041050603f803905fe1be40a04243878a369203fc2ff020e1d2c3a3837706da0d9403f86470ca60bd412182791a9e369c16e827d181218145c2828d8b6a0e5c103427d84f20bfc083807f0ca6353c16e83990162191c6d3824306da0d9417a874b0e920ddc367915b180e18141468b8284f3041c03f865306da0d9417a82ff04fa09e436880350e960ddc1b685f90bee2d4c5f483e103c909f62f58279820e01fc32982790c8e16c4231427984860db41b2810700fe194c17a8399088e00d4047874b0e921d1c1bb8c090c0a180c5c28bf3040e082c20689950e921d142cf859109521aba121c10700fe191c87e407f85fe041c03f8da504fa01fc6d982430d1a1a2c1e18399088e0bfc1b6836505ea0f0412b84d9072a09e2121c3c3048601fc6d281070e921d1c1b68365084636c432682f50bd63032211c07f21ad0f0e17f807f1b4a041c16e8d5304fb19342d88426848701fc6d98399088e0bfc3a587490e8e167c2c882430da2313c34584ab1881090e03f8db31b4a0e6408382ff0e961d241b6836504861b3c37c8db10c9a0bd41e08c070d161192121c1070e961d243a3836d06ca302462782f504861a345ed407f85fe041c01a874b06da0d9438a8dab078636dc32682f507820b7413e86cf0bd625b403f888b077e17dc5f4407f85fe09f438a8dab0bf20ddc1b282ff0e2a36ac08383c31b6e19341e082dd04fa17ac1b682f50f56081c3a5807f16a509f617f81070e2a0f0c6db864d07820b741b6836505ea36ac3a5874706ee09f21e1c2ff0e2a452213ecc090c0a09f41038b848733041c17f84230732192c32884270786369438a8daa884f2f846db43c38846041c1cc865105fe19641e082dd0df20f0a1e0c3c11aa50f0e1b68365020e0e6432c82f50ca2108c3a5874706ee0dcc60483c30faa081c14f8b85178618144c743c386da0d9408383990cb20bd4211865105fe1d1c1bb81e116aa074460c87151a390e6621181071b2a0f0c1cc4423820e0bfc01c84230c8e19446ce86f91b29108e01c8037084617ac6ca44238072041c17f87490e8a0dcc1b683650c96196417a89211a9e369c3c682dd0faa303c13a866317690f1637c8db08787191c43143c18e2a35621cccbb91b310b566128ae28553168c1bb82a883af03b45264107806a023c08381098bca16ba083c1071b4a04240a0c3c1055504261cc8141020e369417f837706ca042416882d905aa09340eb82070fca202c32f87f11b4d075e6d282ff128236ac38a8395006e36ac62e87490e8a1cec2cf85911ace12bc24a8831188e2e74213819303ae2cf2084c3990282041c6d282ff0b220ddc1b281c90f92432442983c3128236ac38a885d00263324105815707f204245ca8d66878734dc0c88277051e1fcc6d541c393b6070a1ccc141020e369417f837706da0d946a782f505ba2df4146c2070026082a0a0c1071b4a0bfc1b683650282353c17a82dd051a0e641e0c1f9002633221ccc3eb07310d5e1ab8b848733041c17f82dd011e1d243a281c90f92214c42e8dab0d5a09dc1cc4357970e1b3c5bf428d9b4a00d404787470e8a0ddc1b2820705562e1c5c286cf0b5e0f145dd414187d6041c6d282ff006a023c3a487470e8a16bc1e28141051a369c1e087d522f60aac0e287c910a60d5c5d08bab10ba1fa43338dab170a43d45b643c18282072c8904357806a1d243a2917b0556206c17f87490d9e197c5cf4141806a023c2d783c1011e1d2c3a485a30b220ddc1b983950846176c37f80130379041e0838035011e16bc2f28bf5020e00d404781410b5e179414691088283023c2d782ff020e0db41b282f5028200d4047874b0e921d1c1bb85e51aa60b741ab86f91b621a041e18b5307db12cc0f043c38bd60d5e08380350bca0bfc6a982dd06da0d9417a81410e8e0ddc5aa81e50e8e0bfc16e874b18120d5c1f08034839b22843ab4141806a1d2c3a381410bca17246a982dd039a0fb460485f507820f0c3d98c030aaa1f543a3874b1812109c01a85e5076a45ec5c28963109a0ff21f6c0350e9617cc2fe803717d21b3c1e1896c8283023c2d74107811e16bc17f810702821b3c48241418c0200d43a5874706ee0d940a083ed040e202c5d383c10bda2e221f6c27d00720bfc08387e9006a1d2c3a3836d06ca250417a8c090c062fcc1e083578bda2faa13ec2ff00721c543ea84be82830bfc01c8715020e1fa43a5874706da0d940fa860503f2302417a81411282004c66a4141811e1d243a387451a821ab411e83ec820f180401a808f0e961d243a3874506ee0d9413e85af020e0504356894104ee081c1ab828d0f2a202c1e28ba10c0a312a405c87917891e5617f86f90da234f40fa81910f7243742fc81c286af18041bb836504fa05044a082070e92023c3a286ad04ee) (ReplayFast.packedGroup 6 0x248426f891701da230421884291492186c52044df89be13a249ac16902c6235410d8ab89243058c0b28abb01da292a0ebc16302ca075a48bc16902c6235421884291572186c55844e982c605940b3892d01da250a26fc4e909be21ee0ac835685ab1b342c9836302c21cd434487370b360dac38782e105a91e3e300816902ca2324258842914b6186c52b475d81d614ec571465f82c605940b3894f01d624da1abc7410576130c4a542d58c0205a40b1815902ca059c55b89071806291c4dd8c010e7e14ec15d84c30d7e21ec43e855109622ffc30d8bef0abe10a442341618b360dac366870f02d2058c0b285a502ce054c39e82d5122e2adc4838c03148e26ec2b0853b0eba197c109821b042e08443c78bff16420d5c59385d30baa187c6008be517de130c014842f00de058232fc165148e166c1b586cd0e1e300c29d831302c62adc2b0833b02ce26ec0b489070e7a056449089a710fe24d45ff865f180217445f2842f09821fe232fc59b06d61b343878c0302ce26ec261865f0d8124d60ac89a710d205a425889069243058c55b856102ce26ec0b489070e7a056415b82bb164230042e98bff0862175c3ab8be510ce1304423475d8b360dac366870f02c605940a982d5122e291c6018313156e0cec0b489070e7a16941ba86010c8a2ffc302821b08620d5c0b389bb02d2241c0b18ab702b20dd41b18207041601ac0658bbf03262c8401382b7012f025c3b2875c85ab058c0b286d50da20b5248bc16302ca1b3c0ebc1d71579244e6758c8707aa33ca488c5c30ca64662482c1f512c10af632b824d07820d2415e82a487130fc41c18385073a0f3c8ce838891ff0b9412548fd83f2182a23dc73516061ce223bc47708f601fa47dc0b104811ede4ef81c88f3f1edc277879e91670f2c21983cc911f14fc1f4488b87ee257a443c461018122161f083c690f3179c5894317867a061418b8182874b0e941c1440d8866195417d86551596103422e487788d60e0a431c5e50799213622888850db120c62dd83a70bb920be0d685dc90572bc41c54795873a1e52410c4911825207e0b4816500c5076639281d8903705a40b1837506c60224009820684af124412b480b82ca058c1b5836308c91ffe247828504ad1fce1b8836b06ea0d8c5998515190d1fc62d98d928fdf1b0c34047e98b7e19442d747e58b0215223ebc3130e011f5636185de8f67193412447ab962e08ea3cac16902ce0684013804318c51e4613281828f1b236c06588b283cf0a3c69641e383c60da40f3476387e625c23a5c2bd030512c610d84310ead12b6258858d095915d62ba81568e9302bc443474787c20e023a2c1db03ba00e239dc5bd0bb91bb62e391ea8d5f179420983c88d1f123c227409f835a16f40078767013e110c2ee468d835a16f400781810ece076c2ee8443014519a633486758cea0fdc1fc90208ceb40cc1f990268cd33bfc77b83f11df1199e0d682c9030518fe37786f50c921c42316c56300fe131c26283828bfb041c2b58383098a01fa2fbc38507960e0426685650a7a10d403f44bf8ac612fa2fac4eb14d917b65e4870080a70f3c02945e1830a0b140c041b7836e060a097c26f025d172e0c0831d030517260d681808b4f13ac22945a3886610822cfc5710e6d0d662b883588b2313ac4cd45878a262b2a25fc4c7027912ce1fb83bc89330f7c1d2807e862f0afc1128317007112260d685bd0bbd11be0b281672215119617a810c886f05a4489816311b601cc47d84370196053c1b8836303360a92231c16502ce02f222ac23d021910de0b4816302ce274c459806f1299109e32c845a82a315bc0a8442381ba0e3c3c88806881b13142b5807e878b16fc39286aa8787144c1e543c18cae092a123c267048d0e6614280a90eb2063a1cbc69f05850e56262845509550dee2bf85850b0e1b441988b5a856b0ad4331863e864b0c94387422f845e02921bbc6170c890dce322870f0b96178c1b6c1990e2104be09780ba86cb075402a89b503890bfe33a83210b5e178c38742fd8c9e467a17dc53f0a8a1172155c06700c6089c05141318b2a04c4154c46f051b030405e82c7202100d601a8b3484fb00d450c4279806a29520bfc0350931050601a8ad8827b00d43b14107806a1782047c0350fdd01fe01a85a6807300d41bd403785f60d7417e4035806e01fc324810702fe44d40a0803700fe192401c817f1aaa02c401a85e7027a36dc0478db10e8e1d143ea8d3d091207d414386ef05a243ca0bfc5b1020f023c01b80350bce00e409e88770b3e16441b983651b56041c68d87d5072a0aac316829f094e1a3a083c03700fe1924898408f806e454c1f58591006a179c43b859f007204f45e884a7028201fc32487470e8a023c6b38d4f103e369c058838f22ce200c26c8b5f020d023e01a80370bce1d2c3a2808f0c5e18b403f86490b621f5a0a0c03700fe192401a85e710ee434a083c0b10e921d1c895914704722644334891680ff00e401a80370bce1d1c3a2836d06ca1bac376851905e500e601a80370bce023c67a403780720db41bb8035020e16b43a58745011e00dc317862d0faa07848a884130e9217642ed82a9086e0f840324039820e1d2c04787490bb20e7401a85ad0e8a00dc317862d0faa07ac8a883eb17a207143e490df00720e2c68740398b66)))) (q (q (ReplayFast.packedGroup 6 0x1c4208cc84710ce1d5a04bc16302ca025c55b811917fe064c19d833702a615745bf419382ca025c5238163156e16941ba811917fe19141878c25062614ec30081671376064c60084c30576084c0b4890702c2056419981530ac21c7445188a5108e269c214821117de187c5bf43338b4a0dd43228169120e058c55b81590aba186c5bf8bef0422157c21487f8865321d4360430f86d6166c185c70f02372c0c388411982ce025c4dd81931802130c15d821302ca291c0b4890702c62adc0ac836b0b360dd410d84310652309438787110666046c185830f02322ecc5a88967004e47bc590433382c62adc0b2833b05aa054a08dc13b0862086c3fc835b02361d8409b8722865304ec189853b0862086c26182bb02721fe20c9c213012e059c4dd8165148e05a44838163156e05842d0837102b20dac2cd83ff03260adc15682b316422efc5d985d306ee2ffc0a984310ac20ca438886cb0bae30943448be50a761304293432982ce26ec0b28a4702c62adc0ac865d0cf619e45fb8c250a6a12f42f64213812e058c55b816102ca0dac2d2859b06ea1d0c39e873f18c22ffc0a98c250dbe191430c836c8327025c19983ff0326059c4dd8165148e05a44838163156e05840ac836b0b360dd41ad83290a921d843cc83550c661f045f283ed1642009c3c58bf704261c4461285d10a761c140d38bff02d610c42f9809916a201140f443ed812e0ccc1ff819307d90cce0b18ab702ca0cec199815306ee2efa1ffc165012e291c0b18ab706d6166c185831317661a7461243ed82ce26ec0b4890702b20d6c1aa85d717c90d563cc84c10d79084e32e8677184a14ec380419382d2241c10b821b1642174c5ff409782c205a40b1815902ca197c10980eb060a237404b857b0b0a15fc25e84b90982130c56d8add158e2b840c982b902a60d541f689a7042e086c53985d515bd0fb60b182b70bae29ca1aac5a106e2058c45288990e3e1a24365865d0cee1d0215cc5a10b260dc41b1869b08f61b2a0c9c16302ca0cac1988aa506ee054a04bc163042603ac0b488dd060a197c0ac8165032629cc0138217056e0d540a9809715be1d0c21883ed06562a941bb8ae112ce0adc10b802702c605941b58375008a012431e80e303d21e5c0b587c305710fb615b83ec812f05a40b188dd02b216941ba86450c3615745688089151e10a43d4832d18ae025a1aac65f056e05a40b180eb11ba0c140ac873d06620fb20c9c163042603ac0b488dd0cbe05840ac816506d6166c1ff819306aa0ab415d82b3154a2b8454f85d315be10c41bb81530aa21a2434f8add0ab61c7c45188470eba1a7633c87108aa3058c0b280eb06ee054c0b488dd08620c142d081590ea60b0c3ae8ae30dde19746dd8701112a225c2a888470e3212c21bbc5a10b260d8c34e847b0585064e10980eb02c605840b28377065a0cac1988a8f154a054c0c9855d15be1bec571878f0c461f9414fc59306e20d8c39a829f0cae1bca3f2c7250bd717ac6d6478f86ea0d8c10346fb86d6166c387858185aa1c422aec5a506ea18743224377842603ac1ff816902c623740b0815902ca0dac2d2859b06ea1604108821b151e2b7c1bb86450baa180430f861d158e2b440a9863f085e1574387871d0eba220a2c0c21301d60ffc0b4816311ba0c1432f81590a92160435e8ac70df6175c57047418e022b8a37dc21301d6058c32f816911ba05641ff83050a92160435e8ac70baa2b7c4d3889910fe0dac2cd86fb0e22197436046fb84260c14075816102c605941b583750eba2b8c38287010cc617cc54f91ef0c791af601480e287ff058c3a1874115be174c5704303891e430a109c16506d6166c0b3821314be1c4418183fd8cf219dc06143ed804e085c3f280e2860705941098a5f0cbe297415d84c302ca29743a0859b06d61c3c38886490cba058c501832f02d223240ac85a506ea2c0c360864510fe296c10d89a706060c045118a3305aa1bd42d483ec85ab164c1b186df0a6611ea109c16302ca280c19781691192197c2d286f7060e0b5452e82bb09861af437783fd0426084410d8a23145a296c30e8b2687fb1bdc37784c305761cfc0b281691192058c501859302b20d8c4d3887f104621a435f86890e7218042f1878f231e1bcc52d86550c36187452b80890abe01bc1ff8cc3019a13841fe46bd82ca058c0b0859306c636b435e873502a6058c0b28a030ac21cfc0b488c902b221cc52d821b0862269c3fc887f0df61b02439c16302ca280c2b0873f02d223240ac85a506ea1914300871d113e228c45287d9134e1b0410886fb145a211c30f842914ad1af639f816502d223240b0816302b2169434486bf10e621fc8f489a70426084410d8a23145a296c593861d0c021af40a942d58dee197c16a86ef02c205940b488c902c6280c49b8c810052009c52885d7143524de006813719ad137e021802719010b5637b85a10b260dc41b182d50e721cd436585e30c921bca16ac16302ca280c32f869d019628e20b0c59306c61b340b0873505aa1a7434d84df05c2058c55b8bf901aa2efa26fc6cd0b360dac387816302ce137c274893701da304249bc16302ca27dc48bc0cb1469137e0b18165122d0b560b0859b06d61b34387816302ca0b5426f891781f203cc3698a0889bf1b342c983630e6a1a2439b816902ca) (q (ReplayFast.packedGroup 6 0x3cc45b80e3140a10c43a18167124a056409c86790cfa281c4ff82bb098614a441a41398b360dac387812502ca025c04a80f902d2058c07988b701c6281410d874302ce24940b081590b4a0dd41b189f306020acc09c81530c7e0cc42f3835b134e1d84452871d0c0a27c4105806b0e4601141f481e513f6013431e41398b360dac38786490dbe16ba092c097012a03e40b2816301e6164c1b185530aae139c27285551402054c4fe832902ca025c04a80f301f2058c2aa89fd0aae054c1b5859b0c4e04941838301141227cc17f8710824b025404b80f901e6058c0b2855702a615544fe862b13e20cb43008167124a154c50082b9140e0aec0b488b701c6281408cc431043605648c740e3812e025407980f902c605942d283750c8a038c2ab855502a6186c4fe40e3812e025407c80f3024a04640b181650b4a0dd4322830f14120c1c296873f02d222dc0b3892502c216841b88159108e162444b84d50e02197409c89f90052038c50385d30d96010c64087250ddd038e0b1816702ca249415d80e2827304940b1816502d222dc0b389250ba2175450389ed0576009c071412582c6059c0b289250982130c4fc85d1140d046604a8163012e03e407981650b4a0dd4322830f14120c1c39f860102d222dc0b3892502c205642be8429085e27f44fc81a50c3e17440a989f1140e0cc410882bb0909025604b816102d2058c0ac816506d616942cd837509d204644fb88d5042604e449082bb012a15f42188429085e2ae45588aad0c8a069430f83730c02054c54481d7067208441898484812b025c27481391242130c15d821302c6059408c89f70a5e05a446a8159012a054c2ab858909aa049435e8337155a009c2ea8a6a824b025c27481391242130c0ac816302ca04644fb852f042602540a98557108e219c43e82bb02d2235455c86c10b621d3a04ac09709d204e4490816302ca04644fb852f0b2605641b18125012a1ce43448356812b084c04b84e902722484261816302ca04644fb852f02b204942c484d50f12211c43e82bb02d223541b68ab106aa15741878a890d82075c10880710cc21af404a8ab303d22ab21aac16302321804109809709d204e449084c302ca27dc2978159024a211c433835486db1804109809709d204e449084c302c6059408c89f70a5e0564092884710ce06941aacab9126a1d5a19bc4d501c5064e39285a10b260dac2cd84a70caa1bcc0c9845c86531ce439b86a50d420ca42f385ae8653164c2d2841b094635fa092c11902c6025c2aa8ab1034a154c55a84e90272248426182bb02d223542c9836b0b4a166c1b181250e721cdc34486a10d7e21f41aa8aad07222dbc2f381a78a661c4437941258232058c55c809709d204e449084c3057605944fb852f02d223540b086010b6e0c3c25881d710ce217c189842b0c660ca438286610cc617c42f98ab315322abc092863c834b16941ba861b0c8904e610981630232025c0b281a7034a04e42a98557156a0ae40a9421382c604640b0816506d6166c39e873f18c2054c2c08abc834b058c08c8165012e13a425e84b909822acc55a8aad0572054c0f485d1126a058c55c81a702d223541ba83630bae29ac01382b701321e0c3b087c110ce06943ab81870c0218141038a8883d3058c0b488d502ca27dc025837d155d069e0b1816911aa10c42178ab90ba22ab209cc09702c6059408c89f70a5e05a446a84e902b2211c3fa8589112e1f148c884d502722ae42e985d114d62ab415b86bc8273025c0b18165023227dc297816911aa13a40b085a106e20dac2cd8639043604e432e87110d96075c2dc87050be217cc557863d034e2acc0928a9905661af41be8aac824b058c0b289f7062607a4022812483d30dac1ba81e902fa0df42ee41a782c605a446a816513ee0dac1ba866f0e422a6402281e902d605f45358027056e069a09cc16302ca27dc1b5859b02ce1f5c55e83fd0e21046604b816506d6166c0b381390e2204641fe89208233059404b80ed042615640b1811902a61cf42cd836b02721c4432e870f0c7e13a415d84c30b521adc0b481651182292421881590bb21b0443e88470a5614a451f837d148504e60b48165012e03b44608213149210c410d81630232054c39e81390ab213a40b0815903ae1bbc2968dad066e248415d84c30ff2211c37e887d0d810cde0b48165118224dc6408029004e28f42eb8a12839b073438e433386d6166c2f1863e8427058c0b2811902a61cf409c8169012e03b4460855909d205842d2837502ce1914300830f0e3a075c377889f114622942968dad0fb2084c49085d30ba2137c509421382d2059446081590576130c36088470dfa10a44d38a410422187c5144119827205a40b2809701da23042ac81610b420dc40b181590b4a0dd408c8a490c8a157430c861b0c260c3c5148a410112084c0eb821100da10a46638cd70e7e1c945818cd30d96333c49086b90d762fc208cc165012e03b42748333066e18040b4816501da2304218821b0e8615642748159098604640b2852d061e2932199c09701da05942c983630e721cdc344833312420db42968a4d0dbe084c35286a7148a035451a436d812e13a40b4816501da2304218855910f50cce0b280ed066613a219bc92106670ddc48b421382ca0dac2cd852d0a52293452181938ce6) (ReplayFast.packedGroup 6 0x17ea08cc09502c60594088859306c6340c08c81210e6e049436986d115c904966058ab68243058c0b28111012a340c67981190df233ec2c98363024204e455b8a890d9e049455f41398b26058c1b186d30da22a3c57281258e6a18a431183fa8243058c0b28111012a340c67981190df233ec2c9816906c6049436986d111ba2b94079873502422b42092c16302ca044404a8d0319e6046437c8cfb0b2605a41b18ab711aa1b3c0798abf15621cd4090c6270c420fea08cc16302ca044404a8d030b360dac38780c301c6164c1b18ae3157a1b541828aef0e6e180409082d902c605a408c88e28243059c0b18955055a0aec554837715d903ce0f5816902c60fac09040c3812a058c0b2811102d20dac2d2859b06ea030c3878d0301e619140928ae3157a238c36a8aef0aba186c0f48121152904961ba85a502c6166c1b580c30e1e02540b281111a0603cc3228cf30b260d8c37c8cfb02722adc3678125157d04e62c9816306c61b4c3688ae5024b1cd4309853281e72ae456f86d315d1030e0b1816502220254679836301e604e438980c303d61574569862b06b233dc092864f0dee1834379885910b6179c882875f19d62f9c1dc40c3827203cc0b180c3151a069454840c3827203cc071809502c605941b5859b02ce054c2f181cd03d22b4c574862701861c420f4c1630c360c3c56b41cd8bc61c940b18165022231642d0837102d205640b386f70a760c4c37986490d9607a430d8ab1129223640e68ad483d30c4c29d816902c605640b389511572237c57381cd865a084415d81618a6e0d6a0a9c13901e6058c2c985a506ea0d8c322873915a6193c09286f70de6179c0b0412582c616941ba8645024904e607981630b260dac2d2859b06ea0ccc31f86450bce2b4c08dc153083503ce04a816302ca04442d2837506c60fac079811b0666191467b8aeb0c122a4440d820a82370fac0b481630b4a0dd409c86450aba0224656811b11c601c454a411b86d6166c08d413982c604961b5859b0b022ba2090c089024903ce1f5809502c60594088859306c61bdc37780f319ee1ce432786f30bce07a467540f38dee1bbc1f5809502c6059408885a106e205a439285e319fe1bcc32b864919c61b2c0798cad011215741008cdf053e0a1c55340f382c60594088809501c631640b4812101e6235455c80710aba2a22090c16902c6237456f855d0f5103ce189853b02c605640b3855501e604e421481cd0aba24f40908a92839b0c4c29d816302b2059c4a88ae70243130c3fa9191024104e60b4816311a6157446f40f3862605a40b1815902ce0cb403888e111520aec25b842b03de0d6a071c09502c6059408881690b4a0dd44fb8a03116e038c5028645061e28243698d030dde157430d813881c7058c0b28a0313ee044404a859306c6038c67b80f314121b4c68186ef0e72193c37985e719d607341f581e987ee075e40d8cac839b164c0b181650b4a27f40b0cb6f02a7005421040f382c60594088809519e6038c67b836b0b361c3c38882d5141618fc30286030bce17ec67540e382ca05a40b188b7012a04441b5859b01c62824387833301e618a4313813993e202244fe812580e232b2079c59b06d61c3c2f1871102ca059c061c2ff0ce6030a071c63902c6059450189f70222025467985a106e21bdc36985f31a0627bc37787250bc61bcc2d586570c921b2c67d8a070cc627cc04bc5830bb502560b4816302ca058404b809501f203cc45b80e3140a086c2188125027218040eb8153066207320ebc1390c0204940b28097012a03e40b4816301e622dc0718a0508621d0c0ac836b0b3607a42db84b110ce211c2968529141227fc38787110dbe19ca09cc59306c604e42d481d7042614cc39c421383ae197409c85a9024a059404b809501f205a40b180f3116e038c502843104361d0c0b3892502c205641b5859b02a618fc198870f141214b41838701112e22642de85bb108e269c6a18d7b0972130415b82ad01cd075e09c812502ca025c04a80f902d2058c07988b701c62814218821b0e86059c49281610b420dc41b5859b0e22075c50481530a5a0c1c1988213098616e43658a06827304940b28097012a03e40b4816301e622dc0718a050862086c3a18167124a05841b5859b02721c44504852d060e075c0a986ef066236b42f889fb042612f426089ff06fa27e2109c16302ce059449285a102b21da43fc91e9055a0aec38f89f5140e1a2416141d782ca025c04a80f902c603cc0eb89f30b360dac3888a09060e14b40928169116e038c502843104361d0c0b3892502c2164c0ac85a506ea0d8c39c873703d2193c37987f5107e179c31987650e0617c42f989fb0c7a0fa40f0804502fa026401389ec83af02540b1809701f203cc0b2859b06d61c4450483070a5a04940b488b701c62814218821b0e86059c492859302b20d8c15981d70e721a240f487f70ff21f6419582b513ea0ddc50341e982ca058c0b389250972130c50082b9140d075e04b809501f2058c0b280f30b360dac3888a0901c628140b086ef0bd504e60928165012e025407c816902c603cc45b80e3140a10c410d874302ce24940b081590cba04e4504852d060e1c0444b8847097a12e426189ff1402281c33d82b913e6054c159837a827319740928165012e025407c816902c6))) (q (ReplayFast.packedGroup 6 0x24c04a816302ca0444681859b06d61c3c0138cf30b260d8c39b8735012e05a4329864719c633ec16e86f91211025e2df8027012a058c0b2811119e605a404b8cfb0df2242416e80e0812f0dc41b5837506c616bc2f28ceb09d62cc4238867f0572115a049c09502c605940888d030b360dac387802719e605a4483891d05ba1b4437c8ce3123e33ec3268267048e0ddc34040738126030c039859306c6179c1e68097024a1ce204bc5e7004e05a404a816302ca04441b8836b0b360dd41b187250816189c67f8ce70326066448c8711091a1bcc32a8b3080e7024c061802702ce05a445a816302ca044404a80970b26169467583bb10321d7c0e281eb01e633dc08e8cad00e6278448a814b19bd047639285e3004e025c0b1837102d20d8c04486270832004c15e82a103260334065890281e707340a940c3804e02540b18165022205a41b585a50b360dd4199863f123e191467b85e7023a246a049c6cd00d202d41b5837503c20114013816302ca044404a8cf3012e05a42cd80931182071c06180f30f8e0c4c199863f12161f4c2ff8cf70bce04763c98cea81e705a40b288c10d9a0dac2cd80c30626160448440c382d20594460852f02ce22b42ac81230f4a20dc27b80c301c311bc67140c38162032c4d44093812e156436680b5008a009c04a816302ca04442d0859306e205a41b18167065e024c453852f060a048c3d2893b233620dc0a282e309f213dc0e68231088e33dc199872519fe12ac1508b10812702d404a816302ca04440b48093062233aa049c36b06ea01a40f08027012a058c0b2811106e205a42cd836301260384061852d0a52136c46688c5166211c438840e182d205941b5859b05a60c1c1808ce3119a22f413387108187024c04b832f0ab21b3405a8027012a05941b8816906c6030c27b87eb019a032c41d87ed0462231c45f825b11460a840a286890d52073438d84f28187025c1978027012a058c0b2811119e631642c9816902b216941ba8363088e030c49d80e10c8a33dc46587930c76032c4678769117e1ce425c86a9118d0386013809706661c942d0859302d2059406684ab118d030e013809502c6059408880970b42164c0b48145039a033467b80c3118d024e04b832f0ab21b3405a8045004e02540b18165022216842c9837102d20d8c297830502461e9449d919b106e051417184f7039a03340658231088e33dc199872509560a844814069816a0114013809502c6059408880970b42164c0b4816700d222ac47488f111720f3c1978559012614bc18281230d9a1e9449d8837028a13e427b81cd019a111c67b88ef01870ccc39284aa816b009c04a816302ca0444679816906d616942cd8375190e07940ea80b507d2244c47540b582c605940888095004e0dd41b581e519e6321c0ea816911d223c404986cd11720c1429780970ab20ed405a409382d20dac2cd870f1a061b4c4794027812a058c0b28111004e030c67583cf06d6166c1b183cb078e179c2f2870f1a06167c40f8cf302d205941b58375190e079402581d50126288c3678a2481870f3c0b48165076a018c489402b81521d6a013c16302ca044404a8cf302d2030c04a816302ca044404b8cf30b4a166c0d281e919d60fa42f78045195a009c0068c6a804f17bc65680270776204440c90df21921d7c0e280f3002a004c6738cdf07160e3c01580d5031d009e10885ef0ab216c467d80e10bfe14b4013832f060e1b4c0a286a30e01009e2f78cad02d2058c0b281672012071c1f580f30f92022440d90c90402337c0c68027042e047449640e18ab231641b8816506d60dd41b1872301c21dfc297852909b624ec598814508e20cbc5214211909e2144882875f077203cc0e240e182b205940b384310e461dfc3b2893b107e05140708353065e124c49641e982ca05a41b5837503d20c440f241e982c60594088809519e616c42d98cfb0af2336a0d3c1bb0301069604a816302ca044467985b104b233ea090c6c30bb1046636185da81c712345ee409782320484071809682730f3c40f40e38b360dac2c040c3839607540308c86812f038c04b830502420464061816302ca044404a8cf30b2616941b1813919ee1ce432786f30bce33ac0d281a70be20734656881b002a2dba0e6c3f703f21bc20d3c59302d2058c1b585a506ea2b8c4718a830a5e0794022849300d60fdc2108ad6834b0c140b4816306ea0d8c2f981bf03aa2b8c4718a950a5e124c035820a827304640b181650222025467985e30de61924595409782420464061863902c60594088809519e616841b881390e4a178c0d28abd0de617cc2d586570c9229e43658cfb1576198c04b8a98834b0c3c09cc0e302c62adc297816911aa048408c80c302ca044404a8cf30b2616942cd836319ee1ce409285e70dbe33ac55e83130be217cc557900907d20fdc0228492824b193c1b5859b034d048608c80c3012a058c0b2811106d6166c199863f0dde33dc2f38121157e181409c8a888243058c0b28111012a030c08c833319ee0dac2cd863f0bce038c0b4837506c60c14092852f024223940d2820b00d6124c022804903ca2a120d2c163152e07e40a9c1f5195a004c66f412199d633cc0908cf682730dd41b1820b1036166c1b587110b261694531841a824b33cc67b8ceb02c62b94090c6050c06) (q (ReplayFast.packedGroup 6 0x99e326826704920c5c12541958d86191c2e380130336065435681190c3a0d34111820a8873170420a89cc8103018c21c808105551e16325847108b50d4e2f183528f0714f4262856300fd1da63b483828eff0bd41a0810e8ef319ec2ef476b824e043a25fc4bf07be041c1e64769870a12fc22e47658916261a3aec6f910991d5e0dd87908ea7021408a455b900e20b41894301815a0c0210cc55b0431094605782508c4702b431142d981620b6210dc5e704351d2e16881148e870b1c13a474180f61364168873f826a045239ec1f30af5037e06d80df046d1cd60f987de81b307cc06c444188822c9a291c5850a451c06142848f01621d5447d87010cbd037e12780df017d187e058861e8e4716f433b4721801e38aa38ec6c30425182e305868c8e370a1c518471985b6107a382c3eb094d1b764018807225645ac59686dd17bd1a3686f90c907161a340c645518bce154225ec5e709791c0e1478a308e0345fc07c80dc8dfb16e48f54357891a0d5c2278825105a43243f186dd16591bee349839d0d6e177a37bc285046e1b7411d46f383ea070a36ec24f0466453c0c14357891a0d5c5ef41c38dba093c11c87db0fba432486e81c303191b760c181850342072c3b5818c8dab060c0c281ab0e891b4621e86d086ef13ac1f883768da7177c368c22d0c891b3e0fb85228d83179404b46bf8c8e1fba35ec2730cc51aee32386c30cfd160689587ad0472160436c40c38c8e030a12bc28904ad1ae62f286448d5713bc82f46a98f7a2f2a353c1a10fa91a9682585e720611a8e27683bc8d4304dc15e469d8456028a347c1eb04691a360d08b968d1307cc78b468185121244495467d83f208d2305c6390c1519e63ac913e8cef179c0cc46618cc21f3a30cc49113220a1430c46738a3a009a331c1ad03050cbe14289a8820704dc081425189da09441974661a2ae1d2232fc2850f5518fe0fc81c88a5b0a14296463d85ba1eaa296c2dd0a5918ee27582dd22e50bf642d861085ef0d8c2cd836b05ee0bf2319c4eb111518ae0fa89ea8c53178c1404627850a0a24807460f826e183c3aa462383a225e2310c6f70db1187e27782df0a6f04dc29b87548c37401c2f2901a8c33209441690c90fc6063c4c08b2c8c1f45fc06e460d8bce0f322f6c7cf0bd918267d186471f41180e32386028c0b179c8f546038d861a0a145c273051615e2096c12d055517fe3a48585904e1614416428b8306072c0d0828a8bef07d40e289db031917ce36186aa8be3195c8cc45ed8fc21422281c4f107750f1e17f807f0a060f1a2f5c5e719e9167e147818e8b1304dc8c34585a1ba1f8c28445818dee16022c1c5e70501160612786848aff0b6c14290ce8afb44340c0457b850a20a220bc3f7082d15d68ba90c48abf45d48bc455d850a27522acc13705b61eda2abc1d10389105e0fc879a880f105c203807e8aab0fdc83144c3898608ea2a9c1cb1361154628c83ca8a9f1c4c30744b78eb612da2a4c3f70f0915060e8853b83f22cba29bc7a1020514d616d90c48a5f0d14102452d83ea43ca039c28900e514ae1f9895e8a530fcc88b4527a1be10aa292c58d02ad148e247880c89f3074416d849b0ef244ba27bc96f07f913ce40c8b9089d307540e344e787d62232272c7250de9137e1ef887889b70ff4870832a89ab00ac16d84b8899722040c744c382061e8c3f044c1892a0a2421144bd8a320f3225cc7cf038d12de3e789e089630b7c15e44a7a2ca113a24dc2db038d090e403882d0485126614380e68927123c8d583fc890b437c584447b851224e2169c4ed05a5111614c86b08857123c1c7442983ea2cba20cc48f22ca0caa1ffc4ed162a20b422643fd891e0e321fdc48d071d0fb62c5859509510f8e01c89cb0b4212a21eec56517510f1609380bc87870c740f0431f84ea0c7c05e4397858e132c808439582ca05a40304391822e04021aac31f063a0d541b4831f063a028c030437b81560dde247916686e706c40cf436d8532067a1acc6f90db10d5e8a0844e86ab019c21f806085ff0f7417f43538e4a1baa1a7c34b02ad0ce60b3816501750cde24d807e866715043844331821a1482197c4ed07750cae055868e86530a641244243a186090c1c7432785c24312192c53d0a8a0f2a189c38f0486114a10dc513043610341e6430fa36e0632183c4ed22510c0616d8b17225d0bfe1f1807e85fb147c01342e389b20b5216cc48f076d0b561e783ca85a707dc22842198e7a086215ec0af0f3d027e346809e85770e8c24c42b98bee0f2215bc4c10f0d05162198144856b0afc3a542ad800a271214fc5e305f904862dc8120823316e408c425b8cb2117a0ecc5e303b1091e1d78876845f158c1ca421b8bce0f0a10bc64f232d084e32783c48423196484b4201869e15d20f4c4c9072d0696222822e8327152c19241538cb2092a0a5c54f064d051621a838082730fe40fd892e824b14942c58522824712541c6411d8c9a1a0a088c21d040903ce57f80bc81c312344eb40c38b8e16ba05ac6dd0b5d025e2df83fa812b104c431409386ea0d8c10285c3041501ce38a869480d31934134824a804f059405a8169004e072c0304027816a04e405a881f06d60dd403481e1004e02540b18165022205a42cd80730e1e340c049809701861b4c367890a8187242436a8922812f) (ReplayFast.packedGroup 6 0x2a088c6510c9e20a200ec00b002620ec237801c81270fdc0fc885c8057123c24a8d9e803b002c00b836306e20a8419881cb0b42164c2d28375083a12bc0f381eb0416024c2f182810222002c007801d1a9231c465b8d571a9a0fcc24a80ab086e007c4b8401d9076002c00781cb003a31fc6698d9f038a123c21b87cf003e00aa00ec0a9001e05a40b18167051212543b6813b1356240c0a7874d003a319a088c5a10b2612bc1b18371054205a40b18d47197635d46ae8d6101520a24248814f0221079e1b18371054220ec0058159835a16f40cf413ba1be21ac34986b7071a0e7424441119352071416887cf004e441425d40f18ee21d32077c3cf0c0d03b6066897081332784036d0cb1461002e005806d01da058c0b2810d05a213640e5836b06ea026430340ed80da04ec2c9859b08ca2bec28e40cf850a355a036c13b02c605941b58363004e043c17984650053195c153400b8052002c0b481631aba01b40f5808907d605940b380bd08c210642398d7e80db34b441d910f0f9243240c8828508de3522014c029197e34b40f981cb038a00a465f8d2d03e6002c6ae836302221f2486f90c9146206340d0801902d2058c0b38043073a0e3406780d5127900a61b58375013220ec00583630222164c2d2841d0052072c03684d90c0e0b440758cad05b611bc65b40eb82c60594086406d809e009c41d836b06c6211a027c16302ca043a014c1cb02d2058c0b2802907e634a44f081f30f9e441403688d3117603ac1dd84d901da013a075c36b06ea02661e7881f03c901b64f087cf220a07cc1f9816302ca01bc4f8806d07760f3c025881f193901b626c806d096e011c64e846f04f101b626c816302ca03c4027c10f19cd00a60e5816302ca013c03680eb20121bc41dc85ef05a20c1419681f303de20444098d2921be00a4023875101de079a014c16302ce1c341c58c5b02d2058c0ac8167073a00a42178c6f0132010c3b0817d06b60acc54e40eb80da059c0b1870d03960f3c40f804b192a32744f081f30f92437c864838b0f2a0632036c16302ca28ac03689fc809f072c0b4816302ca059c47c88d91162230c0f98d2901d60f3c40f8c95009e0e041ce838b100e031400140eb82c6059480482d101d6079e0868cde8277164c2d2800b0836206c1ba8363040e072c0b4816506d6079403183cf027635a46c287f9199504ee2c985a5083604ec0e68823197504ee0b181671aba34b465f83f903f6262c54680cb145d002e41d846f08421194339865513c60dc41b18421053a0dac179802709b20dd40f2804503ce0e1c41d816b039605a40b185a502ce361469c8d5119ee1914056849b05b60a143e7890113422a845e091050eb610c400e813702760ef4005884288cb164c1b5859b06c621ca210c83b08de079c2c9837102d2058c2d283630dce01ac08884651a72354421081f3053a0a145b988f700de2a1a232c4651052178c2e085af106a1e72373c4650dcd20a62c9836b0b360d8c17a851b004d1b9e0f388290b82164c0b181650b36043c28d86e70dd120a600a8cca8ce7164c1b5859b06c619ca0f3c5bb03ce1e761b5837503c9079e0f3879d08ca20a441a86e89053164c2cd851b105111960b1816506d60d8c359846483cf1e740f38015196632dc2bf8cac90e70be429080268f3b11bc41d41e7907611bc19885930b4a1804035842103ce1714327879d09461ba62d7859302c605941b5859b06ea079413c86e90a391e762e2918283cf16943008b2703cd0cc62c9816302ca0dac2cd836305ea0cc401347398b26166c28e82f10a35079e1b185930c021ce40fc85a500d610841ba820706e2058c0b382a503ce262c54680cb16e5079e1b88363054a05a40b183f70f3a362c0f38b7890d30fc41fb8cba90cf2f1c0e2467385e619ca42fc36b06ea264a29bc0a70a6d0d4e327835290a306ec021484f83e60632423c46f05e520a601385a10b26058c1b585a506c620a22aec0a90ab920fe69885751b2d20ee1b5837503c120de26c82d1004d20d641a859302c605941b5859b06c609e4373865505ea0cc2373c59302c605942cd851d0a361b9c08642798b42164c0b1836b0b4a0d8c013827905e520d62d0859302c60dac2d2859b06c6195c32c851b004e20a613c82f890471fe46658cb303ea0fc437847f987e6073437881f31a711fde17980268feb1fbc4e483a500fd1fbe23c847d00fd1fb632982488ebb0d0c17c454789de1d7212ec1ab04ba060a1e9c4cf07a5047623f811c86db171c1b644fd8e161c4427e85470f250c6e18d82f88f031ce43c0856d04b50ca632983288fd708ac05243c185c20b7479742e785ce0f02355c7e51ec21aac82b47e58fbe41a42788f628fbf13b42758f6c869b16ac2ef405b80b60d32191c22506451f66248844e8faf283419547d3847a1e4c05c81128f8f0b6c582849a8f8b02bc3ad47c383ea06323e0c2db0f9e1f8424d87ab82ea08e23d4cb1716010a4e149825f04911e9600284b6899706140c0824f0342132a24cc48d09311e7e326824a8f370eac2ee41fd83fa06bc0cf4103814e040a3ccc7991e7e3cd42758f328f332b1427884ef1f891e5e248848f1f811e4e32c845c8f1f3f9424a8fbc8f17194c14c85c70d691e26429885c8f0f16dc31b461d821a0d1c126454d8cb209221a6c54d0265)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x164c0a784af008e029c0248587004e367c6ba848f06721f3c3b2816502d20c446548163011207ac3d38da8804f046c2d08593029e12bc0eb80490b0e029c0b281690622011c0b1802700560ce44b887bd0f9e0fac04481eb002628ec64a87a71a69009e08d85a10b26053c25781d70b0e35842488d6102ca05a41888c9d014e011c19c82410f9e136401382d109d23592024c11b0b42164c0a784af03ae079c02480cf014e011c001882d05e635842488331089d033e09b80a702ca05a41888047092a03f4422860f04fe058c0b488db02ce25341b58375056e079453f404983ce04dc053816502d2075c188811b0b42164c0a784af008e058c6ba8ca901fa0bcc015860f11b6012c0468049159a31fc53f885f08de003c06741e7814e075c2f3811b0b42164c0a784af008e32ec66984950006161c1218cc283af0e5417981d708c2053c08d80470bde079c6ba8d6119ce357424883fe83cf046c01585930b36147401382d10bde011c3ad874d0eaa1f3c86f914703ce113c023816902c625c41f587fb19862c6404441e7889e35fa0ebc11b0b42164c0a784af03ae079c0b48165077e35d46b08ce71aba327424884ed137224640258a58877f17bc08d804700561d3486f8aa2841b011c015884483cf195422b41d78b2608320a7c1d706d60d8c3fb85930b36079c0a785210a3a1954186414f8b76053c2c985a10236144c2558207874e0e041df839a829f075c0a741e783ae079c2f3814f85e6053a0f3c5a5072a223c57941d788de046c00b801106e20dd41b182a5037a16ec1d388770bbe1934045867b0491046e17980d103ce17bc08d8cef040e0a7c0eb843719cd075e023848f12e233dc1f583f903ad081e08d8cef0bde03440238ceb053e33dc1038ce707c7123c5bd4207823603442c9859b0a3a0a7c01382d10bde011c3ca8761002e337a08dc5ef01a2079c02385a10b26166c08d82070a3a009c14f82d107c620fa21bc5c50bd5081e0f380d10ca6081a08dc1e70ca6034410385ef01a2079c2c9859b0a3a0a7c01382d1008e16842c9811b1b0a15d469683e3886e005c254411b8b26169408d881b07c510de329878b0dca472a1f1c02705a2011c276853706e20dac1ba8363199615d4659801707c621a465d848f184103461b5836305e6034219cc0470eb50c3e27583ba83cf0bcc0f3429d8c9e081a106c59b05e614720e2c37106c610dc14e404782ca05a402380d58622002c03040478b42164c1b8816302ca0dac0e2820d0012001463682f30022112c68a84650952003423f887b091e0ce465780d5026e09d4023845519b508360e285a10b260dc40b4816306d60dd41b18167191e001c63182f30022112c00783b316661194254800d08c23254021848f1906068420c832b041a0c3a0e2c37106d60dd41b182f308de1dbc64b8b330f1a0e042e781c5070611842d0837119521b2c30c848919291e361b1837105e60dac1ba876f16660e9c64e839d02ca059c43f80bc8edf1e3423782f30b42164c0028c7710fa21441d3876f18e612a443d848f01aa011a43ec00518ee31c42d0859306e20d8c15084ab18fe1244144804690a30e0423782f3038b16e443e81c48f1b05a40b383b310a11dbe0b38165017a118405d824f08de0bcc000837106c609dc14e800f18ee31c411b87e122ae0cac00b8c72808f05a40b28a37008e240a06ac16902c605940b380d50ede011c3c6487f88c2136a43dc5a10b260e1c24784a910f521f62d2859b0c0a0fa243dc16902c6059446d8047140121de2dd85a106e20dd43658bb70bbd21d60e789ae80a30144455487382d205940b3876d1252013445340fd8eaa1e8407e4847814e210e2ba81f50e9a0b444b94837814e0902414c84310511db60b28167126205a40b3897b009222ba07ec13701fa20dc3b6484382d2058c0b2884313f6012446b484382d2058c0b28051009a22da41dc4f10a6d1c36247824081a30be428f40c782d2058c0b2816701a2031c41d870c819305a40b1816502ce034c0648947107722a40258924906b05a40b180030f2a20640f583bd07d60222417c491048120a60b4816302ca29f44f7804b11a1208e0b48165121a2d5c0248a52903f449c1dc480b82ca059c494804b12f51fe66b0860719cd1e7605580a71a62181c66f442186d60dd421047958eb6438a3b8c0ab014e327c3038c868edb04dc59c476587d625c23b0c1f519ed147e013859302c605942cd810d0a3d1c360b1816701a2031c4a346e98eca1d42373c3b30b9d0e5600583948d3f16942cd83e88ce7178c2e1819885ef058c0b282f7021d181e28a804e8bdf02ac0538cee819f033c69f44bb82c6059c5438983019a24ba078c48f0ab500c6078803088cb32740048d0a823f047c0c844638eb2063221bc23d067110c626c8240884311bc0ef441b918e23bc028890e86b711bc68a433188c2118a196c2d1021901b60369178860b0f3c4ee42f78a2a14640e242f382ca059c23980bc856744bc140c007162d09e61f888f4840f179c27a41e78b72053c3028672838b202c0a7c59305ed04ee2df86ad0c26176200ec16902ca23b402888c28017007441d800b02230a7c23783308017002c00e85c7107605a40b2836b0b4a0dd41b1813b041606b40ac836d02220cc437481e50c8a018c2ed882f0d3e0df422d413b8026) (ReplayFast.packedGroup 6 0x11cc04547698cb205923b2c65502c91d86239838287fb0ff41ce87d6862f105418b47458a8a013a353c5b90d4d1ce6246844e8a5f178c0ec8637044614ba359c2650ca61acc1328a6e8e6709a43cf824905a209dc036471780020a14532470584ca1b5612586b381d60922194c26906511a7e26c852886ab0d5413a469b9c0219ee2d88e048cdf09dc0ac460fa37e183a316c33d068e043230cc39506960432307c13d04de00e2303c407017d17f61f98b688be700042f7c2dd161516962d88e2e8b4317240d68b748b3706d40c04593900a441458645758e66159c2b684588a3f134c36544a381561d32088c3a70b76128c328839b0116044422f40df815245fc89580de8a3b16e42f9451788c20f3c12845018bce03cc1be850d079513e61ae8369040913961f9838a89bf11cc8c585ad0796137c1c142bd826e123c15e44df86fa117422c85ad02810b3e32686830b9e02fc167803a89af29841fc89890715087e10f81bd06be081225fc08d07aa0d9225dc381070610cc0b144ab8396026218fc31f017d10160878405022511ee0938841002a1014087447786d20dbc13a446f8a32154439284de813b0274031446588e62e6a22acbaf01790e5e1cb80bc8103049c04042fb815e00143aa40738c6a1254401886f00e501362f283cb0ca20bec026444d81561c5a17bc5e705ed0bb617686f506920932105c89b043a0d74105443788da0e12218c5b31ec910862d98f82883b16cc738441b8b6a40a2206c3af0705101e16784d7202110161a08156807700ec84343ff89ae0b3c36543dd8d3628521e3c3c71f76075473c43c783a2073c75343bf9f160a3c7a54395862a0cfc01c4375816244ac8a387ad0472114433786d886e302c40578f5486d716a450b43638bca0f84064435b88d6474a19cc47b167d0cde7058e1304aa37da198c5b320910cb62da8f288633058c1c14317880a013a182c1a3000e118a17fc1cf00122cba17bc501079504063e787a302010bce058823885770aec75082db1ce50aee17082dd1cd50ae60e781d11ce10ade164827482cb11cc0b2427f8a2e0e4c3e9886c8223159429e846b0222013c02889ce84fb043c18c82f481bb06448c080dc84cf1f2c5fe84610e0908f66f58e351bfa38e427c8e188437193c2f184e4841b0eac1c042078ad60e0421980c683ef116c1ee845e83cf192c238816483bf3dc42d98f3283af02c405d80bd049e118449541c5816205fe1f9859082cb059422d4169870a0e0c1e78bec82cf45a40c6400b8016099a0b2c00b0ed1058e00587ee829f002c3fa4141801612fa09ec00b0da9046e00583c68223002c20341078016086a07ec00b05fd03ce005847681db002c3a240eb80160c5a06ac00b08190346005862c819b002c2fe40cb80160aea064c00b057100d60058034818f002c13e408f801605fa043c00b028101fe005813c80df002c08340518016023a027c00b00fd00e60058038809b002c32883cd1166117c2078336808f002c0258047019d012e1d183db0701011e3c183cc805713ac4db40278726195c178827715161bd200ed0190b62407a005c16502d2035400580ab003a0bcc3f8835a803b0bcc026400b80161a7c013816302ca0cb40138607008e1d6c3e7802b0096031c247801c809713a46c940498b8e3262005c0870192002c1798cbb1986123c02784d90091002e005802b85e6327c0648c9d091e02ac00ec0470862013a005c0c9010e009c2d0859306d60dd40058607009e12a426c81e50056011c414805100de012c06280ec801716842c985a500161074414801d00de014417984a880a320a402880cd02d2059420d405182d2059c3b6805110e503261c380c7805613640274087804e058c0b2810f010e011c26c802b018e0b441798739009a000c41688190192123c07e40c9808e20d46bf404d815602a46a6404b8eda0134405401d82ca208c00e804d00962882063c0eb004d021e013816302ca0434013804f09b200ac357881b07d6181c074804705a2004c04380c7091e1fcc6cb8d31019215d2063c02b008e25c408880ab018e1e740e28d9703ea12ea015c02b0196034405580f281a3011c00180d081e70bcc6b040d18056032c416816502ce0bcc0798d608197032c005816902ca16942cd83a700c20fa41c040cf8b76460a065c02702ca12040b1810f0b76081a015c02701d2033c065802b0ff1032e01380cf0c0e05940b483110022005402481110236034404682f7004e05a40b1816506d60dd40b3819d0a3e00ac1ad80bb08de073c11e81df11ce032c468402b808e00aa08dc047005631da088c0270c0e05940b48311008e0dc41b5837506c61dc41208b3281a3009c30380150092023408880270c0e011c068802b004e181c0b2816702d20c4421088ab03aa364a088c02704620bda068c04700563532067c0d1004e058c0b281110d6605940b380bd08c200540678d6082230bcc0b28167017a118423f80cf1b36330c08885b506b504466bf816702ca02f423f80bb049e011c1b8836b04ea3534054888b13aa365c14481111b3d03f602388fb1a920c141dd40d185e6164c2cd851b009f013c01340cf808e02ac0fb844c8093011c661802b81560902013c0d1004e046c0a78ce703ae16842c984af008e161c2f78cef041a1d541ce91470fad009e0eb811b0b42)) (q (ReplayFast.packedGroup 6 0x9521abc6dd06ad1de647f88f90c0e3d541b88778817f11fc05f47799e8a23e43bc81a10ff21ef4402915706ae3d8404584610fb11de67a288f90306093c59687db21be0d5c7b083a7011616ec3bc435786ae24265078b08920f0edc507884484ab37ac7998f45034623e47ba89031eaa1fe43dd912b165a09547b985cf073a12641d38f6092073ccc1d88607823a09a423f86068a870d9c6c740eb84ca03aa03fc45715fa2b3c28e856700fd10b60ac842d0b9114862a18520920316ac0b248f991f223fe7b985b11ee123e60f38f6e8dcb1ab4372875c876316d47b94153835a1e42075c54d01d6054a0dbc26b036d0eb61d883ac84f30f3c1ce82788f670e0c1ce81228e8b10cc3a243d386be23e419e87ed0f660f4a47cc35f14de01a41e948f7891a11841db427d84fa04521b4c36106d20bd2478c31505e923be0e7800901622d3a476c1cf118923ae2d98e2a91d307440e78e9891cf13ac2788f5691cb16d47ad48e183f21e52456c8ad05ba0b6c7c348ada0960b847ac466d816219b4338884c8e1f13ac1d383810116127e1e78461077646d406b446d839e125a22fc2df047107de20188ac810f11b424f808708be07dc1cd41058f3a11cc29f856502091a0e2d5868311c219fa190c53f0a8a11620c9c1930e1e0c840c248e391c60b6c170902c91c73d4c16e8f6c91c30c8438748df863a07923cec47308b1115e238864b08ad133e26788d4898b13143ce489d90ee3adc0e78fd090ef075443b4225844a227246dc8db009d23761f2838091b711b44e448d983a2125a46bc3a307051276252849c91ab16ec1d386d287230e4406043ad875a013a34ac1f50d290506567814115f9037614780dc8fdf16ec0cc47eb87be1fba0d2c2e1046a469c08140a5814a1fac0d2836f1385234e3f18b3e82170b84057810a840302c44cd40db8402036a468c65102c9233e2478528919b16ac389d16b0ebe22e21d4c3a90b9d042e277810a8d1f13bc05782e10b32042c413871321ba1a3c31b48cb8b663ada464c24d062a0922463d00b20763ddc3b7909c8a0f427c78a900b01b240ea27dc50709f5036616e80a901b11a561478a3b16361a52318c1d5039e3f72205c3a708160e0a114c89b03ca08a4318440b8bca102c02348c583ea43348a641a9835206ac01c48c39002209c1fe48c18302060c0e5824f0be5037609b81f301b922fe0e58142917b12343fd48bb850a037a27ec28705b61cd2173c4fd06420b9a167c269059d22e68bc8965146122de0558590916b098c47f48b387f2263431f48b187e61092036c28705ba01b23c2c0b10d3f12342ad44c788e605a20adc78506f2120434f40ff83461f0a050c15b02ba03fa02ec05d014112a616e8efc836316b42d481b10d8e1ac422185df08c7131c25440ef83e6118a030c06100c6072c07748af87ee07e48b944cd8fc64442192c325099a22b6208804e91570b843c448a987aa07544d748a787c21aba452c00700123712451c8a3208613c481748a389da13bc81c455983f21562410c3e10aa11ea616d81028da302dc1359087070517662ef86d10bb11b4e36985d8872f0e5c06044fb89f6013a2a4c1fb0a9104fe321813e88f7049c23d810f0ae6033a340c0b10d0111be327846e8c330d8430c476f815a1ea22bdc0a90af51bde055882089ef02ac27b44938156124a183c0af060d0b4e05782d285db195c17642cf88fe0b3a222c5c708891876175861c8a5b02a42964561816208da28ac51509bd0cee2b0833a8a3b191c28e44398bc610e208ec269023907f62de81fc8d3b02a437b435781620d5a261c0ad0985197e054865e8b371b0c323867f0642180a0cac5b9032a067a221c6b10ada1ab201fc443007e1a72264c1f307e62d140c643ed807203b42cd4121870216e43b781210d86163c369402da1be00b41c640db8d6a1ab41f687f30ade1324027402da192476c06d802d031d227e2d88fca91330f54275912890d321a40e781d11cb915ae2b5856d0c6d225e2d98ef2912b07d478e488d9fb63f1c1f88fba910f02b416d8794910b16d46ef449d893a013a441c2851d3d21f620984bc90f7068c0e7880a90ef074473e447788ee363a1e9c3d30d951f1e05887c50f81021e0438aca885b0cfc01a4215815a1f1a0afc215085a057a430c1d50559117e22f850b009d010e1d9844b10c206ec02148738ac612bc2ca8520872f0e5c22d48699caa0754773482f815620ba05ac6df0169217e21e8b268f1318fc0fc87890f9104060a182e1020110d61c28381086a058a428c6ff08960ecc0d3886103760174021c0b7008520fe41e800507aa0234407877300a9133e267840c906b110c1c0482b854200e411481189053143c4424823800a1d6a40dc12700c1202e3e190cb22991fe6143818e8fef16ec1d385d9099e022a383c70707d1100624a828f0271032e204840102c612ec06583848feb045c443471f8a961c3a19dc33b0e3d1fce2c7859d09511fc61e7882a8fdf0f6c02745018bce2ff43a387cb086a14023ebc6c30b5204843e9c5df045a06f23cfc3f908310dde05583768177049c05d436b86de28542d4836b045a177a22fc45f08ba127e24f879d88da013a3c6c38308760fa23c0c29907251bae3c086ea8d0716ac341478386be0d9c12f82f48ee32c1c400476f8706048421e80f28edb) (q (ReplayFast.packedGroup 6 0x3e2c7b58f7d09d60fc40fa83bd10ce244c40841678b6e16ec1b881671f1a3de43b882c882cf16ac1f881f502ce12347bf86b110ba09dc143885b1eae1d7c1d8824c86e316dc2dd8f6d0fca3d9c38a89030b763db42db8f6703ea1f4447185ab0635077e073817f0b7216f40ef8f4f00463d220efc0e702fe16e42db85bb06e2077c7c58f6b07e2039c2da87fb1f1d077e073817f0b7216dc1f1837108b6077c07385b302ce12347bb416783ea0fc40b3445b81ce05fc2dd80231ec90dc61b88f3c87c724040bf42c98b6a3e22161cf3f1e7a3cd479884251e71059e8638167100205bc31542af83ea15ea063c647018d0a061f987fa84af1b2c16182c90491031e36180c682ff205c12b8281055e116c00780e70156004c218848f07c637d40bf8dd087c702ac07380070e1a13ac36e42578502095c15780e708ba116c00b800f053e1b7c05880070b663d941f18f808ff711fc2e78385073a0f3c47a46df8b6637ba2c8c4d92315117612b8281055e116c20f8017088e33d409d842088b70a043c988d104ad0a0612b82af01ce0a04797845b1e7e234422e8f34893300446f2445d88ba005c798445d891e0714488445b81ce0abc12b82811e5e02a44688f35102e3cc4247829f1e72109e1f882b3894e11841c4428185023cfc4688f35002e02ac798848f0b22004c1f98ed08503234479a80170dbe3cc212bc2af01ce1264213803704ae3cf47ae8f930502111c0928017095a3dac24787fa85033d740548f931efa243416e82b303ce3e3a12bc499084e039c157845b088e049412b8817095a117401b800f050212343fd890b11fd1fee16e84eb17f11176055800f11cd095e2238f2f1e7e0f043cc825688b7205c24c84270ff60abc007845b11ca079c0078761073a23e2140c45d1bd202a414048f98b6a3da46f88495015223e2472cf7f1bda0a2405480070c79116e7ab88e50c9611c422d47fb81ce0abc7978f3f07822cfc3ed90df002e3cc424a87fb122124360078df291cf111c7af8de711ce3d4c003848d0481242e2e78259073a0f3c48584eb0776204440a90df2256451c3d6890d05ba02c450886db0d22169a486cb091ea5242e7b68f5f1bea123405888f9800e2112213c499102e109c485890d055e245c00780ab11f1245e07382af1e623cfc458891180263b423bcc84b0925109e40b84991216244421387789223205c24c8f35084f11cc213490b8932242a486cf8f0b6a3cf2485c64d06351cde24885a68933039c39b881709320dc42108a7708fe077c0118f65091a0e2247cc5b51ed237c42468007120d21ce0028e66902f005c157473781ce1d947be80231eed1c7e275895e8dbf193c14c8911049a3ce400982d1091e22cc7684685815618ca33fc481231111764718b3e88b71174439845a8cdb0a244ea466b81520a2431e44e7902e0ef21e9cbcf06b10abe1578736842f432486f87250bc6063c0c6827703d6085c273863681e7191c2d78a1d0e4e1b7c079867e863711fc08e826900d20f4c18d86848bf711fc1348af88a431944239918b08b60e5c250852084b7096c3fd449f8896127c37f441f8b663d62157c2af11f22464073841f084217ec2cdc25908fe166c38f86ba855f23e448c80e7083e17ec22387991e5e02c42fd8f3f0782242c79d866d04722c8c3ee866b055d242e7978647149e24322fdc29f0bf6108414f85fb016a16cc7b28f591f02214c48545fb9e723cdc0fa8b6b0bf63b441f8891692330b3c21087f6922f005479848f9883e23e44688792816b00441d380b4922b02ac2518429122743240b787c2921f0b444b5490d81620f041dd8815228e2bfc2c044f3800613ca485c7c9016245340bb874c90a707d41f8860a8fe70fc40fa914d0f92182e429860a883f107c39bc5331e59107e20f84998fe63cf220fc737083e242c486842101ce298c24c877189d6173c23f839d070a0f3c2d98f650ee22c2224ccf6d09321b9c6fa44999ebe068c24c839d0b9d243620f82cf08411f6623080ab0fb1242e20f842103ce1e4a481c5b51ed123fe2da8f908dbb16cc7c3441f8e6e23e479f80e70fee0b3c79784eb07821b7420f8f308fef1f5c79d42cd9062452c3fb82cc884b0fc421248f99e6e23e42d88f3a91f3079c79a48d787661d823ebc5b11e6d1cde39b87d70fe716cc7c247d78e6e039c3eb84210fe629dc37385b31bde3e047b281a307e207d424681668fe70e9c2e784218b6a10823ebc7650f2716cc7bb47798b6a3dea047c8d7011d1cde79e837101cd05c60b889d48d2b1c5434a46dd9e5e01b400a8ed0884f1e4c43984268d6307d41f889748a6716cc7a444639eee11162d88f7a87630b440e4425b89b2120412d437180463cda0efc0231f01037e23080df1005039e07388fe817f09cc2e79087017d039e07386bd03bd0b1616e82b282771b0c32385c70532111422187f308c604ec36940c78b8e1ac422187f308c6031a020c2730b9e010405f425584a647f2073c25501ce23fc15fc27308fe180a073cf3307621b9c7a28f331bd6068c12a89031eaa0a1407383b1016b16e432386c30a661f5c2ef835f057e0b1422186ad02761afc05a873681cf3d1447c839d074e3d8424780e684ab095436e88f91e8a3dd43bc8f5506e20d5c0088f608ef31b743ab82548dbb3ccc12a844b08fe0ec212acf750ef2) (ReplayFast.packedGroup 6 0x1c0c29d817f19e907060e781c108523bfa1c7c65705e20e3c2b886f483831d6c0f983250f9e04d43a581c0871f0e4c17889c702290c960f9877a86071d6c38040fd888e0c0c17b8447004202bc2f3832501f90e2e37e8e8481fb111c18182c301fa005473c8005001a37ea07ec02105861f143b787cf0a6a03f21bdc3d11dcd0c0e1818021015a179c192c285091e13342ad430380420b0c18182c30bce241442e838e86070c0c05682c309fa03f2181cee108163ba207ec0fd0c9e0c0c2058fe486073f0414f8fbc81fb179c186838e80430b0c2f3842f01fa3eac010824387c22ff41e583eb09b20dea010c2c301fa3eac21780210586090c73b43018b623ec2121c2c3048600346fc42438586179c05780050006090c37e8fb281fb00842f38325058603f40108e7d0cae179c0068dff000a211c8af8fd281fb0084217830101fa179c1f08bfd07960fac23c84d906fe0e741c58803228e0c0a180c42f06020082189d157100a123418943018cae0b0c2f3800d0602457c224824322d621e400288091d0121e6701880983ea28ea224c4f50892120e0028e848603179c1618657015e0c02224c4f51c0d0c0600187c504861ce401485e7060110be01082c3085e00547d3442f80420b0c21780151f7110be01080af0cae0b0c2f3801510f23ef41928e79001a37ec00287c50f7a0e860fa890f0f290e3e37e8fc086031bf47f240dd8cae1c02010c8c7058600847d58ee50cae00a42248fd28043231c16185e700423b7c37e8fb3091a0372010c0af0586179c32b802109ea457c7768ee90dd61ce2010c6570d9a008401485e70586195c67a84f51fca2334180402183e602bc1fc8739100a19943ad83fb071e0e2c03c807b0906008421783a1101247a419d86110e26216a472c6570f8a1c02463c2c30bce011c7d388b9859e220e7df887b8b623eea43cc5e7081616dc67a8fa68fa316ec2f547018f7a1f3c45c42f781fa11e420640fd8bce0bdc1e483cd0a1a03f217bc41103ee03f417b462b8bce0142224c1f30e720fe43328bd2872302bc230844907210b0e16186238bce10d2173c5b321390b0e2f3862b05860b9c37e87651d7a3a5c3e88eb685cf18ac1618107059e16d475d42c3858618ac17385e70dfa1c0474f8ec51106188a380c2430fc62c0426242e78cae18ac17382c30bce1bf48af800d0e02001c47b4701815e000c3e282430e723b2a315c7010c56041c32b85e722be002443c80a70eb521e639c88678b664262380c2c310ce00242f380af0006090c37e80090e020cc2433c2c300121f143e781cf229a195c2f38009015e000c121915f09ea16cc85747398f9e1ef40fa890f21891bae402915705d90f8e81e8b0307c50de62d990b2860320b440380af05db242439c42e78bce0b9c1bc86fd05da395c73182870c463972176c5e705ce0de437e800906021d9417643018bce0b9c1bc80090dfa2394581846d0ede0c04794446d8b663bf21bcc2e708da18ac1bc80ad0eca3a5a1bcc5e70dfa07cc18288670dd6195437f83790895219e75e84fd1d2d18ae00485e70dfa061c07485b30eca231a236c5e70dfa0b9c236862a8dd7371427e8dce8c5702bc26284fd0adb16cc76244c58b663a62236c1f3015e0bfa1bcc3db0a8a1312173c5e70cae1bac236856d22be13d4173862b1cb50b9e32b85e70a260de4173462b9bb221ec78b456d8dd611b432b86ff089615141ed88690ada131472d456d8bce457c00480a70eb61f3c8a681651e2d11b63758657058615b40f9846d0c56068c42787b921ba155c0b28eb68c57195c2f384f522be373c2008dca88db195c23681650b6a0b3c71f446d834611b22c3c3f9131a45322b6c6eb014e195c31580090dfe112c2a283db1196131628983790b0e13142b688788dd7195c2f388f50dd6001c0d187c50f6a1ef43e7818f04ee24044338903039e05ec12789e7038d240e8af8e5e920302bc00381a301dd1bae47b87c50dd61f3c6df81cf22be45346ee48f780120b3c2da8dcc91eb0b0c47a88f711ff002447cc5b31cb923de2f386fd0f8a1f3c47a80af11ee073c8a685b300523c7247bce6311ee112a47ac6eb11cf05cc0bb84968dd702bc31542ed9df61dbc78d42e785ce0bb437548e58f8a1f3c472876f02de3bfa472cf030a6a3c9a121c48d048520de246883691b316cc6e445c58b8a1812433c7c50f7a1f0a161c2c310bb179c023c08b0196011a40bc1f30aad10d61f08bfd0796143421a47e5a04a074425b47d1850e188a25bc4b71ded0b0e16185e7033214062da85b320d90b0e28082c30dbb002436e42c3858616dc2e04771839e12da36ec5b31d4d0b0e0b782c28d6316d4717416f8f8a1ef43e787c302de4532354c1f305fd18ae25b816f01dd14062da85b30a0241b2028c74707c22ff402883ca864b1d1c3e58bfd028a0c922e0c5b320d5160e2d9902488b716cc78542c3858616ec22d445d8b663c5222dc10708af16cc83041418282115a161c2c30b06179c2f581990afe0f8e2da903e8763068c15886a886e316cc81d42c9a076386c0d188d88587179c0cc85830586102c2da90a08587179c0cc81df8b6a419206ec0a701b905fe0bf85c50b7e3d9a0bfcf8b0b823daa0b3c17f0b7616dc2dc85bd01ce0f8c0ef82c302ce3d3c7a58f431e8e10947a841678b6e16ec2dc81671f26)))) (q (q (ReplayFast.packedGroup 6 0x8406e8167011e09fc224408f80420ec4010808f089104e62dc8324811f023c01080dd02ce0e4c13b813914621ee486e881720fd04e601080dd02ce0e4c17880290d9a09dc09c8069086504e61fc81fb227e04e43de87b9091a199486e8855102e23f403c877d0c221d3c09ac8a10675023e01083b1004203740b3808f205e415c1c989e504ee41fc840913f2196205a047c021011e0e2c8198b0302690e2e32b82a70715023e01080dd02ce02ac26690210c02004404744cd872609dc33c446b87e21a8a217c3f112bd044670b80fb204503561fb83b8811f035470c40878b76195408883a7011e11c423582cd010e10f457941718e9a432414381710ff10f360f98716860702b42174199815a0f3206ec7650606117406e819906cb05dc0bc821483330c0c06e800703323754303888483330c0c0108364823b195c08e85fb0b9e17340cc43658dfe112c1e7846104a20ecc2e78364898b441439c44c18b6638ea217c13709810c96361851d0f5e1ab2181c8e701b9085e2da8e388427195c8af41d9a2321c0207dc6ff0a2e112a07ccaf30a2e022a07bd02b0046409207ac5b120e5037606e845d01f20374181802103b20fcc0f980fb226e01ec07a80f722e503ee3e4881101f645e207cc303004203740ec83f303e6257c19280f90f290766109902f015a1d343b790850c9e16e42da9083085e42040ec86a7042d12de2dc87d4842716d4167908281bb0c0c06e8021015e0ec40018819105a084c35183f10b6a16cc4068f1f1e3a120438e4213876213b441b85b31e4103760108303081203720ecc39d173221141f5848103b2174410944498b6640c2219c5b5212110be2dc875b10b21d341fc81fb0cf225c43468277090218e42a786b488470bb481b4409815e13b4295430787f207ec305430386060c1c22e4303860e0c0c204441d8b66100a204c1f3110e0dc2181c0a70605100e2da909a81f703ec1de43038cae0c0a183c30700420ec40bf845a880316cc2da8f1e860f10040bf802101bb02bc3e287cf01ba205c39e903085a70b4c2308385079e0c1a200c8e5015e1f941e6c2db0abd0ec62d98f1081ff16cc6ed80ff1e390e2e2d9908886cb16d478942f78b6a3c320bfc2d308c2022a09ac5b5206903561d890328043041c01082f701a903f61d7874681ab18ac010c0fd01aa39f41b28dff000a05fc01081351e6a21f41578fd2826b035407e85e702fe39f41b28dff000a04d40104365801a05fa09ac76f0269008606a80fd1f5600841c78f3482ff05fc07e80d505fb2c0c161cfd5039f16c47e8417f81aa03f47e9817f1dca179c37e84011fad05fe06a80fd1dca39f47dc817f01aa03f40f980111bfe001404688871e6a15441e783651fa105fe06a80fd1f5610bc0e08f34826b1bf47eb40d5826a12f42a8840301a904d608382c301fa1e4a06ac62b01fa04d425e85510a32035422e80fd026a146425e855101aa232c07e813502fe0024054877082ff146425e855101aa07042f38efb1d2e1bf40e7904101330a3c04c4135820e03f416181350bce39bc76a81cf0dfa3df41438098826b179c0838e6f1daa3d5c0e781f30cae0c3427a8cf522be3d8c7be8f7911da161c1fc8691119a0bf207ec6230bce05fc204838b01fa12f443e8519071e0fac05583cd091e0a142ad84230fc604d43a5823a879b39dc7d781f5096d03f61c5817f01fa399c20e8005079a379220ec0fd02fe02ac20485e70006156c2468432871710240bf80fd0bce107472a8e6703e612f40e083eb1cee038c1c5441d881205fc20e84bd03820fac26284491dbd131620e84bd07d60704204817f03e612dc07184c503aa0a1404c44c58bce1bf47ef44b79f5a1e9c29387c8883b05fc07e84b7083a00146f287d70dce3cea25bc0fd02fe02c479782cf0fed107607e817f1da207cc20e4449891e0a1421580df81be1062219c6fd1e7910c60f98448883b1d6c3e787a71e6d10260bf80fd08120054798887d071e3ef47d381f5096d10260bf841d097a154421980ab086239e42058409099e1faa218c17f0862179c7708ee70b621fbc775443182fe107421884bd03e6032c25bc3c709330a1451744318aa20f3c0e08edf1f4e3eb40ea89af002237e220ec17f01fa3b447988e670fa23cbc058841d08163ce433c82870b8a3cf220ec005093105fe20e817f0853154425e840388221fac20181630819107607e8429083a02ac21843cd8bce112c37f854508f207dc3f5850d079910c62f386fd0012000c2d9855b091a3e12214c17f002a03f4218438f8a3212f4178875283db0fe40f6870082ff02ac0bf838f085212f40e083eb098a179c37e88f903e6038c2b64449850a123c4974429871e03f472981f3060a3704225847f08410e3e0bf838f097a0fac004875b12e21f3c24681cf0ee245342d98f1d1e422c0c237438f81fa00240e787710eb61f3c8a68ed9160616d476d41c18a3212f42f3838e82ff03f40bf80b1038210a400480070892004446c444982fe02c407e81c10dba10a6214873d11f110a62a883cf097a14642148409080a045c0e78b4688531dc422d41c18bce011c73686a91da505fe2f3817f097a14641f5838f0852102c00888a50156070472b8e9b11d214ea214ce95078e02ac00484b682ff179c02380fd0bce39b47698f53001202ac25190c9039e) (q (ReplayFast.packedGroup 6 0x4400b833b1c290bfe17f833b800e066419bc08b08c22bcc1e780b100060edc40c848107720fac06742ff8332004400b8231074e022c2e78461066e1a020b8c0b102e1062e0f5818a855f0fdc4c341bf83f20bfa0b8c17302e10666054876d037e00446ff81991cfa001419d8285055e18f47e98fd9002a0a7c77285cd1fad0cee3b681bf002e3e6a0ccc0a90eda06fc00b8f9b03320a1400a8ee501b21cd47ec82d110822bcc19d808a87630f940b141bf8022005c1d881bf002e1db4259c5b320150ec63b68e0f0762036400a8dd8879b363c1b78aaa874312cc1fb81f90e8218fa0ccc3b50eda059c00b83a11f3606643b68015079a3b920ccc76d03322c921d8ce0f010e39021d0c3b502ce005c1d0800702dd0e86008876d1c1e021c72083a1220a0ec22e6c7590e35130613984c08b3f0b742bd455d850a15722c3c5b3200915ee14284ce81ab035488284c88ae3424c482909088bf02b422f456d83a2050a2afc5b31fe5157605484cb039628ba2adc1b303010ce638a83388a9f3e042d88f888a97424c2d8908c8a6b16c47c7452f85c23f3a293c0ad0a4d147e28f85da8a4f0b6c470451d8152146616e88e08a2f3bc40438ee287470e8c46e44fd8e221bba279c1f30385133e4d481cb099512ae2558007001236fa255cdd3000a39520bcc2870956132a0b9c001050e05cc0bc88810ff1133674380051c1113263de87cf0bed13162f484f489830c8c0604399873206840c1824f0ab90c8e0c18323030911962328166856b03647f642a5856a0a92038c0a71cd5015641e83d50f4e01c402a446d8fc21f3c16e893288d71b2c2ec444985ba1d6c3e787e1126510de2d686e48867193439941618e4a0582095c59502550c6e08e831a86af02c41ab4423867e0bd220dc59d099d06c614a81b0883302ac386440386be186205ac01701690b362dd82cc87c70f6c1c241938a96064a020c041166d0e3e1ef843683830e3c0e042938ca60a4a043c16b010d05862df852e82bb05740b043b1815a1f021d0ca710a050aa61fb8788825704ac154438985c220ea1b8cfe500463f6a1a9c29f1f650cc66ff80051cf90c161c48461083109fe136803a831f12442cf91b7101905de05586ce81bb0fc43fd4087810e119406e4087810e05dc0c781bf04fd05ee00381a3016205ea13fc00d09820a14119817302f22242119c48f042f02c4483418f801a063c0dfc1a3000e0e620c7c01511d505ee182875b0f6a1ef43e787e1031e05ec0ba8233038d05de0bb8371023a10720bbc08701ba003401081bf000e05dc13f8e19042e388c0118e1c842f16e414f8e1f1c3a07443f94177800e00341c98029023a09dc2da8177118a392a0dfc08701ba00340df85b50b66085c196c0ab091e241a10bc0ab042d06fe1c98029023a09dc2da832d034606fa196c9151c950c962d9908a842f38740d1875b0f7a1f0c8228015160640a20dfc18f2192128a0bdc17b037e0bca0bfc5110292043a06ec17f01ba00840b380870eca001c00a8325042e003470d85b51c7e15fc5818e3c842f195c014800d1c66085c71e4325801a38a20bfc7650042059c053817e842f0fc439c8217100a1fc210bc4c5172105fe06e802102ce021c006817f0eb61ef43e7821702220f8a0bfc0dd02fd085e3e185350346386a0bfc02910ce195c421416f815a04463ad87c081bb044406e802106ca059a088c0dd00421f1c0b340f78fc2158206ec4470042059c04380f702de001c06e8015059204420b7c0f70042059c057817f000620640b784ed08d620dc10b829f0661085e2d9904482df02bc001882d100e05bc819829f084505fe010808702ce03dc10b83250b6e29dc0bf841a864b05bc00a902684ff005470b4217802a408207bc02102ce021c07b827f059e085c164c48f09c1085e003800d042d09fe003802102ce021c13f8015000e0b3c07d86b084ff00540068e2681ef00840b380290cae02bc3e285b30f7a0e84167832481bb003470c4087804203740b3808701ee09fc1648007065a0cbe2d98dda865b000437f844b07ca058c288884105a205dc19742c984fe23fc07b427f91ce03de04380a901ed03fe78c85b11e2903de07f80f7010e00841d8874d0b6616d413f85b9053e214c78e427f8eb61ef40b882c91e521bfc58183cf09e63c9a07fc087015203dc13f845b00221d6c3de82c9053e03fa164cde103461f0c7938b03065909fe0b8808683f7049c1d582aa82db305c4cf884081ef07cc2bd808783f611b401080dd02ce021c0fd8007089205b40f980210716004437f844b079e0f9423f81630a22210416882e917b226b41f9867506a603da0b6c8a503e6002437f8011079e3a5426483f302da1bc20fdc087004203740b382c9072609dc178802903f6002472f81f504fd0b2601080dd02ce0b24043433b87ca14440b142c9872609dc0f9827f82ee28ba0fdcac3137e03be28889c6811f16cc13f4087810e07ec2d98b0304fd021e0fd808f0042021c1c386690b661fec13f408783f611b404781fb004203bc2c1808700220b22077c33b002203bc0d1838b8b663872077c0ab01dd0cee8128b6b204d09fe2da904683f707ec200802101ba27040b341fb8cae0374153802102ce09fc17881fb0b6601a420141fb872609dc178806903f616cc192c5b5215907ee0558678811f) (ReplayFast.packedGroup 6 0x2ca0cec48f015613ac3bc802a81df123c05584a3000600b441682770b4e0e4c7f340df891e037c0028e81024e004c77483f3116e3f9c1c98ac301de067206fc48f0156000c41685a71fce1e041b840db80e63f4c7d780fd1f92037c06d416d81f63ce206fc00d1dd20fcc00784311f3d036e0398fd301fa3f2406d8f3905b613b424787ff137a0ddc7cf40db80e6380c7e980b101fa3f2424780db1f3e0a1401687db104a128c11d8237000a0b44127816d1d01036e7e9848f1c060e1c1bb8201116e13647f380131dd2037c7f285c70c9e3f6c41f8e81024e1014087858d01b609dc14a901103ad037e247828901be18d21bbc3f300263ba208dc1e7234901ce039827902350d5640388191619046e08d807307e21fec161433b85c2139a0f8c4831c0d046e03983f103e101ce07e807302363f2c07e91a082370b3c7d4407380e609e408d43299fba008c7f4427988e60e1413c8382823701cc07e811b1f3214b42bf84651f9d0c167e7806d1f99046e08d800f015208c46fe80131dc607e42ac811f02ce39ec0c8c1e708e6305c1e282c706a9046e1fc811a823f0014374407381fa01cc08f8fc51f360fc40fa8285032225a43de839d220a21241dc411f816201cc08f82b3891e109a08fc0fd1f323f1c0fa8285091e047c2d8839d0b9e3f2a0f6c81f10962e62079c3f103d901ce03982c300e603f407980fd1f8e0e1c44681f081e7227c2fe801307a101ce07e807301ba3f12039c07301fa0e1c0798fc7111a1fea0f8c48f060907b624682b281e7003c32491cb0b52037405886491bfa07b473d833b06521b0c090839d075603cc24089d7071a0f9c1be8803009e180c89581f108850cee7e6848d06520cec459811a86773f3407083e707ca013c16882db02ce144442041ed8162075441187cf14c2046e0098ee280e703f42f48073058601cc86c811b06ee3f1a08dc377113d01ce061811b03da3f147eb83f100e507b608d81ed01ba3f320f6c2dd0971046e06e8fce81fb03f408d81ed1f5e3f6c2e88723001e3f9c16e80a91c060c6c33a8e8086372f5427441ed823607b418d8485067507de0fb860c8677003c70087231fc202a433a8e7f000a0cea242c31b0cea046c0f6831b03ce02a4391800f09be12ac2e7859b073a17dc16e854709d200143e484851c0d17de70483071fd9151e16e917509d112ae6ff8bd50955137e3918e7d1d0e0b742cd8e850973123419c44ab9cfa3f6421ac2dd09d10c6e0f6811b086e0c6c7e88435038239fa21ac0b1001e3804002833b1fc2179c37e84871fbd0cee28c80131dcd0c6e21b81ed0236003c19d85e70dfa10d42d88e831faa381418d8fe8890f1234483433b801e0cec2d88747073a1f2c23084db1fa90cee2d88e831fd63f5470281d505ba02c419d44378ec2091c1d584fb09bd0cee41184b8865316741d786c90da507b608d80fd1f5a07b473b83e104b20c020f6c1d50602173c1ce84d700263b7a08dc0fd023607b47cf8faf0042096423f81e70b360f842258fd31fca3a04701831b81620c1e2468223800a241a0f6c11b03da096423f85cf03ce0f84225839d1f3639d46fb800509ed07b608d80fd004207b47da8fe1004209642cd83e11fda3a1c14381d5118907b608d80fd0a5a07d40108fad04b2166c2e781e707c23ecc1ce8fab1cee2c244c487a6823717dc17f802101fa042c08d81ed090d08862d88e7e83db03f4296810a823700842968fea82173ec42d88fac81fb03f4329811b0636042c00985c70532472c12688c902ca179c168843705f21d7419f878b06da12042eb838308c207b479c8fd31fc63f9c7ed80af0a8d07b6459837a821703f4329811b063617dc07e811b0ca60c6c0b282c3021607063a387cb073a21fa0d7c4ef015e455c2478452823703f414986530382145445a811b0026003c14c83290d46093438581e305a20bac01c81af06da0884111873b073a07b47f18fe71fb63a047748e030df2075404688f283db07b418385b11dce123c45943079dd63a0c31884d683db3f4443b84d71dc9046e0e080fd0a2a02042cd85f702170b0c329810b001a07b42d88f9d1cfe046c700419183ea06420f6cfa11d06381408dc0ab0bf5042e161837b0b72042c3298f9d091e07b2085c5b103f23e8474183070f921e9a07ec76901fa0b3c08d80130b7a17ac34a85f7082212342558ed11dde0cec08546959fa63cd47eb8ee50d4e3f6208dc0fd059e17dc16787690236008417f46798b623e7208dc11b082112ae24683f903f21f9c86c411ba1b21a5433c40fd8ed2070404082cf01fa004c007811b0bee104425586b121b112ae24684ab0156241a208c6e51fbd046e7e98fd90dba3f5a07ec2cf038217dc16780fd21b21a5417f40fd8de23f7a040c3e10f7e03f43a386a301020eac208811a8de30b3c372c5b11fd11b763588ee48cf33cb47cd86791f45104620888288d2b125434a46cf9cfe1b362d88e828d630fe40fc86a9892a1f9a353c3f911550fee1fc83fa8d470f840938311106a0aaa346c3f911f919e62468715021519d623f87ca8c3313bc41b460b9fda0b8479e460787f22e622fdc005108517de7ed85d18b623f8a2e6c3e122450cee77787151dd90bfe50f8f9c825b0f9c096419986760bfc0cc85cd000e0cda2e6c08700223944058870e867706640b882ff85fe))) (q (ReplayFast.packedGroup 6 0x1a7c2e390ae82bf08ac40d407b880202a42da804d00f6036c192413587e61c7a03dc07b0a2a100420e804d00f6040c05881350b6a1d6c3e785b3216a17dc3518ec2826b02c400180fd0bce15443c283cf10ea16d42a883e11d9211bc76641038b6a069203dc16f00f6001c1c5407b82de107c0b7804d043201ec09a8ef90206079c77d4103815e040c3e28eff0f9e19cc782856d1df904d60b7807b0432079c77d80af000620b43918f0505c21d242d484610f96395a03dc21903ce013410c816f00f604d40578281205d04d63ad87cf026a228c2959039028607440df41358ce604d48198409207904d63ad87cf03f2155c0df407b814e08640b7804d02be1d6c3e787230b66074c03d85e52092014409a82e10b523a6209ad043060e3a8203dc13500f6414430c904e83a70ed406186c10d4a19f48224135826a40f20afc75b0f9e057c53081431c3e19cc71241bfa062102481d415f83a2387209ac75b0f9e0ed40fc867d037e155c35281d280f702bc3a691370006201c3e288590f9e0fe40fc86070cfa298434683fb0aae184403d813502bd08660b7808e83a7014474b416f83a605bc00386de83a70d940b741918cea37220b7c1d302de0642050c4ef046a166405086db03de08620e9c1d302de059a0e9c43703a504262e181088573170c2f2899684db0b8c20c41d3815209b436f842108fe0e143e583cf03a509b6054804d0572173c23f87cb070a0f7c22a803b06ce09b409980c0857310743ad87e105b60bcc127813705b21fd423a41d385721d444d790dd038e1c8c15d41a58b6639120c8c5b31dad040e276842e809b003c1bf80171dc20bdc7e18fa71bf60b7402680a9034a001473c812703221a8c13f8fb91f6e11dc0818aab0f9e224a0d2c37f002e3e9c054804d05ee3f0c16e8755169e44ac0e58239049e069409383cc834b0b7405483c7169d054627489b510c101361bf82f7002e3f0c7d382dd1bf63b847988037026e01340028e79034a3ee40f381311f7e1c247dd86f923662af426c81510f39069609b82dd1a1213bc25881a50f52130c58e81ef0a721e843d187dd0f9a22247dd845f09361b6c0e98218809b3e9c0568fc305ba14641c4866b0c3e14dc2788fb71f823ee426c804c8683043c1a084e688d30f143a18c1687b31794028437f802e0dfc2c1427f88fe173c60b827f07890dfe00b837f08b505d63e787e1047205d40e3437f86fe005c0f3850086ff02a41bf43d181ae268c1dd437f801e005c1e882f70dba137c2d990610b6616d4475800709d61d6c001895f11f61f3c416881907de035c1dd84b50a6211a4419881d0bee0f62081c4eb0f4644148ab81030776035c0b383cf08c2305c1e2837f058e00ea36ed05f1c4e001c364c2dd0c071d6c5a787e10f550f461e886750c051a9e0f08aaa8a8711dc55583c383c20f0c2a1447786de11da0a5c14b0225180e054800f09be005c16e85a90d4e371c16285191d563aa4360866b1d59137e00b82f709bd0e461c8859885ef180c17b80171f4d180e17b80170b050bde00b82f70c061b243398ee11f7a1b4e7db8b6b1f751b2630180171105180e00b845b002e180c1e881e708ad180e00783d105ee005c36486d302ce19cc36e80071c5638b412c81d10c051b76058875b0ea21f3c245881307421702369c64905b613b445782a70b811b260588e27000e19cc315d05b0a824162301c3cf03990f4600b850085ef005c1e882f71dc10f4600b86030c5602a473c800f1bf61b241e88f308d9339e416d831b1f750f462a883d10d91134660b84d1017500c604680308c07005c30146c9879e26ba0b6c7510916222c1fb84d902d91b1670080051cfd0ce619c8dfc85ef1c8c17b45558aaa3c222d4c0090b5118a62e186288d63091c46d46a78012001c6e346958b8617c2328c0231fad0de62da83788c1b3f147eb80231fa1180e39185008a1b04a408941f78a1a07da19ac48d06690b26164909c8bef0b743d845d18b6a16cc85a45a9a2ea1ec22c8c4eb105d15663cb88b68a8f01cc7dc451f85ba0c6a278c0731f79139e17a83150a85137e2d9907085930fc416444b98b66427a255c2e10635121624a86fb0245120e28f85dc875f167436283af0da5119677680231dcd110e27782e10ded10c67e080231f7510162f3865723950f462a883e1078d0dde1f08af2841b0f9410643719f9e3f8441e8e86867732640854339800a39ea181c5950b1a146a16fc5f502d311840b44217891a085a12dc71303b2201c12d410385be040a069c8b301a61eda164c71509e20cea0b6c73f00f503f61fc844c81df02ac0548faa81670b7419c40738166235c059876900e6380c05980fd070e3ebc05480ef02ce0b6c0b68f9f050a08ec3ed88d10f1e00b20b6c16705b63f240b680131dd20fcc18181371fca461c328859082db02a47e4801301b63ba2077c0731f5e380c059816d1f3e03bc14280a90e9a18f40168b411fcd05b603980b31f5e02a470180fd1f92004c77480db01df00147408473078a305c3b082c7210d036e1f981ec816701cc7e980fd1f92036c0598fd301de05b47e940ef801a3ba41f9848f116e3f9c1c98277001e3e7c0f9892e816701cc07e8fc901660b2479c40df89da233a059c0731c0603f47e480ab091e037c7cf80ef000a3a040ce8fe707262b0c13b84d9005a) (q (ReplayFast.packedGroup 6 0x37605580d30b8601342f8800f002e01241ec813f01ba121a09fcf3100a63f0a06ec4cd00a621cc6f240d3809201cc02680171171028614b8291032e04fc01c407b8ed20132024c04d0ed20122029c2e102dd01260248053001e001c197800701ba0fcc0c8405382da1174024816d00a610742d9828120fd014e026816d00a6042420e405382da0124026805300f617a40e0407b88ba013403d87810142059a03dc387041e01ec84090990046428a03dc387095a01341fc807b03f20b9c0b384950726066c5c5405382da1174024816d00a601340e2865305320934168886707f207e406988e0838b219c1fc81f909721aa417341c18b7a30a420e41b18ca60a6427a81b103fa1fb412688c9072a00e41b683430f1642fc2eb85d3040e0f5a084c64d021105b619680498092005c0b6416f89221a820b6c007001e23aa024c049002e116a0b4c0ab0e6d012600b804908ad04ee2b4815681270a4411f8d8e8093005c04980490099024e00b809302d2170c02685b320e204ec16b882d0156416439b906e827717940e040c78ad2146a049c169009a005c09d816f20d2418c82b855503f2308c0b3809320ce0a6406381de8127024c42c816d10b505be0b4813b009a05bc32984c482df005c0b4813b02de16cc0e290750b22416a0e2c68520b104ee00b804d038a0126280813b0091071600b8457002e16cc83580ab05ae14ec41683c70f961f6483741c1985214020b7d07720be02ac16b84a3082e1d6c40c91371eda1f3c1d0416d8cca44143af83a082d3013432b82a700a6005c22b80ab0c5617040fc88e1082e0b440b681668143219c03dc0a70a82105c83f4053880a013603d805302d2013476f80a1098e3ea20b4c07b00a6028402680730572042a050c07b00a63b7c7d5804d01423ea41f98169000205bc16f8fb482df013403d80531dbe02847d4816900023eac03980f106a505a61f9844d1f550286029807b1f563b7c02680a11f6a05a40078df9000a39dc3518f2f07820af20b4c07b00a63eac02680730bca3b7c00780ef1bf205a47d684191cee0754061c4d905aa26ba050c04d00f6014c7d680730ce60c02029c05300f605bc029807b01423b8c0268ee50186067477740c380f6014c061416f83ce0dea050c07b00a602a40078dd3009a01cc2f28ee7014218a477782dd0636014472a40a180a601ec054804d00e61794772816f1dde0b74050416f80f6030e02680730ce60dea050c0a11dda030c1bd415d892a219459f40dba27212341f5868e8143234c34f4053801e0284029807b009a079c26391a4814310dc029c07b00a6036c050815d1fb205a416e807b1f8a05bc02683f300f6059c3cc858882bb02840ae8053009a07041f9848f01be08040b384d9024e0d0442040f187e603c20e0c07b009a3f3c16e82bd02ce05be09381c082bb05a402940a180a602840ae807b1f8a01340398fd1053e1942050c04d00f601cc3398053014246941f9848f137a08040b384d9024e210423b82e90d4d036e029807b02de05a4077804d00f6036c7e2416f865a01320b4c04d00f60f64039415d809a01ec03985e300a10286026807b00e6178c1214053809a01ec02983310142057419c816f000a05a4743416f9c1205a624781c482bb013403d80730bca00040ae8e871cfe05a40f880c30d9905a616e88d3037d0576026807b00e6179400080051c12380416e84e90ebe06fc0f880c30cf50286050805281e312340b484a68143013403d80730ce6028400286ce8143013403d80730ce61a6a029c04d00f6014c1f980a101e237fc73e883f1fa103c602683f300f602c43a88813076a1c7c1b840a180f603bc026805300f61d4440980a11cfa05bc7e840a1809a014c3a690df00f601cc1f988bd053e0284742883f1c0d0286026807b00e60a7c7ef4053809a01ec03985c301e2014c7e78fc51cf637f405888230fc20b74508879504ee07ac0cf82d90342118454d803080a701ec054875b0f9e014c7ec82dd113a071a029c04d00f601cc05487510eea179410b805304b2030c0e9405380e618043ad87cf0fc222243aa87a1228e02840298e87192232347418e7f05ba284420c86f903920bcc141827b09c61b5c0f7825480a71d443ba875b0fc21f3c3aa80730bca07447008fe11a323f7404682dd14220dd41798795050609ec26c84dd04a607bc0ae80530795074603985e509d20b74704826d10c1028616d84d505e608ec18480a11d0e13a47f040f1809a01ec03980f11f8a085c14f8fcc81e3013403d80a90ea21dd40788dff1cfa086416d81d0843339f46ff80a906363f420e9c3cf1d0a3f7c4308e0681e301cc00185e301e1074679a8551079e2274156416f87e620f203dc00f00f6001c0b7832e838309fc2a1416f809a05bc1f9807b000e06463fd810282df01ec06ec009000e040c2d981911c6901ee06e81e7009a01ec0b741bf900e20b4176416f8b660cb481d40dd811e01ee03d81e702de03742d98f151e4612a4058860281bb06fc03d816f0b6619cc02680dd1e3906fe03d81e702de01ec02685b31e2216cc3918f1501623c8c16e85a9038239720b7c07b03ce01ec0268281015205ba0d2c4d9083105be026807b02de16cc30182dd213e1c8c83f416f800603f42d9860305ba05bc858908f0d8217943c290b682df19cc84486770bce) (ReplayFast.packedGroup 6 0xac7cc80ab059e3e5416e825907520f846fb8f9d063639d2015cfa509d61974167825908fe3e541e780b105ba0eec015881522561eb42c08a110db61a4430440db80d2007c17f406981b601a4013810b02323ef401086d28233009c06d80691606042e0858fbd1f8610cc2968fa6821710cc7d38fc31a12343432e81f305ba01b48bc8fc10f9e44148ab80e30d823eda071c0b109d618ec1dd80d70b4e0fd41f78531096a249a06dca6300d3009c44180690042469406d80ab00d20084579808b079e118423e80e3021204642a4810b0c720b3208cc0111d023ebc7018005066d042e01083cf04a2059c00883a70b76007c31283e90bb2168c21e879b0d8e033c0de848106c226dc227815709b2209c08a90dd13d10426045847d15e60a7c166864107d1038e1e783a70b76279431285d90b46033c0f4839301c5036e034802101b50376093854281b72bcc1f3808b08f20f940278461079e0e9c00885bb01b6176420380dd01c709440b340dd8a2202ec4208ac3062a0ada06dcaf307ce022c23c83e5009e11841e785bb003e178c18b87290872033c31b864304a2158c102816705de2102069c4eb093d031e1e991788187210406389be80f712740674069a1b201ec034808d81561c3a03dd1a500f601a41bb80ab0022102c34d808d0b623f6c7d68e7f0bf616b4023408d9d0618c43d2407b80f603647e7407ba1b201a41d3804b01960e0406783df093a01b420840699106009e017801f00e6009c0348b031f3601ec2198faa80f73f6403d82811f8901ee03986c100da3f5a034c027003e01ec06980c3011a3e541da806905e2037c0b3408d803e01ec01380d3018602c403985e3012e0232069c07b004e007c7d280c307e622c42758fa3077a20543d680d31f2a01a413482d10c421afa069c0c307e613ac1de8815003e01ec45880270cba182405885f508c20b742c040c380f6009c039801f1f3217940618f95018b16dc61440c3803e01ec01380c31f463e64058848d00e6179400f82671cea121c00286e71bed030e03986c11f3101ee01380c300f20314069843300f5034e06280d307e613ac1de881121be4324272839d096e068442740d388663ed2062c3f30162031406981f301c5034e1f982df1fd9031632383f300e6025c2c987bd03e6213c09c81a10c260462061c0270186008406280c30042009c32480730bc602c40698fcd050e1c6c39a87bd0f760b448ab886f0669034e061801f004e07cc32480730b7e1c9436181390d5a0fac0b040798c9201e2061c0270b36034c06180c588663ea2061c0730b6e009c2f28c291f6a3ecc06d8f2f01860312069c0270b3602c415a86eb0f7a1c6a062c07307b239dc24680ab094e088c230844b1bf1009e01782c3003e009c17f408d81e23e8a026c29f00e5009e0268021011a024c1f980730bc60a7c208848d117a2514294880302ce136443780270215024e03980291f510236058804d004201cc14f91a501e21042026c01f05fe013406c90d8809b01cc02685bf003e014404685e5067502360858653012643642d88fc7011a3e72049cfa11fd63f2c046c3f309d60762028c02f0585013600f82ff00e600bc02685e500a20b0c208808d00e616dc2f290d90b6207cc06d8f370126030e1f588630a1e0f24050c3db07be02660b1840d009d024e246828f125d02367418631013101ee7da88b11f65013601791a5082201340e788b121b101367ea88b11fd500be0f3802f0eda220a017c01f00e600bc2f2804d0042144c7ce8141143d0136039802f0bca01ec3f4804c80f7192c23881410b5e0f8c1c784fb0d06134c57e404d809a007c17f841100da4362026c073005e17948af86590c96042a017c01f005e234402640759f46008c7ce404d809a01d432a8079854e01ca03ac4c7060900be00f804d023600bc7d681e7060101367cc815b05fd00be1f9865904b5007e00f8049009a01ec01780171dc206c4039401f809a01ec01786530532005c024808d00e60934168800f1bf634440558fbd03f218fc47087c9003e001489b807500f239e409b83f71e621a8c7db408d809a01ec0178017036101de0fe8038805f01240178ee500ee3b8c0468eef002e0674770408d8092119203bc02f01a60124026810906f500be0698049002e024c7eb80c3009201347dc8fc50d2a12542948799001e01247dc849513b20f3c1f980a11bfe18d4400848b0ffa05544038e7d066202340018077018a2bc401740c38126034c024804d02120b0a049c01701a6012402680931f8203740618fcd07e61a542ac8fec818701247e085e5001e3f7c70380ab0d463a140f881d50186106206ec09300923cf400b8fc101a6013434a8fed0c160af2049c01701a6012406e8093025202ac078813f04fe469209fc0ab01e2003c19c832c8253003c024804d0d2a3f0c7db84eb1bf61e5c055882f136e00141e78e79014307ec1c04093809a0124069801701ba0f642f291cb0d2a003c08485c30f2e02ac256813f090e0c4c3e78871012607f405082450d36001411090f881430b4417282eb039200e40f58372812709dc049869302521adc050413f83c63eec7df8dfb1f8639e41e386f906362d8416883330295037606985c3009a17c400b80490f2e02ac25680dd02ce1e64092813708a62b7441291bd21be04fc5fc88bd0a5d))))) (q (q (q (ReplayFast.packedGroup 6 0x45c191805f024e0e041ce818f0322020c2d890a683233d8c35580a70201063e83480832155052e0b4818f029606420cdc4610789052e0a5819b015606c407382e10b6215ec81a419b801a066c0d885b1206a3ad471c81b3800a0e620d8c19d0b6240a40d3c0b10b3d066e00681b9024e363c127826f0da20fb41e2814708c226fc08782d109b216c45919029033a40d20a5c043029506460b4818f032106661918d8e832f00340dc81271b1e093c13786d10ac20fb41e287e1028e11848ab899d021d06460ae81910b6241ec84a8f910a4641520c8c00d032216c483d8e4f1d9e064e24780ab0445064600681b9024e363c127826f0da20fb41e2814708c226fc08782d109b22c8c038418f83721acc13287570f2206146c781a1022e0c8c02f812707020e141ce8461032209940c281cb0d6616c40c780e709de064a0c7c4db031d064e0578100831f3da40c790788297061c2d88f131bbe3c0427580b108da01b48ab875b1cc2114446084610296255c76d414b824e052c04880c08317035c2fa882507d643240c58088832316c483d90b9212a3e440c4c48d09c105a60b4801502df16c478c4169830e0054045812908f211f4359815d02d202c40458461002a0b740e181f502da0c5c06784811322455c236416d8b623c920b4c015011a3be20aec5b11e5503be0b0816902da0b3c077816f1fb2151c7dc86c102ba3f5a0b7c027059e173c1ce847f0f96112c0b78073012a1364249416f9f863e9c73c851f1bf505b657b816902c2009c5338073012a229c2f286af0b6e104c05085670c6e07ac46185b121ba1e9c741416982c205b40b7859b02d23f5c7dc815d8b9e0e741678fab05ba05720b4c5cf073a11fc0b48fcd1f6e2c242468803059e22ec7d4416984b20f3c2e7839d09d6124c2758fc1077620548a3816882df3f647e1859b0b9e0e7423f8fed1612123440182cf11763ed20b6c1610216227c57b85b1033a3efa0b0c015004d00f60b0803d0e8d05860d98265030a08940f2824506ba0a920adc5b120b905560aa8381070a11f41d6415587be0f6c1d68318826f1ef43f0869c8253055c0dc808b15e604a423c83db08161b2c46a41298086055c0dc808b15e60b3423e843d07d2036c132818500be363a012c06b004a009a03dc5b1212101b6002889880bb16c485440438dfe069c02e8042804b01ec01281f3030e04dc0ab80c302aa04a403682dd038616c405890a682af11fc2e78b3704b209cc2eb81930d0d055603d8137030e030c03885b120f642e41ab90a8818706e42dd83a701162bcc06d8479081611aa03dc6b3057e009403d80c301b204a609481418b6240fa094c1f300d6031c09685b1206a038c74e87a721ba230a071c3e10e8e1f2c3df83ab01720aaa063c5b12051030e03d86b3057e009401580d9238d01ee35982bf004a07cc03885b1212a42a405881c305b63e440408ecf03aa1262038c5b120a900ae045847d0096032c03d4025826e04fc03883b5030e009406d802b204605e4833402b827e01c409b8025030e0ed406d802b03e613ac061817905ba11b46bb8d73018e44148ab80e2818704fc0388137004a061c1da80db0056034c27581f30516030a015d07d02f240b2012c137027e0afc012802b163e16e40f98011074e022c579847908fa0f3c06a80d91c3640f4094831702823a5a015c0250b7204fc0f9906900220e9c0458af31c8211e423e83cf0252035475f90a5074600aa012c137057e04fc03881f3004a1c3c27580d301860b7423680c7220a455c6b78d6d01c5030e0f990291c2e031c16880c311c500960f9806b030e00948168285165206ec00c414b830206d455540258b7206e41da81f300d6061c00883a701162bcc230847908fa0f3c80880d502960cdc0aa82090bd2176472685af050a1a645b88025130505561d385b9062e0e6c240849d1322190441285dd219206841428188829738948288129062e0504750413f83e60d548b5875f031a276c4f04071827e04dc1da818700e202ac06d902300da419a06dc1b90b7600441d3808b15e6173c23c847d20220a8c32d82cd0d960c3421e85df0bb2185c1f4814f045a0c5c309812f073600e4117856f06a21dac01b4071826e07cc0c382bf01562c7c5798071079e0354054903c80e316e415f81b9076a01ac00883a701162bcc23c847d062e0e6c24e84a507ca190428d85dd073e06d41ee83d7040a0d3c19f8115015201c40948e1a81870ed4035801b02523a5406d80c282830e6c1d1849c827f04dc09cc0ab0152410a09bc265025b06140c181cb0342125a094c005097d046e2dc83ae820b0414891410382061a6a018c00500610466200837a8217174486c40db8b2e04b204fc3790821025e00f821e80eb05ac0cc4069805e3e6a028c09f003d01260b58048805f004c00f402b862e12741cd4027804e00ac01781e71dc900be00f8027005e3b840398edd00a2008428b85e30056025c23240518056009c777802f1dc201cc00f8edd04b2014477185e50d820f840628eed10d23b7c14380b11761014601585cf073a09641e780271dde00bc77084eb0776204486f8b090b363bb2017ca6300570dec013c02f004e00ac7dc8a6300a200ae0158027003e01a47cb80db00ea3e642f387ee80eb3e7403a829f16d63e7a015c069003e3e940138f9701b6) (ReplayFast.packedGroup 6 0x56c82c40c3818e4092047cf690b623d92037c5031072117a02ecedb0b623b5a02dc05b0ed2009202dc02503ce032c04b80d708e6030c02e836708d214840b381310ec2091c1c283ab009e0a341e7805b011e0374037856f01b1037601280cb012e035c23981e7018601741b384690a4204c41c28247051a016c04783cf0ec20eac02781670f3a04142b480d9811207ac08591a50a0620643af8234811f1d841d58247009e035c0b381e701b201bc2b7808e81b3035c0b381e70f3a04142b4808f811207ac047896106f1030623984550182421a061c02511a21d841d58473070a091c04b80d70eda189425780c281af11cc1c78515001a01742e680c186ce115409982c70181034e2b890348197235c01240c3a246223c3ce4097804a061c239844b01031db400c405d83ce11cc18f835b202100b6818908b1c6a4164058848f005900f671085b11c39009602e816b004a00f202ec0cb00ba034c061808107661efc2e785d10b6a107404782dd11de3b0a040c0c301a6032c04b805d010211fc2cd87cb01ae40ec84f8e3b213a3adc0d187f9219617da06bc0d71c3a03bc71540d7800e03640bd80d720950366812907101621b22040c0c301a6032c02e81030ba216d420e808f000e02c416e87c70b520202069c09700ba0b3c20e82cf01a60034280811911ce0cb2069c2cf02061404003832c81033b0c0408420819703641d985cf01960174061810b011e16d420e80b101a6422a06cc0cb012e017406c859b0b66037484e903b213e05cc16e865e81bb03740718e1d01df391c0b9821681c705ec08040dda04a05c483740d981960174047810302f61072065c2cf012e01742d9810b0a0216d420e819d2115030e2d9805c812f0e9c2e780970096032c023802b019e0b341b586b8812f2bcc1e7808b08c20e9c2e78011002a01740c380c3012e03740b38011030e16cc28380ab04a208f4847908b058a40c204bc08b08fa0e9c2e78af30022005431283e9097610f4067839f1062025c16686c70d2e0f7427a83d70bd1030e045847d08f20e9c2e78af30b76004400a80c306be0dbc1b3825f052608140f082cd087a1d9c564809907d2206c18b82f9019e092c2d6856a81872bcc2dd801101b2326406185e9028a10f4067839f10620f7404b83d681b316ec00883a7059a1b2c3e940c38b76326424e85e9062e033a016c285005a1f6c41282370ce20caa041c4c907e22014882885680b313ac236910522ae0f4201ec059007a020c07780a101b2038c061800d01ae05bc0a040d79c3a230c86e81931d320d8c0409045064e3d62061c0a101ae02c41ab82dd0185035e0218efd1c3a04b406b832c81c7412c0588285091e230c26589d721ba072c1f089e11e46003409f40d9a0e2409405582850a5a0364508906b1e1644ac04a88a7001a143c7538e2b05f63d92061c1c309e6030c79081eb0bca16dc207872d0c6d035e07180051d3102860508381070a0eac0b1405981ae00f4041805901df427c0c7903a80b303bc45680ab00b215ec08040ef801a03bc09c8101028302c42cf813f9c92064c7634139837200340938d8f049e09bc36883ed078a051c23089bf021e0b4426c8b23020340c40ce904a81df00348388e2b204a02ac14281970c7a001475340db9bde208c73840d7830e020c064c0430031017e411846c80b341647b28957204900f60c38059007a06e4064405981b61d5c0dc8265030606840c281cb0e0a16ac35980831b1e045c191805f00b203b40938381070a03bc1ce83ab0baa11840b1814d0252035c84c907f20c20b247bb40d781ae136c82c40d78156061c275818b01ae04044128f6510a60efa094c5ad0b56080c398862e81df427c84790b720e206247c340db8106099406d812d1e2a3c2c0ce8f1081b7423c791813f20e1020e0c3808301b5030e0e184f31129020e04180c281b7061c06d80ee81ab3bec81e80d5205d036e1d385cf0106022c23e846115e600540dc850701b604a41f48625028a10f428d80cf073e120434b83dd09ea17a41eb834f09f2108c08a80ab0e1e113c818858501cd04a600881b9011611e4808847d002a0e8c0a7812f093a0fb4067872f082a15942b988d50bd2082423d830d006e1a641a840ef830e020c09c8af3079e022c2308011002a141c791908f209639241288285066e3e1c39a800505a23b1c4df83a3108215a40a74083802a1acc094407180e23f1a02ec027004a005402e8fe11fa23eec03980950bca1abc20985b7091e0284347850f1e6d0176012805d004e00547e88fbb033a3f1a038c6c505a501767f08025804a0174077403d8d66099401e818280bb055c041815d00e201740dc800d0192050416e85b11c7e02a4296831b2142229c75d407183720034064801502ae01c42d881a702d105be1f0848f13ad05a68148e21118643740b481931d3905a61b18081209a0c9c7ad4071837203240ab8071016216c483d81691c9d03261328d8f06460f8406485ad0da905760ab816f0086055c041819102ba16c46ef8f0101620b74379831b1e4a0d8c73040c382ae00ac0614191808606e40ab808304ca1e440c281a1039616c44058f2506c606620b4c48f050a00b43ed88250d3a45841fe414b8b623c32041c1690296020c02e8141031f02a42cf408383721acc13287570f2206146c781a10396)) (q (ReplayFast.packedGroup 6 0xcdc80241039e9200542938ef281b30054779407f81ba03642da85b3202a384408d820d0242001c03f839d09ee402a06cc0d9001a225a06cc0dd11a2036422587bf08c21e7c80585fd2005040670885b11c2503ee2d88ef481eb401c319901e81df16d4071c5b3202903762d98ffc81b710ac80540d98b66404a032c5b5004d00fe1f08747007e019203fc07f09421ac2037c24f079e01ba06bcaf5048903560068042819b06141128182819325f428d40c7828617e436c40c1807203b42ad4087a35e3a72041cf25053e3ca202ac3a70241011e1fb811e805b136408b8112804b049c3bf8840804709bc0ee8184804303b40c04019804a1d940128087005a009c00c801500423e9c08e80471f7d00860128021010e009c00a8fb7004613c414f8430804700940438027002a00847db8fbb008e008c7df8fc108fe173c12c86bb0dfa0eac37086e30e0e21042bf8166808f0094043887a805b009401685e7030e011c02a402d810600b401280a5006e006400a80c28107009406080a50106042457983cf0116118401b8011009a00b43128745019e120406a80ab089e031c8ab84c91c3d031e2279157076e13240028e9a8107020c06340c1805a009405280370032030a026c479074900b6026802d004a0294063885d0181031e1d385bb0372022c23c86cb0022404457982cd087a058c23e812f0bb21c441f685e3062e1ca40678787045e0cfc37740c1809a0094052802d059a2bcc084885f050a02a426540978b623aaa026c187004a013402ac0a10b16025c064404d804a029400c8055001a013406085b11c5606cc75340c19c5e06cc7554055805a00940528019009a031c0498287017a28c40bc87bd0f7200040588777220a4374752805520c102f60a58f0a812741e42d8906e805b009414e8025005a029402680838b720a7c08d81b90c9e004404583a3029e11f4808812f093a1c9c1f680cf0d6a159419e84fc809b00940528019018e020c03d808f12ae0132041c187019100b60128019014a0a7c016804d002a15740fa8688809b41942d89060805b0134016405b9d520014716404d804a0a7c01280a50032005402d81f50ab900b60168019004a0a7c2dc8043004a0294026808b15e6118423e862507d2168c21e879b019e06842408991104a455c86484c9031a07cc0b68f1c809b013402dc0f520d501360fa84c90cca01347858e2b055e3a9a026cb6b029500b601280a5017a00640168025014a006400a80c6805b009405280c70162009414f80430b72022c579846108fa18941f485a3087a1e6c06781a109022644412882d21921f0c0018eb3000a38da00cc025010e006403985e3042600640168025010e008404980731f5a008c1a94019805a00640128037014a020c03d8623013e4724026829f018216c402d40c19eb606248294083804a029401b802d0106027e81f85b12075025e2c681f6810700940528037005a006400680830b623a640c98e1c81073a740c98e2080b741240c48f58809b4724041904d0b624112016c025010e00b403982fd009a006402d802d004a00840438073013a059c5818021010e025c8d2409d824e05fc038809982c6272404c409789da1c6404f404d804a021c026802d80b60094311805b0032009403d8187014a00b404b862701b2118a016c0250032016c052829f005a035a03dc12702fe01c4006807982c6034a016c851004a0a7c052802d024e034c0bf847908fa013c038c3e5013900b601689570106153a016c0b104620e1c073802d05b61bcc03d405b804a021c02d80a500f1016e012808700b60b0c00c805b001a009401080870182036c04f85b10d8a085a02dc0250032016c2148019001a01c405480cd026d01c602d80dd06ae152c058802500e2178c2db82851186123c2bd84cb1026275c16883cf077226dc1f584d90a1a08a206ec025053e0a74038c07101af02f404180d680e300640068071010603742d88ec90326392a06ecec10326390a038c019001a08c41c3802d0b623ad40c98e3880b7009402d802102ce0304010808701b6183403880fb234101c62d8807081b70ca47e540c1804a021c026405b8182025c02d81870c4e036204bc0a906ae025c16d857a81b30b6c05684ce80b7111402d40cd819a16c475d88231c7d033675b88231c750306012829d004a0a7c0608083019a035e84c85b12141033600c8957001a02c42a784c903ea2e3406d40c181ce02b416d86f300f6422205ed0830b6241fa052c64908fe2d0c2e740978a6a016e7c283571eed00660128087004e010c1c38187003100de32b8704804b061c012847300b6448c1c1816511a203ac21d80a5012e003415180d301960334135826f0da202f423381810eda238c01b83830d620fb42ea8129029a15d41a881eb0181034e1e286d1182d033602d8025224611cc0528097001a032c36880bd08ce0604137826b01d600dc468818705460f840b28383073a10ec1e781e70d620fb42ea814d025215d41a881eb0afa1ef43dc8805220a43741c684810f3a13641dd80e701a607242d888ac8197448c0c28467225903060e481810f92068487b40a5804a016c89184730706234421d80970196091c0b285ab03ce029406680c106421db42c584ae819b11cc1c19123087603ac09580990292142c13e811508b20cfc0668088818f) (q (ReplayFast.packedGroup 6 0xe4006801900ca049c0e581dd05ea0d7c0098d8f049e09cc00d81c70f9a01be89587ad00de02a411c406380c6143c030406380720194093810f023e021425e40618072003403140398046018404080630b1a144442082ef016602ec13580ed0072057c0104063824e01e41f2883500c5020601181b701820bbc42085050a220eb41c183b1070101860118065004a0184351850f02a9018602180650046007c05a82f506c2049c01280c90b1e028c19f862d05a2136400c815900c204ba037cff306b23fe201dc4770785007e239801e8067206c21f8c1c803f305c1e282c7024e007c40d8c1d011210fc087850b09fe0d6c027401f982e0f1416381270066007c009840701220e5c01d834c803f00cc60b83c5058e049c037801f02fa03b41cb862d080616ac0cf406f810200ce5cd8065182e0c7401284ff0a160f14093803301ca018c1f2804e80cb01bc032835d06ce098c17280d68113049c40d806b00fa29ec80883610a49019e00c812e80cb0194037812d024e006409783e100cd01960968089076a02dc04d806510da02d417280bb05d600e4165864d0ca60ffc2d58c1703c230741be85de8137022403280bb024e22d430e809b049102de04480650176049c32c854d116a187404dc2c100710226032836f024e363c096800d004e00640378071859e03ba032c071016e474c03880b7024e032c032407180e211cc1e24071878a01c4131812d0a8a031c60e4071878a0ed4032826304be049c23c8071009e05fc0a480b5021e0bac2b2803901362b0410e808880cf019c063c0c703c10196037801904d2006c09680648197003414640c7824e018c1138c1c816b049c42089bf0ad2146c2ca853d0a7e0f140318033051901be096802e80db16c400d406b8066206a026c469024e305c1ae8315021900fe077816b0169006e037803f0036029c03581211e9900fe00d806f00d63d3407180d31f41006e0718fa101aa40340558e13009a400401f901f0036406c2db900d202a031c748806d000a147c30d84871fea326480e40c7807e407c806806b1e9a038c7d0801b20360d8c0978059025a3fd2026ce13007e407c806801b203601ac7a6901501c63e84205812f00b23fd4055806d025a3a4201fd00d00d63d3480a80e31f42006c80d829f005203d480e8ff500de384c01f9001081604bc00a80fb09220a244548e91009a049c0eb80b3823a404201fc01b2036038c7d0829f203a03d40358f4d007e0d8c09780f100f603ea037c0e301aa3e82035c0e31f42006c80d806f025e102c1b180a7200204e480680b3203e00fc03540b3828606bc3e7406fa02a038c7d0801b203601bc80684ed134a17b43e788891fea00a480f82e1018d01be059806f203d02ce00d8afb203501be07480a7025e038c7d080eb2246032c0378ff4807f3a44002801b203600fc57d900c807f006c80d80e31f420a7c80e80f5090d006e09b803f2002006c09780b32029011e0fc804681672dac00a80fa8037006c01f90010b8a012a01fc03f00d70354709403f803600fc806806b1e9a02cc07a89570bda04bc41186231d2101ae00d803f201a04ec097862300d504ee00d803f201a03d41f881ed000a3a4403d901516d603ea07ac0b1016700dc7fa403f8eca006e01f80b3025e407c00d80fb00b23fd4359901d084a005480040b3803603ec059901f0d6600547fa90152002123c46189d721ba0f8421a8e908167407400d80fb203e110c2488f4d016600540068ff52002384c096806b83263a4200dc01b00d602ac806406ba03e029c097806b0eda400445782a91166136433f901c8037006c01fd00d007e029c097406b85a20b741088ff4807f1db413c9000803701ac80f80d51c26006c29d80f50396060401f8138803701ac00d80051d2240545b5812f0d461f2c7a684610cc219f209bc1372029029e08385cd08e6145480f90151d223d3405384ab0896384a09cce9103aa405209bc5b31f4104c62da8678825f04bc0984113a00a029408941338eb617b2098d0070b624012097c0a50b0e3e62096c12704ca060c05d8185059603b4175862d0489044e2d89006821b044c09d810c825701cc7cb41298b3a1b2c24441239bc6208c732411984ba0a6432987ed085a093207dc0fb112e009c052c0a502ad012e025840b02310486891847302561e32069c47301a503de0e585c8810704a409080f70252006477a81ad001e172400b81831bbe072c786824f0da2048c0028e610f223c042f98f2b0eca3c64159895701063b6c0cd8680824704a400c8ef5035a060c12780171e1a1d3419690df1e32091c4688f29024619b41ce8f010912196412b40f79e2603dc21b8f1881ef04b479580190bce3bd400f86ed1e5216f40d6801719ea060c7868f01049e0c4c14480f6825300bc094412d825a009c0978f010032054c77a412f825a009c00c8ef5025e398402f800f1bbd04be00c8ef50f96003c23085ff0d463b6a096c0490253006477a412180323bd40d680a90f223c0208fc023004903ee07d8ef2823b0b1c8e6411b820e402a08cc2cd11aa19141b7841b0d9504567a6810b8b623d22084c40f0a1e218a082c9b3161e0612081cffd0b62400202cc0b100b102b608180ad01623d1a081cf41015e3fc206cc07f002216cc8098e11000e040c06c80070eda402c28e90191042) (ReplayFast.packedGroup 6 0xc6c3ba881305a2015c01683ba8127004c02d805300c6003c4ab80b107aa075404b89af01263b4a04bcdd716d638b458185a48127014c02d806307aa07540108005135e024c2de81ad0b92172c5bb806b113602cc168810701820432049cb030179018e01080191d16004c72c8b6b1d522c0c04b405b8072014c010804101ca00e402980410032016c82b812f20be02c4071405b80a6024c0098063001e016a049c0390032043c7fd406380720f540ea806320d203a47844063816201644d78f0e80b700e471480591c61014e01c80210082006481190211fde3a541ea8053205a0c3c407877300263bdc430800f1c2d014e020902100423a541ea80191fde03542de81ad1c2e01ac00980ed000a0a7c334881e804b097409e8261014d008601c8019004a3fec0d685c90042060c0e5824f0072408c00f82151ec500960208019004a04bc0d685c90042060c0e59021049e085403140258032014c7fe805b004a002c036408f81f62dac05a8ffe80b7014c00c8957003e3d0a029c039004217240ed81ad0b96060c00985bd041a010459b91bf003e019c307858b0b1a041405c84ad0d9604440778731238a031c3ef88e3024a30046028bf90d16024a010c1ad0b96002c12e80f5009e03c4010404180b6014c08980190016023c7a180411ea5023e02d801f01d5016e029808f0226016c08b8e2f000a032202dc0c300b6040c0768117089241ec2de81ad0c0a188c03540c380b6030a08bc05b0206044c00c85b1204a0106009804082070064081405b8032054c081405380b6006402980a1804a002c081405380b6004c050800b1dee00e402d90230e46041c81680532055028601c801300b602848328083205203d483c85bd0bd6014c83d40a1802616c401c805b204a02f483080f50b7a024c2f5805320e1016e089801902d60464020c0a9022e010416d85a0808346fc02080bd011e007c05081ad0cc6172408485cb049e226c337805a8233004c7cb8013022f00ec7fe4113801a010c007802700320372088c04f005d043e02c801c820f00bc0d68195052a0a6c33182711056172207ac119005d03c614b80ef805e056403bc1ff00ed0246017800510460242076c039015202ac811405b965227540fc805a81d711fc26040e985ba0542072cea31d4a016475740959cea009c6fb812b1f2e025400281a481a70014708402b80560e9c2e7804a805300a400e40d1803200e402640c78e621cac2b286ee817306b42c5829b0e5e056421681ff0696031c10780b90c9e1bbc06886b4817300e42f4812523961a5c2bb40998f9602e41884067841a026202fc153005d00e63b4805f005e003c01c80d300cd018603e801a80bf006402f80611fe5035e35e802e817f02fc7a54049809203ea069c0eb005d008e01191bf014f06a4010405f80be003c053409193aa1f3c13b809081470a2401785bd035a060c12782370fb6437c43580a2814f017c01780a70073004c2e4803901ad01ae03581810306172c46f889b06c229a2053c23100be019e033802e81470a24242406780ce06b446885c9030629d446f409182b2154c2e4406783ce23440274063803e039a027c04f0b91017e00c806300ce017c1da80a90122009c73a8f9d01d2147c0694091888e028c00e85b30121028e05482dd0b5201ea02fc06301ca019c03180a903ce029c2d880d51d1a017c70840678b9a018e00c80630eda01847fe406383ce019c0518019003616c4031801904f2404a031c019003616c40548afb003a11b4402847311a2018a051c019014503a609780e5820e0072071c1ad1182112206bd12308e6091c233828c81a700346fb40cb80323e52064c01f1d55031e24484410bb503062e481590536013e02781ad0b7a120c2208129164d013e02786670882122205fc01f1d1d02ee00f8dc2816f007c74440b5960601b2059c1cb022e2d1a051c1310035013e0d585bd009d02761ae8367063a035a04dc1090141024600c811a81130064089401d8112029400e4089a03216cc7d24085803e3d22040c02f1f2d01f62d8901680f716cc746407980763fca037c3650221010602080be80d70dbc1b381e50bc101963f7801a8003000437c82e109de0d6442688890f46455c1c840638f66405a030c1e700d9013e33385da809b402c01dc5b1014a006a019c5b12015009600c8fee803f019401d881b0066013400f8025017601e403589bf06d2028c027835f00c5013e012803b017601ac093807900ca013427389be804b007c026803b0066307440d8065004a14fc0278569137e1e0c478836100c201ac03180a280c301340328025007600cc00f8c1d0a7e013c2b489bf00c21e0c18a827508fe0f1200fc04d0076307400f84d1004a0f841814025809a019442083150049013604e803b006601bc288806100ca058c13f804c80df049c087807900760064037807b078a0b1c044407b80c200bc013847f01dd01e601d8033183a206c60b80bb09a21514035804f0292028c1b7901080df049c087803b00fa206a031c00d202100ee01d8061005e0064013827f01dd00ee006806100ca049c13f803a80c3018442081270072043c0a3800d00ca01ec273406180c600e400c806509b201842888569137e0b4403c8c1d0af20f3c0c2824f002604bc00d83bb00de205203cc0610ad226fc168851109b2)))) (q (q (ReplayFast.packedGroup 5 0x1401e4023804600ba012c02f237e099414b80250331003e01c84ad005e46fc06b800f06ba0d841a28297068e0cf41a4803f003e06b42de866300a2030403384830132162c18580c70cb604942d786150aed00fe01781e50b91003e01791bf00be0a82003c0d7004202a401786630b92093c0e58007001e085402e400f800e00bc331824f00a209dc020803f001d010601785c90396198c12782770132274410a859301cd003e01c802f0b92072c007821513aa37b40028e6e800f00bc331824f04ee007c00380490072003c0178663049e007c02381ad046e2ca43f081f90082026c75888231c6501260178663049e09dc01f40478072020c2d88f151bb6064c72e4007800e00fe2b087db0fc2437c8ab83fc800f00e401785c90396003c051803f0082001c07f40418072003c71e80911d7100fe01c81cb0bde27442c98123053e3c6a018c00d004d00b600c803a8013099400f8185019a027459d400380e2000c004812f006200fc03a400980e216cc7f9802d05ba002400e402d805a02c42d4807100060ddc03d403180e2157a004c5e700e2000c2da8064800f073442584d68007157c0108003005a04bc01880410092001c03d80b100de002407e85b3202638447a4810902a9001e0588007056203f42d987cf202616d474685f70b6e006c33b801c80830034020819300f501066e18009065900c6058806f003e14ca001c003005b00e42594003800601ec018816b000600b41da8021008201240068047000e0d9405d8166808f00c40108003005a1d6c2d981750b6a0b7400d801d0c920a9c10b807f202d01061f9804112be1d6c2d981350ec613640ba801d091a0b4480b821b01b101061da816b06ca007c0b34031804200c47a0804101be0122020c00d1c16001c0bb4031800602da016c039016202dc0564003804202ac01c855f001216a400185b305ba201c2da801d00361924153901307e2036a010c0190042020401780dc804300b400c80a102a60082016c231004300e4016902520c202c40108ea700323ff4020905900263c2c018906b008e1c82018c039003200b47fe804120b200847538053204a41840098f0b00b241c41e78381073a02c42db829f001e38ac01881a100d5014e01c802d204a418405880211d4e00647fe80131e16003c71580f7135d00b601c80410042014c02d802d0226415c7138ea3016200140ea80571e0e14ec82d85b11606417202bc0190082004c097402d8072016c0298019005a3fec02b80131e11015e01c806300323fec0078e2907aa075405489ae805b014c02d8063003202c44ab80931e86023c1ea81d50032003470680050ea2) (q (ReplayFast.packedGroup 4 0x1c70880051d1a007c13280371e92061445f801c80030064003800b003638540028e93003e099401b90171e9e000400e400f8026006400380230016006c007848700f9003e01c800e804700e40098019000e01cc0348fa3091a005c097824109d600a200bc01900e6001c2f28f9d018a01b2009c019000e008c00980171f4600e410b8068804700e40098017000e0064119804c802f00e40038019002d004e00380130046032a009c013004a006401c800700d23e8c6fb81bf000a1f8c73a801f1e5a0a2488840258032009405280070201009600c8007000a00bc0128019000e0d8c097805912ae0074581801b003e0064003810a805f00e400c80070099004e01c800700e600640098023009a0064003802f00763842017c019000e001401780a500c100be00c8007037e03843af87e30a1202fc079808907c2009601d8e8c804700640038078802700e400c80070026005e7f884871fed004e00b81330032001c052801b0026121c7a740178032001c052801b0026007c2438e1503263a4a009c0390032003e019800781ae00bc8df8013000e005c0d685bd0b9201440ac86630b9601dc1058035009e007c1068067013202e42c58104800f004c00b802f0086017c007800701ae00e4010832d013d003e06b8007004a003c14d8023010e) (ReplayFast.packedGroup 3 0x1c00c801500d204ac002800d114e0252002c039000200640038027002a04ac14f8fa5004201a40ce812e8003000401081610002008400280a500950016052800100422bcc00c80070036000401085b10032001c044808b059a151421e800501f202141f4400580720064003900a8003001400480d50001002601c8019000e029400d8033015e00240038019014a0452004c0b10032001c00580091fe5002e003802c801309940048182800b00e40028019015601a2002c031000300e400380130032003c000807300d2005c097819d0051000601c8019000e002c00d80330032001c005801b000206fc3af85b10032))) (q (ReplayFast.packedGroup 2 0x3ec1e78545003a02ac32782a700aa006c128800f07d2051406784810b620edc0698e8c801f0014003800901120064022801f017e2dac7a4400d800e034400240098056001406a8021001200143e5874708c20e7426d802e8013001405280070032006c2d880390032001c7088e8d0326402a002c039004e) (q (ReplayFast.packedGroup 1 0x2404480190002003c010800b091e02ac0ce801d0c9e0a9c21390128017002c002400f8002003400280070012022400c801101160054579808d08c2) (ReplayFast.packedGroup 0 0x19000e000c0068005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36679 : (runProg 6 (evenMask 217) (s36679,get4 s36679 0) p36679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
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
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h11 h21 h50 h66 h67 h74 h75 h85 h98 h116 h118
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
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
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s36679 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,Z7602,(R u1 Z5 1)⟩,⟨Z1193,Z5067,Z1193,Z1193⟩,⟨Z2004,Z5744,Z2004,Z2004⟩,⟨Z2787,(R Z6801 u118 118),Z2787,Z2787⟩⟩,⟨⟨(R u67 Z333 67),Z3866,Z7799,(R u67 Z333 67)⟩,⟨Z1371,Z5217,Z1371,Z1371⟩,⟨Z2189,Z6026,Z2189,Z2189⟩,⟨(R Z2994 u114 114),Z6955,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z643 u5 5),Z4838,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u32 Z1520 32),Z5345,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2329,Z6344,Z2329,Z2329⟩,⟨Z3181,Z7125,Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4966,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5538,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2462 48),Z6604,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3393,(R Z7479 u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z154,Z3680,Z7697,Z154⟩,⟨(R u96 Z1235 96),Z5094,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2027,Z5823,Z2027,Z2027⟩,⟨Z2827,Z6836,Z2827,Z2827⟩⟩,⟨⟨Z403,Z3884,Z7827,Z403⟩,⟨(R Z1409 u75 75),Z5247,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2227,Z6076,Z2227,Z2227⟩,⟨Z3037,Z6991,Z3037,Z3037⟩⟩,⟨⟨(R Z694 u10 10),Z4900,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1558 96),Z5368,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2345,Z6396,Z2345,Z2345⟩,⟨Z3235,(R Z7165 u118 118),Z3235,Z3235⟩⟩,⟨⟨Z989,Z4991,Z989,Z989⟩,⟨(R (R Z1844 u34 34) u52 52),Z5579,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u112 Z2483 112),Z6648,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3446,Z7498,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z187,Z3759,Z7716,Z187⟩,⟨Z1287,Z5140,Z1287,Z1287⟩,⟨(R u112 Z2073 112),Z5858,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u116 Z2872 116),Z6868,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4757,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1445 96),Z5268,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2260 48),Z6140,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3078 u52 52),(R Z7027 u118 118),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u11 Z742 11),Z4925,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨(R u96 Z1601 96),Z5416,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2377 112),Z6444,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7412,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5015,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1900,Z5659,Z1900,Z1900⟩,⟨(R u113 Z2613 113),Z6716,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3510,Z7537,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3828,(R Z7777 u118 118),(R (R Z294 u66 66) u69 69)⟩,⟨Z1338,Z5186,Z1338,Z1338⟩,⟨Z2136,Z5951,Z2136,Z2136⟩,⟨Z2958,Z6898,Z2958,Z2958⟩⟩,⟨⟨(R u11 Z574 11),Z4781,(R u11 Z574 11),(R u11 Z574 11)⟩,⟨(R u21 Z1486 21),Z5304,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2306,Z6300,Z2306,Z2306⟩,⟨Z3139,Z7086,Z3139,Z3139⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4941,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1645 96),Z5497,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2411 48),Z6574,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3331,Z7453,Z3331,Z3331⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5044,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u98 Z1957 98),Z5706,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6746,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3560,(R Z7560 u118 118),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3652,Z7611,(R u1 Z41 1)⟩,⟨(R Z1197 u85 85),Z5071,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2014,Z5748,Z2014,Z2014⟩,⟨Z2807,Z6805,Z2807,Z2807⟩⟩,⟨⟨(R Z350 u69 69),Z3871,(R Z7808 u118 118),(R Z350 u69 69)⟩,⟨(R u11 Z1376 11),Z5224,(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨Z2200,Z6043,Z2200,Z2200⟩,⟨Z2999,Z6960,Z2999,Z2999⟩⟩,⟨⟨Z654,Z4857,Z654,Z654⟩,⟨(R u32 Z1530 32),Z5351,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2333,Z6365,Z2333,Z2333⟩,⟨(R Z3205 u118 118),Z7138,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4970,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5557,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z6620,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3399,Z7483,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z159,Z3703,Z7702,Z159⟩,⟨(R u96 Z1242 96),Z5104,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2039 48),Z5827,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2831,Z6849,Z2831,Z2831⟩⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z4734,Z7831,(R u11 (R u1 Z420 1) 11)⟩,⟨Z1413,Z5256,Z1413,Z1413⟩,⟨(R Z2237 u75 75),Z6094,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3044,Z7005,Z3044,Z3044⟩⟩,⟨⟨(R u74 Z703 74),Z4906,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1572,Z5376,Z1572,Z1572⟩,⟨(R u48 Z2349 48),Z6414,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3251,Z7170,Z3251,Z3251⟩⟩,⟨⟨Z1016,Z4995,Z1016,Z1016⟩,⟨(R u98 Z1848 98),Z5583,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2511 113),(R Z6682 u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3454,Z7514,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z261,Z3763,(R Z7725 u118 118),Z261⟩,⟨(R (R Z1304 u73 73) u81 81),Z5144,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2084,Z5862,Z2084,Z2084⟩,⟨(R u113 Z2924 113),(R Z6877 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u11 Z516 11),Z4763,(R u11 Z516 11),(R u11 Z516 11)⟩,⟨(R u96 Z1452 96),Z5274,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2274 112),(R Z6152 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u116 Z3092 116),Z7031,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z765,Z4929,Z765,Z765⟩,⟨(R u96 Z1605 96),Z5429,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2387 112),Z6502,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7418 u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5019,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5681,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2617 113),(R Z6726 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3519,Z7542,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3832,Z7781,(R Z299 u66 66)⟩,⟨(R u74 Z1343 74),Z5196,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R (R Z2162 u10 10) u34 34),Z5960,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z2962,Z6933,Z2962,Z2962⟩⟩,⟨⟨Z618,Z4802,Z618,Z618⟩,⟨Z1502,Z5308,Z1502,Z1502⟩,⟨Z2311,Z6316,Z2311,Z2311⟩,⟨Z3151,Z7091,Z3151,Z3151⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4945,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1649 96),Z5505,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),Z6586,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3338,Z7458,Z3338,Z3338⟩⟩,⟨⟨(R Z1147 u118 118),Z5055,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1974 u118 118),Z5721,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2731 u85 85) u118 118),Z6784,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3589,Z7564,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3663,Z7617,(R u67 (R u65 Z118 65) 67)⟩,⟨(R u32 Z1209 32),Z5076,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2018,Z5785,Z2018,Z2018⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6813 u118 118),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z360,Z3875,Z7812,Z360⟩,⟨Z1388,Z5231,Z1388,Z1388⟩,⟨(R u11 Z2205 11),Z6047,(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3018,Z6968,Z3018,Z3018⟩⟩,⟨⟨(R Z668 u69 69),Z4875,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1534 32),Z5357,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2337,Z6371,Z2337,Z2337⟩,⟨(R Z3210 u118 118),(R Z7147 u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4974,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1796,Z5563,Z1796,Z1796⟩,⟨(R u112 Z2475 112),Z6628,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3430,Z7487,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3710,(R Z7707 u118 118),(R Z164 u3 3)⟩,⟨Z1254,Z5114,Z1254,Z1254⟩,⟨(R u48 Z2050 48),Z5833,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2836,Z6855,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z426 1),Z4743,(R Z7845 u118 118),(R u1 Z426 1)⟩,⟨(R u32 Z1424 32),Z5260,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2241 u75 75),Z6116,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3049,Z7009,Z3049,Z3049⟩⟩,⟨⟨(R u74 Z715 74),Z4912,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1576 32),Z5389,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2359 48),Z6422,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3257,Z7402,Z3257,Z3257⟩⟩,⟨⟨(R u116 Z1024 116),Z5000,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u98 Z1859 98),Z5597,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z6692,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3465,Z7519,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z267,Z3817,Z7729,Z267⟩,⟨Z1311,Z5152,Z1311,Z1311⟩,⟨(R (R Z2108 u33 33) u57 57),Z5870,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R u113 Z2933 113),Z6883,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u11 Z524 11),Z4769,(R u11 Z524 11),(R u11 Z524 11)⟩,⟨Z1466,Z5287,Z1466,Z1466⟩,⟨(R u112 Z2281 112),Z6160,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3109,Z7068,Z3109,Z3109⟩⟩,⟨⟨(R Z772 u75 75),Z4933,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1624,Z5459,Z1624,Z1624⟩,⟨Z2401,Z6518,Z2401,Z2401⟩,⟨Z3321,Z7422,Z3321,Z3321⟩⟩,⟨⟨(R u21 Z1102 21),Z5029,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1927,Z5692,Z1927,Z1927⟩,⟨(R u116 Z2671 116),Z6733,(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3525,(R Z7547 u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z310,Z3856,(R Z7790 u118 118),Z310⟩,⟨Z1351,Z5201,Z1351,Z1351⟩,⟨(R u98 Z2170 98),Z5986,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u50 Z2966 50),(R Z6941 u118 118),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z625,Z4808,Z625,Z625⟩,⟨Z1511,Z5317,Z1511,Z1511⟩,⟨Z2315,Z6324,Z2315,Z2315⟩,⟨Z3155,Z7099,Z3155,Z3155⟩⟩,⟨⟨(R u50 Z898 50),Z4949,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1653 96),Z5522,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2435 112),Z6592,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3352,(R Z7463 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u21 Z1159 21),Z5059,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1989,Z5728,Z1989,Z1989⟩,⟨Z2748,Z6790,Z2748,Z2748⟩,⟨Z3615,Z7581,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u75 75),Z3670,(R Z7626 u118 118),(R (R u67 Z139 67) u75 75)⟩,⟨(R u32 Z1219 32),Z5082,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2022,Z5809,Z2022,Z2022⟩,⟨Z2818,Z6831,Z2818,Z2818⟩⟩,⟨⟨Z379,Z3879,(R Z7823 u118 118),Z379⟩,⟨Z1401,Z5236,Z1401,Z1401⟩,⟨Z2217,Z6059,Z2217,Z2217⟩,⟨Z3029,(R Z6987 u118 118),Z3029,Z3029⟩⟩,⟨⟨Z679,Z4889,Z679,Z679⟩,⟨(R u96 Z1548 96),Z5363,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2341,(R Z6383 u118 118),Z2341,Z2341⟩,⟨Z3228,Z7155,Z3228,Z3228⟩⟩,⟨⟨(R u67 Z972 67),Z4979,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨(R u67 Z1809 67),Z5574,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u112 Z2479 112),Z6640,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3437,Z7493,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3739,Z7711,(R u67 Z175 67)⟩,⟨(R (R Z1279 u17 17) u57 57),Z5133,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u112 Z2065 112),Z5849,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2840,Z6860,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z504 74),Z4753,Z7852,(R u74 Z504 74)⟩,⟨(R u32 Z1431 32),Z5264,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2249 48),Z6128,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3055,Z7018,Z3055,Z3055⟩⟩,⟨⟨(R u11 Z736 11),Z4921,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨(R u32 Z1581 32),Z5403,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2363 48),Z6434,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3262,Z7407,Z3262,Z3262⟩⟩,⟨⟨(R u116 Z1030 116),Z5006,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5649,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z6708,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3501,Z7532,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z287,Z3824,(R Z7771 u118 118),Z287⟩,⟨(R Z1330 u10 10),Z5178,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5895,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u113 Z2939 113),Z6892,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u11 (R Z534 u3 3) 11),Z4776,(R u11 (R Z534 u3 3) 11),(R u11 (R Z534 u3 3) 11)⟩,⟨(R u21 Z1481 21),Z5291,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2295,Z6168,Z2295,Z2295⟩,⟨(R (R Z3130 u53 53) u57 57),Z7078,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z777,Z4937,Z777,Z777⟩,⟨(R u32 Z1636 32),Z5476,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2405 48),Z6528,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3325,(R Z7439 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z1121,Z5034,Z1121,Z1121⟩,⟨(R Z1950 u34 34),Z5702,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z6741,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,⟨Z3533,Z7551,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3861,Z7794,(R (R Z323 u3 3) u5 5)⟩,⟨Z1362,Z5211,Z1362,Z1362⟩,⟨(R u98 (R u74 Z2177 74) 98),Z6004,(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨Z2985,Z6950,Z2985,Z2985⟩⟩,⟨⟨Z634,Z4818,Z634,Z634⟩,⟨(R Z1516 u85 85),Z5330,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2319,Z6336,Z2319,Z2319⟩,⟨Z3163,Z7120,Z3163,Z3163⟩⟩,⟨⟨(R u50 Z903 50),Z4956,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u96 Z1657 96),Z5531,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2456 48),Z6596,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3384,Z7470,Z3384,Z3384⟩⟩,⟨⟨(R u21 Z1164 21),Z5063,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1996,Z5738,Z1996,Z1996⟩,⟨(R u50 Z2752 50),Z6795,(R u50 Z2752 50),(R u50 Z2752 50)⟩,⟨Z3619,Z7587,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),Z3647,Z7605,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨Z1194,Z5068,Z1194,Z1194⟩,⟨Z2007,Z5745,Z2007,Z2007⟩,⟨Z2795,Z6802,Z2795,Z2795⟩⟩,⟨⟨(R u67 Z343 67),Z3868,Z7800,(R u67 Z343 67)⟩,⟨(R u11 Z1372 11),Z5220,(R u11 Z1372 11),(R u11 Z1372 11)⟩,⟨Z2191,Z6030,Z2191,Z2191⟩,⟨(R Z2996 u114 114),Z6956,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z644 u5 5),Z4843,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u32 Z1521 32),Z5346,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2330,Z6346,Z2330,Z2330⟩,⟨Z3182,Z7126,Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4967,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5539,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2463 48),(R Z6612 u118 118),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3394,(R Z7480 u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z155,Z3688,Z7698,Z155⟩,⟨(R u96 Z1236 96),Z5097,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2028,Z5824,Z2028,Z2028⟩,⟨Z2828,Z6837,Z2828,Z2828⟩⟩,⟨⟨Z404,Z3885,Z7828,Z404⟩,⟨(R Z1410 u75 75),Z5252,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨Z2229,(R Z6084 u118 118),Z2229,Z2229⟩,⟨Z3041,Z7001,Z3041,Z3041⟩⟩,⟨⟨Z695,Z4903,Z695,Z695⟩,⟨(R u96 Z1559 96),Z5373,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2346,Z6398,Z2346,Z2346⟩,⟨Z3236,(R Z7166 u118 118),Z3236,Z3236⟩⟩,⟨⟨Z992,Z4992,Z992,Z992⟩,⟨(R u98 Z1845 98),Z5580,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2484 112),Z6652,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3447,Z7499,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3760,Z7717,(R Z193 u66 66)⟩,⟨Z1293,Z5141,Z1293,Z1293⟩,⟨(R u112 Z2074 112),Z5859,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u116 Z2873 116),(R Z6874 u118 118),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4760,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1446 96),Z5270,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2261 48),Z6142,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u116 Z3080 116),(R Z7028 u118 118),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R u11 Z743 11),Z4926,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨(R u96 Z1602 96),Z5417,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2378 112),Z6446,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7414,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5016,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1905,Z5661,Z1905,Z1905⟩,⟨(R u113 Z2614 113),Z6718,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3512,Z7538,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3829,Z7778,(R (R Z295 u66 66) u69 69)⟩,⟨(R u74 Z1339 74),Z5189,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R (R Z2158 u10 10) u34 34),Z5954,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨Z2959,Z6899,Z2959,Z2959⟩⟩,⟨⟨(R Z591 u10 10),Z4782,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1489,Z5305,Z1489,Z1489⟩,⟨Z2307,Z6306,Z2307,Z2307⟩,⟨Z3140,Z7087,Z3140,Z3140⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4942,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1646 96),Z5499,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2428 112),Z6576,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3333,Z7454,Z3333,Z3333⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5046,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1959,Z5707,Z1959,Z1959⟩,⟨(R u113 Z2718 113),Z6747,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3561,Z7561,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u34 34),Z3656,(R Z7613 u118 118),(R (R Z61 u10 10) u34 34)⟩,⟨(R Z1198 u85 85),Z5072,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2015,Z5749,Z2015,Z2015⟩,⟨(R (R Z2810 u51 51) u53 53),Z6807,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z353,Z3872,(R Z7809 u118 118),Z353⟩,⟨(R u11 Z1377 11),Z5225,(R u11 Z1377 11),(R u11 Z1377 11)⟩,⟨(R u11 Z2202 11),Z6044,(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨Z3005,Z6962,Z3005,Z3005⟩⟩,⟨⟨Z660,Z4858,Z660,Z660⟩,⟨(R u32 Z1531 32),Z5353,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2334,Z6366,Z2334,Z2334⟩,⟨(R Z3206 u118 118),(R Z7140 u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4971,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5560,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2472 112),Z6622,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3424,Z7484,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z160,Z3704,Z7703,Z160⟩,⟨(R u96 Z1244 96),Z5107,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2044 48),Z5830,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2833,(R Z6851 u118 118),Z2833,Z2833⟩⟩,⟨⟨(R u11 (R u1 Z421 1) 11),Z4736,Z7832,(R u11 (R u1 Z421 1) 11)⟩,⟨(R u32 Z1414 32),Z5257,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2238 u75 75),Z6096,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3046,Z7006,Z3046,Z3046⟩⟩,⟨⟨(R u74 Z704 74),Z4907,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1573 32),Z5377,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2350 48),Z6416,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3252,Z7171,Z3252,Z3252⟩⟩,⟨⟨Z1017,Z4996,Z1017,Z1017⟩,⟨(R u116 (R u98 Z1856 98) 116),Z5584,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u113 Z2512 113),(R Z6684 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3455,Z7515,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z262,Z3764,(R Z7726 u118 118),Z262⟩,⟨(R (R Z1305 u73 73) u81 81),Z5145,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R (R Z2104 u33 33) u57 57),Z5864,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R u113 Z2927 113),Z6878,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u11 Z518 11),Z4764,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u96 Z1456 96),Z5275,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2275 112),Z6154,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3101,Z7032,Z3101,Z3101⟩⟩,⟨⟨Z766,Z4930,Z766,Z766⟩,⟨(R u96 Z1606 96),Z5430,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2388 112),Z6504,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7419,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1095,Z5020,Z1095,Z1095⟩,⟨(R (R Z1922 u69 69) u97 97),Z5683,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u116 Z2660 116),Z6727,(R u116 Z2660 116),(R u116 Z2660 116)⟩,⟨Z3521,Z7543,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z300,Z3852,(R Z7787 u118 118),Z300⟩,⟨(R u74 Z1347 74),Z5197,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u98 Z2164 98),Z5970,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u50 Z2963 50),Z6935,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z621,Z4804,Z621,Z621⟩,⟨Z1504,Z5309,Z1504,Z1504⟩,⟨Z2312,Z6318,Z2312,Z2312⟩,⟨Z3152,Z7092,Z3152,Z3152⟩⟩,⟨⟨Z883,Z4946,Z883,Z883⟩,⟨(R u96 Z1650 96),Z5508,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),Z6588,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3339,Z7459,Z3339,Z3339⟩⟩,⟨⟨Z1148,Z5056,Z1148,Z1148⟩,⟨Z1977,Z5723,Z1977,Z1977⟩,⟨(R u50 Z2745 50),Z6785,(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3595,Z7565,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3665,(R Z7623 u118 118),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u32 Z1215 32),Z5077,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2019,Z5788,Z2019,Z2019⟩,⟨Z2815,Z6815,Z2815,Z2815⟩⟩,⟨⟨Z366,Z3876,Z7815,Z366⟩,⟨Z1390,Z5232,Z1390,Z1390⟩,⟨(R u11 Z2208 11),Z6048,(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6969,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4877,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1535 32),Z5358,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2338,Z6372,Z2338,Z2338⟩,⟨Z3211,Z7149,Z3211,Z3211⟩⟩,⟨⟨Z967,Z4976,Z967,Z967⟩,⟨Z1797,Z5564,Z1797,Z1797⟩,⟨(R u112 Z2476 112),(R Z6634 u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3433,Z7488,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3712,Z7708,(R u67 Z172 67)⟩,⟨Z1255,Z5122,Z1255,Z1255⟩,⟨(R u112 Z2058 112),Z5834,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2837,Z6856,Z2837,Z2837⟩⟩,⟨⟨(R u74 Z497 74),Z4745,(R Z7846 u118 118),(R u74 Z497 74)⟩,⟨(R u32 Z1425 32),Z5261,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2242,Z6118,Z2242,Z2242⟩,⟨Z3050,Z7012,Z3050,Z3050⟩⟩,⟨⟨Z721,Z4913,Z721,Z721⟩,⟨(R u32 Z1578 32),Z5390,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2360 48),Z6424,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3258,Z7403,Z3258,Z3258⟩⟩,⟨⟨Z1027,Z5001,Z1027,Z1027⟩,⟨(R u116 (R u98 Z1860 98) 116),Z5603,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6696,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3467,Z7520,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3820,Z7730,(R Z269 u5 5)⟩,⟨Z1314,Z5157,Z1314,Z1314⟩,⟨(R (R Z2109 u33 33) u57 57),Z5871,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨(R u113 Z2934 113),Z6886,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u11 Z525 11),Z4770,(R u11 Z525 11),(R u11 Z525 11)⟩,⟨(R u21 Z1471 21),Z5288,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u112 Z2285 112),Z6162,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3115,Z7073,Z3115,Z3115⟩⟩,⟨⟨(R Z773 u75 75),Z4934,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1627 32),Z5460,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2402 48),Z6520,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3322,Z7435,Z3322,Z3322⟩⟩,⟨⟨(R u21 Z1104 21),Z5030,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1932,Z5693,Z1932,Z1932⟩,⟨(R u116 Z2672 116),Z6734,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3528,Z7548,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z320,Z3858,Z7791,Z320⟩,⟨(R u74 Z1353 74),Z5203,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u98 (R u74 Z2171 74) 98),Z5994,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,⟨Z2978,Z6945,Z2978,Z2978⟩⟩,⟨⟨Z628,Z4811,Z628,Z628⟩,⟨(R Z1513 u85 85),Z5319,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2316,(R Z6330 u118 118),Z2316,Z2316⟩,⟨Z3156,(R Z7102 u118 118),Z3156,Z3156⟩⟩,⟨⟨(R u50 Z899 50),Z4950,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u96 Z1654 96),Z5524,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2436 112),Z6593,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3372,Z7465,Z3372,Z3372⟩⟩,⟨⟨(R u21 Z1160 21),Z5060,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1990,Z5730,Z1990,Z1990⟩,⟨Z2749,Z6791,Z2749,Z2749⟩,⟨Z3616,(R Z7583 u118 118),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3672,Z7627,Z141⟩,⟨(R u32 Z1221 32),Z5083,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2024,Z5813,Z2024,Z2024⟩,⟨Z2821,Z6832,Z2821,Z2821⟩⟩,⟨⟨Z382,Z3880,(R Z7824 u118 118),Z382⟩,⟨Z1404,Z5237,Z1404,Z1404⟩,⟨Z2218,Z6060,Z2218,Z2218⟩,⟨Z3031,Z6988,Z3031,Z3031⟩⟩,⟨⟨Z680,Z4894,Z680,Z680⟩,⟨(R u96 Z1549 96),Z5365,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2342,(R Z6384 u118 118),Z2342,Z2342⟩,⟨Z3232,Z7156,Z3232,Z3232⟩⟩,⟨⟨(R u67 Z979 67),Z4981,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R Z1812 u97 97),Z5575,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2480 112),Z6642,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3439,Z7494,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3741,(R Z7713 u118 118),(R u67 Z176 67)⟩,⟨(R (R Z1280 u17 17) u57 57),Z5137,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u112 Z2067 112),Z5855,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2843,(R Z6864 u118 118),Z2843,Z2843⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4754,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1432 32),Z5265,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2254 48),Z6134,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3056,Z7019,Z3056,Z3056⟩⟩,⟨⟨(R u11 Z737 11),Z4922,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨(R u32 Z1582 32),Z5405,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2364 48),Z6436,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3264,Z7408,Z3264,Z3264⟩⟩,⟨⟨(R u116 Z1031 116),Z5007,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5655,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6710,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3503,(R Z7534 u118 118),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z288,Z3825,Z7772,Z288⟩,⟨(R Z1333 u10 10),Z5183,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5903,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2942,Z6894,Z2942,Z2942⟩⟩,⟨⟨(R u11 (R Z536 u3 3) 11),Z4778,(R u11 (R Z536 u3 3) 11),(R u11 (R Z536 u3 3) 11)⟩,⟨(R u21 Z1483 21),Z5293,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2300,Z6294,Z2300,Z2300⟩,⟨(R (R Z3131 u53 53) u57 57),Z7079,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4938,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1642 32),Z5480,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2407 48),Z6532,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3326,Z7441,Z3326,Z3326⟩⟩,⟨⟨Z1133,Z5035,Z1133,Z1133⟩,⟨(R u98 Z1951 98),Z5703,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z6743 u118 118),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,⟨Z3555,(R Z7557 u118 118),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3862,Z7795,(R (R Z326 u3 3) u5 5)⟩,⟨(R u11 Z1363 11),Z5212,(R u11 Z1363 11),(R u11 Z1363 11)⟩,⟨(R u98 Z2179 98),(R Z6012 u118 118),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2988,Z6951,Z2988,Z2988⟩⟩,⟨⟨Z637,Z4820,Z637,Z637⟩,⟨(R Z1517 u85 85),Z5340,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2326,Z6338,Z2326,Z2326⟩,⟨Z3175,Z7121,Z3175,Z3175⟩⟩,⟨⟨(R Z904 u17 17),Z4957,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u96 Z1658 96),Z5533,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2457 48),Z6598,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3385,Z7471,Z3385,Z3385⟩⟩,⟨⟨Z1167,Z5064,Z1167,Z1167⟩,⟨Z1999,Z5741,Z1999,Z1999⟩,⟨(R u50 Z2753 50),Z6797,(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3620,Z7598,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3649,(R Z7607 u118 118),(R u1 Z36 1)⟩,⟨(R Z1195 u85 85),Z5069,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2009,Z5746,Z2009,Z2009⟩,⟨Z2796,Z6803,Z2796,Z2796⟩⟩,⟨⟨(R u67 Z344 67),Z3869,Z7801,(R u67 Z344 67)⟩,⟨(R u11 Z1374 11),Z5221,(R u11 Z1374 11),(R u11 Z1374 11)⟩,⟨(R u11 Z2193 11),Z6032,(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨(R Z2997 u114 114),Z6957,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z647,Z4848,Z647,Z647⟩,⟨(R u32 Z1522 32),Z5347,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2331,Z6348,Z2331,Z2331⟩,⟨Z3184,Z7127,Z3184,Z3184⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4968,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5540,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2466 48),Z6614,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3395,(R Z7481 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z156,Z3699,(R Z7700 u118 118),Z156⟩,⟨(R u96 Z1238 96),Z5100,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2029,Z5825,Z2029,Z2029⟩,⟨Z2829,Z6838,Z2829,Z2829⟩⟩,⟨⟨Z405,Z3886,Z7829,Z405⟩,⟨(R Z1411 u75 75),Z5253,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2232,Z6088,Z2232,Z2232⟩,⟨Z3042,Z7002,Z3042,Z3042⟩⟩,⟨⟨(R Z697 u10 10),Z4904,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1560 96),Z5374,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2347,Z6400,Z2347,Z2347⟩,⟨Z3248,Z7167,Z3248,Z3248⟩⟩,⟨⟨(R Z1014 u52 52),Z4993,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u98 Z1846 98),Z5581,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u112 Z2485 112),(R Z6676 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3451,Z7500,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z247,Z3761,(R Z7723 u118 118),Z247⟩,⟨(R (R Z1301 u73 73) u81 81),Z5142,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2076 112),Z5860,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2890 u118 118),(R Z6875 u118 118),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u11 Z513 11),Z4761,(R u11 Z513 11),(R u11 Z513 11)⟩,⟨(R u96 Z1450 96),Z5271,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2269 112),Z6144,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u116 Z3086 116),(R Z7029 u118 118),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z748,Z4927,Z748,Z748⟩,⟨(R u96 Z1603 96),Z5423,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2385 112),Z6448,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7415,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5017,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1911,Z5671,Z1911,Z1911⟩,⟨(R u113 Z2615 113),Z6720,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3514,Z7539,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3830,Z7779,(R (R Z296 u66 66) u69 69)⟩,⟨(R u74 Z1341 74),Z5193,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R Z2159 u10 10),Z5956,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u50 Z2960 50),Z6900,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨(R u74 Z606 74),Z4783,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1498,Z5306,Z1498,Z1498⟩,⟨Z2308,Z6308,Z2308,Z2308⟩,⟨Z3146,Z7088,Z3146,Z3146⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4943,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1647 96),Z5501,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2429 112),(R Z6582 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3335,(R Z7456 u118 118),Z3335,Z3335⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5049,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u98 Z1963 98),Z5712,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 Z2719 113),Z6779,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3564,Z7562,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3658,Z7615,(R u67 (R u65 Z115 65) 67)⟩,⟨Z1199,Z5074,Z1199,Z1199⟩,⟨Z2016,Z5750,Z2016,Z2016⟩,⟨(R Z2811 u53 53),Z6809,(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z354,Z3873,(R Z7810 u118 118),Z354⟩,⟨(R u11 Z1379 11),Z5227,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨Z2203,Z6045,Z2203,Z2203⟩,⟨Z3006,(R Z6966 u118 118),Z3006,Z3006⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4868,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1532 32),Z5355,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2335,Z6367,Z2335,Z2335⟩,⟨Z3207,Z7142,Z3207,Z3207⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4972,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5561,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2473 112),Z6624,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3425,Z7485,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z161,Z3706,Z7704,Z161⟩,⟨(R u96 Z1245 96),Z5110,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),Z5831,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2834,Z6852,Z2834,Z2834⟩⟩,⟨⟨(R u1 Z423 1),Z4740,(R Z7843 u118 118),(R u1 Z423 1)⟩,⟨(R u32 Z1419 32),Z5258,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2239 u75 75),Z6110,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3047,Z7007,Z3047,Z3047⟩⟩,⟨⟨Z706,Z4910,Z706,Z706⟩,⟨(R u32 Z1574 32),Z5379,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2351 48),Z6418,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3254,Z7398,Z3254,Z3254⟩⟩,⟨⟨(R u116 Z1019 116),Z4997,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u98 Z1857 98),Z5585,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2515 113),(R Z6686 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3456,(R Z7517 u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z263,Z3810,Z7727,Z263⟩,⟨(R (R Z1306 u73 73) u81 81),Z5146,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R Z2105 u33 33),Z5865,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u113 Z2928 113),Z6880,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u11 Z519 11),Z4766,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u96 Z1457 96),Z5279,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2279 112),Z6156,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3105,Z7034,Z3105,Z3105⟩⟩,⟨⟨Z770,Z4931,Z770,Z770⟩,⟨(R u96 Z1607 96),Z5448,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2389 112),Z6506,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3319,Z7420,Z3319,Z3319⟩⟩,⟨⟨(R u21 Z1099 21),Z5021,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5684,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u116 Z2662 116),Z6728,(R u116 Z2662 116),(R u116 Z2662 116)⟩,⟨Z3522,Z7544,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z308,Z3854,(R Z7788 u118 118),Z308⟩,⟨(R u74 Z1349 74),Z5198,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u98 Z2167 98),Z5974,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u50 Z2964 50),Z6937,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z622,Z4805,Z622,Z622⟩,⟨Z1505,Z5310,Z1505,Z1505⟩,⟨Z2313,Z6320,Z2313,Z2313⟩,⟨Z3153,Z7093,Z3153,Z3153⟩⟩,⟨⟨Z895,Z4947,Z895,Z895⟩,⟨(R u96 Z1651 96),Z5519,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2433 112),Z6589,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3341,Z7460,Z3341,Z3341⟩⟩,⟨⟨(R u21 Z1149 21),Z5057,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1978,Z5726,Z1978,Z1978⟩,⟨(R u50 Z2746 50),Z6786,(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3613,Z7566,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3666,(R Z7624 u118 118),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u32 Z1216 32),Z5078,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2020,Z5801,Z2020,Z2020⟩,⟨Z2816,Z6816,Z2816,Z2816⟩⟩,⟨⟨Z377,Z3877,Z7816,Z377⟩,⟨Z1395,Z5233,Z1395,Z1395⟩,⟨(R u11 Z2209 11),Z6050,(R u11 Z2209 11),(R u11 Z2209 11)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6983,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4878,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1546 96),Z5360,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2339,Z6374,Z2339,Z2339⟩,⟨Z3222,(R Z7153 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u67 Z968 67),Z4977,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u67 Z1798 67),Z5565,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u112 Z2477 112),(R Z6636 u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3434,Z7490,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3716,Z7709,(R u67 Z173 67)⟩,⟨(R Z1275 u17 17),Z5127,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨(R u112 Z2061 112),Z5836,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2838,(R Z6858 u118 118),Z2838,Z2838⟩⟩,⟨⟨(R u74 Z498 74),Z4746,(R Z7847 u118 118),(R u74 Z498 74)⟩,⟨(R u32 Z1426 32),Z5262,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2243 48),Z6120,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3051,Z7013,Z3051,Z3051⟩⟩,⟨⟨Z724,Z4915,Z724,Z724⟩,⟨(R u32 Z1579 32),Z5394,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2361 48),(R Z6430 u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3260,Z7404,Z3260,Z3260⟩⟩,⟨⟨(R u116 Z1028 116),Z5002,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1871,Z5607,Z1871,Z1871⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6700,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3495,Z7521,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3821,Z7731,(R Z270 u5 5)⟩,⟨Z1316,Z5164,Z1316,Z1316⟩,⟨Z2110,Z5872,Z2110,Z2110⟩,⟨(R u113 Z2936 113),Z6887,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u11 Z531 11),Z4773,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u21 Z1475 21),Z5289,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u112 Z2286 112),Z6164,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3121,Z7075,Z3121,Z3121⟩⟩,⟨⟨Z774,Z4935,Z774,Z774⟩,⟨(R u32 Z1628 32),Z5462,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2403 48),Z6524,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3323,Z7436,Z3323,Z3323⟩⟩,⟨⟨(R u21 Z1105 21),Z5031,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1934,Z5694,Z1934,Z1934⟩,⟨(R u116 Z2673 116),Z6737,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3530,Z7549,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3859,Z7792,(R (R Z321 u3 3) u5 5)⟩,⟨Z1355,Z5205,Z1355,Z1355⟩,⟨(R u74 Z2172 74),Z5996,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2979,Z6946,Z2979,Z2979⟩⟩,⟨⟨Z630,Z4812,Z630,Z630⟩,⟨(R Z1514 u85 85),Z5327,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2317,(R Z6332 u118 118),Z2317,Z2317⟩,⟨Z3157,Z7104,Z3157,Z3157⟩⟩,⟨⟨(R u50 Z901 50),Z4951,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u96 Z1655 96),Z5526,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2437 112),Z6594,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3375,Z7466,Z3375,Z3375⟩⟩,⟨⟨(R u21 Z1161 21),Z5061,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1992,Z5731,Z1992,Z1992⟩,⟨Z2750,Z6792,Z2750,Z2750⟩,⟨Z3617,Z7585,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3675,Z7630,Z152⟩,⟨(R u96 Z1229 96),Z5085,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2025,Z5815,Z2025,Z2025⟩,⟨Z2822,(R Z6834 u118 118),Z2822,Z2822⟩⟩,⟨⟨Z383,Z3881,(R Z7825 u118 118),Z383⟩,⟨(R Z1407 u75 75),Z5239,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨Z2223,Z6066,Z2223,Z2223⟩,⟨Z3032,Z6989,Z3032,Z3032⟩⟩,⟨⟨(R Z692 u10 10),Z4896,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1556 96),Z5366,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2343,Z6388,Z2343,Z2343⟩,⟨Z3233,(R Z7163 u118 118),Z3233,Z3233⟩⟩,⟨⟨(R u67 Z982 67),Z4983,(R u67 Z982 67),(R u67 Z982 67)⟩,⟨Z1818,Z5576,Z1818,Z1818⟩,⟨(R u112 Z2481 112),Z6644,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3443,(R Z7496 u118 118),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3756,Z7714,(R u67 Z177 67)⟩,⟨Z1281,Z5138,Z1281,Z1281⟩,⟨(R u112 Z2070 112),Z5856,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2865 u52 52),Z6865,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4755,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1440 96),Z5266,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2255 48),Z6136,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3075,Z7020,Z3075,Z3075⟩⟩,⟨⟨Z739,Z4923,Z739,Z739⟩,⟨(R u96 Z1599 96),Z5407,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2375 112),Z6440,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7409,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1036,Z5013,Z1036,Z1036⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5657,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6712,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3505,Z7535,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z289,Z3826,Z7773,Z289⟩,⟨Z1335,Z5184,Z1335,Z1335⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z5934 u118 118),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2946,(R Z6896 u118 118),Z2946,Z2946⟩⟩,⟨⟨(R u11 (R Z538 u3 3) 11),Z4779,(R u11 (R Z538 u3 3) 11),(R u11 (R Z538 u3 3) 11)⟩,⟨(R u21 Z1484 21),Z5298,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2301,Z6296,Z2301,Z2301⟩,⟨Z3132,Z7082,Z3132,Z3132⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4939,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1643 96),Z5484,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2409 48),Z6570,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3327,Z7442,Z3327,Z3327⟩⟩,⟨⟨Z1138,Z5036,Z1138,Z1138⟩,⟨Z1954,Z5704,Z1954,Z1954⟩,⟨(R u116 (R Z2677 u114 114) 116),Z6744,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,⟨Z3557,(R Z7558 u118 118),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3863,Z7796,(R u67 Z331 67)⟩,⟨(R u11 Z1368 11),Z5213,(R u11 Z1368 11),(R u11 Z1368 11)⟩,⟨(R u98 (R u74 Z2180 74) 98),Z6020,(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,⟨Z2991,Z6952,Z2991,Z2991⟩⟩,⟨⟨(R Z639 u5 5),Z4822,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1518 u85 85),Z5342,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2327,Z6340,Z2327,Z2327⟩,⟨Z3176,(R Z7123 u118 118),Z3176,Z3176⟩⟩,⟨⟨Z920,Z4958,Z920,Z920⟩,⟨(R u98 Z1749 98),Z5534,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2458 48),Z6600,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3388,Z7472,Z3388,Z3388⟩⟩,⟨⟨Z1181,Z5065,Z1181,Z1181⟩,⟨Z2001,Z5742,Z2001,Z2001⟩,⟨Z2754,Z6798,Z2754,Z2754⟩,⟨Z3642,(R Z7600 u118 118),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3651,Z7609,(R u1 Z38 1)⟩,⟨(R Z1196 u85 85),Z5070,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2010,Z5747,Z2010,Z2010⟩,⟨Z2797,Z6804,Z2797,Z2797⟩⟩,⟨⟨(R u67 Z345 67),Z3870,Z7802,(R u67 Z345 67)⟩,⟨Z1375,Z5223,Z1375,Z1375⟩,⟨(R u11 Z2198 11),Z6042,(R u11 Z2198 11),(R u11 Z2198 11)⟩,⟨(R Z2998 u114 114),Z6958,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z648,Z4854,Z648,Z648⟩,⟨(R u32 Z1523 32),Z5349,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2332,Z6352,Z2332,Z2332⟩,⟨Z3190,Z7137,Z3190,Z3190⟩⟩,⟨⟨Z936,Z4969,Z936,Z936⟩,⟨Z1765,Z5541,Z1765,Z1765⟩,⟨(R u48 Z2467 48),Z6616,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3397,(R Z7482 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z158,Z3701,Z7701,Z158⟩,⟨(R u96 Z1241 96),Z5101,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2038 48),Z5826,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2830,Z6848,Z2830,Z2830⟩⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z4733,Z7830,(R u11 (R u1 Z417 1) 11)⟩,⟨(R Z1412 u75 75),Z5254,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2236,Z6092,Z2236,Z2236⟩,⟨Z3043,(R Z7004 u118 118),Z3043,Z3043⟩⟩,⟨⟨(R u74 Z702 74),Z4905,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1561 96),Z5375,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2348,Z6408,Z2348,Z2348⟩,⟨Z3249,Z7168,Z3249,Z3249⟩⟩,⟨⟨(R Z1015 u52 52),Z4994,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z5582,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u112 Z2487 112),(R Z6680 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3452,Z7513,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z258,Z3762,(R Z7724 u118 118),Z258⟩,⟨(R Z1302 u81 81),Z5143,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2083,Z5861,Z2083,Z2083⟩,⟨(R u113 Z2921 113),(R Z6876 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u11 Z515 11),Z4762,(R u11 Z515 11),(R u11 Z515 11)⟩,⟨(R u96 Z1451 96),Z5272,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2273 112),(R Z6150 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u116 Z3087 116),(R Z7030 u118 118),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z764,Z4928,Z764,Z764⟩,⟨(R u96 Z1604 96),Z5427,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2386 112),Z6498,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7416,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5018,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5679,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2616 113),Z6722,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3517,(R Z7541 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3831,Z7780,(R (R Z298 u66 66) u69 69)⟩,⟨Z1342,Z5195,Z1342,Z1342⟩,⟨(R (R Z2161 u10 10) u34 34),Z5958,(R (R Z2161 u10 10) u34 34),(R (R Z2161 u10 10) u34 34)⟩,⟨(R u50 Z2961 50),Z6932,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R Z616 u75 75),Z4801,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1499,Z5307,Z1499,Z1499⟩,⟨Z2310,Z6314,Z2310,Z2310⟩,⟨Z3150,(R Z7090 u118 118),Z3150,Z3150⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4944,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1648 96),Z5502,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2430 112),(R Z6584 u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3337,Z7457,Z3337,Z3337⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5053,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u98 Z1968 98),Z5720,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2724 113),Z6782,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3566,Z7563,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3661,Z7616,(R u67 (R u65 Z117 65) 67)⟩,⟨(R Z1200 u85 85),Z5075,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2017,Z5751,Z2017,Z2017⟩,⟨(R Z2812 u51 51),Z6811,(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨Z359,Z3874,(R Z7811 u118 118),Z359⟩,⟨(R u11 Z1380 11),Z5230,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R u11 Z2204 11),Z6046,(R u11 Z2204 11),(R u11 Z2204 11)⟩,⟨Z3009,Z6967,Z3009,Z3009⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4870,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1533 32),Z5356,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2336,Z6368,Z2336,Z2336⟩,⟨(R Z3208 u118 118),Z7144,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4973,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5562,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z6626,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3427,Z7486,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3708,Z7705,(R Z163 u3 3)⟩,⟨(R u96 Z1247 96),Z5111,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),Z5832,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2835,Z6853,Z2835,Z2835⟩⟩,⟨⟨(R u1 Z424 1),Z4742,(R Z7844 u118 118),(R u1 Z424 1)⟩,⟨(R u32 Z1420 32),Z5259,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2240 u75 75),Z6114,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3048,Z7008,Z3048,Z3048⟩⟩,⟨⟨(R u74 Z714 74),Z4911,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1575 32),Z5380,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2352 48),Z6420,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3256,Z7400,Z3256,Z3256⟩⟩,⟨⟨(R u116 Z1022 116),Z4999,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 (R u98 Z1858 98) 116),Z5586,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R Z6688 u118 118),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3460,Z7518,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z265,Z3816,Z7728,Z265⟩,⟨Z1307,Z5147,Z1307,Z1307⟩,⟨(R (R Z2107 u33 33) u57 57),Z5869,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨(R u113 Z2930 113),Z6882,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u11 Z522 11),Z4767,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u96 Z1458 96),Z5284,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2280 112),Z6158,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3108,Z7035,Z3108,Z3108⟩⟩,⟨⟨(R Z771 u75 75),Z4932,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1608 96),Z5453,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2390 112),(R Z6516 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3320,Z7421,Z3320,Z3320⟩⟩,⟨⟨(R u21 Z1101 21),Z5028,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1924,Z5686,Z1924,Z1924⟩,⟨(R u116 Z2664 116),Z6729,(R u116 Z2664 116),(R u116 Z2664 116)⟩,⟨Z3524,Z7545,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z309,Z3855,(R Z7789 u118 118),Z309⟩,⟨(R u74 Z1350 74),Z5199,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2169 74),Z5978,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2965,Z6939,Z2965,Z2965⟩⟩,⟨⟨Z624,Z4807,Z624,Z624⟩,⟨Z1508,Z5312,Z1508,Z1508⟩,⟨Z2314,Z6322,Z2314,Z2314⟩,⟨Z3154,Z7094,Z3154,Z3154⟩⟩,⟨⟨(R u50 Z896 50),Z4948,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1652 96),Z5521,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),Z6591,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3351,Z7461,Z3351,Z3351⟩⟩,⟨⟨(R u21 Z1151 21),Z5058,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1981,Z5727,Z1981,Z1981⟩,⟨(R u50 Z2747 50),(R Z6788 u118 118),(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3614,Z7579,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3668,(R Z7625 u118 118),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u32 Z1218 32),Z5080,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2021,Z5807,Z2021,Z2021⟩,⟨Z2817,Z6830,Z2817,Z2817⟩⟩,⟨⟨Z378,Z3878,Z7817,Z378⟩,⟨Z1397,Z5234,Z1397,Z1397⟩,⟨Z2210,Z6058,Z2210,Z2210⟩,⟨Z3028,Z6985,Z3028,Z3028⟩⟩,⟨⟨Z671,Z4882,Z671,Z671⟩,⟨(R u96 Z1547 96),Z5362,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2340,Z6376,Z2340,Z2340⟩,⟨Z3223,Z7154,Z3223,Z3223⟩⟩,⟨⟨(R u67 Z970 67),Z4978,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u67 Z1800 67),Z5573,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u112 Z2478 112),Z6638,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3436,Z7492,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3733,Z7710,(R u67 Z174 67)⟩,⟨(R (R Z1278 u17 17) u57 57),Z5132,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u112 Z2064 112),Z5837,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2839,Z6859,Z2839,Z2839⟩⟩,⟨⟨(R u74 Z501 74),Z4751,(R Z7848 u118 118),(R u74 Z501 74)⟩,⟨(R u32 Z1430 32),Z5263,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2248 48),Z6126,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3052,(R Z7017 u118 118),Z3052,Z3052⟩⟩,⟨⟨(R u11 Z735 11),Z4916,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨(R u32 Z1580 32),Z5397,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2362 48),(R Z6432 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3261,(R Z7406 u118 118),Z3261,Z3261⟩⟩,⟨⟨Z1029,Z5004,Z1029,Z1029⟩,⟨Z1873,Z5624,Z1873,Z1873⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6704,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3500,Z7531,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3823,Z7769,(R Z272 u5 5)⟩,⟨(R Z1328 u10 10),Z5167,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2130 u97 97),Z5883,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2937 113),Z6890,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u11 (R Z533 u3 3) 11),Z4775,(R u11 (R Z533 u3 3) 11),(R u11 (R Z533 u3 3) 11)⟩,⟨(R u21 Z1477 21),Z5290,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2287 112),Z6166,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7077 u118 118),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z775 u75 75),Z4936,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1635 32),Z5473,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2404 48),Z6526,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3324,Z7437,Z3324,Z3324⟩⟩,⟨⟨Z1114,Z5033,Z1114,Z1114⟩,⟨(R Z1946 u34 34),Z5696,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u116 Z2674 116),Z6739,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3531,Z7550,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3860,Z7793,(R (R Z322 u3 3) u5 5)⟩,⟨Z1360,Z5206,Z1360,Z1360⟩,⟨(R u98 Z2176 98),Z6002,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2984,Z6948,Z2984,Z2984⟩⟩,⟨⟨Z631,Z4814,Z631,Z631⟩,⟨Z1515,Z5328,Z1515,Z1515⟩,⟨Z2318,Z6334,Z2318,Z2318⟩,⟨Z3158,Z7119,Z3158,Z3158⟩⟩,⟨⟨(R u50 Z902 50),Z4952,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u96 Z1656 96),Z5529,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2453,Z6595,Z2453,Z2453⟩,⟨Z3378,(R Z7469 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u21 Z1162 21),Z5062,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1993,Z5733,Z1993,Z1993⟩,⟨(R u50 Z2751 50),Z6793,(R u50 Z2751 50),(R u50 Z2751 50)⟩,⟨Z3618,Z7586,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3677,Z7631,Z153⟩,⟨(R u96 Z1232 96),Z5087,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2026,Z5816,Z2026,Z2026⟩,⟨Z2823,Z6835,Z2823,Z2823⟩⟩,⟨⟨Z401,Z3883,(R Z7826 u118 118),Z401⟩,⟨Z1408,Z5242,Z1408,Z1408⟩,⟨Z2226,Z6074,Z2226,Z2226⟩,⟨Z3035,Z6990,Z3035,Z3035⟩⟩,⟨⟨(R Z693 u10 10),Z4897,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1557 96),Z5367,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2344,Z6392,Z2344,Z2344⟩,⟨Z3234,(R Z7164 u118 118),Z3234,Z3234⟩⟩,⟨⟨(R Z984 u81 81),Z4985,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1843 u52 52),Z5578,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2482 112),Z6646,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3445,Z7497,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z186,Z3758,Z7715,Z186⟩,⟨Z1284,Z5139,Z1284,Z1284⟩,⟨(R u112 Z2071 112),Z5857,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2866 u52 52),Z6866,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4756,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1444 96),Z5267,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2259 48),Z6138,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3077 u52 52),Z7021,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u11 Z741 11),Z4924,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R u96 Z1600 96),Z5414,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2376 112),Z6442,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7410,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u21 Z1044 21),Z5014,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1899,Z5658,Z1899,Z1899⟩,⟨(R u113 Z2612 113),Z6713,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3506,Z7536,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z293,Z3827,Z7775,Z293⟩,⟨(R u74 Z1336 74),Z5185,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R (R Z2135 u73 73) u97 97),Z5938,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u50 Z2957 50),Z6897,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z565,Z4780,Z565,Z565⟩,⟨Z1485,Z5303,Z1485,Z1485⟩,⟨Z2305,Z6298,Z2305,Z2305⟩,⟨Z3133,Z7084,Z3133,Z3133⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4940,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1644 96),Z5487,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2410 48),Z6572,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3328,Z7443,Z3328,Z3328⟩⟩,⟨⟨(R Z1142 u85 85),Z5042,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u98 Z1955 98),Z5705,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u116 (R Z2678 u114 114) 116),Z6745,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,⟨Z3559,(R Z7559 u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3864,(R Z7798 u118 118),(R u67 Z332 67)⟩,⟨(R u11 Z1370 11),Z5216,(R u11 Z1370 11),(R u11 Z1370 11)⟩,⟨(R u98 (R u74 Z2182 74) 98),Z6022,(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,⟨(R Z2993 u114 114),(R Z6954 u118 118),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z640 u5 5),Z4825,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1519,Z5344,Z1519,Z1519⟩,⟨Z2328,Z6342,Z2328,Z2328⟩,⟨Z3177,Z7124,Z3177,Z3177⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4960,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5537,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2461 48),Z6602,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3392,Z7473,Z3392,Z3392⟩⟩,⟨⟨Z1192,Z5066,Z1192,Z1192⟩,⟨Z2002,Z5743,Z2002,Z2002⟩,⟨(R Z2758 u53 53),Z6799,(R Z2758 u53 53),(R Z2758 u53 53)⟩,⟨Z3644,Z7601,Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36679 ok36679)
