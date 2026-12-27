import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s23959 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 9371729694952907980816) (lf 1106053) (lf 1106053)) (node (lf 61026184060967) (lf 9372062999808240975958) (lf 61026184060967) (lf 61026184060967)) (node (lf 16174948557) (lf 6051225688587089690638) (lf 16174948557) (lf 16174948557)) (lf 136905641074869)) (node (node (lf 95118293082253) (lf 7822176177757792567324) (lf 95118293082253) (lf 95118293082253)) (node (lf 16577454263) (lf 891801246972297238) (lf 16577454263) (lf 16577454263)) (node (lf 8120901717) (lf 1098989367538040852) (lf 8120901717) (lf 8120901717)) (lf 16980599029)) (node (node (lf 1237015) (lf 9297942731852075089960) (lf 1237015) (lf 1237015)) (node (lf 17114325151) (lf 1157559260625666158) (lf 17114325151) (lf 17114325151)) (node (lf 6376054863) (lf 9224281848650087874586) (lf 6376054863) (lf 6376054863)) (lf 3473695)) (node (node (lf 122606218076311) (lf 9372080992216517935150) (lf 122606218076311) (lf 122606218076311)) (node (lf 129207314800843) (lf 1107962482066096140) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355549855912) (lf 1126034055449444394) (lf 136355549855912) (lf 136355549855912)) (lf 3244399))) (node (node (node (lf 13355835527) (lf 9298122862643030704144) (lf 13355835527) (lf 13355835527)) (node (lf 3288719401) (lf 1157533965012746248) (lf 3288719401) (lf 3288719401)) (node (lf 981902380739747986) (lf 7748380186566983991310) (lf 981902380739747986) (lf 981902380739747986)) (lf 136905775308983)) (node (node (lf 5301854223) (lf 7896107269240841109532) (lf 5301854223) (lf 5301854223)) (node (lf 12416639145) (lf 1157562553523453978) (lf 12416639145) (lf 12416639145)) (node (lf 52232909905995) (lf 9002758787979561713686) (lf 52232909905995) (lf 52232909905995)) (lf 9445881521099733975230)) (node (node (lf 6715326495144419672198) (lf 8855392010868080934952) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1515681) (lf 7453124191697502322696) (lf 1515681) (lf 1515681)) (node (lf 778333) (lf 1071946878649974820) (lf 778333) (lf 778333)) (lf 3359031)) (node (node (lf 1351717) (lf 9298113876334496874550) (lf 1351717) (lf 1351717)) (node (lf 121509793849485) (lf 6125057699778824273932) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980222125) (lf 9076897078030818508882) (lf 16980222125) (lf 16980222125)) (lf 3449251))) (node (node (node (lf 92919001325703) (lf 7895963151853741735960) (lf 92919001325703) (lf 92919001325703)) (node (lf 16174686353) (lf 891801246301208588) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 8781559984283183562766) (lf 1761367) (lf 1761367)) (lf 16712130777)) (node (node (lf 927837191354318991) (lf 6715371534432717832222) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16845856923) (lf 1157555957258895398) (lf 16845856923) (lf 16845856923)) (node (lf 122610245001371) (lf 9002956946363166375958) (lf 122610245001371) (lf 122610245001371)) (lf 3449251)) (node (node (lf 2080612379) (lf 9372026947921477763116) (lf 2080612379) (lf 2080612379)) (node (lf 179225630408775) (lf 7453223270889304653832) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105565) (lf 891803990382428198) (lf 2105565) (lf 2105565)) (lf 3408201)) (node (node (lf 1035927981531660455) (lf 9371909862027747311674) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 61029271330887) (lf 945832893065019404) (lf 61029271330887) (lf 61029271330887)) (lf 140203773485231) (lf 3539327))) (node (node (node (lf 221197) (lf 9150548914451132366872) (lf 221197) (lf 221197)) (node (lf 16443220149) (lf 1157536164438687758) (lf 16443220149) (lf 16443220149)) (node (lf 135804116164759) (lf 1125984577425457172) (lf 135804116164759) (lf 135804116164759)) (lf 140204578791643)) (node (node (lf 7674566190327676371080) (lf 8855256897381701435422) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4228341791) (lf 909835987185123398) (lf 4228341791) (lf 4228341791)) (node (lf 8389369933) (lf 891797393312661530) (lf 8389369933) (lf 8389369933)) (lf 3195157)) (node (node (lf 15944730714125) (lf 7822347324439237607470) (lf 15944730714125) (lf 15944730714125)) (node (lf 12101460473106039095304) (lf 639588114242846732) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1892519) (lf 909835981346619434) (lf 1892519) (lf 1892519)) (lf 3391829)) (node (node (lf 11879653513) (lf 8855392031758801862734) (lf 11879653513) (lf 11879653513)) (node (lf 8781650092566125265038) (lf 9002956940865608237068) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16846332147) (lf 8855139796094808195088)))) (node (node (node (node (lf 9463472261) (lf 9297978747454954586128) (lf 9463472261) (lf 9463472261)) (node (lf 61026049810447) (lf 9372063014101892137072) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728595) (lf 7453178238191565750286) (lf 1728595) (lf 1728595)) (lf 1117027414004367540)) (node (node (lf 112711552966797) (lf 7600842270470639566876) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802505322663) (lf 1157555956185153558) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901657) (lf 693636808805924886) (lf 8120901657) (lf 8120901657)) (lf 16980549821)) (node (node (lf 47832447049751) (lf 8855256902879259574312) (lf 47832447049751) (lf 47832447049751)) (node (lf 1056817) (lf 1157562559563251828) (lf 1056817) (lf 1056817)) (node (lf 6375989279) (lf 9003083049351756234778) (lf 6375989279) (lf 6375989279)) (lf 3211559)) (node (node (lf 7010483411371519295630) (lf 9372026952319524274228) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 128657491853515) (lf 7305586270103599759372) (lf 128657491853515) (lf 128657491853515)) (node (lf 1958123) (lf 9076707920249398837318) (lf 1958123) (lf 1958123)) (lf 3441009))) (node (node (node (lf 7305658333200028598407) (lf 9372080975723843518480) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7583703085) (lf 1157555955245629448) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 909805195020812302) (lf 1744981) (lf 1744981)) (lf 9372063017957968363734)) (node (node (lf 96216999387271) (lf 7822347314543632957468) (lf 96216999387271) (lf 96216999387271)) (node (lf 16711622837) (lf 1157533966891794468) (lf 16711622837) (lf 16711622837)) (node (lf 67626072694811) (lf 945838390623158294) (lf 67626072694811) (lf 67626072694811)) (lf 1056895)) (node (node (lf 7896026205551489900678) (lf 9298122875837170237480) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2105505) (lf 945830694041583624) (lf 2105505) (lf 2105505)) (node (lf 1056861) (lf 7453376408669798318116) (lf 1056861) (lf 1056861)) (lf 3408193)) (node (node (lf 94569275629700) (lf 9298122883533751631926) (lf 94569275629700) (lf 94569275629700)) (node (lf 14027432077) (lf 7748371178268217606156) (lf 14027432077) (lf 14027432077)) (lf 138554170245292) (lf 3195259))) (node (node (node (lf 110510650499205) (lf 8855220865286147522584) (lf 110510650499205) (lf 110510650499205)) (node (lf 12550840467) (lf 1157540562351046668) (lf 12550840467) (lf 12550840467)) (node (lf 65427317907479) (lf 738672804676943892) (lf 65427317907479) (lf 65427317907479)) (lf 9445854497302812229816)) (node (node (lf 26939175854093) (lf 8855193846986918133790) (lf 26939175854093) (lf 26939175854093)) (node (lf 8389107765) (lf 1157562554328760358) (lf 8389107765) (lf 8389107765)) (node (lf 138003407855771) (lf 7305649328194964455450) (lf 138003407855771) (lf 138003407855771)) (lf 3383707)) (node (node (lf 50031738740763) (lf 7600878309163263246382) (lf 50031738740763) (lf 50031738740763)) (node (lf 127007486189767) (lf 891787497708011528) (lf 127007486189767) (lf 127007486189767)) (node (lf 1777825) (lf 1107976775717437478) (lf 1777825) (lf 1777825)) (lf 3539273)) (node (node (lf 1384489) (lf 9298086864632337252424) (lf 1384489) (lf 1384489)) (node (lf 114912858300559) (lf 1125976880844193804) (lf 114912858300559) (lf 114912858300559)) (lf 9372026984762366017710) (lf 7379382255796850196496))) (node (node (node (lf 352271) (lf 9298239960631389061144) (lf 352271) (lf 352271)) (node (lf 31339772698647) (lf 1157562552718147598) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 909818389160312852) (lf 135804116066455) (lf 135804116066455)) (lf 9372081034555501134042)) (node (node (lf 10403111059) (lf 7822347315643144585246) (lf 10403111059) (lf 10403111059)) (node (lf 4228243487) (lf 1157559257941311558) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 1098962979258712090) (lf 14832853197) (lf 14832853197)) (lf 3293463)) (node (node (lf 85837127663781805736280076) (lf 9298086850338686091310) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1646791) (lf 639588115719241740) (lf 1646791) (lf 1646791)) (node (lf 16577781959) (lf 1107994367903711274) (lf 16577781959) (lf 16577781959)) (lf 3539285)) (node (node (lf 24741897609229) (lf 9371927887421373104206) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965263) (lf 9224470992137856385036) (lf 7583965263) (lf 7583965263)) (lf 16577880275) (lf 7895918111459421437968)))) (node (node (node (node (lf 1155205) (lf 9298059812248247402512) (lf 1155205) (lf 1155205)) (node (lf 131403384938639) (lf 1157502079175065608) (lf 131403384938639) (lf 131403384938639)) (node (lf 185823237144659) (lf 7305649321597894688782) (lf 185823237144659) (lf 185823237144659)) (lf 69827109511255)) (node (node (lf 918828892453707908) (lf 7822239228152575868956) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3825655849) (lf 88521021145114) (lf 3825655849) (lf 3825655849)) (node (lf 14564384921) (lf 738672805079711766) (lf 14564384921) (lf 14564384921)) (lf 69827243729007)) (node (node (lf 87421443301523) (lf 7896107275837910876200) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564849) (lf 6051162634893771505672) (lf 1564849) (lf 1564849)) (node (lf 17114587355) (lf 7305658340891777351716) (lf 17114587355) (lf 17114587355)) (lf 3326247)) (node (node (lf 270367) (lf 9371864823832450269238) (lf 270367) (lf 270367)) (node (lf 1495245659191222284) (lf 6125012663782550487052) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16040943819) (lf 8781596046065551425610) (lf 16040943819) (lf 16040943819)) (lf 3539313))) (node (node (node (lf 40134926016521) (lf 8855139800492854706200) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702701) (lf 141296639574028) (lf 11879702701) (lf 11879702701)) (node (lf 14564368595) (lf 1107963581577904142) (lf 14564368595) (lf 14564368595)) (lf 9372063017957162926262)) (node (node (lf 113811198713999) (lf 8855392004271011168284) (lf 113811198713999) (lf 113811198713999)) (node (lf 1531963) (lf 1157560355171254308) (lf 1531963) (lf 1531963)) (node (lf 138003542139091) (lf 1125982378402332694) (lf 138003542139091) (lf 138003542139091)) (lf 2105597)) (node (node (lf 84628054252200188107210772) (lf 9372026945722454507560) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 14295834757) (lf 693629112224530440) (lf 14295834757) (lf 14295834757)) (node (lf 106390194915959185433296928) (lf 9224263839749136498724) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3547567)) (node (node (lf 30239724216359) (lf 9372062982216054931510) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832738445) (lf 747674506776330252) (lf 14832738445) (lf 14832738445)) (lf 69826572574767) (lf 3391869))) (node (node (node (lf 110511187435657) (lf 9371765728147973521432) (lf 110511187435657) (lf 110511187435657)) (node (lf 133053390684306) (lf 141296773791758) (lf 133053390684306) (lf 133053390684306)) (node (lf 119311441748119) (lf 909809593067159572) (lf 119311441748119) (lf 119311441748119)) (lf 68727731871803)) (node (node (lf 82209907429036952849072140) (lf 6862972508620426952734) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107373) (lf 141300800765994) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675162) (lf 9224110711864247484442) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326217)) (node (node (lf 120409073885339) (lf 9371765740242601426990) (lf 120409073885339) (lf 120409073885339)) (node (lf 1035945575865450695) (lf 1107960283043020808) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1925351) (lf 9002902911963730853926) (lf 1925351) (lf 1925351)) (lf 3490125)) (node (node (lf 101716168335525) (lf 9372026963314640552008) (lf 101716168335525) (lf 101716168335525)) (node (lf 113813078204559) (lf 9076689873965052117004) (lf 113813078204559) (lf 113813078204559)) (lf 1974385) (lf 8855121781696298680336))) (node (node (node (lf 614443) (lf 6715326497336932417564) (lf 614443) (lf 614443)) (node (lf 93696104730989123407757334) (lf 141300532297748) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076770979996205891734) (lf 115454224187412) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9372076526007534436538)) (node (node (lf 14161240211) (lf 9371909846634584522782) (lf 14161240211) (lf 14161240211)) (node (lf 12819325103) (lf 945866983227408458) (lf 12819325103) (lf 12819325103)) (node (lf 16980353237) (lf 7748524308352129875994) (lf 16980353237) (lf 16980353237)) (lf 3473689)) (node (node (lf 8117414157133615939724) (lf 8855401021365870575662) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13490512009) (lf 9002650696090946486284) (lf 13490512009) (lf 13490512009)) (node (lf 16175128777) (lf 1107996566926999594) (lf 16175128777) (lf 16175128777)) (lf 3375457)) (node (node (lf 11879686285) (lf 9372081009808703979598) (lf 11879686285) (lf 11879686285)) (node (lf 7583965257) (lf 891790796242714638) (lf 7583965257) (lf 7583965257)) (lf 1990867) (lf 7600815242275805528080)))) (node (node (node (node (lf 11208302727) (lf 7896161305839299887120) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176731410574) (lf 1157507576733286408) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 118211795902611) (lf 9076536752677232869390) (lf 118211795902611) (lf 118211795902611)) (lf 1684415537923154006)) (node (node (lf 25840603766799) (lf 9371765730346996776988) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825541145) (lf 1157536165243994138) (lf 3825541145) (lf 3825541145)) (node (lf 16711885001) (lf 7305658333195195957270) (lf 16711885001) (lf 16711885001)) (lf 140204578889967)) (node (node (lf 118208171548823) (lf 7896134297435675148328) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548465) (lf 7748263089678137262088) (lf 1548465) (lf 1548465)) (node (lf 14967038111) (lf 9224119724561060380708) (lf 14967038111) (lf 14967038111)) (lf 3391789)) (node (node (lf 1319071) (lf 9298086854736732602422) (lf 1319071) (lf 1319071)) (node (lf 14832738507) (lf 7748326142271943819276) (lf 14832738507) (lf 14832738507)) (node (lf 16980467917) (lf 9003083075740035301450) (lf 16980467917) (lf 16980467917)) (lf 3309943))) (node (node (node (lf 1188989886728896521) (lf 7600770210677578252312) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879686289) (lf 1157509776025010188) (lf 11879686289) (lf 11879686289)) (node (lf 16443416787) (lf 9002902898769591320590) (lf 16443416787) (lf 16443416787)) (lf 13872528070710259286072)) (node (node (lf 113811198828687) (lf 9298239962830412316700) (lf 113811198828687) (lf 113811198828687)) (node (lf 138001394393243) (lf 1157533967026012198) (lf 138001394393243) (lf 138001394393243)) (node (lf 122610245066955) (lf 8781559988681230073878) (lf 122610245066955) (lf 122610245066955)) (lf 3252619)) (node (node (lf 972878685320454294) (lf 9371729710346070769708) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 14228717700) (lf 8781343808202534502408) (lf 14228717700) (lf 14228717700)) (node (lf 2105567) (lf 9076707901557701165092) (lf 2105567) (lf 2105567)) (lf 3260743)) (node (node (lf 100617059377319) (lf 9298086856935755857978) (lf 100617059377319) (lf 100617059377319)) (node (lf 52232104534087) (lf 9076545758776975998988) (lf 52232104534087) (lf 52232104534087)) (lf 1648379043718479918) (lf 3506557))) (node (node (node (lf 7379454317793297612932) (lf 9371864807339775852568) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 93091568025198314593222676) (lf 88520215838734) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804653068499) (lf 84665214124052) (lf 135804653068499) (lf 135804653068499)) (lf 140204713140467)) (node (node (lf 97316511015053) (lf 9371729702649489375262) (lf 97316511015053) (lf 97316511015053)) (node (lf 16980091061) (lf 141303619682346) (lf 16980091061) (lf 16980091061)) (node (lf 6241869909) (lf 7748380193164053757978) (lf 6241869909) (lf 6241869909)) (lf 3457297)) (node (node (lf 981871590655615122) (lf 9371783754641110941742) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1035945575865442438) (lf 8781559980984648679432) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 958501) (lf 9002956955159259398182) (lf 958501) (lf 958501)) (lf 3227987)) (node (node (lf 11342766217) (lf 9372026965513663807564) (lf 11342766217) (lf 11342766217)) (node (lf 131405532684431) (lf 9002920912068589207564) (lf 131405532684431) (lf 131405532684431)) (lf 1974511) (lf 6420169578360718196752))) (node (node (node (lf 24740957921293) (lf 8855148809891132719132) (lf 24740957921293) (lf 24740957921293)) (node (lf 101717107859607) (lf 747686058896179222) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 137447141097492) (lf 5973401673) (lf 5973401673)) (lf 14020102025499227619420)) (node (node (lf 46732801155093) (lf 9372062969021915398174) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292319) (lf 1157560357721391178) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 7748542322750639390746) (lf 16980353181) (lf 16980353181)) (lf 3473693)) (node (node (lf 86441664369572614550798358) (lf 9371927869829187059758) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1646729) (lf 76968632680460) (lf 1646729) (lf 1646729)) (node (lf 16712081609) (lf 1108000964973576234) (lf 16712081609) (lf 16712081609)) (lf 3490145)) (node (node (lf 12684992653) (lf 9298140915524447191126) (lf 12684992653) (lf 12684992653)) (node (lf 14027448521) (lf 1125977980355641358) (lf 14027448521) (lf 14027448521)) (lf 68727597867061) (lf 9371702673355143708688))))) (node (node (node (node (node (lf 1204357) (lf 9371756716550672252944) (lf 1204357) (lf 1204357)) (node (lf 34637770743847) (lf 9372081014206750490710) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027432081) (lf 6125012664882062114830) (lf 14027432081) (lf 14027432081)) (lf 139104664330421)) (node (node (lf 112711552868493) (lf 7895963154052764991516) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282290327) (lf 1157533965952270358) (lf 12282290327) (lf 12282290327)) (node (lf 5973385241) (lf 1108000964973576212) (lf 5973385241) (lf 5973385241)) (lf 16980599005)) (node (node (lf 30238650343447) (lf 9371729708147047514152) (lf 30238650343447) (lf 30238650343447)) (node (lf 516145) (lf 1157560360137310318) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 8781596019677272358938) (lf 8523604055) (lf 8523604055)) (lf 3490079)) (node (node (lf 122606218076303) (lf 9371765743541136310324) (lf 122606218076303) (lf 122606218076303)) (node (lf 1053962173398221003) (lf 5682272791614206427148) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 131956832010408) (lf 7748542346939895201862) (lf 131956832010408) (lf 131956832010408)) (lf 3285391))) (node (node (node (lf 11208417415) (lf 9298239956233342550032) (lf 11208417415) (lf 11208417415)) (node (lf 3288719377) (lf 909815644542287880) (lf 3288719377) (lf 3288719377)) (node (lf 1089988771796639890) (lf 9002758783581515202574) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 140204310421687)) (node (node (lf 5301985295) (lf 8855337961075482624028) (lf 5301985295) (lf 5301985295)) (node (lf 12416639129) (lf 90162772344865) (lf 12416639129) (lf 12416639129)) (node (lf 52232909840411) (lf 9076545764274534137878) (lf 52232909840411) (lf 52232909840411)) (lf 9445881521099197104318)) (node (node (lf 7895918115861830975622) (lf 9298113868637915480104) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2105529) (lf 8781289765007005958152) (lf 2105529) (lf 2105529)) (node (lf 778329) (lf 1098968476816850980) (lf 778329) (lf 778329)) (lf 3522871)) (node (node (lf 3557105701) (lf 9371900852629469298742) (lf 3557105701) (lf 3557105701)) (node (lf 13758980237) (lf 738667307521572876) (lf 13758980237) (lf 13758980237)) (lf 138554573144268) (lf 3473785))) (node (node (node (lf 110512261111943) (lf 8855193843688383250456) (lf 110512261111943) (lf 110512261111943)) (node (lf 12550856885) (lf 909815644810723340) (lf 12550856885) (lf 12550856885)) (node (lf 65426781003847) (lf 9002920913168100835342) (lf 65426781003847) (lf 65426781003847)) (lf 16712130745)) (node (node (lf 927837191354310790) (lf 7379454321087469649950) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1126004373065261210) (lf 1157559255793827878) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003676356763) (lf 9076897045045469675542) (lf 138003676356763) (lf 138003676356763)) (lf 3482023)) (node (node (lf 32437673631771) (lf 9372080991117006307372) (lf 32437673631771) (lf 32437673631771)) (node (lf 179226167279687) (lf 7305658325498614562824) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810593) (lf 909818389160345638) (lf 1810593) (lf 1810593)) (lf 3424585)) (node (node (lf 1035923583082487942) (lf 9371927876426256826426) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 61028197523471) (lf 1071933684510441484) (lf 61028197523471) (lf 61028197523471)) (lf 131407411798191) (lf 5756068777307456864272))) (node (node (node (lf 352269) (lf 9298122867041077215256) (lf 352269) (lf 352269)) (node (lf 16443154597) (lf 1157540562485264398) (lf 16443154597) (lf 16443154597)) (node (lf 135804653068487) (lf 90162772344852) (lf 135804653068487) (lf 135804653068487)) (lf 140204578791611)) (node (node (lf 7674638256168252850316) (lf 9371765731446508404766) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228309039) (lf 1157536168196784198) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 909811792090578970) (lf 6241755165) (lf 6241755165)) (lf 3162391)) (node (node (lf 33537050976269) (lf 7896134300734210031662) (lf 33537050976269) (lf 33537050976269)) (node (lf 1477229061658451976) (lf 5682236762817187397644) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16577847527) (lf 945864778902454314) (lf 16577847527) (lf 16577847527)) (lf 3424597)) (node (node (lf 6789194545579406164104) (lf 9150548944137946316878) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1712209) (lf 9076743917160580661260) (lf 1712209) (lf 1712209)) (lf 16443662547) (lf 9297861653864642740240)))) (node (node (node (node (lf 11074084997) (lf 9371765723749927010320) (lf 11074084997) (lf 11074084997)) (node (lf 61026049777679) (lf 9372081028500401651824) (lf 61026049777679) (lf 61026049777679)) (node (lf 50033618231379) (lf 8781343811501069385742) (lf 50033618231379) (lf 50033618231379)) (lf 1135041812513849524)) (node (node (lf 774704907479523460) (lf 7822203199355556839452) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 135801968320663) (lf 1107974029086474262) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 7305604289999667413014) (lf 14564384981) (lf 14564384981)) (lf 139104664395965)) (node (node (lf 1252047977422454807) (lf 9297978760649094119464) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 96718788214909369626001440) (lf 1157562559697469558) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523603999) (lf 9076870025646728658970) (lf 8523603999) (lf 8523603999)) (lf 3227943)) (node (node (lf 8191210140627843104918) (lf 9372080995515052818484) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128657491869899) (lf 7453160222693544607756) (lf 128657491869899) (lf 128657491869899)) (node (lf 2056427) (lf 9002956972751445442630) (lf 2056427) (lf 2056427)) (lf 3457393))) (node (node (node (lf 1122313) (lf 5829873772398985314328) (lf 1122313) (lf 1122313)) (node (lf 3288670225) (lf 1157559253780561928) (lf 3288670225) (lf 3288670225)) (node (lf 64327135158293) (lf 945833992576647182) (lf 64327135158293) (lf 64327135158293)) (lf 9372063017957968363702)) (node (node (lf 113809185431687) (lf 8855364982673246896156) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416524441) (lf 1157536165915082788) (lf 12416524441) (lf 12416524441)) (node (lf 67626072629275) (lf 1071939182068580374) (lf 67626072629275) (lf 67626072629275)) (lf 1056893)) (node (node (lf 7896026205551422750854) (lf 9371909852132142661672) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9445588753034933305504) (lf 5682272789415183171592) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 729169) (lf 7748524313849688014884) (lf 729169) (lf 729169)) (lf 3440961)) (node (node (lf 98967322140804) (lf 9371909859828724056118) (lf 98967322140804) (lf 98967322140804)) (node (lf 1810637) (lf 8781388846397831544844) (lf 1810637) (lf 1810637)) (lf 138554572898476) (lf 3219847))) (node (node (node (lf 92919001325701) (lf 7600878297068635340824) (lf 92919001325701) (lf 92919001325701)) (node (lf 102266796671122) (lf 1157559254048997388) (lf 102266796671122) (lf 102266796671122)) (node (lf 65426780905495) (lf 747680004065902612) (lf 65426780905495) (lf 65426780905495)) (lf 2056315)) (node (node (lf 26939175854089) (lf 9297915704756752678942) (lf 26939175854089) (lf 26939175854089)) (node (lf 8389107757) (lf 108862456250410) (lf 8389107757) (lf 8389107757)) (node (lf 138003407790235) (lf 7453223280784909303834) (lf 138003407790235) (lf 138003407790235)) (lf 3178761)) (node (node (lf 102815008792731) (lf 7896026214343152943150) (lf 102815008792731) (lf 102815008792731)) (node (lf 113812943986823) (lf 909801896485928968) (lf 113812943986823) (lf 113812943986823)) (node (lf 2105553) (lf 1125991174495354918) (lf 2105553) (lf 2105553)) (lf 3195211)) (node (node (lf 22542605918217) (lf 8855392028460266979400) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858267791) (lf 7453376395475658784780) (lf 114912858267791) (lf 114912858267791)) (lf 8855513644349823500462) (lf 7600743184681767469072))) (node (node (node (lf 614415) (lf 9372026936926361485336) (lf 614415) (lf 614415)) (node (lf 34638307581975) (lf 141297310679060) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 1071947978161569812) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9372081034555501134010)) (node (node (lf 1237139) (lf 7896161313535881281566) (lf 1237139) (lf 1237139)) (node (lf 8523341871) (lf 1107994370789785670) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 1107970178647670810) (lf 16980353243) (lf 16980353243)) (lf 3326231)) (node (node (lf 85837127663781805736230924) (lf 9371873826633658515502) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13490512009) (lf 7305550241306580729868) (lf 13490512009) (lf 13490512009)) (node (lf 16577781927) (lf 945866977925742634) (lf 16577781927) (lf 16577781927)) (lf 3359067)) (node (node (lf 11068316686594672459788) (lf 9298239990318203011150) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5436465169) (lf 693632409685622798) (lf 5436465169) (lf 5436465169)) (lf 2023667) (lf 9371657637358869921808)))) (node (node (node (node (lf 1351813) (lf 9371864802941729341456) (lf 1351813) (lf 1351813)) (node (lf 855780697969049742) (lf 1157503178686709768) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 185823505580115) (lf 7453223274187839537166) (lf 185823505580115) (lf 185823505580115)) (lf 69827109511223)) (node (node (lf 7527046286980976582788) (lf 7896026204447548293148) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3825655833) (lf 141297579278362) (lf 3825655833) (lf 3825655833)) (node (lf 14564368585) (lf 7305649325995941199894) (lf 14564368585) (lf 14564368585)) (lf 69827243728991)) (node (node (lf 100615582834835) (lf 8855337967672552390696) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564833) (lf 630578717441228808) (lf 1564833) (lf 1564833)) (node (lf 14967070879) (lf 7453232293481722200100) (lf 14967070879) (lf 14967070879)) (lf 3424553)) (node (node (lf 270365) (lf 7896134305132256542774) (lf 270365) (lf 270365)) (node (lf 14027432139) (lf 693631311247785996) (lf 14027432139) (lf 14027432139)) (node (lf 16846250187) (lf 9002956974950468698186) (lf 16846250187) (lf 16846250187)) (lf 3211639))) (node (node (node (lf 40134926082057) (lf 9297861658262689251352) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702697) (lf 725162012774154252) (lf 11879702697) (lf 11879702697)) (node (lf 134704738771155) (lf 1125977980355821582) (lf 134704738771155) (lf 134704738771155)) (lf 9372058511608756486326)) (node (node (lf 96217938911367) (lf 9371900838335818137628) (lf 96217938911367) (lf 96217938911367)) (node (lf 67623924883483) (lf 91270269976614) (lf 67623924883483) (lf 67623924883483)) (node (lf 121510733439131) (lf 7453376400973216923670) (lf 121510733439131) (lf 121510733439131)) (lf 2105593)) (node (node (lf 84628054252200188107210760) (lf 9372080988917983051816) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 14295867525) (lf 7305604282303086018568) (lf 14295867525) (lf 14295867525)) (node (lf 1827037) (lf 7748542328248197529636) (lf 1827037) (lf 1827037)) (lf 3162439)) (node (node (lf 161631296618535) (lf 9372080996614564446262) (lf 161631296618535) (lf 161631296618535)) (node (lf 1695823) (lf 7305658327697637818380) (lf 1695823) (lf 1695823)) (lf 62129856700463) (lf 3416479))) (node (node (node (lf 110512261243017) (lf 7822320290746845429784) (lf 110512261243017) (lf 110512261243017)) (node (lf 133053390700690) (lf 1157507577135939598) (lf 133053390700690) (lf 133053390700690)) (node (lf 119311441649815) (lf 945838390622994452) (lf 119311441649815) (lf 119311441649815)) (lf 69827243499579)) (node (node (lf 82209907429036952849072136) (lf 7600842271570151194654) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685107357) (lf 115459526115370) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029609626) (lf 747682203357724698) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3391755)) (node (node (lf 120407194820755) (lf 7600896323561772761134) (lf 120407194820755) (lf 120407194820755)) (node (lf 963883583378350214) (lf 1125974681820938248) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1990887) (lf 9224263840848648126502) (lf 1990887) (lf 1990887)) (lf 3539279)) (node (node (lf 11342766245) (lf 9372081006510169096264) (lf 11342766245) (lf 11342766245)) (node (lf 122609439694991) (lf 9224263826554996965388) (lf 122609439694991) (lf 122609439694991)) (lf 13577380161132323012656) (lf 9297843639466133225488))) (node (node (node (lf 9814001136677396004876) (lf 7600770212876601507868) (lf 9814001136677396004876) (lf 9814001136677396004876)) (node (lf 12416639143) (lf 141303216979988) (lf 12416639143) (lf 12416639143)) (node (lf 9076798002144061472918) (lf 130849266024468) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2072701)) (node (node (lf 1728659) (lf 9371927861033094037534) (lf 1728659) (lf 1728659)) (node (lf 12819325087) (lf 1157555959674814538) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 8781541976481743814682) (lf 14832803997) (lf 14832803997)) (lf 3490073)) (node (node (lf 990895282853224588) (lf 9150548926545760272430) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1712329) (lf 9076437672385918910476) (lf 1712329) (lf 1712329)) (node (lf 16711999689) (lf 1126010965704917034) (lf 16711999689) (lf 16711999689)) (lf 3408225)) (node (node (lf 103915460010125) (lf 9298239993616737894484) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416017) (lf 909805195020632078) (lf 5436416017) (lf 5436416017)) (lf 2007157) (lf 7895963147455695224848)))) (node (node (node (node (lf 13355786375) (lf 8855391997673941401616) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959783715618958) (lf 747686057956655112) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 133605361377491) (lf 747675606287958030) (lf 133605361377491) (lf 133605361377491)) (lf 1684412239320891446)) (node (node (lf 43432789811215) (lf 9371783744745506291740) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639529) (lf 1157540563290570778) (lf 8120639529) (lf 8120639529)) (node (lf 14564270233) (lf 7453232285785140805654) (lf 14564270233) (lf 14564270233)) (lf 140204578693311)) (node (node (lf 118207768879239) (lf 8855364989270316662824) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548449) (lf 9076428662987640897544) (lf 1548449) (lf 1548449)) (node (lf 17114587343) (lf 891802890870800420) (lf 17114587343) (lf 17114587343)) (lf 3457325)) (node (node (lf 1319069) (lf 9371873831031705026614) (lf 1319069) (lf 1319069)) (node (lf 1679563) (lf 8781343810401557757964) (lf 1679563) (lf 1679563)) (node (lf 15772262573) (lf 9076897073632771997770) (lf 15772262573) (lf 15772262573)) (lf 3375481))) (node (node (node (lf 1188989886728962057) (lf 9297870665461944008728) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16174686381) (lf 747686058225090572) (lf 16174686381) (lf 16174686381)) (node (lf 16443449557) (lf 9076689875064563744782) (lf 16443449557) (lf 16443449557)) (lf 13872528070710125068344)) (node (node (lf 783713206245908614) (lf 9372026939125384740892) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12819325083) (lf 909818394999078950) (lf 12819325083) (lf 12819325083)) (node (lf 138003676356819) (lf 9002920917566147346454) (lf 138003676356819) (lf 138003676356819)) (lf 3285391)) (node (node (lf 7969822190145161576584) (lf 9371765739143089799212) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 14228750468) (lf 9002704737087451774984) (lf 14228750468) (lf 14228750468)) (node (lf 1826977) (lf 9224281854147646013476) (lf 1826977) (lf 1826977)) (lf 3293511)) (node (node (lf 96218610196615) (lf 9371873833230728282170) (lf 96218610196615) (lf 96218610196615)) (node (lf 61028197556295) (lf 9224119711366920847372) (lf 61028197556295) (lf 61028197556295)) (lf 1648386740299874350) (lf 3539325))) (node (node (node (lf 7379454317793767399558) (lf 7896134288639582126104) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12416622757) (lf 141296773971982) (lf 12416622757) (lf 12416622757)) (node (lf 122609976631447) (lf 891797393312530452) (lf 122609976631447) (lf 122609976631447)) (lf 140204713140459)) (node (node (lf 97316511015049) (lf 9371756724247253647390) (lf 97316511015049) (lf 97316511015049)) (node (lf 12684992669) (lf 135250735710250) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 8781397861293667696666) (lf 8389369947) (lf 8389369947)) (lf 3490065)) (node (node (lf 981886983952629915) (lf 8855337970971087274030) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1646665) (lf 9002920909869565952008) (lf 1646665) (lf 1646665)) (node (lf 1958119) (lf 9224317884044176670758) (lf 1958119) (lf 1958119)) (lf 3277139)) (node (node (lf 97318121808009) (lf 9372062994310682837068) (lf 97318121808009) (lf 97318121808009)) (node (lf 8781650092566125297862) (lf 9076707888363561631756) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1974481) (lf 7379400270195359711248))) (node (node (node (lf 42333143965709) (lf 9371657643955939688476) (lf 42333143965709) (lf 42333143965709)) (node (lf 135802102669479) (lf 1157516373765963798) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901719) (lf 909835981346619412) (lf 8120901719) (lf 8120901719)) (lf 114852675792889672658288700)) (node (node (lf 1243039678521868309) (lf 9372080983420424912926) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 17114325175) (lf 1157562556744679498) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 8781559990880253329434) (lf 1826911) (lf 1826911)) (lf 3490077)) (node (node (lf 86441664369572614550798350) (lf 9298239972726016966702) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1663051) (lf 891789696731086860) (lf 1663051) (lf 1663051)) (node (lf 16174882985) (lf 1126015363751493674) (lf 16174882985) (lf 16174882985)) (lf 3514795)) (node (node (lf 846773498580074636) (lf 9371927891819419615318) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16174948559) (lf 6124994650483552600078) (lf 16174948559) (lf 16174948559)) (lf 66528305913909) (lf 9371720687753653223440))))) (node (node (node (node (node (lf 1204359) (lf 7822239221555506102288) (lf 1204359) (lf 1204359)) (node (lf 25841409253391) (lf 9372026973210245202010) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027399313) (lf 693632410759413774) (lf 14027399313) (lf 14027399313)) (lf 1135043461982863572)) (node (node (lf 95118293049477) (lf 9297915703657241051164) (lf 95118293049477) (lf 95118293049477)) (node (lf 16577388711) (lf 909815645481811990) (lf 16577388711) (lf 16577388711)) (node (lf 8120901705) (lf 6051225692985136201750) (lf 8120901705) (lf 8120901705)) (lf 16980598973)) (node (node (lf 47830836387863) (lf 7822239234749645635624) (lf 47830836387863) (lf 47830836387863)) (node (lf 466993) (lf 1157562559160598638) (lf 466993) (lf 466993)) (node (lf 6376054815) (lf 9002956948562189631514) (lf 6376054815) (lf 6376054815)) (lf 3522847)) (node (node (lf 122606218043535) (lf 9371864822732938641460) (lf 122606218043535) (lf 122606218043535)) (node (lf 119860593524939) (lf 6051207673089068548108) (lf 119860593524939) (lf 119860593524939)) (node (lf 136354878521512) (lf 8781560015069509140550) (lf 136354878521512) (lf 136354878521512)) (lf 3375473))) (node (node (node (lf 13355901063) (lf 9372026932528314974224) (lf 13355901063) (lf 13355901063)) (node (lf 7583703087) (lf 1157536164036034568) (lf 7583703087) (lf 7583703087)) (node (lf 1089990970819895442) (lf 9076545759876487626766) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 135805995245751)) (node (node (lf 43433863667727) (lf 9298059818845317169180) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622761) (lf 90168610865188) (lf 12416622761) (lf 12416622761)) (node (lf 67626072694859) (lf 891795194289405974) (lf 67626072694859) (lf 67626072694859)) (lf 9445881518900173848766)) (node (node (lf 7896026205551489900690) (lf 9371900844932887904296) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1450145) (lf 9224011622776840503304) (lf 1450145) (lf 1450145)) (node (lf 778321) (lf 1107975676205809700) (lf 778321) (lf 778321)) (lf 3350935)) (node (node (lf 99517413531813) (lf 8043744286519220420662) (lf 99517413531813) (lf 99517413531813)) (node (lf 1712333) (lf 7305649320498383061004) (lf 1712333) (lf 1712333)) (lf 138554573144236) (lf 3506553))) (node (node (node (lf 84122371432581) (lf 9297915701458217795608) (lf 84122371432581) (lf 84122371432581)) (node (lf 12282405011) (lf 1157536164304470028) (lf 12282405011) (lf 12282405011)) (node (lf 47834326425623) (lf 9076707889463073259534) (lf 47834326425623) (lf 47834326425623)) (lf 16712114393)) (node (node (lf 1187857) (lf 7822176178857304195102) (lf 1187857) (lf 1187857)) (node (lf 8389107771) (lf 1107976778603741222) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855819) (lf 6125057707475405668378) (lf 138003407855819) (lf 138003407855819)) (lf 3514795)) (node (node (lf 50029859676187) (lf 7600869301964008489006) (lf 50029859676187) (lf 50029859676187)) (node (lf 179226167328839) (lf 8781397851398063046664) (lf 179226167328839) (lf 179226167328839)) (node (lf 1777873) (lf 945847186716180518) (lf 1777873) (lf 1777873)) (lf 3457353)) (node (node (lf 1035927981128999046) (lf 9372026955618059157562) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 100949364644900102929465358) (lf 1098955282677317644) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 131407143362735) (lf 5829855753602429288464))) (node (node (node (lf 614413) (lf 9371909843336049639448) (lf 614413) (lf 614413)) (node (lf 1098981675520925860) (lf 1157555955648282638) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 122609976533143) (lf 909817289648668692) (lf 122609976533143) (lf 122609976533143)) (lf 140204578660539)) (node (node (lf 7674638256168252850312) (lf 9371783745845017919518) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228309023) (lf 1157540566243360838) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 945840589646413850) (lf 8389369885) (lf 8389369885)) (lf 3211543)) (node (node (lf 51129237020685) (lf 8043708253324154880046) (lf 51129237020685) (lf 51129237020685)) (node (lf 14027399367) (lf 6051171644292049518604) (lf 14027399367) (lf 14027399367)) (node (lf 16040911047) (lf 1071965570347876394) (lf 16040911047) (lf 16040911047)) (lf 3473749)) (node (node (lf 1342104577880981547) (lf 9371909873022863589454) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 5436465229) (lf 9224317869750525509644) (lf 5436465229) (lf 5436465229)) (lf 2007283) (lf 6198817656675055681552)))) (node (node (node (node (lf 1122437) (lf 7822320286348798918672) (lf 1122437) (lf 1122437)) (node (lf 97318524477583) (lf 9372081032898448162936) (lf 97318524477583) (lf 97318524477583)) (node (lf 1522266157846528083) (lf 6125057700878335901710) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 1135043461982617780)) (node (node (lf 918820095555379332) (lf 8855220867485170778140) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 9076653869361651826838) (lf 1157560354231730198) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384969) (lf 7453178242589612261398) (lf 14564384969) (lf 14564384969)) (lf 9445872513900345000124)) (node (node (lf 1252047979033067543) (lf 9371765736944066543656) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1564861) (lf 5534653800828964536328) (lf 1564861) (lf 1564861)) (node (lf 14967070935) (lf 9224470999834437779482) (lf 14967070935) (lf 14967070935)) (lf 3260711)) (node (node (lf 8191210140627843104910) (lf 9298059833138968330294) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1679437) (lf 9002686724887965515788) (lf 1679437) (lf 1679437)) (node (lf 1925323) (lf 9076897071433748742214) (lf 1925323) (lf 1925323)) (lf 3482023))) (node (node (node (lf 22541666230281) (lf 6715317487938654404632) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703081) (lf 1157560353292206088) (lf 7583703081) (lf 7583703081)) (node (lf 102762974726248130400632852) (lf 1071934784022069262) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9372063017957968232630)) (node (node (lf 96217938927759) (lf 7896161312436369653788) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711622825) (lf 1157555957124677668) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357961242) (lf 1098960780235456534) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056881)) (node (node (lf 1253401) (lf 9371927866530652176424) (lf 1253401) (lf 1253401)) (node (lf 14295867593) (lf 7453160220494521352200) (lf 14295867593) (lf 14295867593)) (node (lf 1056849) (lf 8781541981979301953572) (lf 1056849) (lf 1056849)) (lf 3473729)) (node (node (lf 98967590576260) (lf 9371927874227233570870) (lf 98967590576260) (lf 98967590576260)) (node (lf 14832738445) (lf 9076536751577721241612) (lf 14832738445) (lf 14832738445)) (lf 1957999) (lf 3244411))) (node (node (node (lf 110511187370117) (lf 7896026202248525037592) (lf 110511187370117) (lf 110511187370117)) (node (lf 133053390700724) (lf 1107974028415385612) (lf 133053390700724) (lf 133053390700724)) (node (lf 119311441748167) (lf 82466190835732) (lf 119311441748167) (lf 119311441748167)) (lf 69827377979483)) (node (node (lf 44531361882121) (lf 9371702681051725103134) (lf 44531361882121) (lf 44531361882121)) (node (lf 8389107741) (lf 141300532297770) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675210) (lf 7748371185964799000602) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211529)) (node (node (lf 102814874558611) (lf 8855256906177794457646) (lf 102814874558611) (lf 102814874558611)) (node (lf 118210990497927) (lf 945830694041763848) (lf 118210990497927) (lf 118210990497927)) (node (lf 1712289) (lf 7453376409769309945894) (lf 1712289) (lf 1712289)) (lf 3391821)) (node (node (lf 26940786663433) (lf 9298113886230101524552) (lf 26940786663433) (lf 26940786663433)) (node (lf 122609439695047) (lf 8781541968785162420236) (lf 122609439695047) (lf 122609439695047)) (lf 9372026984762365821102) (lf 7822104113566684741648))) (node (node (node (lf 352283) (lf 9372080980121890029592) (lf 352283) (lf 352283)) (node (lf 65424633159703) (lf 141297579147284) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 108856349114388) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9372081034554964132026)) (node (node (lf 14161207443) (lf 8855392005370522796062) (lf 14161207443) (lf 14161207443)) (node (lf 8523341855) (lf 1157560357452955718) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 1125984577425588250) (lf 14832853149) (lf 14832853149)) (lf 3408153)) (node (node (lf 103914386186381) (lf 8855392014166615818286) (lf 103914386186381) (lf 103914386186381)) (node (lf 14027399367) (lf 7453124193896525578252) (lf 14027399367) (lf 14027399367)) (node (lf 15503777959) (lf 1071967769371164714) (lf 15503777959) (lf 15503777959)) (lf 3473755)) (node (node (lf 97318390243469) (lf 9372026966613175435342) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965261) (lf 747675606019375118) (lf 7583965261) (lf 7583965261)) (lf 16846315731) (lf 6420223621556246741008)))) (node (node (node (node (lf 9597689991) (lf 7822347307946563190800) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176731410598) (lf 141296371138568) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 185823505596499) (lf 7748371179367729233934) (lf 185823505596499) (lf 185823505596499)) (lf 66528440148023)) (node (node (lf 1171471) (lf 8855256896282189807644) (lf 1171471) (lf 1171471)) (node (lf 8120639543) (lf 1157533966220705818) (lf 8120639543) (lf 8120639543)) (node (lf 16711885013) (lf 7453223278585886048278) (lf 16711885013) (lf 16711885013)) (lf 115457138711704186097745982)) (node (node (lf 118207768879251) (lf 9298059825442386935848) (lf 118207768879251) (lf 118207768879251)) (node (lf 2105535) (lf 7305541231908302716936) (lf 2105535) (lf 2105535)) (node (lf 14967038159) (lf 7748380198661611896868) (lf 14967038159) (lf 14967038159)) (lf 3522857)) (node (node (lf 270361) (lf 8855364996966898057270) (lf 270361) (lf 270361)) (node (lf 14027432139) (lf 7305604284502109274124) (lf 14027432139) (lf 14027432139)) (node (lf 16175161549) (lf 9076743951245441122378) (lf 16175161549) (lf 16175161549)) (lf 3252619))) (node (node (node (lf 1188972293469110281) (lf 6198817661073102192664) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11879702673) (lf 1157507577001721868) (lf 11879702673) (lf 11879702673)) (node (lf 14832804051) (lf 7453376396575170412558) (lf 14832804051) (lf 14832804051)) (lf 2039929)) (node (node (lf 113810124955783) (lf 8855401011470265925660) (lf 113810124955783) (lf 113810124955783)) (node (lf 12685107355) (lf 141298384584742) (lf 12685107355) (lf 12685107355)) (node (lf 138003542139083) (lf 9002902903167637831702) (lf 138003542139083) (lf 138003542139083)) (lf 2105585)) (node (node (lf 84628054252200188107194376) (lf 7600842279266732589100) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 14228750536) (lf 7453178234893030866952) (lf 14228750536) (lf 14228750536)) (node (lf 1827033) (lf 8781559996377811468324) (lf 1827033) (lf 1827033)) (lf 3211591)) (node (node (lf 161631833489447) (lf 9371864826031473524794) (lf 161631833489447) (lf 161631833489447)) (node (lf 44535523139655) (lf 7453232280287582666764) (lf 44535523139655) (lf 44535523139655)) (lf 69826438094895) (lf 3441021))) (node (node (node (lf 7379382255801213173892) (lf 8855337958876459368472) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1482805) (lf 1157509776159227918) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 1107967979624251412) (lf 135804250415255) (lf 135804250415255)) (lf 1702429936701104218)) (node (node (lf 82209907429036952849055752) (lf 7822203200455068467230) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685058221) (lf 141301337702442) (lf 12685058221) (lf 12685058221)) (node (lf 9224362949183415074970) (lf 7305658335394219212826) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3408145)) (node (node (lf 120409073901723) (lf 8043618181331607306286) (lf 120409073901723) (lf 120409073901723)) (node (lf 1035941177416278150) (lf 7453376393276635529224) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1990891) (lf 7748542329347709157414) (lf 1990891) (lf 1990891)) (lf 3162451)) (node (node (lf 11879653543) (lf 9371873843126332932172) (lf 11879653543) (lf 11879653543)) (node (lf 131405532717199) (lf 7748542315054057996300) (lf 131405532717199) (lf 131405532717199)) (lf 13577380161132323012656) (lf 5829873768000938803216))) (node (node (node (lf 1155085) (lf 7822131141761518780444) (lf 1155085) (lf 1155085)) (node (lf 12416639127) (lf 141303619682324) (lf 12416639127) (lf 12416639127)) (node (lf 9076798001593970114710) (lf 134148203560980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727732084797)) (node (node (lf 29139004497941) (lf 9298239963929923944478) (lf 29139004497941) (lf 29139004497941)) (node (lf 17114325179) (lf 1157559258209747018) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 9002902905366661087258) (lf 16980353229) (lf 16980353229)) (lf 3522841)) (node (node (lf 1302559) (lf 9298122879135705120814) (lf 1302559) (lf 1302559)) (node (lf 14027399305) (lf 693631310173995020) (lf 14027399305) (lf 14027399305)) (node (lf 16711999657) (lf 1071972167417741354) (lf 16711999657) (lf 16711999657)) (lf 3440993)) (node (node (lf 12684992677) (lf 9372026969911710318676) (lf 12684992677) (lf 12684992677)) (node (lf 7583965201) (lf 1071934784021889038) (lf 7583965201) (lf 7583965201)) (lf 8389599349) (lf 8855193839290336739344)))) (node (node (node (node (lf 10134610055) (lf 9298113855443775946768) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664227982) (lf 1157516372826439688) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410953375891) (lf 7305658328797149446158) (lf 120410953375891) (lf 120410953375891)) (lf 1684415537855774774)) (node (node (lf 43433863553039) (lf 7600959364060951412764) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639513) (lf 1157555956453589018) (lf 8120639513) (lf 8120639513)) (node (lf 16711884953) (lf 7748380190965030502422) (lf 16711884953) (lf 16711884953)) (lf 9445881521099734106334)) (node (node (lf 118209782161559) (lf 9298086847040151207976) (lf 118209782161559) (lf 118209782161559)) (node (lf 2105533) (lf 6124958618387998687240) (lf 2105533) (lf 2105533)) (node (lf 14966972575) (lf 909817289648717860) (lf 14966972575) (lf 14966972575)) (lf 3506477)) (node (node (lf 1319065) (lf 7896161326730020814902) (lf 1319065) (lf 1319065)) (node (lf 13758980237) (lf 9076491715581447454732) (lf 13758980237) (lf 13758980237)) (node (lf 16980517069) (lf 9224471026222716846154) (lf 16980517069) (lf 16980517069)) (lf 3408249))) (node (node (node (lf 92918464454791) (lf 6420223625954293252120) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879653521) (lf 88520081621004) (lf 11879653521) (lf 11879653521)) (node (lf 16443482325) (lf 9224263827654508593166) (lf 16443482325) (lf 16443482325)) (lf 16712130805)) (node (node (lf 927828394321764486) (lf 9372080982320913285148) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16845889723) (lf 1157536166049300518) (lf 16845889723) (lf 16845889723)) (node (lf 122610245066907) (lf 9076707893861119770646) (lf 122610245066907) (lf 122610245066907)) (lf 3350935)) (node (node (lf 972878685320454280) (lf 8855364991469339918380) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1630279) (lf 6125057697579801018376) (lf 1630279) (lf 1630279)) (node (lf 1810649) (lf 9224317882944665042980) (lf 1810649) (lf 1810649)) (lf 3342663)) (node (node (lf 100616656707719) (lf 8043744288718243676218) (lf 100616656707719) (lf 100616656707719)) (node (lf 43435743043599) (lf 891789696731267084) (lf 43435743043599) (lf 43435743043599)) (lf 140203907735787) (lf 3359103))) (node (node (node (lf 7379454317793767399556) (lf 8855364980474223640600) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16443187381) (lf 1157533965415399438) (lf 16443187381) (lf 16443187381)) (node (lf 135804116164807) (lf 909811792090447892) (lf 135804116164807) (lf 135804116164807)) (lf 139105067163867)) (node (node (lf 114908697059465) (lf 7822239229252087496734) (lf 114908697059465) (lf 114908697059465)) (node (lf 16980091053) (lf 141303753916458) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 9002758790178584969242) (lf 8389369941) (lf 8389369941)) (lf 3522833)) (node (node (lf 981886983818403986) (lf 9298059828740921819182) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 44535120453641) (lf 9076707886164538376200) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023655) (lf 9224471006431507546150) (lf 2023655) (lf 2023655)) (lf 3293523)) (node (node (lf 11879653541) (lf 9372081008709192351820) (lf 11879653541) (lf 11879653541)) (node (lf 8191291231262545068174) (lf 9224281840953506480140) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1974449) (lf 7600761199080276983824))) (node (node (node (lf 86321394720901) (lf 7379454319987958022172) (lf 86321394720901) (lf 86321394720901)) (node (lf 12819292327) (lf 88520752709654) (lf 12819292327) (lf 12819292327)) (node (lf 5973401625) (lf 1126008766681628692) (lf 5973401625) (lf 5973401625)) (lf 14020102025499227422780)) (node (node (lf 1243039680132481045) (lf 7379481348182792060968) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12819226783) (lf 1157555960211685458) (lf 12819226783) (lf 12819226783)) (node (lf 6376087631) (lf 9002920919765170602010) (lf 6376087631) (lf 6376087631)) (lf 3359007)) (node (node (lf 86441664369572614550765582) (lf 9372026949020989390894) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1486237360290627659) (lf 909804095509004300) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16711753897) (lf 1099009158747635754) (lf 16711753897) (lf 16711753897)) (lf 3539297)) (node (node (lf 1433647) (lf 9298239994716249522262) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 675618012249899022) (lf 14027448465) (lf 14027448465)) (lf 134706483601589) (lf 7822203192758487072784))))) (node (node (node (node (node (lf 9798992004) (lf 7896026197850478526480) (lf 9798992004) (lf 9798992004)) (node (lf 61026049810471) (lf 9372081016405773746266) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948497) (lf 7305604285601620901902) (lf 16174948497) (lf 16174948497)) (lf 1135043461982863540)) (node (node (lf 112710479093893) (lf 9371702679952213475356) (lf 112710479093893) (lf 112710479093893)) (node (lf 16577388695) (lf 1157540563022135318) (lf 16577388695) (lf 16577388695)) (node (lf 5973286937) (lf 6125012669280108625942) (lf 5973286937) (lf 5973286937)) (lf 16980549853)) (node (node (lf 47832447000599) (lf 7896026211044618059816) (lf 47832447000599) (lf 47832447000599)) (node (lf 1056825) (lf 1157560360539963508) (lf 1056825) (lf 1056825)) (node (lf 8523604047) (lf 9224317877447106904090) (lf 8523604047) (lf 8523604047)) (lf 3162407)) (node (node (lf 122608365592719) (lf 9298140896832749518900) (lf 122608365592719) (lf 122608365592719)) (node (lf 128656686547147) (lf 675616912738271244) (lf 128656686547147) (lf 128656686547147)) (node (lf 136355549610152) (lf 9002920943954426413126) (lf 136355549610152) (lf 136355549610152)) (lf 3408241))) (node (node (node (lf 13356032135) (lf 9372062961325334003728) (lf 13356032135) (lf 13356032135)) (node (lf 3288702993) (lf 1157540562082611208) (lf 3288702993) (lf 3288702993)) (node (lf 1089990970954113170) (lf 891790796242894862) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 140204310192311)) (node (node (lf 87420906365063) (lf 9371864809538799108124) (lf 87420906365063) (lf 87420906365063)) (node (lf 12416622745) (lf 141298250367012) (lf 12416622745) (lf 12416622745)) (node (lf 50033349713947) (lf 909809593067323414) (lf 50033349713947) (lf 50033349713947)) (lf 2105473)) (node (node (lf 7896026202252887867526) (lf 8855401018067335692328) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2105521) (lf 675614712372822024) (lf 2105521) (lf 2105521)) (node (lf 761937) (lf 1125990074983727140) (lf 761937) (lf 761937)) (lf 3375425)) (node (node (lf 99517413499013) (lf 8855401025763917086774) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027432077) (lf 7453223273088327909388) (lf 14027432077) (lf 14027432077)) (lf 131957100478636) (lf 3187075))) (node (node (node (lf 92918464454789) (lf 7600842268271616311320) (lf 92918464454789) (lf 92918464454789)) (node (lf 16308953269) (lf 945844441829752844) (lf 16308953269) (lf 16308953269)) (node (lf 65426781003799) (lf 9224281842053018107918) (lf 65426781003799) (lf 65426781003799)) (lf 136905641107641)) (node (node (lf 9346855575561) (lf 7895963155152276619294) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094074909) (lf 1157560355305472038) (lf 4094074909) (lf 4094074909)) (node (lf 120410684874907) (lf 738675004102967322) (lf 120410684874907) (lf 120410684874907)) (lf 3547567)) (node (node (lf 50031738724379) (lf 9371756733043346669614) (lf 50031738724379) (lf 50031738724379)) (node (lf 118211393167559) (lf 9076545756577952743432) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105561) (lf 1098969576328478758) (lf 2105561) (lf 2105561)) (lf 3490121)) (node (node (lf 1035927981531652230) (lf 8855365006862502707272) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912858300615) (lf 1107962482066276364) (lf 114912858300615) (lf 114912858300615)) (lf 9372026984762366017742) (lf 6420151563962208682000))) (node (node (node (lf 221199) (lf 9298140881439586730008) (lf 221199) (lf 221199)) (node (lf 1499191) (lf 1157560353694859278) (lf 1499191) (lf 1499191)) (node (lf 135804653068439) (lf 91262283989012) (lf 135804653068439) (lf 135804653068439)) (lf 138004481663163)) (node (node (lf 7674638256168252833928) (lf 8855337962174994251806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523341879) (lf 1157555959406379078) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 1071941381091835930) (lf 14832853205) (lf 14832853205)) (lf 3277079)) (node (node (lf 85837127663781805736280084) (lf 9150512897748741242926) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14564270279) (lf 6124958620587021942796) (lf 14564270279) (lf 14564270279)) (node (lf 16040911015) (lf 1098987168514752554) (lf 16040911015) (lf 16040911015)) (lf 3490133)) (node (node (lf 1417261) (lf 9298140911126400680014) (lf 1417261) (lf 1417261)) (node (lf 5436465225) (lf 9076870017950147264524) (lf 5436465225) (lf 5436465225)) (lf 16846348531) (lf 7822131135164449013776)))) (node (node (node (node (lf 11074117765) (lf 8855337954478412857360) (lf 11074117765) (lf 11074117765)) (node (lf 105015105872015) (lf 141303216980001) (lf 105015105872015) (lf 105015105872015)) (node (lf 1522266157846528083) (lf 738668407033200654) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 2023543)) (node (node (lf 918828891648401540) (lf 9297942725255005323292) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3825655861) (lf 1157516374034399258) (lf 3825655861) (lf 3825655861)) (node (lf 16711885015) (lf 8781343815899115896854) (lf 16711885015) (lf 16711885015)) (lf 2089087)) (node (node (lf 1252047979033116695) (lf 7600959370658021179432) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1564857) (lf 5682227753418909384712) (lf 1564857) (lf 1564857)) (node (lf 14967070927) (lf 747687700915863588) (lf 14967070927) (lf 14967070927)) (lf 3309863)) (node (node (lf 8191210140627843072142) (lf 9371846809433940754486) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12249052440094493458444) (lf 6051225687487578062860) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16846282987) (lf 9224471024023693590598) (lf 16846282987) (lf 16846282987)) (lf 3506545))) (node (node (node (lf 40133852274697) (lf 7895909108658213191704) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703057) (lf 725157614727577612) (lf 7583703057) (lf 7583703057)) (node (lf 12544308438262711230484) (lf 1098956382188945422) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 9150697582724241866934)) (node (node (lf 113810124972175) (lf 8043735265026314502172) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622809) (lf 1157559255659610148) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439179) (lf 1107967979624415254) (lf 121510733439179) (lf 121510733439179)) (lf 2105599)) (node (node (lf 13745439023113) (lf 9298239969427482083368) (lf 13745439023113) (lf 13745439023113)) (node (lf 13758963845) (lf 6051225685288554807304) (lf 13758963845) (lf 13758963845)) (node (lf 663585) (lf 9076689887159191650340) (lf 663585) (lf 663585)) (lf 3522881)) (node (node (lf 1368103) (lf 9372026953419035902006) (lf 1368103) (lf 1368103)) (node (lf 1679501) (lf 9224110704167666089996) (lf 1679501) (lf 1679501)) (lf 69826572574799) (lf 3375485))) (node (node (node (lf 92919001391241) (lf 8855256894083166552088) (lf 92919001391241) (lf 92919001391241)) (node (lf 133053122248850) (lf 1157562552583929868) (lf 133053122248850) (lf 133053122248850)) (node (lf 135804250415315) (lf 891795194289242132) (lf 135804250415315) (lf 135804250415315)) (lf 69827377979451)) (node (node (lf 82208726765350394861289480) (lf 9371720695450234617886) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12685107381) (lf 111061479538730) (lf 12685107381) (lf 12685107381)) (node (lf 8191345281055680184474) (lf 9076536759274302636058) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293449)) (node (node (lf 120407060603027) (lf 9150404811357684154414) (lf 120407060603027) (lf 120407060603027)) (node (lf 118211393151111) (lf 1098953083654062088) (lf 118211393151111) (lf 118211393151111)) (node (lf 9445732885817342951584) (lf 8781541983078813581350) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3457357)) (node (node (lf 10920724719606218145800) (lf 9298239987019668127816) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 131405532717255) (lf 9002902897670079692812) (lf 131405532717255) (lf 131405532717255)) (lf 9372026984762097385646) (lf 7895891089861657165840))) (node (node (node (lf 614427) (lf 6420178592157042720796) (lf 614427) (lf 614427)) (node (lf 11437260579666835849238) (lf 141298384551956) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 9076798002144061571222) (lf 111055640805396) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9298289549712696230074)) (node (node (lf 1269907) (lf 9371900839435329765406) (lf 1269907) (lf 1269907)) (node (lf 12819325111) (lf 1157562556476244038) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 7453376403172240179226) (lf 14832804045) (lf 14832804045)) (lf 3424537)) (node (node (lf 990895282853224602) (lf 9298113871936450363438) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 14564270279) (lf 7748272099076415275020) (lf 14564270279) (lf 14564270279)) (node (lf 16712081639) (lf 1098989367538040874) (lf 16712081639) (lf 16712081639)) (lf 3318163)) (node (node (lf 11879686309) (lf 9372062995410194464846) (lf 11879686309) (lf 11879686309)) (node (lf 5436448785) (lf 78068144308238) (lf 5436448785) (lf 5436448785)) (lf 2056435) (lf 7379454313390888255504)))) (node (node (node (node (lf 10134560903) (lf 9298086833846011674640) (lf 10134560903) (lf 10134560903)) (node (lf 1071953480082833550) (lf 725162012505718792) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 120410953392339) (lf 8781388847497343172622) (lf 120410953392339) (lf 120410953392339)) (lf 69826975031351)) (node (node (lf 2080514063) (lf 9297978754052024352796) (lf 2080514063) (lf 2080514063)) (node (lf 8120639541) (lf 909815645750247450) (lf 8120639541) (lf 8120639541)) (node (lf 14564368537) (lf 747680004334469142) (lf 14564368537) (lf 14564368537)) (lf 115457138711701987074490430)) (node (node (lf 87421443301511) (lf 7822347321140702724136) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548473) (lf 7453115184498247565320) (lf 1548473) (lf 1548473)) (node (lf 17114587351) (lf 9076545771971115532324) (lf 17114587351) (lf 17114587351)) (lf 3195179)) (node (node (lf 270353) (lf 9150512902146787754038) (lf 270353) (lf 270353)) (node (lf 114912724082829) (lf 7453178237092054122508) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175161517) (lf 9224317903835385970762) (lf 16175161517) (lf 16175161517)) (lf 3277175))) (node (node (node (lf 1188989885655154697) (lf 6420178589958019465240) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11879686313) (lf 725164211797442572) (lf 11879686313) (lf 11879686313)) (node (lf 134705007206611) (lf 8781541969884674048014) (lf 134705007206611) (lf 134705007206611)) (lf 113643749955258445950812216)) (node (node (lf 113811198697607) (lf 9371927859933582409756) (lf 113811198697607) (lf 113811198697607)) (node (lf 16845873339) (lf 891803996489564198) (lf 16845873339) (lf 16845873339)) (node (lf 121510733373595) (lf 7748542320551616135190) (lf 121510733373595) (lf 121510733373595)) (lf 3219847)) (node (node (lf 828750302635278472) (lf 8855220876281263800364) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 13691846788) (lf 7748326140072920563720) (lf 13691846788) (lf 13691846788)) (node (lf 1827025) (lf 9002920925262728740900) (lf 1827025) (lf 1827025)) (lf 3227975)) (node (node (lf 161631833538599) (lf 8043708259921224646714) (lf 161631833538599) (lf 161631833538599)) (node (lf 61028331806791) (lf 9002758782482003574796) (lf 61028331806791) (lf 61028331806791)) (lf 1648386740367253582) (lf 3473789))) (node (node (node (lf 7379454313395251101828) (lf 9298059816646293913624) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 64324987297813) (lf 1157516373229092878) (lf 64324987297813) (lf 64324987297813)) (node (lf 122609976631495) (lf 738675003700232212) (lf 122609976631495) (lf 122609976631495)) (lf 1702429936633724986)) (node (node (lf 79724190736521) (lf 9297942726354516951070) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685058205) (lf 141303216980010) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956382669815962) (lf 7453232287984164061210) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3440913)) (node (node (lf 837756402579759250) (lf 9297996778346138517550) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1035945575462789254) (lf 7748542312855034740744) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16242262246) (lf 9002920926362240368678) (lf 16242262246) (lf 16242262246)) (lf 3195219)) (node (node (lf 12416524455) (lf 9371927886321861476428) (lf 12416524455) (lf 12416524455)) (node (lf 122609439662223) (lf 8781559983183671934988) (lf 122609439662223) (lf 122609439662223)) (lf 1657395039200477232) (lf 6198808649475800924176))) (node (node (node (lf 1946296333) (lf 7895918118056491204636) (lf 1946296333) (lf 1946296333)) (node (lf 16577405111) (lf 1157515274254319638) (lf 16577405111) (lf 16577405111)) (node (lf 5973401685) (lf 135247849406484) (lf 5973401685) (lf 5973401685)) (lf 68727329235005)) (node (node (lf 46731190542357) (lf 9372026940224896368670) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819292335) (lf 1107996569813041226) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 9076689881661633511450) (lf 14832738461) (lf 14832738461)) (lf 3391773)) (node (node (lf 52228882882575) (lf 9371909855430677545006) (lf 52228882882575) (lf 52228882882575)) (node (lf 1777865) (lf 747674506507747340) (lf 1777865) (lf 1777865)) (node (lf 15503794345) (lf 1098993765584617514) (lf 15503794345) (lf 15503794345)) (lf 3473761)) (node (node (lf 11611185293) (lf 9372081013107238862932) (lf 11611185293) (lf 11611185293)) (node (lf 14027448525) (lf 1107963581577723918) (lf 14027448525) (lf 14027448525)) (lf 68727597867093) (lf 9297915697060171284496)))) (node (node (node (node (lf 11208351879) (lf 9371900831738748370960) (lf 11208351879) (lf 11208351879)) (node (lf 1450033) (lf 88519813185544) (lf 1450033) (lf 1450033)) (node (lf 1089990970954121427) (lf 7453232281387094294542) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 140204444672243)) (node (node (lf 3154370575) (lf 7822320292945868685340) (lf 3154370575) (lf 3154370575)) (node (lf 12416639157) (lf 1157560354500165658) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 8781397859094644441110) (lf 1794139) (lf 1794139)) (lf 9445881521099734106302)) (node (node (lf 118209782210711) (lf 9371873823335123632168) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515697) (lf 7305550239107557474312) (lf 1515697) (lf 1515697)) (node (lf 17114587295) (lf 945846087204552740) (lf 17114587295) (lf 17114587295)) (lf 3391797)) (node (node (lf 1319057) (lf 8855392018564662329398) (lf 1319057) (lf 1319057)) (node (lf 14832738507) (lf 9224065668171392303116) (lf 14832738507) (lf 14832738507)) (node (lf 16174915757) (lf 9076870056433054236754) (lf 16174915757) (lf 16174915757)) (lf 3424633))) (node (node (node (lf 110510650499207) (lf 6715371531134182948888) (lf 110510650499207) (lf 110510650499207)) (node (lf 16174686377) (lf 141296639754252) (lf 16174686377) (lf 16174686377)) (node (lf 1098999269854716114) (lf 7748542316153569624078) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 136905775554777)) (node (node (lf 927837190414786694) (lf 6420223629252828135454) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 138001528610971) (lf 1157540564095877158) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003676356811) (lf 8781596017478249103382) (lf 138003676356811) (lf 138003676356811)) (lf 3416479)) (node (node (lf 1269787) (lf 9371873825534146887724) (lf 1269787) (lf 1269787)) (node (lf 47834058006599) (lf 738665108498317320) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810641) (lf 9224443983734231646244) (lf 1810641) (lf 1810641)) (lf 3375433)) (node (node (lf 100617059360903) (lf 9298122885732774887482) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028197556239) (lf 909804095509184524) (lf 61028197556239) (lf 61028197556239)) (lf 132507191861423) (lf 3383707))) (node (node (node (lf 122893) (lf 8855401009271242670104) (lf 122893) (lf 122893)) (node (lf 12685058213) (lf 909815644944941070) (lf 12685058213) (lf 12685058213)) (node (lf 118211661586583) (lf 1071941381091704852) (lf 118211661586583) (lf 118211661586583)) (lf 140204578857179)) (node (node (lf 114908697043081) (lf 7896026205547059920926) (lf 114908697043081) (lf 114908697043081)) (node (lf 16980091037) (lf 141304022384682) (lf 16980091037) (lf 16980091037)) (node (lf 6241820701) (lf 9224119719063502241818) (lf 6241820701) (lf 6241820701)) (lf 3178773)) (node (node (lf 981886983952621714) (lf 9371864819434403758126) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 48933166964745) (lf 9224281838754483224584) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892551) (lf 9224480013630762303526) (lf 1892551) (lf 1892551)) (lf 3342675)) (node (node (lf 11342749833) (lf 7896161339924160348238) (lf 11342749833) (lf 11342749833)) (node (lf 8781650092566125297806) (lf 8781596011980690964492) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16577896691) (lf 7822122127965194256400))) (node (node (node (lf 112709673787525) (lf 7600815248872875294748) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819292311) (lf 141297310842902) (lf 12819292311) (lf 12819292311)) (node (lf 5973385289) (lf 945866977925742612) (lf 5973385289) (lf 5973385289)) (lf 14020102025498824769596)) (node (node (lf 1243039680132513813) (lf 7822203205952626606120) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 17114325167) (lf 1157560358258262098) (lf 17114325167) (lf 17114325167)) (node (lf 6376087583) (lf 9076707896060143026202) (lf 6376087583) (lf 6376087583)) (lf 3408159)) (node (node (lf 87421577519247) (lf 9372062977818008420398) (lf 87421577519247) (lf 87421577519247)) (node (lf 120410416455883) (lf 1071933684510261260) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355549855944) (lf 1108019656671526954) (lf 136355549855944) (lf 136355549855944)) (lf 3211631)) (node (node (lf 26941189349415) (lf 9372026971011221946454) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027432137) (lf 7453160223793056235534) (lf 14027432137) (lf 14027432137)) (lf 139104933028053) (lf 9297942718657935556624))))))
set_option maxRecDepth 524288 in
private def p23959 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b2436086c30ed61b5c3c487a301a6175c4128a0b141227fc39580af0c76105c33a867713da281427e84ac8e57025414981950d6a1abc35386d70e56034c185882505c602b44be47158d8e1c52471c54706520c8c09c8e69113303ac00348518d6a1acc35886051017154c2bf47a98d661ac42f286048a4f069413241eb83d61abc35989b10d6a1ac42d18527090212144d1832d131d1c6e11783f50bad1c66164867e8a4f149c35a86b103d6168c2d286af0a820ca418e87190e36226404481728e371abc35989b10d6a26bc35889b30d4e151c194832309ca0b3433f86bb0f620c1414d829d0d7e24344288787027a175c02983f1131d1c6635786b313621ac44d985470a8217cc2fb8de88d770b34272863b0cfe1e742e9c7b30f61149e35a86b103d6168c2d286af0d6626c44d789b30d4e1504194831d0ba6243414d822d0d761c6431d879d0f3e1afc36087b10f12175c29383f50cfe202c16680831ccd1c6635786b31362151c194832308f6120424284891356268c4c78851083204f4734804d000d1aee35886af0d6626c42fa89b28ba71ac435985d30d6f178c21c86048ba71abc35989b103921ac40f589b30be203cc2ab8253056217d42b0855d15862c1c6ff8b09036a1c2438686b70d761ea43cb86570c3a127c22084268b9f1b1c37a41eb8b9e07ac2aa86b10b16238c2f986af0b1a1ad41d785ab0ba626422e7c5cf03d71abc35989b10d6226cc2fa898303421abc35a89af0d6226cc353807503ee24ec11482cb03d61c6438d86bf0d861e1c3db867f0a4e175a4c1c9830aaa154435786b30d6a26bc35889b30d4e1504194831d02e6226427282cd0cfe1ec435f8787149618146dc832d0b5626440d283ed121a26b611685d69307155435786b313621ac44d989830c0e17e4525858b0aaa1ad435888e312a307dc1d785aa91c70c8c18e831504ca093c12680ef0585174e35786b5135e0fb435889b309c201d435989b10d4e1504194831d155e2264040808502de202c0778197045e094c0038151029639a44d688e310a213fc24485310eee1b0c36c878b01a2174c04a8950955f138435382cd0cfe1edc361874f0721266e1618dba8b9f1abc35989b10d6226cc35a8327063a07ec2d285ab0aa215542bf832d0c0a268c2fb8aae8b9b173c2a885cc92a31abc35a89af0a9614e419383150b5a08641ef89510b66266a525ca4b00c62b62734c54706520c8c09c80170279399e0b98898955f2b6452586af064e0c7455781fb03d224ea6ffc5ed1bfd39962f782c101de094a731caef07762c126e0c5e51b81398635a86b10b12168a72fc17f02b11e9e01c87078e0e1b2e3d386ca9cbb000c2a08329063a056472dc07d02e537fe35886af0cd213246de47118e2237fc1a14e59864e0c54011801d0425395e22f83589cab03c40034e53894a104a728c6af0a36153a727c237034a078a318c5390d5e18c2726c3150a7206320a6c14d000d392e0cd816e9c930b5c0cd814f02dd391e3cf86389c7338e42674837813a026c41b4e458bc2155a721c73506853906249843e9c6b0fe42878e3d1c6a153c1bf8e3f89260cea71ec4e709d20cea71dc8390132211a425c109109538d61fc8e350a9d38e621084230bda134a710c62d1c4218ac2f48007069a11b271bc5df0c5538d61b383dc8ef30d2c003463187ba0f842c885c88c5b18b42a9863082e3066c27b808902e11d863d987608ea31b143bc85308e3b13840f583910e3a1dec3a847bd8f7e1ef2372c7ab0dc934f669e84a71a7538ce2c585a89c63162c2d34e2f846e0b540d281fa9c5b06747118547065538ae2f38556826f067409b4e298b16155a559cab3156a0caa713c5610aad389620a8deb9bd61b92711c19d027506260cc82f3031138862b585690052001a35ec6bd0365387e6f587089bdf11146f783429c3b15942ab46978d52140c34b4e1b8ac6155a70cc58f0aad385e31e862e9c2b1aa434b4e138f661bda708c7590f5b1e543d64e0f8bd6155a706c70d0dcf1e0c3734e0b8d6a1ac435789f10b6227aa704c2070416296a0a9c5410a720ca418a815309a203b40c54e078a8214e407980ef09a11cee3b7873a8d7b1c4420a86bd0ebd381600a80bc9c071af43884e018e220d146ffc6bd0e7937f635a86b30afe16041ad81c9068206cc6fdc73b0ede1c3a6fcc55b0afd37de6f683449beb156c2ab4df3888637c61a28def882a37b639a8deb8f561d5a6dec6b10d5e162c6de85ef0cd137a621f89a29bcf162c6f2c5ef0aad378e008839d067536f62c585410a7236f46ea84ce9bc31ad4358839d0b451b7e3d386de9bbf16d42d889949bbb1dbc3ae475b8f061d6a6edc6b50d661ac43578a090bf2282a6ecc37f0b45375e1b4857e9bab1ad4358839b0b45374e10581b69ba32c0c1dd8aec9b9f00440034dbd898a36f26e6c55f07b52bd62ac8af49b971ad435885a29b9300fc0724dc780da2a726e2c0d7002a02fa6e1c61712fd27be30a89ee9b7b36f4549806f15a1370635986b104c6181a6dfc021000d36f60368071153136ee07982529b731ad4359857e9b6f03ac00e80069b6b00540034db38f561cd235cc1b70d721c2a6d8c6b30d6225144b385f912d136be22f84269b5b1eac3844dab87760d126d4ca89040e29fa6d3c56b0c55369657e8207157d368e1f8822d0ba9) (q (ReplayFast.packedGroup 6 0x40416281cf0c7206bc30789d4858b001400086b50d5e14e419483150ef200844f68a13031e026c47b42598d5e1ad44128931045626ac435802d0d66282414e8489032a01d43538015002e006c00c825901aa1b5c36086ef0f3e0b1409942598d5e1ad4359854b0a720fac4f683e10ab616020a5c6af0d6a209400280010d6628244d5886b053a12240ca86a7029609641f783eb07e602044f689d10ef22764498802d026a2854379801700321c7a4ecc0010d6a1abc00287790d62282c3598a090a9614e402189b1065a15dc05b839d13ea0f6c2fb85c9119a29d20a5c6af0d661ad450489ab10d60a7424481950d4e088c115822712fa24c44a081bb029604d450a86f3002e006c38fc6c514d61e94162c9d50c1e18e212cc6af0d6a209400086b3141226ac435829d091201d43588a0b064e0c8c4ec802b005e00b44e88931058a078c0a5808f04b217dc19689f484b3370453a414b80560c8c19386af0d6a00b449882c503c606843598a09053a12243588a0b0d4e052c72789890bf21c7c12c42c58d6a1abc29c8329062a007c01181bb14a2063c4be809911ed052e35886af0d6a282c2a0832906460c7416682c9058a22ec4c489c502de393c0a5801f037623dc528809912f927660ca813501aa275e37787a10dad275635a86af0a8e14e4191831508e60a344dac9ff020e07aa3b3c4ab14090d3e3628766869b1ad4357854b06520c9c1a7801b069a27b407289d1104a00bc04d8a1293631abc35a854b064e0ca407288250a720fac1f789ed01020e741ee49ab9cd2264407589aa8e471b1c39149ab9346001a3dfc20915811c863df87209347151c1948323001204f24c8c3290646151c09c498f888a27fa4c2c7a50ef61bca4c1c2250bad25fe55c8acd040e2b9a4afc01f000d05ae166816a87cb1ad435783ed07ca27b238cc5f90e31251e35a86b30d6218142aa85a48ff31ad435987f88ee3236c3b8493b8dde1e843ba490d8d861b6208bc5470a720ca41918315022e388c00a818e91f31b24478c6fd02f523be3c288db8f7e1bf2467c55b0b911e4e3d58792919b155430248a781ce209242cc61513fd214635986b10d5e283430a8a02904f26042d989f090270c9c191831d062a00640118e2c90171ad435985868e3f18ec38f87b30f39200e1bc83368ff71ad4359856103b216023f5c0470092161a3b5c6c70db91d1635382298f3a18ea042c6b50d6615840e985808103021404086b10d6a16ac3598229034a168c2a88580810b020404286b10d5e1acc4ed89dd130a1cac2fc82291cc206ac0e98b0115b21abc1938315042a2b0c103895e84531ac435a82290b551cae35a86b30d62181c2aa85a289fb1bdc3d986ec81031acc35789db0d62277404085f909fa2612040c6b10d6a16ac03a86af13b21a9c2a58539064e0c542d18e610b16163439588a70102204c0cb822f07ea175c3c786c50db6034404a821907be257c04e89d48e571abc35889dd0d4e150429c831d062a064c27282cd0cfe1ee436286fb02d204fc16184d3136a051c4eb45fd8d861e2a27ec6b10d6a16ac0fb8323063a069e2f98264810b1ac435a85ab0d661abc4ed89dd0d4e151c1948323063a069c04288a7001204f427e8859130a122414e86bb0be6003c13244fd8d661abc4ed82970d6227742fc86a70a8e0ca419181a7010a229c09e86bb091221620d3c6b30d5e276c35889dd0d4e151c2a0832906460c74114800b034e261409e81730bf20a5c42c88a709121aea114c327063a07ea056c10103d6040c05782930d6a1acc35886af0d4e1504194831d015a17cc27e88fb11ee23e435d863b10f61e7c0b986c10f12175c114822f119e02043f544fd815a17cc08081eb020602bc1ad810705261ad435985470a720ca418a818f031613f439585fd1b8203bc12981550ed61d1421384730042001c3fd8a2d04da28742b6857e8ff71ad43598327063a00240fd87f98afe1ad435885510b491dae35986af0ced1d1635986af0d4e151c29c846f14021d0e31d873f86c61e8c3c687448e570d6c35a86b30d62202c30344fd86b62142056c10103d6040c05781070a720ca418a80ad0e5613f40c7472b86b61ad435986b10d5e0c8c18e88fb11f223bc2fb80f91456236c2c381df04c913f6080853906520c540c580ef03d61acc3578323063a13f41328013000e005400f8a1d04da28b42f586778aba18aa27ec35b0d6a1acc2bf84198aa6093a057c6b50d5e14e4194831507e20fcc1f388f7104a27b4057818e815b151c2a0843f05261ad4357854b0a720ca4193831509fa02b40c788f111ee1064116822f119a1fac07280e3001219d601e8006815b151c2a0843f0d6a1abc2a58329064e02b447888f70832089411788d90fd602a40038dcf001a039a056c6b50d661abc1b187450d861e8c33a8a09044a08bc4bf80ad104d19d62a38541087e0c5429c8329031603c435a86af0d4e0c8c18e863b0c72183c33a89ff1bb611cc4c4802104ca004c00346758d621abc1128229045a08bc33a85f9105202b44c046758d5e0c8c18e8675015a200c3fd85270ff119d63578323063a251c49c8527120513f629c8329062a19d427e818e8ceb1ad435786a711ee0d8c2eb87430f421e2227ec09508120a4c0ca86b50d661ac435786a70a720ca418a818b027e0d8c39f87430e8a) (ReplayFast.packedGroup 6 0x1ac450582cd09ca064c2a08539065a020403d83ef02d20e3c09f8dbd06f6293c269876681931ac435786b514160b340c980430d6628242a58329064e1bb43ce80c91312032c4358489053a04cc098802b01ee039c4fa8825005a00bc49889d1022206840d2894100f2089c196808107de1c72088c6a706460c7408a40cb8a8e0ca4191813900861abc35986b50a960ca419380cb104a039c02780510b0d032e35786b30d6a282406589ff02360a6c088893082371abc35a80c91312032c4ff86af0d6a1a9c3ce86b3141211ec2a3832906460c7409e88e30016045613285f30c75044619483230a8e04f473486af0d661ad4504847b0ee61ac450584e503261a9c029804b13a20fcc298850511ee044400340cb8d5e1ad439486b114160b340c986b314121a9c08c8115023a046c47b81eb052a0b9418586af0d6a1acc2a38329064604f4065814d104a013c2c3414d8d6a1abc11589310096001a065c6b50d5e01440298825045624c2064c7290dfe1bb435886af0d6a282c166819300861acc50486a70a960ca41938297016621ac0a6852308f612144ff89d11322046408e88f703d60b94185817d012a038c41280cb0d6a1abc2a38323060608ac064893102fa014c47b81191c45032e35786b50d6628240a6848513a211ec4ff85230dda02cc43582970e521bfc3588a0b059a064c02186a7146a046408e88f703d60b94185817d0456032c49880531421053635786b50d66282414b86b1141617e43a240cf8d4e18ea059c2970326122407a813080871ac435786b514161acc5048075135621ac0ca8489053a033c4c480b304b202cc00886af0d6a138447b8043135621ac0ca854106520c740b7813f029a0b2400389c50f5e053c17086c9140a1bf427f817885931ac435786b514161acc50480cf131217e4164801100861a9c0a68007138a053c50284db0ca219ea059c6b50d5e26ac43584e111ee04144ff8101002202cc02185470a721bbc3cd846e8ddf1acc357856b050a17ac31540cf81660c8c18e808504ca02cc2b086af0d6a26ac43586b710b203ac12280cf03d61cb437748598086373a3cdc0f3000d1cb635986af1c6d1bbe35786b30d6a28242a38539151a11bc42c46b78d661ac435b46d981d2001a292c7a10ddd13860218dcf059714e4194831501d603bc0c542599176139407a816b09fa04c2059c0430022226405942298d7e08a2059c6af0d6a26ac43580b30086004400386b114161acc504854106520c7406789890bf2096453a80f501de05bc45d4259935602cc35786b510d6010c0088007019e1acc35886070d6a1abc2a3853906460c542ef85e3051a11bc4da40cf8d6a1abc29c8329062a091407781eb0316040c47b40b3816629ec35a86af14fe033c529825912fa36a41ec85cc84b329ec53f80cf14a61abc35a8327062a08541ec8565016d033e35a86af064e0c5404a8205042625f2059c0b3062a0c9c10a81fd14f62a0c35a86af0ab637f41d980b78b12171a059ca7b0d5e1ad44be8da90ab6029e2c485c880871abc35a8043007a007400f80a9015625f42e680a71b5229ea053c6af0d6a010c4d5886b007a029c47b80ab13da1424054897d05d2008400f801d012a1acc504829d0912065403a86b114161a9c2a08329063a2754081860f03d618e43cd879d0d921afc37e86f702f604fc0b788bb09ca050c0b589c501ea090c4c4403d8d661ad42a58329064e039401f803d0b0d010e35786b50d660c9c18a882504b202cc0158015002e006c00c804313a20fcc05b897d1bf2086a05bc6af0d6a14e418a8329031e23dc3598a09135621ac14e8489032a01d435382230132035452986d713aa1b043078e4681671abc35a8825135621ac16280b313a200bc05b80cf02971ad43598df8819f284c51086b50d5e152c29c83e114520f0c4f640b78d6a1acc00e801f143227542ae857e816709640a586af0d6a20943598a09135621ac14e8489032a1ac450586a70a820ca4191831d09c2025400e801f016e27b41f5852512fa02cc47b8509019e0c0c11389411c9e26242fc80f50c7622ec3cd816f0d9204fc47840cf8d5e1acc35a8a09135621ac14e8489032a01d43538323062a034436b82cb0d820b9406745258d5e1acc35a8a09135621ac14e8489032a01d43538323062a088c06886d705961b0417180cf8f3e07ac31c860f051902de270801f012a096435786b5135621ac412814b0d66282414e8489032a01d43588a0b0d4e02d405b88f712fa0ba411182cb01a2033c29283ef025e02040be832d0dfa27d436485f70f3618ea165c6af0d661ad4504829d091206543588a0b0d4e0c8c36b86d90d821b0c3cf872d0c760c2c2fc82cb1312393c4a044e18d5e1ad44d5886b104a0964162854b0aee0c9c18a89b109c20d3431844e184b21abc35a88250d6628244d5886b0912065403a86b114161a9c4f6871f12fa173404e822314ca297406883c107761b6453086c3073a1ddc04084e10a611c7e1938315069b06ec10942c5800a000435a86af0d6614e41948315004a00840c788f70abe0d342bf89ff0ef204144f6809b14a5096635786b5104a001400089ab10d6065403a8931005a08ac12c880b058a1b0436b80d5019e0fac04a89ed0ef226c2162c22b005a1abc35986b514120a7424481950d4e1bbc389879f0266))) (q (ReplayFast.packedGroup 6 0xbc50880790a4e2502057c6af0d661ad45048327062a0c7419180c9020200fc716886b053a12243588a0b0d4e1aea056c54b00861abc35986b514120c9c18a831d06460324080803f1c5a21ac14e84890652039c41286b114160b3427281930d4e151c29c85f30d6e19fc3d886bf0ee61e7431b860f08de27fc22384491492289c0668530807f1ac435786b514161acc50486a7052a21ac244829d007e17cc35d403f83261ac435786b514161394166802b022e27d408d80ad02d2151c2a0843f001a03cc0578081007e0cda057c6b10d5e1ad450584e5059a00ac08b89f502360a5443586b31412122414e81110a8e150421f80f513120c8c18e80f3001a09940c980ad02d2010c2a58329064e0cb408a88251b6a038a056c6af0d6a00ac08b89f5052a21ac3588a0b09ca0b3408d86b31412122414e811101ea262406481010d4e151c2a086f70df61afc36287410f72033c2f9843f0196020419689d1015a19f412189c50ca2281420b89ff020a02bc1b140cb8d621abc35a8a0b09ca00ac08b89f50a8e150406785f3087e03cc00686f90d861d3c065838d066e0dac0d3803f80f6209401f8006834f0e342a5853907220f9473083da819f1bdc35f879d0d5e1ad414a886b0d662824244829d019d04460c981108237032c06481010d6a1abc2a385410a720ca41918315027e062c47b8143028a271450284d30cce089a08bc0cb0192040435886af0d6a282c16684e50d66282435385470a8214e41948323062a17dc2408117027e062c47b8145140a134c267864b081219ec3da86c10ec610b407b81a6822f1abc35986b514121ac450580c902020b34272854706520c8c0d3848103260a7407b8111826a13f40b340cb8222032c35a86af029e281426380c9022e040435a86af0a8e14e41948323062a003400380150036063c23688f713fe04140d341178996381a088c0cb0d6a1abc0a78a050996381c35a86af022e27d435981110aa615fc35a86af022e27d414b86b50d5e032c09f811713ea04443598a09064e0c5418e832301920404716886b053a12240a78a05098e1ac450582cd09ca064c35385470a7204bc0b386f70d7e1e7431d86390bf2183c4c4846f048e26d208bc6af0d661ad45048327062a0c7419180c9020238b4435829d09121ac450586a70bee08a408d41118d5e1ad41938315063a0c8c06481011c5a21ac2a583290086039c41280cb029e281426385470a7204440038259052e00b449882c50aee11b408b89ff020a23da14bc6af0d6a152c19383290086039c4128a1100f60cb404042598d5e1ad41938315063a0c8c0808e2d10d6152c194804301ce20942a3853913a200bc1628a2708da263c51041118d5e1ad41938315063a0c8c06481011c5a21ac2a583290086039c412833113a200bc508807b022202020a7c49f029b16341cd8388822f14e408083150652063c35a86b30d5e151c08b8021003e21ac236862913a9032e064810100861ad435886af0a720ca418a818b11ee032c502814509fe28e414a886b020607ac0a680f51312053c5508593048619b20a7c6b10d5e1ad45058651048627120a6c6af0d661ad4504829d09121ac450582cd09ca064c02186a70a960ca419381670dee1afc3768773026a14c401580cd114d032e06481010d5e1ad42a383290646069c0a686af0d6a0c5429c80c902020ca40c588f70d62151c2a08105020627fc0f580cb04b227d420b84d108de164c312866a81971abc35a814d029e032c4fa825981ee29b20a6c6af0d6a0c5429c80c902020ca40c588f7063a050c4e2825913ea0a5443580f7029a192c1614295819204044c842598d5e1ad418a853901920404194818b11ee050c4e2814f0a8e0c8c113c0cb034f04e443540cb8d5e1ad418a853901920404194818b11ee151c082810313fe07ac20b80cb08dd053635886af0d6a282c16684e50d66282435385f7090219ec3da86c10ec610ba088c6b50d5e0034197833313a227d4088814c82f31ad435885aa829f0c7418a85930585032e2ae86250aad032635886af0d6a282c16684e50d6628243538323063a032435f87b101961c6433f81a71311032e06486bf0f621d3435886af0d6a282c16684e50d662824353854b0a8e150429c80cb0016053c33f85f30bee27d40bc80810b4639842c6843f06d60f6c1f2839100f6209401f879a82f31ad435786b114161acc50482cd01921afc3d884e50d4e19fc2fb89f5065a053e06581df1015045635a86af018a01e44a0800b034a015c734805c8197032435f86f70d621abc35a8a0b09ca064c02186b31412152c194832701ce20940a785f9131204540b580791282069440586af0d6a032435f811b019627d208ac6b50d5e046c4fa854b064e0ca402180e7104a1d343588a0b09ca0454196808100f60fbc1c8414f8d6a1abc06486bf0f621ac450582cd09ca1a9c33f41158d5e1ad419483230a8e04f443580f51312152c193804301ce20944e8880b022a069403c8940829b1abc35a854b064e0ca402180e7104a151c191813d142a00bc435411b8d5e1ad43d886b114160b3427286b314121a9c2fb867e82231ad4357854706520c8c07b8110822b1abc35a854b064e0ca402180e7104a151c1918a11005e044609e886a81971abc35a854b064e0ca402180e7104a032435f874d0dee) (q (ReplayFast.packedGroup 6 0x22f407b80f513ee262c1968265034a024a065c04d0d621abc194854106460c740b98265117a03d44c5404186f20102027c6b10d5e152c29c85ad07860f844f840418d5e1ac4020886d0d661ad42c381d9009e20a4054cdf900f7152c29c8327062a01ea020c04102021ac435786b3141a274c242803f07e200ac0ca829d02661bd4398874906c501e6263846a80831abc358899110da274c01586b50d66161c0ef80410d621abc3598a0d053a013401f86a706460c74132898b00f20a52020c6af0d6226444368539062a0ca40c788fb13a600ac0208a7680f31ac43578539062a0ca40c788fb04ae29ac020c6b10d5e1acc5068485007e0fc435385470a720a740828a0308e6183c39f8638807b1ac43578539062a0ca40548017031e23ec0c88019003600ac01f86b300f2274c1f886b50d4e152c193803d0b0e20a4020822f10da032c2ea85ad00f70f8410d807a81971ac435786b3141a0a74242803f07e21a9c2a385390f161e3c3c6877b0f461bc43a3863902660d84307844b019502a635886af00f2274c194854b0a8e14e41938323062a039441480a9004e009409d818f10da23ec0178a130132052c10d898081531abc358854b064e0ca4072882900f21ad43598539062a161c0a583e100f606ec10d407b8d621abc4f8803f130216cc0bb40798d6a152c03c834b0152156c31886b50d660c9c18a834d0b0101e635786b100f620a44f88079022a39640bbc6b10d5e27c435a89810b9a027453241158d621abc4f8811500f201ec41486b50652151c29c8323062a04ec0c7886d11f6026c5098a65005a173438f8932822b01e401f83e90d5e1ac403d8829045e065c35383290a720c540158017031e23ec04d85d501a61e3c059c77b0db501ee194854b064e372203cc00500021ac4357803f0d66151c29c8327062a16b42d989810436204c0df80230032009c43689b31c420a5a026c6b10d5e1acc506803f0d4e17cc0268e6910da065414e84890c761e7c3d086d70f1201e403a807b007a20a411783f50baa03542d6802f005a274c49980a913e21c7c14d40a98a9614e41a583e080f701e403a86b10d5e1acc50685f3009a39a4436829d0d4e122431d879f0f421e2436b8195007e025403d8829015202ac4c089f1044a0fa42d985d480f708bc1fa80d080f31ac435786b3141a17cc0268e6910da0a7435384890c761e7c3d086d7032a00fc194854106460c740b988bd016620a411783f5022a05dc04a801f01a2034c03c807b005e00b44a189dd13a624cc7278179865a18320bbc03f0d5e1ac402680b3105208bc35386b3141a17cc734886d053a122431d879f0f421e241fa85d50b5a152c29c8327062a05dc0bc802500460f8410d8826853716cc4c0417982f2031c528812f14a505e6518812f146905de35786b1009a02cc4148115007e0fd418e8541065205cc45e86b3141a17cc734886d053a1a9c244863b0f4a1dec379879f0f421dd40ca8539062a284c5088a15026605940808531031e05dc47d4115807e08bc35386b10d5e1acc50685f3009a39a4436829d091218ec3cf87a10f120fd42ea85ad0dae0654194854b0a720c9c18a802b0036006400b801501a6063c1f0821b11f627c4052898081670ca42a5832701ce0054071404d81660de402640cb88e6280a026c6b1009a1abc06588e310d9032e05986b30d621abc4e9802b0be6283401f86a7053a0a52026c0b30be61ac435786b3141a00fc35a86a7009a274c2c384850096011c4368829053a032a026c6b10d5e17cc3598a0d007e1a9c026804910da20a414e8489019718ec3cf87a10f121c6a059c6b10d5e1acc50683290646151c09e886d09120a742f986a70c761e943bd86f3032a0454080813305361e7c3d087750f3a1ecc3a6854b0a820c9c18e86b70592032c19689dd05c205cc07388bd105202cc016898b126638bc0bc42e1807e0fb435886af0d4e0ca42a08539063a01d436c816f117a138c298838f06f6133c50384a109462a6a065c6b10d5e0a6c16486a70be60ca41918547027a21b43598a0d022a04040a38541063a27dc19d80f7117a032c0b742c986621ea208ac11506d20a6a08ac29b0d621abc3598a0d0be60ca41918547027a21b414e86a7091218ec3cf87a10f1200fc35a8539062a1adc23685e50c0a0cb44ee83ed058a04544d9828d0ac216040dc898313010b1635986af0aba18a214dc6b10d660c8c35a85870afe154c2b086071c9e1fe214bc47302290a561f884850e8509660778006845318b408a42278bbe069e2ae855682d713940b5811b0cfd032e35986b10bca03bc065860482cf00341b58336822b1ac43578851022a280a0a4c4290c09051e0ca829d091204c44c2863a82871394166867f02ce046e3dc877b0df5045e2ef8556822b041c54641118abe38a2057c0af116e226c0a4887a815f02bc47281451385033e2af8556819b012407340cb8666001a064c6c70e0902be0a3814311e502b6159895880870da419c403f8d6a1abc2a08329063a010c01f8173117502062c5866c807f010c35786b50a960ca41938323063a0c540648101007e039c716882510d602b4040807b142204bc51840ad8d5e1acc35a8a09064e0c5418e83230192040401f8e2d10d6152c194804301ce20943588a0b015a02bc2fb85f913ea262419689d11016) (ReplayFast.packedGroup 6 0x150429c8327062a0f44010838b070e02fc06184d10316054c22f800706a601fc06640ad8ac2157419383150ab60854251831d0586017435785c50abe1414057816f15822a3c0568ac682df0ecc2a886b50d621abc0b7852704ce17544ac86911bb20fb22eac3910d2216ec35c878082df01b454f40af863a0c5416185530d5e0ca42a385410a7213842ea8ac1151e1a4415984ff06fe270c2548abf01e6109c1298473023e05bc05745d5840e371a056c691015917160368aa08a4f154c2a3853904a607fc07580f308d914162a985510d6a1acc194854b064e0c8c18a838b070e381c129828d003a02fc003807f0fd6039a27fc5511b95128e18e83150586156c357832714d2299410c8a550ac215741598a5714ce38243488958808b268c02280e687df1eac721405d87de017452d855b0ac215742af8add064e0c5410a8323063a2acc56b8ad10a96151c29c8acd07b60eec27e8a7f08e60a34136844b1325120600383290a8e0c8c0908045027901761f7805d14c215842ae855b15e62af41038327062a085457c855f0a96151c29c8323062a0f6c27e8473051a07fa02ec55d00b90b865828207159101762b0805c83ff1acc35782e080bb0fbc2ad805d0d661abc2a585470a720c9c1918315042a128c2af83db09fa11cc14681ff09020b8617084ff0c2618444a544ff8d5e1acc17081eb0c2a25da240c323062a13f414685390a8e11cc35886af1ba22a344a4896b12d2258c326810901de12044b2815511a507fe1918315064e085427e828d0a72151c23986af09c225fc077848103fe081c1f2869114f6112c4f241ff827e1ad435886a7141e2b0454481ff040609b422581eb134e26a44c986930c9a0ed44d285d502aa1e1447c88de89fb00740bf80c289c71eac3bf44e19606081c56344a38d661abc2a58539160a2b2458582070abe0f6c5778e6312ce25ac3098611071f38040db436381860554240405d864e0c54534805d14ca299c10c869106c61abc1c7896a894327e432789fa8903154c194854106460c7418a8253051a00740bf8007017a396c0ab447b8ca6194401e43ef8a8214e4193831d062a0b0c26983ef09122b7c5688a930956156c56b84810ada15a410a847b15b9120656b8ad10d621abc2a58539159a0f6c1dd848113d2193c4f344898a8214e4269831d062a0b0c2ad807115f62bcc19383150ac2157410a8af908f71a4423d43ef8a8214e4269831d062a0b0c1f78adf15a22a4c255855b15ae0f942508489136d12862a585391b9912261f286af1c16193c4f443ef863a0c54161855b00e2150429c84d315f62a6457982b3040e0f9455e83ef09011216008833689031ac435789b7137619344dc447b8d5e00f44bc865112b1112649b85af12690fb63588b0507220fb21f7c54b0a72159c2b683da80bb152c29c805d07bd0fb64aa864d12ad0f962da85b3007d0e4654e82b316090e3e1dd855f14b90d8e704856114ad0d365498ad10d5e150429c8adf09a612ac34889e880bb15442a5853900ba15941ee405d8d6a1abc19383150b9a171c2b3821280b70174000805a8697064c07b829902690cc635689ac865f144435243038a2e11aa170c94f1b8625ca164c27f04a60bcc09042c5880e0904072429d87fe13a42a7429b8d5a175214bc60309e21a320b9c19b02e50a560958125002e0a9c09e42578bd608a6079842684370b3433e41a58a3e0c0435286a30297179c2ae8e2882770034401407b823a0a8c03d4131891a14541fc854e822b007405d40f58a621dc40be40cb8a6224ec098407b892204e2027c0171131013600e86d8807b00f402686b10d5e1acc50683290a96151c2a0832706460c740068011002605cc0738265027a22f4414898b10da03d453a8a150bf600bc4fb833113a500f602780070d5e1ac41948323007a00742a38015027621b400f80410d6a1acc18a807b04ce0a342ae85eb0b0215fc16281c906b611040658115015229ec0978a1c822b2a0c0978a20819729bc53880a98e2206d203dc6af0d620ca4191803d003a151c00a813b10da010435989b304521acc35785470a7211b423985f10ced013e054804d0d621abc3598a0d0652151c191807b14ea0de409e886d009e27dc2fd898b048a03ac16589b314d6040c47d40a9800a1ac435783290a8e0c8c03d8379027a21b402789f701ee045445e404f809a151c2a0804e80f701342a385410672013e079843e807b00f41b4804e80830da4020404f807a010635a86b30abe15fa01ec6b10d5e0ca42a585470a820c9c191831d00820394414803d027a05cc43688bd009e03dc06589f701520cb40428e6100f502a635786b10a960c9c194804101ca20a435a86b3010a02a2027ca31142a031c528403d807a1ac435783290a720c5402788fb031e063400886d881270e74046404f8d621abc0a580750a960c9c194804101ca20a43598a0d007e151c29c8323027a21b400881a513a6086c01689330126294453880990136013c4c089f114e60f742e18de08437010435786b10a960c9c19480e51052052c2a3803f0d66283403a8323027a21b40d289d300221ad45098a21142a026404d804f012626044f88a290b8a16020d2c48907ea08bc0cb802f01aa0d8c0bbc6dd0e621d220a5c03d002204561948541063a09640b74093809a1ac43578323063a)))) (q (q (ReplayFast.packedGroup 6 0x1aea366c00d06d60ce2364c36506a91b1e1b483348d8b157c1b483548d87003419c46c187ee0cda35dc55f0d751afe13681b68d770da41ab46b98b0615fc15686a7891e13fa352c35b08520ce2351c33706760d6c21486a1868613e66f68410856f0adc12842b985720afc19542df89f20b7c0b943ad875a0cea34fc443088e324a34ec2671cc91a560bf84fd017a083407346938422070a347c2831cc91a36131867c8cff004c19d467d8bde0b0407782508cf7004c0d646798d1e186233bc29b0bfa18520b5c19302d5080e2d68202834b1abc0d241438326050a336c8371c750d2e241834a859303ac164421b8d56086a32bc6ad130505a60c981688ca71aa434a40d5832e0352068c19701a1175e35685d6826b065409a4133832a04ca328c6ab0cfd193e35586788c9b1dec3a346498e4a1baa31dc7250da118e63b786e88c6f1dbc36746318f421d8a039c7b300e518963d586cc8a631df429846158eee14c2309c7750a6118463b9853080e71b4c039417b832205ea069c19701a505f60c8817c8bf70fc4198432f8d5e0cba14bc6b1052d024e00880928bf3004c19c45f78d5a1c6a2eac0251cad17161528e4e81cf067c07340e1833e0382072c19f01c9038e0cf80e2831f06640c7418b8332062a09ec19d027904e60ce81388a4f16346ea45058d5e1a9227fc6b30c9106360cc818c89c31abc35144a78d5e1a82251c6af0d3d1226357869c88f71ac434642c5833e0b1203dc19d00f5103601e872c87db13b4724417185b605c21c8c7a10e250c2e393830a86c70c2c398872e869b05fc05e432980420d6210ec443094a37c210bc21706220872170c05d160e1564558421386b60d0a07cc3f50a621ddc3c6878b0e35017607c86b30d5e0172101c20307762982102c03d1bf907fe225834483d712a420a40f98d661abc07c89ef03d503e63088617132d00f62b0855f03fe00f404a85530aa21ac4357854b0a72156c1f08329094203e4264866881f300f404a8327062a084c10282030aba03e40a3caf900e22b7207cc5390a9600f404a83e10d66259c0ff85530d621a9c19183150c1e11ec2068363051a12244b181010486047430382e11b6225144238417028e03e44b04329807a156c10285390a9602541f081ff01e60c9c18a82130aa61ac4357831d069a0fb4161855d04a6099c194896b12d2254c244864f16150ca601e832915de0f0c5824329894e0c7418a82c30652025472684a307220acc1e18a94894f2b341e18ad6894708141938315012a084c05088d089131ac4357896b12d2254c1b1864f15920e3c577434d83fe15446ff803d0ab6080c10285390a9602541f084890aba2b5c1a68adc8943131c1c5448195521564574447b9292103635986af12d6184c4b343ed83fe154c2a886b10d5e131433443bf8f061e5a0ffc55f03fd0d8e35986af12d618444b341ff8ac207fa02ec05d13c907fe2ae81fe85c314e42a5803d012a0f842a886b10d5e0e2c101896b12d225946d8864d1611080e170820315cd07fe0ff803d00d22b720ffc5470a7211ac01e8095064e0c54109855b040a07fc034836283ff07fc13385390a9600f404a83e10aa6154435a86b30d621abc4b1897112ee25d44b985af15822b9c57e81b7077a1c3c579876f07161d7424f840d085217dc3028b00840b0efc102820b15ad0efe3df8ab486c72b542218acc85c30efc1e18ae284070ef457941498d621abc0a4847b138219344df40af815e0d12022c0450e6d05be3ca878082a7129c6f941498d621abc25089bc822b00740a940af8e6e02b634880458f2a1e042dd403f807e0114576403f807e045202ec9930c26278a022cae5088e2a0a01fc44308962a1a01ec6af0aa61544358803d0cd60b046de403d864e0c5402e855b007a296c01f856d042a0114057403f8aba158456b8adf15ba1a4456686af064e0c8c18e8315042a2acc056816f04ce0a3407584ff02922b54221803e8293154c18e8315084e05241bf82c30a0905be0f5826d14fe03ac0b740ad8a8e14e4220846b08e603cc00e816f04ce047c30e80c30f320ecc056416f8aa60c7418a825302de0b0a01ec5610079045657f8445151900fe01f89770c3a16cc3cc80ad8e760d1203cc6571c22105201ec55f007901162b480ef0aa20f440108363071500f62ae8327062a156c10a80ad01de0174194854b0a8e14e4191803d051a01e40bf801d022a001c101846b008a048a101c4c71cb901e62a886af0a96151c29c8a6914ca295c53383e114ba081c348838b098e298c235844312ed00f619383150ab6085405680ef00ba154c35a86b10d5e151c29c825305c201e40b78473040600f40ff8aed151a052457f844512ee25c44ba85af0c9a37c20a4c553098e109a01ec5390a8e11cc2a986b30d621abc270897f07ca081c3488a7b007a13fc225834513ca280439a837f0f56109c3ab8da50bea2b0c0a48410840714e42a38473027e1ad435886a7141e2b9c5608b03151207fc225826d040607ac4d389a90d2619344d284c702aa2bf446f841502f61d5c38187ab0ef61cd4384878f0686368c0da416f81de05ba03cc5510a96151c29c8a6514ae299c1f0820703fe01e41c542e181de151c29c8a6905c22c2c0ff847302df05fc00e84810229054e074817f02550336074817f02bd02be2a883290a96) (q (ReplayFast.packedGroup 6 0x109a242c39d090921ee2aa8551038e0714127825305e208cc1528261065521de249848b06ad07ce0fa81ef065507b60f681f3065521c617d85170c4e141214bc2d9052d1ace1e883868b970d642e585cd0b1e1aca349c01f0ace1a4a435c5610b0521662c883d5070d21462228410908f0ff428783e0906f003c1d181f7011d20be0e282f7053e00e2416c2350162038a414c499092a17e2413c2fb094d202e4058386904b1434206848d091617e2409c1310a2a17e4245840c9017004c19d83890eee124c28784e707f210323d4c50d0f5113de27b8172900713cc0b94795804e1e523fdc01f0ace08440e347f989de10323f5c1a905aa06aa3dfc1d30ac206a400081c48f73009c1ac47b3894a10523d8c3f707bd1eae15581208eeb15b43ba403b825e00ea3bfc1d90efd1ea6246829c8f4b0e641b3840c8f470a843cf47a185f2047c28c818e8f3f08dc168832a825315a4094479d888a37c23cbc5f108451e562b683548f1b14dc29f8dbb1cca133a3c5c6490e791e2624587418a2a1032316c0eb050e18b433282528e5f0bcc289815503151cae16d8e4a8e23164c1c446b78b1e156c72246b581da11842f484228d67145c17d8627094d184e1cd86128d631274157813c8d5f09040734491893a12443164695893a04e2094c02508d20d62092c125000a04a231dc4c5071118662f38e1a8a9f0ebc242454b8bb2156c2a382ff0b8d151e2ad85d90b95150627484ef084914e6048808d047203920ebc1d704f6071201cc0390e81149e01c8710897700e425d42b980720ae214ec039053904c601c8130890300e471a440d8072153a195c03906550c9e24f83b307150c761e2817b01921d4a18ac3d107150b8643b8103105d0b2e43881051059082607884c902b1081606b8054837b004c0d441bb801239520dcc44b04da02a20bcc8c71232026c3f94149804e07120a3c69100f1029e00a8e54810b0064003405d80fe039a020c02706ad00fe0068336807b1a4430c4039807207f435a86b1064e0c7418a8041007a16942d183af03f6021410a863b076600fc16581bc807f00e41938041062a0c7435a86b1007a16942d183af03f6021410a863b0766149c0fe8abd040a2b8a01ec03f0a4e00e419383150b12085404280a700720c9c02083150b120854042803f007a12041dd8147155900f6359803d0d5e155435a858100720c9c02083150b1208540dc862b010a149c2a5853907b608642c5803f0afe0de417086b3007a1abc315801f0a96151c29c831d062a11cc23580ed1b9e1a544cd403f80821ad401e86b30afe0de42c0852700721ac42a585470a8214e435b820902f2171471781bb03720ebc2068e610b4611ac1ed858b1b9e092407584cd007e052457d8b0b1cc6017231dc03d0d6a1abc05b43e583921cba191c5890aad05e635986b102f21caa104c6b50d6216ac19689468407006c1ab41e98ba6184201cc0410071029e57a8aaa8073149c01c80a715e601c456b41478ab22c0201cc6b5007a1acc2bf86b1064e0c7401c814703d202140fd85ab065a251c0388aa70ab22b620f4c147007207a4101820700ca28fa101c32706460c7418a820883d3080c01c81e905970c9c191831d062a0814104c0711565080e0de803883d30eec0de41478d661ad401e85810afe051c1bc86b50d620c9c191895103c5051e01c86b30d6a00f42c0854b014e14e429383db0d620c9c3fd83af0b46155416580e5028e06f60388acc828f152c29c83db007a1acc3578547077607a40de80230c5611cc02e814683d300446e78541063a02340778e4a80731acc35a803d0b0207242bf835b0a96029c29c852707b60c9c18e8ae315a21e240f481fb04060f94104820714c22af46e2801f017e289406280390682112631d873c84070c742938789064e07a40fd8ad115c6152c053853907b6080c55e82cb00d22982165c01f1b9e0b2c06142038d661ad401e8581064e0c8c0d7820503c6371410141e98a4e1e245558ad10d6a152c053853907b61ac42d5844903d20ebc52244498d6a1abc224478995a21ad4358878b0b560ebc3c4478b83ee1e260318a448b63162c72244498b62112449c45b187ca1ad4357893d0b6224fa3c1c58d0f030e8c1c3477f8032070a053c03d0d6a1abc05346138b1a0e1a182c1970c2a184c486852501a60c1409a477d89ce134a3bdc0b90ee11dde00983368eeb009c0e34773842e0864013823303891dc617e818c80a7014c155813c8edf124c24583508ecf03b421147638bda132407884248ebb030c05e874f846a039a3a6c49102791d2604e80d28e8f163c6fa4745899203c437447438316030a3a0c2d504620caa39fc56506a91cde5248a4706551cd62f086030cdd0ade2f7825f056d1cc624b81388e5f09540d5472d877e1c32394c26303551c762b0871c8e4f111c136810e8e4b110c1a1471f87f60d5238ec1d303851c6e131824e8e330d6c22083568e2710e437946c386f21b0a388c45f0baa0d5c1fc83570dd20dbc25d47098cde19ac17d832e8e0b03cc1284703884a107c00184410dfb084c19c46fb86d20cda37cc43906751bde15684fe8deb0d6c19b46f38dd6109225dc4b10976153a378c4390ddf108c375c00306751ba62f684268dbb075c0e146db86b60cd236cc1d503851b4e21584108da313fc2c046cf804e) (ReplayFast.packedGroup 6 0xec61d8840c92ff143c3be497980e201bc6024977859e25523d5c6df01f90fb61f6809087430bfc3154397872e0e82177c2ef05e21dd23a0c38b0a921d0213cc02304f21eac0e24973803207124b8cc0918160eec60341bb803206ea4b5c2a302710106226836f0081259e17f84e083f307e40f8832a92cb03cc142824e92c7076402c495981e6093a4abc02506de114c1ab463b89ce13bc1c44327868a0c9c20a4209898a18ec104838a929711a44a4c02506ad0e861d0840c91e71ea41c547a58a6a1342217c483085d03e635680f88cef065c33b45cb85de23ca293c55f0a4d15962b285ca8c5b0d943d245e78bce18b23c6c5ef0f1905ae166816a928f0fdc4a5429b8bc62522112c2250535234615088d0833b0e6c0ce46198b1e1862102c0090409050e35581428c4f157431342298be208a20f3c37703cd25160768dae833717940cd45478b12151a0ebc55d03ad152e2c4854a8c77164c31d421b89ca086a46fc023128d1d8607589448deb0bd43b042db85f21bd2044c2db01111ee62b687b88f2f157c46f44a186021282020c56d00811abe20386ae8d2b03cc3cb449b855e1a52029c49b00a525562f88dba8e0b17c43824953800e01540748951855604e24a7c2cf04c9252e1fc8336929310e421185bb80060ce21c7c3c304160e3a26bc0eb049d135626b853309a905be2dd816f0e15251e2b5828b038d25162f58287049d250e275847a9283003c0fb81a8853716cc14d493f8aa20e4c19b83f9070d1d86332851109c11bb6714847a885f03dc09a842f0ec21bb2328c4e50ca124f62ef893889b7136c32746598cb2155a389c5e30e25233e2c485d9119d24ee2b181169273158c191493787aa079249ac5eb11a519de11783f50ced234e2c48df4909b1a4430e48258b1a0e8c1c446278c7a15fa27cc4f90689095e2f580f304a6189c12b48078bd638a23f4c39d00221e041c486b309020cda3d1c29f05191cae22186d289db13b4395478981de0ad4128474b854e1cde24b813c8e2f129c35b85048deb047c28c818a8113022427b46bd8472039a21ec43b087a10322e2c28b0ff5166e1ab83f906b1153616e823103f515261c483f70715150e2c585e10d0219ba1b5c31906220554161420386d6080a29dc0031cbd128628f84a6881f13a42fc83ff10490eb607884a1098e1554213437d80220eb2192c5550c0a0aa43054321873a0e12189c2ef035a1e8c0d5420987ee17b42a085ed0dd21e2421241e788620ce20f2c5910715067e0048db4833b184c2878388833709dc12e824c8117022c0ccc1e70336067c00883af0119024e2af83690b05022e045849f04120ecc1bf81e5012610a40cc84130eae36cc37a83408333127c04582090702079404985430a92102421483b30002000c0cc843f064a089c2cd40938412067c0cd809303ca0ecc045849f06fa00040018321033306640ce831302450df6104837f06750c961a28ded081d0c866f8844506410c4e2208df083cb0794189831b0649051e2238146864b2b2c0318a408413163410443219466018c53e42098a9a1e0c045819f0332127c189831b064a030405e81fd003e0822189c31300be01a451e4313945e018c52c4209803a08242cd831306420a3420485490a7611ac2e284150eae36cc6d686bd158a2934545837d036d1af60cf819d06861af450b803100661f3a35ec19f0d7e28ec50d837d0062201a104c31306420a3420485490a7611ac0cf819b14822bac5408ab7088e09b410445c58812152429d846b0b8a2bac5408ab7088e1af22e2c31306420a340cf859b082a1d5c6d986e51b5a06cc51d8a7914360df41a18807005e04322cdc443088a2a2a2a6c55d1c1d0df60cf81990336067417080770fd10c960cf81991c090c6e0cf8199056300841e880bc8413201c03b88928117022c104806d00c60794190831b064a0c4c39b84c7146d08260458ad3098e2a440308a3d03cb067c0cd80928117022c0f2807100d629620f2cacf00d2297a045c08b033e066c0f380110119022e04581e503cf24dc49a41e583ca08240f38af0841301c456981e781e2373a045c08b03cb0794567806d152d079603780711521022e00281990336055c045820915e201c4569408b856200740108015003e0014000853b033e06640cd8543064a0c4c24f84cd0be20df406081fd042a079403889350116166c50f8313064a0c8418d8ab3159629f42a4853b033e067456d828d08e6112c13685c483cb00040cf819b159e2aec49b808b03ce07942cd871715ee36b446981b686fb17c400280010a9214ec190819f03361534189819d07b60df45678a2315c22a1449b808b0b362bdc146847311a6112c2e2c24f109a201c2e2802d120d0e3631e860686fb14ec2a683db076600041c6819f033601c41be893514fa2b2c3a5808b1b6607fc56d859b8b36158c2f48556926f01c40318a42926b28f40328ace9233179412748fb85460712416c3fd105923e6152829f038923de00781f7035923ce15a832a91e305fc06680e911cb055c471c4ed02e5237e1b8801b06a91fa63f481030f9d234e55d826d1509234614f81aa916f08bc1fa829a88eb275c069447188ea14d423848a781320ba40be489b802e04aa44cc0f30be2226c129818983120bcc0c6845b1131226e2f880f305f21e840c688998a26))) (q (ReplayFast.packedGroup 6 0x29941c547318736000400286130ef20cda363c39b0d8d0a8e1e8861282271afc70f8410803325cc00c811305461cc253ac28714e9281604186bc8b3f004c0d48a870eee0ce42cf85830b0e157424a8601055213fa14bc29714092b4e0c1875c95a3048c567c2a302792b361d98344833315ac707408b811605340cc4acb80021aea1a4c349066d224e01086ba85c30b844494ac9801a36d2563c5ed083d2b162ca857e95870e6c2c685a28667000c1994ac18852214255fc55d0c652af624f879c9577162470e45a98b1a16a236dc413068210a436d4ab9898a0e6c3884ab786b617e255ac5ed1c5120f621485f88fdb23f43f6802f10792ace1cd833686670ccc21241178b16045a333c3690bf116f63338e448ac7158c31585bd0afd07060e9856103812ac61bc854e955f00cc3e64a898bd6093a3a6c2f505851c6e2f2871a883313bc21f41d18e9a2a220d5c1d104b610640d54a778a2a11ba3cfc5f101e60bcc53b478b8f160d0a0d6c013150e1e7c0d6482d905a016a4bbc28512ee2592556c56b050a14160e28233038d0cbe282832f0a2e08a2555c2a712b11066000800308320712554c23d01cd2a9e2b081c689e3122c278840c95430bdc178830f061a09942f28252953f005c0904361867e0d822e6c2350b992a762ec855b0b05002e00581a894e317941318a7089e713cc21f4a9b85ae200a54cc43714d92a5e10381b2952b1a042c585430cd6144427384ce95270a2c01181c4952317941284a8f92b21c140d581ad04ea09fc3cf4a8d86e6160a255c4ab19a233342528cca895734f425584a91a652a2e34f84451a5d2a260118120950f004c0d54a858be203cc21247418c761d021bfc4e906fe134a541c25b04ee2562540c4e909a5226e44d8a738e96049213cc27301d6008c13c8a7d14e51e8e4aa87a30e0929fe712810e8f4b139c3d2843e94fb09d4153812094f711c4237848d06a929e6077815714ef0be412949938176264c05f49598be2256253ac5eb04a529ce2a984d68f8317ac2f784a28e471c8c3e04a7186260942537c5e3000a108c0008a6294db178c21245978b2e1efa535c08d07fa02ac29c40fd825e03f2534c5d908f7169c2d182dd09e211ea533c5e30872108a3a0c48b0e812996273848b0a1a1032531ca63067115262a48e5107151ea63d4839902620e2a531c33b0f5210923fcc51507bd1c7e19c833709161fe21b6c36d0e3e15fa530c39d066d297e3cb8b3e94bb157c4f149e580be2e8a043c08709ed10be26f842e81f3065c07c46778d5a19da293c0250a4d09162b0824492c7157c4f242098b26082200cc01912c5103e207867e82d71aac0b54a3d8ad628f24b2c5e912c925e60358978844b0fa4112419d8b1a0672378c5e30de1255e2af89568407157c1014a5b80c62e9205ac0b502bd29660348c1086df0dbc14e4a57893e057a52ac0691a3519a6340866894a70dc42c24a5183a62502527c5610f2e080c1b881d90a2a1614247846e934f16344d349738ac207644b94a4d80da35a24f1c3d10042278a194c3d10651292e2ad89d294931a047194a478bb215fa522c0eb19290fb600183ec9487156465a465f80da346a2e3c38b0cbe171a507c5e1141d26d62c989b4931f164c4c74a418aba38aa51fc193032a03ea51ec289041e071a51dc0711a5128e62c68d60946f358451ac065177928ce25283bb0f3928c60e48582945f01bc6b9493b8b2224ea1c6c5df071928b62c682268e3b158438e4a2b8bbe18f43024a2980c62dd2513c0631729289634085a28cab1a4432a4a1f888e287a511c06517250fb641283a303ee0fb447b40e5847a0392510c5170911287e1368a0c943b37ac2084a1b8b1a28662f28556942f01a460a4a1580da347a509c06117451a260358d128c1b1a2430645658bb21592508c06f1a39271634089c50a85283e340860a941b129442689a908292826097810c940f01c40328bb0940b15ec2d54a0380e233aa500ccd701d2326a4ffc1d3035127ee0318b6c93f312dc1c449f780e233924fac07119d927c60388cd280a715a400280e900a527be28b84e093db03bc66c49e981de30224f3c0ef17d527961b786450afd278e1aa831b06b12776279853893b701c40358c1a93b303bc66b48f38bbe23ca4ebce1502fa03243e048f38c7a182218dc31b07a223cc35949bb81d626ea4eac0ef18b118a631e862893a717bc70c4245800a000c0e981c5048a06aa1cbc397081a12dc1c2482f87a21e5a38ec71d03a606ac41781a893a309b40da49c58cd2270e17a8504938301c40358c2a8acb0f6410885650ff526f60778ce480a7014c46f89bd025214743b849bf81d603bc64549bd8252014c05c88de929703ac4a549bb81de32324a5c0ef1909014e145846912960714029812487630ea41d849b987ae0f2c20649b7899620924a9c95300ad26d626583889363018c5cb49ad81de33824d5c0ef18ad26a66ee8798934f0c6c35983d10f2a23cc3dc49a58856104a4d1c2f30315266e0778c5c932f03cc0778cf8932714740c54851930637b442845cf8b9e1eea4c8c42b10a11c560e787150f21263e265838a93171cf43af83268e671ccc4c14951839a0c2a102c0d7000a000c102895100ad2626299853f07b50d162228344930b11146fb885085fb0bf40c54983888a0d0a4c0c4430689) (q (ReplayFast.packedGroup 6 0x29242c586810b4a10042f086050cda28ac2ec8645138a13a4206466d8b161a042d285e10c0a283c15485dd05d6144433582bd05f50bae33485430d362a3a170c2e105d623a404c896085d7026c04e88d485c3205417587fc859719b43e587c5014a1f1a084cbff00e22ff2083c2e105960424083882a915b31340388c50912303dc082485387ce07a240fc50107ce1aac0f4456f8ade155a212c425097a103239ac0f3050e29d423086f5065d180e4b282850ad62c02197c5f1157d0a2628684730a7a134a13dc28904f60caa17dc25d04c20caa12bc4c90ec619f41608e650c061cd404082fb0b1e095c197465b873638fc55946598cb61962402c5e9084d19d6007894107da19d441b47e780421cfa202c405066d1906013856d0385167e2608320892b077c1bc859e8613157c1b4857f12c6190424a83088e930da455142fd817a0bf405f47238bd224e234bcc4f0e923152138c61705ce0a4c08386970e4609c234bc6170d2d0416082810711b91f3644888ad0c2e22ca3a4c44318a500b6110802d0e91140e2808503123d129e2538aaf1019129e018802d10a50bae40f87e70f9a20141758103094d2e56103820b17f91a5e173869680bb012402e408785ae021a5bac0ef060913d624683ff08b228ac27a840c961703b401185f105062c041274ae5891a2b92584c5370a8a11b2583c131066d0fe61c9840c810b164c3c08a611bc60fe40424b058c7a15443138585047f08fc0f146698bc2162c3344b0392b22c06282895494db10e453640b78ab602da56ac3c715a92bee0ce843d0792184a47cc62f0c560bd44f745058a0a071c47c8afc884b109c2128af388ae13b621a840c811b0234276808e95bf0a147324113888e044a55bc3f9080a02f2552c3c9070d2a8e1ab8adf06a929de1ab8a7706a90cce21c85e3066a0ccc19c453b898e2092169c53b019a0b4c0b94a7188060cda51ec0eb15f52876009871c93af003402749b1803a373a393c447143a1c9a483c5df1c2d23be22184108dc71b2c3714531954a2a8c29848c7803e28f2460c4030b4d0b162c482c4874703cc18242c58f060e8c0fb883707aa0b142d34771822a048422a813c835307740d447418bda1d1a38dc07100da26c20d5c27303551c561ac86c915e51bae28986eb09a2135405c84e9070d1bae28987708c53143c1fb840c8933126427f4527801a080c36181670f2e122c2778515128e103222ec3690abe11742f4835706a2000400280430a4e109a02cc37900b111962ae8628865b11941e68352810b164c21e832d097e0e2200cc379001a1b0c00c80848cff004c33d81a904aa072407e803b08522ada1d6c4c7073a0e4c1cc8431081a19c428c851d075919c60af815905a613da2fdc8250f06143c1d180111566251c19d84931c7a1032123c243048e1c220a4c56d029117261cd8858896f143c25b83c90819153611487411509147e141877486030c0428f44b58b2612d2065c19509be03dc065450b8bf600c438a44a78a1602942da89d6844b089405282e911dd121e15e867105f6094a0bec4e5059a05a2048c001012104ce172850902f900be0178293090e04ca10cc30d06320862210c2ff094d0f7621a8335084219fc1a3837d06761bcc000800d0aa615542f685e9071226241ee85bf0943168c2a685a687bb14fc1a3853313120f7425086af01ce172418884a6894302ec25088ce8daf15645ec447580de01845be44218dd61082184c0431bae024c00082ad0d4e1aea183c48d08190c16538871a826b0c14183830908ea04d230ac6d7121a149430a830702651d46156832a8ca30b3432845cd8a0e0f9c3a841e9832613940f4821a848309042e6449d8c8a103207ac50901e90abe157849d1c45063e179818e8a3f147c0c5453b8a760132420c403140920d641a88c11082042441f48c1820604144834835918e20d408388c095ff342c647826d19b52bf616782f106552bee2b0802305062be62f2887b0aad02de2ec80b68903184c0a6848115652bde49f8af58862103235cc5510d712bce6f18a6506412bc6240838895df09b4225810c94df10e453743fd87fa2aa2477c8ef02f92bb60e58b2695d73264651844319392ba60358c3095cf15646bf4ae5891e291a567c3af067525161bb840c896b12d41c446c180da34122eac31103f5166e15381368a4f143c27384311372103424086c08247048c0958497159d117e2af80250baa251422f852712ae143c4bf859b09661032571c07100c62ed2570c373066d2b7e28a833707ee1c7a4bfc42312fe109a56ec5e30872298a00dc3710036015a56dc59313c5298e531842295b338040d94a8f859e0caa045c08b151d29c60458a7094c7022c531471f81161c7a278c08b09e11d0604587408a93022c2a44a6f811629ba532c08b14c906b604581ac8f53022c3d4436f81160dba1d8c08b07611c76045871c872f022c1cb49b9811626e2104c08b041107e604581f8887b022c21e47e981161fa20f6c08b03d9172e04585ca83e7022c0f9440f8116103a189c08b062521ee045887a9027022c409462d811618b2405c08b101500e604580388a4f022c29344bb811612ea15cc08b05710a76045829c8263022c098429581160a52240c08b09012b5e0458e50881b022c206432b81160caa56ac393070d1de6045802106a6) (ReplayFast.packedGroup 6 0x10b4241847f10a904d608085f302d6046417981890656025410f8179115622e445d88a30fc222c4418850708fe00c426e813482f3175c3c2878f0f0e1ef405985d303de22cc0bc817683df1f7c25380d282f322f444b82e70a0e16bc329416b8be6030409f814302ee1f8c45c82ff111d050e32788b30a4222c4454888b044a21d209fc7af0f6e236c2fe83311156225443c87e10267026c099409d8bc21a043028a0f0552169416a858b0b46191451580f9019600e400a855711a6091c2b981030be6192c04e81ef07c614dc1ca83a9138a05e4332815102d604fc3e688b30f6e17f40a182b9043e175c45d88950c2e22d20a1c4cf1c72000c00280ed00ae0abc08388ac827f1a042c585a30bc218143228a2b01f2032c50782a90b4a0b5401c801511a607bc1ca8537138a02742f98143027e1a54267416b8d02162c2d185e10c0a191451580f90196283c15485a505aa005446981790182155c2b080cf0be605ac02f8bf682d705ac5f38bb917a22dcc10583c3111107be36185a50d02162c2d181ef02a228ac07c85e10c0a191420684bf0196283c15482d500720054041809d0aae158446982470ae6040c01785f310561ac409285f9047107be340858b0b4617843028645145603e40658a0f0552169416a8039002a1034041809d0aae158446982470ae6040c01785f305d607c40f7829306721b0c0008003010e1ac409582398472041c23a8142852719a4340858b0b4617843028645145603e42a4423998962bb462441e989b622cc32888ae830f064c35581e911aa11e44e540838bc2234c0d285130cd100562018239140a020c071840d0656061c00a80c2813b283c2f086810c0a0aa42d280390b1628ac2ab88d3048e15cc2d1864501f2032c081802f013a05de4e4899912d2205c08289ea813b178434086050b16155c2b985a30c8a28ac07c80cb020600bc14989cf104627f44f9897b08fe0f9c018822b013a0d840bb80d2852717843408a0f0b16181451585570ac2234c1238573019e168c32280f90196040c017822d07d205c43c7864d05322b0c19c8179000202f414982ff8b6602745fa42999022208440487ff067e06c42d98d4e852725bc4ba895d08ee00c41b041918cde1444335417187d2175a081c5750b6103e62f088d30531032e1fb862915ae19a2017c5e10d0218143228a2b0b16168c50785a505aa0aa42f9864b0206155c06788d30ae6091c14c81710cd619a401c81510cda14341f1840308e6040407c811905e60cac10f802f0322248c49989151216221442286a908fe0a4c48e8507019506464598651110100be3da87b70a4a17f42eb891310861fd4017890882e3192c0d282ff0a2e0c0c20684730ec60f8c201810102e203e607c852103221e1c2e9864f123a14244654191832214243f885f7123506464648657117d03e60c8887f121e1fc448d8917123a139423f80f883230e2c0c8892f12020894465438b918a23fc11289208323064445986110f5e11fc46d88c311fa229c3f741038bc21a04302858b020615cc2ab41038716040a0c8c191032e1f92081ca9d02f217843408a0f0b1618145158a9d048e168c2d286c310821ac441a81028533162c2f087fc82f31a042c585a30bc2069433586690d361d9c39741038716160c2af886b0d0228ac2c585a30b4a17843028a0f0552192c09282990cd619a40a88103007205e4060810882f302540bc85ce80730bc401c41798be61a5a081c5a50d02162c2d185e1053219ac3348151024a0e2c2c1855f153a21ac3028a0f055217cc3258763084620ac00280bd021222b410b82cb02f2026423e81030ced0a66092805b071621ac2f086810c0a19142c585a30b4a283c15485f30c960bfc06087c90ec62b1c0b8851107620424165817908fa19dc14c81610fda01ac5ca8c9a8f93283c2f086810c0a0aa42d282ff018204941c585830abe21ac515858b0b4617cc32585cf01121a5c084438b8bc21a0430286450b16168c1ca839f081a12fc1c54697859605e423e86970cee0a6407b820b11fd173e5fd8aeb02f105865958b0d02c22c9a1a5c8ab13d60d2c2e7821a8f871f6c451889d1142229444f83f50a022352285c85701ee273214cc6770a161fbc48a89111226243c27282988a171f0c28583f30d5619440f487b70bfa22dc493850112351f0e3f987f1103e1fda33bc87f10fa1f5c4408883110a14041f381970c21142e4918929123a24bc26f82988a0703dc40c8815103a20342808852885f1f8407b881a85c3086c07b89f28533140433b422f8f9e1f0c3e587c9103e1f4a081c103120a185c49241038a0603dc0818617107d05460a88170820b08bc2854103925624cc48f8931110e11dc35583e903d1029614c842f020a23ac081899c813303043ea810905960b8404c80f7014a1f623eac0c1020e1f743ea885b92e205845b6884b80e22da241cc1070fbb1f7442d884b10711f7644880f713bd026616582e101ee21cc3ee809911111f66437809b0fb11f5616580f705c1029616582e1014a027407b87d491bb2c745a283c31685235623b86109167137432746118d561374308482b857a07e2308c6110ba6193a3fec53309d227123e2c29103620b8c13742ff85fe00e2285c2910362142a34dc58b0d021784335866909d2144c0aa84ce8cdb13a4286840c8b4b))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc3aa86df000a000c19c8337085203ec07e8a3f051e0b1c0b485290616032405e8c1a8193087c01580d481431d5c6d9800306860d6c07b833904d209ac21489d50eaa1b7c3ab8dad0dca189409780fb01fa28fc08582c702f61bfc46d8e1302d214a418581cd0366088c01a407380e60ecc22287550dbe1d5c3728db3000603241a1835b06ba0ce421480f704d6028407c812f01f6042c2848141063902866d686e50142028c0858033036503e63ab84451b660d0c1ad802b020a018408440f79b5a1b940868033036903261d98445019231a463585910f022ddc0318c6681931d5c3728625025e04340858509014203241e2835d07d600da064c2e50eaa1b7c3ab8db300061d4c064817b028203ec21486fc80e70ecc3ab8db3088a1d5436f86e50056000c6d583c307820edc4c1835b067210a407b807301f204bc07d810b02822acc4ec40f980060cdc0028c6902062fb2039c7571b5a00140e58a97036607f410080c317de1d5436f87570dca189409780fb021600d40a0807701a201cc36a40f780061d5c6d9898306b60ce421484451b561d5436f8dad0dca03dc07c8109025e03ec07e8a3f021a042c14782c704d605040bd86ff11b6384c0398169152e14a44a84109805604140368c6f0006041e5308b78820b000c19b800513ce266c081c0c3017a29841c9874e81f3000c3ab8db313060d6c19c842906be1114031806113aa018c3ab87550dbe1b94312812f01f603f4086810b00ee059412a826b006a05ec0e480c9150e14c207bc003067210a43aa86df0eae189407c8bed01ee303409780fb01fa01dc1f2803481f3000c19b87550dbe1d5c312802b000a030c05e8235080621040738a6118d219fc68940f7800a000c07b8a6116ce28745b240f79826287460f40f597e629845b040d58806153c07340d38d860de42ff85848167101c46040a58ab2359a04ec5591b0d026e2ac8d56813334a404ac0711a35022618c8214810701a46b6405783f2023a018c0711b1100be670844319c900b625d86e8802b00542f086810c0a162c2b74015941e178434086050b16168c515864501f2234c12380150cde064420683950f1900562f08681141e162c30282a91456155c2b088d3048e15cc06785a30c8a03e406585a5020600bc16a85f30c9600e400a809d0112046402b81a505ea199438b832b09f6087c12482950936016c041802d059602542fe803106621f4204ac7b70eda07a443381f1106620ec43184d9081605142564031921a17f4069833100622152016c0830182065406a8095005a05dc0f487b70bfa0cc41a589e0805b23740168331026606c409a402d8f1e1e1c05985d301a600b40f4809b11ad025621783310f0e174c0f4829902ed020e297852d0a56020c117850301aa03d43ef408387e60fd41f589c680af046450785e10d02181415485a5013a20ac2c585a301120b543228a2b01f2032c01c80150aae234c1238573019e040c01785f30c9619a402b805b012a0f8c295840d0106130c25f80c1024a026405282cb045e04241f58838814b049429780d501ea1f34052816081eb14bc07b87c307e20f9c1a540d5894e00cc07b87c2812b399432582a900720224082822d01ea025409f82cb105609240a184bf01aa041c09780a4828710341ca8e38820b04141158221085e1f1a02bc49b0d62005c02b8003017e0a5409fc51305e605540c641058266041409ac1431119041614881b1020a22d445588bb106216d41384105820a1ed41c881cf094e03dc42f886910ba14040c34133909e267c07b88948233283c2f086810c0a0aa42d2809d1056162c2d1808905aa191451580f9019600e400a855711a6091c2b980cf020600bc2f9864b026a19a4336850d07c60e5423584730ec6107408082bd0656087c06a81190312025407a8133020a1ebc3908143027e213c07b899e827f0a4409f81b104dd050e4b680f7109104fe17182e712f904ce45588b91176228c3f088b1111a20c426e850708fe065c018861500590416170865110d103d635681790662064c3c787870ba619440bb81f10a16089407b84df0b9a21b206ac0c1020a064c09980f709be050c0bb885b01ea0b2c35681710d621e143c7879100561c840598151027e0a440c9826f03620d8c3ff816301a905464c689b308fe17320a1c1930d560b3410d87af0f6e1eec3de85fd0662050c1b18291135e26544a685071bbe194a0a1c13f135e0bb4470413f85c60b9417388d8826707c410d87af0f6e236c2fe83310265041609f8143114a1f8c45c888f020a225a09ac517138502762f088d30d0228ac2c5809d026a19a428b89c4826b02742f086810c0a283c15485a505aa162c2d18645145603e40658039002a155c46982470ae6033c081802f0be6192c336850d0cca05441f1846b08e610243b1841d020204d40b5817703e2137c0f78119044a10b43b487650ed617f4198882312f600b44344225890611fc42b41ef818207ba0f8c9cd13e6268440e810512dd07be0c985f309be03d411681710f1e0d3c216847f12ba0bfc40840f591ea273c411897b14160ba404d847f0d5203d20b5c10109ca086c3d787b50f6e236c39086310bfa05ac1988133085a148c23f880f12b6229c473413393c223b44cf8133103505ae080811905e60cac10f85d702d625b43e2899e82d7) (q (ReplayFast.packedGroup 6 0xc1a1a1c5d907c1057e472815e867f11344dc43318a361222196ce0103690c8660283bd19c50c7611584808473146c11c42f185e2085218dcacb0df504ae234812a81130bc404482c2837f06fc10b431987f6184a185c4390de204c419a42dd8b1a2b0c0a682dd0b4d023621a831906160ba4202808c861710d41854319898e0c2e1148b0706410c0e1b983348603163423d41cd8792073216ec2dd128509c61678270830b03b422d801d030a048a17fc493091a1a5217ec01109010bd62998535087d0b8625783dd07090b660c98388805b10d4579802d084a25fc1a842cf88620d9c19a4271859e2b5416c8193079a09c2167c2e10aa215543778431086a0b3c1b282e9081a109c1e6800506b10b3e2a882cf06ad0bb6568812a85d700741a6423d84521a5425e8af480ff00340534047847a100c03f804701cd062e05f80c1003a1e7c0c542e98862064a173c4390bc6107a172c0010e3d0b8e24584ec85c30b8422b844d03ca0f1c1a38af306690b8622b844d03ca0b642a882e106ca0b3c36442e188ae11340f2819307090b6656a8193070504b60968dce85af003c00342cf80020cda166c40d059710d41be42c794121b8c01d42b98f3218e450442af8a7e151421f8178852731746048293166905e61b28339066a00040bc429785521a9a0bcc3f70d9105062c98ad500420c541e886b3063605e428684cb0f020504366829685570da419941a9840e06a214cc7130f520cca042c01101090a5e17e80e70e9e0c443a14293825e0b2a09cc96b155604e2148c0e715521abc18f86d0851f16343638ad514ca0532138c3dd081900fe1d28375007d09be098898907ba106c469426b8d6613a418a4141804a0f440a0839306a6114c206426988720052125c1e7049609461d28ae0849717b420684bb08b6109a03cc2b300f10336075817f019a055c12582d711c509265048deb0da501e625480788473188c413423784a60b3c12741938972064a0f2c39f07f106a613686bf0e5a18720b5c1a9065504161e78547016e176411b81e5084204140b541e5879e02dc11b859103ca0e1c55d836f0c3e04fa11bc3cf0a220792117c369026508b6075828310f508ae1cd865b029a0cec71e8afb087d089619c8419066d088e11b87508403216449b83d509d213f4100818509a108860338b66838b07b40e240818bde094c33780810b1e21c2043c003058219f44da84cb010e057210fc6710669086e54280f10e0a2a6c0ae4213877a08720c8c191049d080600e80c283ff0a9457e41f1854e04f20f6c2a1054a25620f4c48d08d9065e1888196830f0f0c0ff416784e60caa096c00500060e746f18485025a0e140b3834910ee0d941e883cd13ba1032096c0050fd215441c0871480b31544001893f00b212141ce878103c22bc202cc0d100b204b40f681f1030e0d6c2ae856106f207a4222898300c21ce45d68ba116221b9c1368a0883d3016403081e883e301640368c6283df110c35041ed80062aca0f4c0eb170907866f184850f02073e31d8493039b0f4c206418780c22e92096c059142a154c2a88003127e04b419d833907321ea420f84b9128904b6001819d030d016602c80f3039901662a880d1000a000c0778cc90aba15846678cc50886262c3248e031356252c1368aef13a2282409681c900b22cba0e6c0ef199907160f0832a836f01845d441958866113c20f4137832a04da0d8c06d144d06961ce8858832f08f44c94195855623ea0c9c4af081906462828252831b043470681b6831309441898a88830f10d457b417b952a005200bc01712b105e61e8877882ef14dc569410182022a2a0b8c58914d104162a9810481ef03dc33d416b8b2638720b4c5ef090d059607883ac82c703b422f416181d629f20aac2bb14f1054600f8564828b156c572405d87fe01720a1c5df08c90506012832c827f156c52341358a1e0dfa099c3d90fcd04662748628821303ac53a41078ac21dfa082c5910b8d040e31e85df0c0a0b6447940fb8c5e145c31540f98a9e0ebc0fb894111ee15ec71880f7837a004c19d82970eed03d619581ed03ba06f200bc017003a1a5444c8a7281ab1e9c0d940d1800a000c064c55f0e9100de0028003018602f401b8a710e9d02865848a64812f36cc07b834280e7123c20640358eae36cc22286e5081200d40ba810f021604bc04b807301922ddc050826d0aba2e02064c06300c22752050c26702020cf40018b77068609b41ad8b8101de17ac18086331612146438f407381a2025c3ab86e5088a00d40ba810b025e043c1338db300e602846d580c90c262df2064c0630c2631ba039c7571b66111401a86e502ea042c097898306b601ca050c7fb0191025e3ab84451b660d0c03bc35b0a9d00d622287571b66084c01a4037800a2adc3ae4035806e034401a854f00060cdc015800500e6030c05e84030e9d01ce00180a100e500d63ab84450eaa1b7c3728625000a000c097810d0216099c1f7835b0672153c21480fb028215840e281c9006a031404b8077017a03bc5b140d18eae36cc56640c998e6018c5bf40a180d201c403180f480e72fbc035805f020e31ba01bc7571b660d1422287570dca18941d9807300ca01c4037806b076a0ee40508c67025e043408582e502f61bfc38088db1c262434064835b007600dc11580d08193) (ReplayFast.packedGroup 6 0x18c672413586d229bc21c82ab0d8a04d419a423f9a0e08fc2ac8d0c847f005c09c801100ca2e7a049c0931bae0c2437b423b877608720f8c44303e108e62ac8d04845b04e40088a2283531a440d442178bca0c8a105ca8505121a52056c0ad0e15058e010816306ad07fe00b81d580e2331a051c8cf0472151a00bc0a3002d03f6011822c81c315ac54988df0ec204240ea81fe802f332c00b834c80671d5436f80fc802f038401981bf19de18f42ef856b002e102449e811719c607a41458c8d0e3611140f841e98ad618ac31780fb12ce237c0e38b0903d20b920dfc63d0bbe15ac01386cf037e0db40eb846303aa061421e810281c303846778cff002e110c1a481f18022077e1d786a283bb0ae442640e18066009c07041c186d2009c2b68a3d143229dc21d83090b2a0cd20dfc0270d8a1b3c28a83690ada024c2c283fb093a10f40cdc3ab066906162b5827b06560e843ba41678bd60a140c8411383b20dc454e40f585f62a42019c033014703e41a4403399960d34019855d1c1e028c1bc813b0b2a189a054c55d0bbe18f41138b050b0a0c3c15082a501f618ac2b1838d0cb21382051c0a3191a335c6658b35039600cc00b8c5d0ab233f4054835b06d200ec67786cb0e6502a631e855d1c1e17ac5828585062e0a8419f819a814700cc04bc5eb01d604243b08287008308dc0d3855d067e18f405440338066005c67f8cd706f21b0c293842919de110c47784f90eae36b43c989d7191a09b44e881130c3618740e485b50c6a01042c2403399fe03d459a816719fa335c00b818519de110c01980a3191a09b404b81b90eae0d6c41e8410814700cc0c28cef0026317400b844319ae10ac39584f90eae36b46db80a3036500ce0c28cef002e110c0e48a8718ba0954215872b0d421d5401987aa830b004c66b80170cce03240c28429004232340898727013e30220c2c0250191059e0098b3519ae005c182872918ba26ec0e4812681eb335c59a8cff002e332c0e58c5d024e156467e80f51919049e223826d1412048e70689d081eb335c0e5801701ea33bc22180eb0bca335c4698cfb0246302400e8dcf0691048e1e1820b15b103d601280e1819200441a440c78b0a08fc2bf40a98c860992045c56b0bd203b435a828b100a070431940418ab633ea00bc127092a005c67c80a902ce0a040938a83024e33e4009831304be03d41a44017808233bc67f8b3519f202a434a822909ce17c40938c5d002e15840d581d316161cdc646844b025e0a4c67e801303ce1fac27f86ed10c217d4431401799f2049c62e804119de33fc59a80a90d2a10a466b801703be156c00981dd19f202a434a8127166a33ec009808b0e9608a4273899701f2092c5cb8d010efa1a4429b85110a2606140918125181203840df820b018d077e67f8cd7002e33e40938c5d008233bc59a80a90d2a10a400981df03bb0c4c6468255089607720efc1df19f2049c59a8cff0be2155c00981e719ae02a41148695064603e42c58cfb172e34043be8ce30d2214dc2888185040e0a446048217018f031c40041df83e2049a0e0c5110efa19842ab414385ce0a6c37881430a220a720b3c2290d2a255419785110dea1a643be4127999602a467c869508720d3200bc0a919f2099c1368c8d132e005c34a89590e96049a054c16701520a140e0416783be004c17180a90ac2074c4ff8a870fd60a5c2c0823b0152070413e816685c7077c0548cf9052729bc50e41df815207041428ccb069a0104054856119f22c2c2f88997143210e4536850d0512197425884730c0a151403941c1815233e44ac895503be06ac01cc1c100721efa0efccf90152332c1a680f30be229bc43d8e26827329bc3cd40a381463022054ccd7015233e42f880f318ba0d44009831314c609542148139088201046778cf9092a2cd40ee8c8d08b60d520eec0fd012e1b8209cc0a919f2099c4cb85f112b208dc4aa835d08c2113c22c81a70aba323409c89a30696190c132801314c60b8c4a383730eee10042018a8d03be07740ff80c105250d7667c85f1132e02a467f826d191a116c1a8801314c60d561718373074a1dda1a8ccfd0ab2332a054c04119de33e42f180a90ab6157467d8cff08721b0c62e8b3506aa332c009840f06a2298a1aacb35039633e42208355036a1c341df884d04d234021aaca6f01e6178c133826d12b208dc4aa8c8d04ba114409e82c904d20b0a054c0a903e2332a1a8c70301da1ce464686e7069f04bc57741f199f2004c1d140a999f202a467f84590bc6155c21c81f0869703cc11b8955067f18ac331874c83e328ac54284eb0cba134a054ccf90872183c0208a85015209a414440a999f210e454286c3166a072c220804119de11440f8826701520d6c19a83a50cd907c621c8a8501e61b0c53785e309ae08dc4aa81f10b7a05f616482c282c70cfc1aa404199f2157c4cb85f108ba0da406780410cce004c3bb8439086200b420089470d720d42020c5f102c6323462e8527166a117467f855f199605f466b8041069505f613681cb02fa29bc1a6c55919f90d2e2ac8cfd01a210e45378a6d06d21b1408c833486931c6c671431392b20c4c38240459b560eec02240b7827e02dc31a867882fb06d438786370c7200ec38c8a0880ab125c2498054823705f408d865080e7143403943078a1a))) (q (ReplayFast.packedGroup 6 0x99209ac067002a01bc094c06d1851037e2ac8d6e803700243cb82030036145406f83de8223156462140878bc205ea02cca9d044604fa00ac087002a0164104808680b317b42c98058816b0ddc2424087802a02d40438111136e3332043c087016a005408dc0631751021e05a8d1f002b04a40438ab90252005405a859319ca018c08d8b98825304a41058015026a07fc034813483c30e6c1384135802a301400a805f172502d62fd8135010e078405a8b8f00c604d404380b503c2331a09ac0b5026a07b405a8063026907b60348b64826b279460740b5841608ac20481c1026a17bc05a822b03c2164c564822d161e072c0f68a971bea2e6a0f6c70f03da069c5ce422d80c604d611580b503c2102462c81c10bde164c5648b31039604d46448127045904d61cd85930e220e1c25a849f076607346f9855919d633a422a863f0bcd02d6115813503c2338409a81b0810f03bc265898f010e0b0405a82588457082c11c81e1045508e6105806303c2017c602422d834e33aa115cb6300d22e4a105c39b136907fe0318b6283d330440828c16836f346c0828d20822304442c9811b002a06dc0f0c11103c207a400a806d0bde164c02c8593073a1e044d8838907662af464841ed9bba1cec221832683d300540368a1283c3044400a859314ba197a088c01500ce044202cc0590aad04460368c0e81af17bc088405581ae015200ac0150b2600443c0894703c204a400a40ff87360534309849f07661b6a00ac061002a01b42c98bc1098a03fc2ac8bc4802b01b403080150b2629040eacbc7039f0534309849f076637ca0e0c0030455050639d8ddd025723bc3528724802b00540a08adb025604a62c98128825700540a08adb025505062af8014826b164c18a84bf04d60f443598021028218b41a9412b80c201b40338b68802b04ac2fd80610ab22f3c57d8014825717ec030806716d5046e008811a82531214008839d15e21e0208dc4851bc61e044a381ce81ff0a6417340ed984e034e02f8bbc818f03b44d8408b801a04e2017c011159d008e0118017011600bc2ae8a030ab6031c0388ce719ca08ec67640c78abe08e2017c0230aba03fc00b80230ab6157c04581d5018e01c46738ce5005e36ac39c875b0ab233a400a842911dd031e011855f02363382045c01703aa005c038822d03d9010e0328071172501062ef863d03d1008e00b8071002e010c0638de70046034c142804119ca09bc3fd897880a7009c068816680830a142f580408047005c0388043018e022c00b8cc719ca201c67684a500a6008c670828b1be21564220890719d1014e0118ce1002e0c841dd85c519cd008e46f828b0046014c094812b0a3a1dea069c3690a9e288a063c0c701a503f600f8dce818f379c09a80c70bca010c2ab80fd002e01c4191826e826b034c06380171bce010c4fb84390415031e00b8135018e07fa09ac13508120704021427b888e1eca09acde703fe010c13d813503810a7600f820d0db1022e230808a84172c2c10540b787660d6c05b429b83b2294a14bc3bb06810a462dd843b040909be1488c88832b17a429e853509a6065211cc07119c1010e02180d381a607fa04bc0210191010e00b80430472201c11f8097126a09bc038829199da33845198ce684df01c4644424b80421b1211cc043002e08e44fb423f8a4e0da4054423983fe201c06985e9034e10e40c58a2b06ee0dcc2cc81430de613ac18341ed8ab233a20d1c449007505f62f588f904a501060798959008225520b7c109050e23e208dc071002d010e02189f1002d010e02180ff9406005a021c1ff0086034e00b80c78ab201c46744043802e379c0ff816f008617cc20484d5018e07b40be89f5094a08e41bc86c30852394c3ab87551b5a1b7c03281b50392068c2c280d301fe180408d898682fb2864133826d13ea05f448c823906f21b0c09d8601158908e6599823b042e2ce20f6c16f002e379c0ff80430812072c0f681b50e1e37740388ced005e1eca0f6c16f03fe072c00b8de70086031c093802b0bca102426a826713ea05f448c8253046e097425282170e9a0b0c18881e3125a1a440388ce682fb03ac4df823b042e2bfa063cc6118b6085c11d8c5e8087149c1b4804304ce031c2a78b3100c62c3a063c369039606d43878ddd018e05f409387b3088201944a4831b075e2e0a0bec54f14523162063c54f19da018c5cf40438a4e03441b485e508122464129823704ba031c32286010d62010c000817d14ed05be0ff8de702dd062e21c833305360cd42868a8082df005c11f824b031608e42f8855711a605bc137800d06f204ec0f385950b0615fc0f684fe84df156459d416f839615646748cf502de34220c5c24b047e005c2f28a19031633c41488b3706f204ec137859514610a460e5826f91a63394681816f8d22081c54b83bb02dd062e50c85e5002e03cc21c813914da299c36180110a1a0a24269854109d60cd4466857903160194587418b94de179421c86c301e6299c2288a1914da143426984eb064a04f416481cb087217940798a6d14ce143426984eb0c160bec1308541066a14fc220813900221b0c00b88d304de16ac11682c304621af44aa80690316099c60389710659092e125827b812608e42f8802d8aae03441b485950bb60b3c016833484970da409a854f1732) (q (ReplayFast.packedGroup 6 0x744079808d06960b940e8808d00e201fc16c42e5811a0d2c03882e48713007c6e78176870f158458542e583a202341728d13070e34e40318ba705970044165854f03ce0dcc11e845908190e1e0408d3b02620dbc64a42e583a20204172860312ca25dc2b5828514de05f41c0c2a904c90b9604681d11a720b640408d3b1682007c08a8c9518ca112c0ee82670ac22c0a13cc5611bcd074603882e4822b0a0c0bf811504f20742172c08d1a660e041c380ef05c90e1e0348ac918250e060468381070703bc1a54381811a2d041c08c95088a01a41a5806318262e9c6e7801f1a26081c1c18d3718ca10ac03b885087073254632812f031a099c1368e651a72157431e817c870302341b74117822e34740358ac9181d0dfe68e806b00ca303c4d88ba286df0b6400e8dcf01790d660978c6485d301c469942e384ce07f455342d980d2304a0c9cab906160e6c0a682ab0632064c17482b586ee0cd2046c08d034f17ac2c681a684af095c129429b890a378c114c35b158102362fd808d0452046c0e78063175908a6046836e831f094c2cd82bb0946219205ac39d016a373c2428de300520dcc0c7843d072e13cc171418f87a6167a0b9c2530c7a23e20b7c55d02de1d8408486430c7a253a0b2c063175504c622581a8811b0cf4098808d02ca01b455c85f100d230042c6839b06160aac2ab8aa50ae20b6419a4165974601846634131811a03cc19384c706b22a141148a6d043610d40b282b502e60e140ac851507c204c40c783fb05361ae21bec3c313010c76001831c86eb1a442db86550ba219cc561430b87360b3c18543718be210cc12e86470c110dbe68f81cf1a490d3613b834c86170c2c309416181de1d84143801d02fe05843b8436d8e9e0baa1acc4c7150a08a4245843502ca0d62046c39d011a378a1b3c58d039a0d960f2838686b307341c2429b81e617c42308735084d080e008806517750766032807116f1047603280711625044e038802d0276041e1b4854e817b018c5d3401b8036080c4b98621053501ee01682eb06b202f40c18a7a8037006c10183710f2e01ec4b9401b805a080c1b887970226293c4b981d9020e047400d882c86c70dec1524361867e35c41afc07100ca2f1a1aec0651789010e0218271002d0d5e5038355976a018c6a14353897605a21a8c26703b90d3612e824e866309b40ee42c784da0b1a106c5f1086e09843054197804208340cb864082c701c464a40b180e234d203dc1d9020e01ec058402d805a00842af820506d2058c35d41db94420cc41ac400b83b6002a1a5c07105cb01b400b416382c60b940cd434997d201946ce433f80e2018c5ed43338b1a278a102c021040907860388d38816302c402d402d83c21174016432f80be2e9a196c0810649033e2c680ce864f131c2a6432580ce008a190c58d0aad0c6e0348d24862f12642c041b780d206da18acc13061301a468e4301983e00ac609415b84a61e840ad4257849e08dc132830f058500b62f88abb04ae00b404942e780ca01ac425402d8abe00b216cc43105b1015e008805682df17ac0b740538ada014a046c01101190b761cd830085570e6c16e41978466065a0c4c5eb031108fe29982aa837f06fc11f40938abe024a172c43115e50b8e0008a6a810303bc040404380de010a0b3c56b02cd0b861cd85a8859f0e6417040a1882e0282162c67505890afe2b58a928057068401542578abe29bc12b429b8abe0a6a15cc06b181d0aae27584f115090a8607884b31531095e35d86c50872115c0bc83de84470ebc2a7833b06b610a40f7420587961b2202ac0050006015202bc3af00ad05ee5e0819f169904ee0328bc080ab0154102411781e20a92015c02b002a05ec06fc0ef0549036e03789ac805705ec015801504ae01b406f40cb81de020e0368022805705ec00a802b132e03cc150402b82f603bc00a8023005605ec00a80cb0396045c0368082819701b45a5408398de35c40758127194d00ae0bd86b7000a000c04181af02761b0c1bc84ef087600ac4a980dd01b610f426181830196150c06182bf042900ae00a8023005601b40308222853f01845e542098ab232b20d1c06317b105ee0d1867d1cca0b042c5829f0bde234c5208247041205ea0d1c0150046068c037806d0ab209a46b742a580de008a0d1c0150046068c03782a180da35aa145c06317a909c6036827083ff008400880c883470054011806d002a008c037828b002a31bc00a8ca703fe037c00a8083004606bc0308bbf033e2d2c0e581271ae202a41ad81a313050a2e00a802300de0a2a14ccdcf178d0a2e041801d002a008c6e7827180c22efa137c63d04c909ae4e08c3e84af03bc011413580d635aa041c015026a008c0778082845b153c1d7822c847301c461a422d86e614e208bc55d022d08ae0ba8a5684472efc5588b4a810717bc4698083002a04d40118e650582082403580710417156461742098b1617bc34082270e11020e00a81350046020c040c7450992095c33e8e650582020414f817a8107005409a8023010617bc33e8e650e8e162c520858b048e1a0408840838412005404180691ad5020e00a8135004639941608a4b04ce020c1c78445088601a465381091ae1082600a820901ae30d2104c01500d207fe06b8d60825301bc033812883db387c4e8417b8d0a) (ReplayFast.packedGroup 6 0x902022c01f02ce01120e3c06501fa2e1a022c01f032e02f408a8471038e35ac6bc8d7518e235ec5a68ca908961a440ee82e30089071e0fe81c7041e28cc03280fd1785083e03280fd1791071e0fe84451ada35c46b98c6f16961a440ee812f04ce158400f8137038e0644432820f0f8107f66538caf196208ec65541c380e20a2a0d8c06301fa2f520cbc0a3017a01c40cb415d84e6172c195816d02ba055c24f81750235065e00f828f01fa060c03186d6825b01c40318b8a819b018c5ee40a3809e1fec1088589014637d205ec0bd12be03340cb830f025a15640d88a2d1acd06c62ac8a2d00da33d20cbc95f019a065c02780bd025a15640d88a2d1aed06c62ac8a2d0d81065e05e812d032e257c066804f0ab203f45168bc500c233a20cbc95f019a013c2ac80bd025a03f40a6839b029e28b415587a5066a15ec15f8063171902f60cb812d01fa02f40d88d62817b02f407e895f019a065c187828f0ac204b400f814d033a0e6c309849f09a20ecc27584e715860b8419a85d103f60b542bc857b053a18340e18a4303fa111c20a875709c616e46b2806d19e50a765268cf6832f02f44af80cd0ac203f40cb804f0ab2163450c82b0832f257c0668561009e15642c6814f14320a7205ec12d159203f42b0801f0b1a05340ce839b09a202f427584e70dd62b0c19a857b0385060e2b08a19054a21ea096c95f019a065c187812d0ab2060c6c5412d81fa257c0668197025a35940318bcc825b007c0b38197159203f44af80cd061e16340a6839b0c26060c096849f07660ddc19a842908261d643d6875709c615646c683751b1d0a9613e827304b1065e4af80cd009e007c0b38561032e163450c80fd054a1564158cd7700c62f82152c14f0ab20a760e78cc2851f158414e42598b9603d20f2c78b141106a618b8582832f0a0c4b98114819b159c1ea8211019a21620c1c58d003e03f4564839b025a2bec15a415988760cd2096c12d07a607340f289f8825b05dc1b2411b888a29fa066c01f017e011c0e140bd813202d6268853707a61d7204cc5330a7a11ac1764037806e00b42d6804f1a360e4c2d6804f006e00b468d8071006e00b42d6804f023234a201bc5ad0132035c01b408d80e202f203ec44700fa07aa01bc037011a2854666408d806e347c50b80371a3e026407780211b9e046a01bc037057202d40468d1c816b00dc16c808d813200f6398828e806f00dc1b18037013200f41518d1c807b02640368021051e008a01bc0990042096401b803d00ca00445d1403d80e200de04c8037011a318c6938d0f1a3a00f464880cd016a3492066c3d1088e09b40ee8a5e811b02640108259006e0234066812d016a018c0088ba6825b04b40a382a31a71051e22381a8825b0a8c68940cd813203341518c94807b0f4401e40cd813200dc077803d07a20dba046c021011a34ea05ac56906650236031812d175d00f6077808d019900de01b82b9006e0dec15280370132009c2b680ef02ce012c0388d27192234942528447082a28343ab875904ce1e4c3d68191007a19542f285f51a4501ee013856d0f7205dc53d404b804e09640778115050605fc0258148806f00dc03d831481071794067407b8716026201bc09900f6020c01b8d3b1a3a008c2558a450566014c0a38d38806f03ac013856d06520f4401b83d10f2a15b44f1855506520a14463814913de15f46d3403794f614641e8882f025a00da041c08300bb009c0b3856d1b7e278c19483d10aaa1e540c8848d05060b6c23781970562143402e838480f7012403d8d1c80fb26a4426407b81de0d12024c02701de059c12c856d13c60ca41e885550f2a01ec0c8848d00920a0c23784c1030605dc03e81588133013c04c804f016a005468885930bde389a05ac38d009e346c0278a59009e0e3c027830f01de2b246948d311a56346c1bf8d2f02de018c05a8ba486ff013c68d8d1106fe324c34f81a886ff013c68d80ef06fd0c3e0278d1b14b2346c18780ef07250e5e720833a8107020c68e4395801a2b721c9c06d19910e460348d1e871f197c66442b980e20ae21c6c04f01290a3e14786ba87170a3c367436d86da13f21bfc06313622e921a2c0fd01790c3e07e8a5a821f0c3c0874331874e2b82172c30b05c909d60a6819d073612bc1b384310569043e18f8275021d0c8629a85150a3a0bb2178c06b1a65053e30983b3029e1e72175c4cd05a50b96309819d05560c641f0423580d60cba08bc5f1022d085622580ae83a3158455a4153803e180a08cc58d064d045e2b08320821f0bec48c404b80962a7a066c01d02fe030c1758235042a0aec17b80cc811b0074026817f01860bac03e80d905e2055a03fc40302320baa027c04f1a420234058404f811a01fc68e80df011a01fc0278d1f1a3a045c0a9404f811a01fc68e82a502a60034046807f1a3a2b24607810f1a1e013c6488a33088a349c34e838e82a7023403f8d1d054a01fc0468b3f03a2347c68e80811a4e054c648806b00ca303c5d180fd1a1e0b2c6318d250457112c19841d180fe2cfc0468d1d0776054c6488a33088a0d1469387390dce01bc6638e6504ce2824631415380fe02341bf410f8776054c6488a33088a0d1469387390dce01bc6638e6505822b7c1338d25021e08ac6f9415387760384692823b02a6349c3478cc680ff)))) (q (q (ReplayFast.packedGroup 6 0x13c30c82231a71027e04980150469024e0278067009e01ac0b8832e80f300b452a81b11572013c0d8830b00cf1764155405391a6013a013c01900ce009c029804b00ce05140134067803200b408a804a808307a409b40278032010401381c0808300640d88027804e01e404980278032009c01b8c16804f006401b80691a41006600c8027008215ac03340418032009c14289550c0625942b589770be2033402088f8804f006408a818f015e027c0138019070e01c45ff40af813e009c00c818f019a042c0388c451882311c5f9844b0ab2310c0458a6f0ac202bc590410b819a006401380f3005a30ec61b8c3d17e2156461c808b14de299c2b08b1f088202be1a88b02813f009c00c80f3013e0b9c0ae820a813f00642f881c7030a009c61440678be20c8a013c02701c20062013c06900320e1c0138019032e04640358ca6804f01a40138067003225942b5828501e602040be82a90c0625dc537826480cf0c940d38027804e063c057402780d606440c78027089600646b68d7318de0f0c0c382150e721b9c04f8067021604bc5a54197831e0c920c8c18f065a00620c7c019030b2ae40a4c02d05c904562f881c681c317c4469402780d6009a066c1d1003101065378380804f0064034802d0ab203346b3401980320614108826a803300640208145004e01040708567022a052410b818e8293156410b8c2e822b009c020806901c2159c0e382170bde2b9c2ac819081c30cf403cc5910ace37940a44041804e0cf403c8285034e045407082790082063e0a8817681c303846168c2917fa01bc519802315be30ca08ac1a700d20a1419e80e1022a01040c78559195a36045198d6e831f01ac6b6411595be0c9203cc027030a01e408a8c3100e2311208ac069015f01ac6b84079815e065c2ac807104f20454221833d1882311c62186910bca28f403c847117fe087c01189e9025e0774133818f1231065e6168c29047609e461940af80d2110c13c8559032228f40fe806b169635b41148d7318de0f0c39c80af025e1b9c04f810a832335bc1098d80830b009c19e85611bce061208acb23164a08ec5904027804e045413c8c27047215840c2ca1b0321045608a8053012504560298114828b17ac0e34027804e061413c8567028a065a0a4c567028b085c0c84027830a009c0a285eb03320a143ba81490b82170c6d3857d0e7d05160c28093804e159c1b486cf0d8a051453b851f147a16fc0494185830a065c0c285590ac2075c03182fd14362f3a0ebc37b147228646b341858ada009c0c281158716009c36283690d9e045428a87b102b228f423741858bd60a140eb8aad0eea1dcc10c82ef030a09bc126422d80d227920f5c44503d508a66b68d7106fa35aa10fcbf917e62fd411d8bf6837711142218cbc80cf01a4033806b00be008c0dd8bbe842301a409a411380d2044a0b8c011075e05c419d412b8e7a1d7c09540b78f2602da107c37702b1079e0388c2e83b70d746b741c78ace0c8a0e0c137181d06c60358308819b28e4066419780d601a46b04191855606743098319068505de03889fa82eb017c5df415d80222b720a8c0110a9e0ebc116837709e60cea09bc07118250456013856d005a1b3c36282af0ff1044e02f8bc08207123c19a86050b32389a06fc17f02ad03362f18e268197079c166401b84f2006a052c0a51a3501ee0ec8c6e8097013c01b8d2c8037006c077807b0096008c051804b0196006a03dc07b01a2006a03ec0371a7d01ee00d80ef0096008c037801b01de012c03d834b1ac101ee03d804b01be006a03dc04b00f6006c077801700fa11140f5834b006a00645a5407d803603bc025801701d601b4653407b8036012c06f80ef069635ca02ec3af0a9e08a419d404b8382006a024c50f02ed0116463801f051e075c081832a8037011400d856d0092044c1998d6a809301c400d805d0361006e02280490036008c00f856d02a204541a5806f02ce35b46b88d730ab235bc2f2819104ce0a0c03e8ca680370114024801f02ce04540a8856d0096006c03d8c7718de31cc63c8c4d088e283413385590322179463a407b8092057200dc045009604540a8801b00f6083c0e3801f02ce15b407e8137019a01945e1413780ca0a62066c447141a1564133806515f22f1205cc065179101ee025801f0ada059c0ed8049194e35b46b88d73088e1a4407e8ac900f604dc5a583d7025e07744328267068e11bc3ba853d10ee02e4266821e8037011408a815100e2012400d8049032e007c066856d01fa05d40b3856d00c60cfc5eb844703ba099c0c885e50dad05d600f855902ea2d6a0cbc04b003e15b42ac8cbb02eb17940c8827304fa0902066c0fd0199057607e811b80e2018c5be405d934e0112024c04900b904560228151006e34844d380b0817b01c46c14045822a011405e8d6101fa28d208ac0bd008a01c407e80bb80c62f2a051c06f1ad5011605e8045004601bc00b80fd04e10116564801f02ce01140cb80a3017a02ec6b5806501fa2f0205dc7fb04fa099c00f856704221b74349811504b20a2c252811b02ea030c05d83fd01b20572145c44504fa099c63c8b53049209046c04259888a09f41338c6f169609246b78241851e096208ac7fb04fa045400f856704221b746538caf196208742ac83b3195a0e2405f8259104e) (q (ReplayFast.packedGroup 6 0xa0431740338c1e153c1ad807100662d5c65b8c7f0077081c0e5803b0e0e06ca006c02b00f217ac00580ab0ec20a1c084801d010e09843a682c315420b241798491052a04f4233800d00a2030449e80b280a3003406e80510e3d02ae02c8ac9005617ac0e1893d00e2046c0318bd717162c5c1038445025e0634133855d02e502760058162810f2b240b0407f801624f4025405d802a021c4d8807f00e2027400885591b26017465d408780f601fe2f5800b1272012a00ac0f3002a021c03f408182460d3a03fc081061600ac2f188d314ce29b42868a6f087205741ca85e300fe134c0c582890a7a03342a0898909d6043c302813d0af20b24161832b12aa16ac16d8231018501fe28684390bc6002c0d782a100fe151417f8451091e0dc41ed81590c0a167416f858702aa078c55482330f460dac060407f8a1a1034239807f0605020600585e3014d0056040800b002a17c4167858d0736067415583670aae15c421883348103021c1a5800b010202ac05a80c701ae038403885591b3232ec6ce8c811b3608ac6c340d7816a031c564800b010203840388b5d16b22d7c596813116a902d603d80ab8be2002c053c8d30095021e0d380870056002c30c804a810f021c055800d014e0d2a055c0ab000629b45338439001606bc0548a2b06e61a1c18340ab94de10e437c83391caa065427a8142810f1c8c04382cb0695021e005804b00f715640bb40339b2a24f46c8400b801600cc03d80b50bde098c34086070d1a021c15e8a87055a06b2044c675015501ee019858b0bde002c009808907360c7403d80e71c7a1a0c0b481f305c1022607c804301be03b40d780f90112039401980130b16002c0778e650cfa036c13382470d0601ec2d081bd039206d438780d701b1037e07c808900160612044c383069600cc00981af01f20adc072808901bd036e16082b711e2036a06fc2c1013e037c06d40ed949600ca073c25b11a2093a072c14b0065036e15b8e650cfa0b040af825b05f20a32059c94707b502ae00783ed015620dc4a081f70b1a36fc05940d981b2050407640d9978e017c61840b38166039205dc267088a079205ac013063a0c1204bc591036224dc42c820109d21bac05a407b872e0cda019c197006501364698cbe8067004c019804d00f60c1404b80db1ac1025e00980d1060901ee026807b001600cc04b8d6080f70364026803300ca03e45de404d8026013403d40978abe025a03dc0d900f5025e009809701750366009800b012e157c05dc3690cce1bec11282f510521dbc09f87b080f703e4019805980e202ea026cb75069500ce07c801300662dd402140338086036402c8033092a2d2a019c0d900b235bc0778c6f001635ac0098137009a329c222803304920954136818906c1016624a804301b201ec06c835d01b2039c032842b00262f2458981a300d61d5c3aa8b690c4a1b7c0268b8710a2261433f8a3306b60ecc0fa8bc30a960162073c00b0276036624a8043023603bc06c80710026039c03181371b6e2f7458b8b8b028e0d840c4825502ee00ce21580331321039e06c807102ee004c03181371b6e2c5c5eb8b8b126a11141b0826d0491036600581c28113200c27b833a801703e4044800b0582132410d40a180c62daa005c0130626096c2f8808901b203e40798a63100610d4073803f047a049400580a081cf004c04485f101b203e40798a6310060c4c12d80e680170aec00540e7886a1d2c073810b04a20aec050823c81cf004c189825b0be203cc5318435024a08f41d280f701ce07ca092c013009a0c4c12d85f101e6298c2188435082e116c0ad840d05760e940f980f681cf1e7c13f8124814300b4050821a81b3097c3c44089811202462c580130626096c12f85f101e6298c218825106a6042a044c5f1002603cc53183a30112004c2c682dd156615c42ab408981f206bc24a80130626096c12f85f101e6298c2188435005a0944469810b081a0c443cf80e701b202244aa82f704fe0304048408981e600b4121808901821e6c014845b113503660098a63086a204c4bf400b865607cc005409180521e6a047c091011e05b406c832a83830aec12941b7823a2d2a0d8c3d510b224dc03f836c834712944d2419987361bea08ac115184d065e2c6839b101506460098adc831f01c45aa418780e22d5a0c2cbc100ca35aa0c0cb8700ca329a0bbc071034505c622d8181024905ae0f6827a815705ac1f682d70f0602ac41b416b858a1e0c41b8847104905160bf801d024104de04f8104822b33840268ca4821707cc0b5410585ce05d461440cb8022032a06fc0e901bd01fe2a2807e819b1a2c10640af8b16289204fc06902ed01e62ef834c80cf14fc11f40538036345200cc1a10031006e00d8026808301e40208c1500ce17b4029406780ce01e40208c150bc6014e01680531821024e2c88df48083009c03c8c0f181a024c03c80411822013c03382b9182624ec0e78c1880cf01e40208c11009e0ae40338c12812700540388300808301e4607833d006e010203cc07914aa024c03c806b006e06dc69a4093820a06c203cc079072201ac0498309045a20943c1849f076637cc18d40938126013c49d81b08127024c04f8079004e345400a82f0813f009c04f80af1a2e073c34440af809e1864049409f80d6027c0088093002a) (ReplayFast.packedGroup 6 0x373a003c003000d01de0308cd480db073c5dc405d80ba01dc0c9858d032e01b46ad40779aa60a8c03b848080030004047409b84ea052201cc1530071025e00883308103002c04b40778066004403b405d80ba023203bc05f177501b668c855900ee073c6af405d80e2352a021c00d169d00d60968180800b09b4225884c800703cc0028003014600d4077804319a602c404d4043806a03bc036808101d600d4077806d190e0344021834b05363352021c03500860174079806d13d90176079805c81471c7400d404381e6010a02ec245003500d60798051006a010e4de80b1014500d601a80ef0162010a01ac00b01de02c401180b1015e00ac0288a2f000a000c06484a9016202bc02881af01d601bc65380670ab207ac6f78d6f025200d41ad805d169502c6079831c815f014400580ef008200dc6638d211426069450840a18bf60054046409d801a0272029c053005a3442040c0811721027e0388d448117162c7228571015d01ce0388a34808f002c132404581f20d5a00ac0711a81003621c8a8501e6057400a826111c604e434a850d001a192c2f18a6f005a01142a282ff091e0cd43028599061637d4050859d07b605542c382fb008e08cc05f813680cf02340288d60808b027c022801504ba10e454286950a1a03cc045800d0c96178c537802d08e604f416482fb00ce25541b5812080cf005421c8695013e0114542850d005a11cc18580f302ba09844718243023e055c021401588722a1434a85e30c161824033801500e5027e079819108722a1434a800d0c9629bc0168167004e0a3c51e818306160a22022c0f30322022c054863d013d00362f18439005a003405880f314da108c0c8850d008a11cc17f8102808b011401340b1947a003600680b106160232058c00d04d2080c006826915ba03c40378cde801b00b4005800d00561d04025400d861603cc0ae802d001a2f24055c0651ae502762ac80939a8e01b46a38cdd01263284055802f0a9e10a41ad83691aa221446ac853b0159024e04e80931a8d027666e80e91a8e26c404e40ad80e20232055cd47013b018c5db409b80de023604b8d13013602346a1409781f20d52046cae3012e355401784290a9e0d6c04681071a9a350c4288069193626c4019408d81a2023204bc439005d02366a680110a9e0ebc017835b0df210a46aa8851011a2802049c069006502360368d42801f0d5c034800f1b7e00ca043c5eb0502023202ac013090204da019c08700aa30840198093012e30740e78a2d1849025e0198083012500ce0cb80328077025c04e803b007300e4013403b8076015204ec09d00aa002c0208559012f025c04940a18616062a04fc5f101e610e45338a6d06e618140338306813b17c401381ab012e02662b081d31c4e06a42cb81bd04fa07ca04bc09700aa0144079815d0616041204bc293004d024e0f38c43185e018c2fd8b70811b03bc0e04055811a0104043809301120152049c119010d023604385590616308a024c049184d00e60d5828512ca00e44aa408793b6307a040c06319a501fe074814480fb006c687405786d2015c041854f00fa014405c407d80a235ca02bc369007a153c1a483690ab2002c02b8133008101de1138d5c803b03a400e405580aa300c02f8b9080ab0184110400980122b2436183791b6e0152028c00d020e0034028855900ee018c0348b710bca033c04f40778042157c44986c5040a14541e8807b06d2157c50c843d066a066c2ca896308190176004819f1b6e0a42028c00d00a2002c151804080a3002c02880370161015e005807c80a3002c020822f001900c622188ef03de13e405b8756801b00c4006806900a217ec050405180a2069c03185fb16de073c5b940518be2002c020802b01260522018c383001a00c4024c069047100ee00580338ab20102018c00b001a0104018807100d230fc01985e5022100ce034800b008201c404f80111b9e00ac0d782231562234c622816f005100c6005804100e201a404f815d022100561d28302801b003400a831d0705003600a800d006600ec02485fb033e26c40158051031e072c018805718f631f40b58c4e80af049c0388cb280a3004403881bb03bd01362ad82168093067c4d885fb017a01245948c8318a6072c03b81b8809300ac0c3804900e232dc6ca81311b2d01260e585590092020402685e51981012602485e51b4100ee0288ac900ae0174031800b00562f4458a8bd316f6072c2ac8127179e2e242f28afb0b1a0e6c0ce803b0aae0cd42448bcd0aee15c410386910942240a02ec0631592172402e8207039e2c6c0e581b30e1e1cec6ee80fe80bb073c5f340579592018c0158be317ca2c640e5839b0c2621641d98bdf040e02b454b40519592046c0e1802b00e20cfc1a58063162e00740e58127171501264698d9e803b00740bf80488067003400a800b009600cc00889b1033e0694028800b013a040451d809d00160784095826d0c9201c408683591681014600582e8809302641698049099900ce005804b0b9200ca01dc01d012d00ce005808c801b069c2f5801500ba01e403f800d1362067c01989390a9e0d6c03880511b0a32cc63d803b16a9014600883af067610a42a7835b10a201c400883af067610a42a7835b0bd624e465c8b2d040e072c06a86a1018a110402b855d0c7a))) (q (ReplayFast.packedGroup 6 0x160288003801a00240018d1f001600146a24009802a002400b8003006d00260068003002e01f40208d21045e156c4e98c630002349c49a8d250012110c00d8d1d0f66087403787570766331c3728011069e324200dc003003317240204017801603e40cb8356802b003400d800583a6287400f894100a9000e002803d00320684002855f002a000c0328137045e092c10283d70ab235bc0df843d002d000e00681a10036001c015800500ae157c00c8015177e156409b8bc5045e092c10281bf17860f5c5e38a1f087a000c01a4005801a068400d8007003200540158001004a001449a816f003a2f245df8bc314662e1a00ec00d0342006c003802b0032001449a816f004a0004032801d194e214402f835b185215646b780af0151001600680250342006c003802b004e02ac0068027004a068400d80070056000400c8015005235c400e844300c223bc01884f900461d5c6b683b3026e1e4c0088005006900a60328027801a009400081a10036001c00c801500562f245df8bc7047615645e1804d178900960008019002a00940d381d4804b000400c81a70b1a0e6c02f8559039e35fc0168c30803300340128019185600545e0855900c235dc01c8ce4804b003400a81848033003408980158a9e005400c8559005e10a42a7835b004a02cc01485fb00ea025c0134019801a0094059854f06b601d40d0801b000e00cc05b8019195235e40e5844b058d00ce01280b30a9e0d6c017842910a207c46574029801a35dc4288cac804f00342ae81a10036001c214802b087a24f431e85df01f6099c01388511962329c6558e531bda0a5a013c00d0342006c00380b71ad635d40e582971bf606d2012c00d0a9e0de419e81a10036023c0148151004a00340d0801b000e00ac49e816e804b00340128c2b0bf604d2012c025020e0002012c5fb03e22ba46b8401d801a10a40d0801b000e00ac637842b1ade179436188d31696005c0b7855d037e18f40548ca7000202d41ad80ba802f00340d0801b000e1b0c5a581cb005e2efc637802b1ae2049c653800302ea0184614801d0045000e361802506d2157c4ab86c5033605e400189b907bd004600680af01660db429f853705d5001e00383570022156404985e5000e02340138001075e234c2a7802f06b6022c214806b10a2017400b8e5301661d5c64f8db3052d001e2fd8011004e000400381a700d9001e2ac80930bca234c01381a1000e0044000814f039e018c64b816f1a91009e0198027011900ce2ac8083012500460068011011a0e6c2c68d450ab2024c2f28557018601a400b819d15f60d9c01d8334802b0da40004011801a027a003c0850d022b0c17085dd00290006006803f0036001c00080c70085001e006803f003600040218063000201cc0198d608003003401f804506f6011c00880530096358c63685591ace01bc0358049015e001c01181151692072c0938d6900f2021c1d781f90001014e022803f0129012e0388045808a011e006803f00360282022c00d007e006c019806680872ecc02180331795010e0388bbc807f065c01f805900162944050403f801635040cb8d6103a6250451a403380a200ca01cc613029a030c25b40338066309c2fd80d28067002c68d8a390ab2359c1cd802d807e184a004c033005a014401c800903e22d2201cc051015e06da019c00d007200cc02880af1692073c5a64033815e00cc0cb8b3d0ab2024c309839b0b1a00fe0618afb066a28640e6803b8ae21a1c5614033801a00ca01cc00d005a02bc5a380338036004c051402d80a202bc5a8402786f60d5c0ff89da803300346384017803200ca00ac01503f60b4405e4015861a1752006c00d002a00e40138051007e069c0464015805a17c401d8017038e0054027819300f6009a00bc0f9002e009c02880930be21564053403f80e2009a016c193004e014405640278be200340138039005a00540e3804f007706ac04c4027805a009c0c980451a1d00b62f8800d009600b40e38019013602e42ac81da805b0274013c02704ce002c00a80e1009e156401f8043001a35f4016870f1ba602bc01d403f80160054070804f039606d4387800d005b1cec0058015009e15640258d7d013635bc1dd834106b6153c1ae4027801600542f8804b12b202c4013800d005a02fc15380e115620b2c04b804f019605c42ac80c51b0235fc6be8c7504562d3a016c00d008d009e00585f10096009c00680be804f046409b8027023203842f880b112b20054025800d008e0a9c060807f005a35cc6b68c6f1ae22d2c1158ca6805b046400a804b06be04740ec8065006a2f241158bc2804f00344aa82bb0be202c40e2800b12b2099418f82a7015e00fc071837900b500560068015001600b402880a4802f02e40134015802a005c5288015004e02e400bc015005a01cc00b81190121005e0298117002d014e08b802d053d00560168053002a02042c68089064e01dc5d94015805a0052029c409013a014a048c02d00b228da025c02d01221d0402581d100560272053c02d014d031e0318d40818b003410440c38736083a060c55d04ee190c05a400380060c82007c003001d02fe0018256817b000c07a4079800601e205cc00301f902de001817a816b000c0be40b3800626c2058c003046d02be0018ac88147000c4af408f8006) (q (ReplayFast.packedGroup 1 0x2c0208021011e00dc11781648017002400080130332002400080030016005400740098012000c00a8071032e0202004c00300a200540568019009d) (ReplayFast.packedGroup 0 0x5002a001c00180090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23959 : (runProg 6 (evenMask 217) (s23959,get4 s23959 0) p23959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h74 h85 h89 h98 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u25 := (R u89 Z1254 89)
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
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s23959 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4825,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1155,Z5861,Z1155,Z1155⟩,⟨(R u112 Z2070 112),Z7068,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2988⟩,⟨⟨Z287,Z5081,Z287,Z287⟩,⟨(R u89 Z1399 89),Z6258,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u48 Z2254 48),(R Z7269 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u118 Z3189 118)⟩,⟨⟨Z512,Z5338,Z512,Z512⟩,⟨(R u96 Z1608 96),Z6692,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2406 48),Z7467,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3464⟩,⟨⟨Z763,Z5586,Z763,Z763⟩,⟨Z1911,(R Z6915 u74 74),Z1911,Z1911⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z7686 u85 85),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4892,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1206 32),Z5996,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2131 u97 97),Z7100,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3035⟩,⟨⟨(R u5 Z315 5),Z5151,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R u96 Z1444 96),Z6348,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2306,Z7329,Z2306,Z2306⟩,Z3260⟩,⟨⟨Z559,Z5399,Z559,Z559⟩,⟨(R u96 Z1653 96),Z6740,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2456 48),(R Z7508 u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3572⟩,⟨⟨Z883,Z5691,Z883,Z883⟩,⟨Z1959,Z6946,Z1959,Z1959⟩,⟨(R u118 Z2780 118),Z7830,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3861⟩⟩,⟨⟨⟨Z175,Z4946,Z175,Z175⟩,⟨(R u96 Z1247 96),Z6066,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2189,Z7148,Z2189,Z2189⟩,(R u116 Z3086 116)⟩,⟨⟨(R Z350 u69 69),Z5196,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u89 Z1511 89),Z6436,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2336,Z7380,Z2336,Z2336⟩,Z3333⟩,⟨⟨(R u5 Z620 5),Z5505,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6798,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2479 112),(R Z7569 u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3653⟩,⟨⟨(R Z984 u81 81),Z5742,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1994,(R Z6975 u85 85),Z1994,Z1994⟩,Z2828,Z3886⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z5044,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u89 Z1340 89),Z6140,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2231,(R Z7201 u74 74),Z2231,Z2231⟩,Z3145⟩,⟨⟨Z401,Z5254,Z401,Z401⟩,⟨(R u32 Z1575 32),Z6570,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2362 48),(R Z7425 u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3413⟩,⟨⟨Z676,Z5559,Z676,Z676⟩,⟨(R Z1843 u52 52),(R Z6884 u74 74),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z7652 u85 85),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3708⟩,⟨⟨(R u116 Z1034 116),Z5819,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z2028,Z7019,Z2028,Z2028⟩,(R u113 Z2924 113),Z4764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4847,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1164,Z5870,Z1164,Z1164⟩,⟨Z2083,Z7074,Z2083,Z2083⟩,(R Z2996 u114 114)⟩,⟨⟨Z293,Z5107,Z293,Z293⟩,⟨Z1404,Z6280,Z1404,Z1404⟩,⟨(R u48 Z2261 48),(R Z7295 u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u118 Z3202 118)⟩,⟨⟨Z531,Z5359,Z531,Z531⟩,⟨(R u32 Z1640 32),Z6708,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2410 48),Z7483,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3500⟩,⟨⟨Z771,Z5649,Z771,Z771⟩,⟨(R (R Z1922 u69 69) u97 97),Z6923,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7774,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3828⟩⟩,⟨⟨⟨Z139,Z4903,Z139,Z139⟩,⟨(R u32 Z1216 32),Z6016,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2136,(R Z7110 u85 85),Z2136,Z2136⟩,Z3046⟩,⟨⟨Z332,Z5165,Z332,Z332⟩,⟨(R u96 Z1452 96),Z6368,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2314,(R Z7336 u85 85),Z2314,Z2314⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z563,Z5406,Z563,Z563⟩,⟨(R u96 Z1657 96),(R Z6757 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2463 48),Z7531,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3615⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5696,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u118 Z1966 118),Z6952,(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R u118 (R Z2785 u114 114) 118),Z3867⟩⟩,⟨⟨⟨Z180,Z4975,Z180,Z180⟩,⟨(R u89 Z1286 89),Z6076,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2208,(R Z7174 u74 74),Z2208,Z2208⟩,Z3101⟩,⟨⟨Z356,Z5204,Z356,Z356⟩,⟨(R u32 Z1532 32),Z6448,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2340,Z7402,Z2340,Z2340⟩,Z3341⟩,⟨⟨Z634,Z5524,Z634,Z634⟩,⟨Z1797,(R Z6820 u85 85),Z1797,Z1797⟩,⟨(R u112 Z2483 112),(R Z7576 u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3660⟩,⟨⟨Z989,Z5766,Z989,Z989⟩,⟨Z2007,(R Z6981 u85 85),Z2007,Z2007⟩,Z2835,Z4741⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z5052,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨Z1368,Z6168,Z1368,Z1368⟩,⟨Z2235,(R Z7219 u74 74),Z2235,Z2235⟩,Z3152⟩,⟨⟨(R u65 Z443 65),Z5285,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1580 32),Z6592,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),(R Z7431 u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3428⟩,⟨⟨Z695,Z5564,Z695,Z695⟩,⟨(R u116 (R u98 Z1847 98) 116),(R Z6889 u85 85),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u113 Z2615 113),(R Z7658 u85 85),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3715⟩,⟨⟨Z1101,Z5831,Z1101,Z1101⟩,⟨(R u48 Z2038 48),Z7035,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u113 Z2933 113),Z4778⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4866,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1193,Z5956,Z1193,Z1193⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7086,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3005⟩,⟨⟨(R Z298 u69 69),Z5131,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1418 32),(R Z6302 u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2275 112),(R Z7308 u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3222⟩,⟨⟨Z539,Z5376,Z539,Z539⟩,⟨(R u96 Z1645 96),Z6717,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2430 112),Z7492,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3506⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5679,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1950 u34 34) u54 54),Z6933,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u113 Z2719 113),Z7799,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3832⟩⟩,⟨⟨⟨Z160,Z4917,Z160,Z160⟩,⟨(R u96 Z1229 96),(R Z6036 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u98 Z2164 98),(R Z7116 u85 85),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3050⟩,⟨⟨Z336,Z5174,Z336,Z336⟩,⟨Z1466,Z6396,Z1466,Z1466⟩,⟨Z2327,(R Z7342 u85 85),Z2327,Z2327⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z588,Z5414,Z588,Z588⟩,⟨(R u98 Z1753 98),(R Z6781 u85 85),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u48 Z2471 48),Z7538,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3620⟩,⟨⟨Z941,Z5706,Z941,Z941⟩,⟨(R u118 Z1970 118),(R Z6959 u85 85),(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z2796,Z3874⟩⟩,⟨⟨⟨Z185,Z5001,Z185,Z185⟩,⟨(R u89 (R Z1305 u81 81) 89),(R Z6104 u74 74),(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2219,(R Z7180 u74 74),Z2219,Z2219⟩,Z3115⟩,⟨⟨Z377,Z5224,Z377,Z377⟩,⟨(R u96 Z1547 96),(R Z6464 u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2344,Z7410,Z2344,Z2344⟩,Z3359⟩,⟨⟨Z654,Z5531,Z654,Z654⟩,⟨(R Z1812 u97 97),(R Z6827 u85 85),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2511 113),Z7602,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3677⟩,⟨⟨Z1017,Z5785,Z1017,Z1017⟩,⟨Z2016,Z7007,Z2016,Z2016⟩,Z2840,Z4747⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z5061,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1385,(R Z6200 u74 74),Z1385,Z1385⟩,⟨Z2239,(R (R Z7231 u74 74) u85 85),Z2239,Z2239⟩,Z3157⟩,⟨⟨(R u65 Z450 65),Z5302,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1600 96),Z6602,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2386 112),Z7454,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3436⟩,⟨⟨Z721,Z5573,Z721,Z721⟩,⟨(R u116 Z1854 116),Z6898,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2660 116),(R Z7665 u85 85),(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3758⟩,⟨⟨(R u118 Z1137 118),Z5837,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u48 Z2047 48),(R Z7044 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u113 (R u89 Z2939 89) 113),Z4791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1198 u85 85),Z5968,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2113,Z7093,Z2113,Z2113⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z308,Z5137,Z308,Z308⟩,⟨(R u32 Z1430 32),Z6320,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2285 112),Z7323,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3248⟩,⟨⟨Z545,Z5391,Z545,Z545⟩,⟨(R u96 Z1649 96),Z6724,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2434 112),Z7500,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3528⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5685,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 Z1955 98),Z6939,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u118 Z2768 118),Z7812,(R u118 Z2768 118),(R u118 Z2768 118)⟩,Z3856⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4929,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1241 96),Z6044,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u98 Z2170 98),Z7142,(R u98 Z2170 98),(R u98 Z2170 98)⟩,(R Z3077 u52 52)⟩,⟨⟨Z346,Z5188,Z346,Z346⟩,⟨Z1502,Z6416,Z1502,Z1502⟩,⟨Z2332,Z7373,Z2332,Z2332⟩,Z3322⟩,⟨⟨(R Z614 u74 74),Z5430,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u114 114),Z6789,(R (R u98 (R Z1762 u97 97) 98) u114 114),(R (R u98 (R Z1762 u97 97) 98) u114 114)⟩,⟨(R u112 Z2475 112),Z7544,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3647⟩,⟨⟨Z967,Z5730,Z967,Z967⟩,⟨Z1988,Z6969,Z1988,Z1988⟩,(R (R Z2810 u51 51) u53 53),Z3878⟩⟩,⟨⟨⟨Z191,Z5028,Z191,Z191⟩,⟨Z1333,(R Z6122 u85 85),Z1333,Z1333⟩,⟨Z2227,(R (R Z7190 u74 74) u85 85),Z2227,Z2227⟩,Z3132⟩,⟨⟨Z382,Z5234,Z382,Z382⟩,⟨(R u96 Z1558 96),(R Z6484 u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2349 48),Z7416,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3395⟩,⟨⟨(R Z666 u69 69),Z5541,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1817 u97 97),Z6859,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7615,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3701⟩,⟨⟨(R u116 Z1025 116),Z5813,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z2022,Z7013,Z2022,Z2022⟩,(R u118 (R u116 Z2867 116) 118),Z4754⟩⟩,⟨⟨⟨Z261,Z5069,Z261,Z261⟩,⟨Z1394,Z6242,Z1394,Z1394⟩,⟨(R u48 Z2247 48),(R (R Z7237 u74 74) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3179 u54 54)⟩,⟨⟨Z475,Z5311,Z475,Z475⟩,⟨(R u96 Z1604 96),Z6624,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),Z7461,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3455⟩,⟨⟨Z747,Z5580,Z747,Z747⟩,⟨(R u116 (R u98 Z1860 98) 116),(R (R Z6905 u74 74) u85 85),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u116 Z2671 116),(R Z7671 u85 85),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3762⟩,⟨⟨(R u118 Z1141 118),Z5855,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u112 Z2061 112),(R Z7052 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2959,Z4798⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4837,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1159,Z5862,Z1159,Z1159⟩,⟨(R u112 Z2071 112),Z7069,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2991⟩,⟨⟨Z289,Z5082,Z289,Z289⟩,⟨(R u89 Z1400 89),Z6260,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u48 Z2255 48),(R Z7276 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u118 Z3192 118)⟩,⟨⟨Z518,Z5339,Z518,Z518⟩,⟨(R u32 Z1629 32),Z6696,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),Z7470,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3465⟩,⟨⟨Z765,Z5597,Z765,Z765⟩,⟨(R Z1918 u97 97),Z6917,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u116 (R Z2677 u114 114) 116),Z7769,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4899,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 Z1209 32),Z5998,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2133 u97 97),Z7104,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3038⟩,⟨⟨(R u5 Z316 5),Z5153,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨(R u96 Z1445 96),(R Z6353 u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2310,Z7330,Z2310,Z2310⟩,Z3261⟩,⟨⟨Z560,Z5401,Z560,Z560⟩,⟨(R u96 Z1654 96),Z6744,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2457 48),(R Z7509 u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3579⟩,⟨⟨(R u50 Z898 50),Z5692,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u118 Z1960 118),(R Z6947 u85 85),(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u118 (R Z2781 u114 114) 118),Z3862⟩⟩,⟨⟨⟨Z177,Z4948,Z177,Z177⟩,⟨(R u89 Z1281 89),Z6070,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2203,Z7149,Z2203,Z2203⟩,(R u116 Z3087 116)⟩,⟨⟨(R Z352 u69 69),Z5198,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1516 u85 85),Z6440,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2337,Z7395,Z2337,Z2337⟩,Z3335⟩,⟨⟨Z621,Z5508,Z621,Z621⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6809,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2480 112),(R Z7570 u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3654⟩,⟨⟨(R Z985 u81 81),Z5746,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1996,(R Z6978 u85 85),Z1996,Z1996⟩,Z2829,Z4733⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z5045,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨(R u89 Z1342 89),Z6144,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2232,(R (R Z7203 u74 74) u85 85),Z2232,Z2232⟩,Z3146⟩,⟨⟨Z403,Z5257,Z403,Z403⟩,⟨(R u32 Z1577 32),Z6572,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2363 48),(R Z7426 u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3422⟩,⟨⟨Z688,Z5560,Z688,Z688⟩,⟨(R (R Z1844 u34 34) u52 52),Z6886,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u113 Z2612 113),(R Z7653 u85 85),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3710⟩,⟨⟨Z1036,Z5825,Z1036,Z1036⟩,⟨Z2030,Z7020,Z2030,Z2030⟩,(R u113 Z2927 113),Z4766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4848,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1167,Z5871,Z1167,Z1167⟩,⟨Z2084,Z7078,Z2084,Z2084⟩,(R Z2997 u114 114)⟩,⟨⟨(R Z294 u69 69),Z5108,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1406,Z6286,Z1406,Z1406⟩,⟨(R u112 Z2269 112),Z7298,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3203⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5361,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1642 32),Z6712,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2411 48),Z7484,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3501⟩,⟨⟨Z773,Z5652,Z773,Z773⟩,⟨(R (R Z1923 u69 69) u97 97),Z6924,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7779,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3829⟩⟩,⟨⟨⟨Z141,Z4904,Z141,Z141⟩,⟨(R u32 Z1218 32),Z6020,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2146,(R Z7111 u85 85),Z2146,Z2146⟩,Z3047⟩,⟨⟨Z333,Z5168,Z333,Z333⟩,⟨(R u96 Z1456 96),Z6372,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2315,(R Z7339 u85 85),Z2315,Z2315⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z564,Z5407,Z564,Z564⟩,⟨(R u96 Z1658 96),Z6764,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2465 48),Z7532,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3616⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5697,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u118 (R u98 Z1967 98) 118),Z6955,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,(R u118 (R Z2786 u114 114) 118),Z3868⟩⟩,⟨⟨⟨Z181,Z4994,Z181,Z181⟩,⟨(R u89 (R Z1301 u81 81) 89),Z6092,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2209,(R Z7175 u74 74),Z2209,Z2209⟩,Z3105⟩,⟨⟨Z359,Z5206,Z359,Z359⟩,⟨(R u32 Z1534 32),(R Z6458 u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2341,Z7403,Z2341,Z2341⟩,Z3351⟩,⟨⟨Z647,Z5526,Z647,Z647⟩,⟨Z1798,(R Z6821 u85 85),Z1798,Z1798⟩,⟨(R u112 Z2484 112),(R Z7577 u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3663⟩,⟨⟨Z992,Z5770,Z992,Z992⟩,⟨Z2010,Z7001,Z2010,Z2010⟩,Z2836,Z4743⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z5053,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1377,(R Z6172 u74 74),Z1377,Z1377⟩,⟨Z2236,(R Z7223 u74 74),Z2236,Z2236⟩,Z3153⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z5292,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u32 Z1581 32),Z6594,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2377 112),(R Z7432 u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3430⟩,⟨⟨Z697,Z5565,Z697,Z697⟩,⟨(R u98 Z1848 98),Z6892,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2616 113),(R Z7660 u85 85),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3733⟩,⟨⟨(R Z1121 u54 54),Z5833,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u48 Z2039 48),(R Z7038 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u113 (R u89 Z2934 89) 113),Z4783⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4875,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1195 u85 85),Z5960,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7087,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3006⟩,⟨⟨Z299,Z5132,Z299,Z299⟩,⟨(R u32 Z1419 32),(R Z6304 u85 85),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2279 112),Z7311,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3223⟩,⟨⟨Z541,Z5378,Z541,Z541⟩,⟨(R u96 Z1646 96),(R Z6719 u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2431 112),Z7493,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3510⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5681,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 Z1951 98),(R Z6934 u85 85),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2724 113),Z7800,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3852⟩⟩,⟨⟨⟨Z161,Z4919,Z161,Z161⟩,⟨(R u96 Z1232 96),Z6038,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2165,(R Z7117 u85 85),Z2165,Z2165⟩,Z3051⟩,⟨⟨Z343,Z5177,Z343,Z343⟩,⟨Z1486,(R Z6402 u85 85),Z1486,Z1486⟩,⟨Z2328,Z7362,Z2328,Z2328⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z590,Z5417,Z590,Z590⟩,⟨(R u98 Z1756 98),Z6784,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u112 Z2472 112),Z7539,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3642⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5707,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1977,Z6962,Z1977,Z1977⟩,Z2797,Z3875⟩⟩,⟨⟨⟨Z187,Z5014,Z187,Z187⟩,⟨(R u89 (R Z1306 u81 81) 89),Z6108,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2224,(R Z7181 u74 74),Z2224,Z2224⟩,Z3121⟩,⟨⟨Z378,Z5227,Z378,Z378⟩,⟨(R u96 Z1548 96),(R Z6466 u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2345,(R Z7411 u85 85),Z2345,Z2345⟩,Z3363⟩,⟨⟨Z657,Z5534,Z657,Z657⟩,⟨(R Z1813 u97 97),(R Z6828 u85 85),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2512 113),Z7604,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3688⟩,⟨⟨(R u116 Z1019 116),Z5788,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z2018,Z7008,Z2018,Z2018⟩,(R Z2864 u54 54),Z4749⟩⟩,⟨⟨⟨(R u5 Z218 5),Z5065,(R u5 Z218 5),(R u5 Z218 5)⟩,⟨(R u89 Z1388 89),(R Z6220 u74 74),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2240,(R (R Z7234 u74 74) u85 85),Z2240,Z2240⟩,Z3158⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z5306,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u96 Z1601 96),Z6616,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2387 112),Z7457,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3437⟩,⟨⟨(R Z723 u74 74),Z5574,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6899,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u116 Z2662 116),(R Z7666 u85 85),(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3759⟩,⟨⟨Z1138,Z5848,Z1138,Z1138⟩,⟨(R u48 Z2048 48),(R Z7045 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2946,Z4793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4885,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1199,Z5978,Z1199,Z1199⟩,⟨Z2121,(R Z7095 u85 85),Z2121,Z2121⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z309,Z5147,Z309,Z309⟩,⟨(R u32 Z1431 32),Z6324,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2286 112),Z7324,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3253⟩,⟨⟨Z547,Z5393,Z547,Z547⟩,⟨(R u96 Z1650 96),Z6729,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2435 112),(R Z7503 u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3531⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5686,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u118 (R u98 Z1956 98) 118),Z6942,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R u118 Z2770 118),Z7815,(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4935,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1242 96),Z6050,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u98 Z2176 98),Z7143,(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R Z3078 u52 52)⟩,⟨⟨(R Z347 u69 69),Z5189,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u89 Z1504 89),Z6418,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2333,Z7374,Z2333,Z2333⟩,Z3324⟩,⟨⟨Z616,Z5453,Z616,Z616⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u114 114),Z6790,(R (R u98 (R Z1763 u97 97) 98) u114 114),(R (R u98 (R Z1763 u97 97) 98) u114 114)⟩,⟨(R u112 Z2476 112),Z7545,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3649⟩,⟨⟨Z968,Z5731,Z968,Z968⟩,⟨Z1989,Z6970,Z1989,Z1989⟩,(R (R Z2813 u51 51) u53 53),Z3879⟩⟩,⟨⟨⟨Z192,Z5030,Z192,Z192⟩,⟨(R u89 Z1335 89),(R Z6124 u85 85),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2228,(R Z7193 u74 74),Z2228,Z2228⟩,Z3133⟩,⟨⟨Z385,Z5246,Z385,Z385⟩,⟨(R u96 Z1559 96),(R Z6486 u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),Z7419,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3397⟩,⟨⟨(R Z668 u69 69),Z5547,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1818,Z6860,Z1818,Z1818⟩,⟨(R u116 (R u113 Z2602 113) 116),Z7617,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3703⟩,⟨⟨Z1027,Z5815,Z1027,Z1027⟩,⟨Z2024,Z7014,Z2024,Z2024⟩,(R u118 (R u116 Z2878 116) 118),Z4758⟩⟩,⟨⟨⟨Z262,Z5072,Z262,Z262⟩,⟨Z1395,Z6244,Z1395,Z1395⟩,⟨(R u48 Z2248 48),(R Z7257 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3181⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5312,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1605 96),Z6628,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2401,Z7464,Z2401,Z2401⟩,Z3456⟩,⟨⟨Z748,Z5582,Z748,Z748⟩,⟨Z1871,(R Z6908 u74 74),Z1871,Z1871⟩,⟨(R u116 Z2673 116),(R Z7672 u85 85),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3763⟩,⟨⟨(R Z1142 u85 85),Z5856,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u112 Z2064 112),Z7055,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2962,Z4812⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4842,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1160,Z5865,Z1160,Z1160⟩,⟨(R u112 Z2074 112),(R Z7070 u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z2993 u114 114)⟩,⟨⟨Z290,Z5086,Z290,Z290⟩,⟨(R u89 Z1401 89),Z6262,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u48 Z2259 48),Z7293,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u118 Z3193 118)⟩,⟨⟨Z519,Z5356,Z519,Z519⟩,⟨(R u32 Z1636 32),Z6700,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2408 48),Z7471,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3467⟩,⟨⟨Z768,Z5624,Z768,Z768⟩,⟨(R (R Z1919 u69 69) u97 97),Z6918,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u116 (R Z2678 u114 114) 116),Z7772,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4900,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 Z1210 32),Z6000,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2134 u97 97),Z7105,(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3041⟩,⟨⟨Z320,Z5155,Z320,Z320⟩,⟨(R u96 Z1450 96),(R Z6355 u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2312,(R Z7334 u85 85),Z2312,Z2312⟩,Z3262⟩,⟨⟨Z561,Z5402,Z561,Z561⟩,⟨(R u96 Z1655 96),Z6747,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2458 48),(R Z7510 u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3613⟩,⟨⟨Z920,Z5693,Z920,Z920⟩,⟨(R u118 (R u98 Z1962 98) 118),Z6950,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,(R u118 (R Z2782 u114 114) 118),Z3863⟩⟩,⟨⟨⟨Z178,Z4950,Z178,Z178⟩,⟨(R u89 Z1283 89),Z6072,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2204,Z7150,Z2204,Z2204⟩,(R u116 Z3092 116)⟩,⟨⟨Z353,Z5201,Z353,Z353⟩,⟨(R u32 Z1523 32),Z6442,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2338,Z7398,Z2338,Z2338⟩,Z3337⟩,⟨⟨Z622,Z5513,Z622,Z622⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6814,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R Z7571 u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3656⟩,⟨⟨(R Z986 u81 81),Z5749,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z2001,(R Z6979 u85 85),Z2001,Z2001⟩,Z2832,Z4734⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z5046,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R Z1359 u74 74),Z6156,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2233,(R Z7207 u74 74),Z2233,Z2233⟩,Z3147⟩,⟨⟨Z404,Z5267,Z404,Z404⟩,⟨(R u32 Z1578 32),Z6576,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),(R Z7427 u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3424⟩,⟨⟨Z689,Z5561,Z689,Z689⟩,⟨(R u98 Z1845 98),Z6887,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2613 113),(R Z7656 u85 85),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3712⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5827,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u48 Z2032 48),Z7021,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u113 (R u89 Z2928 89) 113),Z4768⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4861,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1180,Z5872,Z1180,Z1180⟩,⟨(R (R Z2104 u33 33) u57 57),Z7082,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,(R Z2998 u114 114)⟩,⟨⟨(R Z295 u69 69),Z5111,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1411,Z6288,Z1411,Z1411⟩,⟨(R u112 Z2273 112),Z7299,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3207⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5362,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1643 96),Z6715,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2428 112),Z7487,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3503⟩,⟨⟨Z774,Z5670,Z774,Z774⟩,⟨Z1924,Z6929,Z1924,Z1924⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7794,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3830⟩⟩,⟨⟨⟨Z158,Z4909,Z158,Z158⟩,⟨(R u32 Z1219 32),Z6024,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2159,(R Z7114 u85 85),Z2159,Z2159⟩,Z3048⟩,⟨⟨Z334,Z5172,Z334,Z334⟩,⟨(R u96 Z1457 96),Z6388,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2318,(R Z7340 u85 85),Z2318,Z2318⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z565,Z5411,Z565,Z565⟩,⟨(R u98 Z1749 98),Z6771,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2468 48),Z7535,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3617⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5701,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u98 Z1968 98),Z6957,(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z2787,Z3869⟩⟩,⟨⟨⟨Z182,Z4996,Z182,Z182⟩,⟨(R u89 (R Z1302 u81 81) 89),Z6094,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2217,(R (R Z7176 u74 74) u85 85),Z2217,Z2217⟩,Z3108⟩,⟨⟨Z366,Z5207,Z366,Z366⟩,⟨(R u32 Z1535 32),(R Z6460 u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2342,Z7404,Z2342,Z2342⟩,Z3352⟩,⟨⟨Z650,Z5528,Z650,Z650⟩,⟨Z1800,(R Z6822 u85 85),Z1800,Z1800⟩,⟨(R u112 Z2485 112),Z7597,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3672⟩,⟨⟨Z995,Z5772,Z995,Z995⟩,⟨Z2014,Z7005,Z2014,Z2014⟩,Z2837,Z4744⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z5056,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1380,(R Z6176 u74 74),Z1380,Z1380⟩,⟨Z2237,(R (R Z7229 u74 74) u85 85),Z2237,Z2237⟩,Z3155⟩,⟨⟨(R u65 Z447 65),Z5294,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1582 32),Z6596,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),(R Z7433 u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3433⟩,⟨⟨Z705,Z5568,Z705,Z705⟩,⟨(R u116 Z1850 116),Z6893,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2617 113),(R Z7663 u85 85),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3738⟩,⟨⟨Z1133,Z5834,Z1133,Z1133⟩,⟨(R u48 Z2044 48),(R Z7040 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u113 Z2936 113),Z4785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4876,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1196 u85 85),(R Z5964 u74 74),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7088,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3009⟩,⟨⟨Z300,Z5134,Z300,Z300⟩,⟨(R u32 Z1420 32),Z6316,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2280 112),Z7312,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3235⟩,⟨⟨Z542,Z5380,Z542,Z542⟩,⟨(R u96 Z1647 96),Z6722,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2432 112),Z7494,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3515⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5683,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u118 Z1953 118),Z6937,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2763 118),Z7801,(R u118 Z2763 118),(R u118 Z2763 118)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4921,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1235 96),Z6040,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u98 Z2167 98),Z7137,(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3052⟩,⟨⟨Z344,Z5179,Z344,Z344⟩,⟨(R u89 Z1498 89),(R Z6404 u85 85),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2329,Z7367,Z2329,Z2329⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z591,Z5423,Z591,Z591⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6785,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2473 112),Z7542,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3644⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5724,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1978,Z6963,Z1978,Z1978⟩,Z2807,Z3876⟩⟩,⟨⟨⟨Z189,Z5017,Z189,Z189⟩,⟨Z1307,Z6112,Z1307,Z1307⟩,⟨Z2225,(R Z7186 u74 74),Z2225,Z2225⟩,(R (R Z3126 u53 53) u57 57)⟩,⟨⟨Z379,Z5228,Z379,Z379⟩,⟨(R u96 Z1556 96),(R Z6468 u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2346,Z7414,Z2346,Z2346⟩,Z3393⟩,⟨⟨Z660,Z5537,Z660,Z660⟩,⟨(R Z1814 u97 97),Z6848,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2515 113),Z7605,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3697⟩,⟨⟨(R u116 Z1022 116),Z5795,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z2019,Z7009,Z2019,Z2019⟩,(R Z2865 u52 52),Z4751⟩⟩,⟨⟨⟨Z247,Z5066,Z247,Z247⟩,⟨(R u89 Z1389 89),(R Z6224 u74 74),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2241,(R (R Z7235 u74 74) u85 85),Z2241,Z2241⟩,Z3165⟩,⟨⟨Z471,Z5308,Z471,Z471⟩,⟨(R u96 Z1602 96),Z6620,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2388 112),Z7458,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3439⟩,⟨⟨Z724,Z5575,Z724,Z724⟩,⟨(R u98 Z1857 98),(R Z6902 u74 74),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u116 Z2663 116),(R Z7669 u85 85),(R u116 Z2663 116),(R u116 Z2663 116)⟩,Z3760⟩,⟨⟨(R u118 Z1139 118),Z5849,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u48 Z2050 48),(R Z7049 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u50 Z2957 50),Z4795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4887,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1200 u85 85),Z5980,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2122,Z7098,Z2122,Z2122⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z310,Z5149,Z310,Z310⟩,⟨(R u32 Z1432 32),Z6336,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2287 112),Z7325,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3258⟩,⟨⟨Z548,Z5395,Z548,Z548⟩,⟨(R u96 Z1651 96),Z6735,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2436 112),(R Z7504 u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3533⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5687,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 Z1957 98),Z6944,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u118 Z2774 118),Z7816,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3859⟩⟩,⟨⟨⟨Z173,Z4938,Z173,Z173⟩,⟨(R u96 Z1244 96),(R Z6054 u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u98 Z2179 98),Z7144,(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R u116 Z3080 116)⟩,⟨⟨(R Z348 u69 69),Z5192,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u89 Z1505 89),Z6420,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2334,Z7375,Z2334,Z2334⟩,Z3328⟩,⟨⟨(R Z617 u74 74),Z5484,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1765,Z6793,Z1765,Z1765⟩,⟨(R u112 Z2477 112),Z7551,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3651⟩,⟨⟨Z970,Z5738,Z970,Z970⟩,⟨Z1990,(R Z6973 u85 85),Z1990,Z1990⟩,Z2815,Z3880⟩⟩,⟨⟨⟨Z193,Z5032,Z193,Z193⟩,⟨(R u89 Z1337 89),Z6136,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2229,(R Z7194 u74 74),Z2229,Z2229⟩,Z3139⟩,⟨⟨Z386,Z5251,Z386,Z386⟩,⟨(R u96 Z1560 96),(R Z6488 u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2360 48),Z7420,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3399⟩,⟨⟨(R Z669 u69 69),Z5549,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1825,Z6861,Z1825,Z1825⟩,⟨(R u116 (R u113 Z2603 113) 116),Z7631,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3704⟩,⟨⟨(R u116 Z1028 116),Z5816,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2025,Z7015,Z2025,Z2025⟩,(R u118 (R u116 Z2879 116) 118),Z4760⟩⟩,⟨⟨⟨Z284,Z5078,Z284,Z284⟩,⟨(R u89 Z1397 89),(R Z6246 u85 85),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2249 48),(R Z7264 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3182 u54 54)⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5330,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1606 96),Z6640,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2403 48),Z7465,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3460⟩,⟨⟨Z749,Z5583,Z749,Z749⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6909 u74 74),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 Z2674 116),(R Z7682 u85 85),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3764⟩,⟨⟨Z1148,Z5858,Z1148,Z1148⟩,⟨(R u112 Z2065 112),(R Z7056 u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2982,Z4819⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4843,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z1161,Z5868,Z1161,Z1161⟩,⟨(R u112 Z2076 112),Z7073,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z2994 u114 114)⟩,⟨⟨Z291,Z5087,Z291,Z291⟩,⟨(R u89 Z1402 89),Z6268,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u48 Z2260 48),Z7294,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u118 Z3201 118)⟩,⟨⟨Z522,Z5357,Z522,Z522⟩,⟨(R u32 Z1638 32),Z6704,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2409 48),Z7473,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3498⟩,⟨⟨Z770,Z5645,Z770,Z770⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6920 u85 85),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7773,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4902,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1215 32),Z6004,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2135 u97 97),(R Z7109 u85 85),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3044⟩,⟨⟨Z331,Z5164,Z331,Z331⟩,⟨(R u96 Z1451 96),(R Z6356 u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2313,(R Z7335 u85 85),Z2313,Z2313⟩,Z3264⟩,⟨⟨Z562,Z5404,Z562,Z562⟩,⟨(R u96 Z1656 96),(R Z6748 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2462 48),(R Z7511 u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3614⟩,⟨⟨Z926,Z5694,Z926,Z926⟩,⟨(R u98 Z1963 98),Z6951,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u118 (R Z2783 u114 114) 118),Z3866⟩⟩,⟨⟨⟨Z179,Z4971,Z179,Z179⟩,⟨(R u89 Z1284 89),Z6074,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2205,Z7151,Z2205,Z2205⟩,Z3094⟩,⟨⟨Z354,Z5202,Z354,Z354⟩,⟨(R u32 Z1531 32),Z6444,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2339,(R Z7399 u85 85),Z2339,Z2339⟩,Z3339⟩,⟨⟨Z628,Z5520,Z628,Z628⟩,⟨Z1796,Z6816,Z1796,Z1796⟩,⟨(R u112 Z2482 112),(R Z7575 u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3658⟩,⟨⟨(R Z988 u81 81),Z5764,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z2004,(R Z6980 u85 85),Z2004,Z2004⟩,Z2834,Z4737⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z5049,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1360,Z6164,Z1360,Z1360⟩,⟨Z2234,(R (R Z7215 u74 74) u85 85),Z2234,Z2234⟩,Z3151⟩,⟨⟨Z405,Z5273,Z405,Z405⟩,⟨(R u32 Z1579 32),Z6588,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),(R Z7430 u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3427⟩,⟨⟨Z694,Z5563,Z694,Z694⟩,⟨(R u98 Z1846 98),Z6888,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2614 113),(R Z7657 u85 85),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3713⟩,⟨⟨Z1095,Z5830,Z1095,Z1095⟩,⟨(R u48 Z2035 48),Z7032,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u113 Z2930 113),Z4777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4864,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1191,Z5938,Z1191,Z1191⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7083 u85 85),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z2999⟩,⟨⟨(R Z296 u69 69),Z5113,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1414 32),Z6300,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2274 112),Z7303,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3211⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5374,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1644 96),Z6716,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2429 112),(R Z7489 u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3505⟩,⟨⟨Z775,Z5671,Z775,Z775⟩,⟨(R Z1946 u34 34),Z6932,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2718 113),Z7795,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3831⟩⟩,⟨⟨⟨Z159,Z4915,Z159,Z159⟩,⟨(R u32 Z1221 32),Z6030,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2162 u34 34),(R Z7115 u85 85),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3049⟩,⟨⟨Z335,Z5173,Z335,Z335⟩,⟨(R u96 Z1458 96),Z6392,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2326,(R Z7341 u85 85),Z2326,Z2326⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z567,Z5413,Z567,Z567⟩,⟨(R u98 Z1751 98),Z6779,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u48 Z2469 48),Z7537,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3619⟩,⟨⟨Z936,Z5704,Z936,Z936⟩,⟨(R u118 (R u98 Z1969 98) 118),Z6958,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,Z2795,Z3873⟩⟩,⟨⟨⟨Z184,Z4998,Z184,Z184⟩,⟨(R u89 (R Z1304 u81 81) 89),Z6100,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2218,(R Z7179 u74 74),Z2218,Z2218⟩,Z3109⟩,⟨⟨Z374,Z5221,Z374,Z374⟩,⟨(R u96 Z1546 96),(R Z6462 u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2343,Z7409,Z2343,Z2343⟩,Z3357⟩,⟨⟨Z651,Z5529,Z651,Z651⟩,⟨Z1809,(R Z6826 u85 85),Z1809,Z1809⟩,⟨(R u112 Z2487 112),Z7601,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3675⟩,⟨⟨(R Z1014 u52 52),Z5784,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z2015,Z7006,Z2015,Z2015⟩,Z2838,Z4745⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z5059,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R Z1381 u25 25),(R Z6184 u74 74),(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2238,(R (R Z7230 u74 74) u85 85),Z2238,Z2238⟩,Z3156⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z5297,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u96 Z1599 96),Z6600,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),Z7453,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3434⟩,⟨⟨(R Z720 u74 74),Z5570,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u116 Z1852 116),Z6894,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2659 116),(R Z7664 u85 85),(R u116 Z2659 116),(R u116 Z2659 116)⟩,Z3756⟩,⟨⟨(R u118 Z1134 118),Z5836,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u48 Z2045 48),(R (R Z7041 u74 74) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u113 (R u89 Z2937 89) 113),Z4789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1197 u85 85),Z5966,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2110,Z7091,Z2110,Z2110⟩,Z3018⟩,⟨⟨(R u5 Z302 5),Z5136,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R u32 Z1426 32),Z6318,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2281 112),(R Z7320 u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3236⟩,⟨⟨Z543,Z5390,Z543,Z543⟩,⟨(R u96 Z1648 96),Z6723,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2433 112),Z7499,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3519⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5684,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1954,Z6938,Z1954,Z1954⟩,⟨(R u118 Z2764 118),Z7802,(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z3855⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4923,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1238 96),Z6042,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2168,Z7141,Z2168,Z2168⟩,Z3075⟩,⟨⟨Z345,Z5186,Z345,Z345⟩,⟨(R u89 Z1499 89),Z6414,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2330,Z7370,Z2330,Z2330⟩,Z3320⟩,⟨⟨(R Z612 u74 74),Z5427,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),Z6786,(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,⟨(R u112 Z2474 112),Z7543,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3645⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5727,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1983,Z6968,Z1983,Z1983⟩,(R (R Z2808 u51 51) u53 53),Z3877⟩⟩,⟨⟨⟨Z190,Z5019,Z190,Z190⟩,⟨Z1327,Z6120,Z1327,Z1327⟩,⟨Z2226,(R Z7188 u74 74),Z2226,Z2226⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z380,Z5233,Z380,Z380⟩,⟨(R u96 Z1557 96),(R Z6480 u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2347,Z7415,Z2347,Z2347⟩,Z3394⟩,⟨⟨(R Z665 u69 69),Z5540,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1815 u97 97),Z6856,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z7609,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3699⟩,⟨⟨(R u116 Z1024 116),Z5810,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z2021,Z7012,Z2021,Z2021⟩,(R (R Z2866 u52 52) u54 54),Z4752⟩⟩,⟨⟨⟨(R u5 Z249 5),Z5067,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u89 Z1390 89),Z6240,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u48 Z2243 48),(R (R Z7236 u74 74) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3177⟩,⟨⟨Z472,Z5309,Z472,Z472⟩,⟨(R u96 Z1603 96),Z6622,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),Z7459,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3452⟩,⟨⟨Z742,Z5576,Z742,Z742⟩,⟨(R u116 (R u98 Z1858 98) 116),(R Z6904 u74 74),(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u116 Z2664 116),(R Z7670 u85 85),(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3761⟩,⟨⟨(R u118 Z1140 118),Z5852,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u112 Z2058 112),(R Z7051 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2958,Z4797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4888,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,(R Z5982 u85 85),Z1201,Z1201⟩,⟨(R Z2130 u97 97),Z7099,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3026⟩,⟨⟨(R u5 Z314 5),Z5150,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R u96 Z1440 96),Z6344,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2295,Z7328,Z2295,Z2295⟩,Z3259⟩,⟨⟨Z557,Z5396,Z557,Z557⟩,⟨(R u96 Z1652 96),Z6739,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2437 112),(R Z7505 u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3564⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5689,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u118 Z1958 118),Z6945,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2776 118),Z7828,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3860⟩⟩,⟨⟨⟨Z174,Z4940,Z174,Z174⟩,⟨(R u96 Z1245 96),(R Z6056 u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2185 u74 74),Z7145,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3081⟩,⟨⟨(R Z349 u69 69),Z5194,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1508,Z6424,Z1508,Z1508⟩,⟨Z2335,Z7379,Z2335,Z2335⟩,Z3331⟩,⟨⟨Z618,Z5487,Z618,Z618⟩,⟨Z1770,(R Z6794 u85 85),Z1770,Z1770⟩,⟨(R u112 Z2478 112),Z7563,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3652⟩,⟨⟨Z979,Z5741,Z979,Z979⟩,⟨Z1993,(R Z6974 u85 85),Z1993,Z1993⟩,Z2823,Z3881⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z5043,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u89 Z1338 89),Z6138,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2230,(R Z7198 u74 74),Z2230,Z2230⟩,Z3143⟩,⟨⟨Z392,Z5252,Z392,Z392⟩,⟨(R u96 Z1561 96),(R Z6492 u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2361 48),Z7422,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3412⟩,⟨⟨(R Z670 u69 69),Z5558,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1827,Z6862,Z1827,Z1827⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7632,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3706⟩,⟨⟨(R u116 Z1031 116),Z5817,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2027,Z7018,Z2027,Z2027⟩,(R u113 Z2921 113),Z4761⟩⟩,⟨⟨⟨Z286,Z5080,Z286,Z286⟩,⟨(R u89 Z1398 89),(R Z6248 u85 85),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u48 Z2253 48),(R Z7265 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R Z3184 u54 54)⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5333,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1607 96),Z6648,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2405 48),Z7466,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3462⟩,⟨⟨Z761,Z5585,Z761,Z761⟩,⟨Z1899,(R Z6913 u74 74),Z1899,Z1899⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z7685 u85 85),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3820⟩,⟨⟨Z1149,Z5859,Z1149,Z1149⟩,⟨(R u112 Z2067 112),Z7060,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2984,Z4824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23959 ok23959)
