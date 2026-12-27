import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s40774 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326221) (lf 129751902421006) (lf 57349)) (node (lf 270365) (lf 8043600154838469885976) (lf 135256306401396) (lf 270365)) (node (lf 96718788214909369626001440) (lf 9298239979323086733370) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 16375881844) (lf 16980353243) (lf 16980353243))) (node (node (lf 5033287691) (lf 3522881) (lf 91270471254042) (lf 5033287691)) (node (lf 11879686309) (lf 7379517370382741323804) (lf 11879686309) (lf 11879686309)) (node (lf 1486237360290619402) (lf 909815644542287880) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16443547813) (lf 8707601867903835865096) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175854093) (lf 3539325) (lf 7748434241857140441124) (lf 26939175854093)) (node (lf 64324987412517) (lf 9150422816960100646942) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965261) (lf 801729254424723478) (lf 7583965261) (lf 7583965261)) (node (lf 2007157) (lf 9224047653772882788364) (lf 2007157) (lf 2007157))) (node (node (lf 118209782161559) (lf 6862891440528599253016) (lf 135255769268332) (lf 118209782161559)) (node (lf 67624193450011) (lf 9372080988917983051816) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804116164759) (lf 1360033) (lf 135804116164759) (lf 135804116164759)) (node (lf 138005018534075) (lf 137448349712396) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 4630814725) (lf 3424537) (lf 1125982378402201622) (lf 4630814725)) (node (lf 125905692598437) (lf 9371846792941266337816) (lf 9224435001823744327762) (lf 125905692598437)) (node (lf 9445588753034933305504) (lf 9372081006510169096264) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6375989279) (lf 7231754255613330292744) (lf 6375989279) (lf 6375989279))) (node (node (lf 80999653353768227677749252) (lf 3359055) (lf 134151559610394) (lf 80999653353768227677749252)) (node (lf 166030416937007) (lf 8043735265026314502172) (lf 166030416937007) (lf 166030416937007)) (node (lf 42336231399437) (lf 76974471200780) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 891820487486242824) (lf 16846250187) (lf 16846250187))) (node (node (lf 7674638256168252850316) (lf 878294296917508126) (lf 8707773020082839044132) (lf 7674638256168252850316)) (node (lf 16443154597) (lf 8855419026968287068190) (lf 16443154597) (lf 16443154597)) (node (lf 1522266157846528083) (lf 17248337946) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905641074869) (lf 7453223273088327909388) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14563877015) (lf 7895918115857467949080) (lf 13289013298) (lf 14563877015)) (node (lf 8389107771) (lf 8043618181331607306286) (lf 8389107771) (lf 8389107771)) (node (lf 14564384981) (lf 1098976174271266866) (lf 14564384981) (lf 14564384981)) (node (lf 139105067245789) (lf 9529671694) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 22541129293831) (lf 3178789) (lf 135251071516694) (lf 22541129293831)) (node (lf 26940786647049) (lf 9372080980121890029592) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377247941) (lf 9372026971011221946454) (lf 125908377247941) (lf 125908377247941)) (node (lf 1056861) (lf 7453124191697502322696) (lf 1056861) (lf 1056861))) (node (node (lf 7526974222789667537028) (lf 3490145) (lf 115462009143322) (lf 7526974222789667537028)) (node (lf 7583703057) (lf 7600815249972386922526) (lf 7583703057) (lf 7583703057)) (node (lf 130305886871693) (lf 1098966829160628236) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091621) (lf 8707809033486695284744) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14295474329) (lf 7379400270195359711248) (lf 882803394640117810) (lf 14295474329)) (node (lf 105015642742935) (lf 7896017203845363302440) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327672045651) (lf 134151224066074) (lf 64327672045651) (lf 64327672045651)) (node (lf 140204310192311) (lf 891810592149880844) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1286173) (lf 8043537104443686584344) (lf 909835989533933636) (lf 1286173)) (node (lf 16980091037) (lf 8043618184630142189620) (lf 16980091037) (lf 16980091037)) (node (lf 67626341195803) (lf 141303083483244) (lf 67626341195803) (lf 67626341195803)) (node (lf 1056895) (lf 945847190743040014) (lf 1056895) (lf 1056895)))) (node (node (node (lf 110511187370117) (lf 3227955) (lf 111060741341206) (lf 110511187370117)) (node (lf 12550774923) (lf 9371657643955939688476) (lf 12550774923) (lf 12550774923)) (node (lf 110514274869385) (lf 141303082745889) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105561) (lf 9224047651573859532808) (lf 2105561) (lf 2105561))) (node (node (lf 81605370651179753903570950) (lf 3424633) (lf 135255768793114) (lf 81605370651179753903570950)) (node (lf 102816619602099) (lf 6862999530218191224862) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912858300615) (lf 108862456840206) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132188794928) (lf 891790800940285964) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 30238247673863) (lf 7379517363785671557136) (lf 129755660992620) (lf 30238247673863)) (node (lf 8120639529) (lf 7896107275837910876200) (lf 8120639529) (lf 8120639529)) (node (lf 16443482325) (lf 11006910500) (lf 16443482325) (lf 16443482325)) (node (lf 2056315) (lf 1098987170125742092) (lf 2056315) (lf 2056315))) (node (node (lf 34636696870927) (lf 7822203197156533583896) (lf 16510386244) (lf 34636696870927)) (node (lf 17114325179) (lf 9298140897932261146678) (lf 17114325179) (lf 17114325179)) (node (lf 1126021967399051466) (lf 1157562556744679498) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3293443) (lf 107761669537806) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 134149948997646) (lf 1204357)) (node (lf 1319069) (lf 7379535382582227583000) (lf 9002956974950468698186) (lf 1319069)) (node (lf 1564833) (lf 9372080998813587701818) (lf 1564833) (lf 1564833)) (node (lf 14832803997) (lf 16778535034) (lf 14832803997) (lf 14832803997))) (node (node (lf 13624254603) (lf 3260741) (lf 945846087204503578) (lf 13624254603)) (node (lf 11611185293) (lf 7527109337371195686940) (lf 11611185293) (lf 11611185293)) (node (lf 129207314800843) (lf 10805641224) (lf 129207314800843) (lf 129207314800843)) (node (lf 925769) (lf 801732002264268808) (lf 925769) (lf 925769))) (node (node (lf 44531361882121) (lf 3473791) (lf 891820489365291044) (lf 44531361882121)) (node (lf 12416622771) (lf 7600959365160463040542) (lf 12416622771) (lf 12416622771)) (node (lf 14027448525) (lf 1157540563022135318) (lf 14027448525) (lf 14027448525)) (node (lf 68727329169461) (lf 882782497342177292) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782210711) (lf 7895909108658213191704) (lf 16778575994) (lf 118209782210711)) (node (lf 12685107379) (lf 8043699245025388494892) (lf 12685107379) (lf 12685107379)) (node (lf 9076798002144061571270) (lf 16510140577) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372081034555501002938) (lf 747680011045224462) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 13221568645) (lf 3195163) (lf 891802896239460374) (lf 13221568645)) (node (lf 125906229502117) (lf 7822347312344609701912) (lf 9224471030620763357266) (lf 125906229502117)) (node (lf 1728707) (lf 9150666036628746534988) (lf 1728707) (lf 1728707)) (node (lf 17114587355) (lf 8707493781512778776584) (lf 17114587355) (lf 17114587355))) (node (node (lf 86321394720907) (lf 3277139) (lf 909824986230177818) (lf 86321394720907)) (node (lf 12819226791) (lf 9298140883638609985564) (lf 12819226791) (lf 12819226791)) (node (lf 59929625468941) (lf 91270270779404) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727060930637) (lf 1107993269600026632) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1466515) (lf 900827139535339566) (lf 9224281854147646013476) (lf 1466515)) (node (lf 34638307680279) (lf 9372026940224896368670) (lf 34638307680279) (lf 34638307680279)) (node (lf 120410953392339) (lf 141300398063642) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298276040563618513108) (lf 1107975677682155532) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 32437673631771) (lf 9297870665461944008728) (lf 111062620389426) (lf 32437673631771)) (node (lf 4094009373) (lf 7896107279136445759534) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 1157562555134066738) (lf 14564368585) (lf 14564368585)) (node (lf 139105067049149) (lf 747687707626733582) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 22541129293829) (lf 3309861) (lf 97866601611286) (lf 22541129293829)) (node (lf 101716168335525) (lf 6641539521041959993372) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670170696942895236) (lf 9372026973210245202010) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1056849) (lf 9002650693891923230728) (lf 1056849) (lf 1056849))) (node (node (lf 7527046286980976582788) (lf 3244397) (lf 16510402586) (lf 7527046286980976582788)) (node (lf 16174686383) (lf 9150341752166807830558) (lf 16174686383) (lf 16174686383)) (node (lf 130305886822541) (lf 1157562552583929868) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 1108015259832909832) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14295670941) (lf 6862900443329807499280) (lf 1062947379735265330) (lf 14295670941)) (node (lf 9076653869361651925158) (lf 7600878305864728363048) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308438262509879364) (lf 17248993306) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1144050661371592886) (lf 97865930522636) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 10478164982626875817996) (lf 9371702677753190219800) (lf 135253219377220) (lf 10478164982626875817996)) (node (lf 4228341807) (lf 9150485879449511854132) (lf 4228341807) (lf 4228341807)) (node (lf 67626072629275) (lf 2105542) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105599) (lf 135251071451150) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110512261177481) (lf 3391797) (lf 115458787917846) (lf 110512261177481)) (node (lf 15772115119) (lf 8043537106642709839900) (lf 15772115119) (lf 15772115119)) (node (lf 972891882211819716) (lf 1157502079175065608) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 9445732885817342951584) (lf 882780298318921736) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113809185431691) (lf 3187075) (lf 135256305729562) (lf 113809185431691)) (node (lf 133603213631667) (lf 8043591150937750011934) (lf 133603213631667) (lf 133603213631667)) (node (lf 113813078204559) (lf 1062938032275816462) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011597390000) (lf 78074720927756) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 47830836371463) (lf 9371864802941729341456) (lf 945866983562952778) (lf 47830836371463)) (node (lf 12416639129) (lf 9371846801737359360040) (lf 12416639129) (lf 12416639129)) (node (lf 48934106587159) (lf 135250937389092) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827243499579) (lf 111060070252556) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 52228882882575) (lf 9297942723055982067736) (lf 13557612618) (lf 52228882882575)) (node (lf 12819226783) (lf 7896107285733515526202) (lf 12819226783) (lf 12819226783)) (node (lf 6241869909) (lf 14093918290) (lf 6241869909) (lf 6241869909)) (node (lf 3416479) (lf 13288718350) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597587) (lf 3457297) (lf 9224470993237368012814) (lf 1597587)) (node (lf 29140078370853) (lf 7527172385566955733016) (lf 9224434997425697816650) (lf 29140078370853)) (node (lf 1548449) (lf 9150539933640156676168) (lf 1548449) (lf 1548449)) (node (lf 1826911) (lf 1126034058066739316) (lf 1826911) (lf 1826911))) (node (node (lf 1155085) (lf 3195211) (lf 135250936365082) (lf 1155085)) (node (lf 15906218125) (lf 9150422815860589019164) (lf 15906218125) (lf 15906218125)) (node (lf 8634004080183119200394) (lf 135250735857672) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 598057) (lf 11141185544) (lf 598057) (lf 598057))) (node (node (lf 82209907429036952849055752) (lf 878294296514854936) (lf 1107993271479074852) (lf 82209907429036952849055752)) (node (lf 134702859460787) (lf 9150485867354883948574) (lf 134702859460787) (lf 134702859460787)) (node (lf 14027432137) (lf 1157559254720086038) (lf 14027432137) (lf 14027432137)) (node (lf 1675407238955171892) (lf 1062926485121351692) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 963870386419859607) (lf 6420178589958019465240) (lf 7453367409167124955186) (lf 963870386419859607)) (node (lf 138001528610995) (lf 9298140892434703007788) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973401685) (lf 1157532868319674418) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 1107967981234864142) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1351813) (lf 3326235) (lf 9002749780780306956310) (lf 1351813)) (node (lf 1026919682362613892) (lf 9298086838244058185752) (lf 9224471044914414518380) (lf 1026919682362613892)) (node (lf 11953868503918762827780) (lf 9372062994310682837068) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 14967038111) (lf 9224002615577585745928) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479093899) (lf 3424597) (lf 1125997771565187098) (lf 112710479093899)) (node (lf 855780697969049742) (lf 9372080982320913285148) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912724082885) (lf 1157532865769537548) (lf 114912724082885) (lf 114912724082885)) (node (lf 1639378441600868428) (lf 13288669192) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 14161436819) (lf 1144052856904466556) (lf 129753378816036) (lf 14161436819)) (node (lf 135802102669491) (lf 9297933724652820332584) (lf 135802102669491) (lf 135802102669491)) (node (lf 8043744303020015894674) (lf 115459526115354) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298276040562678857908) (lf 108862792368140) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 50031738724379) (lf 6641584554839210524696) (lf 115460666966066) (lf 50031738724379)) (node (lf 12685107373) (lf 8043708253324154880046) (lf 12685107373) (lf 12685107373)) (node (lf 14564270233) (lf 1157554859760517188) (lf 14564270233) (lf 14564270233)) (node (lf 9445872510601273245884) (lf 7453223274187839537166) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 40133852274697) (lf 3391789) (lf 107762206408726) (lf 40133852274697)) (node (lf 97318121808009) (lf 7526983236581629083676) (lf 97318121808009) (lf 97318121808009)) (node (lf 963883583378350274) (lf 9298276037806919712880) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1827025) (lf 6567716504954852261896) (lf 1827025) (lf 1827025))) (node (node (lf 17043571204103) (lf 3457393) (lf 13556596762) (lf 17043571204103)) (node (lf 11879653521) (lf 7527046288075924013086) (lf 11879653521) (lf 11879653521)) (node (lf 8707800064226900869260) (lf 141296773840910) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368016167116) (lf 137448081276936) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 954862087519273106) (lf 8043492064049366286352) (lf 945863685028069444) (lf 954862087519273106)) (node (lf 9076653868811560468630) (lf 7379535391378320605224) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330785989) (lf 141298385584164) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121131065) (lf 7748515293456293724172) (lf 8121131065) (lf 8121131065))) (node (node (lf 12684861581) (lf 7600833261072361553944) (lf 111063828348996) (lf 12684861581)) (node (lf 4228309023) (lf 9298140896832749518900) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139083) (lf 1062960573539254346) (lf 138003542139083) (lf 138003542139083)) (node (lf 3162371) (lf 7748434229762512535566) (lf 3162371) (lf 3162371)))) (node (node (node (lf 900812294115631236) (lf 3522871) (lf 129752439291926) (lf 900812294115631236)) (node (lf 128654538801290) (lf 9297933718055750565916) (lf 128654538801290) (lf 128654538801290)) (node (lf 972891882211819656) (lf 141296371187720) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1990891) (lf 9127018504) (lf 1990891) (lf 1990891))) (node (node (lf 113811198828687) (lf 3309947) (lf 909818395200405540) (lf 113811198828687)) (node (lf 1089971177462849682) (lf 8043600158137004769310) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8191291231262545068174) (lf 1157559254183215118) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662515) (lf 747680010911006732) (lf 16443662515) (lf 16443662515))) (node (node (lf 10256777031044749778950) (lf 9371927853336512643088) (lf 135253487566922) (lf 10256777031044749778950)) (node (lf 16711622837) (lf 7896161319033439420456) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415315) (lf 107763280912452) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204713140459) (lf 8707809035685718540300) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 105014031999119) (lf 7600869289869380583448) (lf 14094483538) (lf 105014031999119)) (node (lf 516157) (lf 8043699252721969889338) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 135254024396882) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 8707773007988211138574) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 2483101701) (lf 3227927) (lf 108861717692438) (lf 2483101701)) (node (lf 1315079681179164676) (lf 8043681219631762702360) (lf 1108019662308671562) (lf 1315079681179164676)) (node (lf 2105529) (lf 9298239987019668127816) (lf 2105529) (lf 2105529)) (node (lf 6376087583) (lf 630578716367486984) (lf 6376087583) (lf 6376087583))) (node (node (lf 42333143965709) (lf 3342667) (lf 111061815083034) (lf 42333143965709)) (node (lf 130304812884133) (lf 9371846795140289593372) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388921925) (lf 639588121557712908) (lf 44535388921925) (lf 44535388921925)) (node (lf 8120770601) (lf 891810591881445384) (lf 8120770601) (lf 8120770601))) (node (node (lf 114908697043081) (lf 963877532842246168) (lf 13288898596) (lf 114908697043081)) (node (lf 12416622757) (lf 9371864810638310735902) (lf 12416622757) (lf 12416622757)) (node (lf 14027399313) (lf 1157562553255018518) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028053) (lf 747687707492515852) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 84628054252200188107210760) (lf 7379409281792660979736) (lf 9224254840246463135794) (lf 84628054252200188107210760)) (node (lf 1548349) (lf 9298276000423524368428) (lf 1548349) (lf 1548349)) (node (lf 5973385241) (lf 1157554858552557618) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672658288700) (lf 108861180821518) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1543577607) (lf 3473693) (lf 945847191279910934) (lf 1543577607)) (node (lf 11678318759) (lf 9150548914451132366872) (lf 11678318759) (lf 11678318759)) (node (lf 117111747322053) (lf 9150666041026793046100) (lf 117111747322053) (lf 117111747322053)) (node (lf 778333) (lf 747675612595994632) (lf 778333) (lf 778333))) (node (node (lf 112711552868493) (lf 3318163) (lf 13153894426) (lf 112711552868493)) (node (lf 3288703017) (lf 6715371534432717832222) (lf 3288703017) (lf 3288703017)) (node (lf 130305886871749) (lf 1157540562351046668) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 8707773004689676255240) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12147990675) (lf 7526956208386795044880) (lf 16510124068) (lf 12147990675)) (node (lf 105015642841239) (lf 7895990182247599030312) (lf 105015642841239) (lf 105015642841239)) (node (lf 1744981) (lf 141303082745882) (lf 1744981) (lf 1744981)) (node (lf 140204444672183) (lf 11141218316) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10404224882845128286218) (lf 7527028270378879615000) (lf 129754318340146) (lf 10404224882845128286218)) (node (lf 12685058205) (lf 9372026949020989390894) (lf 12685058205) (lf 12685058205)) (node (lf 51133398278171) (lf 141303754555460) (lf 51133398278171) (lf 51133398278171)) (node (lf 1720445434923302974) (lf 9002749776382260445198) (lf 1720445434923302974) (lf 1720445434923302974)))) (node (node (node (lf 79791760605869319544422404) (lf 3522861) (lf 1062958373777801238) (lf 79791760605869319544422404)) (node (lf 828759099802173576) (lf 8043492070646436053020) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1646665) (lf 88520082333708) (lf 1646665) (lf 1646665)) (node (lf 1810641) (lf 8707538817509052563464) (lf 1810641) (lf 1810641))) (node (node (lf 43433863553039) (lf 3277173) (lf 1098993765584617498) (lf 43433863553039)) (node (lf 1378133375436881971) (lf 6862972508620426952734) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1695823) (lf 801729253887852558) (lf 1695823) (lf 1695823)) (node (lf 9298226494919463764140) (lf 6051171644292049518604) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 7379472327789397770256) (lf 135253084913732) (lf 1237015)) (node (lf 8120639543) (lf 9371783751342576058408) (lf 8120639543) (lf 8120639543)) (node (lf 16443416787) (lf 909817295487451172) (lf 16443416787) (lf 16443416787)) (node (lf 1153058410315284664) (lf 909835985775837196) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1302559) (lf 6862972505321892069400) (lf 115461874925636) (lf 1302559)) (node (lf 8523341855) (lf 8043618185729653817398) (lf 8523341855) (lf 8523341855)) (node (lf 138003407855819) (lf 1098989370558283850) (lf 138003407855819) (lf 138003407855819)) (node (lf 3227907) (lf 9224173755661961019406) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006739467) (lf 3408193) (lf 16510009366) (lf 1006739467)) (node (lf 59926403915789) (lf 8043564128240474112028) (lf 59926403915789) (lf 59926403915789)) (node (lf 1486237360290627659) (lf 801729253485199368) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16443613413) (lf 7231862342004387381256) (lf 16443613413) (lf 16443613413))) (node (node (lf 927837191354318991) (lf 3416479) (lf 1098969579550310436) (lf 927837191354318991)) (node (lf 31339638579237) (lf 7822257243650597011486) (lf 31339638579237) (lf 31339638579237)) (node (lf 999912930287337614) (lf 88520752578582) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315731) (lf 7748308127873434304524) (lf 16846315731) (lf 16846315731))) (node (node (lf 100615582834835) (lf 5829873772398985314328) (lf 1098993768940339282) (lf 100615582834835)) (node (lf 1531963) (lf 9371927866530652176424) (lf 1531963) (lf 1531963)) (node (lf 135804653068499) (lf 115459862306898) (lf 135804653068499) (lf 135804653068499)) (node (lf 139105067032763) (lf 129751768203276) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 999903581619609742) (lf 7527091320773662916632) (lf 1099008064738984044) (lf 999903581619609742)) (node (lf 499761) (lf 8855419042361449857082) (lf 499761) (lf 499761)) (node (lf 6241755165) (lf 17248911468) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 8707809036785230168078) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90117) (lf 3211535) (lf 9003074035555431710734) (lf 90117)) (node (lf 270361) (lf 9150404799263056248856) (lf 137455463874682) (lf 270361)) (node (lf 1564861) (lf 9372026955618059157562) (lf 1564861) (lf 1564861)) (node (lf 14832853149) (lf 17248977012) (lf 14832853149) (lf 14832853149))) (node (node (lf 5033385995) (lf 3547567) (lf 882795691481792538) (lf 5033385995)) (node (lf 11879686285) (lf 7896026204447548293148) (lf 11879686285) (lf 11879686285)) (node (lf 120410416455883) (lf 945844441561317384) (lf 120410416455883) (lf 120410416455883)) (node (lf 15369543845) (lf 90169080578056) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361898509) (lf 3359103) (lf 8707664933691781955620) (lf 44531361898509)) (node (lf 11363464596172608782372) (lf 9297996769550045495326) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5436448785) (lf 1157522970835828758) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867093) (lf 738667307118837772) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 100615985488019) (lf 7379400274593406222360) (lf 1126029660355772524) (lf 100615985488019)) (node (lf 67623924949019) (lf 8043618180232095678508) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804653068487) (lf 2105510) (lf 135804653068487) (lf 135804653068487)) (node (lf 138004481663163) (lf 1108019658147921932) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 9463472261) (lf 3473689) (lf 747687708163604502) (lf 9463472261)) (node (lf 99517145063557) (lf 7600977376260437671960) (lf 134154512400466) (lf 99517145063557)) (node (lf 1614019) (lf 9371900864724097204300) (lf 1614019) (lf 1614019)) (node (lf 8523603999) (lf 891789701160206344) (lf 8523603999) (lf 8523603999))) (node (node (lf 81000833945388945089052676) (lf 3162451) (lf 16510140442) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 8043744272225569259548) (lf 11879702695) (lf 11879702695)) (node (lf 59928551710733) (lf 141296639623180) (lf 59928551710733) (lf 59928551710733)) (node (lf 2056427) (lf 7453367386077380771848) (lf 2056427) (lf 2056427))) (node (node (lf 7674638256168252850312) (lf 878304192522305566) (lf 111061680865316) (lf 7674638256168252850312)) (node (lf 9002857885867424759972) (lf 9150566932148176764958) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 185823237144659) (lf 97867339808794) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104664461525) (lf 7748371178268217606156) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12416393353) (lf 8043492068447412797464) (lf 1098987172675878962) (lf 12416393353)) (node (lf 4094074925) (lf 7527172397661583638574) (lf 4094074925) (lf 4094074925)) (node (lf 14564384969) (lf 1157559256599134258) (lf 14564384969) (lf 14564384969)) (node (lf 139105067245757) (lf 1098956382188814350) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 40133315338247) (lf 3195173) (lf 1125991176375058454) (lf 40133315338247)) (node (lf 2751766537) (lf 6198817663272125448220) (lf 2751766537) (lf 2751766537)) (node (lf 8412670172896167502018) (lf 9372081014206750490710) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 729169) (lf 7748272096877392019464) (lf 729169) (lf 729169))) (node (node (lf 7527046280383705464964) (lf 3514795) (lf 129755660517402) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 7822176178857304195102) (lf 11879702701) (lf 11879702701)) (node (lf 114912724033677) (lf 1157559254048997388) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091597) (lf 115457848393736) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12147957893) (lf 8043483056850111528976) (lf 108863597887538) (lf 12147957893)) (node (lf 135802505322663) (lf 8855247895680004816936) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327135158341) (lf 134149076582426) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144050661371822294) (lf 7453286323483111211020) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 33537051025421) (lf 8855193843688383250456) (lf 1062958376864809028) (lf 33537051025421)) (node (lf 9298010295745849426076) (lf 7822320306140008218676) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 67626072694859) (lf 1622049) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056893) (lf 1062940781054885902) (lf 1056893) (lf 1056893)))) (node (node (node (lf 110512261111941) (lf 3277107) (lf 9002920917566147346454) (lf 110512261111941)) (node (lf 15772115117) (lf 6862945485923151052828) (lf 15772115117) (lf 15772115117)) (node (lf 114912455614601) (lf 141303619682337) (lf 114912455614601) (lf 114912455614601)) (node (lf 1777825) (lf 738665108095582216) (lf 1777825) (lf 1777825))) (node (node (lf 81605370723237347941498886) (lf 3449251) (lf 16375513114) (lf 81605370723237347941498886)) (node (lf 133602945179827) (lf 7379508364282998194206) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912858300559) (lf 909815644944941070) (lf 114912858300559) (lf 114912858300559)) (node (lf 140753663525072) (lf 7453124193896525578252) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 47830433718279) (lf 7896026197850478526480) (lf 1622182) (lf 47830433718279)) (node (lf 8120639513) (lf 8043681228427855724584) (lf 8120639513) (lf 8120639513)) (node (lf 16443416773) (lf 17248321572) (lf 16443416773) (lf 16443416773)) (node (lf 69827377979483) (lf 135253218918412) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 52228882915343) (lf 7895990173451506008088) (lf 137452107808836) (lf 52228882915343)) (node (lf 12819292335) (lf 9372026953419035902006) (lf 12819292335) (lf 12819292335)) (node (lf 1126020867820241098) (lf 1062964969438281810) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3318163) (lf 909835985910054926) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3375377) (lf 16509943822) (lf 1597573)) (node (lf 1319065) (lf 7600896311467144855576) (lf 129755928952906) (lf 1319065)) (node (lf 2105535) (lf 8855355999663247949896) (lf 2105535) (lf 2105535)) (node (lf 16980353229) (lf 17249026170) (lf 16980353229) (lf 16980353229))) (node (node (lf 1171595) (lf 3293509) (lf 1062939679260966938) (lf 1171595)) (node (lf 15906218149) (lf 7822257242551085383708) (lf 15906218149) (lf 15906218149)) (node (lf 120410416439435) (lf 17248092168) (lf 120410416439435) (lf 120410416439435)) (node (lf 925737) (lf 882796795557085192) (lf 925737) (lf 925737))) (node (node (lf 44533509398537) (lf 3506559) (lf 7453367401470543560740) (lf 44533509398537)) (node (lf 134702591025331) (lf 7822320294045380313118) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027448521) (lf 10805755926) (lf 14027448521) (lf 14027448521)) (node (lf 1675407239156768852) (lf 108861046603788) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 819742003801809042) (lf 8043483061248158040088) (lf 135256306139252) (lf 819742003801809042)) (node (lf 138001394393267) (lf 9150503889449974857772) (lf 138001394393267) (lf 138001394393267)) (node (lf 8191327264458147414166) (lf 17248993446) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372081034554964132026) (lf 6567716508253387145230) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1155205) (lf 3244315) (lf 7748371183765775745046) (lf 1155205)) (node (lf 125905692565637) (lf 7896134288639582126104) (lf 1126035160866701394) (lf 125905692565637)) (node (lf 1613893) (lf 9298239989218691383372) (lf 1613893) (lf 1613893)) (node (lf 14967070879) (lf 76974940848136) (lf 14967070879) (lf 14967070879))) (node (node (lf 95117487743115) (lf 3293523) (lf 11945787418) (lf 95117487743115)) (node (lf 11745419407) (lf 9371927859933582409756) (lf 11745419407) (lf 11745419407)) (node (lf 100344237589254090412032012) (lf 801729253753634828) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930605) (lf 909835985507401736) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1728659) (lf 981891933633462330) (lf 115459727441956) (lf 1728659)) (node (lf 11437260579666835947542) (lf 9372080983420424912926) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 133605361377491) (lf 13288874010) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040563618513076) (lf 9224110704167666089996) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 50029859676187) (lf 9371657641756916432920) (lf 9002920932959310135346) (lf 50029859676187)) (node (lf 8389107757) (lf 8043681231726390607918) (lf 8389107757) (lf 8389107757)) (node (lf 16711885013) (lf 108864805806148) (lf 16711885013) (lf 16711885013)) (node (lf 9445872513900345131196) (lf 6567779558648170446862) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 40133315338245) (lf 3326245) (lf 9002812831175090257942) (lf 40133315338245)) (node (lf 92919941079177) (lf 6715326497336932417564) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172895966150788) (lf 9298276025712291807322) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106390194915959185433296928) (lf 675614712641273864) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 1171471) (lf 3309933) (lf 137452242026522) (lf 1171471)) (node (lf 11879686313) (lf 6641602572536254922782) (lf 11879686313) (lf 11879686313)) (node (lf 130306960629901) (lf 725162012908371982) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590573) (lf 9224434961141814099976) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295670917) (lf 7379409277394614468624) (lf 11946737714) (lf 14295670917)) (node (lf 9076653869361651925142) (lf 7822239234749645635624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308438262711230532) (lf 137449758998554) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1144050111280234678) (lf 9002812825677532119052) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10478164998020239958042) (lf 6420241640352802766872) (lf 1126008771648110660) (lf 10478164998020239958042)) (node (lf 4228341791) (lf 9298059832039456702516) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357895706) (lf 16510402721) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105597) (lf 1125991175838187534) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110512261243017) (lf 3424565) (lf 9002956946363166375958) (lf 110512261243017)) (node (lf 15772115083) (lf 9371702679952213475356) (lf 15772115083) (lf 15772115083)) (node (lf 7969930299079227113608) (lf 725157614459142152) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925349) (lf 108860778168328) (lf 1925349) (lf 1925349))) (node (node (lf 113811198713999) (lf 3219847) (lf 1126034055449444378) (lf 113811198713999)) (node (lf 133603213598867) (lf 8855247890182446678046) (lf 133603213598867) (lf 133603213598867)) (node (lf 122609439694991) (lf 10805690382) (lf 122609439694991) (lf 122609439694991)) (node (lf 16577896691) (lf 9002650696090946486284) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447049751) (lf 8043708236831480463376) (lf 1062960573874798666) (lf 47832447049751)) (node (lf 16711622839) (lf 9371864816135868874792) (lf 16711622839) (lf 16711622839)) (node (lf 52232641470487) (lf 141303754293284) (lf 52232641470487) (lf 52232641470487)) (node (lf 1702429936701104218) (lf 9002920912068589207564) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 52231030431759) (lf 9371729699350954491928) (lf 1098989373041311818) (lf 52231030431759)) (node (lf 17114325167) (lf 8043681238323460374586) (lf 17114325167) (lf 17114325167)) (node (lf 6241869901) (lf 17248698450) (lf 6241869901) (lf 6241869901)) (node (lf 3449251) (lf 1098987170259959822) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 106662426919044) (lf 3490065) (lf 1126035156303298574) (lf 106662426919044)) (node (lf 24741763391493) (lf 7600959361861928157208) (lf 134153975529546) (lf 24741763391493)) (node (lf 2105533) (lf 9150548940839411433544) (lf 2105533) (lf 2105533)) (node (lf 6376087639) (lf 1157562559563251828) (lf 6376087639) (lf 6376087639))) (node (node (lf 15944059559941) (lf 3244363) (lf 1125990074983677978) (lf 15944059559941)) (node (lf 97318390243469) (lf 9297996768450533867548) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058123378647646346) (lf 141303754063880) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121098313) (lf 1098969577671262216) (lf 8121098313) (lf 8121098313))) (node (node (lf 79724190736521) (lf 878297595049787416) (lf 9224254832549881741348) (lf 79724190736521)) (node (lf 12148170917) (lf 9298059819944828796958) (lf 12148170917) (lf 12148170917)) (node (lf 16174948557) (lf 135249997602838) (lf 16174948557) (lf 16174948557)) (node (lf 136905641320629) (lf 9395453964) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 963870386419851410) (lf 6641539518842936737816) (lf 7748515314347014651954) (lf 963870386419851410)) (node (lf 16845889723) (lf 9371927868729675431980) (lf 16845889723) (lf 16845889723)) (node (lf 8120901719) (lf 108863597846578) (lf 8120901719) (lf 8120901719)) (node (lf 68727732084845) (lf 738668406630465550) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1613957) (lf 3375389) (lf 1107975678353244182) (lf 1613957)) (node (lf 1026919682631049348) (lf 9371873814539030609944) (lf 16510779508) (lf 1026919682631049348)) (node (lf 1459208065542299652) (lf 9372081008709192351820) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 17114587343) (lf 5534662808028219293704) (lf 17114587343) (lf 17114587343))) (node (node (lf 112711552835723) (lf 3539285) (lf 108864805044250) (lf 112711552835723)) (node (lf 3288719405) (lf 6346436652957855711262) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323595) (lf 108862456823820) (lf 130306155323595) (lf 130306155323595)) (node (lf 1639378441600868396) (lf 1098987169857306632) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 10537345171) (lf 5829855753602429288464) (lf 1108015261711958052) (lf 10537345171)) (node (lf 101717107859607) (lf 6715398561528040243240) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929188018558074372242) (lf 115457378631706) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204444672243) (lf 909818393589792780) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 32437673615371) (lf 6715371531134182948888) (lf 9002956961756329164850) (lf 32437673615371)) (node (lf 12685107357) (lf 9150566940944269787182) (lf 12685107357) (lf 12685107357)) (node (lf 16711884953) (lf 13154656324) (lf 16711884953) (lf 16711884953)) (node (lf 1720445434923532350) (lf 7748371179367729233934) (lf 1720445434923532350) (lf 1720445434923532350)))) (node (node (node (lf 40134926016521) (lf 3440941) (lf 1107993270539550742) (lf 40134926016521)) (node (lf 101716168319113) (lf 7600770212876601507868) (lf 101716168319113) (lf 101716168319113)) (node (lf 113263121064130) (lf 9372063014101892137072) (lf 113263121064130) (lf 113263121064130)) (node (lf 2105567) (lf 7231799291609604079624) (lf 2105567) (lf 2105567))) (node (node (lf 25839664226311) (lf 3482023) (lf 1098989367538040858) (lf 25839664226311)) (node (lf 16174686377) (lf 8043555122140730982430) (lf 16174686377) (lf 16174686377)) (node (lf 8707854109071898132620) (lf 738678859104550926) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368016167084) (lf 1126035155900645384) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 954862087250788484) (lf 6715371526736136437776) (lf 1062957275339915332) (lf 954862087250788484)) (node (lf 1515577) (lf 7600896320263237877800) (lf 1515577) (lf 1515577)) (node (lf 14832804051) (lf 1157522971775352868) (lf 14832804051) (lf 14832804051)) (node (lf 66528305946681) (lf 107761535320076) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14832345229) (lf 7895981166252251250712) (lf 9002920942854914785348) (lf 14832345229)) (node (lf 8523341879) (lf 9372026952319524274228) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066955) (lf 13557309514) (lf 122610245066955) (lf 122610245066955)) (node (lf 3187075) (lf 97866064740366) (lf 3187075) (lf 3187075)))) (node (node (node (lf 900812294652502148) (lf 3359035) (lf 9003074039953478221846) (lf 900812294652502148)) (node (lf 128655344107658) (lf 9371720694350722990108) (lf 128655344107658) (lf 128655344107658)) (node (lf 972891882211803272) (lf 738678858701897736) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1925315) (lf 1098953083653931016) (lf 1925315) (lf 1925315))) (node (node (lf 783713206245908618) (lf 3342715) (lf 945847192219435044) (lf 783713206245908618)) (node (lf 1089973376486105234) (lf 7379535385880762466334) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 936862535504150670) (lf 135250735906830) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16846348531) (lf 7231799293808627335180) (lf 16846348531) (lf 16846348531))) (node (node (lf 10256777044238889312262) (lf 9372026932528314974224) (lf 1126010968658100298) (lf 10256777044238889312262)) (node (lf 12416524441) (lf 8043744278822639026216) (lf 12416524441) (lf 12416524441)) (node (lf 135804250415303) (lf 13288915105) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204713140443) (lf 115458116829196) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 855771900802154638) (lf 7896017195049270280216) (lf 135254024699986) (lf 855771900802154638)) (node (lf 516153) (lf 8043708259921224646714) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 141303754670162) (lf 8389369941) (lf 8389369941)) (node (lf 3383707) (lf 111060204470286) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 4630585349) (lf 3277079) (lf 909809593067192342) (lf 4630585349)) (node (lf 1315079681447600132) (lf 8855337958876459368472) (lf 9224471026222716846154) (lf 1315079681447600132)) (node (lf 1450145) (lf 9372026963314640552008) (lf 1450145) (lf 1450145)) (node (lf 8523604055) (lf 6051162634893771505672) (lf 8523604055) (lf 8523604055))) (node (node (lf 42334217707533) (lf 3391821) (lf 115459861659674) (lf 42334217707533)) (node (lf 130303739076749) (lf 8043699236229295472668) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162635) (lf 725162012774154252) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846266603) (lf 7748434226463977652232) (lf 16846266603) (lf 16846266603))) (node (node (lf 114910844559497) (lf 878288799225069596) (lf 1098987171736354852) (lf 114910844559497)) (node (lf 16443187381) (lf 8043708244528061857822) (lf 16443187381) (lf 16443187381)) (node (lf 8855378520966094717072) (lf 90170758299674) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104933028021) (lf 6567779557548658819084) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10330573028833030774792) (lf 7526983234382605828120) (lf 909835988325974066) (lf 10330573028833030774792)) (node (lf 4094124085) (lf 9372062976718496792620) (lf 4094124085) (lf 4094124085)) (node (lf 8120901705) (lf 11946696754) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672121417788) (lf 909805195020681230) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1543626759) (lf 3490077) (lf 1062940781591756822) (lf 1543626759)) (node (lf 12215189671) (lf 9371909843336049639448) (lf 12215189671) (lf 12215189671)) (node (lf 125907840344261) (lf 9372026969911710318676) (lf 125907840344261) (lf 125907840344261)) (node (lf 778329) (lf 6567680476157833232392) (lf 778329) (lf 778329))) (node (node (lf 112711552835717) (lf 3375457) (lf 135253084110874) (lf 112711552835717)) (node (lf 3288702993) (lf 6862945487022662680606) (lf 3288702993) (lf 3288702993)) (node (lf 112713566560397) (lf 1157554856002420748) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873069) (lf 111059801817096) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14295474323) (lf 7895891089861657165840) (lf 137449960325156) (lf 14295474323)) (node (lf 100617327796375) (lf 6715425583125804515368) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972369477) (lf 1318938) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775308983) (lf 1098969577939697676) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10404368998033204142090) (lf 7600815246673852039192) (lf 134152364916786) (lf 10404368998033204142090)) (node (lf 16980091061) (lf 9372080992216517935150) (lf 16980091061) (lf 16980091061)) (node (lf 67626206978075) (lf 1126007669787672644) (lf 67626206978075) (lf 67626206978075)) (node (lf 1153061709118423230) (lf 1107975677816373262) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 92918464454789) (lf 3359023) (lf 13288783894) (lf 92918464454789)) (node (lf 828759099802157192) (lf 8855148809891132719132) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 4899512329) (lf 10805583898) (lf 4899512329) (lf 4899512329)) (node (lf 2105565) (lf 82472499068936) (lf 2105565) (lf 2105565))) (node (node (lf 43432789794823) (lf 3309941) (lf 135254023749658) (lf 43432789794823)) (node (lf 168228903354419) (lf 7379481342685233922078) (lf 168228903354419) (lf 168228903354419)) (node (lf 44535523139599) (lf 1157522970298957838) (lf 44535523139599) (lf 44535523139599)) (node (lf 9298240007367613317292) (lf 747675612864430092) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 17044108140551) (lf 7527046280379342618640) (lf 1126007670123216964) (lf 17044108140551)) (node (lf 3825639449) (lf 7527172394363048755240) (lf 3825639449) (lf 3825639449)) (node (lf 14564368581) (lf 945846092506480676) (lf 14564368581) (lf 14564368581)) (node (lf 9445854497302812229816) (lf 945864782794866700) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 17044242358287) (lf 7379481339386699038744) (lf 9224317900536851087428) (lf 17044242358287)) (node (lf 12819325111) (lf 7822320307239519846454) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675210) (lf 1157559258209747018) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3252619) (lf 891820487888896014) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1812045835) (lf 3440961) (lf 137449020801046) (lf 1812045835)) (node (lf 11068316686594672459788) (lf 6862999529118679597084) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12175256455500821782538) (lf 882794046778015752) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 15906676933) (lf 891802895299936264) (lf 15906676933) (lf 15906676933))) (node (node (lf 927837191354310794) (lf 3441021) (lf 135251071631396) (lf 927837191354310794)) (node (lf 64325255864371) (lf 7896044219945569435678) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436465229) (lf 738678859641421846) (lf 5436465229) (lf 5436465229)) (node (lf 16846315699) (lf 8707538819708075819020) (lf 16846315699) (lf 16846315699))) (node (node (lf 118207768879251) (lf 6198808653873847435288) (lf 1126015366704611410) (lf 118207768879251)) (node (lf 33539064487963) (lf 9298239969427482083368) (lf 33539064487963) (lf 33539064487963)) (node (lf 122609976631447) (lf 141301338390610) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204578791643) (lf 9003074034455920082956) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 8191210140627843072142) (lf 7600878297068635340824) (lf 16376184948) (lf 8191210140627843072142)) (node (lf 1056829) (lf 9150566947541339553850) (lf 1056829) (lf 1056829)) (node (lf 8389369885) (lf 1157559260491448428) (lf 8389369885) (lf 8389369885)) (node (lf 3178765) (lf 115458251046926) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 141837671120900) (lf 3244303) (lf 1108015260235563022) (lf 141837671120900)) (node (lf 270353) (lf 9297978751853001097240) (lf 8707809069770579001418) (lf 270353)) (node (lf 1564857) (lf 9298276008120105762874) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 2015393) (lf 14832804045) (lf 14832804045))) (node (node (lf 9597722763) (lf 3178821) (lf 108862657298458) (lf 9597722763)) (node (lf 15906250925) (lf 8043600157037493141532) (lf 15906250925) (lf 15906250925)) (node (lf 113813212455051) (lf 1062938031873163272) (lf 113813212455051) (lf 113813212455051)) (node (lf 1099008066820014244) (lf 9002749773083725561864) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 26939175854089) (lf 3383707) (lf 97867541135396) (lf 26939175854089)) (node (lf 11363716799950966136882) (lf 9371783745845017919518) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436416017) (lf 882794047717539862) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867061) (lf 91268860559372) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118208171532435) (lf 7526974227183351070744) (lf 16375922804) (lf 118208171532435)) (node (lf 11585104751533025091634) (lf 9371783753541599313964) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 122609976533143) (lf 134151559979124) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372081034555501134042) (lf 9224470992137856385036) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 1122437) (lf 3490073) (lf 6567779563046216957974) (lf 1122437)) (node (lf 125906229469349) (lf 8043699234030272217112) (lf 16510500946) (lf 125906229469349)) (node (lf 1630403) (lf 8855419052257054507084) (lf 1630403) (lf 1630403)) (node (lf 14967070935) (lf 7453115184498247565320) (lf 14967070935) (lf 14967070935))) (node (node (lf 81000834017446539126980612) (lf 3195219) (lf 137450094542874) (lf 81000834017446539126980612)) (node (lf 11879702671) (lf 8855419025868775440412) (lf 11879702671) (lf 11879702671)) (node (lf 44535388872717) (lf 738678858970333196) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925323) (lf 107761266884616) (lf 1925323) (lf 1925323))) (node (node (lf 7674638256168252833928) (lf 900827138461597726) (lf 9002920925262728740900) (lf 7674638256168252833928)) (node (lf 1499191) (lf 9298140884738121613342) (lf 1499191) (lf 1499191)) (node (lf 185823505580115) (lf 141299189956634) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104664461493) (lf 90169349013516) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14563877001) (lf 8855148807692109463576) (lf 135253219229746) (lf 14563877001)) (node (lf 4094074909) (lf 7600959373956556062766) (lf 4094074909) (lf 4094074909)) (node (lf 16711885015) (lf 141303754407986) (lf 16711885015) (lf 16711885015)) (node (lf 139105067180253) (lf 135249459888142) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 22541666164743) (lf 3227941) (lf 7453286328980669349910) (lf 22541666164743)) (node (lf 10920724719606218129416) (lf 6346391615862070296604) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 7822338331541218279556) (lf 9150666044325327929434) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1056857) (lf 8707502788712033533960) (lf 1056857) (lf 1056857))) (node (node (lf 7527046286980976582794) (lf 3539297) (lf 1622042) (lf 7527046286980976582794)) (node (lf 11879702697) (lf 7895963155152276619294) (lf 11879702697) (lf 11879702697)) (node (lf 130306155323533) (lf 135250735890444) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091565) (lf 129751499767816) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14295441541) (lf 6346391609265000529936) (lf 909824992404389938) (lf 14295441541)) (node (lf 135801968320663) (lf 9150395800859894513704) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544200349672429731908) (lf 141303619682330) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1144050661371822262) (lf 7748434228663000907788) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 51129237069837) (lf 9150341748868272947224) (lf 13289160772) (lf 51129237069837)) (node (lf 1564735) (lf 7896107282434980642868) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 1622177) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056889) (lf 11141234702) (lf 1056889) (lf 1056889)))) (node (node (node (lf 92919001391241) (lf 3309875) (lf 1107996569074483222) (lf 92919001391241)) (node (lf 15772000395) (lf 7379454319987958022172) (lf 15772000395) (lf 15772000395)) (node (lf 119310502125705) (lf 137449759055994) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105553) (lf 91268592123912) (lf 2105553) (lf 2105553))) (node (node (lf 81605370723245044522893318) (lf 3506553) (lf 2015258) (lf 81605370723245044522893318)) (node (lf 133603213615283) (lf 7600869293167915466782) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912858267791) (lf 945844441963970574) (lf 114912858267791) (lf 114912858267791)) (node (lf 140753663525040) (lf 7748272099076415275020) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 47832447000599) (lf 7379535378184181071888) (lf 134153707503732) (lf 47832447000599)) (node (lf 12416639157) (lf 9150485872852442087464) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834406084) (lf 1098968479837356068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827377979451) (lf 7748542315054057996300) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52231030431771) (lf 8043564126041450856472) (lf 945866985710436426) (lf 52231030431771)) (node (lf 12819292319) (lf 9372062982216054931510) (lf 12819292319) (lf 12819292319)) (node (lf 1126021967331868874) (lf 1157554860700041298) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326211) (lf 945864782929084430) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204363) (lf 3408145) (lf 137448483930126) (lf 1204363)) (node (lf 1319057) (lf 7896044216647034552344) (lf 9003074068540780544074) (lf 1319057)) (node (lf 1548473) (lf 9298077857433082495048) (lf 1548473) (lf 1548473)) (node (lf 14832738461) (lf 135256306098292) (lf 14832738461) (lf 14832738461))) (node (node (lf 13624270987) (lf 3342661) (lf 11006148634) (lf 13624270987)) (node (lf 12684992653) (lf 8043618171436002656284) (lf 12684992653) (lf 12684992653)) (node (lf 8634058124478226456770) (lf 1098966828892192776) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 991305) (lf 909818393321357320) (lf 991305) (lf 991305))) (node (node (lf 82209907429036952849072140) (lf 3539327) (lf 7748515306650433257508) (lf 82209907429036952849072140)) (node (lf 103915996995749) (lf 7896107270340352737310) (lf 103915996995749) (lf 103915996995749)) (node (lf 16174948559) (lf 17248206870) (lf 16174948559) (lf 16174948559)) (node (lf 1675407239156768820) (lf 909804095509053452) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 963857191877664914) (lf 6198817661073102192664) (lf 1126034058402283636) (lf 963857191877664914)) (node (lf 16845873339) (lf 9371864818334892130348) (lf 16845873339) (lf 16845873339)) (node (lf 9076798002144061571222) (lf 137450094862458) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9298289549712696230074) (lf 891795199121080334) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 11074117765) (lf 3277083) (lf 8707601875600417259542) (lf 11074117765)) (node (lf 810742502202318980) (lf 8043708241229526974488) (lf 134156257230956) (lf 810742502202318980)) (node (lf 46734412161093) (lf 9372026965513663807564) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038159) (lf 9002641686692668473352) (lf 14967038159) (lf 14967038159))) (node (node (lf 112709673787531) (lf 3342675) (lf 1098976173398310938) (lf 112709673787531)) (node (lf 12819226767) (lf 9372026939125384740892) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114947084) (lf 1157522970164740108) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 945864782526431240) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013723795) (lf 1144026468625399884) (lf 1108000968060583972) (lf 12013723795)) (node (lf 1396149973103861782) (lf 7379472340983537303592) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 120410953375891) (lf 111061479538714) (lf 120410953375891) (lf 120410953375891)) (node (lf 9298276040563618382004) (lf 801732002532704268) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 32437539397643) (lf 6346436649659320827928) (lf 9224281861844227407922) (lf 32437539397643)) (node (lf 8389107741) (lf 9150485876150976970798) (lf 8389107741) (lf 8389107741)) (node (lf 14564368537) (lf 141300533329988) (lf 14564368537) (lf 14564368537)) (node (lf 9445872513900345000124) (lf 7231862345302922264590) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 40133852209157) (lf 3457321) (lf 9224173760060007530518) (lf 40133852209157)) (node (lf 97318121824393) (lf 6862900449926877265948) (lf 97318121824393) (lf 97318121824393)) (node (lf 118211393167559) (lf 9372063002007264231514) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827037) (lf 6051207670890045292552) (lf 1827037) (lf 1827037))) (node (node (lf 17043571204107) (lf 3285391) (lf 945866977925742618) (lf 17043571204107)) (node (lf 11879686289) (lf 6862963501421172195358) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898132676) (lf 1157507577135939598) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307497500845) (lf 134149546344456) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 810733705035399300) (lf 7526983229984559317008) (lf 1098976176754294834) (lf 810733705035399300)) (node (lf 9076626847213796245654) (lf 8043600163634562908200) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307530437) (lf 141304022384666) (lf 119311307530437) (lf 119311307530437)) (node (lf 2039929) (lf 891820487754678284) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280076) (lf 7379472332187444281368) (lf 7748542345840383574084) (lf 85837127663781805736280076)) (node (lf 8523341883) (lf 8855355988668131672116) (lf 8523341883) (lf 8523341883)) (node (lf 121510733439179) (lf 17248993478) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105593) (lf 891810592284098574) (lf 2105593) (lf 2105593)))) (node (node (node (lf 756688309946753156) (lf 3359031) (lf 1108000967121059862) (lf 756688309946753156)) (node (lf 102266259734666) (lf 6862963500321660567580) (lf 102266259734666) (lf 102266259734666)) (node (lf 936859236700815496) (lf 725162012505718792) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1990885) (lf 909801896485797896) (lf 1990885) (lf 1990885))) (node (node (lf 113810124955787) (lf 3244411) (lf 882796797436133412) (lf 113810124955787)) (node (lf 837769598330101906) (lf 6863008537417445982238) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 122609439662223) (lf 17248141326) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846332147) (lf 1107963583054069772) (lf 16846332147) (lf 16846332147))) (node (node (lf 47832446984199) (lf 9150566924451595370512) (lf 13557350474) (lf 47832446984199)) (node (lf 12416622761) (lf 7822347321140702724136) (lf 12416622761) (lf 12416622761)) (node (lf 1540282755513507862) (lf 1157562554194542628) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 1702428837122097210) (lf 1107996568403394572) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 86441664369572614550798350) (lf 6715425574329711493144) (lf 135253487829066) (lf 86441664369572614550798350)) (node (lf 17114325151) (lf 9298059835337991585850) (lf 17114325151) (lf 17114325151)) (node (lf 8389369947) (lf 1098993766457311314) (lf 8389369947) (lf 8389369947)) (node (lf 3482023) (lf 135253218934798) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1089541) (lf 3522833) (lf 738672804676976662) (lf 1089541)) (node (lf 1315079681447624741) (lf 7822320290746845429784) (lf 16510435402) (lf 1315079681447624741)) (node (lf 1515697) (lf 9298140907827865796680) (lf 1515697) (lf 1515697)) (node (lf 6376087631) (lf 5239505895649074839560) (lf 6376087631) (lf 6376087631))) (node (node (lf 42332338626565) (lf 3260747) (lf 97867675353114) (lf 42332338626565)) (node (lf 130304007577765) (lf 9371783744745506291740) (lf 130304007577765) (lf 130304007577765)) (node (lf 8634058124478159274122) (lf 1157562552315494408) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121098281) (lf 135251071401992) (lf 8121098281) (lf 8121098281))) (node (node (lf 114908697059465) (lf 878301993096364056) (lf 909835987386449956) (lf 114908697059465)) (node (lf 134702322573477) (lf 8043699237328807100446) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027432081) (lf 141303754178582) (lf 14027432081) (lf 14027432081)) (node (lf 139104664576213) (lf 1098955282677186572) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1253401) (lf 6715326495137909162008) (lf 8707746006181656166450) (lf 1253401)) (node (lf 16845856947) (lf 9298239971626505338924) (lf 16845856947) (lf 16845856947)) (node (lf 5973401625) (lf 909824992068845618) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658419804) (lf 91268994777102) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13221798021) (lf 3391773) (lf 9224110709665224228886) (lf 13221798021)) (node (lf 100617059377319) (lf 7896161310237346398232) (lf 16779231354) (lf 100617059377319)) (node (lf 1459212463588810756) (lf 9372026966613175435342) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14966972575) (lf 639585915622244360) (lf 14966972575) (lf 14966972575))) (node (node (lf 95118293082253) (lf 3359063) (lf 909834881834975258) (lf 95118293082253)) (node (lf 3288719377) (lf 6420223629252828135454) (lf 3288719377) (lf 3288719377)) (node (lf 114912724082829) (lf 909815644810723340) (lf 114912724082829) (lf 114912724082829)) (node (lf 1639371844329504812) (lf 135253218885640) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 12147957907) (lf 6715299469142098378768) (lf 9224434976534976888868) (lf 12147957907)) (node (lf 135802102669479) (lf 7379481348182792060968) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929206032956583854226) (lf 141301337702426) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775538359) (lf 945847190608822284) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 50029859659787) (lf 6862945483724127797272) (lf 1108000969000108082) (lf 50029859659787)) (node (lf 16980091067) (lf 9298140893534214635566) (lf 16980091067) (lf 16980091067)) (node (lf 9150562459341049888920) (lf 17248583748) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 14093889002893577273406) (lf 8707601871202370748430) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 79790579942186610048679940) (lf 3457325) (lf 909835986446925846) (lf 79790579942186610048679940)) (node (lf 6789194545579406164104) (lf 7822131141761518780444) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 117661167575234) (lf 9372081028500401651824) (lf 117661167575234) (lf 117661167575234)) (node (lf 1826977) (lf 891795198718427144) (lf 1826977) (lf 1826977))) (node (node (lf 25840603766799) (lf 3506545) (lf 135253486813210) (lf 25840603766799)) (node (lf 1466419) (lf 9371720695450234617886) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 91270270795790) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8855504637150434525356) (lf 5534662810227242549260) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954862087519223940) (lf 7379454313390888255504) (lf 13154697284) (lf 954862087519223940)) (node (lf 3825655861) (lf 8043618178033072422952) (lf 3825655861) (lf 3825655861)) (node (lf 134704470319301) (lf 882795697723179044) (lf 134704470319301) (lf 134704470319301)) (node (lf 13872528070710125068344) (lf 1107993269868462092) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 14832607389) (lf 6641611576436974796824) (lf 1107996572161491012) (lf 14832607389)) (node (lf 4228243487) (lf 9372080995515052818484) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356819) (lf 13557047370) (lf 138003676356819) (lf 138003676356819)) (node (lf 3195139) (lf 9002812826777043746830) (lf 3195139) (lf 3195139)))) (node (node (node (lf 900812294652559497) (lf 3350935) (lf 1108015260772433942) (lf 900812294652559497)) (node (lf 128655344124042) (lf 6862972507520915324956) (lf 128655344124042) (lf 128655344124042)) (node (lf 1663051) (lf 91268592181256) (lf 1663051) (lf 1663051)) (node (lf 1990851) (lf 747687707224080392) (lf 1990851) (lf 1990851))) (node (node (lf 927828394321764490) (lf 3375485) (lf 1062940782531280932) (lf 927828394321764490)) (node (lf 1089973376620322962) (lf 7527109338470707314718) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 999913480378728590) (lf 141303754113038) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16577880275) (lf 891795198986862604) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256777044239291965446) (lf 9372062961325334003728) (lf 1062964971921309778) (lf 10256777044239291965446)) (node (lf 16711622825) (lf 9150548923247225389096) (lf 16711622825) (lf 16711622825)) (node (lf 119311441649815) (lf 111061815795786) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067229371) (lf 9002956940865608237068) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 999887088878010510) (lf 6863008534118911098904) (lf 1126015368852095058) (lf 999887088878010510)) (node (lf 516145) (lf 8043735281518988918842) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 1126015366369067090) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 9002920913168100835342) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 2483134469) (lf 3375385) (lf 10066542614) (lf 2483134469)) (node (lf 99517413531813) (lf 9150485864056349065240) (lf 1126035160329830474) (lf 99517413531813)) (node (lf 2105521) (lf 9298276015816687157320) (lf 2105521) (lf 2105521)) (node (lf 6376054815) (lf 747674513084350472) (lf 6376054815) (lf 6376054815))) (node (node (lf 42333143932933) (lf 3457357) (lf 129753513033754) (lf 42333143932933)) (node (lf 8707709976289488437388) (lf 9371864809538799108124) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132458688581) (lf 1157507577001721868) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726091) (lf 97865662087176) (lf 15906726091) (lf 15906726091))) (node (node (lf 6493974569610265067656) (lf 878304192388087836) (lf 135253219115044) (lf 6493974569610265067656)) (node (lf 12685058213) (lf 8043735266125826129950) (lf 12685058213) (lf 12685058213)) (node (lf 1728595) (lf 141298250317850) (lf 1728595) (lf 1728595)) (node (lf 136905641205973) (lf 7231862344203410636812) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10268893321) (lf 7600770210677578252312) (lf 945864785345003570) (lf 10268893321)) (node (lf 4094124077) (lf 9372080991117006307372) (lf 4094124077) (lf 4094124077)) (node (lf 5973286937) (lf 17248436274) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792886373586534460) (lf 945833992576516110) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1122313) (lf 3408159) (lf 11141300246) (lf 1122313)) (node (lf 12215238823) (lf 9372026936926361485336) (lf 12215238823) (lf 12215238823)) (node (lf 112713432342661) (lf 9372081013107238862932) (lf 112713432342661) (lf 112713432342661)) (node (lf 761945) (lf 7231763262812585050120) (lf 761945) (lf 761945))) (node (node (lf 112711552966797) (lf 3408225) (lf 1126007667169984538) (lf 112711552966797)) (node (lf 3288670225) (lf 7379454321087469649950) (lf 3288670225) (lf 3288670225)) (node (lf 130306960629963) (lf 10805673996) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104127639757) (lf 9002920909869565952008) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14295670931) (lf 5829873768000938803216) (lf 1108019659758534692) (lf 14295670931)) (node (lf 135801968418983) (lf 7379508369780556333096) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327403610195) (lf 2105370) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204310421719) (lf 135251071434764) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10404369013426366930954) (lf 7822176175558769311768) (lf 16510238770) (lf 10404369013426366930954)) (node (lf 12684992669) (lf 7379517383576880857140) (lf 12684992669) (lf 12684992669)) (node (lf 52232909905947) (lf 1157562556342026308) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153061708849987774) (lf 882796795959738382) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 110510650499205) (lf 3162419) (lf 1098987170796830742) (lf 110510650499205)) (node (lf 12550791341) (lf 9150296715071022415900) (lf 12550791341) (lf 12550791341)) (node (lf 114912455614661) (lf 111061479989322) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810593) (lf 9002686722688942260232) (lf 1810593) (lf 1810593))) (node (node (lf 43433863667727) (lf 3252619) (lf 15838576666) (lf 43433863667727)) (node (lf 168229171789875) (lf 8043564129339985739806) (lf 168229171789875) (lf 168229171789875)) (node (lf 52232104534031) (lf 882794047180668942) (lf 52232104534031) (lf 52232104534031)) (node (lf 7584194641) (lf 6567680478356856487948) (lf 7584194641) (lf 7584194641))) (node (node (lf 30238650343447) (lf 8043564121643404345360) (lf 111063963320394) (lf 30238650343447)) (node (lf 8120639541) (lf 7600959370658021179432) (lf 8120639541) (lf 8120639541)) (node (lf 16443449557) (lf 1062939682818326564) (lf 16443449557) (lf 16443449557)) (node (lf 1153058410315055288) (lf 1062958373106712588) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 34636696870935) (lf 7527055291976643887128) (lf 129755526299716) (lf 34636696870935)) (node (lf 12819325103) (lf 9150485880549023481910) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253867210) (lf 141303754604618) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260675) (lf 7453367389375915655182) (lf 3260675) (lf 3260675)))) (node (node (node (lf 5033271307) (lf 3473729) (lf 1108019658819010582) (lf 5033271307)) (node (lf 11068532865974057410572) (lf 8043591149838238384156) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1486230763086635018) (lf 108862456791048) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 15906676901) (lf 7453223270889304653832) (lf 15906676901) (lf 15906676901))) (node (node (lf 1187857) (lf 3473789) (lf 7231925407792333471780) (lf 1187857)) (node (lf 33538661834789) (lf 8043618172535514284062) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436465225) (lf 91270270861334) (lf 5436465225) (lf 5436465225)) (node (lf 16309182643) (lf 82472767504396) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615985504407) (lf 6420169582758764707864) (lf 15839051884) (lf 100615985504407)) (node (lf 67624059232283) (lf 9372026945722454507560) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804116164807) (lf 129753513468012) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204578791611) (lf 134149814779916) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1318945) (lf 7822239225953552613400) (lf 2015430) (lf 1318945)) (node (lf 466993) (lf 9298140900131284402234) (lf 466993) (lf 466993)) (node (lf 14832853205) (lf 141303754883180) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 9002956941965119864846) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 1138821) (lf 3260687) (lf 9224434964440348983310) (lf 1138821)) (node (lf 1319071) (lf 9371765728147973521432) (lf 115462277578826) (lf 1319071)) (node (lf 1564849) (lf 9372062984415078187066) (lf 1564849) (lf 1564849)) (node (lf 16980353237) (lf 2105590) (lf 16980353237) (lf 16980353237))) (node (node (lf 1155211) (lf 3227973) (lf 909817289648668698) (lf 1155211)) (node (lf 12684992677) (lf 7379535384781250838556) (lf 12684992677) (lf 12684992677)) (node (lf 120410282221707) (lf 1157554855733985288) (lf 120410282221707) (lf 120410282221707)) (node (lf 991345) (lf 1107975677413720072) (lf 991345) (lf 991345))) (node (node (lf 44531361898505) (lf 3408255) (lf 1107983375874277412) (lf 44531361898505)) (node (lf 11363716799950966136868) (lf 7527172388865490616350) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965201) (lf 945844442500841494) (lf 7583965201) (lf 7583965201)) (node (lf 66528305913909) (lf 801717702841548812) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118209782145171) (lf 7600761203478323494936) (lf 2015398) (lf 118209782145171)) (node (lf 94905178124558541550665754) (lf 7527172396562072010796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804116066455) (lf 141303620092020) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372081034555501134010) (lf 1126035156169080844) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 11074084997) (lf 3522841) (lf 7231862349700968775702) (lf 11074084997)) (node (lf 99517413499013) (lf 9371864807339775852568) (lf 137453047332946) (lf 99517413499013)) (node (lf 1663171) (lf 9298140910026889052236) (lf 1663171) (lf 1663171)) (node (lf 14967070927) (lf 7748263089678137262088) (lf 14967070927) (lf 14967070927))) (node (node (lf 81000834017453136196747268) (lf 3227987) (lf 108863596937242) (lf 81000834017453136196747268)) (node (lf 97318524477583) (lf 9150566931048665137180) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551661581) (lf 1157515273583230988) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 9002893888271801679880) (lf 1941613) (lf 1941613))) (node (node (lf 1237139) (lf 981891931754414110) (lf 1107996570014007332) (lf 1237139)) (node (lf 31339772796951) (lf 9371927861033094037534) (lf 31339772796951) (lf 31339772796951)) (node (lf 185823505596499) (lf 107762944606234) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104664330421) (lf 9002749775282748817420) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7969822190145161576584) (lf 9150296712871999160344) (lf 7748542335944778924082) (lf 7969822190145161576584)) (node (lf 8389107765) (lf 7822320302841473335342) (lf 8389107765) (lf 8389107765)) (node (lf 14564384921) (lf 1125997774183022642) (lf 14564384921) (lf 14564384921)) (node (lf 139105067180221) (lf 1125977980355690510) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13745036271621) (lf 3260709) (lf 7748434234160559046678) (lf 13745036271621)) (node (lf 97318121824421) (lf 6420178592157042720796) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412634141899923931268) (lf 9298239996915272777818) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 729121) (lf 78074452492296) (lf 729121) (lf 729121))) (node (node (lf 7527046286980775231620) (lf 3178861) (lf 134153707094042) (lf 7527046286980775231620)) (node (lf 11879702673) (lf 8043537107742221467678) (lf 11879702673) (lf 11879702673)) (node (lf 121509793800333) (lf 1125988426924900364) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057627309) (lf 9003074032256896827400) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14295670937) (lf 6641539514444890226704) (lf 945853789423419442) (lf 14295670937)) (node (lf 7010591510958326464662) (lf 7379517376979811090472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308438262711230546) (lf 16510099482) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1117028513516011702) (lf 8707664920497642422284) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 10478020867438799962124) (lf 9297915701458217795608) (lf 1098987173883838532) (lf 10478020867438799962124)) (node (lf 4228341815) (lf 8855337974269622157364) (lf 4228341815) (lf 4228341815)) (node (lf 67626072694811) (lf 1622145) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056881) (lf 1098969578073915406) (lf 1056881) (lf 1056881)))) (node (node (node (lf 110511187435657) (lf 3326259) (lf 9224281846451064619030) (lf 110511187435657)) (node (lf 12550791307) (lf 7600815248872875294748) (lf 12550791307) (lf 12550791307)) (node (lf 119310502109321) (lf 725156514947497992) (lf 119310502109321) (lf 119310502109321)) (node (lf 1712289) (lf 801715503818293256) (lf 1712289) (lf 1712289))) (node (node (lf 96216999387275) (lf 3539321) (lf 16778215450) (lf 96216999387275)) (node (lf 102816619585683) (lf 7896017198347805163550) (lf 102816619585683) (lf 102816619585683)) (node (lf 122609439695047) (lf 1157540562485264398) (lf 122609439695047) (lf 122609439695047)) (node (lf 140753663295664) (lf 8707502790911056789516) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 30238650327047) (lf 8043618164838932889616) (lf 16510402726) (lf 30238650327047)) (node (lf 12416639145) (lf 9298059825442386935848) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 1157559255659610148) (lf 1761367) (lf 1761367)) (node (lf 68727731871803) (lf 8707773006888699510796) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 34636696838159) (lf 9150368770466037219352) (lf 1062960576022282314) (lf 34636696838159)) (node (lf 17114325175) (lf 9372080996614564446262) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 14094180434) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 1062958373240930318) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597579) (lf 3440913) (lf 1108019658282139662) (lf 1597579)) (node (lf 1351717) (lf 8043618169236979400728) (lf 1108015264262094922) (lf 1351717)) (node (lf 1548465) (lf 9371864833728054919240) (lf 1548465) (lf 1548465)) (node (lf 16980353181) (lf 141303754948724) (lf 16980353181) (lf 16980353181))) (node (node (lf 1663115) (lf 3162443) (lf 1098968476816801818) (lf 1663115)) (node (lf 15906349229) (lf 8855274910680699322396) (lf 15906349229) (lf 15906349229)) (node (lf 8043708269824413548682) (lf 1157559253780561928) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 991273) (lf 1062940780652232712) (lf 991273) (lf 991273))) (node (node (lf 82209907429036952849072136) (lf 878288798956634136) (lf 107763145932836) (lf 82209907429036952849072136)) (node (lf 12685058227) (lf 8043681222930297585694) (lf 12685058227) (lf 12685058227)) (node (lf 14027448465) (lf 1098966829831716886) (lf 14027448465) (lf 14027448465)) (node (lf 1675405039931916340) (lf 945832893064888332) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 963870386017198226) (lf 6346391613663047041048) (lf 137455463612538) (lf 963870386017198226)) (node (lf 12819325107) (lf 8855419034664868462636) (lf 12819325107) (lf 12819325107)) (node (lf 1777753) (lf 882803394304573490) (lf 1777753) (lf 1777753)) (node (lf 9372076526007534436538) (lf 82472901722126) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 13221601413) (lf 3293467) (lf 90170020102166) (lf 13221601413)) (node (lf 1026915284316102788) (lf 9150512885654113337368) (lf 16510713964) (lf 1026915284316102788)) (node (lf 1459212463857270853) (lf 9298276018015710412876) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587351) (lf 1107962483273990152) (lf 17114587351) (lf 17114587351))) (node (node (lf 95118293049483) (lf 3391829) (lf 135251876003866) (lf 95118293049483)) (node (lf 105015105872015) (lf 9372062967922403770396) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114897932) (lf 882794047046451212) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 1062958372838277128) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161207443) (lf 1144046259834699888) (lf 9224317882944665042980) (lf 14161207443)) (node (lf 101717107957927) (lf 7600833269868454576168) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929206034056162730178) (lf 141300800765978) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298262528114529304756) (lf 882796795825520652) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 50029725442059) (lf 6420223625954293252120) (lf 8707809056576439468082) (lf 50029725442059)) (node (lf 12685107381) (lf 9371864819434403758126) (lf 12685107381) (lf 12685107381)) (node (lf 16711885001) (lf 909834887673495620) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513899808129212) (lf 891802895702589454) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 22541666230281) (lf 3375405) (lf 891820488425766934) (lf 22541666230281)) (node (lf 101716168335497) (lf 7379409283991684235292) (lf 101716168335497) (lf 101716168335497)) (node (lf 963883583378350274) (lf 9372081016405773746266) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1827033) (lf 747680010642571272) (lf 1827033) (lf 1827033))) (node (node (lf 25839664226315) (lf 3375473) (lf 1062960569982205978) (lf 25839664226315)) (node (lf 16174686381) (lf 7379472335485979164702) (lf 16174686381) (lf 16174686381)) (node (lf 8117504253868195217548) (lf 88520215707662) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127393965) (lf 16509894664) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 954848893111255172) (lf 7895918111459421437968) (lf 135251876954162) (lf 954848893111255172)) (node (lf 9076653869361651826838) (lf 9150404808059149271080) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368595) (lf 91270472278052) (lf 14564368595) (lf 14564368595)) (node (lf 8121131097) (lf 7453367388276404027404) (lf 8121131097) (lf 8121131097))) (node (node (lf 10478164998020239958028) (lf 7527046284777389129752) (lf 8707773037675025088580) (lf 10478164998020239958028)) (node (lf 4228309039) (lf 9371864822732938641460) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139091) (lf 945866983227408458) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105585) (lf 7453286324582622838798) (lf 2105585) (lf 2105585)))) (node (node (node (lf 900803498022609028) (lf 3506487) (lf 9224317875248083648534) (lf 900803498022609028)) (node (lf 128655344124076) (lf 8043555121041219354652) (lf 128655344124076) (lf 128655344124076)) (node (lf 972888033719779464) (lf 88519813054472) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1876163) (lf 1062924286098096136) (lf 1876163) (lf 1876163))) (node (node (lf 113811198697611) (lf 3277179) (lf 108862792564772) (lf 113811198697611)) (node (lf 1089973376620331187) (lf 7379517371482252951582) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 999913480378728646) (lf 1098966829294845966) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 16443662547) (lf 6051207673089068548108) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256632915856673923078) (lf 9298140877041540218896) (lf 1098989370893828170) (lf 10256632915856673923078)) (node (lf 12416622745) (lf 9150512894450206359592) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748167) (lf 97867676262450) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204713140467) (lf 9224281840953506480140) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 86441664369572614550765582) (lf 7379508360984463310872) (lf 1126010970805583946) (lf 86441664369572614550765582)) (node (lf 9371806279240076607646) (lf 9371846811632964010042) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241869853) (lf 1157559258746617938) (lf 6241869853) (lf 6241869853)) (node (lf 3514795) (lf 7748542316153569624078) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 872488965) (lf 3211543) (lf 91269531648022) (lf 872488965)) (node (lf 1315075283132653572) (lf 7896107267041817853976) (lf 137452510462026) (lf 1315075283132653572)) (node (lf 1515681) (lf 9371927884122838220872) (lf 1515681) (lf 1515681)) (node (lf 8523604059) (lf 5534653800828964536328) (lf 8523604059) (lf 8523604059))) (node (node (lf 24740957921293) (lf 3293515) (lf 107763280150554) (lf 24740957921293)) (node (lf 103915460010125) (lf 8043681221830785957916) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 725157614727577612) (lf 1679437) (lf 1679437)) (node (lf 7583899689) (lf 7231925392399170682888) (lf 7583899689) (lf 7583899689))) (node (node (lf 97316510998665) (lf 900827138058944536) (lf 1062958374717325348) (lf 97316510998665)) (node (lf 16443154611) (lf 8855355976573503766558) (lf 16443154611) (lf 16443154611)) (node (lf 16174948553) (lf 1125988427595989014) (lf 16174948553) (lf 16174948553)) (node (lf 134706483601589) (lf 135249325670412) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10330573028833030774806) (lf 6862900447727854010392) (lf 107764085456946) (lf 10330573028833030774806)) (node (lf 1126004373065261234) (lf 9372026947921477763116) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8120901717) (lf 945853789087875122) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658419772) (lf 801718802353176590) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1006706695) (lf 3440925) (lf 882796796496609302) (lf 1006706695)) (node (lf 100067236446375) (lf 8043744270026546003992) (lf 100067236446375) (lf 100067236446375)) (node (lf 1459212463857246212) (lf 9372081009808703979598) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 17114587295) (lf 6051171642093026263048) (lf 17114587295) (lf 17114587295))) (node (node (lf 112710479126669) (lf 3359067) (lf 945863679390810138) (lf 112710479126669)) (node (lf 7583703087) (lf 6641584558137745408030) (lf 7583703087) (lf 7583703087)) (node (lf 121509793849541) (lf 945844441829752844) (lf 121509793849541) (lf 121509793849541)) (node (lf 1639378441399271468) (lf 7748542312855034740744) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 14295441555) (lf 7379382255796850196496) (lf 134151425392676) (lf 14295441555)) (node (lf 105015642841255) (lf 7600842277067709333544) (lf 105015642841255) (lf 105015642841255)) (node (lf 8929206034056095482002) (lf 129753177489434) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140204444672215) (lf 1062940780920668172) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 50031738740763) (lf 7379454317788934766616) (lf 9224317890641246437426) (lf 50031738740763)) (node (lf 12685058221) (lf 9371927869829187059758) (lf 12685058221) (lf 12685058221)) (node (lf 1794139) (lf 1157559257807093828) (lf 1794139) (lf 1794139)) (node (lf 14093889002893577273406) (lf 90169483231246) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 79791760605864921497911300) (lf 3506477) (lf 945864783465955350) (lf 79791760605864921497911300)) (node (lf 828759099802173604) (lf 7895918118056491204636) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 117661570228418) (lf 9372081032898448162936) (lf 117661570228418) (lf 117661570228418)) (node (lf 1810649) (lf 7748308125674411048968) (lf 1810649) (lf 1810649))) (node (node (lf 43432789811215) (lf 3178869) (lf 14093533210) (lf 43432789811215)) (node (lf 32439284441139) (lf 6641611579735509680158) (lf 32439284441139) (lf 32439284441139)) (node (lf 8707854109071898083468) (lf 141298385403918) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368015970476) (lf 639588114645499916) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954862087519273092) (lf 9371702673355143708688) (lf 1098986072358944836) (lf 954862087519273092)) (node (lf 3825655833) (lf 9297996775047603634216) (lf 3825655833) (lf 3825655833)) (node (lf 14295916741) (lf 108862658322468) (lf 14295916741) (lf 14295916741)) (node (lf 136905775554777) (lf 9224254819355742208012) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 990895282853224588) (lf 6715398552731947221016) (lf 9224281871739832057924) (lf 990895282853224588)) (node (lf 8523341871) (lf 7379535399074901999670) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356811) (lf 17248632906) (lf 138003676356811) (lf 138003676356811)) (node (lf 3219847) (lf 1107983374397882382) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1138699) (lf 3375425) (lf 134150485868566) (lf 1138699)) (node (lf 1417261) (lf 7379481341585722294300) (lf 1417261) (lf 1417261)) (node (lf 50032947060747) (lf 91270270746632) (lf 50032947060747) (lf 50032947060747)) (node (lf 133056612303042) (lf 6567779555349635563528) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 927837190414786698) (lf 3391869) (lf 11141414948) (lf 927837190414786698)) (node (lf 1482805) (lf 7600896314765679738910) (lf 1482805) (lf 1482805)) (node (lf 999913480378695822) (lf 1125988427059118094) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16577880243) (lf 7453160222693544607756) (lf 16577880243) (lf 16577880243))) (node (node (lf 87421443301523) (lf 9372080975723843518480) (lf 14094221394) (lf 87421443301523)) (node (lf 16711622809) (lf 9298140890235679752232) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631495) (lf 141300801519690) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067163835) (lf 9224317869750525509644) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 999903581619609750) (lf 7379517368183718068248) (lf 15839314028) (lf 999903581619609750)) (node (lf 499769) (lf 8043744288718243676218) (lf 499769) (lf 499769)) (node (lf 8389369933) (lf 1157562557281550418) (lf 8389369933) (lf 8389369933)) (node (lf 3211529) (lf 1107996568537612302) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 4630618117) (lf 3408153) (lf 1098960780235325462) (lf 4630618117)) (node (lf 95119098552453) (lf 9298059816646293913624) (lf 129756465823826) (lf 95119098552453)) (node (lf 2105505) (lf 9372062992111659581512) (lf 2105505) (lf 2105505)) (node (lf 8523604047) (lf 6567671468958578475016) (lf 8523604047) (lf 8523604047))) (node (node (lf 42334217805837) (lf 3490125) (lf 1359898) (lf 42334217805837)) (node (lf 1433647) (lf 8043708243428550230044) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 88520081489932) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941739) (lf 1107983373995229192) (lf 1941739) (lf 1941739))) (node (node (lf 7674566190327676371080) (lf 981891931620196380) (lf 7748542328248197529636) (lf 7674566190327676371080)) (node (lf 16443220149) (lf 8043744273325080887326) (lf 16443220149) (lf 16443220149)) (node (lf 50033618231379) (lf 11141390362) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641205941) (lf 891802895568371724) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12416393367) (lf 7822131139562495524888) (lf 1062958375656849458) (lf 12416393367)) (node (lf 4094124061) (lf 7379508373079091216430) (lf 4094124061) (lf 4094124061)) (node (lf 8120901657) (lf 1098976176418750514) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245805) (lf 1062927584632979470) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13745036271623) (lf 3490079) (lf 1098969578610786326) (lf 13745036271623)) (node (lf 1384489) (lf 9372062965723380514840) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 9298140915524447191126) (lf 125908377215173) (lf 125908377215173)) (node (lf 761937) (lf 891790800671850504) (lf 761937) (lf 761937))) (node (node (lf 6346382602072256233604) (lf 3440993) (lf 111063962566682) (lf 6346382602072256233604)) (node (lf 7583703081) (lf 7527028273677414498334) (lf 7583703081) (lf 7583703081)) (node (lf 121509793849485) (lf 17248124940) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104127639725) (lf 1107996568134959112) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12147990681) (lf 6862891436130552741904) (lf 1126035157779693604) (lf 12147990681)) (node (lf 135801968418967) (lf 7600869298665473605672) (lf 135801968418967) (lf 135801968418967)) (node (lf 51132995625029) (lf 134148203487258) (lf 51132995625029) (lf 51132995625029)) (node (lf 135805995245751) (lf 7231925394598193938444) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10404369013426501148682) (lf 7895963151853741735960) (lf 137450899849266) (lf 10404369013426501148682)) (node (lf 16980091053) (lf 7896026217641687826484) (lf 16980091053) (lf 16980091053)) (node (lf 52232909840411) (lf 115462009790546) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105473) (lf 909818393724010510) (lf 2105473) (lf 2105473)))) (node (node (node (lf 92919001325701) (lf 3195187) (lf 135253219000342) (lf 92919001325701)) (node (lf 11745468555) (lf 9297870667660967264284) (lf 11745468555) (lf 11745468555)) (node (lf 119310502125765) (lf 141301337702433) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777873) (lf 1107967980832210952) (lf 1777873) (lf 1777873))) (node (node (lf 81604190059559036492267526) (lf 3408249) (lf 1099008059235991578) (lf 81604190059559036492267526)) (node (lf 168229171806259) (lf 6715425577628246376478) (lf 168229171806259) (lf 168229171806259)) (node (lf 1504253957957607438) (lf 1157532865903755278) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 7584194609) (lf 7231763265011608305676) (lf 7584194609) (lf 7584194609))) (node (node (lf 47830836387863) (lf 7379508356586416799760) (lf 115462009831506) (lf 47830836387863)) (node (lf 3825541145) (lf 7822320299542938452008) (lf 3825541145) (lf 3825541145)) (node (lf 14832804037) (lf 11007172644) (lf 14832804037) (lf 14832804037)) (node (lf 1153058410180837560) (lf 13288701964) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 52228882915351) (lf 7600842268271616311320) (lf 134153572876356) (lf 52228882915351)) (node (lf 12819325087) (lf 8043699250522946633782) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967399051474) (lf 1126010968322555978) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3285391) (lf 7748515294555805351950) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1812062219) (lf 3506497) (lf 9224470997635414523926) (lf 1812062219)) (node (lf 90673421238059478307602444) (lf 6863008536317934354460) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1486237360156401674) (lf 141300532838408) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16443547845) (lf 7748371176069194350600) (lf 16443547845) (lf 16443547845))) (node (node (lf 9346855575561) (lf 3506557) (lf 7453286336677250744356) (lf 9346855575561)) (node (lf 64325524299827) (lf 8855274911780210950174) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436465169) (lf 141298385469462) (lf 5436465169) (lf 5436465169)) (node (lf 9224480056519836713138) (lf 1107967981100646412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118208171548823) (lf 6715317487938654404632) (lf 1099008062591500396) (lf 118208171548823)) (node (lf 34638576115739) (lf 9298275998224501112872) (lf 34638576115739) (lf 34638576115739)) (node (lf 118211661586583) (lf 141303083221100) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204578660539) (lf 16509927436) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 270367) (lf 7896026202248525037592) (lf 16778838138) (lf 270367)) (node (lf 1056825) (lf 9371927876426256826426) (lf 1056825) (lf 1056825)) (node (lf 14832853197) (lf 1157562559026380908) (lf 14832853197) (lf 14832853197)) (node (lf 3293453) (lf 9224317870850037137422) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p40774 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12bc35387b113521aa44d285170dd14b9e00a803d0032005c00d8205020e04140248047009624840ac92ed1962102c20181c103b624944cc92e7029a4c5c98c531d8d361b6298cc1c1029a053c98c8f1d2637158c19153198b52263c4878321263211bc23986590a16159422b857d1ea94c661d4855f0872266c2fc81cf10721fb442a827f0d4e1abc3d889a8a62f0c4c7958b0d1e314b9e023803d02b24bb40ed8049002a006400b801b040a041c0258921020a32c4492898d03824b9c10e8f1d1e563c640a78b0d0ac64bfa973c03d008e056497681db002a006400b801b040a041c024804b12420414658892525b307040a64b0d87220cdc37d82f4924b07040ac92c30b1e16b42d885b30b4e05544928abd161a2c2c58885f50f8a4b9c56783a925b14b9e2038403043a3c7414e84490d9a1112658c1c103b6056497392fd131a2664658898f07524b1c2079313077626a42fd81cf262b20e43f6885504f54c4e12d930d84661a0c340812b02ae16a423986590ac94b1e1d4899904f621543f68839039e17d42fc85fb133e266c4d484390f963c7465792c71e5d32c697e899903824c244c983a5196233041df89a90f8617ec0e7883b0fde23fc3cc87010e121c144cf89a70b521d7a660d3091962264c16584210cba198c6528caf0516055c2b187b119821d7c4d48705134d32c64c987cb0f9a32c44d489a702ae1c142b18cc2a5cf070497a898d261a263c1d489990382053c2d4827b10aa1fb441c81cf0bf24b9c4cd53118d361b52987c68304654c360a6930985960edc10e8ca7994e329421052f58382056496192f50b1e16b42d885b30b4e2b3c5868b0b16220ea42fa87c525b3073c41a88370fd21fac45e88b10ad21512490c1c103b6056402580470092041410280fd0196005c00c803d002a248400680bf01824b641a98405081a10649759309131a0db41b38993132a0e9497c92df04ba0a444c883cf256219044d483070e024b6a97cc3a525f14c261a9836f06e60da41bb92fb15762b2455c8ab704ba0e9455a83cf026e19045618707060d4b6607e81c1001a030405f820501964bb496c92fd131a266420381c126114bf696192fd026a16c41d28ae2a5b30a0c146828904b64b62985c20b258619842105309a60a4c1e10e825aa60b14440ab85a925c94bf69618135026e16c42d98ae316162c441ae85f50e0e4bde0e78307106e238c43549218382076c0ac804b008e0124065803d002a021c97b840525d6248497e53038de619da490c3731242004a97bc0fd010e4bb498181c1010e02fc1448283258616c497b5303921e004a976c0cb040e4bb40f953018166004a976d2e103624bb297fc21d076e0c8a97ec98d06da053297dc39f06a60dbc1b98369156e2ae497cc2d7078e190418152f784b62af297ac20b258619842d685b102aa2af4979c3b705961082978c67d04654bbe33e868309994bb620480cb03ea0fa4327862b0c6a4b0c4f280d914594bae10381f2a5d316a4973c51125cb10e423952e38d3619da970c409019607d41ef83e90c9e18d49618a0b01b2276296fcabb06e6265a96ec83b08021fbc43f52db8c161ec24e3c9c7258a2d9a96cd2d903e610844c6866125854b66103820b13194b5e2128012a5ab0c641248230a5a705349679264a5a32b6c9628990a53b108c94e52af810e4aba967c5ad25854b36189814ca59719ec33b52c98df619da963c24708414b1610585b1034d4b0e10581a6a583108c00952bf840e0f7c0f952b78f264ada95ec525257711fc95cc84b114d4ade00181bf0eda20bc45c88f0a56b1a8c33b52b38d4a19da958c3ad25414abe2138012a55b237440252ab884e1a9424a45698ad615a432552a58d464a92954c12b00254a9e4828872a54b0e5413a444f884a113a3dcc7c10c3e1ee2951c7c10f714a863e185fb0802073c43c929f91f220d2359c7c30f8e1aca94ec5570a691f7e00181bf105a1f7c44a8480a537229c476c8dd11d94a6604380c0a52f021c14480bea52b021c05f52938d0219da948c6f70ced228648288a0a51f109422b528d91561c443f188da918f23a4463528b864208ca320c86910d61fa43f58879106e100432081ce9037233440d4baf8f9e1f2c3e48bbb17721aa45d752898cca196c00980290046135a943c41d082600d4017829ca50b199420f841d0172048292bd25709011f663ec8004a50749544155267810a499a3f0c0050fc61f82940c1db037e0394414880391d6200a449c0310025212e46e88928fcf1f9c425526d8f9e1f2c936527f884e00bc25d844aa4fb221445152718f9e1f2c9385241800a490410d527b8e0a1c0c93cc2dd24ef49a42925275917222aa939c8cd115149c614586d2a4df049c009526d89721b42935c52705be49a645588b910c9499e0178012a4cb00c40aa525d82564972931c85d24c323a4420525f86020b723fdc8e90ff54976019855702a9496e3e687cb0ab21ca2431c8cd10c5496623f9257800a224c92ac8dd0fb1494e0108216862b1f343e583150e5549469268432912f22e444b524f893e11fa926c88f110b23a4442524b8f9a1f242be8742a493021408980f6a48f051400952458432490e0029241908223a43e8523f810a004a91ecd3d1bae17146f5523b8d5a1abc6235239883a106411a8256a46f1994330844d08d1) (ReplayFast.packedGroup 6 0x102c1e283e70c6626543348b110b5e1f144d35337878a000c000899703720f6c1f08829132a26ac3eb83550f82205c200817110fe164430d88c18fde2304325533187ba4cc44cb53358be24b841e281f3007a006400b801b040a041c0828049008e012c0ed83cf0c820564001800107f60e6c4cb81b907c20f7441489ab25a21f5c06c881702e2164430d864b117622f43f987e91206226c3da84ab0b921f7a999d2e10806076c023803d0032005c00d8205020a012402583cf0c8207cc4bc8209121e0054304813b03ae02bc0095331878a0f8c1f5899513564cae3e08b10a5c3076c023803d0032005c00d8205020e0414024804b079e19040f9897925c20ee4104898d121e005409c8149133e4c9c4c7885308420b4c4d2932b265e266c996c60d265a075a997c5f10d5a12ba996c0b100254cae01e8047009226344bc83b9041210841628019121e0524993898f133e04e40018001073a0eac4cb81b9135220a430787d703ae205c0b8856726560c5c18982e50f5a14cc3bc89a30a3e44aa995c3970d464ca6043827090a71f2c3e687cf1352269c4d285f307561c0c2cb86ab0a9609fc45888e310a54c9e1659306a5c3076c023803d0032005c00d8205020e0414024804b079e19040f98993133226344bc801525c20e6420783bd0782263c4d4889f133614449928473087608cc12d53258b1e16bc2d489a7133e0d7438385f31249227e2fb86af095f09fc25788571186227a970c205020a011c0ed83cf007a006400b801b0092012c32081f313264b844bc8209133226340ac80fd002a108416582d3058a263c4d292d107461f1c06c899d109e4bec0eb85e70c121834307899f133626a438486af04fe1e7442a88d311f94bee10481d325f5213e3e383a3002e006400180010c22189c31989a313560f5c992816f102e1f5c41481b90ed209ec3db9317109d4c961aa932388024a8c990c877262f241448152fb8a16264c334858f0b5e16a44d38153133e0d74006812b0e0e249406185e91346120c2ee52e18032000c00087bf0f921f2c3e689ab1352269c1d3870506ba0c1c43487e910f210041e683d3037205bc660c829160f23ac40b4acf8f7e1f243e587cd135626a44d383d7130f0e9c1ae897d8e0a4b6a0f9c03d0032005c00d8205020a0124023804b03b60f3c32081590196081c0f981f507ca0fa41f692e1078a100c326864f0ca218c431a897d03ae2b3c58387c11622261c97d8cc1135e03644dd52fb93b603645094cc1880e00f466092f9847a0952976d12f0b8a44a2660c149027200f400a822516264a3c2354b1388464b04058844a96230e6c1aa82d7080233041814b0b91f221a2583c9eb01b228ca567c9d701b227ea4c3c9d501b227c24bec97d01b2261a320c1590196082c961858f0c9e195c33085ad0b6216cc0fa8abd16162c4452787c5027e2b8c383835d0c8224942f885f3160e2c4c1e0842103ae0f1405e8acf07464b6e1838401198321a447c8878924b1f142a588af12431fa446f87548c830b2c56783a3060e21ac3f5885304f50f3e0ed8159008e012408282050196005c00c89210ec224941a98405081a4bac660898d06da0d9c4c98995074a4be496f839705aa0c0c43586410fd60f3c429899104f64b1e12e898e99831034202835306de0dcc1b492fb15762ae455b8397074a0b54181886b0c821fac1e78853156a09ec658c25d1565249649081db02b2012c0238049020a041c10280fd0036005c00c803d002a4bb4492898d1962330294ac5af0eb933064cc801b002e006401e80151982101c12d92c70816101c201876103820874189898f25b6053c94a8f3f1e5e0e0c4cb930987b64bd61ee823ca58f1d840e0814d02ae04ac2d492951ea2171c23989a30ca219642ef4cc18036005c00c8cc1258e0c3c1d7831d132e0e0c78d52c7a6124b1a660c9990382006c00b8019007a0054001814d02ae04a4095853919824bd478d8f2326270e0c986c5c7260b149497ec1bf114e20ae46e882aa5eb0a1c9864cc183823304963d2c7131d32c601e804702b24bb40ed804b002a006400b801b01fa08140838049124a32c2973c08700254a5620584070806157c2b193170f5a0eb44d44f57a60a0302658c03d008e4bb4024898d01fa005465881c104b60b2c94a4cb183824a5a492c1c102b24b0c97e85ad0b624bd40aa8abd080e249412d821d252924860e081db02b2012c0238049020a041c10280cb0036005c00c8015124232c4202840d082a10649758f57131a26641b68993074a4c4c12492e71e394c4e4c983a503823cbc973d31702ad3d5e1b7837306d24bec55d8f57045a08ec78c4f57a5ce3d5c78c52e784621a0c7978f5784ba08da658c9210382076c0ac804b008e01240828107040a006c00b8019007a00549768cb10806101c20592e725fa26344cc8f57131e4c4c96dc3a9002204ac09e899f0bea073c41c87ed10aa227413f92db04b54c7e2cb854aa5b71a9c112832125b6266c22584ab0d5e3d442e289a9134618043d852db8d4e144496d86e9134a1aac4d44f57801a3d5c10e8f2b1e321a8c98f4f5783b6056497e8f5713314c7e1c99319855209d27abc993074a004420584070806070409581570b524c5c7ab86a31e3a088423986590cee1bb42b253178abe10e42b1899b0bf2073c41c87ed113a)) (q (ReplayFast.packedGroup 6 0x4a4694815697b70fac1ee83e317b534a61d281c7106a1fa443c82c5174a2f0c2af856313ee0d549588401143e1efc3e383bf0f621b1450d4d1d870e34a468e800d03e6005c01e801525a63c4a970c23d1e094b4e20380fd260e02fa4efc99d01aa277a7abc879080134a60f980171e260054228838701fa003401e8f569a3b0e1c00681f301fa005c00c80151a52347496980bf1e06327c9904d1d9a3a4d0c6514d298032005c00d81f3002a03f41c3800d261e0b2c5d2845102ae10e40608c9f19463c0c1438420974b34a48418f091a4e2e921c3c45103ea07cc0258047020a081400b801925c20f14201840b2682266406a89db07d60f741f1838717b54d069a092e10816102422881f301fa006c00b8019007a00540a785a92692142c9a38f031e120c842af875f0cd218cc316934b0e923c5a9a5cf1706863c129a3c50b029e16a49a38472a693114400a934125c207cc00d8017003200f4789814f0b52102c20480fd268e420c10e8321017e032400785110c0a19a423585650aee115a9a3c40708724c1c064534188a200540a6531582d627ea970c45103e6012c0238105040a005c00c801525c2260c0a69315139a087468e92d2a62b0ea498a81c6a5c311440f9801b002e006401e801525c2053299ac50b266a19a2970c0fd029e4b8464f8ca31e064c8618e8421048e3c124ebc99501aa275a970d32125c23472990d2d325d20322970cd29043a10e406452d3843a346c9794ba5852e1082228c1f302b2006c00b8019007a0054961864f0cbe16b42d885a725c2101c065825b25a600340078155264208940448449174a1142999c5310a661be42f052d3880e096c0ac80fd268a4b4c98780110442112494b8f0888a3114485952e1807a05640fa81f30096006c00b8019002a4b0c2d885ad01fa032c999934102aa4b845845345a6424d0e10e80bea6834b0c2d385b10b5a198432f864f04164ccc0aa92f3264202fc0078089174b11542784b099612036406b8ada96132c2406a8ba4a5c30b149705333a58616c42d6800d002204d498782cb2616096c14b822108923c22970d2e126154c3e05f8f03261e3c22990cf031e120894559c423089107d60ac80cb156607d2439c7b5102f4c8420041f5902e081c0ac80470092032c99983e910e626bc06c81f513754cfe98389cc962742ec8488225162521ce99983e907ca00f4203823d04b107d631a81f4870f260c5108a0913ee1f041cf81c7106620d43f987e910e621e42008359064e28741c387610ed21d9450c8a1f0e3618043d653398dd61d125edcbdb14414cde10381f4a66b117c278533382b2032c975532d869e4bc637b82f2a5c30c7412d47138ebe1d74389874a947f1f043e28a3e98231fc44624bdb8f822afa5e1c235068d2afe4fb89ef0e12282240bc159019600f440b8ab3880a4baa4d2c7eb11c123f60e4884f8c9620d447c88bc902f081c0ac92c30c9e07d23ebcc1117862f6c3e28b10879f17a41e74545a5ba071a13dc40104f621e4257c8f910a10fee2f386030c12268c4cf83cf8c2615120f9c205020a0124023804b03b60f3c0f980cb02b2101497584af131a0dd44d38001000600641b6899306ce26543e28709037220a43eb881702e2164c2b392df1332243c4bc8419082e10341a980fd002a0fec1f787010e0e1c144cf89a90c1216a409d87b10f5a075c3ba87790a6e159404382910872030a384c3c716210fee024804703b60f3c0f980cb02b2101497584af131a0dd44d3836d132625e420b840d06a6006c00a800300020e8c1d3839b131e26a40dc84ab0c1e20a44cd81d70fae02bc40b81710b2615244cf870707f51526487813b002512be2068353003600641b7837306ee290c55b8ac902822b0c383859707de0e8c55984ab157e0fee2f8892487df1f14183892110d107ce1f792e10816101c20181db008e00f400c80170036081408381050092012c1e7864103e625e41048999131a05244cf9307131e15244cd84af07560fec4d4860f03ad12be2f8932f134a145c37486a7095d0fee07e8549002a00f400c80170036011c0258205020e041402481db079e19040f98979131a4b8420383ef260e030c04481d30292267c4cd85f1131e0564001800107f60e741d58997037226a41f083dd105226ac96887d701b2205c4ce81710c3615144d186270ef217822a4c1db008e00f400c801700360814082804900960f3c32081f3002a25e4970840307de04e4104890f265912ae104860d017a075a1f7c03d0032005c00d8205020e041402480470096076c1e7864103e626640ac92e113264cc496880d9133a142c2058407080625e4104898d01fa00541f7898f074612ac4d2884f25f6075c304860d133e4cbc4cd44ab84b64bc437443efa5c2100c0ed8047007a006400b801b040a041c082804900960f3c32081f312f20824999899f07de075c2f386030c1a183c4d1899b13524cd43e18709266e1d9c3cc88fb11fa1fac3f688b1113a15242e284aa87df076c02381f3007a006400b801b040a041c082804900960f3c3209333133e26640ac92e126624b4406c899d0a16102c4bc8209000600040e980bd133617c499a933706f24ce44d583ef0f820c940b788170fae20a40dd86170a8a26842d1862d0cd115162c8851f0c96151499ec8bd267723e445753398a16) (q (ReplayFast.packedGroup 6 0x81406583fb03ce07a406b86110c82163c33085a30b5e16a44e587d7136a0b14104897d13fe28e451a83550f8a1c1c38483ef141a0e6442a497d82d6280c4fe87c506ba1c1c1e78925140217c499089f88faf28ac4da93148c830b144ea87d70a1619043dc89b5041225f44ff8a390f8a1c2450683b307ba27ac210497d82d6280c4be89dd13d71f243a48d4893bb082421083eb07ba281c4fa87db14022766301934892fb0d743e283990782100450288790e0a1fa443483068faf0b1410489b513f60d544ec87d7145e1f143848a0b076610843e5897d146127661f583dd14664cac50549d593e21ee44e5c9f302d627b44dac3e31369190616287cd0ebe1f5c2b4875d0dd60fac1f1874a8c2303541048159040a032c68e89d50a1618442c7864f0cae19842d185af0b52278c4f389e10f8a0d7438383cf124a27942f985f113d227742419335099e133405e86c90466420a308c50b01aa07a40f38205019618444f387c506ba1ee44f1816b13ae272c32087cb13d225f61d3897c8c83082432086689397180c30489e5079e2782320c35d0f8a189c31989e513d61f6c4ec897b059619044e549918fe6240c95147db86ba1f144c847b98a1618b422684f68c23142c06a81e903ce082410280cb0f9a1d7c2b4875d08e61c044f1867f02d64d1c4eb89e50e7227ac3e083cf13c21c6430889e887f7005401e8019002e006c08381050092011c02581f5038e0e1c0f982050196264c1fd829f058a4cc44da89950f72269c2d787d68f73071c10481f5008e04141028019000600043e2835d0e121ee44cb80e50766201421087db0f9620644d48171074e1c142c983ee936b0b1440bc23505611ee61ae87c504121c244cb83b308421f243e589ab13520f4c1d388170f711f5e10487cd0ebe108412d8681077a08ca1fdc159040a03f40658d1d07f64b42308c3a70bda1d8c2a2c7b50f32240c48288f487f7264c56782090a8a269c1ae83fb0b1e193c32b85a9264a267c4d487070782075c49292fb0bcf17c4255899a87f708244c98acf0a8a269c3e2850b0ad226842f3861107f619a2308c35d0f8a18443138633134626ac1eb87d712f6265c4c8c39b0ed221ca4bdc20907660f6c21047d787ae0d743e282cb131e19061d193228ad3142c2b445e7932608245678545134e1f144ca8709132e0d7428589a10b2619044cf8707124a0f3c2f393491345190628582090c1219a4319874902760ecc304820903ae424485d92c1087e02bc11945458a16243c2d7875f08e611c43ae867f0ac611343759347133e268429789a30a3e34cc1e7438782b2081496192c5027e0504099858f0c9e195c2d985a7070e03540f38545058a25ec49486410fae0d541ae8bdc92530f8c11a932d17851f5e32089290fae1f14609816b17b925ee1d983dd26151f5e58887d707362f7438392da92532f5c0b58be88c832ef40b58bc48a8b08145848ba7175224a45cf8bad0e0e0d743e28925079e17c45d58ba3090613c699985dc870f070432041c783ea07cc0258047009204141028017070e0d4c0e384f1136e2af4532836f06ee079c59e899116c913c61a9836d06e60dd44f7899913062e9450e41c7870e0d4c0fa81f3008e012408282050036005c00c803d002a13c40e3898d12f603540f380d7135e26ec1818545073e0ea44da825d13590c0e2858419082a1f1c37389c2838f0d4c10280fd0b620dbc1b48377038e079c06b830314ce3c0c7848c5b8d0608c2533c419082e4a6428584730a1610ec26382310cd218cc316874921210c0e59f8b6f1322299a0e3ca43156e2b2455c83a50f8a071c41a88370fd21fac43c886b08020ca41814ba583ce26461d287c50a8923f606c80d7132113c61c3837306ce0db420a840503e603f40658017003200f400a814d02ae003497480c11e064b8412482b0870f07d40f981590096011c0248107040a005c01e838709e226dc55e8a65258607a42c785ad0b662d7c5b285f50f8a23f2278c38703ea07cc0ac804700920414083820501fa032c00d8017003200f400a92c5131a03540f381e901ae26bc27889ba90ab0f7421047538dda19da278c159258a25ec4c684f1193e328c7818f0919421a0c118822f268e0c7416189c1084217bc1f583dd039227244da88330ed21fcc48187b489e3056496284f10a160f8c4d9816b137e168c2b4c44d08e113c62858159258a25ec987934d136a0e7c0e3883510721fa43f68879117a2154278800d017e03041618ba5076e12ec9a184f489e30564962897b261e4d344da839f0a16053c9a580890ad20b0c5d280b309e2158c4dc87bf0f9a35142fc8401138a1d4c3254569935a032413f84390c0a1a9c26644f18112142c1618ba5076e02cc9a184210aae26e42788d3118b617e42268569137d4d369a6800d04ba02fa9a6c14f010e4d2e2d4850b25ae030421c846aa61f05340ab800d261e0304161843917494d2631386689a3b34744ef53478846142c3138451266a19a424185a908954d163128668a687194c32a8420a68310e430284cea643189c2858d288dd31f3c37452d38c4e34a624184f49a3b036406b92d088a317f42ff844a870f11440fa81f302b2012c0238105040a03f400d8017003200f400a8387001a34744cc80d503ce276c1628d29027a4d1412d4d29801a4c3c5ed89ef1306) (ReplayFast.packedGroup 6 0x274c1cd825d141915a61ba836706da0d4c4f889fb145e28a43e285970e0e1c241f78a0b074609744e845498ace05ac3eb89fb13da280c2cb8707124a142c3e285f10e264b4c4fc43fb86ea0d9c1b685490ad21ee44ff89f314721f1438483fb141915a61ba836706da27c44fd8a2f0f8a1c241fd8a0a8a9316a4304837506ce0db420c820902d627ec4f68a030a1618443348a010c66281c3ed83fb13e915161ba836706da0d4c1028999132626544d387c50e124b7c2a2899f0b2e1c1c1f783a3258d151607e83fb8c12103410481d725d20e66133825d01850e1e1b38355019623f44eb89df070e03540b589db0f72278a1c3c35506ea0db420683531332264c4d38387133e165c38383ef0746263c2f38924870f23f44ef850b06ce0dd420c82090c1216a433485690c661d24304836d081a08240eb90bb212210fc11980af0a910d5620c8353040a0dbc1b9836906ee0d541c381e901ae0e6459e8b4716ca1f143848b5102822d7c2cb870707de0e8c12e8b2c87330ddc1b4837306de10641a985b102820e64285861107f615a45a08b7516e22dcc3e285970e0e17a432043fb82d62d3459d8b4b169e17a42cb870712490e661a98b6f167e2d245b687c50b2e1c1c38483ef16a60e8c12e8b2e870f0ddc1b4837306de0d4c55b8ab915921f14384814125be2b0c2cb870707de0e8c658435586aa2af406a8b3486ab0d5410285b102820e1c06a8b3302d615a459c43878a1618445648ac3158e15a43e283cf15890d561aa80d501ae2cda1aacab501b22b0209fc1c703ea07cc0ac804b008e01240828107040a03f4065801b002e006401e801506aa04fc4c689b701aa079c0f480d7135e26ec1c383990f7e1f2c3e689c7138a052442989bc87330ee44888209073205244de83c50c9e195c2d189bf02d60f3c4d989c107c604e421082c3041213c40eb848b0906030a1c3c15913620e1c3df87cb0f9a271c4c389c4870f26c44db850b07320e1c4de83c50b1e193c2d185af137e27141e7835d0e0e270449285f11a5226e21e2c9bd0a1618442b489c1079e26fa1c3c9b70b520e1a1ccc50b0f8e270c16486e6870f26c44db850b0412056430486690c6618b44e489bf0f8205ac4d983e3070e1084161822d135a0e8c1cc89c506ba4c8a1ccd0830ac61d7a1c3c9b707320ef41e0822d135a271c44f89b90872420a09fc159040a032c96192c5027e05042c7864f0cbe16cc2d38abd167a2d7c5b28b6101ae1c1c3e2835d079e2d744928b630be234a45ad4355838e08240fa81f30096011c0248105020e0814065801b002e006401e8015070e0d5448b899901aa079c0f480d713b6284c16283c50772151421083fb07c627dc0b58a170b42197c32782c504b6089422490bb0ae613da2a2c7bf0f961f3450f8a1d0292214c50a43fb87720b14104842107d60f745108a0907f628740a48a150b2e25f450c86110a1a142450d8a11267e0e7499743fb84b60c843af43c5858a08244f78bdb078a10843df87cb0f9a287c4c38a1c878b2f6c16283b30782287c3e18817157d0d5600a803d0032005c00d8107020a0124023804b03ea071c1c3820903e60564102835507720f140f381e90a8a163c32786570cc2168c2d785a90c3e0b1421083eb07ba0f8c3a487d710aa246451d8a0d12fa0fec51b485587d60f8c3a48a3f077205ac389891507f5187e06a8159040a347448989e313ce27843e283cf10aa27922a2c0d703d2079c10280cb0c3e15143df87cb0f9a052448187b9145e28c451488538b2e214a481c9b50f9a27aa3ebc9fd02d628d22a2c2c50772082421083eb07ba0f8c2a28a3f0fae1ee45198a0b145e0524514859712fa28b430186250cd214444ea8a228faf0ee410482c508420fac1ee83e30a8a28fc3eb850b0c2205243898a391476283451a8a370b2e25f2389c16b13fa0f3c50045458ebe1c8438987010e361ee45188a33141628a43e185448c3f07a406a8159040a032c68e87b913c605244f085910c3e1efc3e587cd13d2279c429c7030be61906325933d0a95187e285861113ca0f3c3e187c513d2279c38d875e878b0ee410482050196243c42982c5136a0f1432786570cc2168c2d785a9084226844d3899f07d61f141e7874913460fee09c820903ae13c485d808925810f1648789b5078a26743dc83fb13d619044d043c5936a265416283c50f7e1f243e587cd135626a44d3861f07a60d6495189030fe621dc20083ab260e263a1e2c2c50772082421083c507d60f744d589970c3e277450289a70292267c2cb89d912fa268c301934492fb1f042f487690f6b192c4be87b4940b1f043af87210e021c6c4cf89a90a8b0e843b285f30a8927761dc8209058a10841f589ab0f8226d44d087130e9205244cf83cf1346180c09c83b904122c4c0eb49d98c3e1f04288899b13ab17c44e5c64b254625f698b88ba90a7243c10280cb1a3a214c32786570b4616bc2d489a1134e267c3e283cf1346215609c8013091613c2429c50b0f72268442a89a70f8a05244cf83cf134618444299327131d215628587cd0ebe1c84308871b133e268c4d487c3079d19064d387c50a1618444d183cf0292267a308c20913b10fee28582090f9a1d7c38987210e3e11cc319844b0c1a19a21aac015007a006400b801b020e04140248047009607d40e3838703e6)))) (q (q (ReplayFast.packedGroup 6 0x198420e84190826102c23988d113a24c2c09389d3134227741908143139a27624eec7cd0f961f24398814513aa276435486ad138e2e724ecc7cf0f961f2462a8969138f269c00949a18cca198423987cf0f9a1f244e389a093af1a645be49d58d0208c24e9c41d0816104c20c930b024e109412d8259064200c43408233002611540c0825f04792746332866108e610943e687cb0cb6194c20f841d0832104c4e8825b064200c434082330e621cac22a85590dd616340938013029a02bc0eb49d18cca198423987cd0f961f244dd89c7139b1aa44e4c9c118ad271e332866108e61f343e48db1190e116c60f89c58d2a2da24e1c7cb0f921f3462b87cf18aa1994330847313831a4c61049bf8d5a2e724b4c7cf0f9225a24ddc7cf0f9a1f244d0cc5316fa1a6460d49698d521abc5cb49178f9a1f2c09d81390e61214e2b1891690a30d143a448158832104c98d47f58fea0862111c7f1102902d63e687c918621f3c61689bb0f9a1f2461887cf185a214405a841d0832096c11188530826107405a829d0f92024401e87cd18621f3c616806900d625a451382050582141c088859f125b0d8c4544851816a214c3e487cd18621f2c61987cf185a196c20f841d0832104c5c686930d2a303c5b5825b00d2018c4b489a1153a075c13fc087018502d63e487cd18621f3c61689bb0f921f3461887cf185a02d4111c693181d02d61118091041e1f243e58c330f9e30b405a803d00d225a410282c10a0e044440687e910a224b45e7821d171a1aac1d5827e925b1f2405a806b144e01a44b487cd18621f2c6198705125902d6111802d0f921f3461887cb186602d43828703179e308c10e81490c3f199420f841d0192031c0428122816b088c0168091041e1f343e48c310f9630cc332841f083a187c4b48123010a02d454e80c70bf60eb410e8bcf06ba26f610092f6936b238c41b40b5844600b442987c90f9630cc3e78c2d016a2e343558dfb0d024a2a30fc8530f921f2c61987cf185a187c10e8b8d0d560c846fd461f8f9e1f246168507058208141118091041e1f3461887cb18661efc5e783a706ba24b4513830710d221ac3f487eb101a21e441b810d080226d430f8a9c936b032c3e687cb0f92107c0a0813f0e622c640f08d44925b1f343e48c310b3e0d743e58c33074e1f3c6168507058208141118091041e1efc329841f08160c1c43487e9101a207c43c810d032e1004065815903ce07ec58c4223841e1f343e48c310f9e30b43498695181e2dac4d88969044608144da821f043a08845e787cd0f9230c41ae87cb18660e9c3e78c2d0d2a2dac3498c0f125a0c1c43487e9103e26f401e806b144e167c0cd49bd8cca1984239844b0ac6380a4dac2230f921f3c61688530f9630cc5c686ab1bf626ae3408321006208ca111c7c90f9a30c43e78c2d0d26303c34a8b6b136225a442987cb18661c143818bcf184608741118b8d134226aa4d8c665083e1074034812490a7214c468c67906a9214e4da82f70f961f3c36b82770f921f346188c33185a1994330865b11a21c0c61189b106aa19b433d85650d26303c234924b1b72214c6b549b18f961f3c14586d691a326d446887cb0f9e1b5c3e487cd186230b44d8821d13771a545b549b591a21f2c3e786d70f921f346188c33185a2f3c4d68705051626c666187cb0f9e1b5c13b8d6706aa007433d8db70d261a544d7c4330fea085a4d6c7cf0f9a1f2c33c872b0ce21b424d5c149153926a641a88f9103d23463e587cf05221b5a36dc7ed11a11b5e36d866b0dad089e20e84131352089c011829c9353199420f841d0026269c10e80710156022c09049a7883a104c043829c9343070413b86ab012e032465d499f8f9e1f343e587c918ae314c5cd86a9017230c24cec25b047526563e687c90e891cc6398866d0e59263e37b8744931b00b400949878046004a4bec0350052096a492c41d0832095c12c8919804e004a48bc67f122b00cc22549138056004a488c0bb0025243e00d8432920704f400948fd822222a640787eb1042066a44fc3a70f39222e47c88f690ab199420f841d01720492429c42f00422234413c7e704351fd642487db9172222a3ebc7f1104d1ee63e487cd17ca1f3c3438be28e27018c00947098ece353230fc5fb039d179e32d841f0826075a2c7c12703ed15a6040847c862b1a0437883148a93149c2a2c005115223343ee43fb8cca1984017802308e50fbe00280590fa20f1647487f4873315fc94743878b8614921aac7cf0f961a7c36843538f9218cc33443038c06075a0fac2cb043a09520f9c1f307420e7453841f394da0eac54941c7909e073a09fc40b0ca607e2024c04b008e01240828107040a032c00d8019007a00540f981f5038e082409f835308320d541c3898d136e035c4dd83030a160e644de83c50b1e193c32b85a30b5e26fc4e2816b079e26cc4e0836513621c1c49285f11372120c99a84cf017a08b4841439992221824206820903ae04ec973438786aa10341a9820501fa032c1b6836706ea0e1c2a281e703d2035c1fd89f7142627bc50e816b0f8a285c55f8549142a165c38383ef07460e9c4e68a1f0956183c1cc45498c5a106410486090b420e64284866887331034104839903ad0fee1ba836706da0d4c1fd85490ad21ee43eb89f31472165c38383ef0746) (q (ReplayFast.packedGroup 6 0xe0c60149ef8f921f3c4f789fd140724bc043926e93f71d842ef8c4893df27f43e487cf02ee28f44978cff13de27ec00987cf0f92194c20f8419081604a40fb8347165228060ae87b893ff10642098129064527f620e8419005a008c12a83fb137527ee0428cd693f31d9c62449ef99fe1f243e78177147a24bc33286610ca6107c20e84190816032c0fd8b2902be057462087b9068e04a40438013005a008c0178255024626ec4b9846b01ae113461a49eb8bee192a47ec20311f9278641088e3101d21c610188e111ca1fac3f7880f10f62094086840103ce065a3f8c6650cb6089c92d86790cfe13320bdc7c90f9a1f3c6298177147a0d8c2cf820301221f2c62a8d11032e1c0c382881f18762f4c3f48149106a26b4556417793c205dc01587cf0f9224bc97341798f961f243e78c550f9a314c38187051876051c5e9417782b21f3c3e487cb18aa1f3462987bf02ee04cc0bd8179025a04bc5948aad18821ee43a4859306b20f446a48df31b4a06ac0d4927b0eaa239c19687f110e121b6482886c93c3107420c841308164c2c01180910f9e1f2449780870026107c3e587c90f9e31543e68c530f7e196c329840b025604dc09a813303ee30ec5e98731155a2ca42f98703074e318c4d68d45107606ac3f78c4911fe277e2ef87610f3120363578dfa83d71f3c3e487cb18aa17ec28287bf0b36080445e864b0c3a310443c880d075a198420c8111021a00f402881eb147a1004961835903021ee2427c7cb0f921f3c62a87bf0cca196c329841f083a10642438091016602c404280ad01122e5c556813f12e613341d582bb040217ec59485050d4e213c62485e10ec21a6c3cd86d311ee19f43f489d984b6203401e8110909f08040d58619109e0732243c7cf0f92199432d841f083a104c2678487011a1214624812103ae04fc61a8973155a2ca406b81ab19a1275e35384d693a70d8c3aa819b11ca27164618824937f023400949b583024b0a4d6c3ad039d26860958532913f1c1444f499f93c236b24cac7cf0f9a1f2c33c87290ce21b4a455c7cf0f9222ac34989d691571f3c3e489c51835214e20e8419260d20460eb814e8fc7192c38bc82111c622fa33ac7ed10210a86211867b1229089e38b8679044e370411387170cf219b43f1924b1bf9089e38b8679044e19d43e587cd0e620c8442989a1004a00f405a87c90ca6107c20e8413081625a413b89c7053a269c0938917026a024406081f7133e21040ff88ab0d520a845208ab1187a16641b1819b0bf220844da81c891571f3c3e587c918aa30ec5568a3d0bee165c1d6836310b7066c4d481ce854307fc05a89690f961f243548a41156230f42cc8363033606a440e8c090fe6097442d8baf056e0f5415048418f9e1f2c3e48b2b0d522ca23f1c7170cf219b433582270f961f34398831705ee1f246f28d991bfa1d0c3a28567064a0b6c43287e31156149c2db878513b237fa38bc2270f961f343e787290ce21bac36887171bf91f4e20f928f031a03b409f47178f9e1f2c11387cd0e5219c436886ef0dda1bac33a87310642214c4ef80b48ceb1f343e5866f0cea1ca2113c0b50f9e1f2c3e48227084a19bc339892f12621b443548dc0844f23444d68227132a156429c88531342009405a87cd0f961f2420e841313de25a413b871713d2271c4d3829d024e245c09e813701821cac089899f0cd6274c3a187450ace1f4c03992370922375c24f8db48fa70c9405a896904ee19943298419081608fc0348bc308a626fc13a84f506f2124c2db89eb0a4249ac4518d530fa621049298d9093d7102c329841f03ee1f3c3e48d091a6a339c34981db1651274e33086530832102c1a5858d047601a422a4717816a214c4d08227132a26b44f789690ab2009433286610ca6107420986710dd61bb438b89f9138e269c14e8127122e274c060858d08ea044c4f549f9849627524f7c5590a7237946cc89ef1bfa27d63e687cb0f921bac3a187450e56159c19282f713e3148c93482da93df15646f28d990a721f343e587c90cd619b469c8dfd0e861d142b383250a4622ac3f1886505be0de41c187871bfd27963e687c913c926b64ca88531342009405a83150de20c5c09482f1135a271c19e89691bf9265642989a1004a02d44ca8315062e04a44d689c712d235fa4cac9950dd6362a4cac22713ce26546c549eb89ea4a3a4f4c7cd0f960c84340872a93cf1f343e4841908160d1c1a486eb13cb161c3a1422790a619943308469044d278e20e8413053a269c06049dd833a049c0c7422790a6268405a87cd0f96234411389dd0d021cac3758dcc93bb02d446889dd0ab2214c4d088d1016a089c4f1866d0cd600943e687cb0f921984329841d0832102c4d380130252049c09b858b00e61d0c12b834b047a09743c389d31b72127c6e049e390a602d43e687cb0e5619c437586ed1b82277e4b489a713a6127c6dc4227827a089c4eec9691b81214e2118852934302d43e787cd0f921994330841d0832268423589dd13c2306c60f89df135a0c8412d89c493bf1984332846b13bd278622d8c7e93bf26fc6e049dd934236b24dfc7cf0f961f2461086a9183525a63e787cb0f9225a44df8c5493b3171c69c49d38cb6194c2ef84931bb927463e687cb0de20c5c39549cd824a25ca4d0c425016a1f343e587c90cca) (ReplayFast.packedGroup 6 0x1ca209dc1790f921f343e78c530f7e1d52083c0a90f921f3c332841f083a041c4b9819d0249041e3e487cd0f9e314c09d8c410b2622f441e87cb18aa17ec10080a90f7e05dc1f983590f7205f40ce8b290c3a192c0f78107020631a20bbc8df0f921f3c3e68c53027631042c987bf02f21d5209dc7c90f9e04145e988790f9631541d6820101521f3462987bf0cca107c20e817f03022ca43dc835907a210040ce812512e60af415d8b7d10a62e5a082c879107a207c3e587c90f9e31541d6820101521f3462987bf0cca107c20e870506ba04ec51e81770c76164c2cb859b188230ec60d8137030605fc0c08b290f720f4420081ef019604844b9817b0209060e05487cf0f9224bc6888145044e158c0c1417b8f9e1f24330841907ea0af40808b7d03de01ac594817f258504163e487cf0f9a314c0bb859b1836164c620863b103e04ec51e835d10f220f43e58c55075a080405487bf193a05fc0c08b290f720f4420081ef057a04145be806b18d105de3e487cd0f9e314c40f813b147a22f40bb87cb0f921f3c62a87cd18a61c1417b80a9125e107420c8413081605ec9858d11004a1cc41138563026e060e243801282f71f243e687cf18a60d743e58c550e0a0bdc1d685fb04020704054892f0f7e199432d8653083e107420c819d024e04944b98099016a05ec60d88ab0a0a096c325820f006249940098307090e21ac2ab87eb106e23ec0e587990b8227ea0bdc6650cc211cc019843902a905de3e487cd0f9e314c1ae87cb18aa1c141d685fb0152107420c8c9d137a06741078c6904b6090c5be413b86ba08042cf819681531f2c3e487cf18aa1f34629809102ee28f4101859f06c604ec508813b0f961f243e78c550f9a314c0548bd30e0a0fec49781830026049c48b8d1082771f2c3e487cf18aa1f3462980a917a61c140bb8a3d06c6167c04887bf0eaa237c3f4883502f604ec556417b840617ec4d6413b8f921f343e78c5302ee28f41b1859f0f7e1f2c62a80a917a61c14205817b0eaa237c3f488f710d20e9c1fd892f08260c140c18013122e04ec6a28c3b0be61e643b083831409060e3e587c90f9e31543e68c5301522f4c38280af01622e5c36b80b5044e20320bdc7cf0f9205dc51e81831652057c62081590f9631543e68c5301522f4c38283fb13de24bc3308653015a163409886fd0026022496c8aad015e02c45cb86d70fe2203405a414983561c22056c7cd0f920cf44c740a9815a0fec3e487cd0f9e314c0bb8a3d06c6167c10180910f963154497812906260524009808502f6066c40f88210fd21fac41a880f135a2ab405780a901622e5c4b980b50576140c088417b8f9e1f24332841f083a106401e825b02462df40278972815b02b41fd8419082609ec0bd83230d060ae20bdc9ef0f9e1f240568665137619840f58471047208ec13d8b7d03062ca43e68c5302ee28f41b1859f04061f2c62a87bf0832102c380867f02f6083c0c3834b0dd61d0c3aa8729089a238421c8c350fd602d431084fb117e27aa0c3c7c90f9a1f3c6298177147a0d8c2cf8203125e05640c38973009e0af40cc82451046234c42641878cca107c20e8123140e499c0c3928e82f705ec50d42b9851208ba13dc0ad13761994330847303d700f40f5870104f50ace101885a84f71f243e687cf18a605dc51e859f04061efc4e941eb8f921f3c0568b7d0f9a314c0bb8a3d06c6167c101841908260c8c107819b10460a243f68b97109a0ae412241498f961f243e78c550bf617cc5568149187505ee1fd87c90f9e280a056c7c90f9e060c59489ef0f9a314c0bb8a3d06c6167c10187cb18aa1efc20c8a1f25fe2e5c1d580ad02b2049c0cb818b104208d43f58bb910f60f541598400815b1f243e78419143e4bfc5cb89ef08260c8c125820f03062ca40bb8a3d0f9631544cf80ad187617cc0bd827b140102b63e587c90f9e31545cb83ab07f6060c5948177147a080c048892f0f9a314c09e814900262ab430f80ad0bf6073c21c8973106a306c15d88f903d5267e3e487cf172e1f2c62a892f0f9a314c33286610cb610642058473142a306c381899f187611542298565142615f41a54a1f8f921f3c3e68c5302ee28f42cf82030f7e107420c87010642274c50ec03d04b5286e3e487cf03062ca40bb8a3d0f9a1f2c20c840b0cfe205439486eb06961ee40ae8d1494331f343e49338942f1f343e585550dde1ca213dc7cb0f921f3c62a83ab03062ca44f787cd18a605dc51e8363040602443df823517720f54159827a942b1f2c3e487cf18aa2e5c1d58183165227bc3e68c5302ee28f41b1859f040624bc3df86650cc211cc60d899f08a6284c11a8bb907aa0acc200887b0fd623843aa4a138f961f243e78c550756060c59489ef0f9a314c0bb8a3d06c6167c10187bf0f7208f40ae83d1140e25cc15d8051141710040cc887b1413238c4104a078cca107c20e80eb02450fee20e841907f5060e3e787c9125e28240c189130ca6107c205812d03ed060e50487cf0f9224bc20e84190816281c505834b0306004c1fdc02d00460fec12d89ba9417281c4f78653083e102c1a281f6940f28244f787c90f9e24bc5038013005a008c5054a11955a17ec4d689a9032d283643d84009417107420c899c9413107c042813e940f194c20f840b0b1d28161cb8c0293fb))) (q (ReplayFast.packedGroup 6 0x6ac30c8ca302f628f43e487cd0f9e314c1b1859f0f9631541d685fb040202a43df8665083e10740e588350fd2207c45e819b0c9600f408489cc82f71f243e7840b0ca604140ac841f03ee2ca430c81ab0f9631541d685fb040202a43df86650cb6104c0bc81cb1a8a20cc41d82270fe61fbc45b88ff0b961e743b087670d4e300c26b83970cfe27420bbc7cb0f921f3c62a83ad0bf6080405487bf0cca196c0bd8355147a05e40e58d451076089c3f788ff0f3a05dc4eb435582f61f243e7840b0ca604140ac841f03ee2ca43e58c550f9a314c330865b02be057462087b906aa0d6461d85290bbe1634350873f0f0d0d661b1859f075a17ec10087bf0e06072c490883486ab04143e487cf0816194c0ac841f03ee2ca40ae815f0f9a314c2cf817b0b6e1f2c62a83ad0bf608041bc86a5057230ec3818d4503961cc418b88371a4a1fac93581879162151a0bdc7c90f9e24bc0c3808f02f6004a15cc7c90f9e102c329810502b2107c0fb8b290f96315449787cd18a61efc330865b0b3e0d8c0af815d18821ee4294858d0bbe1cfc3b0867705721c04382856517a61a0c170881485730eb42fd82b8830f1f243e7840b0ca604140ac841f03ee2ca40d48c0303be1f2c62a83ad0bf61f3462987bf082604a41cb8761030e30ec09e813717a628f4382835d0b3e0ae63cc81cd924223da0c3c7cb0f921f3c62a83ad0bf6080405487cd18a61efc332841f083a1c0c2cb879911ee23ec47f87e90fd61fbc40f88bd116220ec325854b135a129405a8483186a13fc27e8973183604944d88067007a2df451e8361033505ee3e487cf0816194c0828159083e07dc59481df03ba061c61d87c90f9a1f3c6298597020a05643e58c55075a17ec10080a90f7e199420f841d0832104c2058025024a4c2c0bd8973147a1fa41b1881f10f222f40cd84010216192a0c3c7c90f9e102c3298159083e07dc59480a90f9a1f2c33286610cb605140a58033147a057c62085290bbe16342b286f3044e1cac0c1c67909ad05de1d685fb0f7e196c32987010cfe285c4ef41058f961f243e78c55075a17ec49787cd18a61efc08287e911ee060c0bb86a7113e1e743cd8bd30e021c0c4ff8c3b029607345cb80130ec21f2c3e487cf18aa196c329808f04c2061a0e6c7cb0f921f3c62a85fb040204143f4883503061efc3e68c5311ee05dc353889f17a60eb43ce8701135a1c0c61d814b13fe02a44978665083e107404b835882ef04143f4883502ee0ae43e487cf0152104c20e8183053a2e5c32d8665039a134c20f809704f225cc09086a5011e09c41558d5085731f243e780a9082610740c1829d172e196c33281cd09a604143f488f70f9631541d685fb125e1f3462987bf083e227c65d879d17a6025c380808f13fe25cc9448124839b060c05487cf0f92107420980b5039a0a745cb8969013e32ea0e6c0b5030604143f488f7106a1f2c3e487cf18aa0eb42fd8201015224bc3e68c530f7e199420f841d0d4e234444f879d17a61c0c4ff8c3b02960ae44d64183839a19f40c18354830f300c2f089f883071f3c3e487cb18aa1f3462983ad020a1fa447b85fb0f7e0734353879d0e0630ec44f8bd3030e060c01380a9125e10e42438902839b061c08287e9115e1f2c3e487cf18aa17ec05487cd18a6199432d81cd09ae10ac21c8c3b0e064c7a1fdc08f00250ae604c8358839b1f243e787cb18aa1f3462981cd0e0a2f4c0c181050fd20ae405a8027106a17ec10080a9125e199420f841d135a026409e835992e60484183c08b0025073608287e911ee20d43e587c90f9e31541d685fb0f7e1e6418387610f961f243e78c55075a17ec10080a90826102c0e68cc3062a0e5c4fe8cac860f1f243e780b5030e02a43e68c53013225cc4d8868f16f90ae605a88f70f961f243e78c55075a17ec3e68c530f7e30ec38185970f3a22bc41a85fb040226b4253854a830f060c01381050fd223dc45787cb0f921f3c62a83ad0bf602a449787cd18a61efc332865b1836166c0c38c3b0e061e74353827b09ae02d4216854a84f71a0c224424589a625a405a41878306009c10781050fd221a441a87cb0f921f3c62a83ad0bf60804054892f0f9a314c332841f083a26b40f58bd3030e25cc0908245049604f40458924848b051c03941878f9e1f2407e8097030e2e5a0f5c70506ba0c1a0c3c027043a01c20c1c1050fd220d43e587c90f9e31542fd820101521f346298665083e1074092897303061c145e989ad012e2e5c10e89bb01521f243e78665083a107c09289730f9631542fd8201020a1fa441a89ad013202d40bd8c3b0cc24b920c1c7cf0f9204143f4817b187623dc41a87cb18aa0eb42fd87bf0f321e7435387610f921f3c332841d083e02a409289730f9631541d685fb0402196c32989ad0396026405a84d70ac6155c2ef8def0b8e31220bdc7c90f9e199420e841f015204944b988f7115e20d43e58c55075a17ec10087cd18a61efc32d87030b2e1e7435389ad0a96026421584d7016905de3e487cf0f96315409dc3ad0bf6041e10081ce820b1f243e782010f9a314c40f8105147a167c1b18196820b1f243e7810517a6237c49787cd18a61f2c20e84190826102c083930b026a05e401281471a2230ec18b82270b2e04ec1b0835916fa1ee4035834b1836004c375884f0cfe) (q (ReplayFast.packedGroup 6 0x163e05980b50f9a13ec3e587290e6227443e48931028607260e48a40828704d40a180128393194c33086ef0dd616243e587c91262107c2058195017a2cac0e4835d8b1e004a0e4c033004a270a05ec1d90e12049c0c640b3844e1c043e587c90f9a315c49880a9083e194c2058091005602cc05c80bd12ee2ac41608507039212ec009812b0252049c0fb8b2b0e121bac1ae8c3d0e5a165c09a8a4106c6270c01e88fc86bb02a428382c10f961f243e68c570f7e04f409b8bd514820d741d2859f10e21d521d5c72b02961ca20e4c7c90f96089c05c8977017a2ac4059802b012207243e687cb0cca196c14d8321099a158c39841c98152141c16082050f961f243e68c571262107c32d8653083a106420580130256049c2ee81f7189e2cac2f781ab039220d434a88f913b22e020a4c0b5010e109438080b5005602443e587c90f7e196c329841f0826102c0098917025604a409380bf03ee187c1d58b9d14e60eb410085fb039e20ec3f788ff0f321d841cb85df02910eae2058653083e07dc05a809101521f2c3e483ab0d562ac459587090dd6172a384c7cb0f9219843298419081616341a58c430f7205ac68a45cb8f961f242058653083e07dc05486ab16561f34113865b0e8a1d0c19289e70ace1e0c2e58d351a1206ac0ed8c4f0e12339a3c1c7cb0f92102c329841f03ee02a43558b2b0cb6349468181ab03b6313c66d87098bba120c310c2ab01f5172e2e58d3c8757102c329841f03ee1f343e587c91bfa34e46cc8de50dd61d143a183250ace0eac5588b2b0b9706ac0d4926a87570eac2e5461f8f9a1f2c33c8995062a052c338872a8b971c043df8dfd18c21bac4f482630f9a1f2455780a9083a106434a869314d62a64034825a84c717ec4d682630f39166e2bf818c8b2702a43e587c90d56025c55844fd884a00a42308446887b19fc50b417b8f961f240bd8c4286b31bac4fa85390e51098e47f8245918620ea0c2c6eb0ced05ee0b28d14816b1094209840b016a06141cb86f102f5061605a84250dda05ee0bd8226829704f40a5801282f7199432d810502f6134c26b86a5030719fc33b410589f6098c33b40b58cb6104c20f81d7016a1f240c18105048a19c43758275044e06146a481cd839a2aac54a81b714c1061621286650cb6194c20f840b03ee04fc078835908ae114c2678185087a004a0e6c1cd160a06ac5ff42458cb6199427e869f0d4a091227ec0b5084a09cc33b84fb883a104c252c6810cf20a720c1c7cb0f921bb43518786820b02d4332865b0ca617842ef86a50dde09cc08284a50cfe060a252c65b0ca6178435285df0dde121e2128676820b1094949810486b310943e687cb0cca196c274848f092a19ac338869d08a61ca41aac43909ad02d604580b482131f2c3e4810882931f2c3e48b9d15aa2e4c0a48b84862b1f3c3e58354816b02d4047831486ab19e436943158cca196c0bd824589a6089a0bdc7cf0f9619e434f86d2816b107c09f8665083a048432d841303ae001c05487cd0f921064047826102f602d414e81050cf2133c50b825705720c541228aaf0d2a29aa18ac0a90f9a1f244ba869512ad0ae62308070848b196c32985dd083e04fc3e481eb039a328c66880ff18e107ae05487cd0f92301c34a8b58839b06c40d48b26816b199432d83150516279c26980b5039a28646fe41cd8cb6104c20f81d701521f2c3e486a903d6210455881a9181105ee04786530cca097c27a8265084a08f422b83250ace05ec33f8a170cee1bb43788d3d1c16367491e8deb030f0e0c935417b8cca196c2678226820b107420988d1053902a63e787c90cb6107c20980a9020a075c556417988c201ba084c69b0f15041605487cb0f921f3c62a87cd18a6199420f841d0832104c205810502b205e4092930b12e628f408480b5013231a40278b7d044e330c3828bd310a61b5c4b48cba82131f243e687cf18a610742058413083204140ac8179261628f41b1859f0cca107c054812512e604243e58c55075a17ec0c3870318760ae49a08c1b00a205ea0c3c1870cca02a4084865b099e00cc3e487cf083a102c2098419020a05640bc930b147a107c09289730382323c6618051009e025c60d8b7d172e4d044298156830f199405481090cb6134c35387c90f9a1f3c629841d0816104c20c810502b205e49858a3d06c6167c3e58c55075a17ec3df8701039a1e720bcc7c90f9e00f40c38c3b02f228f43e58c550bf60eb415c87cd18a6167c1aa41eb9a5e128c651417b840205ea0bcc2b902121f2c3e487cf18aa0eb42fd820101521f3462987bf0cca196c20e841302f2051c5e981cb106e20ec3f587ef10d623fc0f5879d041e1a9c14e824485730424082815901521f3c3e486650cb6194c20f840b03ee2ca40d481ab180631242f085dd0f061e0415c8a3d02f21fc42ab8cc31b6e376c26784a10169061e084810502b21f2c3e487cf18aa0eb42fd87cd18a61efc32d8653083e102c381859706b207dc59481ab189217842ee87610a3a1e6447d87eb030d0d663e487cd0f9e314c2cb87cb18aa1c0c08483ad0bf6080405487bf0cca196c0e5883710761fac3f788b111fe152c3ce842b099e02d411384a719850d56100836302f7066c4d481ca82ef0094009410988ea04140ac80a90f9e1f24329841f081607dc59481771892) (ReplayFast.packedGroup 6 0x2e0c3b28b908e2f34f42e48e0a81bb1c5c4a880dd12b91c5e06b80d915b91c566138c250d562e22384c1db00760394002925510091c1e100835f0335190e02882bb012e23f230fc7150e4619da30ec2cd0241179e31487bc88df068c0a9446d88da197c23745cb87821eba2cbc5110bfe19a2280c51902410ade15b86e088af1c9c30387ac88931f2c1b8871b0eb5055e1d6879a82a3055c0048150887b19ec225441f8b4618b42858668839f081404c85f9039d0afe10083a9012e073a0a1c005250606e205bc6ef085204ac2ac8534816b0d8c2cf864b0e2e065a059c089091d01963e487cb057e290405a80b7011602cc3e68c571262107c329840b004a06740a1801317aa04dc61e81f70e0e361c155823900ca03ca15fc0b5016e00f406587cb0f921f3462b80a904060d8c2cf819b1042238c40786930d2a30845c082bf00d225dc283810e816f02dc4e1435d8de61e1a05bc0b501961f2c3e487cd18ae02a43328661016e0d7461e85970d261a546108b8108e201a4035803d057e25dc52082050a0e24b408743618066004a1aec0b7016a032c3e587c90f9a315c05486650cc21a4c34a8c21170211c421c8069007a0afc0358c3312ee2904280820506c6167c454810e844f1114224867b09a502de3e587c90f9a315c05480b71381069e1558274816f02d43e587c90f9a315c49880a908c202dc01a869517020c1c0068419083a096405a87cb0f92107c33086530816049c0fb81a7165629040ff85cb089a188205bc7cb0f921f3462b80a9083a106412d843c816b1f2c3e487cd18ae02a420e8419044e02dc05a86930d2a30845c081c988c2096a05ac0b5044e07241e78cf4839302d466f80b319e21f2c3e486610cb6179c673417f80564b9a05ac35d016e089c3e587c90f9a315c054841f0ca6107420c840b0d2a2e0412d806900d625dc520817f03f62cac06a80d7177630dc91c844d016905fe05b841d0832096c03182270f921f2c034897700d624c420f86530816049c00987092472072422687d2816f1f2c3e487cd18ae02a44e0817f0f961f2420e80b70f9a315c054841904b210f20bfc41f044e194c205817f089a07e43e587c90c3a049c332841d083e02dc09189770f9a315c0548b2b03260d1467a80d5177608d421e417f844e0d8430e87c90f96199420e841f016e048c4bb8931186e115c0bf85871656035c67a43618f961f2430e812706c2199420e841f016e048c4bb82270ca6102c5208051009e30845c0861f0c8611340e482350e1307e40c54643824e107c329840b03f2063230fc7c90f96199420e841f016e048c4bb8361009e2e0420c82588c3b0d843e487cb0cca107420f80b7024625dc1028031044e24c433086530832102c0d381fb14822cac028804f18422e042e5844d186e072406b8ccd02ba2f9c5e181290626004c13389288b971f2c3e487cd18ae167c1b18c4302be18740cb881d0adb241445a856c86c302dc11387cb0f921f3462b841f0cc210642e581a71482167c1b183608bcf15942a18c3c8b971f2c3e487cd18ae02a420e84190d2a2e0464982590b0e21421b0c0a90f921f2c332841d083e02dc09189770a0e0b0401887cd18ae065447e86930d2a270c61083611701164e34f84fa8b1f1a9493640b78f961f243e68c5701520d7405b8069087b1a545c040b781661f2c3e487cd18ae02a434a8b810496361c3e487cb06ba1f3462b80a90d2a2e040358a4112ee08141138461016e0afc01e87bf0ea21d3c0cd88fd104a230c46a843d0dc113ee33e9270887b02443e587c90cca196c35385e709ae2ac404c8c32879f1bd492543ab89760224060413f883e04fa113c22706bb02a43e587c90f9a2722113c665044e198423842278f961f243e68c57015200f4349869518422e0415f806b00d229044bb83630b3e141c47e87c90f9602a43e68c570d26308434a8b8100d225dc1ae824b044d0d8604880a90a0e1f2c3e487cd18ae29042cf836304061efc0cd88251186235437085e71562164c04c8b9d1866087421c836086bb024405487c90f961f3462b869318421a545c0806912ee01ac03186650cc211a4059841f0cb6104c1ae836113fe20421b0c5e702ad0d7604887cb0f92107c32d8413087230cc04c81d7156102de01e87cb0f921f3462b80a9083e199420e86430c7e141c2808977186604840348067017202dc0488b8114822e74558836107520aca15fc0a90f961f2415f82c1170201a44bb42278cca194c20e840b09ee0ac40e4c7cb0f9230dc5dd80d919d905264618812817b0b04283810c81671f2c3e487cd18ae02a433286610166052405e867f039102f63e587c9016602f40a487cd18ae02a43328661039311a44e0417b872e09ca05ec0b302921f2c3e480a90f9a1efc330865b0ca610ac21e8563187a265439486ed0dd6177c2c48c4f1886147c6e08c5f0dba0f3a05acbe70e9205ea059c0b309f6274411387cb0f9224c43e6841f0cca198432d8653081602d42c785590ac6133c04783ab0dd6162405e8b2b06ba1f2c3e687c9126202cc27d822713a2199432d858f0ac6133c04783ab016a05140e440bd8f961f244988709017a049c923458f816613ec3e687cb0f92107c332865b0ca61074209840b0e521bbc2c7808f0116098412f85dd03ae04840fc81cd177625dc59580d519a1))))) (q (q (q (ReplayFast.packedGroup 6 0x2ce634e8490966f0dac3ae4b3583ae0ee40a94b338c120ecc0eb4b2f8bfa1782596c0f116312cae37d812906260bca594c035088d2c661f481f8962716a42d0844e9623337466f8668961303ec07a8ad5858e0492474c29f11d12b3e1f1834a9593116422a4ac58f322b0e4458f569583127c21b847f0a7216dc29a4abf864a08ea55cc31314212ade00f8a18956b0924197823a956318d40fc4aaf80762862556c7dd105a06ea420c37510812aae0fb80fa953b0edc161842095331e3c3c3860114252a5665c8cb7084129ce69a8d31084129c62a1871094d7128c24f8f2e94cf127c519c54313a728cc443884b08fa13644e9928e94c30b3c3744a41833a054a51fc60509a528f628684529477116c47b4a39909611fa51bc36d04b128d62db8524946710bc22c845513a7159c4e947778eee1cba518c5670a4528be2918a2d88b228ae2b384549453142427a4a27892e112a511c13105e9288600d8e74943f4be411b4a1b803600e43ec4a198fb2273442589fa942f0b7c064c8630fb903160648007018927d637c85350a6615bc4fa45e78f1a1e1c1f385e6942b1e3c3c283b50f61284e1dd87b0942304c4179435188c211521a6c351080a0d32503c5b70a6a281629c8a0392ea10da500c12b0aa614d24ffc6f90256155c41d8535088a15bc22e89f493fb10cc4fdc8c508f927e64ef853493eb173c2ea866893df00bc22349eb8f1a1ec420187bc93d315544f3c53313bf002422549d98df214da4ebc8850865274e29188a71146212c442847d118a10ba4e8c45908a527364ba843293930bdc16d49c389024ae429249c1806e151246ac5c511a926f629c852493774a3c22a84d908b2494423e49b180521184559478b88ba114a3c4c78b0ce21e22466c019119926b69398526935320fc20049a1833a267e0128072932b493423e498f80420064745497786020b6a4bac885000925ce089807092d30c944aec23f0475255e22d8e6a9263092c116417382e6206c3ee492f806e1f82496c7e110ca0b6a494c36706952496341889a9243145409149158b66054a487c31d046524163b786769207091c11c48f9898e112a47bc49f121d23be07f80a491d7090c00c821691d30c9411e48e39102238624088dd8ace236626c928e91af1714229845509b2159c46ac48125722202469c4d910961202466c0390fc1232693a8848918b1164461c4d908a522fe01b80ff002e1f643fe80a4917b0c0445dc2db1173498c10d48b7867608f245ac01d042d060e21186ed030522c62128882915f150c29148ab833a053a454c8c11215227e341844a913b1a0c01a844a913700d411948838dda4a4a440c5c50a4d190e2ff85de828b049c0a241c78402071a113c5050c85080e2118226816b080c05a42638402098a43fc3a5137921f6214933290f70804950487984024ac2383c5990e0d0ade3e382b688df009423742b980520ae20abc7c302ad21de3e2889e90eb0db4979487186ce2f0a0e5c20103951ede3e087b68f671f043d947558f8a1d523cbc7c30f2d04461028110821b0814086419b8406066a0cbc203032d066610181988f331f0c3cc479d8f861e723cac7c30f291e6e3e1879a8dc31f1c37048599106216241fc8c3107d1f9643a87e490cf21d4433483190ea20c2400c87510011fe643a87f8905f22e441747ff91721ffa435c8d3113921a647c889a90b7233446c482d919a20b2429c8dd11911ff646e87fc8fef23ac3fb485191d2235a325c8c50c95213e45e864a909b22ec325440190fe10023e8c87d080100163e880048fcb1f9400247d58faa00120f6c1ff03d9043e102810e83df07fc0f745e78f92179a22bc7cb08ad21063e692948b971f2c2e5461d841a1872280c20d0a010eae01783aa84f700d413d40b3884e02ca21ec423087902f610280bc907b108c48a483b88522682228c42308a10c0e104830283eb0db40fa4835805a4a5a412c36d25fd208e01892d4824b0834092411f841a047a08ec20d0239048e1068122888f108c2234121841a04820ebc20903ad1246213849083f7081c0fd41f7840e07da373c7cf0dcd1b963e786e48dc71f3c371444588461112225c423089514ce21485328a6310a4298452f885214ba221c42308851156212845488a710942294535885214d229bc4290a6d1236213848c892b109c24a448f884e123a249c42709251ec63e587b08ebf1f343af47bd8f921ef23aec7cd0eb91d6e3e6875a8eb31f343ac41f9840e07e23ddc7c90f751ebe3e587ae8f5b1f2c3d647ab8f961eaa404c087101112ae1de84aa9043023c95548158f221e32409c4010c963044440481190ee1002407c4011106220227cc11301e513ce27c865109e51c2603f8708901b0c9416f4621811618820d3c08b034d1efe35187be90131a7c14882728fbb1f740024805855608f21aec7cb0f920d723f9c0ff01c51fc618082148fdf01fc01087088fdb21d440447eb80fe007c38447bf8f961f2437d87be89f7199432d84fb0512135a3f4c7cb0f9217643c247d3919a23ba0a2c013028a063202fc05f04b51efe1ca878681531f343e480a9189a1a545bc47838f9e1f2c0548c470eca2fe2396c25d0da51c5e32d86530bc21f3c3e58df91bae1c5c39687148ea31f3c3e687cb18a22dec34c8c188e9f1da43b380648e5b32fc2518df88e57) (q (ReplayFast.packedGroup 6 0x104c1a38b6116ca2da49358ce716c629ca5b4cd2516c6336a5b2c4e90c412d8e0ed803b00fe06fc660817496c334249358d0296bf19b44f28dc896bb25bc6e44b5b80fe00ec9404b0595f62bb40b289968fdf1d8c58244fb8cd6019420e841316a613ec14f829d1ac612ec3f78db489f719ac34184fa96b301fc4e64b57811e09ca5a9c08f04e92d3e04484bb09212d3626b84929697381c1e78dea96831f3c3e58c0b0d56303259ecd211af635dc46bc08311ad2cc6144802d045d1fa63f492b493a30c9440249af8832102c1e7857f069525f63328653055613d2489c033088d2346013824b00e5164e0138592917f109495a472d8ace149a084c41d083225f2082c021086d01966e486650212041432984f50e5a01923a8c4590f9a1f2c3a886970d262dfa084c9d10211164e125822e856f00844d741c98522133a084c10500ca1f3c3e687cb0f92199432d8e071b921a7c2c983cf135a0424489880903920adc26786d10cda1d0c3a28567247202a46f08d6d1bee36f466480210a861284219927d0a450ade0e487011226202434f81051c0e26b40848dc9084a164c3e787cd0f961f2433d86d30cee09dc37b82b7015237846d48d6d19920c0445f807d003a118410d88bb192a212419288cd0e92161c68c42b78b26372408280650cca194c20e841904ae096c15584610e9d072648988090d3e041470389ad0212372421285930cca196c20e841911a2133c33d86770dd6384c15b81c90151234603287cf0f9a1f2c3e486d111a219b47098745247202a2489c69f020a381c4d6810900ca1f3c3e687cb0f92199432d84130816097413386d70da619b433d8745099e0e5c1738dc9084a244a4d6cdc9079e196c32985dc917f0b543e787cd0832104c1918d6d06022f2459e8695178d1d3e27a84528e07008492841eb8cf219da054c70303d61d3c054482782520e5a3c1c7cf0f962cc434a8b948e071f3c3e687cb0e061d3c3b18c01180a1a545ab47038f961e0c381869516ee1d945aa47038f9a1f2c625876517f5163e3308653026204b42c642b78cf601943e787cb0d3e163c369825d056d163e33d84250ec2041403287cf0f96196c329869f0cee1b4c12e858f0bb614ac22a42b78e9e1f2c3e482b68b1f1f2c3e48beb182e1d9460a42b797de1d8c5f641059b92163c6da81050e02163c3e787cd0cc2196c15b8e07079e159434686891bd6150c61c42b7820a1a743e787cd0f961f2415b86d70da6125c260866d1b06381c05683cf0e861d142b38325011e09cc1bc83150b6e1e1465f8deb1b3a382c00f8702862b360c70380ad1bd649ac6ce42b78f9a1f2418a866d1c0e1d1419281051b0602b433e8277052232fc6b182b71b391fa63798e06862b09dc34e87cb0f9e1b442608065020a164c18a872d8556360a18ac497083a102c18a82b086bb08fc9294315997e381c6b1801f015a10cc6ce888d0602209a082c1051c060c543b0872d0dde1a743e587cf0cf21b44329864310410c5634e87cb0f9e19e436884c1092e0c5413b858f084e019414f84d9090a37242748cbf1b6a33b400f8079117e322c0128013024e34f43848d0c820b1a7421387cf0f960d7433c83150da213040828e0a8e5b1a7433c84270ced04163e587c90dda04143c3435d8d3a1f343e587c91c26383c379874506ba1e143f48743064a0de42db8def0ace49ac6c3833d1b45042603287cf0f961f243c281090cda1cb24c8c9ad111125c6212817692db49d43ed897080cb25b4047869d1b921094032867704e21b3424985b704ee09d448481050b26163c6da8d631c0600845a0821710921f6c93a896f1bd625c62a184350a4328b4290496f879e381a4b6c0651b9210943e787cb0cca196c329869f0b2619dc33d86791212133c36b8277197e375c6da8d631c06007c2508b41042e21243ed8433086e116422d8543191637ac012812b08a60c1c27a49098d3e0a4499448ef826214da467c67d0ced2156445884e8e7f1cfc5a547b980f223ba37fc4550e7e2d2c2bf86fe856f007c45e40f980f222fa032cdc90cda1f2c3e786710da201946eb858f1b6a130465f801f01f20adc6ce84971c0e0f3c37986eb1bd6382c70187038a8610dc446888910ce49cc16f874f0a490ade37b8e0680cb019407cc325047a360a032c4751b921a9c3e787cd0cb6194c70383cf0de61bdc3758deb1c16176c6ce8e030b862d3c07c806507ae0adc3b28b4d24d6311430d850712124a8a15bc3d70f9e1f2c5f08c470e7e141c61f82b70c36264446740658f9a1f240328c4d0e0a1c0c93b82da81f3372470383cf1bd61bcc70585c30cb611d432985db0f9e1f2c33686710da61b443e4866501f225c442a87b881f3372433687cb0f9e19c436886d308ea381c1e78deb0de6382c2e1896f0dee36743758e030cb6194c2ed84970f9a1d945a682df12da2194942889701f22d4626c847892df196c1e786530de6176c3e5866512de2f8442ac85501721cfc1a884ce969f1f343e587c9176e2ecc5da8b4d8eca49ea5a5c6610ca61064205834b0dfa163207ccdc90f9e1f2c33686710da61b44229928f1b0608f411c80f900d2215207cc653081603e40c481f692130adc36d89089693092c11c4b41847e08e46c14b3f8d3a022426084908b1f19ec2c74b3b883a106412d8023022601bc06081330025) (ReplayFast.packedGroup 6 0x1944ff466180ca27d22cbc0650b2d107e032841e8cb701949a3461180ca1842329c06510e91086032897a883b0194334441380ca1082205c6e70dc60b24056c28504e102a60328271047208f414283670841019603280a9015a109c3f442e98fce494a032c0651b0504fe1bc8274821316dc4104065815a023c3e486710826102c0328275047a0ba41cb40659b9202b404787c90ce2109c03286650cc21074209813f00261bfc015810916ae4a1c14e8027043e11cc11d845506761cfa084c0ad011e1f24213813f00261bfc37e802b0ce20194332865b0ca60ba411d85df02122d3237fc0ad011e109c09f801300561f2470386eb08263724056808f084e04fc00986ff081619c40bd46ff8f9201943328661083a104c943829d004e087c23986ff047513ee3568b24827f381c27d87c90dd604fc70587931c0504fe5b4851d055604fc70587cb0cb6194c09385df19da343469e81db0b8e2c923fac1ab15251f26056842701524aca3dfc8c90a491cb643382dc883300843fa8434879f092c11d40ad815a372420c872d0f7e0f3a396c0650cca196c269802f09990f3e20c802b0f961f2432d8653079e1cb4330841900ca104c20e829d004e4a1c332821f08e6372412e823916790f3e20c84fb000e372421280a9256a1a8c1398781079e02a46e48425256a1bcc6eb896f0b8a35224b7cdc9084a02a495a86f31be5106627d89890832372421287cb0f92196c329896f002617743c48261247a0f3a4c4c4191b92109403286650cb64b9c2694419824e10623dfc42512dd02b60568e0a8833372421280a90cc2194c20c840b0f7d25fe52b815d131125f6525815f12fd25be05489178df24ad23e7c6f325691efe3df92b50df21bcc2c6834b251e362c4be823c8f9b2a6c58a81a917e11d3e5228ad303622b32396c5dd0f111aa6089806e89f701946fc43cf8f9e1f2c1e78b8917221aa45c743cf84ee1f3c3e5923b079d0d6601a822e815b37244b780651bf2196c3b086530bb61cb46f58e0709f61e4c6c18e03015a0d646ce44fb8f9e1f343e584fa86b302a43e687cb06b11cb66eb85c31bd51c5e24084d90e5a4a3a38ac58706911ab65fe81a91551163e2bf85368a5b04ac94e44fb98961a1c62343cf8f9e1f2c38a40a98cca198405483cf09f61a0c239824b1b0513ee1e780a90832107412d806900c6279427d80651b921184356827f0a5a1efc38b452d9b92163c33284fb0ca60f3c054841d0832095c12d806308c21ab4296808b09ea4a3c4f2806904fe19b433580650f961f244d7823d04ce1e1c38b452d9b9213ec337866d0cd61f2c3e48413081609c4139801312fa04c4296458f879e1064054841d04b6372423086ad00d6018c12b84fb0cde19ac3a780ad122e09c4009897d0b1e4a3a48bc0ad1b92199433086530816003404584f503f24a3c2c687518676062a3a7c3cf083202a420e825b1b921184356806b04ae13ec336866b0f9a1f2c3e486650cc2196c329841308161d3c006808b09ea17740fc928f0f0a0e5c13782350e8a062c2c6474f879e1064054841d04b6372423086ad00c6095c27d866f0cda19ac3e587c90826102c1388273002625f4296d28f0a5a1e141cb46ad81520f3c03286850832107412d806900c6279433789c7122e278a1e7c4fb1bae13ec05480650cca196c20e8419079e19fc34084cd04ae2d7405484fb0cca194c356874f1b911ab60328413083a0a744d3866f16750f3e05483cf044a199427d865b25de088434180651c0637e46da849f0ea22d2c34986ac96971f343e58c2f0d562e2a3a8c7cf0f9a1f2c6158c290e0a2f321e7c0a9083a106412b84fb00ca1f2c32d86530826381c05683231ac637e470187511b3a37247058301079e2d2c3c985c30bb62f425aec4fb0cd619943298dc908a613d44be8b41811609c2515c5c50a49279627d80650cca196c21d84cc935b212c4adc083090114b627d865b0ca614b42ee4827804210ca3c1c54308690c5643182da8153381c3a88e0b0f9a1f243368745064a1d0c2b384fb1bae37244d68b4b079e02a42e1837906291d463e687c90cda1d1419287430ace19ac3e587850f0e16dc1bc8dc9079e0c52356cb41170d13ee703866b1b9219b44f28d0d0f061d4404786ad16ba196c3298d83047209741558ced0bbe34f424a849309b213ea3c1c66b1b921ab41108d6300ca104c20e829d047e2da43a88e0b011e09dc5ae865b0ca6177c69e84930b8e125c25d8db524a60adc424845924ea28ac29346ad96ba19ac32d8653011e1d44356849716d91ab63c186ad011e37240328df90cd6199432d841d005600c40128cbf09ae358c645812504f212444ad84e901fe33b23c1c7510cd6023c139866f0826102c41380128ea32d7c70346ad9c0e1e0c33f8e030d0619ac047827100ca37e433687cf0f9a1f2c3e4874516be48e4705879318a22e643a886ad183a10ec61747838cfe380c3418d630cd6023c13880651bf22d7433687cd0f92196c3298e070e8a48e45af8e0b0f261e0c13c8cbf09762db62ef849296bf19b433587cb0f922d7c3c24b6b8cde49ba5b4cb5d1bd52d96047827309260de42db876c830f171c0c34b6390a61ad25b0c08f09252d7e3e687c90cda1d143a185670b6e2d7433587cb0cc2194c3c3837916be162c3df8653081607dc192841d0832))) (q (ReplayFast.packedGroup 6 0x5ce103820b025e166a022c02b0089034e5048a0c81a308342608b8c819f0eb43cc40cd84ee086a022c20d040e01144a58ca912ba2bbc0b98937157a08d456d800701e6325c06980cf006632bc00a84170822106c2048031194e082410587e5000a2234532404582e60024003820d040e082c066815b1936062c0688ca9004a319c01b8045192e255411a80f281a30024105820702e603340ad8c9b0316001c10680d1007e325c63380f300ea08d465440cd82e600cc6578009002a009463382551952257450e8941126e25645bb8cab019a285a4acc4090836105c2088031194e009463380150412082c06688cd0fca21244468a4e92830094633895d00620054106896112ca25044af895905c232aa4acc4090836105c2088ca705b2217c3fb824300ad25060128c67195200cc6578031002a082410582f702a214e44a08bb308692506204841b082e1044653820d047e08e4108825d12b124de106820b047e013c03a8c6682e70834103820b126e2664654895d128227dc4ed823500ea26dc6338041198a0d1464d81730ace11546594173802a03340b94a1d8352327a4aecca9064a25740188a1d004a319a066c0cd1502325a50ec41b082e00241058207064a062c64d8a1d14ed2a060038b7294ef081c1058abd02ba26da532d261149f10d410c853905ee05424a0c007041a081c4a04983841a082c5a389f7009e25823bec77d0f75250614f80d501e6325a12ac03d082e0834104841b041625044c1804f14ca29dc527823500620952527c20b0412260c1038a4f0012062c540815d193529de1048207149e08344a0800701e629dc06a8c969877116c63e4c398982022436b8779092530de1278c0f00e92fbe2878bee986b0db41b2823a986700b414d82329863171c293493b929e057449d4c2f80e601b42d18519083927861b1859f033227840874c2d86ce0b1411a82588c6f0d8c3aa41fb8c6e07ea5bfc1310dfa2dfc17a92bf07be07e42bd8c2c96ff1bf409883e516fe07e4616c62b0a6d30ae2e38524985316a42d08454984f178c2f086270aee4a3a612c74b0e8a15cc3af4c238c9a196427a429989261384273873f0c06177a14bc299052a104a149c293052e104a610c523183f49f421a4c1d87ce18bc3a087bc88af0eec22b4c1b811a13a4248441f884a113420f8b290c0a09ea51ec517147a1b9a60cc453251e168c23942c985922b4c28b8452982f1a849814c15868208f2609c5190245304601388d1181f0da411d4c0d851209ca468c06d0a022342605c7ab0f62193430087bd0f1d30262398454879f24c41b283ce980f09cc13a828705023016154841297ff0a245ff450d8a1a2b4c138828105161ba2601c28b0cfa1b52600c68103092ffe13882730f962ef25f7c2c701d604825f6c54316d12fa6144828b09ad2f9e35283eb07c22d4a5f2c5af0b5609ea5f1c6a507c60f6c5a94be187d62e7a5eec7890f1e1bb43d84bdb876a09ca44fc08f0d4a227c26a441f883e18b413d85a10839227e01a8683113e124c59485a90c4e17f4285841c97af1a9426a882117ab114c9478b958c4a2e525e9c4a108652f46145867d0db12f3e3188b18977b00b41448b31176e2ef41194bcd8b86270a5e4c8550f312f1e14f8270978709cc138822f04662eec1d78bc2977b0ebc5de4bc58d4a2d5c1388bc387ba2ef61628412977708cc1b6822e9773116c2194bb7851200b4598836d04652ed607f80568a2f145c3734bab804e092c5d54bb38ff2015a5d7c1d1018d2eb6302841c975708bc1db82309753161c0c74acd8cfa1a7c143840f04e6001c11983bb15991356047849089a3135432c84d09263009c4984ba78e8a1d2c2d2875e974b18cc3dd47f98ff222325d1c37504b52e7e31987bc973b0dcc0c544818b8612025c3cb87034d2e6e2ec89d8876309d41d8827097330a8c1698238972f076c0ba80e5255a20625cac5a30b2d12062408b93a572149a59bc69f0ced1cd626786d486d70dac59b875f0e6a07aa5c8c28f171f0e341394569910e212c2b44b8584722e1413a4b8d852200ac13f4b8b896e117c20e4b89811e1a945a98b8784722e1613883db06ce2dea5c0c27516f609c25bfc3e5031218c40fd4b7d87ca18d427984f503f6142c0c4845496af1a945ab4b7b85960ec42094b7999f631b45bac20d04162dd25bbcca90ea2326a5bac02716e91d46103820b0ea12dd6125806c96e708341038b6e96e300c4104820b02524b325b4cb69086d2dbe15580f296db26ac2b24b69a4fa14925afc885104d2d76106820701e52d36019814e969708241058129029d2cf637e853296771b4c36a83bb1673182c3d64ad38a1a0b243734acd8db21b4c562c5130dcd2a762d08a9b8c5a10724ffc5d9092527d637d82f293df0dac3af49e58b4a1d72294c5a10a521632323c63d0c8a191c3b283cd1589278e09785810dea14ca4e3c3750ebd12be257827c935f18c40c483e503ed269e352827504e20ec4166829c931312e459c497b8b4616c40c7496f8de20c4417748c983a200ac0a641ed8b0e4a3a081c83f1182040c0f648758b661d7a233c1a508ce01ba3f4c4c913dd1f2e043827107ba09ca3e4c5ff0c0a14d239fc0c701820b3409146ff8cae074c2a98155029e0dbc96146e38076200c58380e511ba05d2334c335047501960328a9c8ccb) (q (ReplayFast.packedGroup 6 0x283c1048a8d040e2bf40fe87010e421c6c5fa86ad0bea16645e4470781a6199c20d87c717ed18ee06989070e7218ec1058a0f04122a341068967040e2bf43958663082e07f42008f57138a222c4598b55009e1c1c5fa87b30ebd22ce06989070e7218ec10689670e56323c459850717f1241e1038afd04120f641e881cd0e0a2f6239cc20901a62a341038afd082219741d283ad17821ce435648b38416283c1048a8d040e2bf433181fd08023d5c4e2888b138e1ecc5fa85f50b32204c0ef81968f671c0438c86ad0bf61e6231dc20d12ce0b046478bf881a71cac106820703fa082445487b303520e7c4a880d30c7619142cc85950b3e2c7458f8b23035a1cdc0e688b3120e203c1608b0e920f198c103835f06b62b1c5748721138d22ce48687b68e6f195420487370f7906b61038209078e0f3457887050399034e10387b3035208344a8839f115207f410481ad158e22cc0e68c8f16421f1c06983c715e21c1434a8b2281a70d7c06948b391520d7c1068207035225441cf81fd0f820f3406941ad840e1ecc0d4820d12a222a439581fd0412104432e8c9d035a0fcc1ab836306b62bc45918ae9191e2c842838705039a1c9c39d8b1f0c361edc48588c113461ce638d87b08e4f198c20b875c8e0b195420487390f7906b63d981a9040e249c10481ad07920f1c1e68add15e2073438283858caa10241c24705846a105c208865d08361ebc3d8877119290e163de87bb0de6324a0d6c7b30352083410389510cce106c0d682c1155106b63d981a9193a081c1cf872b0cc607f440789010e0a2ba40d68b23138e1c0438d89a30f322c920d6c7b30352081c3828ae9115208344a881fd193a0e7c5068a09080232846478b21048a2044953880f116624040d684110cba0e143d887010e4e2c742fa86aa8e0b07f43d981a9193a0e7c5068a091152241c0cd46ab8336073c2a5803f008e27321c2c7b3073e06a439582070412268c59281570f321c14355870115d21d3c41282d507093286028819a993b081c3e38b0f991e2c82483c2070f6606a4333841b120e1f1c554c6e91641241e3d98207035222a4106895100a22c3c01e82f7073e198c0fe82090cce100412281cf0f9a241c9728b1c920f0824105853902a11ece10484110cba082c3d98aa90f62241c15ec71b0e320542069c04f057a034c0cd49078412241a64ac88304ad2a9e351878e8f6708243d98907954e082420d86670dd21a1c55247b387421f0c103820914b20f2c106894311521cac331841703fa199c20d8c95039a1ba43af8aa50e020b043d98907121a222c407879906b617cc53e87211541325632a84090f7a1e44103820914b222a4395820b0e661ce439b8a850322057468b8c938d461e32395c65508121d843dd872a95230834103894905822bfa4cbc20704122c040d58a908feb081c10487f49303081c104820b130206ac4cb4a61954e06a459149a3835217ec59248a9840e082410589a30352262a395c65d08221d843d7820d040e082433381cd19161d8c4b388a905760b043958a6117f122a61048a8d0cba10443b087af17fa17ec1d6820715fa188c1ec87c103fa22a49914bf78dd22fe2454c20715fa188c1ec820b141e08344b387c10cc6105c0fe835706c60d6c5ec8bfb1782323c5fc85070eba314439d8bf525462fdc2c888a8991f199c20d86e8935305741ab89a903dd322e10382090ed21d9427d4763840e08243b187f58fea2c0a643c6550cce022c04784f498ff0834104841108360a74043802f018131c66968c9f094634da634c4bb005e2d3c2498c1b0cb6111a631c365069d318600686a10bb227fc297860518bf30a420e4c5788a64a3c22c8567184126b64d688a698ab0e24179800d04e530266258c0898a70aac11c44d58d4a1352628c3710e421d7a166c2cd0249313e03f87e4989b12e424948d581062352625c4550a164a3a624c00103b605ba0f5c6eb03d5311e379869b0f1d30c661885c725f9311624985090929310e34d86ed0f3e1e32620c029088930fe29c8154987b009c1834bed855a0a9420948f9805e23e25d9c4bb091d2dde10d8b4785ba2c4613b837904e52a763508a1493b3142437c87c90df2276454e853495df15f4947427b884609ea56dc023247d2af6292929b0ed92a064c48627092529960d1806c92b31bb433c92b484ab197432a82550a3a25642ee4a4f84f222d24acca6512b22594106820700ee2dba4acc20d0412293c241895894cb293c24184891b8a306c66a807f1a3d1c5620b82070812082c0c5871503192596532807912c9299664b807b199d293e106820700ee03d4675807f1a752876037802704ad285e012806e93ef0de416e49db8cba199c32a866316220244011847318d626de22d804492bf0834105802300dd25060018bec84ab01dc12a894112ba257a4a0c94100f601e466749419282325c4b2c07f193d2586106820701e9257e4a0820d040e01dc695807f00f6325c5b78ca892bb0834103895589d203d24a0c9551282339403f8d3092ab25044aa807f19d5255612a895512ba120c947857d1a8d2576106820912b301dc2cd49559282338403f8d2a9283095403b820d0d4a081c4a08c1b1b89250624180f484ab09544a08ce300fe34b24a0c255010624de0408cce8b3700ac060425580ee2dcc6ba80831a3d) (ReplayFast.packedGroup 6 0x141c05e81e103ba0f541e889e1174207943b8410d8cc6105c3af8d3b120e0afc08681c3041a259c1058a0f040e2bf406786a703fa08246218647039a1f043f78bf9058202f4407863d0b3224045fa879d0e322ff215fc10d038608344b3820b141e081c57e8d3b019e1a9c0fe820907fe0d5c1b1835b0ee21e645e08705039a188c15f871b0e4213ec5fa85fb0b321e7413188ff012e02644608b830f9a141c3638bf8857f082c50783630f320d5c3b8866313dd04361058a0f0cc61c04086835706c61dc44f78798844f1be433b410d841a259c0868b830576070c1058a0f1a7607f411386450c7a167c15f8799048a241c2004227841a259c0868b83012e0aec1058a0f1a76198c10382090cce089c5f583a50c7e17e42fa88fd0f9a2fd401e92e4874b08344b3820b141e04345c1809705761c040e1820715fa34ec33181fd057e0acc41b8245009e28245aa8197138e07743cc87c50801043638081c3041a259c1058a0f040e2bf469d80cf0cc6105c43484fb0f8617ec08683fd05822fe43af86c70f322fc42cf85030132041c0e3883703be28240cb410d90d213ec2fd820d12ce081c57e80cf0d4e1954333873917f21b1c5f88503013220e433a886b021a12b406580d7074920e61068967019e21a427d873917f21b1c5f881c31072073a39cc7c3041a259c1058a0f040e2bf469d8663082e07f439c875f0f3121a60e1820d12ce033c36286cf17f22fc404c85f910d220e40834869841a259c28382c1019e1a9c36d86e0874b11d427a8bf2838734ec06783f707f20ea40e183a5075a2e0c5e08bfd0d8a2fe4434820d12ce141c1058a0f0cc623f42cc859f17ea31443cc486997062f0410689670416283c20b841b007a013c9838b5490ab1e742818854909f1b0c3b147978a060264427886909591e5669d8797019e310c38086a7040e08241058647039a0af41038209149a0f6430c87f50ec617b445987948f2f033c62187011a761a9c1038209036206dc32381cd0ed2185c1e6887b14be0e843cb88b391ea222e98b87b690f7082c10482bc860b081c1048d3b019e310c32381cd14b20f2c454870103fa0df464583830e3629f41ad8f5716160c12409c20704122a940d48b208fdf199c20d86e68f3334ec3cc8bfa89f734ec103820909f51f5e20d840904e609bc04582b08f670a2c13747af835229f23ccc207041229823b8cd3b040e08245ec8aed035629fa3aec301251a148a3aac207041600240c647378112124a364c69b0d922412395c78d0f121bcc5cf4723841a081c58d896b01aa2ec2383c6f50afa14da356c6f7067a04a417a46ab885219da235c69d01121304249404588d60112323c65508121eea31dcb9308fd165613b8272832334b469b820d0412125c638849f018a20d463f8d2681a7034c3b38765164d034e3f78afc819f34ec39584110cba033c3d8863b0cba10443d88384819f064410480d3019e06dc1068207036224f46478a5b0a0e0b043e3820b12f21cac0fe87010d56297c2f683a10f3223fc46085990b2a167c52a8a5714ba1c8439b8a49039a0d6c32346ab8412034c06781b7040e06c448d84110cba1ebc37688130cba10443d780d3019e06dc0d886ab0d462f72355c209040e197420887af1236082c3b8861f02a1064606980cf036e082410381b11236082c32a84110cba102430986170b7e16f430a8a57039a294c3de87bb0e7a0d5435086770f1a1ec4391872502a1033e06980cf132e081c0c8866708361ba43438afe874f1f5c0cd43558caa199c277857d1b9d033e1d382070322034c10486ad06aa033c309861715f61cdc0e643a7840e0644333841b0f8e1aaa1aac2070322082452680d31302198c20b85990b2a167457c8afb15e61cdc0e68c8f15220d543ae875f18a21cec38c8ae115da1fd41d3835b07a621ea1aac207041a25241048a4d0cce1974048809906aa2bd2356c207041a2524333841b0a0e1aaa067c0d3040e08240c88a4d0bde07f4460884f0c9623fc94f933b0fae033a355c6e915fd033e06982070412064452681af0bde26043958663082e033c380875e819f081c106894904122934208865d019e2c0c3d887190e362be4570835b074a3284355419181a60824208865d041606443d886ad057a265a356c20901a606ac6478687151d06460c8872b0c771e2470441918412034c0d58667083606443748a8e8323034c0d58655041210243de87bb0de606444cb86ad0bda2a4c3b8863a8d5b034c4c0859f06c6083410481ab127e141c3e3861903fa104432e88c111ca1d5438087b11925064610481ab1302081c10587050e6e29fc0c8815d1a1518ee104891d082219742f685e915262a2c30f87b081a7034c333841b17ee082c0698a0f0c762fec2cf83630e0e24ac1048a8d041a259c1038afd03fa104432e82c10a0e1ce435687af0f621bb43d980bd074a2f04409c72525691ece1058a0f041a259c1038afd03c207741ea83d113c22e845ec81e5807a013c6168b54817b079428382c1102610040e28149138a02f40ed819683cb0b040f247398582167c1b183ad0e7207960f281df080227140cb4739875a17ec28382c10b3e0d8c40981dd016918ee38380d30416283c104820d12ce081c57e872b0cc61ce431d835f06ae0d6c5aa8bd91782323c3828bf9039a141c31189c70416)))) (q (q (ReplayFast.packedGroup 6 0x5243738afe8293195420b81fd08361024283864b074e1ef43dd803d0d361bcc0f04111840e248c69d80bd019e195420485bf0b7a18543098af715f61ef43dd83550e7a1a6c0a4878c81a702f469d8663082e081c06981ab03622c043af80bd1a76034c0d581b10cce106c08881998dce2a42088c70101a634ec05e81b10356081c580887b0fea0eb42f780cf0d4e1e7447a93170412310c32381cd0ec6185c08883f30f6d044638080d31a7602f40d881ab040e2c0443d87f5075a17bc06786a70f3a24041048c430c8e07343e081fd101e04441e987708223081c49186630d3e0daa069c0bd1a76198c20b80d30f2a1d7a086c58708a9035e00f8a0281a7081c1048997036e297205ec0bd01a634ec1048a8d041a250c16087ef102503560ed81e30fc60662069c207041202f452c820b131608344a18a8d123e34ec06784170836034c08680cb03b6035c54f81b301aa0fdc1ce839b14de29f40e187990b3e04440cc803d009e4c1c5344111819e082405e891f01a60434065820714b208344a180d7153e06cc5468d3b039a06b40f183cb1116207206ac207041234ec06780bd123e034c08680cb14b208344a180d7153e06cc0e687c1035a078c0ed8a8d0796082c4c581fd022207943cc80d510e507962cf8363141506ce32a866708121eec27a81498d921a6c6438492822306b410480bd040e29641068943021a34ec0f180d3151a0f2c105898b123e033c20b81fd083600f40278a6902221e643e283631022283498b89a502921a6c3db81e5039906b610480bd040e296469d80d3151a0f2c105898b03fa104432e81ac821b034c10480bd151a34ec1038a590796082c4c581fd0822197408681ad8ec20df43d687010c8e07343e083050f32167c1b18a0d134a18da086c0d3041202f45468d3b040e29640d9820b131608344a180cf021a00f40278047007e29a43f08849035a0e741cd8a6f042e29f435f81f5043a069c66941ad8416082405e898b01a608344a1810d009e29a4088879906c61f14546820714b200f41e5891f019e105c0fe841b0802283441f89a502921a6c0d681e58ede0786467825a835b033c34d8209017a2a341038a590796082c4c58d3b082e07f420481cd188e1e3c31186fb03de26a40ac834b150905261058209017a262c53481110f32167c208865d0f5a1c0431b41118416082433182bd138d0436069810d041202f4546820714b20f2c1068943019e198c20b81fd021e052408881ad0f321d6c06a8449188629f4632839b080106b6104820d017a250c086810f0292034c546820714b20f2c105898b019e198c32a841703fa10243e2836313c210040ac815d02be0e741cd8a85154629bc53e834b0b1a1afc36582e30d550446104820d017a250c086810f10164c5c0a48a8d040e29641e5820b131634ec088879913c205740af81df150a2a8c3db8741039904460698209017a2a341038a590796247c06781fd01aa0444200839d073629bc53e86bf0d96070c39986768223082405e8a8d123e34ec06782070f8e1f046328813039a1a6c3b786c10ced03561058209017a262c1ab835b150a29f438281c281a7043410480bd151a34ec1038a5903660f2c106894309f6044431c85f70be61f3455080d3070a07343c480d5035a043c445880a835b082c104898b041a250c0288047007e2a5c4e6819b887236ea06ac209017a081c52c820d1286035453c80cb1a760e140e6811101a618e454684fb07421f0c1e5820b131607f420d84090f6e2434407835f06ae29a440b8a84822313ec08880d38ec219542048207041234ec27d80bd01a62a32088c209017a2a341d087c3040e29641e5820b131634ec06786a703fa1e6c47a8901262e203c1ab8363150a1e6438281cd0c461eda086c209017a2a341038a590796082c4c5820d1286247c69d80cf0d4e198c0fe86490c7e140c28387cd10261b1c35c86c309f607cc086879b1202203c1ab8363150a0dac3cc410d9a761954103820908121d84069c7650f76073205ecd3b019e1a9c10380bd115206a406981e1021a0fcc1c081ad0f32167c08884fb1346055c47d8a09033634ec05e81a9040e08344a888a901a6078408683c915ba0f1c1d28af0822334ec05e88a90352034c0f0810d040e08241e681cd07922b741e38af1041a25441cf80cf0d4e0afc40981110e9e1b2c10389270caa10240f241118a0e025c13e8857029204441d2c03d009e30b456342bf840e249c32a84090d8207963dd87cf0f79078610682071a7602f40d48951019e08243e387c310262c9436186c5162a031404c8c5881a708341038d3b017a06a44a880cf0caa082420482bb05821d3c40986bb0d8a034c3dd87bd03bb1bcc3c640d3841a081c69d80bd035225441608813019e082415d874f0d8e2c5436289a309f60e7c35380d302ae23fc12281ce821b081c69d80bd035222a406786a7041204341ab836306b62bc43cc8ae90e0a07340e184fb1346322c0ab88f5262e1edc30d8b1f0e761c9a0e1c0cf0cc6104432e84490e36311c3d6410d817a0e7c0fe87d11eae1b6c0868d3b017a033c353866708361b843738812821b08341038d3b017a06a44a8839f019e1a9c10485030a0e1f3440986c70e9e025c25740bd8416283c08687990b3e1f1415f81c3041a259c1038afd1a7607f43f78bf90582) (q (ReplayFast.packedGroup 6 0x12e454043d381122d721e4c12702ed0f1e00b87b8875300cc23343a7855208e21d2cb8904790e861518902873b008c354439b8cfe27a21c2c69f0f650e0634e8c4c86fb19fc019856315650dae37e88ee86c702344aa435f825e163a1aac08917650cae3128528860b1a8c5c842e38d4227fa160c08b16e50afe0968750857b022c5b742bb8dfa2ae2159c3eb0f7909f61f1887084471a945b040b58cfa02d2027c3e1009d07f6046895c83f719f461941f587da07ea0f9c5af138d07be1bb887483cb108c5f241e18cf61fa20eec131167907363528b5283871bf451141b58d062ca20d9c6fd142106be30785ca8337109c95941998036116c21a4157847608f4124824718090526287812082231a8c5c7410f825a0bc2085c5e50c9a178a069c3450479033e2d5875e817b0ed43ba87ac816b00b414d822e809f1dfc31487ba807f195410382090812033c69d80b5039a00fc3dd87bd0d36077201fc207041234ec05a81cd017a00fc0db81b1019e034c02785bf041a24f448d86470d361dbc364867714a21b2c3a780c501362d5c65a40d38ec2191a027c207041234ec05a81cd01a602f401f81b1041606dc4bc859f041a24f43e280cf0d4e19540fe840902160fc40a4804f14be1e6c47f88c10a06141c27f8a5114b6294c35c872b0f75013e06780d30f8a34ec05e803f036206dc103820b041225e42cf810b07e202d40e683c714960f245238149009e21641fa820d127a246c35386550812043c528815702221d3a0abc09b04f9043e10382090d861af4367810f14b5052610382091236104432e85ed0bd617a452f8a5114aa1af4364861f0f59043e10482070d2a290c11a87d68217081c1048d3b016a073406980bd007e06c410581b712f2167c48d87c5019e1954204810b021e1d3c1ce804f0bda17ac52f8a510d921eea027c9010d4e081c0fe82090c961e6c0278a5e821f08241068207127a07f4087864b0a06141c52886c714b5043e10382090291042e0698d3b017a00fc0d88207041608240db897906c6083449e87c5019e07f4087874f021605262f685eb14be1b3c528410b9a76082410380bd007e06dc0fe80d30f8a06c4106893d041625e41b1810f0e9e02d40e6891b019e1954204810b14be044635f86cb120a1eea087c39d0576203a085c0d31a7602f401f81b1040e082c10481b712f20d8c2cf820d127a1f1406786a703fa0e843cd880f11fe0b0415d88c114b61d3c28186c714a102d60698d3b017a00fc0d88207041608240db897906c6167c106893d0f8a033c35381fd0ed2185c1e680b514be17b41d0879b11fe2404460880f0a06141c15d8a5114b61b1c3a740b5807e0f3405e86170ed2034c69d81b1040e082c10481b712f20d8c106893d0f8a033c0fe80b50bd6294436186cf14b61d3c160839d10e502d60678d3b017a00fc0d881b7009e0f3430b876901a6081c105820912f2167c3e281fd0f69013e104820d040e24f4281850714a21b0c52d403f81a61f1405e8d3b019e083410381fd041226042cf8363016a310c02781ab0bde252432381cd0c2e06b405e8207041234ec06780b51886013c0d58647039a185c10689490bde1c0406989810b3e1f140fe803f0a0623044728636807f02f469d804f0356081c10480cf016a310c32381cd0c2e08344a481af0bde1c04069898106c6167c3e28af5007e0444103820d129207f457f85070291035699d881e807f081c57a8af3041a25242cf86630cce00f4023803f139a042c23988df08724cec2a58af8809f033c05a8c431a7602f44c0820d040e082449f8a4d036a03540288047007e2a1c02785eb0bd216ec54489cd03362a2a027c0bd1a76081c1048a4d041a24fc4c080cf016a310c32381cd07b2186438080d306c6167c3e281fd009e042c47288e71182203c281850715122a3c36386c303e5042e2cf8636809f0824106893f1a7602f44c080d5009e298c1038a4d019e02d46218647039a0f6430c80d30b3e1f1435381fd05820aec15a810b151e29b453a884d11821b1443688ff0fea21dc08740d5840e082469d80cf016a310c32381cd017a293430c820d127e1c04069898106c6167c3e286a703fa06640d98a8f01aa0fe415d8a6d0d8e1b1454488550fe9035610481fd1302083449f8207149a18640d98a8f07b203542818157109e2a220d9c2c10a0e03520cccd3b019e02d462180bd0b7616e405b8df4816b082405e8d3b016a06ac3f78a8f0d0e034a087c209017a34ec0d5820d127e06d4069898106c600f4023803f185a1f843b8886502ba0b7419540d581aa192c111810e82af0834104893f0d4e07f431f850315121b1c36181f30fea203c480879a82231b1c3a783a9012e0aca05ac207016a2aec06982070d2a1fbc57f40b58cce106c0cc80bd040e082452685ef041a25240698d3b13020d8c3e280cf0d4e07f408881cd036602d4281850709fe2bd457f8af70d8e1b0c569874f0fea2b641d4879b07ae2b0a05acd3b017a081c10481cd0366185c52685ef01a626042cf87c5019e1a9c3318655082e07f4208865d0812082c46088ff02ae1fd43d6869b188e1e3c37d86f9016a05641a5858d160906ce208865d0ec21eb43b141ad80a214140a4c3a70c95044605e8207041229342f780d31a7626041b1859f0f8a033c0888207124608344a486670836) (ReplayFast.packedGroup 6 0x25e624b88ad146a124a4b6c271044208e23f8c2db06f20c94139823b04ee08fc3f8496b9e0a3c4435f867906023c524b3c3010d7d257676a88f51de1255679d88f51dd5250e03d87e0927f01e44e6492b90060382493c12b0252464a417c1bf105e219205fc0fd017d248e24a8921853e136438446178cd6003430b807f03b613643ec9241092a20ac13b85b704e60de40df491f832a05ba1fcc66b167e11ac14888091212189c56984bf07f2177a48ec00d00120a243e3825302261de45f6491b92362434158491b8512002416382c5106a04e4116490d801a002414487c70742242c3fa813903a208b412484129217094c498831d0825241e1808736920b15940a8461780fe19ac0068616902b19b43ab87428c2f490430b87088e6f21244328876897f002400684bf0e6e180c06347118b6e205438848f5801a23d23dfc5390f7d240e11e83670471222e094888a84a7094c480c319045923fe093901e91fb0cd411e48fb85ee086247ac2c111cd23be093903a91cf19ac472c2ab170e201246fc12720ed23663f3886710ed234e093907291a30aac06948c1847208f41b3825a9167049c81748a9824e3972445c12720951ae62a186b89113049c818486d88b6090c15b46b58d2e494a345c6b5056e209c345886c8f33059c93546b58d221a2492987990d6921ee1a2823a90ef00343358b7682330024006811910ee04ce09980c090ef002408c850b00dd21d61418fde90e7219c4794871872a09ca257c5c5010612ba277c64d0cb213ba436cb63110d21ae163841290d30cf440248598222104a42bc199007225d242ac3e903ed214e51c88868c6f19b4335828d18a90a0e31b82831f89213e3138b2e8c97234c94742838506192a422c19d13ba2f3c0c54283986a19bc3358087106e0a0c1fe8012850720241d78283064520fe3ed889713f6209a41cca2f086920de006866b0f6a0edc40fc3af04e520762bf8454902f002409c873e9027022425a841d09c21242408c49f1431203e1c483b704e5190e24a84910c4a190a405c4e709691fd605f8921018d1fbe15882748fd31eec3a247e386460ee40a747d786e21d7a367c4c10d9e2cfa3e8c36f0b4e4b0a3e6c45b048610623e3c209041a02fa3e2c1c103791ee633780128d33008434c47b7867a08da3dac129186a0c8a3d9c3b7075e2d5a141c38f05051ebe3c9876c8f3b086c3cdc6b70f33214c422479784ee2d5a3cac3e300c91c9e09c80c68c6f19b431b85391fd21994393883a8187131408c80c28f1300ac265877f83a6031a28dc8d912b513ce279851a8ef300ac0e8828d017d1dc624f85f88edf3fe42a190028ed33fac2a18fe48ecb3f442a18fd48bc70fac3a244b5896a178a3b1c23d125208e23adc46300dd06de201840f081a0d2c4ce41b18cda1d6a0d5c1ab036e29240d88ae8836f06dc3d741ab94f62f040d58ae08ebb119422a47518ef21d423adc56f185214ca3a8c3b50f5906060ce819f030208ec3a7c23d058a096a3a6c495188a2a6a3a0c333173a08ea39ec413066a1cee127823a8e732efc56f815f13d91cce315933682cb0594573815d13e505960b5816513250a0e04382828e4f15f48054721841608240a6471b858e048a31bc637025619bc0bf4719847e0c9411b4705810e044218ac219062a211a37fc3eb0f751b86336866b078210843c3428387120a0c15184128d9f189c5c6850f09ed0a0e1c482710506104a34ac1310d2918de7e28fe90c6e3fea364c27706f22d5a347c7e710ce1aaa31bd0090d923edc010842b0d0a18dc370888d11121f9c939885b0d9e0c0410c868f0e1d1b3e36785248dc300840828435092e116422a84530ace1bfc18086e08dff3f3c46b8f968c6f19b409486a9021e18dc22c8435111249cc2928ff70b8a3e92370c6e11146148a370d26110a2086410d8711047e09dc3c882390db72b4c36b46cf9f9e17147cb463788aa114c316858d0b4218da364d00901123edc010842b0cde00ac00981290d0a11ac2db896d109221947e986c786021aaa362c37910111a66930888510a2086421a86990e1d1b0e2e2847e8d830de492f46bf90921af643286ab8d56086235dc66d0e8e1d142d3862f0b151ae618080210a461d744519261110a086c35781048d5708fc55f82da8d5304a434ac33d05e1043e19d810e8ceb3ee42a18fb28ccb40242a18ffa8c9710ac342464982620bc2323c5fd0c0a124a322c79307061db231fc63d115a220231ec0830fc918e62e2895a8c6f169c01581528c470e540d946198cde261a30bc277178d18562ec82e313b212522fdc5fd083917de44685f68bf3171404192588bef2b2421a447788ee14922f9c12b02fd17be064925e8bdb0de414f82748bd727dc13945e98ace0c943a687468bcb125c082410989b20422088c28d0221178e25f841c8b972d5c1468413268619742dfc5df007d167e180858f8706171c93c454ba5864b142d3844e8a8b053496781548a0b16dc28245298922141e5ea84948a0b125c24944fb892e11644e644af8a8a1492081c205020502a634f80a8895b08143cb446784962342224c6a516c9107e0448c6887ff092c60843fd805e276a1fcc69b18710fde341841e87eb023c5e243f387ba2ef21f8c45d17150fb604789a687b32e1411e43d780561bfa1d6c0330cc9098e1d6826287ab))) (q (ReplayFast.packedGroup 6 0x2a6c543866b001a366c5448fd2953704a48554a9782520ad48d0480b9016175c2e8881295132f5c4aac92107b1216601d8b588fe304a48d1437b80763f3447a9142856b0ad424f866b001a0dec340885915121fc404185c514161b0c4eb8895003e20b4431927312aa22046068379151b06fc0b582de9513216415a849f06f61a0433580cb010216f44e9801f0a862a2252cc82d037d216615a849f06f6216450590c4923b247452c4a85853e1b8a27fc08113a50dee546802121ee2a3401088f51f6e0ad424f8a8d0042007c0018001150a19ac0068d611abe42341ec85c50d86235c0ed829f1122223c44a84591006221441680df01ca10bc0df81bb09fe137429d853f06f6071a546ca85056a127c2de89d70fe31fc484f49d78d86235c447845913ad2a165468fe9150a2a4e0109118951b23d48b14a85856a127c01d85f9218927a636188d7111e11645af45bd81022aba15ac9e90b7a0ad400f801b0cd62a140068f331d1a0a2448d891d04e12a1647a89938cd62a3a15ac2b50b7a45b215ac5bd056a150c8f4868b11ea43443ab8ff29017125440584928b7b27a43358a85150e2a342de801f12363ce22deca8d0cd627a45428a87056a150c48d89930b7a29fa48dc00d12352a3633589e9150a2a1c5468a91803e006c547c737001a0e840048cbd1c560f641ff82a9180e09744854a8d93d200341d0866b150a2a1c15a854300121cdc4c985bd19d63ba41ec807b0552215c7238a8b92160ffc12e8c0693270ad42a18fa11e2600ec4c94a85950a458a194c329086d2a164f4866b11ea4314542801f0e6e3d7a542c2b50a8616f47f449e993d20ad615a8681150a484a283c1fd0a0d2a163408a8523092a260068f7d12370a243e5891b04e12a1e27481fd17ad2a1642c868111ea2a1400f8e011efa0e94486c2a912192a1647a898095032f5c49083a4930338048048bd7074a136414f870921c5216634091fa8e6f0a243e5890c8d1722b444688388b7b00ec03f89808b7300343ed92750ac30414194c5050a490ad62b085b9224647a42de916c839f008401d807f0fc21cdc17e82f90faa200c43281db0cd6003438480e1053e0ad413a827106f209dc16f81430d160ca496e81ce8eaf00ec62745bd91ea0084335800d1fe6374c6ea803b00fe076c1ec87e10faa1f6414f86bf100620ac38480df0dc60bf426c84ff05ae114c62b8143037e116429d853f0b7a1d5a2dcc56110b216e2531cd5f0a0e3eda2dcd1190b7243da4e2cfb71abe298a2dcc8f51f6e19ac0068d5f22722f5c1d284d9053e0aa41518709003e006c79285b91d060de4139828d0e79216653d8859138a29fe7e28d8114c5271653d89c494fb093c03949c591ea1a9c675802108561a148058067138a21fe25382790d1521668b188f51fd11d5e4cb81c68b73076c01d807f01ca201c431882d05be0b745ad81b9064e16e443f4067801a19ac1ec82a305522f5c33680670926202c2b98757102a1d1c5d2833510b129ee010866b007601fc49181db0c2e26043ea87d903820bdc29c8b07105605440ca817102de147c16b81be94c713a45eb4773923e05422b0d0d1211a1a9c2158685218a0084215866b001a29ec69d90e5213e29b424884e109ce298c34584a71e26019e006866b14da124427084e70b96141c28e83d905520a8c2b080668b9719ac00687728ac30034335849109ce13842db851d0012159c2b98527083a184445685610ba212fc39f88d904ba0bdc2e581a302a1298e69d866b001a09dc13c8f1304e612fc0278a6294f719b43358009001a125424984e9092e34ec872909f0d1609dc13c8f1307b209cc40582a30ae61d5c22a874708ca0cd421087f494f31d1c53ac3e7174929be253881694db120c5ea4a698ae6115240bc27901f11dce3238c5e80cf1154006866b0922139c27084930cda00243b98813181218442e880c10f76019c3a1871f02a11dce22a800d08ca205c32b8757102a177c3b987308ebb15cc3ae4507983613a42834a63883a15cc40a4a61825204ac8d34a5f810617149274a5da356127c85686c381061b0a52dc49f14152966089800d249203cc13a863507be07da0fac66d0cd607d24edc12b13b52956093904494a704a48544a4d91ea4512525c7e1120d2926093812b2071291e093901692d304ac8ba47f191ea3e8216cc96905b11e3e905867924251cce180866b001a212443287f124bd04ce0898133073907d639992bf03ea1e3a521cb990dc928e651c867d0d024832469c8d30cfa19e44444a39a24219e48924a35825641aa517d2050cf24822515c12720c5288e093901a942304ac093902a91a7284434088d29423049c8164a0fa4ea1afa506d0cf0cf2434a505c0830b8a4aec4ff4a09825644aa4ffc543145527ee010801f1e4127ce3ff884893db23d48b449e98d4e10ac38086849247076c00687dd028620b41bc81bb04ea16dc49149e18252451a4edc1270252411a4ecc63503ed271647a8ee8935304ac7ce88f52135269e03c8f929117150c44549a5a12a23d47cb495d894e01ec501446780f61f920a4c2d1029104d6341866b001200347798c9b12ba3bc400d80cb0742385c1ff84671692301c09a825d1261268e036850100e5267684088f51f25265e253807b1399264e03c898093173b6447a8f18930319ac0068a030fca) (q (ReplayFast.packedGroup 6 0x27fc453884b2232079c00f86790cfa23d4141898a83cf17140f38c5683a70ad42a181d3007604cc0818101073e007c26585c503b64c141bc867d10123c92265c13302060dee33e908c856b040c33c867d026644da0e9c133020619f488c4133820619e433e81010266020c040807d11ea25e2099c12900420ad41bd813318ae136408088e300420ad41bd81330d161f9c43386c718ae040426580390076040c7338d231f2e139427689d3094242bc783875d03a61072099c10106f60ad426580390076008442989ff114622b4930888510ce10dc21a86c7092e128422c8129001200347e68e9902663d02429c10106f60ad42658a9f056a0dec01083010d7e1a6493a885d0e7b148c0b682da899700843f287e1095e1a2c42488650d8e2a7a15ac1030cf20404265873d056a008408186790cfa214c080473d856a0dec010803b073d0ad61bd8021020619e408082b5149a1cf447a8fea8e7b00ec257437b820619e4080854306f6132e041808111ea3e8a0e9c009001a044c0e984cb01810dee39e85430042040c33c867d02020dec429c8f51f46275c25082831dd50dee094873d0a7e14ec2a18021020619e4080803b0fca1f64456882b10a6368485685c503b60dea429c02100761f84081867d0a7204a433c81e90e7a150c08086bf00761f6441587d50cd600341ec829f21c617140ed81bf05ae1b8a39ec5430e7920be41782de88ef000c3ed927508ee10da3c7c853086d040e15a8103135a007c43b878f0cd63b9c39b8fc290ef032c15a8101020624744d6801f000619ac00688770b8a076c9828379181a3de243bc66b10ed24762a182b50206007c00d81590cd626b43408ec71ef6247439b917e935b0ad408180212261238e2e289ad13fd146e2e2851a8207040c15a90010f1f23d48be451b915a226444085670a35079e26c895a8207079c080808100761f94456889902061714471439f8fca1a2a1bdc881037e06ec2b3856b073e115422c8859094212640e3410182020ad41bd867d24151b1633e90dc86f70ad41bd801f0d8a2aa433e866b12363de2362c37b0036007c33e82b502b219ac7ae8eaf0d8a24747f346c5819619f4335873722c10dee3628aa90cfa0ad480086c50f1e1a2c554867d056a19ac01d837b0fca01e443bc91b1e211e3e340867d056a150c91646c58cfa079e15a91f68203040401081e7224517b615185ec88cb000c0008009001a11ac59f84c10b6e136429288a5114e200c41580e1037603f40e080c083cf10ac010801f03ce1c04342851d07f23c920f3c2b50a3a44c433c83f91e4d0446405811108ca069453e841282031b14080887722461b1408088770252079c34587e710ce1e3c8d4830104320b6c11f8325047645b23c7c2b50f1d28362a1868b11b30c0446c487795523edc0948a0d155221dc7e986790cd616e4554890720112836554851d10ee19e4332496b8012093c5324877856a2aa480047f185ee070428f8151032a05c20f4c20b0822082420b832302a1040608082b503d228e42a186c506f6421a0f4c1e902021b1415a868b06f61f9c4338a5310ee0c0450641e98202079e15a85430f1d040636281010a3a07a41fc81e7007613fc34587e500f23c0a0f4c2b52261079e15a854303ce19e46b28bd7211e13643848a8921f1079e8458d5d17ae13643848a8921e9040601d86c5056a040427f81e7025214741fc866b0b721a2c3f2807912d63c1a0f3c4ff02070ad486e41018d8a14743f8867907f204a429f853b0a860404335800d1b3e2f5c85684d90e120a7c1ec914c820300ec53d8f152142350469f8d43074a2f5c03c829f09b21f643f092ad0d7e039407182f905fa07a40f38101020610023f8c1290fe12a2614f83a48fe30ad48dc82b514f6437239ec2b514b91b1615a851d15721b1439e8129152e46843f8867915123ebc47a90ee951319ac2dc890715123faa3f8c2b50fe12a5e2a182b50a3a1fc433c8769151323d48b247f19fce23d48b046c5825200ec28e82b515721fc48f3919b222a19e48f585430602292c34c807910ba3d64362925e8fe319ac54482b5152e293433c87f114f6446a55cc021003e445488b83f91e3d2a5e15a9117233e29ec526468d8d1a1c3a544c54309fe421454f85b9120d29768fb867923f529368618679218d269603d8ee292f30a0c76b473d9fc623d48ae45ed85521cf2290c7250f0d13fe335800d007601fc0ed87dd140620b424b8493092216dc26c81bf0bda1c221bdc7570d150ad61bd82b502521a044bc8a9709fe2ae429089a514b629347e74521a356148485644ff856a04a44bc8a9714ba13fc8d44a5d92f204a454b837b0d020ad4335800d235642b452e849f010617140ed88950b7a20b400f81bf15123d2a4bcca97155204a415a8fd30cd60dec54b8aa9123604a415a803b157242ac4bc801f1e912ae61bd81290d020ad42a191ba8a43127c2e286c3111e22544429273085f14842174aa98cd62a96006850695130de460644ff8a86127c27f497980fe19ac006875712f2280a1bdc12906f62a2205fc1c1017d2a8624f89d695130ad4882437b80422a2424f837b13ae2a82551c4f50233142408c4aa182520ad4855437b80422a2424f82b5153e17e4094837a953f04a48534a89856a04a48828129056a46a409482b522962a5c0108129056a) (ReplayFast.packedGroup 6 0x220253dd0fb0dd643e253ac567251e13642e2801114ea44e43e7913b070629ec0b587de95930e0c16f4ac7900a314c155834303ee0af4168806911812b0e093812920992afe093901c9577342c5ff8efc957316dc1114a9f99d62ffc7744a9780f601fc7744a8f8fc21f5443286e305be0a7c1bc81cc9517049c8304a5582522952420c06700221f3c8724731864226ac11882770d6e1e4439787310dd62102544c2891ed1257600f895c950b0a241194a7d824e40d2321c643251d29ee16f926b10ca159c44b8b51251d29d6094910494cb049c80a4a538d4609d2526cd5b150e0e945eb89211f65292e0939068946b172423f4a2fa55a038a506c28d04d927f637d92b485872eac5a4824b0b2608ec11882c307c630d420949ed893e020c4fe49e5837e059c16f49e1986a0192441c6a31105275e01c8e8c93a30aac5a449bb8e8e1d0c53a928e87f304ac86b812b141245dc4dd812720d2379c3528bd7150e246c1d284d91ff60fe47b949bba2ee049c03392071bce4894834849f0106184c7618bab0bda2d224d6c01b007204ca4d4c1db05051ef61f087bc933b2ffc14487c6932b003416088e493271cbc394837113c9202e350880a931700dc6274979a05600ec7d9496d8c8e14ba4aac49f010626ea491c5af18112476433875705be27447f949078f2223d2113c6a1044d23d617b872e91c74ad491348d9a2521f3c8934067824e019a469c12710ef04ac82b47eb8b8a020c24f878e81971a0488c40678196416c0948009001a2dac03380cb2091019e006800916d6032c033901c856b125c11141358cda161c3a34067826a019c3f5887680cf003400480cb00ce04d443b8a5b16d619b4335801120e2233c459413580ce04d40108877154200240068b6b01962364838413580ce032c004800d11a6127c09a89d7003e006c5b582b50cd623d454788b2856b408c340903e826b002400681351421019e43b88e30fd619b4008866b00ce233c15a48e38196019c46cc67911bd019e0658067001200345b5907090ff0ccc39d473d97de25aa09ac68116d628d2033c73d00ce008415a801f1552032c335891b024e04d215ac0cb1165019e39e8aa90d4e032c3358009001a10ac03387010d0a246c43b85430d162dac554866b0012003481e8f8f1a160e8415a8c4f055200dc5458e5a80cf1cf4065887700ce1a0446f406780ce00340048b6a80cf10ac3538685019640bc033903c822300341ec82a90546002408840678196342c215907900ce21fc77e4877819604ac004800d16d641a243ac1271f1d214e1bc82de8e7b032c39e47eb8042283239ec009001a2dac83040cb8256032a30bc01f1e45184e00d84ca8beb11540f987468997116c01c89cc87f30a7c3f542b58cd600344b64101825246c2070c1291fa1032e08080cb01c2020430b82b481c3032c265810101c245a45548fc100fe426a070c0cb020223d47fd807f21ad032e15a88f50196132c0808ffb11ea19ac0708a9101c219f401d81011022487a070c0e1020244aa065c4cb01c2040433585f50c26007c00d80cb21e645a479a8aa91235032e38080e1020210ac33583f911ea032c39b8ee48197032c4c943f9a23e0fe47914613820245dc26581010c26185e47a8ffa8c27184c33e803b0fb220ac3ea80cb020219ac006873721ae076c141822104e609c41bc829f037e1c242db84d908a6125422c8f65132e4812309c0e1020219ac0068d5b223e2f5c1ec84d9053e1c2484445f582020384895868124450386094812b020203848d843f987f21a1227fc7e710ce1b1a070c12b0042038442984ff0c2e1c0410781010856184c080802101c2214c27f8617120e1c0439e9177041e10ac47a85f51fde128441f485381c204044d4812b004200ec525808102024334010803b149601e4380820f020210ac34283f91e1d185e0708617004213fc09581011fca23d48af4617820204ac860461380f6020c2fa8aa913d917d643a8ee489ff00ec03f8a4a81c304ac07044ed9f8619e47e344e5932a209a256c49f107d0dee13b809704e20a7c06f4283847608e41928a8481c30a0c08080e1236627840808679235e467425691a706f623d47e844ad8202365c8ce80210cd60034554852912aa3f420b7c709053e0f62099c08310210386141810109960384099816e88ef13b4272841c839f160c276928e82df487c33c9222826704041bd8ffb11ea45da070c4cb0202073c5178133020211dc010803b00fe1f6495687dd105a206c0ed866b0c2e13fc49182f70a7207042fa8151032a082c0b8816f17ae159c2c882d709b211540df80e108b2184c2568858839f04040e7885322d223d47f7485382021cf65548ffa839f0404903807f004200ec080866b0c2e13fc49182f70a720704100815104162f5c26c8de9039d132e08091f0873f4a3c625866d073d11de6f186791bd90e7e2738c60826704cc9028aa91ff10dee010849f0b790ad60809176850704040e9c12b21ad04ce33c920915523ff2081c45911ad04060808133020619f487b4101825204040e98543050611dc099854300420ad434588d922950ad64839142850704a40e981332296079e2a1802106021a6442e88a30e7a00120e9c133020619e48c24133820619f4080813303a6020c040899c83a704cc081810103a60ad42a1867d06f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40bc685882305162a7c1fa822e9387019c00886770dd6049c033800d205e418483b8abb0942282a364c0bf0d91238e2508efa901b1db4250826303791b2634f90708a1b143414586b9967608ca332c5c309b2270a2ded1b5025a41b2256c62f0f7510be446889913d90fe600687e710ce2dda175c7e710ce086c099c6c905b904060e78ac6817f04ac09980bf128503866158543235502fe217813307f204044ca80bf13b60384256810914c102fe09483f9085e040435c813315da02fc084899505d63f5a084c021001a01fc01d81db0fb21f5400282831056498411f925304ee09c4139829f06f20422175c6b9085e0034033813302022bb405f8995090e0fe401086f308f213640b782eb0eae22b461585430cc90bae4ca8fd282df3f646d3816e817f2654033848707f20084004800d0b7a01fc01d81db0fb21f540028283255a498411f925304ee09e41388273053e0de417580df028602fc7a146b9826629fa080c42f0266040409986a515da2a422dec1291f9d10be54d8133825610bc35c8133145645dc1fc8021132a16f440692068d2301fc348480d9bce2a047fd45bd9ff612b624f83f9004216f2099c12b0d4a10bc9038a2b0d7210bc1fc802100ce00440418133095a00ec432867111c645dc7fd8383101a2012515c42f03a524761a1841291bf13a494746b9885e190e0958a4a82eb01fc01d81db02ea1f722fbc127207d11e60068642886b049c83c442f923a10d48c3891d086a11e4576842f0bee0fe4010800d0a0e2bdc706900f024e2f5c1ec892120f917de8b88af7243110be23c8aed00ce24740088677086a0fe401086ed242a2a1c2fb842f231e2bd47e445f788f2247421a85f68d2300ec0ed87dd0faa00145478283105a4984192823f047a086414f82d702131c2408481be8bef0fe401085f7001a38140938bd707b2248483c45f7950e402a23cc91d21ca10d623c8aed00ce004433b86f307f20084348854306021ae462b85f70b1e159c8b9845509d2049c22c8fcb208610d43ab888c8d2311e45768067002219dc37586f30a3a0b541fc8021130226442e3838311be30ac55e85b9114621244428437086a1abc348925291bf1bac8c286658a722a1c37583f90042083c0f48bd7074a136414f86650e12237a4c8d18d1c222a1c0938bd7074a4044490907e930345bc515921b132a171c1c18af31fe911e603380110cee1bac37983f9132211e457c89810a860c043c985b911b629c24c0c067002219dc37583f90042428454381271302407a57cd09921a62bde2a185f6932343ac2a185f7214911e62e18478923b2644576891d0d4a45b248ecaed07f200840338af7123917de1fc802106021ae434785670bed247633880110d4a4ad45459217070630ac48e88ac95ef150c29c8aed0ce20fe4010806700221a9495a8a8b242e484c2e3838315ee0bdc39787910eda24744794af78706008434782dd111a23cc42e876d24c2086c10c86af0d2210ca57ac5c707062bce03f8af1807629660ed8a590fb92bb62e284789323264435290d09323019c23c85c30ce2004495a90e688f3127c1fc80211322136423c888f112a22149398433145a149a4c8c453251e11642b38991104d29e653c874295bf150c7d14a91825246a253fc127138b04a482449438252452a47bc01f12851e06093903c885f049c82043f987f21e0487b43f991ee10bc3c089c507f105d640d8174938b1a944598129220a27146af83a517ae0a7c26c8709003e006c7928e83022244ec4d6c5c712bb0e0c5ad42b58b6e0ad247bc781211921e6304873e8f030fe42178a8700ce066c35288f70f0229fc093891b207a3ce401d895d0a8646143759186864f0c9c43c4781825214740068a8700ce066c352842b00120b0c4d684d909c21e0414f8a9115bd2a7e143890e9523246c54b8a9f15221c2254fc067001a391c54f8ae7894e184a56fc06700120b0c5438ade8f031a941d281cd04e20ec4204865d072e2fa43c0822295bf29d400d88750d4a019c006803708b6265c0938aba94eb049c72d49ad801a114c60c86590ca2199c2888529091e1a842ef48f7a13e2afc54386a51236002403382c31ce23e8478984a700f2184a39bc6590ca214442ef848e885f0fe453a8737085e2afa398c1271c9510be1fc8a75135a171452f888f110a127c44a9273085e14e44638a5b0012019c56f82c30e6e235c22c88f70e6222a256fd09f00ce0fe453a89ad093e1cdc004808314b6297c46b89d3111e14e446381270e6240fa4d6c7371515210617b858e8e6f1cdc56f89ad0012019c161849f1082150c87189ab05123c4c738807d0c25210624f89d3000610dc62b888709b2212c42084790b86439a4d6c00900ce0b0c24f85c514b6297c4d6888f112a22144639273085e14e446b87311d992b7e84f8067093e00240418a5b14be235c4e9888f0a72231c398918495b301f47824a898b8e0e0c0df4737a2da4344004806705862b7c54485430e6d2a2675d92130036116c4d5899715111cde39b8ad895c30e5c01f473780ce00443e790d50012019c16180110f9e1cdc75f803912b91cde00886a30f9e265439b8f6c85872dd41614adf80723aea56cd2171856228c44280670012374c16181991d7529d6459908d00ce0fe4891849f14be235c447889508b22214939843314ea) (q (ReplayFast.packedGroup 6 0x137e1d289db081a17b20efcaa500ce004433b84df00fe00ec0ef42ff80ce004433b86f308f2136409d8aa50e620a6417f85430d161d5c3b3883386020baa3b3c0670ece00e43f2807b12ca298476c476798d6298471b42ff954a019c00886770dd60bfc3b3807b00fe3baa3b3c067002219dc37586f30ece26444548e928ecf2a9403380110cee1bac3798109132222a472442ff954a019c008867711c200e426f807f03bf076c3848a8f053e0c9411e849c81870bec080873100ce004433b86f302760b54004800d0216077c3ae82ff0006007c01087670a8620cc48d876f225227ec6ac85c705224c14061878903b610740e78fb08edf2984204876e9067019c00688d71416118c24b840b0daa0a441458f248edf00245308a9f15c11d9e0108067002219dc375849d002219dc3758009058644da26fcfb919de298217fc067002219dc37982ff0a8628ac345890d12390bfe03380110cee1bac379898100ce004433b86eb001a020c46b85b908b2118c01d82ff0ece125c250840b0daa0a4479d89951dd50bfe00886770dd60bfc4ca849d94f6361453042ff80123ee41618fc683bf019c00886770dd61bcc006876f0006007c010801b11c223fc0ef83790706202471841df8b8a27fc453884b12b622b4433882b1416126424e854305ba4c140de82ff03b6077c08388331142137a47fce251cfa32045ff476f80ce004433b86eb0de623fc2a1868b0eae28ac486876f0fca00e44eb89951c8124362cf84ff22e51dbe03d868b0eae219c03380110cee1bcc48d82df064a1dbc4ca823d1dc624347d8491b86f20e0c4048f6e91ff23fc75e80830b7200ec74989951c9123fe2c7898091c33a146468a6090830a6470a8e2d1c62076c2a1930c8edf43c48b98f33108207ea398c73111fe019c00886770de61bac398813b017e00244708aa512361dbc511803b0586401c508900291c302fc4708a1b010602fc46b85b908b200ec4f69003132a45fa470c0bf00ce002490588d708b227b447082c322fd288e01d8fc2943748442cf920c8e6302fc033800d1436019c00886770dd61bcc09d80bf0e622a9448d876f007600e4722491b80f601fc8038ee72006246c508c59f1f691dbe09d80bf0fb21f94415868b0a861dbc91881db15111cc605f8a11017e019c006858f2422374490683830b8e167c398912100f62ffc7b34a1b803e008400d8e291d0232145ff4a119d8e3b2c75c854301061992080c1010d3e006c50888ff804202fc033800911fd284605f8ec4941f219c28d41018ce20404033819a82030bec34f8100923b45b403380090586448a454c3830b8e1cc23b3c7030d85040609d80bf0ece482c0ac80bf0b8a020c46b85f71152083c48e810122f9247601d90009153020c2e285f7007602fc0338009115223fe47082c322f9238605f9130915300246428e811d1e391454f83a1104624744024767827602fc2c7920a8e6300e450d87dd0a921c9e415886315191b060ab88231239163e2e280830b1d16e62e285f685f71b0400d8021003e000c033801105f619dc379800d0b721c9c23c84e71e2611ac45485de8e4f019c00886770dd616e4398872700ce002484f82c321191cc603380090a86423c73982c321411c9e004800d1cda398c70c89d3053607ec24b87268d8304ec17d86c10022019c33b86f308f213842738731154a1bac05f80090ece1d74470868b213e438c16184ff211923862a18adf21be350403c841d1e2a20e614884be8ecf02fc86e82991f4201e478942998012003426082988e63019c00886770dd62a94398868b0fca00ec7d047318a86438a360c067002219dc37580bf0e621d9c360473180ce004433b86eb0de61cc401d88391f4e3e6c56f86649073019c00886770de620e42a18c5709b2439c5e68995213120e603380110cee1bac4ca90a08d8320e4444868b10ce23847cd8d2d219e01e47868a6110121b0484348e180fa020476b8f9f199e298440486c11f2522a614887889113434c0408fa29073150c56f808121a51d9e4ca909e8e631d9c3f2873121d519963328c568ecf192c3f290d30e63150c34546c98942274a325c5c30bef1f942fb45b9817e019c004908b0b7239ba2fbc549113223822dcc2c32139163e01c85491436159c32543f58a8620e217dc69f017e437209dc3f50042006c09d8a11024e019c0048e570586292209dc3f50006007c010801b00ce004436486770de61bac03387310bee150c09d81270b7104ee1c185c70b1e30ac98282fb114e22b44158867037a0b7c1e8832d10de091409d8abc8bef00242fb8889058622a2398c00914ca1cc41618a468b73002453e9043058639821fac12707e914162e48083107e1db424b87910db10fd683481270b72019c00886c90cee1bac37983f50a0a41dc2cfc5430b3d1416006904320fe150c180868f115a22344ff8525020a141483345b980ce004436486770dd61bcc1fa8127141e23fc52390210a860c042dc868f10ca236c45682dd14e21d9c2924a0f944623fc52390210b86150c1808a0f0a491b2609386c894c30024006828b1785292e00886f325c528ae08189ed8a86307c4ff45bf8812197420883970b7d276e34e841d07b212f415182a90446104c300828f0db10fd61fa8780938717148b943f58c862afc09386c9138602fc033800920e2) (ReplayFast.packedGroup 6 0x1db2084c067025205ec05e9119025202f4084859f2341042609480bd2342049c0108129017a019c332869f002200340f5916708f212744048909052212fc15484c5072e102c084447985560ec423c4665817a47ea282c6cf08d512fe004800d1012242414883dd175e0e5a24ec5c70706417c7b18fed00f62bc223cc1a7100a0f6c1cb443588b221620bdc69f001a1a44145817a876b171c8f742998bbe088a05ec51d025202f406191bc82df1a7c28240e18fca280c456849715721492068c7570a3502f609480e10042007c03380110f9e030c00683b50d3e19dc0f580d11e360a4440487cb0f1202f41cb86d3081e28f2068c69f00ce1a4423c80d119550386406806700221dbc34f86770dee030c332914b00ce004434f86770dee07ac3e780c30856265421a8775093a033407088ad0eae1f947e7807b17ae12fc14c8edc81c300341ec829f132a030c0708bd709b205bc38487651855038607091ac893b1a4432a849c886b1a7c4ca812700ce2b0c21a888b14aa3e2c25f8c2b00fe27047284665901a019c008876f0d3e19dc37b81eb01861994515914c8ccb030c3b780110d3e07ac03386770dee203404187cf132a199428d8a2b0eae3f52332cac311161992406c0c315351dd634f8995007600e47e78cd9097e38ea3b7c1290ecf030c1da473d8a861992091c2d1024510d60938d00876b02fc8dc4283807604ee04087e082130ed436940c38212030c91241098212030c8c341118dda4ad2084c0c3086a044409d873d09fe008406181090706171c5798995201504264ca8021017e019c006876f0076042403f81db0fba1f843ea8283105a212411f821704ee09cc1bc81bf0b8a1d9c90e476fa01e404c39a90048e7b1a7c05f922e8a0b0a4426086d48277030c87241118276030c05f908d02220e0c2e3800d1ad244cc34f899507b23eec14f807f03b62d6c46e8c308223030c09d913f05aa030c09d908d00ce10ac00892b50dda033400686a307b20aa4151899500ce004495a86ed017e44cc89e8fbb060a150c03f84130a0a3a1c088824f11b226a445289fe82230034351852907b2044439e4767a41e1cd490c475380760204325473580221a6c3a944ff8042150c27f868a8bdf1e7c397413b82761a94543876702b21cd4061806708560024348876f0caa17ba39ac767018604ec05f91810856056406180670d4a1cd22f7c663058617ba3b7c00d0d220a2c204841b056209c23b3c13b0d4a049c05f80670ece40ec67e86908ecf030c033842b0e6b002400682c307421b041ec82a90e632a7c41184128d83195433185ef8b1a30222c7c4e7251d14362a192328a0b006c01b8c4f0d1510d6061843488f3019c0088677085600240068691051611e209dc13b01860b5405f806708560044004800d23021a7c348828b0cee11e632e86670caa1f1c13984cf093a1dd436c41d389423cda09dc067018604ec00482c3017e0e8451e81d3241e02fc764847921c1074e033842b0012003434f86910516074a23cc01b0b1d0bee2ee803e8277049c09d417b881210440bd413b818604ec033842b0012003434f83a10d220a2c51e81d38cba199c3e38734827702fc83a41018d3e07aa066c6630a19030e06180cd05f604048bb813b05aa1a74552801103d6019c60b842b0a0a074c23c875d097e143632e856503d111e673f81091c85074e0338011182e141434e8479154a07ac01e829903a601ec03f8ee483a704ec00d8aa5149a04240e983011ff9141634e847909ce0b5424ec691093a137e32e85de897f1d745eb84e709c2003426f40cd8186019c066802105f6292c08582d52256127634f876e851f076c0df40cd8202030c03382fb1496127414780cd070645ea066c06714960044879917b22d21a7c0f591790602497c1fc886510ba23cc93080cd0a090a3e03382fb14960404061850d051e020c03f84bf1fdd14361c19226851f030c08082fb093a04ec008869f03d62654286828f223e3fbc904803b0bdd0a3e34f8995002207ac0338a4b018604ec398828f00761f8443286c0851f1a7c4ca801103d6019c525800d1ffe33947fe83d924be13fc2f6886511e60a3c282473182b244bc4bc8fb30b922962286c2fb0d3e00440f580c3020212740338a4b027614343f088650e62447c92f92088e631f84432912b0d83497c9148ded0b9202fc3f087d9143223c4415880c893b019c24e8d790d231a7c530449d80ce292c085813b00120b0c2868691093a020c6e781de8d230de401f81de8a1b00ec01c8e43097f1a7c4ca449d80ce00243f0886505ba0bdc232c28b04650bfe2508a1885f7030c05f921e83bf00241d08a9f0d81074e0068039119a49044328b468203074c061c13b05f6019c00881010cee1bcc375873101862a9423c84e109ce077c001801f0042006c17f8543093a12fc0ed84650a1a4c4c795450d8012003428644bf954a019c25f449d853221041c18e3085ff019c00886770dd60024470875d05fe0b0c24e42ff9aca3c9c41c841c83bf030c0338011020219dc37982fb08f2139c27084d902762a9439882ff03be150c3458757106612fe7e2875d001200341618cd309bd077e3ae8aa500ce004433b86eb0de6077c348807b00fe3bac6778291097e204a348c7670076076c34887d9231a20ac54447678eba019c0068cef1f8e))) (q (ReplayFast.packedGroup 6 0x10940ac80bd0456034455082b5200200ec3ab863f1132159c947817f09b23de4250847a856b109435186f3017a056402e83790456040440488cf058200ec257863f0a86159c15a8f7c8583402427f8fb681a302f40ac816902da01741bc822b0c7a0b040688aa1200d0b0605e815900ba0de4115863d084a0404806803b095e18fc2a18567101a0ad622a84a1086908ae21281cf01160aac62982af002609b40fb82cb043e0af40fac05b1181077e376869b0cf2121a0b6c16d2429071e160808b11c905b60b4842502b202f4215816d0d464c0c38781f503be01fc01d81db0eae001434592610a86071c3538a43242605fc44184d11ed2448c253899704f21ad458b41c780fe00ec3f08865000a49843ea81db14721aac3f882d7038e0de4371800703cf0a7c52941df82d205b4351842526061c3c7f9416d82da2bd490b416da42e05a40ac80bd08563fcc21282d5039e022c4028c5308f20abc00983250ce207dc0c38621057a159c53c805b124611520b4d18722da10940b4803b0eae12bc44c854314be4614080917c82d301741c18083084a462437986a3256a05a455084ed1f86079c4678fa882d3109437992b50d4601741bc8083017a022c550801304e645f411581eb21ee079c8c240cba3fa032c01d875715ea22b444c916302d212bc4ff8a5f0a7201fc01d87dd10c6001493091ff23ee05b488c879723f505b637991fb14ba1e7c47a86aa82d301648f440cba2c601648f4805d06f20e0c8ff86a3034e3fa202ec5c50106017431f87d90e4e1f7202ec5c5010601740df882b10c2229c16f816d110101760b4879880b3077c02c805d0196109c0ac80bd0a3a10ac0478a810026009436040cb8856147405e81592016109c283808d09d2237c350869d08a6168c39b858d08e619343128adb09ae123a02ed1fd00b3077c065805d0eae016405e868b0a8601fc01d87d5084e023c35280131502106c15a81850d021da44b8829f11810ad60188d6480bb109c05e808f0d4a0164215851d02b2017415a81850d02298a15ac08f084e02f400982b500f600c40bf8ed8856b109c05e808f002602f428e803112e219d442b8e36838f01fc01d87d5160e14e40ed87f105ee0b5c45040e188b6090c5da40598856147405e815900ba109c02c817f152d0166215851d017a056402e86cf084e023c00986a5041e1f6400287d50fba038441583c524c2218c29f853b0e320a7c151876902fe0d8c22d8243099623ac15a805700b208641d1856b0a3e140c04d815f037632640e3476983b61c2437184d9064a114c294823b082e018c12d46cf811e02f401d803906c725c4723405d8eca141c04684e911be073c15786a108a615cc0fb873708e601741b1456180621582065c1df011e1a943b788dd03be1dcc3b486a5084e1b3c2a191fb019606123b4c08f0d4a1dbc21380bd0a3a3ebc47080e118021da2470c0390026009c71f477383be023c352876f0ee6237603f8fe88ee7077c04786a50ede237407087d9000a1f543ee85391056498458388630e320a7c7f481db0e12136441085b715e606ec1bc81c116ae09dc92082f705ae1dca38cc6a5011e0734138837904ee0b7c38c925291bb023c21380bd007600e400980251c7d1dbe15582c111fa1dba0efc1df230d228648f8152820f091408341dfa2c62284335850703be3f14367854321ee1a048c248a1a2c6109c543819b0f9e1bac45085430d9e3f123cbc28b1355077e0ef9163011e19ac28380bd1f8a01fc01d86cf000a49844b887f11d220de43cb88ea8fe300ec03f87dd10c6206c29c81db0fe123662db8af283bf077c454c4270f9d077e0ef88a905d62a1c45048a985d64592450d18d15ea3f1a445c5b7037521ce03f8ff28e1f0b04387484186f216549204839832a054a15ac549056a27323f8caf302861fc416e4833810e2ffa409c86715910bae352854305d520360bf8f848c7b171404183830a3620c443389e50c791e26961865703ad1dd601382308ee3022c139470f8116239a2f4c54306021c3c29185e905b51dbe62982ab055e2e02194c8ad111a0ca22b0c0251cf50bae047802106020bac456888d0ac11db6439876c8ecb109c4df46cf80fe00ec0704479811611e2283c08d0a0d164e3cf931c893b1a8c4ce446780423082084cbab16ea092c2c98281093902f605e90c502121a8c008806702124c0c2338109017a019c00892c92349119e08480bd00ce0044004800d08ce007c01086cf0f9e1d92367d0ef1ae62ffc798446788ce1b3c08480bd00ce002400691630ecb372c88e88230742301c1c987308d9f0424033866580221f3a233c109017a019c00887cf0cca119c2a1920088cf02f423392008ccb004403381110211119e05e830107f222b423389ff23d9167e09491a0898b16843a342af86860abc11e44bf847a1d143a3862f0dfd12761d38412821302f408490c488cf2234456800d0ac1042608480bd23fd077e375819a82f7007c2334109821202f403384bf23fa37140ef9118821302f409491a1024e0e0c01080bd0212171c03384c50b3e19c435284bf0cca14e40bd905b017a3fa48fb849d23d1199605e8c2b114e212c8fb8a5f23d1167e05e84c500ce00440c291fc898b167c33244bf817a458a24ec03b0ee105ee4028c53064a08fc16f885d10c249844768219120e) (q (ReplayFast.packedGroup 6 0x9ee14588e6827b270421280310026270c13d813d0ee5270e4e08d7100ce02fc117828b1af9270620b820d0836082c50e8258937f033468549b5819a33f46b88d7900b2347a4d4c3630b191c8e1068207057a360215fc6fb072a0bd2066c0cd057e04b43918d888fff1ffc02b499d872a00fa022c0910cc6199c0178044932f32cc00e8d56819b03346cd4991817a365a4c0c20d0412008c06042fb8bba0bea1a4c021043105ce390931b029d03360668173025e081c105834903160d146e54349819a04bc16a8417040e102410583490319244617b892c90a7195432e805d0bc11d5635182670bcd1c56104820b0aae2d321a4c18b0b020d22064d25f003203222c4c7cf0b7d119e2a487e10b6e2194429803e85f7097401f42b3932216fa066c0cd132e0b54103820b024e119c2128715031606344c083250ace0acc29c8523115a219c16f837905f616fc35086ed0c3e179a159c42512f20b5432a82090836082c0a78151004a0bdc16d886524ea149c2db85bf02221a8c376872511820acc3c24467824e198c32a82070412082c233814f0eaa062c2c483451ae5119e09380cd12f2355c4cb85390ac636ac4ce87210eaa00942b3891108cd267629c8127133903364cb82d50412082c09380cd0066053c3908539133b0bdc103820b03160634192856713e1265e6df89811be1265616a80cd8cc619742b282090416053c01880cc932319fc08845bf8caa16fa17dc6550cba0bea391c20704161c8a4c0c2070416049c2c3818c92c3338c64080f91969244661d8daa8fff1fdc3ea4723867e062a06ec20d040e037439144cd806e490c4754483882e083420d820b04ae01b21aec4170836287a172c4170822106c2048980817702ec9804043808604a405e82e50256365a172c0bd0256030c6df41c98042083410589cd000a1164930835d00e9010e0e48043004a0172021c2770856199c32e8be903920b9412a8483099a010c2158667183231f2021c4970ffe2444021884911d5244604789608fff105c208841b0812329c07c86cd99a607f46ab404380361ffc3ed87e1104e00dc02180a5192d13360e4808f084e24420e4c42b0cce19740e484cc85cb00fc1308427122210ac333865d17d2104420d829d0d9a0b92482c2431a9d0b9601f842b082210244c883970336198c104865d04161bc417286fd1209264601f839503361bb437c80cc9303339407c8a9492f300c4190872092e7007c4e6495b841a082c037446996e2009c2158663041a199c10583210e4201bc05e812b08d2030c6cb492980ce004a491c5b706f200fa2aec1a10aba053a38bd275112e1c5a2adc55b0abe10723ebc6f705e107ce165825883cb07940f987d70ee5247e316858c922b16ac48a491d921a08f41f48412923712843c74917867a243611d82c50479242e34d85e68b5b169c2d68532920f118c03847358dee1d1439a85a50fad1aa637b86a891ff0b4409248fd8b42181c20e48f587ca063c99b47ad87761eb21c5c38b13e90ed647a90bf076a479247ac8f523ea172486048f58b8a170c86548e78cfa08ba472c02510e11ec636587b090d70f8c43548e187b60d3a46ec683045d22862e281ba91070b1c138477f810e0a24136473986d21ce225ac0890f8e107425a877e8f2b0d9415a87952549203e3cf869b18861e1c31485fd0bb918de3358087101e18da198c33106120bc2438c14d02a618240eb48578de20bca39cc5a7136905960b28738851f01fc14747f38fe6203640685c50b8e475a406d1db0b9247323f9d0bd216e170c85a47f18fe2424c84485c3210d1fc697685c90b8e447a3e1cb7d0c6a2c6411e479998be13da3bcc6a5011e0e3c98c4773806a316a3b7c76f22f6426c2e491688edf1dbc2e385c321311dbe4e190a48ed71bf409885348d2b191c34a47698d3e2f423a6c08f0d4a09c239bc1310b020cfc0c947358dee0cf43a547278386318c0d94719850e0c34139866b0ce208cc00482f28dc703cc4ec80f68c931bf432446e1853a1a7c13a46d58dee0bd2307c60f03ad1b3e37785348d6b1b5436883bf0c0e1eb2353c6ef0aaa14ca34ac5a10e991a462fe85a10c4a107231fc63f15651a2e03e84a108fd19d62e1876a8c9b220495c86c28c7f112c5ca85348c7b08fc18a46159566111c2d08bac8ad712ec223450d8b8e2bca283d2ad0fe50ca62a183288a070c844ea44eda00201e47bc44cb8a161cda1cfc39f1735127620786e088f3021c24e4227884e089a21ac6a10c290ffe20a83fe87af04ac1eb42638f86098a1fdc08b0edd0f5633c8734874700c454f439b8cfa1a421b1c429122d094e018825285af021c3bc42c18dea1a5215ac6a310e108ae34e83d482f300a40bc42058dde0e6a0d6c02312e505b610281ac82d3022c009867301950346212923e80b3034421280590036007c00a80bd02d2004c043816d1c562dd45a482a90546097c485416d81a2109402c8015017a004c0438021003e3c920b4c0d1084a016400a80bd25ce016400f8f3881a3458c02c801b003e005406881690ce6003c33782c3133a388a0b4c0bd25ce3d7a068ca9300b1032e4028c53034e1dbc1ed892880bb109c1fd405980b2032c02e816d154248bc0b480d10d46071c02e816d03be402c01d850d095d034602e816d0c7a48d202ec16d00ba0de42e2808302d2) (ReplayFast.packedGroup 6 0x15f42e4834f17bd16ee2cd8853018209f40a1820d040e0af46ba459d8a922c540af8a2482db12846ba41438caa19742f0801f137e05b42508d2d19c600ec0ed8431028604c437e8537013e159c0ba8b71064a356417882f70e6505b632a865d0bc2007c4df84170822106c204816d06ae34b46a58ccf14e6170c4994357841610c46718cf706ae17245124431937e10c46e7894b1be910c64df8af30a1a17146ef4357937e338c672864d02c617e20b6c6550cba178400f89bf041a081c10581310dfa14dc3b585670a721b1c62e8ddf1a5a338c0ed8af30eae05d44cd894d0b8216ec4468357086216740b646c78caa19742f0876b0a72007c4df820704161b1c4a28ccf0b922c54512815b24b1251600f89449297172457946c7803e26fc3638cf6928b26fc363c03b14050a6632a865d053109f64a58d3b0182214c11185b7137e007c5798cea8183214c2cd80c1195e260c13e82230b6e260c4a2427d9a4e36ec10682071b5e1724363827c8183349c6dd88530caa083410382090cba031404380c1002a25746d785e10b9200fc13e825d01e525761068209010e030400a82230b6e25164ae827c81330834103820915a2291404c8944930700745b88d5492bf2dc465248538b360de426f8131007e257c003885292bf0de42cd86550cba00fc2f084d5039a260c4af8d729307195432e803f040e137c09885e1039a0a7c26c81c3085226fc10682bd067a004c00a8cf30e12351a4afc41b081207f415845db8076076c55640459876011226fc03f0caa137a0b3c7e5065105864df8207041605840b3899a81bb195432e851d0b86176c06e45078a0e1f624aec20d040e1b1a2cdc9bf0caa083410384110cba10241cb803f0b6e178426a81cd09b20a7c2cd8d8f1a4e36ec1c18b5b19ba1b1e15e8d708b37102420883970caa197401f85e1039a0a7c26a84d9137e1b1c691859b003e1c2466c81fd1b25166e2cd8caa8d8f102420883970caa197401f85e1039a0a7c5ab84d509b216dc2df86c70dde257c4ae809103361296208841b0949257e4df84d509b208341038d4b0b36331c00f870913051b1e2048411072e195432e803f0bc21354363895f0b36331a4afc1cd053e135426c803f0b6e25764a5859b137e327c4ae8c968d8f26fc2048411072e195432e803f0bc2073414f84d9041a081c00f86c71a821c2467782bd1b091b1e00f89bf081210441cb86550cba00fc2f081cd053e136412a85bf12be252c667803b0fc21f644248865255a038c07f8c6f1a3e2dd43638d1a92bf007c4df829f09b210a410682070e1204ac4af8383130733dc15e8d8c92bf023c4a589bf02ee31ac01c80c91126334a4a5c20d040e0af40fe8d728b370834104859a928f26446c74933807649622cdc0890b35241633c8b368dd3083410486e88d83008c360898091cf1a6c21192ca8f631bc459b471582561c52399c01d24811a4e33182090cba082c34981508dd30304360c0430f8d1ab6106820910691a4e2b2812b0e4105960b284170cc61d7c6c482251ade033420b8409068e10943e782e30afa1a0c4da4165819a105c1128409068e04f4391820d040e104420d820b064633f46c28d4f1ade0c040b2844d1a3e076c572894701b20ac456b4467841a0824208841b0cf60eac14e42e38de61d1a112d2a50e46106c20482b1084a27f415a83950df61a8c208865d05c6089419e87b10bcd089617a82ef0476089441b42e3884a27f415a813d0d46198c20886670836077c3408183053a11cc4c080431b6509f60668d2719ba2bcc682413d8e46033433186550cce04f422a845304fa0e5401f84f50bb21ab42c6427d88a61c8c32a866709ea04f422a8409019a105c171834b0afa0c9421286c10ace1c8c351820d041209f4473801300ce24142338c6b19b2337434181830756334c6778965119a1cca233c4550ace15f4033890508a61364106820900761ba40ba8d2707561a4c4b284671a611ba620d800312661ba463d829f0d062302499c019009201340ed8d270d06346a026c20d040e082c4a5804d12652416066820d041231b46658d0119f2341c682803700fe0eac23380171935239e20480cd082e0d2c2be83250ace1c8c00a869311ce31b46658cf91a0e00dc03f846691cf00542be83250ace1c8c4738c6b07fa339401c896508cd239e2be8015064a159c39184170822106c204803b02ea29cc233802b12c91a4e06686931a0109f609e84550812033420b82e3069615f419285670e461a8c10684110836082c01e817900de01d45ba895f002a002413e827104ee0a740ef88e7132a1a4e3498cd891cf03345bc8d01117a343a171c425027a115436084530e46195420b820d0cce106c105823b09ea239c1718a1704b50b8e5ba868305c51b0606686630caa1f3c4d442e3882e106c12d86630412199c32e820b0d8219f411084d705c608945b681508d83109406687cf06c61b02473c417041a082420d883512be096a374cc6b18de00ec5cb469382ea348a09ec20d0416270403a8c77019a1ba409e869319f91ba6391841b08120ac4952469393822414066841708120d1c4738a771ade105c48284250d46198c20886670836353c6c4845b0de635c495a81830cf61d7c6c283230dd20c045a186931689239e106820b11cd254e3918cd491cf260c4a980511365)))) (q (q (ReplayFast.packedGroup 6 0x3712023c20704160134023804b133101160288045197a010c00b807508722dc404c809b0e2a010c34184230b12372a04dcb710ace010c3318417041a082410581790e2a054419085bf0ebe0b8c648409980861a0c21180cd082e10241a580958e2a162203ac20d040e082403a893d012a294203ac20d040e0274049894c808b32f4022801700860334331865500ea1c542c5407580860834105817919110146021820d041601d400e801900a2319a03ac043082e0834208841b0812082c653801718e601460bc8996808b08341038209129e024c52b4043813637140fe804308b201d44ad8099137e36cc0288497008a184c04d80c109823714104820b18ce007c50185391696053c63c80c58256030a03ac9bf018a36cc0288497008a184c04d80c10d3a13046e281fd0412082c00a8007004a319c04c8c6b0fb2280c0ed8075255a14e4018815118e60bdc1bd924081af1c244748174812f19e43d84043812e00940214097937e36cc0288497008a184c04d80c1098237140fe8c67013225ca021c20b0836026c02880c1098237140fe89a3047e36cc0218497137e10442048097000200ec2198cd5111a2dd43f38cd304320bdc438869316ae04a41ea8396812f026c02880c1098201146d98497139a008400f809719490316106820b018a31bc50b8db30136014406084c1193e007c4df8dc503fa333c01d804509f503166d989bf00a2125c0228612818336cc04d865d0cce014426b866300861954060404581360114062896503fa34aa062c04500ee01446d980430cc6199c04886c10f8e31bc23989b6808b01dc0288db3008601fc06287c707fa36cc04d8077018a1b0402880430f8e07f402240c580f6026c0b08964818300ac25a409f937e0834103803901320af463b409b8cba199c02884cf04aa36ca04cc16d137d01460288db280eb26fc01d87dd105a01d2028c051002a008400f801b00a63294633809796ea32a2029c20d04124a62028c0c100a226fc32a86670446023c26a87230b6e176426c805319ca333c02c8cd9044a13da029c9bf011e014c69584090822105c20d8a73017a023c3318667027a25c4239405395e61c241bc81e680a326fc106820900a6014464f8d2d018a1c8c1488ccf032200ec0408a191a5501464df80530e46333c01d8d2d0942026c048809704ee014407c8c6f02f6072468d4097937e03043918ccf00761f9444684a10412082c04c809702ba34ac04f8d1b020a209c29c8459027a001c006814e813f2dc401889ab1a462444349409b80fa34b204cc09b0131025e104820b130a083410589cf012e24e203ac1db0372248c2ed405381821c8c06b814300f6058c04f84a100a2014c501853903d20ad40038b4a80a7035c0a1807b01821c8c0b1809f0942014435188f710ca0824105803100a628140a7405380621a4c17b8b71001a04ac13989f7128d014600287fb0412082c13b80a5140614e40a882f7139a490422c807501f201440298cd3043a26e203ac07518e607a40128b4a80eb082c1048151041a00c410e814f00ea04ac05e8c82813f030406b814302c61c8c03d8091137e198c104865d0416376467181db0136026404f84a71ba20a2c6ac924105ee0c040a88d950c46159204fcce3137e0834105896110b2280c01284590a721a4c5a5882500e9026e10682070412026c52880971299026e10682070412027c04d893c82c71c8c4df816319c6076c13e815b135602646e882791ab109f6391807b012209dc13e828b02f6129c6e8427d84ee1bb44df82090822106c105829d1ab2490417b81510ab2373c4078059072a36520b1c72300f60244250816304ee12940bd83630e4626fc32a865d0bba00fc1bc839504fa01642e28af319b109f66ad82e50392320a0bdc97908d204ac05e82e51905058e25086ed11ee21240bd888d113201ec104820b02b626ac50189cd0a72054417b81631aba297c6ad812b1581058e22c807b137e0834103820b2482086413c823f19d201d40ed8c85133601444a6415b8cf2164a0a1c2551979035e39189bf007600e4060820d041633546708c6b19c62dd46698143000e01b4037823f08b2035c67481df010e325c2508827111a1a4c3f388fa81af26fc01d803918d6082c106800700da08fc66a8b7519a6338467180d7010e325a0a1c9bf0076335401c8c6b16ea334c67084250182104420d820b1302325c250814303be0a746748279139e056c04c414396ea104401286930f6a05da06bc27905d210ba060c59b10a6030406b8d3b0286058c12ac08700561ba20b6c039007631aa0b1c9bf041a081c6638cb50b9205b45798c97057a32a20a1c0d70182166c0a1816302db00844af41638286035c69d89bf044616dc4298af3192e05860fe8cb28287166c0608d3b137e088c2db808f05321bf40988853041a082406288350dd21b0400a8af30d9a050c01c8c7d03fa31aa0a1c01504ee0954920800505ee4984179821704ba08fc1e9823919a9035e13e80d700fa01ec69640d784fa0304429859b041a081c0a182bd1a3e09f42cd88530182050c1068207057a195432e85e1003e26fc105816d0b76035c0b081631bea17142ce41638b9249620b0c6550cba17844df820b1af21dbc32681631449035e1068207057a033420b840902621bf429b876b0a72035c6b981611b1a) (q (ReplayFast.packedGroup 6 0x2c640c945bb92f630222dcc0f3083603ea1f4cc1506820fa40c5459b8302054c0a78c350b351696047827c8af7067401285350a66054c0a7857b0772180c191836d041116763f181528b370ee41914597894e09e43ce4593893e238a2c6c40f082a0c8a2c5c587068a063c0f787468b13488c180912a818319b42c080c113c515e615180dc8ab7156c832857f23d9156e2be858120a9156659a814e8a531f440a740cd8cda033429b4521a51e312c0a145178bb214d2170c66d0cd60b84290436b86d60d643b544fb96fe1cda27bc2f505da19c409e827289df0b1c60944df8cbe169422a84f689af118422944cf8c4e13d225ac39707ba09c21dfc7ab077e2f6a252c67f0dde27e2234c551090611a422684b5089627e40038671094912d62a8846909061134335866d0a6a0034252c49309dd120e2228443001211de336853488d314bc298866d13bd119e246848f0cd6001c22544418dde156441d443f85a6145a1bbc3770b664b0a04dc515013510d637a85790a6d10c61d783dd01b9107e119823105da4bd40f3441d806a08e411d877311ba0d561f183a485f70bec0c54353a4fe0d4c1aa441b8a1e23fa20bc07b134d09d600d801f1c3507c604581f101e209d41d88396882731142bf84e909ce14c43238346882339fc05e8e78881316bc285810488034614180914a87fb160c947424580321f920fcc8f503f1072e200824503950ef686990d90b8643aa01fc12b0066155c01f40ab815601b2057c00d000e06740a680af077a23921fbc3450b0e0b8e2128455047a08ec00980631812193c2d782e30dfe1d221f9c127033a06321f8c24d049e03721ecc533109e14da1eac40d06da21c201fc03f0a650f4e00680f6875b0bd41789309075e03721d5c66d06be15fc066403f807e18fa1d2c03f13c10e7e01f886a873700fc30a437b807e156a1aec03f11f90d6601f869486af00fc3ca4353807e1a421a3c03f0f310bee01f891c85d300fc39842e7807e0e6a172c03f10650b3e01f8a6c856b00fc29442b3807e17b214cc03f08ed0a5e01f85ca852b00fc4054293807e0e7a13ec03f0869055e01f815684ab00fc20f4225807e0a4a106c03f180d082e01f8296841300fc6174207807e2e520fec03f07ed07a601f8b8083cf00fc5bd41c9807e0fca0c8c03f113d05ee01f83f082e700fc5eb416d807e0e920b5c03f07b102a601f80a880cb00fc0324165807e0eb20b1c03f0cc1058601f859682bf00fc32d4143807e0d4a09ec03f0ca5041601f841c81bb00fc20940d99282150c3c740cf9282150c95e40cd807e4a3c3138c4b0a6606c42fd40c1868a08ec3a383750e3a033a05dc03f097219ec21e8443000e117c22e822b0702107430086d10db20b3c28b40b98b8618ea04fc33f0da9026e05c82cc81330a5416988dc812b048430e888280eb27cc1e3404f884619fc0c2404d937a2272023c68306b1010e0148764807f38140218715007d011613c88ea807f011c01f8045009a01d402186f70d42108c3318417067a4c0c0c1868308ce1d7c3a2804f16ad01d6350841b08121c8c1ca808f0fdd0136023899d007d011601f80470caa19742ee899c807f011c37b80450086108c32a820d0cce082c01f804d09be0de4948819b04d209ac5ae807509ea02542188ce519c633840bc809f0b7102566a58d311a5a0374667405389721a74368404b8b8611fa01fc0430cc6105c33f875f008e1bdc32a8409009600fc02982e70fd101d602280750862020c6714075926e34b2029c04b007e0de4021867b0d06011c211820d0416014c01987151696004c02e8441087e022c0378075012a333c68d8c711a6e205c6374095807e0de4022843106ae33a42518ce280eb011464f8431192d014e0218423005e021c3e380bb00a5012e02186550cba1c542ef4047812a011c20b80430d06104433f832300ea010c33d8683041a082c0068009009608ec0368325013602646cd409b808619fc70040999abe011418088bd062a09dc3e3824318ce09e4642404b80861a0c20b820d0836082c025825a812b010c0238663082e19fc3af866d019a195420483470e8a1eec04a8723001a33540b28d72812b105c02180470d06104433f832300eb010c019872080a31bd40cd404d8e2a010a023c04308460252022c409019a01d420b804d0696011c00a80450086014c21187150b120acc22081e8809b0144023804500860054104820d0756195432e8099001a1f1c026835d0e2a0bea04cc075008e0054021841704121044105817280eb0144022801500ea00fc04387c704ba08f4022808700ea00fc00a804308460b9c0094075808a010c104820d0756195432e87150bb901460228015010e1f1c4a98043041208341d586550cba1c542ee803f04ba01d4028809880eb00f403a40998caa19740218209041a01141d585dd007e0de44df82071902320c63781db0b8a2b744a880d90fbd01d60238d4f003231da028c047002a120a023c6ad008b01440228cbd008626fc06686630caa105c106820704121024105871516e201d41a5858d008d01d65b880430e2a1a0c2118588808f011c03a815f12fa024c49a4075841a0824541809312c5011e4df820d040e0824105816b12fe024c49d404580a2011402380430d06108c026871516e21624648404d8416010c106804b82f2) (ReplayFast.packedGroup 6 0x1f443de80810076019c0ed85c50a4e152445288a7100620ac06f81bb0092024c75280fd1ea5209e033800d0fc641441fb91e0904b019c8ec480f88122bba35ec0050fc2498435e480b90be210c335800d05ba2c4410a40fd853e0a8c15480df01fa0b5c4b580dc8fdf019c8aa47ab82521eaa3f4c06723a11f8e03391c48fa3019c38791548f8f477c33c91dc8f83307429047bd80ce3f823dcc01d1dbd1ed62e588cd10911ec62e5835b10911eae03391968ea30aa406e473384f21cca064c019060219ac006884101911cd60a884ab0382222c24946698cd600340b54495866a055a110c66b16ae0834110866889232f9c3dd420788a619ac006928f092a081c24844ab89560542398c415081a0a7425a827286230c440aa45cd8b9a0412394c4a7127d1c6e18085ca8e33161c0f683f3033a18d40fc46dd8e360bd236bc0ed15611b461a281928bb70bcc0f387d68b97090c00c82188b5f1a0c2e54413825e104a2ccc07f0bb5038601b80e081ab166406a44df8b5e137a272c07d09c9165e00f85968d23005c3484695805a1a52333c33d0e69032e04580ca813f04b404f460588c218120ffc08303fd19560418a348c2b003c30a43f7824e0fda2aec1270ab90a6e018829a893b103424e40b58d0602d2319c1290da112962aa84a48b5700a42d545178df2145a317c129066109d6010827481771a7405d40538cf6014a04cc035013117be34f8c028ad700bc2b5451587121c6223cc02d08f10b0e01382c2871704a41c5443f8dea199a20fc5ff0ca90eae09783aa85d318043a8429b87420ba20fdc7470c5e1d1205ac1e109920a6c05a81fb087e4c4420f40ad854602b222bc51900d2048a164c2c9047110f61738012883f011c01a843d036a115c21f86d6821f107c336810e86c3108c1b040fb804e017207ac009001a03ec07a85ef0a2a2b522fec6a5169d17be00686dd1611174602480de8adb128c03e85c324b1047e08f806e841341dc87191df00b2488a090c5730209047e08285a70242047c16882088a2b145422345378ada2132289d0011dd2129c7f043eb8c5e1ef2142c78d0c521e1a0adc6ed0cf21a6c33b85ef02b61bb433c879f0e520dc400783b70d360a1406e83930f0e294c1f58064881717fc312810482b72564007815b0d3619e43cf86d30a26102a294c6270ba21384082450b860209e492f801d11710b06160833d0e61027e212833f0dee027c3198676866b0d0c19a80dc862314a4299430b86160c4406e434780460342115c67b097226241158346873700241cd84548813023c35284270dea15f433b829314f210242e6896c881315f4273840908a90fd63ed927507e90e0637a8536868f20f4489850b06f50946543808f0d3a1c8c1c0822b131202ec2fe8346844b037411282510459072633e88090392242206cc4a101b11e761c980dc810b021408986e28f33109406180128137026c47f8519088d17ee3dc8232883f00c420f454789ce1384019837b0bf605ec2254437833a1e5207bc0f510aa03da1adc019125d065e3fd8885014e10dc0e08c3e81ab0d6c2a380d5032d1e56003806e8c37186c3e089ca8f1f00c4117477d825e1bf419d873105e112c625881048bdf1bb433c85ee8e6f1924398c71b03851b3e2aa86ce8e4713843c543e18e8e1d141f084ac8e370ebc984890d0e350e2e187838a8e4314dc29a871f8aee15440824703893e1c0c23f471d896e12c4273817b14d2041238dcc3501b91b76285851901e9126e36e849b0d6111ee21988c508f505d619281748e2b19b43a3871f05e11ba622a891f08a5188e22a806b047507fe10081ff1141107e411812706760c4c20f460990c62722302c3510c46114a18fc0330abe054a18dc605020903ae28780ea85f700940ce8153063e0c6c17d45658c121592368c31325e1104600d801f0822021c71546c78cda0d5611d823104720d5411746ad956a0c4c08782f305e215141d084208d53302432b864f0a9e21f2208c0210d52006c00a842b1cf61094009812b08211aa600d86c7017a1b343568e990d523ad2356c6c7017a1b3400d86ad00b239aa35dc1ef0d751aa618986a88d5b1ab436380bd0d9a006c72a410f8626043a363c01b0da204a409586c68da31b4421488928dab18942f046d18d9a006c75646ad8da21ab400d81270d9a3ab2368c0bd0d9a006c75846cd884a224a363ce9b01863ab2360ce431c6638ec02c8e348d5b005421492a88d2b021c23c866f12510d4e947878b06a51a4e02781ee8c5718ac58c469180f200dc07f892b0fa918fe37d863e86631bdc19886a9067a245c17a84310479199e00486638afa198629b865d8a664a3c62586270bfa30a408246338ce24a3c3a586330cb70f843be40ad8d3e02b214ac08905291956313850902090e6e316839a83cf0f6c119823106ce079a2d5c683058513162d584c489cb128427246538cfa427231fc395071f0bcc1c782f482df24240b78ad3167d188e31685fa81d703ac38d438f86ca07345ab8be300c90ce60968339071e0bb230ec031074608c411982cb01b9140e01885028c2b19cc337827304e208cc5dd82c50861184e1b982588bf700cc2238ab30a120dea2f6c45308aa14240fe45df82a60d942ce45cb895618342118893113602c41dc81d68b8311541f9818d034211ca2dfc34501a6))) (q (ReplayFast.packedGroup 6 0xeb461a82f08167019c004800d097649fc2b5816b016613f4614845d09d2139c43c810482d7019c12a848906a50256033800d24fe15ac5a786470b5213ac0824093826e019c004800d08a60ff40bd810508a2123a033c0950126019c34188b28193117c2b78454812b025403386830126446204ac09300ce1a0c89c80670d06024c504829700ce1a0c33f8093019219ac006870f02d6025441b8fb7053e3a0c139803b00fe076c891851b0fda17443ab429780ce1a0c049908c8193019c049868321ed024e09480c90126468214ac2d10dc5046608c88488443195c2d3839d0405085600c801d1c3d084e7ca80831f7d06e601d8294819303240498942826f117c53440c9825204ac064870f0126019c0938095026e10ec22e845f037246c48248fd3235218e474e803b048a146a103c373181d06e63878095024e0034335816b05520a8c03386830cfe20dc33d8009040e09cc24981b70a52184406e873f0e6104de3878095024e04ac006866b02d60aa415180670d0619fc41b867b0cda002422a84530c5a04dc3918273052e06dc3748be1088a037432b84bb059e2a74398413788a6136422a85670256032404991a911aa46c2085c10b236e17248d3410b8b8a171c8d640c99536024e033867f0192438c06480670cfe024c8fd40fd847a240c46084070695024e00680930cd605ac14f870f012a0324095812700ce19fc085922301fa1364947856720ee484c8048ecd0c72171401d80190a91042e00680930cd605ac14f870f012a019c33f80c9024e081c26c80fda0ee40242e58ecc812b0254033800908c20d44229862d026d0326109810b03720c04049812b024e019c33f867b0d0619ac006870f148620dc0b582a925d6435c3218ffb007601fc0ed8aeb075203247b98ec3044203f2109c1b90126019c33f8683042a1c3c41b83f904e6084c54581ad0a4d084e10a8093060206e4085870f00ce1a0c33f883707f209cc31c8127001a19ac0b582a925d61ed431e803b03b60ea435e83271d763da4159821307490c9e085830101261c3c093800d0cd606e40b582a925d6019c33d8a430d0619fc41b821507f209cc31c87b50c7a076c57586df00760ea408c85c50a36219446d86871062497c4bb870d03760dfc193463d9c8e06b47f94639810621ca1fcc0930e1e003433581b902d60a7c10a83f9242a081c04a84d90a4e402c76785cb80321c22293c301012629d443a801900fe131e01b86bc87f306e410a80670232235c42484610e363b3a10ac1b90602024c033867f0d061c3c41b90e504e63e8455f80670012434404087b51ce211841a884530b0604de51484f5088a143c09b81788217019c33d90dd024e019c33d90710256019c33d921f03720c04049812b024e019c33f867b0d0619ac00682150e1e20dc0b582a925d609cc1fc80830b8a40043da803b03b63b1435e8ae90566007408587051ef10fe604981b9042a019c341867f106e09cc33d920a84e7019c336866b00120034391820709ce1c7414b8493088a117c22685290c2229e43498150842b019c33d922e8373024c38781b881270854180866b0256024c0009163213e0fe4139916d0a3645da139c127155202541398f89052b00dc7274273807600e471c41ad88c2235a049d163213e024c3c041198106171438b4093842a06b41808067052a04641d4856708aa4a3c62583510876117c04982150cd600240068aa9092609cc308873f1c390a5609591768233085418081ad052a0ea408c8093812645b208cc067001211841a8845309b218b446a91710eba3ccc08c837b020a131c22243a980f61cca14ac215155209cc04a8e9084e70c043da807f1f890256033866b0e46081c2738297155200240068461088a12ec25b80950752041210ac0670cfe46120d6c0670cfe19ec8bf863900ce19ec335800d0602458484e88ef0a4e497c8c083790706460c1398277035a2124423927510b618f429c82151d1e1ed4041807f22d62aa47e1421588c20d4462084530ace1c74440916a835b019c33d91610b96086c10a8e8f003a08fc23083510eba3cdc229862d052a06b455145278c72019c33d909d22c20c04335800d10ca217493a92610b963a3c230835108a6159c29388810b6e45ac249871d230118f6336866b0e22149231cc0670cf625a21d3c51b07061cb20dcc12700ce19fc86281b923f63fa4180807f0d7a47f409381b900ce19fc8fd90c51fd201fc0648eb10602416c0ed866b001a00747af8213074e210c423880310c603f409f925e842719ac0068277042609c44058623900603f21d3c0670d0619fc41b8127042a08fc11c83a705664bac1d2c28d15950886401846110161a5c57141b99fd200ec82d40e5864a18f2049c0830f6a3a42033c12b0fde1eac03387e3104e024c41290b9001a19ac033816b053e476415482a30fa21ef401d807f03b61c2407288071006206c41688631122478431c87e909c2139c14b822106f22d6c16e82df0372171c17b83250382478c11d8151071a0dcc06e422189c21f443de81db00fe0034335816b055200ec033827304420e9439a910f032a006462481711d4a0c942b386228e6b19ac00684e7052e1cd2334c12720a1024e049829f0cd12096335800d09b2024c14f816a8127209441387e3251e081c2b387e900ce42e4006866b02d6) (q (ReplayFast.packedGroup 6 0x10ec2ab852d0f9207742bb85e0894b155435386cf094a1b52102c56504090f661bc827704dd0d361b180670df20f641a6839500ce19b435183d90e4e242c1f186cb04dd197632e801113f9197637d8357001e27f21abc39506ae0bca0e1c363072a070c393465b8afe0d7c097865c8bdb0afc03389fc8b7f05ac964452f800e021c0ce80af029a054c599826e831f062c5e7818e86eb08f409381ed0b0e174400980ef0c6a16fa0dac5ed0369095619e86f70846095411d89170c0a4a4412d8c3506ea14bc177464984aa4a422f1c33501ba178c11e461d864226ac1be806b09550ee633f8029084606741e481270ac6112c4558153077202c2297c1fb0a5d039e2c380e7013d0ce618983390c3912ae2b184ab1139191e4248a4e8b67161c5d48c090b661d1a060c6f5085204bc4f1834501820e043a586770c521dec597419992ea06620f3c0310626079a2efc0330bbd14be32d8744840b14bc10280c9083e4a3a2b2c57d0aee15bc33f8555094a1594082463d82621bf41ec46398afa15420f3c64903ce06ca313c64903660f6c1a7836706d2267a30bc6f50cc518462c381ed0e3203b41f9460f93ba0fcc1f286d7251d0c6e00f872883af142418d40b18c1a02c40eb41178df220ea036c117049a01b2298c57f025e14c2305c745095a1d1a29ac1f903190d6637a853506b20e02300c74313de1d2a2ffc3c10c1d17462c381928b1f103c15844d787060b72226c69d0d69110e26b835109ce110a21dc0330aae163c22284610875110e01984e1089a0dec222443b8066110c2ab812b0aee15fc222844b08ba11343368721020a180c21d458f8066155c095844b0cda14ca234c44308d1154637e81310cc115360048067088d110e2a6845f024a06c422144698aa21c8c2e8848b09ce11a22a8c4670cd619c44f3854d0aa2115422e858f020917f63418b3089e317942ab812b0bfe189c27845e98dfa04c41c745e58aae04ac298452f8aaa1bbc29744838052004a233c4670aee15bc25884e1089a1c7c245848288cf1e2c2bb856f09621c7c24584668ba31c8c245848c816702cc2e6c02f255d168e01692ae8b431de406e42218052168c2d082208b53155c10144a58cfe1bbc4c9860b0c021292101c02908c215ec4d88125088a080c33687c888ef154423b85a88b97130c0da45a98aa223e22b2c45d0aca110a2bdc45d18821596284878a8a9728541f589ea8243160c09045278f8a0552092c00900ce2aca07bc0f7024a2b542038aaa896312dc258422389aa14a4111450189aa088c270848a89fb15f41f5446988d20412275c1db02e1138e1458924897b12ac11944b383a212d221dc1550876053a247c0210c2d122e2e985cc891312f4259810488f7007c01b872888df11bc00e80171cf111be78e80191c411146010801b1cfd10ee1b7854a87df00dc1f7443787c60f6c20384030dc209b2123c24704920372218c69f038d0f9e24f86b687230c5c42b41c38cd61bec1c881c303660f9c1708a98885b1bf4098842502d608f417a82690ced0f661d5857f07320d8c0cd83d8855b01842d88472841308248dd42a58f4a1e843424065854a0ab403284310ee1106603f8eda87fb020c0408ed687f30a8c1c480dc84bb019c3368b49062624c412e82f2836f00c435641499efe06dc7a482551e7103a64d0845300ce25c421b80e90291095e012815481cf0cfc073411b8f2a267c08d825686d7023c1b541b7836e0fe47bc866f0cda19ac46780211e4906de0db83f99ef219ec7a941b7836e3de433c8f7c836f0fe416a8301036e08fc12183fd12ee217434c85390a8610647b9823b1ebe019c11c80cd07560f8c717834b186a11ba20ccf311e6a033479e43fd87f206dc11f83010cda0c9411d83fd0d3214e42a1843b10763cd21fec3f9036e08fc192823b1e6219b442e88a31e7a033479a83f511b617a20dbc1b70a7211420dbcf7907f206dc1808219108e216c424866f0cda19ac467867900ce106428e853308761a34033866d0a6a14cc22d845905aa10b423d8e2307fa123c77a447b8afa114c71785b7112e1f6c033897100ee122c23d8f6c88333de41fc81b708b61164180821910920c54192866f0cda19ac467867905aa11442a184191eb610ec22a44519ef20fe40db83010432211c42d868c8833019c2a18f5b1c4e115401284890b363be20dbc67906020c5410c88490fb61e0c20c853908a219bc336866b119e0b547b981b71ebd123e033866f02ee01dc3f0803b0e1e3b820dbc53900ce19b429a8533064a08ec11e857d07560b1477f81b70e7600944b8859d00ee01ac3f08453007603bc77641b78a72096c0db8c35040e0c0c0a84489847a08ec033873b004a25c42ce807700d61f84229803b01de3b92228c0670cda10ec2998f3488773cc479a857d1e790ff6033866d0af50fe6337866d0cd63de44678f24858f019c3378918826b054c0a68c290ac9039e0338ba903de04d2039c00700e601b407382c70a010336033857d01990eb601192ae87530cec0b543a58fb21f94425888d15810e7636e82f086ff0d9c1b68648812b1a942fe84e301290d4e33c872f0db214e42f24075894e09e403a8a4e852b101c14a432787e208e214bc0670cda0da41b782f0839b073441083790b6e0a3a139d02b21122bcc7d94255867a05ae48680670cda) (ReplayFast.packedGroup 6 0x185c0899079083e015c098861702ea402a0e1c1c302620d3415f421388ea084a20fd1870c72015a1d2c43b0a5a107c3c5420580621a0c0d880c91046155c21d92c30b5e053a02bc70d2016015c10283a4883b302432784f4874b11d41d283c5873215fc62584f50c6a13c42e043a5807611d482981b10dbd081602b80370076199c1028037007641e41d582c31d9d08162128ecf20f204bc40e83990cba116426c913909ca3dfa09cc5b10a69015e8de83a50cce08140408005078a10948f08683006a107430281b5047e3b3c22c845700ae03fc09c8f7e840b04ec38b820523c104e60438289106a004c09c8924874b0e940408811245e286425081c91efd0e96333871901021bbc1d286ef084a24149174719a37a04ec38bd13912ce48ca38ac683007d183e34186048ad3004c2bf860e886715a421946b18f26128c35846678e1a461a30ec6f9075600fa109c081042505d62a887370ace05d22e0cc4b0b81184600f8666827b198c09e44bd806212f214ac2c5052903d603380f48bb71bdc2ed41b7825206da1eac37307a9104e209839881c3007c070411582560452168c69f05a1137e0938610895712ac4d543f985520fe2110c65f044111be32784de82130b1c084406d8c3a140a011c02300d9039e340908c813f027c07343fd80fa0ff213ac27508dd0dae352836a8c2b1094080439180362ee2005c00b0c290bee0948390832f007c0cb4201824e0bea0e5c2010395170609385c0862304ac188471180761af2386c12b0c2d0e9605f83a48dc30e0c4a546df9cbe00dc7c846dd8076412236cc6d91c7600ec72846d9806e00e47c5448f884a123c32e84508daf016408946d58106044a308c61112e11b3e8dc895923751afe0688f6887d71e141f5878c8d6f1f9444c84a1140e1a2a332c07b1e9d175604585648b1b108c241436380ce19920b2c55702ca130c0b141c3838603341b141158aae04521afc40f0b1a21c20fcc6f906be15fc0ce83f30baa07e21f9c57f07e5173e37c85ce8aab1bec2aa81828d6b3d4c75291c50d5b021c21289868d3712bc29c844b092e17e22b2c6fb0ac91a6637988e68d27128c2fc466781c21fe45dc462980b241c215bc279094e0ada2b5c08300fe26920afc02f02be15aa1cdc067073518667d6801f1db1181e888801f1e5112c61bd84b08c0301ec03f8ed8896312c411145279d860f24834451f8a72147c29345d78fc22194180884124bd153609585a4890b1814230802900ce114c009848508850d4e3cf83528a9700ac957422b811a08aa288c1290c7d13f68fd8539097f056c8fb437b89ce175c4104357973604942bb856f0911049628b8b9b0df2176435087070aee152c303878d09fa1e1208ac57b02c5044e1ab90c48153108c37b833d015205ac11e823b252212fc15482b304d225bc17789c70cce193c3dd40a9867a1bdc48b823b174612fa02dc2af10d2314c05488050556022c1a282950dc6230402d8069022604540b4854d147e04921abc5110c02427c1ab90e503da101c21190d1211a0dec014860508c20d4403384530ace004c86b84d900ee1204873437b9f4202048738e7121ae40742e1801906f5180684f835721ca144486286f5080e050e10280c90afa2bbc62586011846050a07ecc53100a0aac045836701f9166e230835109f3114c374862d0cbe13d207ec0fd06960f9427c84368b0b081c12d440798a61c3c155808b0c0a2304203840f052a0b2c45b855d872e09b2288c3f72189032e62980cb100a0aac0458333068207a2238c0810f610fde8468357213e434487282550d46108c3e7806703da071c0c186292156438c1808fa10f624074738803b0052004c35e8087003a3c4a1dec2a907e10ec6033861886fb04b419841ed81a60d1409381ed0ba218d459640b18cfe00cc1be8563024e0d841dc844b0a2211c432b81a10aba15640e880b086f700e42fb406f88c2114c1a88033024e0674037859b0b0a143c1bd43758df2196a1abd0b9218a43441ab909f07ee439405e908d06ea0ef421283b1017a1a621dec375084a0abc0e781f703e90d5e84f83f721ca0d5c84680a9218a008405e851d21a210941ba810106621a4c34d84ff203e0ef47d1803b0bed1a6e858873d21590d5e84690e5213e0d5c862837521a21a8c1fd83b10c531a8c1fd80811f410ec6010901d21ba18a47d04357a13e0fdc84690e5017a0cc486281df215613fc87140a98d3e0aac045880512120ec421b80a8827b1a6c37d8395057e2c344fa8357065e04f2353c037010217da263c3010032131a34cc07d02fe0ff2349d0d10102222427f8f9687ef1a4c86b4375884a0d141fb800706e91a4e872812b0d251a5e18086bc8d27185c862468d864a24b2331c33d057d03062c080c085a3198c06541f5857a0aac0458c5305a207d400946638d3e0aac0458c15076202a232ec087130d173e2e78a008c53127c557428386020a0c35f413d8c5208e409e826e8c530a8c3aa87a701b90b66424886505b20d2219fc4a3067d15961ab82be8aab19fc0948563062e1ddc1c844778c521802205c12706c10f8637b83e105e9027e096809e867f09e43cd88b4813f161c19f8715013d034601580d08407197415f41b18876155c095860506a215ec10181b10aee102c23b810489e310ec211857f09e20e620eec1310dfa))))) (q (q (q (ReplayFast.packedGroup 6 0x514113809d0006019c33e8124828b027435088b10005050e0b1928e816f009c0554003816e046c00180b70286485208dc46708d2115494784e702f502de08d80b70c72402a08dc17102c2051405b811b227213ec817411b826217a408d836b06f223648484171828a058405b81310c2e4444303801b075a3a1a0b2c08f12e105860a280b7026205940b080210bd2046c1b5817106f216dc8518af3208105860a280b70262058408d817120a604c42f4811b06d60de446c90ba82c304c400a801d0c2e05820b8c0b7028a04c409c805c82cb051405b82c10efa059401090e502ea41e20b2c1310efa0b0485d905302ea005400e8161a55e3d520a2c0032246044c05b8003028a04c430b9170828b02dc00182c10aa23fdc2ad91d5004205d2064c84910ca085c1ec82de816f032421f80b71fae02dc0648003028a46a409c9048828b02dc06480032352452c08ad0ab016b005405a8172816f032421f900b019210fc89c80c9022a001c0a281610272005480e807f016e00dc0128e5a816f0e0c3ee886324be41dc05b8441059e15bc28041618012001c13e813920f50516001814520c1045604e80c90012001c13e843f002a48d4872803b00fe0e0c3ee886324be04520a7c02b1e2505162bf8425028904e600480070afe196c625881d073219c427384130272122a0a2c65b18960e640a784f50a6218d40a2414f8a564a3c62584ce823715f437a8707081214cc2e984d5089e2c4c0b0411587062bcc2db80b72465032604e812b00b902d6490816c813b04ac30b80032429015e2ec86a10df2109424380cd00ce0a4c28b857707d6187c1ae835709c21232001c057016a000c23a81dc80af000c064811500ad000e05a80030c7201c637e81e7052e09740db4003816a04c437e86610192015c1d88475022602d409882750c2e05945bf83f300e20a740ed86fd002a000c00085670ade15dc08d81051402154c30185b7029e06540b88819105606fc1bc82f5064a000c0ed8c49103220ac42581bb08fe02747bf411b8262185c4b8865908c61784313876b0612051c08d4071816a04c423a86fd00ae00542a8839d0ade15dc19b832f00e213d408284531402154c301814f02aa01ac1878579047101c637e8131073a0cdc4b8865908c6309c229876b0a1e1e54038814703660fc20b2c0b50262015c06482750c2e00541c585cf02ca07e40e1411788ba172a064c475016a045c06481dc822f02d408b83030c720a5c05a4303822e0c0c0d88056822f0c0c05a81310dfa015c30b81b708223aa400c8116860702d409886ac853b4144010903282cb04c437e8551073a2c342b78577065e0c9c1f88105073e241a0b1cc4b083902d638680b4822f443c00d8e82822b045400a861d0df204ac2e785570a5a045c18885590ade0c0c20692c2819304ac0b240b5816a0a7406486f90256155c1d28162853b0eac14e8057002a0d3c05585b1053a02d42128057002a0f1214ec12b075602d42e786f900ae005421283cf0cc20dd42b78577020a118c229850f00e230dc0bf824d12e21a8c14e82a904ce2f841f88aa70f0e0f0419587a70f46284c0aa429d884a4ad4351823d0696307420183930f0e09bc365829c879f04ac212817f00ae107c876801d1e5d0f1623c808700ce004a0a1c6f5028502d638680b4869f10940978568869b0dfc74580171e5d02d605a8475078908161028021003639da102d0fd00323a5a0d8c98f069d02d60d8834d08ea081405a8fc8869b06c405a8057002a0d347e480ab8156115a1a6c0b500ae0d3402b84111fc10d3671c801b1f7906c61a683cf08ea06c21e7c0b51f7602d402b80211fc10ec630c80210f710d3605a8057069a11d41d880c908760f5c2618c27020a15dc2f243b1876210447d680191c790ec64c78fa8869b0d3400c801d1c290d3671b80171db102d605a834d00ae00541d883cf015640f21e7c34d076202d422b903c876302d41a684750762081482043b180ae40f42089050816b0d3402b8015016a0ec41e780ab22950f3e1d880b5069a015c23a84571e5a007c2d49140876302d41a6847507620f3c102914e879f015c28e8425079e1044493817e879f3a2400d91408763015c23a837f0762081474480171e590ec674b80171e7d02d61a685af0d0618142d7834d08ea02d4102918e816b0d342d7805708ea0ec410280b508ea460409590a3094a076c1c185c9256e462a1d8c4750762081609582048763015c74a80171e7902ae161824b16920ec411d83e306960f3c10380aa86ff006c1bf45af869a015c1d5863d0b5e461a31ec4570b63107c8ac45af884a0b0c033865c88af092c1ff8b49159e08ea20fc01f1e790eae02b83ab1d52104474a43ab80ae109400b801b0be63d521bfc01f082238721a6c057069a40cc00c802108ea414c0d88e5e869b0d348838057069a0dfc23a801903623a7a1bfd1070042465a1a6d13900ae0d3423a801906fe06c4769437f80ae11d41bf84610226076c1c185c911861f7a1bfc05700323b3a1a6c34d22710d3e51090ec869b00848f042bb83b608ce1c185c9105d07ce11881f304650a5e09886fd03ce0c4c15d803107560bc41ed834f081a0dfc14b822d00620c4c186c28910e1015e02b8131083e1bf41ce8337065e0d341d080dd061a06ce1c481b2869b11d402b81310c7a) (q (ReplayFast.packedGroup 6 0x169c32b811e80c3041c014842500c20c1c037c0670c090186083846100c203bc037810d06a2114c2b3858308c228a427a8c410a1e14e40bc8523032a229458390611fe600ec275406f820e01848b680030b5618142cd867f00dd041e08380612351050610e826e820f01848b6806101de474402c810703da4182083c061242903be0308003240d027606e807185523052030c071035a0182038c003236201843078061010601c4083802908c2181422a845300ce088426c858d053203bc11e83250abe111424b860d08fa0554304889480e30184083802908c2000c212860508aa114c33680670cfe19ec3e1862d184613d432e85dd0cbe15ec287875b01d2051c15c8c3703de0504374823f049a178c038912b2446487c04e92270f260cfa038c38d0b1206aa030c071032601840dd914b05861a0433e81b68223000c2128c3d02221d9a030c19300e201840dd80bd2296018e212830718a620140fa8063135e11520ddc0710205064e0389196803f007c5e940db91ae11642e281751e7101c606d8061032606ec00180c3084a0c1c00a834711ae11642e280711e7106ee00180c3084a314c183806311ad064e06d806122aa022c1558c5311ae478403482af03da1b8a088c2e71879036e03080db000627448bb40db820e0184001842501e2073c15781ed03ee063406181f480c3018406d81110cfa0b0c8a541118222036c030819322960b0c34081b7a372296c8dd419381b6465a088c10301b7044406d8193037645520c9c0db230d044606d8106821719f423240db80c2036c5a4824b04760c9416182c7141e0b6c17b825f1261036e03082c316920b1c07882b304be0c74498409d8006109432e8f7280c3036c8a580610006036c08581110106109408180bd032607b40db8fab204a00ec04e85f6836f07b404180210bee1b747e9419381b646f2081c0032361036e08880610206041c06d81930706146c43382df0006030c04185c5106206fc0ec83250ba206ce02c903c8327016426f904281b704440818107032643ec7e48021070601642e280030186020c46b851b08b220c44338c4f03fe06fc06d82de83270184081918e820f000c8bb410380c204440d981030b8a000c061808322760e0c46b851b1062219c0df82df03b20c9411d806b0316070a081c0590b8a000c0618083004213fc0c981ed02060e0c46b851b08b220c4433870300e206f40df84d705be0bf417c83d104c60cb455e886f0a7e041a081c5c5084a1974780810300e1064e01080590b8a000c0618083036e0e0c46b851b0bee1164418886703fe06fc16f900b01b70c940ec80210106078c06d8481179a10cc2b3853f0a7612640c98d130a6d06de00180c30042171421288d708b201c432e8f868367000c7fd8003018606cc3f8912f070606dc0f6848f04e506de001912c836706cc07881ed0042000c0618083084a06dc1c1894b0cba3be4250868b00e620fc44a853905b220b417b81bd0382095a0dbc0030186020c212906f007606da0d9c0030b9206cc0f6906f0042020c01d85c90006030c21281b79432128432e8f768367000c9154111800601844068111228206cc8ac8fbd0a3620c48ad8383051e137c81b41b380064542088c00300c220340c691e1232e07b428d88311fc2478c1c1828f20a10186088806121ed044603081b3022207b40db81c3a20a016481741b7a21e0186030914b036e06cc03081110377016426f903c836f4554030c1b3022206dc01081ed00c23f4c212904900761d5c257842f0a861b3a030c02103da13fc02c80bd0006109410486a30cba07ac2c9806112aa159c32641b7822206cc7f09197037607b40418425036e1f3c828803b0d7a1a4c18087c6837700740dbc03d06c61ad20d9c003225604440019177000646c40f68003031a00840d9842f1ff61d5c83441b3800600840f6842500c225647fd90690506488a0c6c00323b1044607891e1022244e206cc01f01b104468de9187004202f42e28083084a13fc46b84590e0601c4088865d1f05044632e8149022105c61ea89a280470fa401180dc81e3000c912409d8042007c0bf8f1a80c318a490f4003813a15fc00188df036605c4030866681db020c1194061813a15fc22a928f025e000c21280ed00261c4c030823901e20632076c09d0afe1154947812f000603b4077818d00d608e20d9c4f1013905c604e812f0afe1aa2098ca6b03a50276386800302e2022c2a88425013a461c0988003084a10b44d781f482f70a9c14a823882eb007c03841718006046c8c3416181160aac4028903086e0d2a09cc02d1509046e065811b01f904960958360823719ac04582ab18a62014161890306964c241f2877f0b71033624f8654816f007c35b409d8256224a039c01f123501c625092510d15015e0138b49049601cc009400380ae04c4001861700e1015e05b8fc5016e027402b811b019a402a07ccf0501f2399205bc09d023602dc04e880f21c902de04e880f011e109405b812f0272004a05fc0670ced02de001809d024a02dc0b1828b051209dc0b08f3d230202fc25380fb01f23a520b1c08f0d4a1d345ab83dd0b1e12d20b0d155016f027404786a50006015c066816d056a02dc14f84d923c210443849078819b1bd42be800315de115406689bb18960b0c2378472828b081c9614125813a) (ReplayFast.packedGroup 6 0x84055895509ca3d1a0dbcf6f056e4842031c28303e2044c06881190856022c0e1843100c620146298275064a10dc10e88d1014a03c40ec8297036e03b44aa9102836f044c87f81b7030d0a5e8948955226907c6141811908561d9404684e903e10a0e0e181610556022c065817f047a08e40bb8113064a10dc10e88d1014a076490191ed01da469210ec08b05561b8c20d88ff043a18820b0c1c3038904660e1816105060344149806102260a642188c53080e08fc14b8187232a464479f8119149d061e402832518a6171c1c18187105e159c0ec928f08360af214cc28302c20a4c20391d700ae4662149c765011a13a401981f1804a07c2141c1c50506022c065836102ee05fc3f98113052e0a4c8cb429781061992149c805064a0e0c045882f03b20292141c08b06c2472a0b0c28301a22a1c20390fd22260584885428381160d84884427d803e481a0fac1f5220109ce96183770b4e26ea065c6730195098e0fb86208387070c04582ab100a314c4818337052a07a406e867107120bcc1db826c84af007c8d841af884e06ba126c6a30df60e5421284870b7e08cc03385e7054a0bcc09e8725142508ce2128648844f02d402e406981160aac0bd8c53100a235c481833701ba1b8c1c4851900d2283447f40f789d2023402180b301ed02fe35186fb0baa004405f422180721a6a10ec65103ed084e2b98363066a0b8a108c2c905a628f2104ceef03da3ca2021c60500ce010a0ebcc2903ad07fe21284610736120a0fcc1ed1c9907d600f911e83e3114c2658c1883cf00dc0c941e3853e13640c941b7836e044a052c2ab014907860478360805f00bc97341dd8566294c1c9832683a7180420b8f02838b1a9406541c3867620120d3c6a5001a0aac0d383ed01e60f4c1ef863503e207da0dfc02f09920784148890909de09fa0dec34501a621ec4868585031d064e03c819283770d9c3a441b780f63c820d8c383051d06ae2c080d3035618ac36841af8d3a07aa0d6c497054106ae2c083808327005c283403f8cfe1bbc01f411b8ebe2e9c32786fe81b7202459f84c1121211ac14882e90db5015e23a86d501b602ac23a805b08ea044c08d8019015611d416a805701b604dc0c48193003e171435385f700723e3a0c9c127068a2ea208dc0db015611d402d811a8313051410383450e9e21ea08dc0ab08ea0b5402b811b03da05d6723803b1cb5046e055801f08ea0b5402b811303da171428d85f7106200742128e2b1c8e396c147817f07060d8c76840db88ea1b540838189003e000c0ba80c30032046c01b84750226036c0688fc482eb4554083c4750daa007c083847505aa015c055818d0312006408d8039003e11d40898003018610942e288d708b205d40bf8efc820f11d416a8057015606340c4810700724142083c475003e062400c8106831311d436a8188831b049c0868587068a16ea0c4c1890002007c23a82d500ae044c46b851b08b23a4400f84750226171416a80570156109434781ed0602063402c87031cb2040472e418d88ea0b5402b8ea48313007c23a82d500ae06240c685c30bee06c42088ea4831b11d416a80571da1062600f84750312041e3f28106831302ac23a82d500ae109413a836302fd04ee513847e8157461c09d847505aa015c055900a827704ec23a82d500ae3b3a0b0c47505aa015c0b041798b861a9a0b0cc530556201404583250b7207640768112828f461c23a82d500ae000c21280ab23c2030c010900b1d9e020401b8a19094205fc7bf413b803e020401b801902371f9423a81078a36044a078cc53055620140b081890b71007e00f810681af00dc09d401f8006007c8bb40a38d46071a00fc4750daa03c423a80a3003e016c0018ffa8147028c078801f026e006423a82d500ae07b41ad84c7028a212443286ab05ee000c91185630c2a1bac027867f02a21a8c0d7872e803f11d416a8003003e030c8ec40ab8156046a06ac4a10c2102ae0e38c530556022c3518c151182103c165855c814b16e411c40a388ea0b5402b81108083000c2128ffd12b23ffa00fc003031a044c08f917700c2041c00184510106007c0518041015610c47fd40418106000c4aa842f093e286440087e701aa09e45278041014903567728c530556201404589af0b7102ae04180031ff23dc40e3880509421a8c192883f2442219456440a38006390c7138c5305a2128411f8ec1107e191a00fc00308a2020c08884c706b600dc4c5884910ca1f54002888d0d561fdc3fd80ab094203fc00f83c71406028c22c8211038a1154229805501aa159c26c80d6823f10940bf411180063b0a074c0e901dd018603090d100af015c307811081df00a4230800306a203bc229411180c2044a077c62d0dd2197c077405780c2427c02b80610586044a073c07d0b8612840ba8a2d017102ae0018f7280af0184033814700ae0444055834702f229ac84b819301ce3c14850807d146504460308193022206ac24f8067023e0184001811301ce0b1c03b89d30a8608220d5c6c50225044603090b880af015c38780610356425c08890fa835701840c9c20f022505e6329811280af051c03080570157044c10990970d0219f48508a672139015e0338061084a044c01380ab0cba067402b414780c2000c86b411f821a21ec1a2806b1751041e001912a81df))) (q (ReplayFast.packedGroup 6 0x1dc02b8063064a01d475e8ff5048600dc07f835b01921ffc14f84591186064a03ac3011d76090c18a4063847624341ea825a808b010405391f1008a018c351803306c2017403b8fe31d56131c0c191ea80c701f402080a723e2011435180e500ea11d4089807d23e20114351801d00c602c48fd406380c61714019813b014503967f484c71d61011635180330846120c02e8077008a03948f5804f23d9039602e8fe3003a0c04070871120a903861808701003a02440ce835f134608fc1278219062a167442483250a7249d451889dc808b01147f4407583063faa022c03300ba044c2e28423090601dc351801d008a01d4031803b0147166425781c10a72055417b86bc80eb0ee48fd406383064172022c05d0226171400e8701060201140ce871120b5011600e809106be268c11f824f04321efc2ce4041814e0104022842501fa05fc0318f53084a05fc03a80591e2501d627f842502fe01d41bd816d16323bf40c681611f0501d603a818d01563da203ac1071ded018e212817f04ea007c7a88f651dca0dec0b68173011e2c6414f84d91e1e1c2403f8ef9028e05847ba4045808a47c48e2806300b2044c213817f1e15018e031842702fe3bd40de8f6280c700840318075037a47b40de8fed23f6044c0de8eb5006e262c25788990a72297c25f407580420c042a1868f115a149408981bd0b8a47b2031c0210d46415477a8f8d1caa0204043803720321f642eb84af1096417429c8a5f02b64162022c0451e9a021c38281dd23910116012805d23e21b5c0228f5f0e0a008a022d1f1008a0084012805d0d46415477a8f8d20ba02040bf80870dda19bc089806320b2127c52f87eb0c9a223c44a88990a72231c416868f05ee1cbc28f879106f216541f340638e0a2424159905e808b009402e86d706020084012805d0d1e0c0401088ad111a22bc3c1856708b201144ee80e51341011605190548047067443f80228083029c031807501fa0464020804500ba3f840b984d902da0a7c05a81e71cd101060ac80fd0d461d84070808f00ba0594360803902f6010402c8fa0808301047ce8ff900f62b9a0bdc01d09fe175c03d8f9c82cb05cc26c816d053e02d40f38e7081c33fcc07e801d00f200ec3ea87f701c201641fb40e181c23ada08cc119008a0dec0b68b191fc205cc26c816d053e01e40b281e71d4e05847294165898e394c0c68ea8808b3f74751807906b6131c42491d303be01148e7411982320dec0b68b1902ca05ec80481611f1d05ee27f8ffa82cb05cc26c816d053e023c03c814703ce3b3472d816182da0a8c15481730d461d042e080dd0aea0e343d185290e55051e21284ff098e149a08cc1471fde390427f8ff503be04647f8415184f221b20a3c01d00f2036475d40fd82ca018203ac01d00ea03f47ed91c100f200ec213808f0fb205dc85992ad10563a840ed80ff0d22037c26c829f039903f60a3813b01fa3f9402c8f9881fb007403c87d50fee03f402c80e11cd5051e012805d0dae479203ac6a3003a01d47ed91c100f2109c04781771d4200dc1ad85d71092471c3768243149e24148e1407580ea3f947f182eb084e023c7f581770dda241471f8fe70233116c12182b680eb01d48fe40fd80f2007475680d9806e1f543fb80e080eb01e4351801d01b201d407e81bd1caa41740d78a6f20b103f634b82eb006e3ab203ac6f300f2007482a8eab10f600dc1ad84c7047e001442491eb00ea4914929888523ce0bdc13b835281b3009402e905501a60d144224063820e029c07e806302324722031c0fd239211d408980fd1fda128403e801d20be018c8f88eb10b8a131c40b84fd16d1018e250801d004a06748f885c501b22da48fd853902b608040a991f7064a0bdc03140fd81fa471408cc475022601648f840fda0b6034c1a2887b0546063c1b9819d04b5029e05380030b4a47a2053c119018e03f405381ab0006416c37c8003238a3fa400e803b0d6d04ee01d80391c7d029e37c852d11ce16dc00e800323ee128c13c847f111e1fec93080a70436070417b925c8233000c214817f1ebd03f6001808101063e62066c05b018f000c8fe40a393fe044a04ac01d0032389202dc0a300b501a600e80191c45018e13c88ba80b701a402d88692449016e155806900c6016c218816d0ece101c063919280b701a48ce8069038a016c04a91f5070647cc1fd869f100a0c9416f8865112e481c8ec80cd243d02560e2811280b7025402d811902b203f208cc0690c86018a063c01f01864732052d10101864432034c063017a029408c8a87018e04b4089806923a1031e0528805064a071c33882ab1206314c543811900c602f4004800d00c2044c09d814711a2073c157827302f607dc10e80dd0c420a340e8826d018e0ebc0eb8150828f02f48cb8a87017a051c8e8413ba21643f488988130a35046620380a5814a018c05e91c4814b029402d91fc81e323b43d740ed80ce002400c822081a3019c00482dd24f2219429c889702750296031812903890256031822b012a069a031c063014a03440e18257240d034614980a580c60584089808b0386032c0bf880502ee0c9405281d923ea467407691e480c7070c08c8063050607c408980d100c2022c218880518a610dc11f821d11a203c4947845509b2116414b81b72352061c03d86be852f) (q (ReplayFast.packedGroup 6 0x1a2c23f91f70a7206b48e2402b8056021c34f80ad0522202403ac4b30fe9015643284d70225013e014800523d1011600a800523fd00a601480450256152a022c0050052013c02286a5084e152c0338185014501463b6925e809f00540028029011247fc213804f00a247c402b80050a0a005402290c7060211b404486a5077e47148618e6b12ae1e4c1218bcb16ce1ecc1b6832280a301148fd82eb2389013e282804f008a1a148f8805123f9013e8ff838300fe14142e38045009e497c175886101e2470a027d1c7004202f41d68074808b1a9405385cc807f0a7c26c81e6805300147af804f000a00a4002808f084e015c8f84029807e00a4758403f808a0c0401f801d00f200dc3ea88030fee0d6c43280ff011e090c05084cd00aa09dc0ca8b570e9a0de414f82df01c6037c19284d903b205744c488d30316416201fcead007e3aca022c0790089015e095817680a71f8492088650265013e002804f00a6023c21391c5017a05da029ceb11ebe00a601491c4809f00140298eb11ebe01e48fe84c70d4a013c8fd4053802a00148ff84271ebe023c00e83c9218a2bd482d402980f2007406c4005805200147e94029805200140814029800a014c0148061000a3a7400c805702f246a202bc0611d3900a608180290166465c05e854a805300a402b80bd01f900a602b91970c0a118401480e880af3a740178f4880a7005400291be80531c8c1a88121096e110a002c015000a00a402b8ff28053000c01480c301fa391c00180c31ff6152c77486a5085602ac212900b03d640042898150805340347f08251200202cc7748279011e1c8c0b981ff1c8e1a94475884710c6402c02790090602135c7d04005800a00a405a805300ae02ea01ec037007902ee00180c3084a00dc010845b048605fc01e8f68816b015c8e84041824e152a01ec079019100160148003002a001401e804123b100f600a803d000602d4020817309b205b414f91e30d6a42e41c185c716b619a205ac003008200748f180fd0cd22bd485c4041818603f2002c0050222000c01791d901763dca017c03701c900160b984d902da0a7c001802f03ce001402080c30a9605b414f817309b2079c02082eb0d4a10940a48f7d030a3dfa020cf5300824772002c16d053e05cc26c81e7011e000c002807f2172053c3cc400582da0a7c0b984d903ce1a9400180b50186152c01b8019000a22141ad88f11f0213341c88277092e1abc22440b5884a02d47a9854b23c2019c0c240bb8186152a017c02f1d4a3b141758ecd035e3b3a020c16f0cf2036a017c0031d4a0084061802f00f2047c715402f80063a94061802f0a9638aa017cea504f2129c767818d02ea0c6c3ec868916c500a6014800304fa00a4017805700c2010405d80791ed206fc90540bb898e482c9098615242900be0148425002a014c00c80a1017600bc02b9217012a2a2a05dc0571ed1028600c807904f2133204acaf50225014e03080408053005404a805300521814033805c80a7084402980b30142007400c8e288143084402980b301760282072c16d03c605ca05dc0371ef213b40b6817301fe1f6414f84d9145d02861088ec500a7109434e867b097202ec029861f089902562128015090a025400e801901410256059809501421a94072807f1e25039605984c71efe013c7be40a1816638aa04ac07904f2025401b80ff102e0d6c3ec92410952212443288cb0ffa4ab417c82fd042e1acc050823f048208ec11c8325053e0b7c06f83cb0352072a04ac0950d4a013c76740959da23b3428583831ce101d675980750486025406ac0370331032607f87fe812b116c17b8094816b3a9426391de81573f8427f9008812b00ac29c883907dd010602b8eba802b010400a83632379010600a91a1002a01047e9809500c2000c21280ab232607d48d38e9b01aa05fc7a240ab812a044c030820500fe01840a18567015600dc74e40ab8fca22b444091a8812b3f4c04a837b02da2c6402e81610155025604a91bc81570454824409582da0a8c1bd808f11521a1418282130129010600a91051fa6040c212804100c202ac8de81bd0db2044c03f87e50a3646a2055c17f0429010625881372379005600a804100ce00443e79138814f019c0068b4f0976057c24940a3a39202f48f94041802a010400880670f9e47f2031c07900fe3c2a020c01100ce1f3c0068041000600243cc91e08083019c00887cf0156485439181730962117c1cd4015808244647db8063000600540fa8061084a00540bf82750226028c4c5851b2245028e0e981131cfa386c73c85c5094218ec2b38142802b000c047837b02da05cc02e897116320a7c26c802b03a6005473f81e71e450056047897100ba005473180a3016a07e200ac05d005600540b984d902da0a7c04786a3006e079c3f28f1d1e060ca405a8f2702c23bba051c08f12e23a1a031c1e100c244e43518183084a1bcc34c81370f9e06240bf83610066018c1af88c10146177c1338a990abe1f02051c033029a0c7c43887c1093902562448222812301fc08940758f623aca022c7b11d61010602280410066108c351809101fa060c0bf805d00c60c9402b8f6b012a01d2048c04500820244351842306c205fc03b80e503063d82048c4230cba3d7a022c01d0122010401986a3008a03f40c1836100ba) (ReplayFast.packedGroup 6 0xf7415882c50f1d036e03e86c881b319c433682e4813316dc32240478cfa1a7c14584e3008e2cec04c8a36816b02d421a40d78dca13ca061c66b05ee08a42f54093824e0172035c313018600c406485db074608c419c8871034a01ac04940d580620c4c06480d50cda0bcc178838910e20da439c80b102fa170206ac031062603241d180c7067202c2066c281045e0b1413640c982720a2404386370cd619b411687cb04e20bc41b38225185902c60588870818f00c418c83d50461030e018840d03460c3412940c18ad60ff486840bb8dce2b1432c87ad0ed102d6327862508ed02ce03e84a1156d02c63c48544815b0e5459540ab851609ec005843c8153127c2508148814f022c96b40a385e22384179406d802e192a034c06d00d102362a0853d0c35010e01984e90eca010c059808d01ea18c446f408d884600cc046926f014501a64d5850300d20b2c3094057802e15b2015c02b00ad029600d80d481471c8c07b40a1885604c204ac0070215024e00186e8807b005c01e40918e46024a044c1270b1501ce0e1816880d30c84255405f87fe00a2000c20f0001016e066802880ab016c014404f824e14ba024c39505f5011614285dd1925010601490f6805f40ac0019028805300043179139000200a416080c6805300a48f88001005200bc02b9224805f00a400091f100571094020800d005500a601780bd00020cc4014900a80570cc437d82bf072a1a8c10189f50bce1c940154029808a000401780290042013c02f8001005e0084014804f017a0cc402a804920f101560178001017a0cc4034404f817a0cc48fe803b017a0cc42158425049a197402780810ea60bfc7c3404f807648747b68079009d0116000804500aa017e8fe837d20b5015601780bd00020cc4014842b028641e419d8095116d011601780bd00520084000804500aa47f437b833d05ea0de408983b515e5015633191fc808b00bc05e8001066200a4215814300be02f41988021008a0152024c33b009222da034c0292429017e21286fb256a00ac15f8395183a0b844fa404581024852014c05f1ff600a402f8001084e0b54022806700e616f2022c331008a41b2014c05f000200a4094806880e71a94948406980e647cc37b833d0fae0f84047838f06e201a2039c331044e436a02fc02f017a0004198805e80d31de4352806880bf402c8fe8001005e01cc04880bd0002022405e80210002017c1fa884920f222dc19d818f0476081c11f834905ee0fe4176405f800241f445b833b031e0174151823b040e017a044c6f1011102560c0818e808b22dc19d818f011e1de411d82070089024601080912406023c35290c90eae1434194837905f64802048c091007602f42138021011e1a9404486f121d20ca43f2807902fe3c5a048c0bd044d02261ce832f02da0fe41c74073805e000405e863e80d30fe40f487b6805f00bc00091fd05aa167c1984049831e08ec089806b11ad00be000862f23c200bc0008255003201240348ece805f00bc7f4802f1fc200bc0008255201501a6077846106a202cc27c404193fa019c2b2402f80d20104017800101524712034d1fd008300bc000804100af0cf411d823d122e08cc37b82a904d20bbc61a830b184a12b42fa4041a3c248940248041005e024483c8055807648d4027c64b2429012600088b7025a0cec1d482a3031e08ec3028584808301048f080010d4a08ca022c3f909ed0106000816d0082066c033816b071e0cbc1fc404182e619b42a3402f805e4714000842500824782015c4250df64ad40158067027900be0178001084647f4020c33d0bd900be000855500021bec473842304aa00ae37d839513fa1a8c2f685e700ce0cdc60583bb13e900a62888000804704bc0d5401f866a08ec1de823c802b10a42f940058852015a000c0012232000488280030002007c0028061075a02cc061910e800b00047db80230002005400f80030fe2044c0fa8005084a05fc89188b30a3620c40d840238002007c014817309ce05b400280151d062c6401140298166000c2128fad018605fa011c17302da03ac15480b3000610940bf804105ae030c0529027072e420c57a81db070601244a4401f8002007c0028061000603f40b6817300ce030c093829f09b218148138fad210626b4886401f800a0004011801f08ea044c28d8e831f6e20c423a81130706007c2e1898b051e005c10440238002448c7418fb7005e3c92002c001002a44ea000c0050002468200ec0d3068a063a000c0051fd2000400a8005005210a42f9801d23d247fc08983831296416c06091fc8003011400280290056013c8f8808723d202042e18023000200848e283610816044c82d82bb03b606c419288290c4608f2011c08700aa471405e865d0ce6025482d819d00460a3440f88c880ab102c08986e120b5013e00291f1000a013c00ec01d1ebd013e0028029005647a402285c3010200147af8025009e471405e80730d1614e444c87e50d1e00ec17b8a4120b5013e0128029000a044c1c1894b20b6049c05880e123f500ae002802b00323ac2015c015000a47fc027806923e202040148005002a170c758803701ae1f942a492571b86371c456889909b6137401580550a4a11fc8fb83010b2217c424f864080d347c403480810b863ac401b87e51ebe22b444c856d070e)))) (q (q (ReplayFast.packedGroup 6 0x2452039c0090b59019e004887080cb00242a24063801225c202ec00900e50166004817e80a3002418340438012054a01fc0090299004e0048012807b0024179402b805600f48bb80f7007b1a9401f8084805700ac28e803f00a900ae004808f008615948c4805d06f2014401e80590042458c5438fc5230e00ac04f85c715e640f202ec04300120e3c37b918680b3455400481e080a301448b140438086452a028c009011e083c006803525ad010e004804300ba083c01a800d22c5010e16a8001007b010487780430019007e07092c2803719b400f4019841a0212008c11b0eb100368aa800d21ee002401880a6801b0024020800d0512004406a831312e201ac02c80af04c219b431980a2802300241448fc504ee0a2c031806122da028407c800900620dfc05080810bf21b0c5058037111e461470e8321032d00360208fc5001a004400d8037003245b44d591850a8612bc01e401980f2037a008c01122da002407d8e9080230064008403d81b63c1200cc00908ea000c06a80ad135601ac3b791850152033a008c47500c2387406d89ab230900360048041084a021c4c6400981fa02f4004803d22a90026081806700120064049805100ca112c223845d03ca040c09b80670c0a00f40088009001a157c0a581210a4208c40dd81f280cb00f4048916d020603f424b8065251e159c326909e80cb00f4048916d013205640818093026e019c302800900a2038c00680ab06c6006408380fd0a3a14240fe839b03ca10e453c867101b2134c61180a50ede03d417b831900ca04fc068409180a2024c048810280a300f4083812900a243da049c03d230d006600c803d00d1006601e81290032000487d4019807a041c09480110202006487b403d8132056404980fd0a3a015408180e508b204a407880c50ec608f41ed83e501fe08fc03382c300120034136877f013603cc767803d2015031607e851d00aa03fc11a80c4812703f407880928123024438e8190820703f428e916302060152078c0fd0a3a03c402a4107928603f428e812900aa03c48de410381e247f207ec12b01fa45da07fc06700120d5207ec055244a03c603380c506860a6a070d2c50b4e1152062c0670746055a04cc127013101ee1d086a300f502660628099209e02f443b40c581322714062905081870e8424a4099813240f4033829b0746055c1a19078814b019c00484bd0895026681e800d024a0152015d09f00564312049c0bd23c100fe01f816d05520a6a01fc03f0d06019c8e28063811e1b3201fc67d00f200fc2a68681011e0b1c001841101261c3c03390c51fd2000c8d080031d62000c04786a5131623cc8fe91fb23ee47fc04c8358807f023c33e868100ce00fc03186cd23f1018e03c86810e1e402404782c700c63b3403fc45b08f5018e34080670b463df201fc06323e2023c03c82c70e1e019c35282b502da168c7618f73007e3fea031c08f00ce1b340708543011e01e4163841101261c3c33686a50652219c8d080c300fe007c7358063014901fe43382c70e1e19b4061801f00fe02947584079a2c61a0c8aa8079150e1a5407840798d06019c07d8a871f8a000c340918500f200dc74840f1851203240b14079811e1a9403c834d02ce45da003c28b0d3e19f407885ef0da6001c5ed8b38807b00f47bf40898112004a07bc00322c503d60418ad881c7038c96140c9805a04a418980c8811310a4044842522c5022633782c300a9007e014868120163fa4044801f201600a4340868300ce03d4018813481eb081c0a292c514d1007e1d0801f050e24c2075c25d01d503c633e828b0d3e1ae2029c0310cfa208c1058053045d03be16382c281db0e8c14d834102ad03ae125877480df0e8403783a1070a2b343a840e985562d02072c003036a0152029c67d00a5038e1b783730461024e1d0808f0a2a2ad42d0402784960b1c08480270462017c1b282ab046d021601483fb00b501ee106806f871a1e7202cc025082a068c0b84053848e082c48740058de622fa000c07b00a6000402c800518a60abc468821c800b083c02a808b00090166107800111a20aac15780851182314c04588d10529014e8a5805180f6458c00180190c2a45dc200918500a245b40308e9100a6455434c9189074e427a029c615230a000c8bb85430f990146001917704a20bac8aa4019a2c601440308e9122fa45b4001917700321a8c02991550306016420084711f89014e51d88871096297c84f40199d2200648b6800322ee46242e1805300b21a9c7e240598066000c8bb80a70f0203b484f40539d22455422d9155000645dc8b691890b8645f43818083213d014603d9163150e3f14001917700a20d8c454837b01fa427c748807f003200dc02984010cfe455404981b280a3458c5438fc5011e000c8bb918900a201bc2058e91207a006457a909e80a301ec8b1800322ee455402880c501c603f4072903d00b2427a037c06f01f901468b180e901d6454c8ad91570f26014484b40eb950e031417580fd22fe3f1c7498a6f0a963cea074c00322f645448ba9179018a0c043c985970a963cd2049ca870b0e04340498c4b055a14d2072c5871811038e375819b0c9e15cc248881480a30e0c2e3805080f7083c02d918680f301ec7ca80791e0901ee03d841881b7150c06d40e180ce168a06fc74d16ae) (q (ReplayFast.packedGroup 5 0xc741164007800200c400283a1000d003600a800c800f0a2c33e8797012a001c5dd806f0175008600080050cda03b200ac003000200c4002842900a2008c8fe401389a2047423680d6801b0004018842900a2004c00580031ebe000c006905a800f00040188005051619f43cb8007177601ba009c00100620014338866d0d8e02a41d1829b0586055c05682a907b60502006c71500064714001809b00763fa2000c00500aa000400a800c8003001401480a300aa000c01580012229003600280290116015409282ab0146016c06980850ce6004c001851d0ce2002c000802f1e3e158488480390135002e002802b0016015401480030146000488a807d002a3c7a005c077000a00ac1d08021001619ac38782c7001a00640608289005a032403a400b80ee0094144802d1662002c0094025800a01dc01281090056030405182ab01960144629821f04da20141ed821d068a485403e8f7e804b00140158249176e314c060402180ee001401586a300f61014124800d1662009c06080e9055608dc19986e3059a19442878262801b0014124802b0e1e0304144802d12010016015916d22c600d40028113006645540068021145646148b1842500b200d4006802b000a044c0008041004a02947e2806300664554010916d05f6012418b837904d6099c8c4850d009e039c7784041801a00d40158005022600048b1803322aa00848b68083084a01047e280bf23121cf48c289e9012e0282020c0210b8a27a435384a11c3900ce006802b22da00140898083006a458c01980a51f8a00048c3851b11ae027c23081b9048a3a42006c035000a458c020800d0116024a002d163000a03dc107800d22ed00168b1802b0d0600140358060806b03dc8bb400581ee45dc8b18683006a46240029186806b012c015916d22c600d40528fc501021d8405a8069008e3a3c79b803700d9012e015916d0b86458c01a80a51f8a020402b889724ea012c24b804c80af23c4015916d0b86458c01a80a51f8a02d40408069230a1ebc3c98675079a232c02b80b118ea128c044849b011a02e202bc035014a3f1401b802b22da02d402b8f38816b00ac8b68035014a3f14040868301ee021c14485fd022e11e45db81390246462417b827f092e45dc02585c3112a096443187d3019a0de416e80b5039203248a440b58f5e01a48c240b18d06181470e408980fa012c4478851118e1e4c35886870e1500260048088815f002409a40ad801202c2054c009018d01ae004806a814f002405a40a58012029a00ec0090039028e00481c28137002405b4099801216ca049c00906c1024600485fa811f002436640798012) (ReplayFast.packedGroup 4 0x3e00786811356099433b4015800a000401880090036004400b80150211006e0008005063a030c006c00b0019001e0008031000e02aa006c02b242900260008031000a0e84004400b800200c400283a10016002604380090512032404780170fea074401491fc8017000401880050016004400b800c802300040188005156a043c07580ad00420e2401e400d800a0004005800d00620e840158021002200b420182870746014c4d58931124a024400d802f03da034c1a2801d0026099c0d081ef03f6182c019c1050f5207541e1402fa3fa3b3c8f08f7f006e02ca016c0010062002c008802d000a0e8404e402d881a067c0334011800a00040058031002210341038066802300040028011002a03ba008c0050002002c0068021006200ac03280ad0bfe0ecc2018287074607544d58925045a19ac1378235008a0044305802c8043000401880050cda008405483a3058602b200bc0cb00a1002e0008319063a0c4c018800500020e8406e82a9182a01740028001074203741548b49182a0bdc005802920f246f48058f7f1d9e08f401d80170d1900b68fe907920163dfc8f0803b016500a600280c30001009e05381050a9e01cc2b880790b690096018866b04e208a405640238842019200ac001006200141d0805f04962d24154825f01ba))) (q (ReplayFast.packedGroup 3 0x8b40068023046a004c04c801f0005004e00d800100620a1c1168005046a100c341866b001200840078011002e001c1d0802b08da00b40f7802f0026182c2e7802680470034000801d050e00a43358015003600c400283a1047a09bc0698022805f0004004801b0042003c002866b0d0600b40f78031050e08b42018011002e001c1d0802b04ce08d400986bb03f6182c0d08032805b0014000801b08da00c4143822d0012004400b8007074200ac01f8043076607541378235002613140138b6c8007000c057401d802a006c0048001006200141d0801d01b900a600a801b00120004018800507460a6c00ec0710159) (q (ReplayFast.packedGroup 2 0xc00d82490ee600c40048011002e017c003800b0056023c75591c523ce3f8c03f8f5880070004002800305360aa460a80010062006c00183a30012005405640038006005400d8009000200c400283a10cd62dac00c8065076603741548024800700540028001003600240188021001e00a4341801d050e) (ReplayFast.packedGroup 0 0x20014018801b00060924116800704be240a003c0050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40774 : (runProg 6 (evenMask 217) (s40774,get4 s40774 0) p40774).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6339 := (m.poolC false [12, 57] [63] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h52 h57 h67 h74 h77 h85 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u52 (R u51 (R u49 Z2576 49) 51) 52)
  have u59 := (R u52 (R u51 (R u49 Z2577 49) 51) 52)
  have u35 := (R u52 (R u51 (R u49 Z2578 49) 51) 52)
  have u19 := (R u52 (R u51 (R u49 Z2579 49) 51) 52)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s40774 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3380,(R (R Z7163 u55 55) u119 119),(R u1 Z3 1)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4997,(R (R Z7794 u35 35) u59 59),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1642 32),Z5748,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),(R (R Z6690 u55 55) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R u1 Z207 1),Z3619,(R (R Z7398 u19 19) u77 77),(R u1 Z207 1)⟩,⟨(R u85 Z1122 85),Z5128,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5998,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2557 113),Z6801,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z356,Z3879,Z7515,Z356⟩,⟨Z1316,Z5265,Z1316,Z1316⟩,⟨(R u48 Z2044 48),Z6250,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2946,Z6931,Z2946,Z2946⟩⟩,⟨⟨Z548,Z4910,(R (R Z7625 u19 19) u59 59),Z548⟩,⟨Z1482,Z5417,Z1482,Z1482⟩,⟨Z2231,(R (R (R Z6434 u19 19) u55 55) u119 119),Z2231,Z2231⟩,⟨Z3150,(R (R Z7033 u55 55) u119 119),Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3434,(R Z7306 u77 77),(R u1 Z45 1)⟩,⟨Z922,Z5020,Z7826,Z922⟩,⟨(R u96 Z1658 96),Z5788,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2410 48),Z6721,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z268,Z3680,(R (R Z7420 u19 19) u77 77),Z268⟩,⟨(R (R (R Z1170 u19 19) u21 21) u55 55),Z5173,(R (R (R Z1170 u19 19) u21 21) u55 55),(R (R (R Z1170 u19 19) u21 21) u55 55)⟩,⟨Z1931,(R Z6043 u77 77),Z1931,Z1931⟩,⟨(R u113 Z2724 113),(R Z6839 u35 35),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z403,Z4192,Z7541,Z403⟩,⟨(R u74 Z1353 74),Z5303,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6300 u19 19) u77 77),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2988,Z6951,Z2988,Z2988⟩⟩,⟨⟨(R u74 Z595 74),Z4931,(R (R (R Z7701 u35 35) u55 55) u119 119),(R u74 Z595 74)⟩,⟨(R u32 Z1523 32),Z5537,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2269 112),Z6523,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3190,(R (R (R Z7078 u55 55) u77 77) u119 119),Z3190,Z3190⟩⟩⟩,⟨⟨⟨Z147,Z3488,(R (R Z7330 u19 19) u59 59),Z147⟩,⟨Z1001,Z5056,Z1001,Z1001⟩,⟨Z1755,Z5859,Z1755,Z1755⟩,⟨(R u48 Z2463 48),Z6740,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z295,Z3762,(R (R Z7454 u35 35) u77 77),Z295⟩,⟨(R u32 Z1221 32),Z5200,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1960,Z6090,Z1960,Z1960⟩,⟨Z2771,Z6864,Z2771,Z2771⟩⟩,⟨⟨(R u74 Z498 74),Z4758,(R Z7578 u19 19),(R u74 Z498 74)⟩,⟨Z1403,Z5346,Z1403,Z1403⟩,⟨Z2142,(R Z6338 u77 77),Z2142,Z2142⟩,⟨Z3044,(R Z6983 u35 35),Z3044,Z3044⟩⟩,⟨⟨Z671,Z4947,(R Z7733 u35 35),Z671⟩,⟨(R u96 Z1561 96),Z5603,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2311,(R Z6584 u35 35),Z2311,Z2311⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7100 u19 19),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z182,Z3557,(R (R Z7373 u55 55) u119 119),Z182⟩,⟨(R u85 Z1076 85),Z5072,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1848,Z5934,Z1848,Z1848⟩,⟨(R u112 Z2482 112),Z6778,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z322,Z3860,(R (R Z7481 u59 59) u77 77),Z322⟩,⟨Z1281,Z5236,Z1281,Z1281⟩,⟨Z2004,(R Z6134 u35 35),Z2004,Z2004⟩,⟨(R Z2864 u55 55),(R Z6892 u35 35),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z520,Z4839,(R (R Z7600 u19 19) u35 35),Z520⟩,⟨(R u32 Z1431 32),Z5376,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2181 74),(R (R Z6387 u55 55) u119 119),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3105,(R Z7006 u35 35),Z3105,Z3105⟩⟩,⟨⟨Z738,Z4972,(R (R (R Z7764 u55 55) u59 59) u119 119),Z738⟩,⟨(R u96 Z1602 96),Z5700,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2345 u77 77),Z6628,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3325,(R (R Z7133 u55 55) u119 119),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,(R (R Z7167 u55 55) u119 119),(R u65 Z21 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5002,Z7800,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1646 96),Z5752,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2387 112),(R (R Z6698 u55 55) u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨(R u65 Z227 65),Z3637,(R Z7404 u77 77),(R u65 Z227 65)⟩,⟨(R u85 Z1127 85),Z5139,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1911,(R (R Z6014 u55 55) u119 119),Z1911,Z1911⟩,⟨(R u52 (R u51 Z2634 51) 52),(R Z6807 u19 19),(R u52 (R u51 Z2634 51) 52),(R u52 (R u51 Z2634 51) 52)⟩⟩,⟨⟨Z366,Z3884,(R Z7522 u35 35),Z366⟩,⟨(R u74 Z1336 74),Z5269,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2058 112),Z6268,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2965,(R Z6936 u77 77),Z2965,Z2965⟩⟩,⟨⟨Z557,Z4915,(R (R (R Z7629 u19 19) u55 55) u119 119),Z557⟩,⟨(R u85 Z1497 85),Z5476,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2236,(R (R Z6442 u19 19) u59 59),Z2236,Z2236⟩,⟨Z3154,(R Z7055 u19 19),Z3154,Z3154⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3443,(R Z7311 u35 35),(R u65 Z65 65)⟩,⟨Z927,Z5029,Z7831,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5811,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2430 112),Z6726,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z275,Z3703,(R Z7436 u77 77),Z275⟩,⟨(R u85 Z1185 85),Z5185,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1944,(R Z6050 u19 19),Z1944,Z1944⟩,⟨Z2748,(R Z6846 u59 59),Z2748,Z2748⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4384,Z7545,(R u74 (R u65 Z440 65) 74)⟩,⟨Z1372,Z5309,Z1372,Z1372⟩,⟨Z2110,(R Z6312 u77 77),Z2110,Z2110⟩,⟨Z2993,(R Z6957 u59 59),Z2993,Z2993⟩⟩,⟨⟨Z621,Z4935,(R (R Z7708 u55 55) u119 119),Z621⟩,⟨(R u32 Z1533 32),Z5545,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2279 112),Z6532,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3194,(R Z7082 u19 19),Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z153,Z3495,(R (R Z7349 u55 55) u119 119),Z153⟩,⟨Z1017,Z5060,Z1017,Z1017⟩,⟨Z1762,Z5865,Z1762,Z1762⟩,⟨(R u48 Z2468 48),Z6745,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z299,Z3813,(R (R (R Z7459 u35 35) u59 59) u77 77),Z299⟩,⟨(R u96 Z1236 96),Z5205,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1969,Z6100,Z1969,Z1969⟩,⟨Z2777,(R Z6876 u59 59),Z2777,Z2777⟩⟩,⟨⟨(R u74 Z504 74),Z4773,(R Z7583 u19 19),(R u74 Z504 74)⟩,⟨Z1408,Z5355,Z1408,Z1408⟩,⟨(R Z2161 u10 10),(R (R Z6344 u59 59) u77 77),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R Z3050 u115 115),(R (R Z6988 u55 55) u119 119),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z693 u10 10),Z4951,(R (R Z7739 u35 35) u59 59),(R Z693 u10 10)⟩,⟨(R u32 Z1574 32),Z5614,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2315,(R (R (R Z6588 u35 35) u55 55) u119 119),Z2315,Z2315⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7105 u19 19) u59 59),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z186,Z3564,(R (R Z7379 u55 55) u119 119),Z186⟩,⟨(R u85 Z1083 85),Z5083,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R Z1865 u116 116),Z5956,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u112 Z2487 112),(R Z6783 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z330,Z3866,(R (R Z7486 u59 59) u77 77),Z330⟩,⟨Z1293,Z5242,Z1293,Z1293⟩,⟨Z2016,Z6150,Z2016,Z2016⟩,⟨(R Z2892 u116 116),(R (R Z6897 u55 55) u119 119),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z530,Z4875,(R Z7605 u19 19),Z530⟩,⟨(R u96 Z1445 96),Z5381,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2193,(R Z6394 u59 59),Z2193,Z2193⟩,⟨Z3121,(R (R Z7012 u55 55) u119 119),Z3121,Z3121⟩⟩,⟨⟨Z742,Z4977,(R (R (R Z7772 u35 35) u55 55) u119 119),Z742⟩,⟨(R u96 Z1606 96),Z5711,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2349 48),(R (R Z6639 u55 55) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3331,(R (R (R Z7141 u35 35) u55 55) u119 119),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3395,Z7171,(R u65 Z32 65)⟩,⟨Z894,Z5012,Z7811,Z894⟩,⟨(R u96 Z1650 96),Z5771,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2401,Z6706,Z2401,Z2401⟩⟩,⟨⟨Z247,Z3663,(R (R Z7409 u59 59) u77 77),Z247⟩,⟨(R u85 Z1131 85),Z5145,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1920,(R Z6022 u59 59),Z1920,Z1920⟩,⟨(R u52 (R u51 Z2638 51) 52),(R (R (R Z6814 u19 19) u55 55) u119 119),(R u52 (R u51 Z2638 51) 52),(R u52 (R u51 Z2638 51) 52)⟩⟩,⟨⟨Z379,Z4060,(R Z7529 u59 59),Z379⟩,⟨Z1340,Z5274,Z1340,Z1340⟩,⟨(R u112 Z2067 112),Z6284,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6941 u77 77),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z563 u67 67),Z4923,Z7689,(R Z563 u67 67)⟩,⟨Z1505,Z5501,Z1505,Z1505⟩,⟨(R u48 Z2243 48),Z6496,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3158,(R Z7066 u59 59),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3449,Z7317,(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z933 u81 81),Z5034,Z7847,(R Z933 u81 81)⟩,⟨(R Z1734 u33 33),Z5815,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2434 112),Z6730,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z282,Z3710,(R Z7443 u77 77),Z282⟩,⟨(R Z1199 u119 119),Z5192,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1951,Z6064,Z1951,Z1951⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R (R Z6852 u35 35) u55 55) u119 119),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u65 Z452 65),Z4732,(R (R Z7557 u55 55) u119 119),(R u65 Z452 65)⟩,⟨Z1390,Z5325,Z1390,Z1390⟩,⟨Z2131,(R Z6322 u77 77),Z2131,Z2131⟩,⟨Z2998,(R (R Z6962 u19 19) u35 35),Z2998,Z2998⟩⟩,⟨⟨Z628,Z4939,(R (R Z7714 u55 55) u119 119),Z628⟩,⟨(R u96 Z1547 96),Z5561,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2286 112),Z6552,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3210,Z7087,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z159,Z3528,(R (R Z7358 u55 55) u119 119),Z159⟩,⟨Z1027,Z5064,Z1027,Z1027⟩,⟨(R Z1813 u67 67),Z5869,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u112 Z2474 112),Z6768,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z305,Z3829,(R (R (R Z7464 u55 55) u77 77) u119 119),Z305⟩,⟨(R u96 Z1244 96),Z5213,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1973,(R Z6112 u77 77),Z1973,Z1973⟩,⟨Z2781,(R (R Z6880 u55 55) u119 119),Z2781,Z2781⟩⟩,⟨⟨(R u74 Z508 74),Z4779,(R Z7590 u19 19),(R u74 Z508 74)⟩,⟨Z1412,Z5363,Z1412,Z1412⟩,⟨Z2167,(R Z6352 u19 19),Z2167,Z2167⟩,⟨(R u52 Z3067 52),Z6994,(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩,⟨⟨(R u74 Z714 74),Z4958,(R (R Z7744 u55 55) u119 119),(R u74 Z714 74)⟩,⟨(R u32 Z1578 32),Z5645,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2329,Z6610,Z2329,Z2329⟩,⟨Z3317,Z7121,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3579,(R (R Z7388 u55 55) u119 119),(R Z190 u67 67)⟩,⟨(R u85 (R Z1091 u81 81) 85),Z5100,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨(R Z1869 u116 116),(R Z5972 u77 77),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2515 113),(R (R (R Z6789 u55 55) u77 77) u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z346,Z3871,(R Z7493 u19 19),Z346⟩,⟨(R Z1304 u81 81),Z5253,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2025,Z6160,Z2025,Z2025⟩,⟨(R u113 Z2928 113),(R Z6919 u19 19),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z534 u9 9),Z4897,(R (R Z7610 u19 19) u59 59),(R Z534 u9 9)⟩,⟨(R u96 Z1452 96),Z5397,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2218,(R Z6410 u19 19),Z2218,Z2218⟩,⟨Z3133,Z7017,Z3133,Z3133⟩⟩,⟨⟨Z767,Z4983,(R (R (R Z7778 u35 35) u55 55) u119 119),Z767⟩,⟨(R u32 Z1627 32),Z5720,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2359 48),(R Z6646 u59 59),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3339,Z7147,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3425,(R (R Z7298 u35 35) u77 77),(R u1 Z38 1)⟩,⟨(R (R Z907 u17 17) u50 50),Z5016,(R Z7815 u59 59),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1654 96),Z5784,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2405 48),(R Z6716 u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z262,Z3670,(R (R Z7415 u19 19) u77 77),Z262⟩,⟨Z1139,Z5156,Z1139,Z1139⟩,⟨Z1925,Z6031,Z1925,Z1925⟩,⟨(R u52 Z2648 52),(R Z6830 u35 35),(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z392,Z4100,(R (R (R Z7535 u35 35) u55 55) u119 119),Z392⟩,⟨(R u74 Z1347 74),Z5284,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2074 112),Z6292,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2984,(R Z6946 u19 19),Z2984,Z2984⟩⟩,⟨⟨Z590,Z4927,Z7696,Z590⟩,⟨Z1519,Z5506,Z1519,Z1519⟩,⟨(R u48 Z2255 48),Z6516,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3181,(R (R Z7073 u35 35) u77 77),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3455,(R Z7325 u19 19),(R u1 Z90 1)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5044,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1749,Z5847,Z1749,Z1749⟩,⟨(R u48 Z2456 48),(R Z6735 u19 19),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z289,Z3756,(R (R (R Z7449 u55 55) u77 77) u119 119),Z289⟩,⟨(R u32 Z1212 32),Z5196,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1956,Z6076,Z1956,Z1956⟩,⟨Z2763,Z6858,Z2763,Z2763⟩⟩,⟨⟨(R u74 Z491 74),Z4742,(R (R (R Z7562 u55 55) u59 59) u119 119),(R u74 Z491 74)⟩,⟨Z1398,Z5334,Z1398,Z1398⟩,⟨Z2136,(R Z6332 u77 77),Z2136,Z2136⟩,⟨Z3032,(R (R (R Z6967 u19 19) u55 55) u119 119),Z3032,Z3032⟩⟩,⟨⟨(R Z639 u9 9),Z4943,(R (R Z7723 u55 55) u119 119),(R Z639 u9 9)⟩,⟨(R u96 Z1557 96),Z5583,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2302,(R Z6564 u59 59),Z2302,Z2302⟩,⟨(R (R Z3236 u55 55) u59 59),Z7092,(R (R Z3236 u55 55) u59 59),(R (R Z3236 u55 55) u59 59)⟩⟩⟩,⟨⟨⟨Z165,Z3534,(R Z7365 u35 35),Z165⟩,⟨(R Z1040 u116 116),Z5068,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1818,Z5879,Z1818,Z1818⟩,⟨(R u112 Z2478 112),Z6774,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z310,Z3847,(R Z7471 u77 77),Z310⟩,⟨(R (R Z1275 u9 9) u17 17),Z5224,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z1977,Z6126,Z1977,Z1977⟩,⟨Z2785,Z6887,Z2785,Z2785⟩⟩,⟨⟨Z512,Z4803,(R (R Z7595 u19 19) u59 59),Z512⟩,⟨(R u32 Z1420 32),Z5372,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2172 74),Z6370,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z3100 u116 116),(R Z7001 u35 35),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z724,Z4968,(R (R Z7750 u55 55) u119 119),Z724⟩,⟨(R u32 Z1582 32),Z5658,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2338,Z6618,Z2338,Z2338⟩,⟨Z3321,Z7127,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3615,(R (R (R Z7393 u55 55) u59 59) u119 119),(R u1 Z195 1)⟩,⟨Z1114,Z5110,Z1114,Z1114⟩,⟨(R (R Z1892 u33 33) u53 53),Z5986,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2553 113),Z6796,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3875,(R Z7498 u19 19),(R Z351 u67 67)⟩,⟨Z1309,Z5261,Z1309,Z1309⟩,⟨(R Z2029 u119 119),(R Z6234 u77 77),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u113 Z2936 113),Z6925,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z541,Z4904,(R Z7615 u19 19),Z541⟩,⟨Z1466,Z5411,Z1466,Z1466⟩,⟨Z2227,(R Z6422 u19 19),Z2227,Z2227⟩,⟨Z3141,(R (R Z7027 u55 55) u119 119),Z3141,Z3141⟩⟩,⟨⟨(R Z774 u77 77),Z4993,(R Z7788 u35 35),(R Z774 u77 77)⟩,⟨(R u32 Z1633 32),Z5743,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2363 48),(R (R Z6676 u55 55) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3359,Z7153,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3384,Z7164,(R u1 Z4 1)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4999,(R (R Z7796 u35 35) u59 59),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1643 96),Z5749,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2378 112),(R (R Z6692 u55 55) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨(R u1 Z212 1),Z3620,(R Z7401 u77 77),(R u1 Z212 1)⟩,⟨(R u85 Z1124 85),Z5132,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1899,Z6002,Z1899,Z1899⟩,⟨(R u113 Z2558 113),(R (R Z6802 u55 55) u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z357,Z3880,Z7517,Z357⟩,⟨(R Z1328 u10 10),Z5266,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u48 Z2045 48),Z6252,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2958,(R Z6932 u77 77),Z2958,Z2958⟩⟩,⟨⟨Z550,Z4911,(R Z7626 u19 19),Z550⟩,⟨Z1485,Z5459,Z1485,Z1485⟩,⟨Z2232,(R (R (R Z6436 u19 19) u55 55) u119 119),Z2232,Z2232⟩,⟨Z3151,(R Z7034 u59 59),Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3436,(R Z7307 u19 19),(R u65 Z62 65)⟩,⟨Z923,Z5021,(R (R Z7827 u55 55) u119 119),Z923⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5801,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2411 48),(R Z6722 u35 35),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z269,Z3697,(R (R (R Z7421 u19 19) u59 59) u77 77),Z269⟩,⟨(R u85 Z1175 85),Z5178,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1934,(R Z6044 u77 77),Z1934,Z1934⟩,⟨(R u113 (R u85 Z2725 85) 113),Z6840,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨Z404,Z4212,(R (R Z7542 u55 55) u119 119),Z404⟩,⟨Z1355,Z5304,Z1355,Z1355⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6306 u77 77),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2989,Z6952,Z2989,Z2989⟩⟩,⟨⟨(R u74 Z605 74),Z4932,(R Z7702 u35 35),(R u74 Z605 74)⟩,⟨(R u32 Z1530 32),Z5542,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2273 112),Z6524,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3191,(R Z7079 u77 77),Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z148,Z3489,(R Z7331 u19 19),Z148⟩,⟨(R u52 Z1005 52),Z5057,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1759,Z5862,Z1759,Z1759⟩,⟨(R u48 Z2465 48),Z6741,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z296,Z3763,(R (R Z7456 u35 35) u77 77),Z296⟩,⟨(R u96 Z1229 96),Z5201,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1963,Z6092,Z1963,Z1963⟩,⟨Z2774,(R (R Z6865 u55 55) u119 119),Z2774,Z2774⟩⟩,⟨⟨(R u74 Z499 74),Z4763,(R (R Z7579 u19 19) u35 35),(R u74 Z499 74)⟩,⟨Z1404,Z5348,Z1404,Z1404⟩,⟨Z2144,(R Z6339 u77 77),Z2144,Z2144⟩,⟨(R Z3046 u115 115),Z6984,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z679,Z4948,(R Z7736 u35 35),Z679⟩,⟨Z1570,Z5610,Z1570,Z1570⟩,⟨Z2312,(R (R (R Z6585 u35 35) u55 55) u119 119),Z2312,Z2312⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7102 u19 19),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z183,Z3559,Z7374,Z183⟩,⟨(R u85 Z1077 85),Z5077,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1851,Z5942,Z1851,Z1851⟩,⟨(R u112 Z2483 112),(R Z6779 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z323,Z3861,(R (R (R Z7483 u55 55) u77 77) u119 119),Z323⟩,⟨Z1284,Z5237,Z1284,Z1284⟩,⟨Z2007,Z6138,Z2007,Z2007⟩,⟨(R (R Z2887 u116 116) u119 119),Z6893,(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨Z521,Z4843,(R (R (R (R Z7601 u19 19) u35 35) u55 55) u119 119),Z521⟩,⟨(R u32 Z1432 32),Z5377,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2182 74),(R (R Z6388 u55 55) u119 119),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3108,(R (R Z7007 u35 35) u59 59),Z3108,Z3108⟩⟩,⟨⟨Z739,Z4973,(R (R Z7765 u55 55) u119 119),Z739⟩,⟨(R u96 Z1603 96),Z5704,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2346 u77 77),Z6635,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3326,(R Z7137 u35 35),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3392,(R (R (R Z7168 u55 55) u59 59) u119 119),(R u65 Z23 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5004,(R (R Z7808 u55 55) u119 119),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1647 96),Z5757,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2388 112),(R (R Z6700 u55 55) u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z3639,(R Z7406 u77 77),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u85 Z1128 85),Z5141,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1912,(R (R Z6016 u55 55) u119 119),Z1912,Z1912⟩,⟨(R u52 (R u51 Z2635 51) 52),(R Z6808 u19 19),(R u52 (R u51 Z2635 51) 52),(R u52 (R u51 Z2635 51) 52)⟩⟩,⟨⟨Z372,Z3885,Z7523,Z372⟩,⟨Z1337,Z5270,Z1337,Z1337⟩,⟨(R u112 Z2061 112),(R (R Z6278 u55 55) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6937 u35 35) u77 77),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z559 u67 67),Z4916,(R (R Z7630 u19 19) u59 59),(R Z559 u67 67)⟩,⟨Z1499,Z5478,Z1499,Z1499⟩,⟨Z2237,(R (R Z6444 u19 19) u59 59),Z2237,Z2237⟩,⟨Z3155,Z7057,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3445,Z7313,(R u74 (R u65 Z66 65) 74)⟩,⟨Z928,Z5030,(R Z7832 u59 59),Z928⟩,⟨Z1712,Z5812,Z1712,Z1712⟩,⟨(R u112 Z2431 112),(R (R Z6727 u55 55) u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z276,Z3704,(R (R (R Z7440 u55 55) u77 77) u119 119),Z276⟩,⟨(R u85 Z1186 85),Z5186,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1946,Z6058,Z1946,Z1946⟩,⟨Z2749,(R Z6848 u35 35),Z2749,Z2749⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4536,(R (R Z7548 u55 55) u119 119),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1381 u19 19),Z5312,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2121,(R (R Z6314 u35 35) u77 77),Z2121,Z2121⟩,⟨Z2994,Z6958,Z2994,Z2994⟩⟩,⟨⟨Z622,Z4936,Z7709,Z622⟩,⟨(R u32 Z1534 32),Z5546,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2280 112),(R Z6534 u35 35),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3206,Z7084,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z154,Z3496,Z7350,Z154⟩,⟨Z1018,Z5061,Z1018,Z1018⟩,⟨Z1763,Z5866,Z1763,Z1763⟩,⟨(R u48 Z2471 48),(R Z6764 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z300,Z3816,(R (R Z7460 u35 35) u77 77),Z300⟩,⟨(R u96 Z1238 96),Z5209,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1970,Z6106,Z1970,Z1970⟩,⟨Z2778,Z6877,Z2778,Z2778⟩⟩,⟨⟨(R u74 Z505 74),Z4774,(R (R (R Z7584 u19 19) u55 55) u119 119),(R u74 Z505 74)⟩,⟨Z1409,Z5356,Z1409,Z1409⟩,⟨(R Z2162 u10 10),(R Z6346 u77 77),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3051 u115 115),Z6989,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z694 u10 10),Z4952,(R Z7740 u35 35),(R Z694 u10 10)⟩,⟨(R u32 Z1575 32),Z5615,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2319,(R (R Z6594 u35 35) u59 59),Z2319,Z2319⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7106 u19 19),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z187,Z3566,Z7380,Z187⟩,⟨(R u85 Z1088 85),Z5087,(R u85 Z1088 85),(R u85 Z1088 85)⟩,⟨Z1866,Z5958,Z1866,Z1866⟩,⟨(R u113 Z2507 113),(R (R Z6784 u35 35) u77 77),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z336,Z3868,(R Z7487 u77 77),Z336⟩,⟨Z1299,Z5243,Z1299,Z1299⟩,⟨Z2018,(R (R Z6154 u55 55) u119 119),Z2018,Z2018⟩,⟨(R u113 Z2921 113),Z6898,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z531,Z4878,(R Z7607 u19 19),Z531⟩,⟨(R u96 Z1446 96),Z5389,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2202,(R Z6396 u59 59),Z2202,Z2202⟩,⟨(R (R Z3126 u53 53) u57 57),Z7013,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z744,Z4978,(R Z7773 u35 35),Z744⟩,⟨(R u96 Z1607 96),Z5712,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2350 48),(R (R Z6640 u55 55) u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3333,(R Z7142 u35 35),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3397,(R Z7172 u59 59),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z895,Z5013,(R (R Z7812 u55 55) u119 119),Z895⟩,⟨(R u96 Z1651 96),Z5776,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2402 48),Z6708,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z258,Z3665,(R Z7410 u77 77),Z258⟩,⟨Z1133,Z5146,Z1133,Z1133⟩,⟨Z1922,(R Z6024 u59 59),Z1922,Z1922⟩,⟨(R u52 Z2645 52),(R Z6815 u19 19),(R u52 Z2645 52),(R u52 Z2645 52)⟩⟩,⟨⟨Z380,Z4068,Z7530,Z380⟩,⟨(R u74 Z1341 74),Z5275,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u112 Z2070 112),(R Z6287 u59 59),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2976,(R (R (R Z6942 u55 55) u77 77) u119 119),Z2976,Z2976⟩⟩,⟨⟨(R Z564 u67 67),Z4924,Z7690,(R Z564 u67 67)⟩,⟨(R u85 Z1507 85),Z5502,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2248 48),(R Z6498 u35 35),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3163,(R Z7068 u77 77),Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3451,(R Z7318 u59 59),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z934 u81 81),Z5035,(R (R (R Z7849 u55 55) u59 59) u119 119),(R Z934 u81 81)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5816,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2435 112),Z6732,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z283,Z3715,(R (R Z7444 u35 35) u77 77),Z283⟩,⟨(R u32 Z1203 32),Z5193,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1953,(R Z6066 u35 35),Z1953,Z1953⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6853 u35 35),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u74 Z486 74),Z4734,(R Z7559 u59 59),(R u74 Z486 74)⟩,⟨Z1394,Z5328,Z1394,Z1394⟩,⟨Z2133,(R Z6323 u77 77),Z2133,Z2133⟩,⟨Z3026,(R Z6963 u19 19),Z3026,Z3026⟩⟩,⟨⟨Z632,Z4940,Z7715,Z632⟩,⟨(R u96 Z1548 96),Z5578,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2287 112),(R (R Z6554 u55 55) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R Z3233 u55 55) u59 59),Z7088,(R (R Z3233 u55 55) u59 59),(R (R Z3233 u55 55) u59 59)⟩⟩⟩,⟨⟨⟨Z160,Z3530,(R Z7360 u59 59),Z160⟩,⟨Z1029,Z5065,Z1029,Z1029⟩,⟨(R (R Z1814 u67 67) u115 115),Z5870,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2475 112),Z6769,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z306,Z3830,(R Z7465 u77 77),Z306⟩,⟨(R u96 Z1245 96),Z5217,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1974,Z6114,Z1974,Z1974⟩,⟨Z2782,(R Z6883 u59 59),Z2782,Z2782⟩⟩,⟨⟨(R u74 Z509 74),Z4787,(R Z7592 u19 19),(R u74 Z509 74)⟩,⟨Z1413,Z5365,Z1413,Z1413⟩,⟨(R u74 Z2169 74),Z6360,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3068,(R (R Z6997 u55 55) u119 119),Z3068,Z3068⟩⟩,⟨⟨(R u74 Z715 74),Z4960,Z7745,(R u74 Z715 74)⟩,⟨(R u32 Z1579 32),Z5649,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2332,(R (R Z6614 u55 55) u119 119),Z2332,Z2332⟩,⟨Z3318,(R (R Z7124 u55 55) u119 119),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3589,Z7389,(R Z191 u67 67)⟩,⟨(R u85 (R Z1093 u81 81) 85),Z5101,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨(R Z1870 u116 116),Z5974,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2516 113),(R Z6790 u77 77),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3872,(R Z7494 u19 19),(R Z347 u67 67)⟩,⟨(R Z1305 u81 81),Z5258,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R Z2026 u119 119),(R Z6162 u59 59),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u113 Z2930 113),Z6922,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z536 u9 9),Z4900,(R Z7611 u19 19),(R Z536 u9 9)⟩,⟨(R u96 Z1456 96),Z5403,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2223,(R (R Z6414 u19 19) u35 35),Z2223,Z2223⟩,⟨Z3134,(R (R Z7018 u55 55) u119 119),Z3134,Z3134⟩⟩,⟨⟨(R Z771 u77 77),Z4985,(R (R Z7780 u35 35) u59 59),(R Z771 u77 77)⟩,⟨(R u32 Z1628 32),Z5727,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2360 48),(R Z6648 u59 59),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3341,(R (R Z7148 u55 55) u119 119),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3427,(R Z7299 u77 77),(R u1 Z39 1)⟩,⟨(R (R Z908 u17 17) u50 50),Z5017,Z7816,(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1655 96),Z5785,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2407 48),Z6717,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z263,Z3672,(R (R Z7416 u19 19) u77 77),Z263⟩,⟨Z1140,Z5160,Z1140,Z1140⟩,⟨Z1927,Z6038,Z1927,Z1927⟩,⟨(R u113 Z2712 113),Z6832,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z398,Z4124,(R Z7536 u35 35),Z398⟩,⟨(R u74 Z1349 74),Z5287,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2079,(R Z6294 u77 77),Z2079,Z2079⟩,⟨Z2985,Z6948,Z2985,Z2985⟩⟩,⟨⟨(R Z591 u10 10),Z4928,(R Z7697 u35 35),(R Z591 u10 10)⟩,⟨(R u32 Z1520 32),Z5507,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2259 48),(R (R Z6518 u55 55) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3182,(R Z7074 u77 77),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3456,(R Z7327 u19 19),(R u1 Z99 1)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5046,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1750,Z5849,Z1750,Z1750⟩,⟨(R u48 Z2457 48),Z6737,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z292,Z3758,(R (R Z7451 u59 59) u77 77),Z292⟩,⟨(R u32 Z1215 32),Z5197,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1957,Z6084,Z1957,Z1957⟩,⟨Z2764,(R (R Z6859 u55 55) u119 119),Z2764,Z2764⟩⟩,⟨⟨(R u74 Z492 74),Z4745,(R (R Z7563 u55 55) u119 119),(R u74 Z492 74)⟩,⟨Z1400,Z5340,Z1400,Z1400⟩,⟨Z2138,(R (R (R Z6334 u55 55) u77 77) u119 119),Z2138,Z2138⟩,⟨Z3035,(R Z6968 u19 19),Z3035,Z3035⟩⟩,⟨⟨(R Z640 u9 9),Z4944,(R (R Z7727 u55 55) u119 119),(R Z640 u9 9)⟩,⟨(R u96 Z1558 96),Z5586,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2305,Z6566,Z2305,Z2305⟩,⟨(R Z3261 u119 119),(R Z7093 u59 59),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨Z179,Z3536,(R (R (R Z7366 u35 35) u55 55) u119 119),Z179⟩,⟨(R Z1041 u116 116),Z5069,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u52 Z1834 52),(R Z5895 u77 77),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u112 Z2479 112),(R (R Z6775 u55 55) u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z318,Z3848,(R (R Z7472 u59 59) u77 77),Z318⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5225,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1981,Z6128,Z1981,Z1981⟩,⟨Z2786,(R Z6888 u19 19),Z2786,Z2786⟩⟩,⟨⟨Z517,Z4804,(R Z7596 u19 19),Z517⟩,⟨(R u32 Z1425 32),Z5373,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2177 74),Z6374,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3101,(R Z7002 u35 35),Z3101,Z3101⟩⟩,⟨⟨Z735,Z4969,Z7753,Z735⟩,⟨(R u96 Z1599 96),Z5665,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2342,Z6620,Z2342,Z2342⟩,⟨Z3322,(R Z7128 u35 35),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3616,(R (R Z7394 u55 55) u119 119),(R u1 Z199 1)⟩,⟨(R Z1116 u21 21),Z5116,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z1893 u33 33),Z5990,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2554 113),(R Z6797 u35 35),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3876,(R (R Z7499 u19 19) u59 59),(R Z352 u67 67)⟩,⟨Z1311,Z5262,Z1311,Z1311⟩,⟨(R u48 Z2032 48),Z6238,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2937 113),Z6927,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z542,Z4905,(R Z7617 u19 19),Z542⟩,⟨Z1472,Z5413,Z1472,Z1472⟩,⟨Z2228,(R Z6424 u19 19),Z2228,Z2228⟩,⟨Z3145,Z7028,Z3145,Z3145⟩⟩,⟨⟨Z775,Z4994,(R (R (R Z7791 u35 35) u55 55) u119 119),Z775⟩,⟨(R u32 Z1635 32),Z5744,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2364 48),Z6680,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3372,(R (R Z7154 u55 55) u119 119),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3385,(R Z7165 u59 59),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5000,Z7798,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1644 96),Z5750,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z6694 u55 55) u59 59) u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R u65 Z221 65),Z3632,(R (R Z7402 u35 35) u77 77),(R u65 Z221 65)⟩,⟨(R u85 Z1125 85),Z5133,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1901,Z6010,Z1901,Z1901⟩,⟨(R Z2574 u116 116),Z6803,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z359,Z3881,(R (R Z7518 u55 55) u119 119),Z359⟩,⟨(R Z1330 u10 10),Z5267,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2048 48),Z6254,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2959,(R (R Z6933 u19 19) u77 77),Z2959,Z2959⟩⟩,⟨⟨Z551,Z4912,(R (R (R Z7627 u19 19) u55 55) u119 119),Z551⟩,⟨(R Z1488 u21 21),Z5463,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2233,(R Z6438 u19 19),Z2233,Z2233⟩,⟨Z3152,Z7035,Z3152,Z3152⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3437,Z7309,(R u74 (R u65 Z63 65) 74)⟩,⟨Z924,Z5024,(R (R (R Z7828 u55 55) u59 59) u119 119),Z924⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5807,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2428 112),Z6723,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z270,Z3699,(R (R Z7422 u19 19) u77 77),Z270⟩,⟨(R u85 Z1177 85),Z5183,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1937,Z6046,Z1937,Z1937⟩,⟨(R u113 (R u85 Z2726 85) 113),(R (R Z6844 u55 55) u119 119),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨Z405,Z4216,Z7543,Z405⟩,⟨Z1360,Z5305,Z1360,Z1360⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6308 u77 77),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2990,(R (R Z6955 u55 55) u119 119),Z2990,Z2990⟩⟩,⟨⟨(R u74 Z606 74),Z4933,(R (R Z7703 u35 35) u59 59),(R u74 Z606 74)⟩,⟨(R u32 Z1531 32),Z5543,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2274 112),(R Z6528 u59 59),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3192,(R (R Z7080 u59 59) u77 77),Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z149,Z3491,Z7345,Z149⟩,⟨(R Z1010 u19 19),Z5058,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨Z1760,Z5863,Z1760,Z1760⟩,⟨(R u48 Z2466 48),Z6743,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z297,Z3764,(R (R (R (R Z7457 u35 35) u55 55) u77 77) u119 119),Z297⟩,⟨(R u96 Z1232 96),Z5202,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1966,(R Z6094 u59 59),Z1966,Z1966⟩,⟨Z2775,(R (R Z6874 u55 55) u119 119),Z2775,Z2775⟩⟩,⟨⟨(R u74 Z500 74),Z4769,(R Z7580 u19 19),(R u74 Z500 74)⟩,⟨Z1406,Z5349,Z1406,Z1406⟩,⟨(R Z2158 u10 10),(R Z6340 u77 77),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R Z3047 u115 115),Z6985,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z680,Z4949,(R (R (R Z7737 u35 35) u55 55) u119 119),Z680⟩,⟨Z1572,Z5611,Z1572,Z1572⟩,⟨Z2313,(R (R (R Z6586 u35 35) u55 55) u119 119),Z2313,Z2313⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7103 u19 19) u55 55) u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z184,Z3560,(R Z7375 u59 59),Z184⟩,⟨(R u85 Z1078 85),Z5078,(R u85 Z1078 85),(R u85 Z1078 85)⟩,⟨Z1853,Z5951,Z1853,Z1853⟩,⟨(R u112 Z2484 112),(R (R Z6780 u19 19) u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z326,Z3863,(R (R (R (R Z7484 u55 55) u59 59) u77 77) u119 119),Z326⟩,⟨Z1287,Z5239,Z1287,Z1287⟩,⟨Z2010,Z6142,Z2010,Z2010⟩,⟨(R (R Z2888 u116 116) u119 119),Z6894,(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨Z522,Z4849,(R (R Z7602 u19 19) u35 35),Z522⟩,⟨(R u96 Z1440 96),Z5379,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2183,Z6390,Z2183,Z2183⟩,⟨Z3109,Z7009,Z3109,Z3109⟩⟩,⟨⟨Z740,Z4974,(R Z7769 u35 35),Z740⟩,⟨(R u96 Z1604 96),Z5706,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2347 u77 77),Z6636,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3327,(R Z7138 u35 35),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3393,(R (R Z7169 u55 55) u119 119),(R u65 Z28 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5006,Z7809,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1648 96),Z5759,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2389 112),(R Z6702 u59 59),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R u65 Z233 65),Z3641,(R (R (R Z7407 u55 55) u77 77) u119 119),(R u65 Z233 65)⟩,⟨(R u85 Z1129 85),Z5143,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1918,Z6018,Z1918,Z1918⟩,⟨(R u52 (R u51 Z2636 51) 52),(R Z6810 u19 19),(R u52 (R u51 Z2636 51) 52),(R u52 (R u51 Z2636 51) 52)⟩⟩,⟨⟨Z377,Z3886,Z7524,Z377⟩,⟨Z1338,Z5271,Z1338,Z1338⟩,⟨(R u112 Z2064 112),(R (R Z6280 u55 55) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6938 u77 77),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z560 u67 67),Z4921,(R Z7631 u19 19),(R Z560 u67 67)⟩,⟨(R u85 Z1501 85),Z5480,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2238,(R Z6446 u19 19),Z2238,Z2238⟩,⟨Z3156,(R Z7059 u35 35),Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3446,Z7315,(R u65 Z67 65)⟩,⟨(R Z930 u81 81),Z5031,(R (R Z7843 u55 55) u119 119),(R Z930 u81 81)⟩,⟨Z1723,Z5813,Z1723,Z1723⟩,⟨(R u112 Z2432 112),Z6728,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z277,Z3706,(R Z7441 u77 77),Z277⟩,⟨(R u85 Z1188 85),Z5189,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1948,Z6060,Z1948,Z1948⟩,⟨Z2750,(R Z6849 u35 35),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z446 65),Z4620,(R Z7550 u59 59),(R u65 Z446 65)⟩,⟨(R (R Z1385 u19 19) u59 59),Z5317,(R (R Z1385 u19 19) u59 59),(R (R Z1385 u19 19) u59 59)⟩,⟨Z2122,(R Z6318 u77 77),Z2122,Z2122⟩,⟨Z2995,(R Z6960 u19 19),Z2995,Z2995⟩⟩,⟨⟨Z626,Z4937,Z7711,Z626⟩,⟨(R u32 Z1535 32),Z5548,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2281 112),(R Z6536 u35 35),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3207,Z7085,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z156,Z3512,Z7352,Z156⟩,⟨Z1021,Z5062,Z1021,Z1021⟩,⟨Z1796,Z5867,Z1796,Z1796⟩,⟨(R u112 Z2472 112),Z6765,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z302,Z3823,(R Z7461 u77 77),Z302⟩,⟨(R u96 Z1241 96),Z5211,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1971,Z6108,Z1971,Z1971⟩,⟨Z2779,(R (R Z6878 u55 55) u119 119),Z2779,Z2779⟩⟩,⟨⟨(R u74 Z506 74),Z4775,(R Z7585 u19 19),(R u74 Z506 74)⟩,⟨Z1410,Z5358,Z1410,Z1410⟩,⟨Z2164,(R Z6348 u77 77),Z2164,Z2164⟩,⟨Z3052,(R Z6992 u35 35),Z3052,Z3052⟩⟩,⟨⟨Z695,Z4956,Z7741,Z695⟩,⟨(R u32 Z1576 32),Z5621,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2326,(R (R Z6596 u35 35) u59 59),Z2326,Z2326⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7119 u35 35),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3572,(R Z7381 u59 59),(R Z188 u67 67)⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5091,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨(R Z1867 u116 116),Z5966,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2508 113),(R Z6785 u77 77),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z341,Z3869,(R Z7491 u19 19),Z341⟩,⟨(R Z1301 u81 81),Z5247,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2021,(R (R Z6156 u55 55) u119 119),Z2021,Z2021⟩,⟨(R u113 Z2924 113),(R Z6899 u59 59),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z532,Z4895,(R (R (R Z7608 u19 19) u55 55) u119 119),Z532⟩,⟨(R u96 Z1450 96),Z5390,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2214 u35 35) u59 59),Z6400,(R (R Z2214 u35 35) u59 59),(R (R Z2214 u35 35) u59 59)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7014 u59 59),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z748,Z4979,(R (R Z7774 u35 35) u59 59),Z748⟩,⟨(R u96 Z1608 96),Z5715,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2351 48),Z6643,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3335,(R (R Z7143 u35 35) u59 59),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3399,(R Z7293 u77 77),Z35⟩,⟨(R (R Z905 u17 17) u50 50),Z5014,(R (R (R Z7813 u55 55) u59 59) u119 119),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z5781,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2403 48),Z6713,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z260,Z3666,(R (R Z7412 u19 19) u77 77),Z260⟩,⟨Z1134,Z5147,Z1134,Z1134⟩,⟨Z1923,Z6028,Z1923,Z1923⟩,⟨(R u52 Z2646 52),(R (R Z6816 u19 19) u59 59),(R u52 Z2646 52),(R u52 Z2646 52)⟩⟩,⟨⟨Z386,Z4076,(R Z7531 u35 35),Z386⟩,⟨Z1342,Z5280,Z1342,Z1342⟩,⟨(R u112 Z2071 112),(R Z6288 u59 59),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2978,(R Z6943 u77 77),Z2978,Z2978⟩⟩,⟨⟨Z565,Z4925,Z7692,Z565⟩,⟨(R u85 Z1510 85),Z5504,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2249 48),Z6502,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3179,(R (R Z7069 u19 19) u77 77),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3452,Z7319,(R u65 Z71 65)⟩,⟨Z967,Z5036,(R (R (R Z7851 u55 55) u59 59) u119 119),Z967⟩,⟨(R (R Z1736 u33 33) u50 50),Z5834,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2436 112),(R Z6733 u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z287,Z3716,(R Z7445 u77 77),Z287⟩,⟨(R u32 Z1209 32),Z5194,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1954,Z6070,Z1954,Z1954⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6854 u35 35) u59 59),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u74 Z488 74),Z4739,Z7560,(R u74 Z488 74)⟩,⟨Z1395,Z5330,Z1395,Z1395⟩,⟨Z2134,(R Z6324 u77 77),Z2134,Z2134⟩,⟨Z3029,(R Z6964 u19 19),Z3029,Z3029⟩⟩,⟨⟨Z633,Z4941,(R Z7716 u59 59),Z633⟩,⟨(R u96 Z1549 96),Z5579,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2292,(R (R Z6556 u55 55) u119 119),Z2292,Z2292⟩,⟨(R Z3234 u59 59),Z7090,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨Z162,Z3531,(R Z7362 u35 35),Z162⟩,⟨Z1036,Z5066,Z1036,Z1036⟩,⟨(R (R Z1815 u67 67) u115 115),Z5871,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2476 112),(R Z6770 u35 35),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z308,Z3831,(R (R Z7466 u59 59) u77 77),Z308⟩,⟨Z1254,Z5221,Z1254,Z1254⟩,⟨Z1975,(R Z6118 u19 19),Z1975,Z1975⟩,⟨Z2783,Z6885,Z2783,Z2783⟩⟩,⟨⟨(R u74 Z510 74),Z4789,(R (R (R Z7593 u19 19) u55 55) u119 119),(R u74 Z510 74)⟩,⟨(R u32 Z1414 32),Z5368,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2170,Z6362,Z2170,Z2170⟩,⟨(R Z3075 u59 59),(R Z6999 u59 59),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨(R u74 Z716 74),Z4966,(R Z7746 u59 59),(R u74 Z716 74)⟩,⟨(R u32 Z1580 32),Z5652,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2333,(R (R Z6615 u55 55) u119 119),Z2333,Z2333⟩,⟨Z3319,Z7125,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3613,(R Z7390 u59 59),(R Z192 u67 67)⟩,⟨(R u85 (R Z1094 u81 81) 85),Z5104,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨Z1871,(R Z5977 u19 19),Z1871,Z1871⟩,⟨(R u113 Z2518 113),(R Z6793 u19 19),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z348 u67 67),Z3873,(R Z7496 u19 19),(R Z348 u67 67)⟩,⟨(R Z1306 u81 81),Z5259,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R Z2027 u119 119),(R Z6164 u59 59),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u113 Z2933 113),(R Z6923 u35 35),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z538 u9 9),Z4902,(R Z7613 u19 19),(R Z538 u9 9)⟩,⟨(R u96 Z1457 96),Z5405,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2224,(R Z6418 u19 19),Z2224,Z2224⟩,⟨Z3138,Z7019,Z3138,Z3138⟩⟩,⟨⟨(R Z772 u77 77),Z4991,(R Z7781 u35 35),(R Z772 u77 77)⟩,⟨(R u32 Z1629 32),Z5733,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),Z6650,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3351,Z7149,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3432,(R (R (R Z7303 u55 55) u77 77) u119 119),(R u1 Z41 1)⟩,⟨Z920,Z5018,(R Z7817 u59 59),Z920⟩,⟨(R u96 Z1656 96),Z5786,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2408 48),(R Z6718 u19 19),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z265,Z3675,(R (R Z7418 u19 19) u77 77),Z265⟩,⟨Z1147,Z5164,Z1147,Z1147⟩,⟨Z1929,Z6040,Z1929,Z1929⟩,⟨(R u113 Z2713 113),(R (R Z6835 u55 55) u119 119),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z400,Z4148,(R (R Z7537 u35 35) u59 59),Z400⟩,⟨(R u74 Z1350 74),Z5293,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2083,(R Z6296 u77 77),Z2083,Z2083⟩,⟨Z2986,Z6949,Z2986,Z2986⟩⟩,⟨⟨(R u74 Z593 74),Z4929,(R Z7698 u35 35),(R u74 Z593 74)⟩,⟨(R u32 Z1521 32),Z5508,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2260 48),(R (R Z6520 u55 55) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3184,(R Z7075 u77 77),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z141,Z3462,(R (R (R Z7328 u19 19) u55 55) u119 119),Z141⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5053,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1751,Z5852,Z1751,Z1751⟩,⟨(R u48 Z2461 48),Z6738,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z293,Z3759,(R Z7452 u77 77),Z293⟩,⟨(R u32 Z1218 32),Z5198,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1958,(R (R Z6086 u55 55) u119 119),Z1958,Z1958⟩,⟨Z2768,Z6860,Z2768,Z2768⟩⟩,⟨⟨(R u74 Z495 74),Z4751,(R Z7564 u59 59),(R u74 Z495 74)⟩,⟨Z1401,Z5342,Z1401,Z1401⟩,⟨Z2139,(R (R (R Z6336 u55 55) u77 77) u119 119),Z2139,Z2139⟩,⟨Z3037,(R (R Z6969 u19 19) u59 59),Z3037,Z3037⟩⟩,⟨⟨(R Z643 u9 9),Z4945,(R (R (R Z7728 u55 55) u59 59) u119 119),(R Z643 u9 9)⟩,⟨(R u96 Z1559 96),Z5588,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2308,Z6568,Z2308,Z2308⟩,⟨(R Z3262 u119 119),(R Z7097 u19 19),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨Z180,Z3553,(R Z7367 u35 35),Z180⟩,⟨(R u85 Z1070 85),Z5070,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1845,Z5923,Z1845,Z1845⟩,⟨(R u112 Z2480 112),Z6776,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z320,Z3854,(R (R (R Z7479 u55 55) u77 77) u119 119),Z320⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5230,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1992,Z6130,Z1992,Z1992⟩,⟨(R u52 Z2852 52),Z6890,(R u52 Z2852 52),(R u52 Z2852 52)⟩⟩,⟨⟨Z518,Z4821,(R (R Z7597 u19 19) u35 35),Z518⟩,⟨(R u32 Z1426 32),Z5374,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2178 74),Z6382,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z3103 u116 116),(R Z7004 u35 35),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z736,Z4970,(R (R Z7759 u55 55) u119 119),Z736⟩,⟨(R u96 Z1600 96),Z5669,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2343 u77 77),(R Z6624 u59 59),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3323,Z7129,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3617,(R Z7395 u59 59),(R u1 Z201 1)⟩,⟨(R Z1119 u21 21),Z5122,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z5994 u35 35),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2555 113),Z6798,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z353,Z3877,Z7512,Z353⟩,⟨Z1312,Z5263,Z1312,Z1312⟩,⟨(R u48 Z2035 48),(R Z6242 u19 19),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2939 113),(R (R Z6928 u55 55) u119 119),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z544,Z4907,(R (R (R Z7623 u19 19) u55 55) u119 119),Z544⟩,⟨Z1476,Z5414,Z1476,Z1476⟩,⟨Z2229,(R Z6430 u19 19),Z2229,Z2229⟩,⟨Z3146,(R (R Z7031 u55 55) u119 119),Z3146,Z3146⟩⟩,⟨⟨Z777,Z4995,(R (R (R (R Z7792 u35 35) u55 55) u59 59) u119 119),Z777⟩,⟨(R u32 Z1636 32),Z5745,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2375 112),(R Z6684 u59 59),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3375,Z7155,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3386,Z7166,(R u65 Z20 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5001,(R (R Z7799 u55 55) u119 119),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1645 96),Z5751,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2386 112),(R (R (R Z6696 u55 55) u59 59) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),Z3635,(R Z7403 u77 77),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u85 Z1126 85),Z5138,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1906,Z6012,Z1906,Z1906⟩,⟨(R u52 (R u51 Z2633 51) 52),(R Z6804 u59 59),(R u52 (R u51 Z2633 51) 52),(R u52 (R u51 Z2633 51) 52)⟩⟩,⟨⟨Z360,Z3882,(R Z7520 u59 59),Z360⟩,⟨(R Z1333 u10 10),Z5268,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2050 48),Z6266,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2962,(R Z6935 u77 77),Z2962,Z2962⟩⟩,⟨⟨Z554,Z4913,(R (R (R (R Z7628 u19 19) u55 55) u59 59) u119 119),Z554⟩,⟨Z1489,Z5464,Z1489,Z1489⟩,⟨Z2235,(R Z6440 u19 19),Z2235,Z2235⟩,⟨Z3153,(R Z7036 u59 59),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3439,Z7310,(R u65 Z64 65)⟩,⟨Z926,Z5028,(R (R Z7829 u55 55) u119 119),Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5809,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2429 112),Z6724,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z272,Z3701,(R (R Z7435 u35 35) u77 77),Z272⟩,⟨Z1180,Z5184,Z1180,Z1180⟩,⟨Z1943,Z6048,Z1943,Z1943⟩,⟨Z2734,Z6845,Z2734,Z2734⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4236,(R Z7544 u59 59),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1363,Z5306,Z1363,Z1363⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6310 u77 77),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2991,Z6956,Z2991,Z2991⟩⟩,⟨⟨Z616,Z4934,Z7705,Z616⟩,⟨(R u32 Z1532 32),Z5544,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2275 112),Z6530,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3193,(R Z7081 u77 77),Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z152,Z3493,Z7346,Z152⟩,⟨Z1016,Z5059,Z1016,Z1016⟩,⟨Z1761,Z5864,Z1761,Z1761⟩,⟨(R u48 Z2467 48),(R (R Z6744 u55 55) u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z298,Z3810,(R (R Z7458 u35 35) u77 77),Z298⟩,⟨(R u96 Z1235 96),Z5203,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1968,Z6098,Z1968,Z1968⟩,⟨Z2776,Z6875,Z2776,Z2776⟩⟩,⟨⟨(R u74 Z501 74),Z4771,(R Z7581 u19 19),(R u74 Z501 74)⟩,⟨Z1407,Z5353,Z1407,Z1407⟩,⟨(R Z2159 u10 10),(R (R Z6342 u59 59) u77 77),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3049 u115 115),Z6987,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z692 u10 10),Z4950,(R Z7738 u35 35),(R Z692 u10 10)⟩,⟨(R u32 Z1573 32),Z5613,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2314,(R (R (R Z6587 u35 35) u55 55) u119 119),Z2314,Z2314⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7104 u19 19),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z185,Z3561,Z7376,Z185⟩,⟨(R u85 Z1082 85),Z5080,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1859,Z5954,Z1859,Z1859⟩,⟨(R u112 Z2485 112),(R Z6782 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z329,Z3864,(R (R (R Z7485 u55 55) u77 77) u119 119),Z329⟩,⟨Z1292,Z5241,Z1292,Z1292⟩,⟨Z2014,Z6144,Z2014,Z2014⟩,⟨(R (R Z2891 u116 116) u119 119),Z6896,(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨Z529,Z4854,(R (R (R Z7603 u19 19) u35 35) u59 59),Z529⟩,⟨(R u96 Z1444 96),Z5380,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2189,Z6392,Z2189,Z2189⟩,⟨Z3115,Z7011,Z3115,Z3115⟩⟩,⟨⟨Z741,Z4976,(R Z7771 u35 35),Z741⟩,⟨(R u96 Z1605 96),Z5707,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2348,(R (R Z6638 u55 55) u119 119),Z2348,Z2348⟩,⟨Z3328,(R Z7140 u35 35),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3394,(R Z7170 u59 59),(R u65 Z30 65)⟩,⟨Z883,Z5007,(R Z7810 u59 59),Z883⟩,⟨(R u96 Z1649 96),Z5760,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2390 112),(R Z6704 u59 59),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z3661,(R Z7408 u77 77),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u85 Z1130 85),Z5144,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1919,Z6020,Z1919,Z1919⟩,⟨(R u52 (R u51 Z2637 51) 52),(R Z6813 u19 19),(R u52 (R u51 Z2637 51) 52),(R u52 (R u51 Z2637 51) 52)⟩⟩,⟨⟨Z378,Z4056,(R (R Z7527 u55 55) u119 119),Z378⟩,⟨(R u74 Z1339 74),Z5272,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u112 Z2065 112),Z6282,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6939 u77 77),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z562 u67 67),Z4922,(R (R Z7632 u19 19) u59 59),(R Z562 u67 67)⟩,⟨(R u85 Z1503 85),Z5499,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2242,Z6494,Z2242,Z2242⟩,⟨Z3157,(R (R Z7064 u55 55) u119 119),Z3157,Z3157⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3447,(R (R Z7316 u55 55) u119 119),(R u65 Z68 65)⟩,⟨(R Z932 u81 81),Z5033,(R (R (R Z7844 u55 55) u59 59) u119 119),(R Z932 u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5814,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2433 112),(R Z6729 u59 59),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z281,Z3708,(R (R Z7442 u59 59) u77 77),Z281⟩,⟨Z1191,Z5191,Z1191,Z1191⟩,⟨Z1950,Z6062,Z1950,Z1950⟩,⟨Z2754,(R Z6851 u35 35),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z447 65),Z4720,Z7551,(R u65 Z447 65)⟩,⟨Z1388,Z5319,Z1388,Z1388⟩,⟨Z2130,(R Z6320 u77 77),Z2130,Z2130⟩,⟨Z2997,(R Z6961 u19 19),Z2997,Z2997⟩⟩,⟨⟨Z627,Z4938,Z7713,Z627⟩,⟨(R u96 Z1546 96),Z5558,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2285 112),Z6538,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3208,(R Z7086 u35 35),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z158,Z3527,(R Z7353 u35 35),Z158⟩,⟨Z1023,Z5063,Z1023,Z1023⟩,⟨(R Z1812 u115 115),Z5868,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2473 112),(R Z6766 u19 19),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z303,Z3826,(R Z7463 u77 77),Z303⟩,⟨(R u96 Z1242 96),Z5212,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1972,(R Z6110 u77 77),Z1972,Z1972⟩,⟨Z2780,(R (R (R Z6879 u55 55) u59 59) u119 119),Z2780,Z2780⟩⟩,⟨⟨(R u74 Z507 74),Z4778,(R (R Z7586 u19 19) u59 59),(R u74 Z507 74)⟩,⟨Z1411,Z5360,Z1411,Z1411⟩,⟨(R u74 Z2166 74),(R Z6350 u19 19),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u52 Z3066 52),Z6993,(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩,⟨⟨(R Z697 u10 10),Z4957,Z7743,(R Z697 u10 10)⟩,⟨(R u32 Z1577 32),Z5624,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2327,Z6602,Z2327,Z2327⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7120,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3578,Z7382,(R Z189 u67 67)⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5097,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R Z1868 u116 116),(R Z5970 u77 77),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2509 113),(R Z6788 u77 77),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z342,Z3870,(R (R Z7492 u19 19) u35 35),Z342⟩,⟨(R Z1302 u81 81),Z5248,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R Z2024 u119 119),Z6158,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u113 Z2927 113),Z6918,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z533 u9 9),Z4896,(R Z7609 u19 19),(R Z533 u9 9)⟩,⟨(R u96 Z1451 96),Z5394,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2217,(R Z6406 u19 19),Z2217,Z2217⟩,⟨Z3132,Z7015,Z3132,Z3132⟩⟩,⟨⟨Z749,Z4981,(R Z7775 u35 35),Z749⟩,⟨Z1624,Z5716,Z1624,Z1624⟩,⟨(R u48 Z2352 48),Z6644,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3337,Z7145,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3424,(R (R Z7294 u19 19) u77 77),(R u1 Z36 1)⟩,⟨(R (R Z906 u17 17) u50 50),Z5015,(R (R Z7814 u55 55) u119 119),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1653 96),Z5782,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2404 48),Z6715,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z261,Z3668,(R (R Z7413 u19 19) u77 77),Z261⟩,⟨Z1138,Z5152,Z1138,Z1138⟩,⟨Z1924,Z6030,Z1924,Z1924⟩,⟨(R u52 Z2647 52),Z6829,(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨Z391,Z4084,(R Z7534 u35 35),Z391⟩,⟨(R u74 Z1343 74),Z5281,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2073 112),Z6290,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2982,(R (R Z6944 u59 59) u77 77),Z2982,Z2982⟩⟩,⟨⟨(R Z588 u10 10),Z4926,(R (R Z7693 u55 55) u119 119),(R Z588 u10 10)⟩,⟨(R Z1515 u77 77),Z5505,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u48 Z2254 48),Z6506,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3180,(R Z7071 u77 77),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3454,(R Z7322 u19 19),(R u1 Z89 1)⟩,⟨(R (R Z984 u81 81) u115 115),Z5042,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5837,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2437 112),Z6734,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z288,Z3733,(R Z7446 u77 77),Z288⟩,⟨(R u32 Z1210 32),Z5195,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1955,Z6074,Z1955,Z1955⟩,⟨(R (R Z2759 u50 50) u53 53),Z6856,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u74 Z489 74),Z4741,(R (R Z7561 u55 55) u119 119),(R u74 Z489 74)⟩,⟨Z1397,Z5332,Z1397,Z1397⟩,⟨Z2135,(R Z6330 u77 77),Z2135,Z2135⟩,⟨Z3031,(R Z6966 u19 19),Z3031,Z3031⟩⟩,⟨⟨Z634,Z4942,Z7717,Z634⟩,⟨(R u96 Z1556 96),Z5580,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2295,Z6560,Z2295,Z2295⟩,⟨(R Z3235 u55 55),(R (R Z7091 u55 55) u119 119),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨Z164,Z3533,(R Z7363 u35 35),Z164⟩,⟨(R Z1037 u116 116),Z5067,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5872,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2477 112),Z6772,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z309,Z3842,(R (R (R Z7470 u55 55) u77 77) u119 119),Z309⟩,⟨Z1255,Z5222,Z1255,Z1255⟩,⟨Z1976,(R Z6120 u19 19),Z1976,Z1976⟩,⟨Z2784,(R Z6886 u77 77),Z2784,Z2784⟩⟩,⟨⟨(R u74 Z511 74),Z4798,(R Z7594 u19 19),(R u74 Z511 74)⟩,⟨(R u32 Z1419 32),Z5371,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2171 74),(R Z6366 u35 35),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3081,Z7000,Z3081,Z3081⟩⟩,⟨⟨(R Z721 u77 77),Z4967,Z7747,(R Z721 u77 77)⟩,⟨(R u32 Z1581 32),Z5653,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2335,(R (R Z6616 u55 55) u119 119),Z2335,Z2335⟩,⟨Z3320,(R Z7126 u59 59),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z194,Z3614,(R (R Z7392 u55 55) u119 119),Z194⟩,⟨Z1095,Z5105,Z1095,Z1095⟩,⟨Z1880,(R Z5978 u19 19),Z1880,Z1880⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z6795,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨(R Z349 u67 67),Z3874,(R (R (R Z7497 u19 19) u55 55) u119 119),(R Z349 u67 67)⟩,⟨Z1307,Z5260,Z1307,Z1307⟩,⟨(R Z2028 u119 119),Z6166,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u113 Z2934 113),Z6924,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z539,Z4903,(R (R (R Z7614 u19 19) u55 55) u119 119),Z539⟩,⟨(R u96 Z1458 96),Z5410,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2226,(R Z6420 u19 19),Z2226,Z2226⟩,⟨Z3140,Z7021,Z3140,Z3140⟩⟩,⟨⟨(R Z773 u77 77),Z4992,(R (R (R Z7787 u35 35) u55 55) u119 119),(R Z773 u77 77)⟩,⟨(R u32 Z1632 32),Z5738,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2362 48),Z6652,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3352,(R Z7150 u59 59),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3433,(R Z7304 u77 77),(R u1 Z42 1)⟩,⟨Z921,Z5019,(R (R Z7823 u55 55) u119 119),Z921⟩,⟨(R u96 Z1657 96),Z5787,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2409 48),Z6720,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z267,Z3677,(R (R (R (R Z7419 u19 19) u55 55) u77 77) u119 119),Z267⟩,⟨Z1148,Z5167,Z1148,Z1148⟩,⟨Z1930,(R Z6042 u77 77),Z1930,Z1930⟩,⟨(R u113 (R u85 Z2714 85) 113),(R Z6837 u59 59),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨Z401,Z4172,Z7539,Z401⟩,⟨(R u74 Z1352 74),Z5298,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2084,(R (R Z6298 u19 19) u77 77),Z2084,Z2084⟩,⟨Z2987,(R Z6950 u35 35),Z2987,Z2987⟩⟩,⟨⟨(R u74 Z594 74),Z4930,(R Z7700 u35 35),(R u74 Z594 74)⟩,⟨(R u32 Z1522 32),Z5511,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2261 48),Z6522,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3189,(R Z7077 u77 77),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z146,Z3465,(R Z7329 u19 19),Z146⟩,⟨Z989,Z5055,Z989,Z989⟩,⟨Z1752,Z5855,Z1752,Z1752⟩,⟨(R u48 Z2462 48),(R Z6739 u35 35),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z294,Z3760,(R (R Z7453 u35 35) u77 77),Z294⟩,⟨(R u32 Z1219 32),Z5199,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1959,(R (R Z6088 u55 55) u119 119),Z1959,Z1959⟩,⟨Z2769,(R Z6861 u59 59),Z2769,Z2769⟩⟩,⟨⟨(R u74 Z497 74),Z4757,(R Z7566 u59 59),(R u74 Z497 74)⟩,⟨Z1402,Z5344,Z1402,Z1402⟩,⟨Z2141,(R Z6337 u77 77),Z2141,Z2141⟩,⟨Z3041,Z6982,Z3041,Z3041⟩⟩,⟨⟨(R Z644 u9 9),Z4946,(R (R Z7729 u55 55) u119 119),(R Z644 u9 9)⟩,⟨(R u96 Z1560 96),Z5592,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2310,(R Z6574 u35 35),Z2310,Z2310⟩,⟨Z3264,(R Z7099 u19 19),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z181,Z3555,(R (R Z7368 u35 35) u59 59),Z181⟩,⟨(R u85 Z1071 85),Z5071,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1846,Z5926,Z1846,Z1846⟩,⟨(R u112 Z2481 112),(R Z6777 u59 59),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z321,Z3859,(R Z7480 u77 77),Z321⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5235,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2002 u35 35) u55 55),Z6132,(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨(R u52 Z2853 52),Z6891,(R u52 Z2853 52),(R u52 Z2853 52)⟩⟩,⟨⟨Z519,Z4828,(R (R Z7598 u19 19) u35 35),Z519⟩,⟨(R u32 Z1430 32),Z5375,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2180 74),(R (R Z6386 u55 55) u119 119),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z3104 u116 116),(R (R (R Z7005 u35 35) u55 55) u119 119),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z737,Z4971,(R (R Z7763 u55 55) u119 119),Z737⟩,⟨(R u96 Z1601 96),Z5675,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2344 u77 77),Z6626,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3324,Z7130,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3618,Z7396,(R u1 Z205 1)⟩,⟨Z1121,Z5127,Z1121,Z1121⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z5996 u35 35),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2556 113),Z6799,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z354,Z3878,Z7514,Z354⟩,⟨Z1314,Z5264,Z1314,Z1314⟩,⟨(R u48 Z2039 48),(R Z6244 u19 19),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2942,(R Z6930 u59 59),Z2942,Z2942⟩⟩,⟨⟨Z545,Z4909,(R Z7624 u19 19),Z545⟩,⟨Z1478,Z5415,Z1478,Z1478⟩,⟨Z2230,(R Z6432 u19 19),Z2230,Z2230⟩,⟨Z3147,(R (R (R Z7032 u55 55) u59 59) u119 119),Z3147,Z3147⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4996,(R (R (R Z7793 u35 35) u55 55) u119 119),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1638 32),Z5746,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2376 112),Z6688,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3378,Z7157,Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40774 ok40774)
