import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s38741 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162383) (lf 90170020102166) (lf 57349)) (node (lf 125906229469349) (lf 8043537104443686584344) (lf 1126007667170328644) (lf 125906229469349)) (node (lf 2105533) (lf 9371864823832450269238) (lf 2105533) (lf 2105533)) (node (lf 14832853149) (lf 97867340300338) (lf 14832853149) (lf 14832853149))) (node (node (lf 24740957888523) (lf 3440961) (lf 134153707094086) (lf 24740957888523)) (node (lf 11879702671) (lf 9371873814539030609944) (lf 11879702671) (lf 11879702671)) (node (lf 120410416455883) (lf 9372026973210245202010) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443613413) (lf 7453115184498247565320) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013756563) (lf 3309941) (lf 1125982378402955286) (lf 12013756563)) (node (lf 31339772796951) (lf 8855419025868775440412) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027448521) (lf 1157562552583929868) (lf 14027448521) (lf 14027448521)) (node (lf 1974385) (lf 1062924286769856520) (lf 1974385) (lf 1974385))) (node (node (lf 120407194820755) (lf 9297870661063897497616) (lf 1125990074984284196) (lf 120407194820755)) (node (lf 16845856947) (lf 7379508369780556333096) (lf 16845856947) (lf 16845856947)) (node (lf 1777753) (lf 1157516374034399258) (lf 1777753) (lf 1777753)) (node (lf 138005018534075) (lf 6051207674188580175886) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 11074084997) (lf 3473689) (lf 111061009776666) (lf 11074084997)) (node (lf 12215238823) (lf 7600842268271616311320) (lf 1126008766681956422) (lf 12215238823)) (node (lf 11953868503918762827780) (lf 8043708259921224646714) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 8523603999) (lf 141300398473284) (lf 8523603999) (lf 8523603999))) (node (node (lf 774704907479523460) (lf 3490121) (lf 15838658668) (lf 774704907479523460)) (node (lf 11879702701) (lf 7822131141761518780444) (lf 11879702701) (lf 11879702701)) (node (lf 100344827939109294114897932) (lf 725157614459142152) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16711753897) (lf 107761266884616) (lf 16711753897) (lf 16711753897))) (node (node (lf 10256777044239291973655) (lf 3342715) (lf 882790196742488090) (lf 10256777044239291973655)) (node (lf 105015642841255) (lf 8043555122140730982430) (lf 105015642841255) (lf 105015642841255)) (node (lf 133605361377491) (lf 88520216395790) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867061) (lf 107761535320076) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 103914386186381) (lf 8043681215233716191248) (lf 9224263840848648126502) (lf 103914386186381)) (node (lf 12685107373) (lf 9371765739143089799212) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 1125988427864424474) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672121417788) (lf 7748371179367729233934) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13745036271623) (lf 3408159) (lf 137449960325156) (lf 13745036271623)) (node (lf 12416524425) (lf 7527091320773662916632) (lf 1126015363751788626) (lf 12416524425)) (node (lf 8412670172895966150788) (lf 9298086866831360507980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1056861) (lf 111059332415562) (lf 1056861) (lf 1056861))) (node (node (lf 43433863667727) (lf 3195219) (lf 7231871356900223533078) (lf 43433863667727)) (node (lf 100617462112403) (lf 7379481341585722294300) (lf 100617462112403) (lf 100617462112403)) (node (lf 8707854109071898083468) (lf 1098966828892192776) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722466349) (lf 9224047651573859532808) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 31337759301641) (lf 900827138058944536) (lf 8707610890496253411364) (lf 31337759301641)) (node (lf 8120639529) (lf 9297978755151535980574) (lf 8120639529) (lf 8120639529)) (node (lf 12544308438262711230532) (lf 17248337958) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9150688575524852891828) (lf 7231871351402665394188) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 86441664369572614550798358) (lf 7379400274593406222360) (lf 1125991174495977510) (lf 86441664369572614550798358)) (node (lf 8523341879) (lf 8855355985369596788782) (lf 8523341879) (lf 8523341879)) (node (lf 138003542139083) (lf 1157559255659610148) (lf 138003542139083) (lf 138003542139083)) (node (lf 140754602934462) (lf 7748434229762512535566) (lf 140754602934462) (lf 140754602934462)))) (node (node (node (lf 110512261177481) (lf 3506477) (lf 11946278962) (lf 110512261177481)) (node (lf 90673421238059478307602444) (lf 7600959361861928157208) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13490512069) (lf 9298239990318203011150) (lf 13490512069) (lf 13490512069)) (node (lf 2105561) (lf 1126029660020228204) (lf 2105561) (lf 2105561))) (node (node (lf 44531361898505) (lf 3473761) (lf 882787998256103446) (lf 44531361898505)) (node (lf 64324987412517) (lf 7822257242551085383708) (lf 64324987412517) (lf 64324987412517)) (node (lf 122609439694991) (lf 1157516373094875148) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104127590605) (lf 9224119709167897591816) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 50031738724379) (lf 7379382255796850196496) (lf 7748524313849688014884) (lf 50031738724379)) (node (lf 67623924949019) (lf 8043699237328807100446) (lf 67623924949019) (lf 67623924949019)) (node (lf 65426781003847) (lf 1319030) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114361) (lf 1062926485793112076) (lf 16712114361) (lf 16712114361))) (node (node (lf 270361) (lf 7895918115857467949080) (lf 9224317890641246437426) (lf 270361)) (node (lf 516145) (lf 9371864822732938641460) (lf 516145) (lf 516145)) (node (lf 9224362949183415074970) (lf 1062940782329954342) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260675) (lf 9224263827654508593166) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204357) (lf 3408145) (lf 108861718052886) (lf 1204357)) (node (lf 1026919682631073957) (lf 9371702677753190219800) (lf 7748542346939895201862) (lf 1026919682631073957)) (node (lf 1450145) (lf 8043735279319965663286) (lf 1450145) (lf 1450145)) (node (lf 16980353229) (lf 97867340365874) (lf 16980353229) (lf 16980353229))) (node (node (lf 42334217805837) (lf 3547567) (lf 129755928952906) (lf 42334217805837)) (node (lf 12819226767) (lf 9371909843336049639448) (lf 12819226767) (lf 12819226767)) (node (lf 981897982156300482) (lf 9372063014101892137072) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16443547813) (lf 6124958618387998687240) (lf 16443547813) (lf 16443547813))) (node (node (lf 1237015) (lf 3424633) (lf 738675008666370074) (lf 1237015)) (node (lf 65425170161715) (lf 9372026939125384740892) (lf 65425170161715) (lf 65425170161715)) (node (lf 14027432081) (lf 725164211931660302) (lf 14027432081) (lf 14027432081)) (node (lf 16175177937) (lf 9224470989938833129480) (lf 16175177937) (lf 16175177937))) (node (node (lf 981886983952629915) (lf 9150368766067990708240) (lf 8707664934791293583398) (lf 981886983952629915)) (node (lf 1548349) (lf 7822320299542938452008) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 891801247240732698) (lf 8120901717) (lf 8120901717)) (node (lf 9372081034555501002938) (lf 7305586271203111387150) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 13221798021) (lf 3195163) (lf 134150754304026) (lf 13221798021)) (node (lf 10920724719606218145800) (lf 9150368770466037219352) (lf 945866979804856394) (lf 10920724719606218145800)) (node (lf 117111747322053) (lf 9371909862027747311674) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070879) (lf 945864784204152902) (lf 14967070879) (lf 14967070879))) (node (node (lf 918828892453707908) (lf 3244363) (lf 16375529588) (lf 918828892453707908)) (node (lf 11879686313) (lf 9150296715071022415900) (lf 11879686313) (lf 11879686313)) (node (lf 121509793849541) (lf 738678858701897736) (lf 121509793849541) (lf 121509793849541)) (node (lf 136354744303784) (lf 129751499767816) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 118207768879251) (lf 3441021) (lf 891797396534116378) (lf 118207768879251)) (node (lf 855785096552530086) (lf 8855220868584682405918) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 8929206034056162730178) (lf 88520216461326) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1675407238955171892) (lf 9396142092) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 990895282853224602) (lf 9371864802941729341456) (lf 9224281855247157641254) (lf 990895282853224602)) (node (lf 12685058205) (lf 8043699245025388494892) (lf 12685058205) (lf 12685058205)) (node (lf 51133398278171) (lf 1157522971775352868) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445872513900345131196) (lf 738668412133474318) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 22541666230281) (lf 3227941) (lf 111061815083046) (lf 22541666230281)) (node (lf 15772115117) (lf 8043600154838469885976) (lf 134148338385006) (lf 15772115117)) (node (lf 12027664488512367419398) (lf 9298113888429124780108) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1056849) (lf 1157554860700041298) (lf 1056849) (lf 1056849))) (node (node (lf 81605370723245044522893318) (lf 3342675) (lf 9002758787979561713686) (lf 81605370723245044522893318)) (node (lf 133603213631667) (lf 7822230220953321111580) (lf 133603213631667) (lf 133603213631667)) (node (lf 61028197556295) (lf 1125988426656464904) (lf 61028197556295) (lf 61028197556295)) (node (lf 1639371844329504812) (lf 7453223270889304653832) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 119307280507017) (lf 981891931620196380) (lf 7231925407792333471780) (lf 119307280507017)) (node (lf 12416639129) (lf 7600896314765679738910) (lf 12416639129) (lf 12416639129)) (node (lf 134704470319301) (lf 17248583748) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827109511255) (lf 747674511876603916) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 122606218076311) (lf 8043483061248158040088) (lf 882803391418892338) (lf 122606218076311)) (node (lf 12819325103) (lf 9298086850338686091310) (lf 12819325103) (lf 12819325103)) (node (lf 138003676356819) (lf 1157562554194542628) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056889) (lf 9224173755661961019406) (lf 1056889) (lf 1056889)))) (node (node (node (lf 900812294115631236) (lf 3277107) (lf 108864805060676) (lf 900812294115631236)) (node (lf 11611185293) (lf 8855337958876459368472) (lf 11611185293) (lf 11611185293)) (node (lf 119310502125705) (lf 9150566961834990714964) (lf 119310502125705) (lf 119310502125705)) (node (lf 9445732885817342951584) (lf 17247944814) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 82209907429036952849072136) (lf 3178861) (lf 891795197510860822) (lf 82209907429036952849072136)) (node (lf 134702591025331) (lf 9297996768450533867548) (lf 134702591025331) (lf 134702591025331)) (node (lf 936862535504150670) (lf 891801246301208588) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9298240007368016167116) (lf 7453367386077380771848) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 50031738707979) (lf 6862891436130552741904) (lf 9224263839749136498724) (lf 50031738707979)) (node (lf 103916399648923) (lf 8043708244528061857822) (lf 103916399648923) (lf 103916399648923)) (node (lf 103367511432038939215151174) (lf 747686058896179222) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69827377979451) (lf 90169483231246) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319065) (lf 9297870665461944008728) (lf 97864454619186) (lf 1319065)) (node (lf 466993) (lf 9298113875234985246772) (lf 466993) (lf 466993)) (node (lf 6241869901) (lf 1098969579348983846) (lf 6241869901) (lf 6241869901)) (node (lf 3326211) (lf 909805197973864462) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1089541) (lf 3522833) (lf 10067230742) (lf 1089541)) (node (lf 1368103) (lf 7600833261072361553944) (lf 9224281872839343685702) (lf 1368103)) (node (lf 1614019) (lf 9298140897932261146678) (lf 1614019) (lf 1614019)) (node (lf 6376087639) (lf 891820489163980868) (lf 6376087639) (lf 6376087639))) (node (node (lf 112709673787525) (lf 3260741) (lf 137452510462026) (lf 112709673787525)) (node (lf 3288719377) (lf 9372080980121890029592) (lf 3288719377) (lf 3288719377)) (node (lf 1679437) (lf 88520082333708) (lf 1679437) (lf 1679437)) (node (lf 909351) (lf 639585921259388936) (lf 909351) (lf 909351))) (node (node (lf 30238247673863) (lf 3539321) (lf 7748380193164053757978) (lf 30238247673863)) (node (lf 34638307581975) (lf 6420223629252828135454) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728595) (lf 801729253887852558) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 7453124193896525578252) (lf 16443662547) (lf 16443662547))) (node (node (lf 33537051025421) (lf 7379517363785671557136) (lf 8707745999584586399782) (lf 33537051025421)) (node (lf 8389107771) (lf 8855355982071061905448) (lf 8389107771) (lf 8389107771)) (node (lf 8120901657) (lf 1157540563290570778) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 675618017350172686) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617319431) (lf 3326235) (lf 107763145932836) (lf 2617319431)) (node (lf 92919941079177) (lf 7379508360984463310872) (lf 1062960570653573194) (lf 92919941079177)) (node (lf 125908377247941) (lf 9371927876426256826426) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587343) (lf 108862456643654) (lf 17114587343) (lf 17114587343))) (node (node (lf 25839664226315) (lf 3375437) (lf 693636813906198550) (lf 25839664226315)) (node (lf 16174686377) (lf 7379454319987958022172) (lf 16174686377) (lf 16174686377)) (node (lf 121509793849485) (lf 1157532865501102088) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906726091) (lf 6051207670890045292552) (lf 15906726091) (lf 15906726091))) (node (node (lf 118208171532435) (lf 3359103) (lf 1098962979259269146) (lf 118208171532435)) (node (lf 855784546461073558) (lf 6862999530218191224862) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8929206034056095482002) (lf 10805755926) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028021) (lf 675616917838544908) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 17044242358287) (lf 9372080975723843518480) (lf 1062940778907402278) (lf 17044242358287)) (node (lf 16980091037) (lf 9371909854331165917228) (lf 16980091037) (lf 16980091037)) (node (lf 50033349713947) (lf 909817295487451172) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827243729007) (lf 7453232281387094294542) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 79791760605869319544422404) (lf 3211559) (lf 134151559610406) (lf 79791760605869319544422404)) (node (lf 15704899756) (lf 7379535382582227583000) (lf 15704899756) (lf 15704899756)) (node (lf 117661167575234) (lf 8855419052257054507084) (lf 117661167575234) (lf 117661167575234)) (node (lf 1827025) (lf 1157559258746617938) (lf 1827025) (lf 1827025))) (node (node (lf 95668115996815) (lf 3539285) (lf 7453286328980669349910) (lf 95668115996815)) (node (lf 1089973376620331187) (lf 7379517370382741323804) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 61028197523471) (lf 17248124940) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057873069) (lf 9224110701968642834440) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7969822190145161576584) (lf 1144021519950659638) (lf 8707664933691781955620) (lf 7969822190145161576584)) (node (lf 16711622837) (lf 8855274911780210950174) (lf 16711622837) (lf 16711622837)) (node (lf 990910679573217476) (lf 14094180434) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8523800663) (lf 801717707405148172) (lf 8523800663) (lf 8523800663))) (node (node (lf 7010483411371519295630) (lf 6420178589958019465240) (lf 7748542335944778924082) (lf 7010483411371519295630)) (node (lf 12819292319) (lf 9372062977818008420398) (lf 12819292319) (lf 12819292319)) (node (lf 138003407855819) (lf 1157532867514368038) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105593) (lf 882783600209592334) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1812045835) (lf 3424565) (lf 13154238532) (lf 1812045835)) (node (lf 15906218125) (lf 7600977376260437671960) (lf 15906218125) (lf 15906218125)) (node (lf 14564270217) (lf 9298140915524447191126) (lf 14564270217) (lf 14564270217)) (node (lf 1990891) (lf 1126034055449444385) (lf 1990891) (lf 1990891))) (node (node (lf 114908697043081) (lf 3375473) (lf 1062931982814380054) (lf 114908697043081)) (node (lf 134702859460773) (lf 7896125283639350624284) (lf 134702859460773) (lf 134702859460773)) (node (lf 7583965263) (lf 1062938032141598732) (lf 7583965263) (lf 7583965263)) (node (lf 9298226494919463764140) (lf 9224254817156718952456) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10404369013426501148682) (lf 6715326490739862650896) (lf 909817292601770020) (lf 10404369013426501148682)) (node (lf 138001394393243) (lf 8043744273325080887326) (lf 138001394393243) (lf 138001394393243)) (node (lf 118211661586583) (lf 141297311399958) (lf 118211661586583) (lf 118211661586583)) (node (lf 1702429936701104186) (lf 108861181181966) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1315079681447624741) (lf 6641584554839210524696) (lf 7748524331441874059332) (lf 1315079681447624741)) (node (lf 1564861) (lf 8043618185729653817398) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 1125991177113255974) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 1062927585304739854) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 2483134469) (lf 3277079) (lf 91269800181786) (lf 2483134469)) (node (lf 100617059377319) (lf 6715398552731947221016) (lf 1062958371093446726) (lf 100617059377319)) (node (lf 1613893) (lf 9372080996614564446262) (lf 1613893) (lf 1613893)) (node (lf 6376054863) (lf 107762944950340) (lf 6376054863) (lf 6376054863))) (node (node (lf 95118293049477) (lf 3211591) (lf 14093828178) (lf 95118293049477)) (node (lf 7583703085) (lf 6715326497336932417564) (lf 7583703085) (lf 7583703085)) (node (lf 59928551710733) (lf 134151224172660) (lf 59928551710733) (lf 59928551710733)) (node (lf 15369576617) (lf 82472499068936) (lf 15369576617) (lf 15369576617))) (node (node (lf 47830836371463) (lf 3219847) (lf 9224119719063502241818) (lf 47830836371463)) (node (lf 93696104730989123407855654) (lf 7379454321087469649950) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 185823505580115) (lf 909815644944941070) (lf 185823505580115) (lf 185823505580115)) (node (lf 16309182643) (lf 84671790792716) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478164982626875817996) (lf 7379535378184181071888) (lf 8707755006783841157158) (lf 10478164982626875817996)) (node (lf 4094009373) (lf 7527082324569524437036) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 1098966830100152346) (lf 14564384921) (lf 14564384921)) (node (lf 68727329366077) (lf 6567779558648170446862) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4764852231) (lf 3473693) (lf 129753378816036) (lf 4764852231)) (node (lf 11342766217) (lf 9150395792063801491480) (lf 9224471026222716846154) (lf 11342766217)) (node (lf 8412670172896167502018) (lf 9371864833728054919240) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 778329) (lf 141300801060938) (lf 778329) (lf 778329))) (node (node (lf 43432789811215) (lf 3359055) (lf 8707601875600417259542) (lf 43432789811215)) (node (lf 168228903354419) (lf 7527046286976412385308) (lf 168228903354419) (lf 168228903354419)) (node (lf 130305886822541) (lf 1157540562082611208) (lf 130305886822541) (lf 130305886822541)) (node (lf 1925323) (lf 7748308125674411048968) (lf 1925323) (lf 1925323))) (node (node (lf 963857191877664914) (lf 878288798956634136) (lf 1125984577426210842) (lf 963857191877664914)) (node (lf 8120639543) (lf 7527091324072197799966) (lf 8120639543) (lf 8120639543)) (node (lf 64327135158341) (lf 11007172644) (lf 64327135158341) (lf 64327135158341)) (node (lf 134705544077493) (lf 7453223273088327909388) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 52228882915343) (lf 6420169582758764707864) (lf 91267384852518) (lf 52228882915343)) (node (lf 4228341791) (lf 9372062976718496792620) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357961242) (lf 1062939680670842916) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138711701987074490430) (lf 9002758783581515202574) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 110511187370117) (lf 3506473) (lf 108863597101106) (lf 110511187370117)) (node (lf 59926672416805) (lf 9150422813661565763608) (lf 59926672416805) (lf 59926672416805)) (node (lf 12101460473106039095304) (lf 9372026965513663807564) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1810641) (lf 1157562557281550418) (lf 1810641) (lf 1810641))) (node (node (lf 1187857) (lf 3318163) (lf 801723204963287062) (lf 1187857)) (node (lf 1482805) (lf 9371765730346996776988) (lf 1482805) (lf 1482805)) (node (lf 114912858300615) (lf 1157509776025010188) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057823917) (lf 8707610875103090622472) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 32437673631771) (lf 1144046259834699888) (lf 882795694300626980) (lf 32437673631771)) (node (lf 1531963) (lf 7600959365160463040542) (lf 1531963) (lf 1531963)) (node (lf 1098999269854716100) (lf 1319022) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 113643749955258445950812216) (lf 891789699415851020) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8191210140627843072142) (lf 7379409281792660979736) (lf 909824989183164466) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 8043618184630142189620) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029675210) (lf 909818394999078950) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 8707754993589701623822) (lf 3195139) (lf 3195139)))) (node (node (node (lf 5033385995) (lf 3359035) (lf 111063962566726) (lf 5033385995)) (node (lf 34637770711055) (lf 7896134288639582126104) (lf 34637770711055) (lf 34637770711055)) (node (lf 1486237360290627659) (lf 9372026971011221946454) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1941733) (lf 137449758998646) (lf 1941733) (lf 1941733))) (node (node (lf 7674638256168252833928) (lf 3482023) (lf 82471291830294) (lf 7674638256168252833928)) (node (lf 1098979476296319140) (lf 8043708243428550230044) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 7583965257) (lf 1157559254048997388) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574799) (lf 9224263824355973709832) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 102814874558611) (lf 7895918111459421437968) (lf 9224317882944665042980) (lf 102814874558611)) (node (lf 12819325083) (lf 9371927861033094037534) (lf 12819325083) (lf 12819325083)) (node (lf 999917878962176150) (lf 1125988427595989014) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 140204713140459) (lf 9530359822) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 99517413531813) (lf 7527028270378879615000) (lf 909834884787814468) (lf 99517413531813)) (node (lf 2105535) (lf 7822338321638029361206) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 909824992068845618) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 1098956382323769358) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90117) (lf 3211535) (lf 91269531746326) (lf 90117)) (node (lf 99517413499013) (lf 8855193843688383250456) (lf 1098986069137719364) (lf 99517413499013)) (node (lf 1515697) (lf 7896134305132256542774) (lf 1515697) (lf 1515697)) (node (lf 14832804045) (lf 141299190448178) (lf 14832804045) (lf 14832804045))) (node (node (lf 24740957921293) (lf 3473729) (lf 13288521798) (lf 24740957921293)) (node (lf 97318524477583) (lf 7896161310237346398232) (lf 97318524477583) (lf 97318524477583)) (node (lf 129206509478091) (lf 9298276025712291807322) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906676933) (lf 78074452492296) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161240211) (lf 3252619) (lf 7231862351899992031258) (lf 14161240211)) (node (lf 31339772698647) (lf 9150566931048665137180) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948559) (lf 10805690382) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279995991998988336) (lf 74774710435848) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 120409073868947) (lf 9371657637358869921808) (lf 1125990074984349732) (lf 120409073868947)) (node (lf 138001260109979) (lf 7379517376979811090472) (lf 138001260109979) (lf 138001260109979)) (node (lf 5973401685) (lf 801729254693158938) (lf 5973401685) (lf 5973401685)) (node (lf 138004481663163) (lf 6124994650483552600078) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 13221568645) (lf 3490073) (lf 115459056353306) (lf 13221568645)) (node (lf 1384489) (lf 7822203197156533583896) (lf 1098987168649347142) (lf 1384489)) (node (lf 1459208065542299652) (lf 8043735281518988918842) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14967070935) (lf 1126007669787672644) (lf 14967070935) (lf 14967070935))) (node (node (lf 918820095555379332) (lf 3539273) (lf 16375513198) (lf 918820095555379332)) (node (lf 11879702697) (lf 7895918118056491204636) (lf 11879702697) (lf 11879702697)) (node (lf 114912724082885) (lf 10805641224) (lf 114912724082885) (lf 114912724082885)) (node (lf 136355549839560) (lf 108860778528776) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 10256777044239291965446) (lf 3375485) (lf 882790197279359002) (lf 10256777044239291965446)) (node (lf 100617327796375) (lf 9371720695450234617886) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410953375891) (lf 141296774529038) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528305913909) (lf 108861046964236) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 121506572230797) (lf 9298059812248247402512) (lf 7748542329347709157414) (lf 121506572230797)) (node (lf 12685107357) (lf 8043618180232095678508) (lf 12685107357) (lf 12685107357)) (node (lf 14564270233) (lf 1157562553523453978) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792886373586534460) (lf 8707601871202370748430) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13745036271621) (lf 3440927) (lf 97867675353126) (lf 13745036271621)) (node (lf 6789194545579406164104) (lf 7600878297068635340824) (lf 1126029657402884204) (lf 6789194545579406164104)) (node (lf 1630279) (lf 7896161338824648720460) (lf 1630279) (lf 1630279)) (node (lf 729169) (lf 141300801126474) (lf 729169) (lf 729169))) (node (node (lf 81604190059559036492267526) (lf 3227987) (lf 7748380190965030502422) (lf 81604190059559036492267526)) (node (lf 133602945179827) (lf 8043564128240474112028) (lf 133602945179827) (lf 133602945179827)) (node (lf 1695823) (lf 1157559253780561928) (lf 1695823) (lf 1695823)) (node (lf 68726792233005) (lf 6051225685288554807304) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10330573028833030774806) (lf 927848735823216664) (lf 747687705479266340) (lf 10330573028833030774806)) (node (lf 8120639513) (lf 9371765731446508404766) (lf 8120639513) (lf 8120639513)) (node (lf 119311307530437) (lf 11946696754) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298262528114529304756) (lf 7453232280287582666764) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 86441664369572614550798350) (lf 7526974227183351070744) (lf 7453367409167124955186) (lf 86441664369572614550798350)) (node (lf 8523341871) (lf 9371864819434403758126) (lf 8523341871) (lf 8523341871)) (node (lf 121510733373595) (lf 90170758971428) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105473) (lf 8707664921597154050062) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110512261243017) (lf 3359023) (lf 134152364916786) (lf 110512261243017)) (node (lf 11879686285) (lf 7822320290746845429784) (lf 11879686285) (lf 11879686285)) (node (lf 110514274869385) (lf 9372026966613175435342) (lf 110514274869385) (lf 110514274869385)) (node (lf 1777825) (lf 1157562559026380908) (lf 1777825) (lf 1777825))) (node (node (lf 26939175837705) (lf 3490145) (lf 9224254824853300346902) (lf 26939175837705)) (node (lf 11363464596172608782372) (lf 8043618171436002656284) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 122609439662223) (lf 801729253753634828) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104127590573) (lf 7231925392399170682888) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 32437673615371) (lf 7526956208386795044880) (lf 8707755005684329529380) (lf 32437673615371)) (node (lf 11585104751533025091634) (lf 8855355976573503766558) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 47834326425623) (lf 2105462) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410180837560) (lf 76973733691404) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 270353) (lf 8043492068447412797464) (lf 1062947375977168946) (lf 270353)) (node (lf 499769) (lf 7822347327737772490804) (lf 499769) (lf 499769)) (node (lf 9224371956382669815962) (lf 1157554857747251238) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3285391) (lf 8707773007988211138574) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3440913) (lf 111060741341206) (lf 1597573)) (node (lf 1026915284316102788) (lf 6420241640352802766872) (lf 909835983762571334) (lf 1026915284316102788)) (node (lf 2105521) (lf 9371900852629469298742) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 141299190513714) (lf 14832738461) (lf 14832738461))) (node (node (lf 81000834017446539126980612) (lf 3178821) (lf 13556891722) (lf 81000834017446539126980612)) (node (lf 105015105872015) (lf 9298140881439586730008) (lf 105015105872015) (lf 105015105872015)) (node (lf 1053955576194228418) (lf 9372081028500401651824) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 15369543845) (lf 6567680476157833232392) (lf 15369543845) (lf 15369543845))) (node (node (lf 17044108140551) (lf 3449251) (lf 738675009203240986) (lf 17044108140551)) (node (lf 30239992635415) (lf 9372062967922403770396) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948553) (lf 738678859104550926) (lf 16174948553) (lf 16174948553)) (node (lf 16174948529) (lf 1125974681821560840) (lf 16174948529) (lf 16174948529))) (node (node (lf 981886983818403986) (lf 9371729694952907980816) (lf 801732000519438374) (lf 981886983818403986)) (node (lf 4094124085) (lf 7896107275837910876200) (lf 4094124085) (lf 4094124085)) (node (lf 5973385241) (lf 909815645750247450) (lf 5973385241) (lf 5973385241)) (node (lf 9372081034554964132026) (lf 8707538820807587446798) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 882795696314450053) (lf 3244315) (lf 10335731738) (lf 882795696314450053)) (node (lf 10920724719606218129416) (lf 9297942723055982067736) (lf 945866980341727306) (lf 10920724719606218129416)) (node (lf 125907840344261) (lf 8855419042361449857082) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967038159) (lf 1157554859894734918) (lf 14967038159) (lf 14967038159))) (node (node (lf 7527046286980976582788) (lf 3260747) (lf 137455329034356) (lf 7527046286980976582788)) (node (lf 11879686289) (lf 9297870667660967264284) (lf 11879686289) (lf 11879686289)) (node (lf 130305886871749) (lf 1157515273314795528) (lf 130305886871749) (lf 130305886871749)) (node (lf 136355549610152) (lf 9127706632) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 118208171548823) (lf 3473789) (lf 945840591525789722) (lf 118208171548823)) (node (lf 855785096552530070) (lf 9150368773764572102686) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 8043744303020015894674) (lf 141296774594574) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641320629) (lf 134149814779916) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 8117414157133615939724) (lf 9150512881256066826256) (lf 945847188595556390) (lf 8117414157133615939724)) (node (lf 16980091061) (lf 9150503889449974857772) (lf 16980091061) (lf 16980091061)) (node (lf 67626206978075) (lf 882795697723179044) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445872513900345000124) (lf 9224110705267177717774) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 40133852274697) (lf 3260709) (lf 115459861659686) (lf 40133852274697)) (node (lf 15772115119) (lf 9150404799263056248856) (lf 1126034055449444462) (lf 15772115119)) (node (lf 118211393167559) (lf 9371900864724097204300) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194915959185433296928) (lf 115459526344786) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 113810124972175) (lf 3391829) (lf 747680009434742806) (lf 113810124972175)) (node (lf 133602945163411) (lf 8043591149838238384156) (lf 133602945163411) (lf 133602945163411)) (node (lf 43435743043599) (lf 1157562552315494408) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788193594314162220) (lf 7748371176069194350600) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 828750302635278472) (lf 878294296917508126) (lf 7305712384087305895972) (lf 828750302635278472)) (node (lf 16711622839) (lf 7822257243650597011486) (lf 16711622839) (lf 16711622839)) (node (lf 134704738771141) (lf 13288874054) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827109511223) (lf 9224119711366920847372) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 105014032031887) (lf 9371648634557661675544) (lf 9224254840246463135794) (lf 105014032031887)) (node (lf 12819325087) (lf 9371873826633658515502) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066907) (lf 801732003941990438) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056881) (lf 7453367389375915655182) (lf 1056881) (lf 1056881)))) (node (node (node (lf 900812294652502148) (lf 3309875) (lf 111063828348996) (lf 900812294652502148)) (node (lf 15906218149) (lf 9150485864056349065240) (lf 15906218149) (lf 15906218149)) (node (lf 13490512009) (lf 9298239993616737894484) (lf 13490512009) (lf 13490512009)) (node (lf 1925349) (lf 141304022384750) (lf 1925349) (lf 1925349))) (node (node (lf 82209907429036952849055752) (lf 3244397) (lf 909809595483504662) (lf 82209907429036952849055752)) (node (lf 103915996995749) (lf 9371783744745506291740) (lf 103915996995749) (lf 103915996995749)) (node (lf 999913480378728590) (lf 909815644810723340) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 9298240007368016167084) (lf 8707745983091911983112) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10404224882845128286218) (lf 7379400270195359711248) (lf 7748542328248197529636) (lf 10404224882845128286218)) (node (lf 138001394393267) (lf 8855364983772758523934) (lf 138001394393267) (lf 138001394393267)) (node (lf 119311441748167) (lf 1157516373765963798) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727731871803) (lf 91268994875406) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319057) (lf 9371657641756916432920) (lf 1125997771565678642) (lf 1319057)) (node (lf 1056825) (lf 9150566944242804670516) (lf 1056825) (lf 1056825)) (node (lf 8389369947) (lf 1157559255793827878) (lf 8389369947) (lf 8389369947)) (node (lf 3350935) (lf 945833994456023054) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 872488965) (lf 3162391) (lf 134150485868566) (lf 872488965)) (node (lf 3154452519) (lf 7895981166252251250712) (lf 8707809067571555745862) (lf 3154452519)) (node (lf 1630403) (lf 9372026953419035902006) (lf 1630403) (lf 1630403)) (node (lf 6376087631) (lf 945863684692525124) (lf 6376087631) (lf 6376087631))) (node (node (lf 95118293082253) (lf 3293509) (lf 129756465823826) (lf 95118293082253)) (node (lf 7583703087) (lf 6346391615862070296604) (lf 7583703087) (lf 7583703087)) (node (lf 44535388921925) (lf 1319041) (lf 44535388921925) (lf 44535388921925)) (node (lf 974919) (lf 9002650693891923230728) (lf 974919) (lf 974919))) (node (node (lf 47830433718279) (lf 3162491) (lf 8707610884998695272474) (lf 47830433718279)) (node (lf 65425170161687) (lf 6641584558137745408030) (lf 65425170161687) (lf 65425170161687)) (node (lf 50033618231379) (lf 882794047180668942) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 9002650696090946486284) (lf 16443662515) (lf 16443662515))) (node (node (lf 51129237069837) (lf 7600878292670588829712) (lf 882796793812254758) (lf 51129237069837)) (node (lf 4094074925) (lf 9371864816135868874792) (lf 4094074925) (lf 4094074925)) (node (lf 14564384981) (lf 1062938033081122842) (lf 14564384981) (lf 14564384981)) (node (lf 68727732084845) (lf 9224047654872394416142) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 4764803079) (lf 3375389) (lf 108862657576996) (lf 4764803079)) (node (lf 11342766245) (lf 7600869289869380583448) (lf 1098989367538335818) (lf 11342766245)) (node (lf 117111747289221) (lf 9298239979323086733370) (lf 117111747289221) (lf 117111747289221)) (node (lf 14966972575) (lf 141300532691014) (lf 14966972575) (lf 14966972575))) (node (node (lf 43431850270731) (lf 3391821) (lf 6125057705276382412822) (lf 43431850270731)) (node (lf 16174686353) (lf 8043537106642709839900) (lf 16174686353) (lf 16174686353)) (node (lf 130305886871693) (lf 891801246032773128) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941739) (lf 6124994647185017716744) (lf 1941739) (lf 1941739))) (node (node (lf 118209782145171) (lf 3383707) (lf 84670315085850) (lf 118209782145171)) (node (lf 1515577) (lf 7822230222052832739358) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 17248206870) (lf 1744981) (lf 1744981)) (node (lf 136905641074869) (lf 6125012663782550487052) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 34636696870935) (lf 5829873772398985314328) (lf 1062940779444273190) (lf 34636696870935)) (node (lf 1564735) (lf 8855419034664868462636) (lf 1564735) (lf 1564735)) (node (lf 67626072694811) (lf 945846092506480676) (lf 67626072694811) (lf 67626072694811)) (node (lf 69826975227999) (lf 7748380186566983991310) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 92918464454789) (lf 3260711) (lf 11141038118) (lf 92918464454789)) (node (lf 15704998060) (lf 7600896311467144855576) (lf 15704998060) (lf 15704998060)) (node (lf 117661570228418) (lf 9298140910026889052236) (lf 117661570228418) (lf 117661570228418)) (node (lf 2105567) (lf 115459526410322) (lf 2105567) (lf 2105567))) (node (node (lf 113260302041231) (lf 3359063) (lf 7748434234160559046678) (lf 113260302041231)) (node (lf 1089971177462849682) (lf 7527091322972686172188) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 61029271330831) (lf 725162012774154252) (lf 61029271330831) (lf 61029271330831)) (node (lf 139104127639757) (lf 7231871349203642138632) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 972878685320454280) (lf 981891933633462330) (lf 801730901007810596) (lf 972878685320454280)) (node (lf 12416524441) (lf 9150422816960100646942) (lf 12416524441) (lf 12416524441)) (node (lf 1098999269854716114) (lf 17248698450) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 8523800631) (lf 7453367388276404027404) (lf 8523800631) (lf 8523800631))) (node (node (lf 8191075032088930599054) (lf 6641539518842936737816) (lf 8707773027779420438578) (lf 8191075032088930599054)) (node (lf 17114325175) (lf 9372080992216517935150) (lf 17114325175) (lf 17114325175)) (node (lf 120410684874907) (lf 891803990382395425) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105585) (lf 9224254820455253835790) (lf 2105585) (lf 2105585)))) (node (node (node (lf 5033271307) (lf 3359031) (lf 134153572876356) (lf 5033271307)) (node (lf 130303739076749) (lf 8043699234030272217112) (lf 130303739076749) (lf 130303739076749)) (node (lf 7969930299079227113608) (lf 9371927891819419615318) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925315) (lf 1126034058066739316) (lf 1925315) (lf 1925315))) (node (node (lf 114910844559497) (lf 3408241) (lf 1062931983351250966) (lf 114910844559497)) (node (lf 846777897163571364) (lf 8043699236229295472668) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 5436448841) (lf 1157554856002420748) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007367613317292) (lf 891787500392595464) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 87421711769747) (lf 6862900443329807499280) (lf 8707809048879858073636) (lf 87421711769747)) (node (lf 12819325107) (lf 8855419026968287068190) (lf 12819325107) (lf 12819325107)) (node (lf 122609976533143) (lf 1157559254720086038) (lf 122609976533143) (lf 122609976533143)) (node (lf 1702428837122097210) (lf 111060204470286) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1315075283132653572) (lf 6715371531134182948888) (lf 891820485741428804) (lf 1315075283132653572)) (node (lf 1564857) (lf 9297996782744185028662) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 882803394304573490) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 1098956382189502478) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 4630618117) (lf 3326231) (lf 97866870046746) (lf 4630618117)) (node (lf 100067236446375) (lf 6862972505321892069400) (lf 1062958371630317638) (lf 100067236446375)) (node (lf 46734412161093) (lf 8043681238323460374586) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604055) (lf 141300398407748) (lf 8523604055) (lf 8523604055))) (node (node (lf 112710479093893) (lf 3342663) (lf 137453047332946) (lf 112710479093893)) (node (lf 3288670225) (lf 6862900449926877265948) (lf 3288670225) (lf 3288670225)) (node (lf 59928551661581) (lf 137449759055994) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712081609) (lf 84671522357256) (lf 16712081609) (lf 16712081609))) (node (node (lf 47832447049751) (lf 3244411) (lf 7748434236359582302234) (lf 47832447049751)) (node (lf 93696104730989123407757334) (lf 8043537107742221467678) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 185823505596499) (lf 945844441963970574) (lf 185823505596499) (lf 185823505596499)) (node (lf 1126034063570387122) (lf 90169349013516) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 10478164998020239958042) (lf 8043618164838932889616) (lf 891803993067012134) (lf 10478164998020239958042)) (node (lf 8389107757) (lf 7822230229749414133804) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 1157559254988521498) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658419804) (lf 7231862345302922264590) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2617434119) (lf 3490077) (lf 11006754852) (lf 2617434119)) (node (lf 11879653541) (lf 9371756720948718764056) (lf 1126010965705277514) (lf 11879653541)) (node (lf 7822338331541218279556) (lf 9372026963314640552008) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1056863) (lf 1098989370558283850) (lf 1056863) (lf 1056863))) (node (node (lf 43433863553039) (lf 3408207) (lf 738672809643114518) (lf 43433863553039)) (node (lf 168229171789875) (lf 8043555121041219354652) (lf 168229171789875) (lf 168229171789875)) (node (lf 8707854109071898132676) (lf 1062938031873163272) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 8707538817509052563464) (lf 1941613) (lf 1941613))) (node (node (lf 963870386017198226) (lf 878294296514854936) (lf 7231871364596804927524) (lf 963870386017198226)) (node (lf 3825639449) (lf 7600878300367170224158) (lf 3825639449) (lf 3825639449)) (node (lf 12544200349672429731908) (lf 11006910500) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 9298276040563618513108) (lf 738667312084975628) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 52231030431771) (lf 6641530511643681980440) (lf 1125991174495911974) (lf 52231030431771)) (node (lf 8523341883) (lf 9372080991117006307372) (lf 8523341883) (lf 8523341883)) (node (lf 121510733439179) (lf 90170758905892) (lf 121510733439179) (lf 121510733439179)) (node (lf 140754603163870) (lf 747675611388231694) (lf 140754603163870) (lf 140754603163870)))) (node (node (node (lf 110512261111941) (lf 3391789) (lf 111062620389426) (lf 110512261111941)) (node (lf 59926403915789) (lf 9297996766251510611992) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101460473106039078920) (lf 9298276018015710412876) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2105565) (lf 141303082762348) (lf 2105565) (lf 2105565))) (node (node (lf 9346855575561) (lf 3375457) (lf 7305793441184017317910) (lf 9346855575561)) (node (lf 31339638579237) (lf 7379535384781250838556) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912858267791) (lf 738678858970333196) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091597) (lf 747672312316477448) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 50029859676187) (lf 1144052856904466556) (lf 9002893903664964468772) (lf 50029859676187)) (node (lf 33539064487963) (lf 7822320294045380313118) (lf 33539064487963) (lf 33539064487963)) (node (lf 1761367) (lf 2105454) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259286072) (lf 891789699952721932) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1318945) (lf 7526983234382605828120) (lf 9224281861844227407922) (lf 1318945)) (node (lf 9371806279240076607646) (lf 7822338320538517733428) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8191345281055680184474) (lf 1157536166049300518) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3219847) (lf 891790798927478798) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1155085) (lf 3350935) (lf 115462009143366) (lf 1155085)) (node (lf 61026049777679) (lf 8043708241229526974488) (lf 61026049777679) (lf 61026049777679)) (node (lf 1486230763086635018) (lf 9298276023513268551766) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 2007269) (lf 141304022384758) (lf 2007269) (lf 2007269))) (node (node (lf 10403111059) (lf 3506545) (lf 1125982378402889750) (lf 10403111059)) (node (lf 1098981675319574692) (lf 8043735265026314502172) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5436416017) (lf 88520082243596) (lf 5436416017) (lf 5436416017)) (node (lf 69826572574767) (lf 909801898902110216) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 120407060603027) (lf 8043492064049366286352) (lf 1062939679395774500) (lf 120407060603027)) (node (lf 16845889723) (lf 9298239963929923944478) (lf 16845889723) (lf 16845889723)) (node (lf 972895731106496662) (lf 738678859909857306) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 139105067229371) (lf 134149948997646) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 95119098552453) (lf 7600815246673852039192) (lf 945863681269973060) (lf 95119098552453)) (node (lf 1548473) (lf 7896125297933001785398) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 945853789087875122) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 9224470993237368012814) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 90119) (lf 3244303) (lf 97866601611286) (lf 90119)) (node (lf 125906229502117) (lf 9150341748868272947224) (lf 9224471022924181962820) (lf 125906229502117)) (node (lf 1515681) (lf 9371873831031705026614) (lf 1515681) (lf 1515681)) (node (lf 16980353237) (lf 1098976176418750514) (lf 16980353237) (lf 16980353237))) (node (node (lf 42333143965709) (lf 3506497) (lf 137452242026566) (lf 42333143965709)) (node (lf 12819226791) (lf 8043744270026546003992) (lf 12819226791) (lf 12819226791)) (node (lf 129207314800843) (lf 9372081016405773746266) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906676901) (lf 5534662808028219293704) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161436819) (lf 3375481) (lf 7305649328194964455450) (lf 14161436819)) (node (lf 34638307680295) (lf 9298140883638609985564) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027448465) (lf 17248141326) (lf 14027448465) (lf 14027448465)) (node (lf 13577380161132323012656) (lf 1125974681821495304) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 837756402579759250) (lf 7379454313390888255504) (lf 7231925408891845099558) (lf 837756402579759250)) (node (lf 16845856923) (lf 9371765736944066543656) (lf 16845856923) (lf 16845856923)) (node (lf 8120901719) (lf 882794047985975322) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034555501134042) (lf 6567716508253387145230) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 11074117765) (lf 3522841) (lf 129752707727386) (lf 11074117765)) (node (lf 22542605918217) (lf 7895990173451506008088) (lf 9224471024023693590598) (lf 22542605918217)) (node (lf 1459212463588810756) (lf 8043744288718243676218) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14967070927) (lf 1157562556342026308) (lf 14967070927) (lf 14967070927))) (node (node (lf 918828891648401540) (lf 3162443) (lf 966766) (lf 918828891648401540)) (node (lf 11879702673) (lf 8043492070646436053020) (lf 11879702673) (lf 11879702673)) (node (lf 130306155323595) (lf 17248092168) (lf 130306155323595) (lf 130306155323595)) (node (lf 136355549839528) (lf 111059801817096) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 87421443301523) (lf 3391869) (lf 8707755000186771390490) (lf 87421443301523)) (node (lf 105015642742935) (lf 7379481342685233922078) (lf 105015642742935) (lf 105015642742935)) (node (lf 133605092909203) (lf 1098966829294845966) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329169461) (lf 115458116829196) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 121508719730843) (lf 9371846788543219826704) (lf 909818391576526886) (lf 121508719730843)) (node (lf 16980091067) (lf 7600977387255553949740) (lf 16980091067) (lf 16980091067)) (node (lf 16711884953) (lf 1157516374705487908) (lf 16711884953) (lf 16711884953)) (node (lf 139105067245805) (lf 738668411596603406) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 22541129293829) (lf 3490079) (lf 107763280150566) (lf 22541129293829)) (node (lf 12550791341) (lf 7822239225953552613400) (lf 1099008059370274924) (lf 12550791341)) (node (lf 5839069255) (lf 8043735291414593568844) (lf 5839069255) (lf 5839069255)) (node (lf 1056857) (lf 1126010968322555978) (lf 1056857) (lf 1056857))) (node (node (lf 81605370651179753903570950) (lf 3277139) (lf 8707610882799672016918) (lf 81605370651179753903570950)) (node (lf 102816485367955) (lf 6862999529118679597084) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535523139599) (lf 88519813808136) (lf 44535523139599) (lf 44535523139599)) (node (lf 1639378441600868428) (lf 6567779555349635563528) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 84628054252200188107210760) (lf 963877532842246168) (lf 747687706016137252) (lf 84628054252200188107210760)) (node (lf 12416639157) (lf 7379535385880762466334) (lf 12416639157) (lf 12416639157)) (node (lf 121510330785989) (lf 17248436274) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298276040562678857908) (lf 8707610877302113878028) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 86441664369572614550765582) (lf 7600761203478323494936) (lf 8707746006181656166450) (lf 86441664369572614550765582)) (node (lf 8523341855) (lf 8855364992568851546158) (lf 8523341855) (lf 8523341855)) (node (lf 138003542139035) (lf 141298250989604) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056895) (lf 801718806379905038) (lf 1056895) (lf 1056895)))) (node (node (node (lf 756688309946753156) (lf 3162419) (lf 11946344498) (lf 756688309946753156)) (node (lf 15906250925) (lf 7896107267041817853976) (lf 15906250925) (lf 15906250925)) (node (lf 14027399367) (lf 9372081009808703979598) (lf 14027399367) (lf 14027399367)) (node (lf 2105553) (lf 134151224066158) (lf 2105553) (lf 2105553))) (node (node (lf 44531361882121) (lf 3514795) (lf 7748524306153106620438) (lf 44531361882121)) (node (lf 11363716799950966136882) (lf 8855274910680699322396) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 999913480378728646) (lf 882794047046451212) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 130307497500845) (lf 801715507845021704) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 50029859659787) (lf 7895891089861657165840) (lf 891802893555384356) (lf 50029859659787)) (node (lf 94905178124558541550665754) (lf 9371864810638310735902) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 65426781003799) (lf 16778535034) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056315) (lf 82472901722126) (lf 2056315) (lf 2056315))) (node (node (lf 1319071) (lf 8855148807692109463576) (lf 1062947376514039858) (lf 1319071)) (node (lf 499761) (lf 7896161325630509187124) (lf 499761) (lf 499761)) (node (lf 1810525) (lf 91270270533670) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 909805197436993550) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597587) (lf 3457297) (lf 115458787917846) (lf 1597587)) (node (lf 1026919682362613892) (lf 7379472332187444281368) (lf 9002920943954426413126) (lf 1026919682362613892)) (node (lf 2105505) (lf 8043744286519220420662) (lf 2105505) (lf 2105505)) (node (lf 16980353181) (lf 1125997774183022642) (lf 16980353181) (lf 16980353181))) (node (node (lf 86321394720901) (lf 3195205) (lf 134153975529546) (lf 86321394720901)) (node (lf 855780697969049742) (lf 9372026936926361485336) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1053962173263995074) (lf 9372081032898448162936) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 974959) (lf 7305550239107557474312) (lf 974959) (lf 974959))) (node (node (lf 30238650343447) (lf 3473785) (lf 7305658335394219212826) (lf 30238650343447)) (node (lf 65424633258023) (lf 9372080982320913285148) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027399313) (lf 1157515273717448718) (lf 14027399313) (lf 14027399313)) (node (lf 1153054011597390000) (lf 78074720927756) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 981886983952621714) (lf 6715425569931664982032) (lf 801732001056309286) (lf 981886983952621714)) (node (lf 4094124077) (lf 9150485872852442087464) (lf 4094124077) (lf 4094124077)) (node (lf 8120901705) (lf 1157536165243994138) (lf 8120901705) (lf 8120901705)) (node (lf 9298289549712696230074) (lf 675618016813301774) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1006706695) (lf 3277083) (lf 91270471270436) (lf 1006706695)) (node (lf 97318121824421) (lf 9371729699350954491928) (lf 1062960570116702282) (lf 97318121824421)) (node (lf 112713432342661) (lf 9150566947541339553850) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587351) (lf 108862456578118) (lf 17114587351) (lf 17114587351))) (node (node (lf 1171471) (lf 3293515) (lf 16778215542) (lf 1171471)) (node (lf 16174686381) (lf 9371657643955939688476) (lf 16174686381) (lf 16174686381)) (node (lf 112713566560397) (lf 747686057956655112) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117024664285675688) (lf 134149546344456) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 118209782161559) (lf 3506557) (lf 945840592062660634) (lf 118209782161559)) (node (lf 828762948696850582) (lf 9297942726354516951070) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8929188018558074372242) (lf 1125988427059118094) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576181) (lf 9396207628) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 990895282853224588) (lf 9371873810140984098832) (lf 945847189132427302) (lf 990895282853224588)) (node (lf 12684992669) (lf 9371864818334892130348) (lf 12684992669) (lf 12684992669)) (node (lf 67626341195803) (lf 1157532867380150308) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445872513899808129212) (lf 6567788565847425204238) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 40134926016521) (lf 3309861) (lf 129753513033766) (lf 40134926016521)) (node (lf 12483674284) (lf 9297978751853001097240) (lf 137447141720174) (lf 12483674284)) (node (lf 963883583378350274) (lf 8855401037858544992332) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1827037) (lf 141301337931858) (lf 1827037) (lf 1827037))) (node (node (lf 113811198713999) (lf 3424597) (lf 9224119716864478986262) (lf 113811198713999)) (node (lf 133603213598867) (lf 8855247889082935050268) (lf 133603213598867) (lf 133603213598867)) (node (lf 52232104534031) (lf 725157614727577612) (lf 52232104534031) (lf 52232104534031)) (node (lf 1639378441399271468) (lf 738665113061720072) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 972865490711134344) (lf 963877533244899358) (lf 7453286336677250744356) (lf 972865490711134344)) (node (lf 12416622761) (lf 7896044219945569435678) (lf 12416622761) (lf 12416622761)) (node (lf 134705007206597) (lf 17248600134) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147447) (lf 7453286323483111211020) (lf 8121147447) (lf 8121147447))) (node (node (lf 122608365592731) (lf 6198817661073102192664) (lf 8707755013380910923826) (lf 122608365592731)) (node (lf 17114325179) (lf 8855419035764380090414) (lf 17114325179) (lf 17114325179)) (node (lf 138003676356811) (lf 1157522971909570598) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105599) (lf 8707745986390446866446) (lf 2105599) (lf 2105599)))) (node (node (node (lf 900812294652559497) (lf 3326259) (lf 115461874925636) (lf 900812294652559497)) (node (lf 12684992653) (lf 9298059816646293913624) (lf 12684992653) (lf 12684992653)) (node (lf 14027399365) (lf 9372026969911710318676) (lf 14027399365) (lf 14027399365)) (node (lf 1990885) (lf 134151224082548) (lf 1990885) (lf 1990885))) (node (node (lf 79724190736521) (lf 3309933) (lf 909809596020375574) (lf 79724190736521)) (node (lf 134702859460787) (lf 8043681221830785957916) (lf 134702859460787) (lf 134702859460787)) (node (lf 999913480378695822) (lf 945844441829752844) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 8855504637150434525356) (lf 882780301137838088) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10404368998033204142090) (lf 8043483056850111528976) (lf 8707773020082839044132) (lf 10404368998033204142090)) (node (lf 12685107355) (lf 9371873817837565493278) (lf 12685107355) (lf 12685107355)) (node (lf 119311441649815) (lf 1157522970835828758) (lf 119311441649815) (lf 119311441649815)) (node (lf 69827243499579) (lf 97866064740366) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1351717) (lf 6346436649659320827928) (lf 1125997771565744178) (lf 1351717)) (node (lf 1056817) (lf 9372026952319524274228) (lf 1056817) (lf 1056817)) (node (lf 6241869853) (lf 91270270599206) (lf 6241869853) (lf 6241869853)) (node (lf 3416479) (lf 945833994992893966) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 2483101701) (lf 3211543) (lf 10067296278) (lf 2483101701)) (node (lf 3691372583) (lf 9371720692151699734552) (lf 945864780781600838) (lf 3691372583)) (node (lf 1663171) (lf 9298276005921082507318) (lf 1663171) (lf 1663171)) (node (lf 8523604059) (lf 1157540566109143108) (lf 8523604059) (lf 8523604059))) (node (node (lf 112710479126669) (lf 3342661) (lf 14093762642) (lf 112710479126669)) (node (lf 3288703017) (lf 6420178592157042720796) (lf 3288703017) (lf 3288703017)) (node (lf 59928551710789) (lf 111061479989322) (lf 59928551710789) (lf 59928551710789)) (node (lf 974887) (lf 639585921796259848) (lf 974887) (lf 974887))) (node (node (lf 47832447000599) (lf 3187075) (lf 747682207921127450) (lf 47832447000599)) (node (lf 65424633159703) (lf 6715371534432717832222) (lf 65424633159703) (lf 65424633159703)) (node (lf 1522266157846528083) (lf 1157532865903755278) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16846315731) (lf 639588120819515404) (lf 16846315731) (lf 16846315731))) (node (node (lf 51131384569883) (lf 7896026197850478526480) (lf 882796794349125670) (lf 51131384569883)) (node (lf 4094074909) (lf 9372026945722454507560) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 88521021702170) (lf 14564384969) (lf 14564384969)) (node (lf 68727731888189) (lf 6125012664882062114830) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 1543626759) (lf 3391773) (lf 111061680865316) (lf 1543626759)) (node (lf 11879653543) (lf 7896017195049270280216) (lf 111058594152522) (lf 11879653543)) (node (lf 125907840311429) (lf 9372026955618059157562) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114587295) (lf 945866983227408458) (lf 17114587295) (lf 17114587295))) (node (node (lf 17043571204103) (lf 3457357) (lf 7231862349700968775702) (lf 17043571204103)) (node (lf 1466419) (lf 6715389547731715719196) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 909815644542287880) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846250187) (lf 6567716504954852261896) (lf 16846250187) (lf 16846250187))) (node (node (lf 118209782210711) (lf 3473791) (lf 1125984577426145306) (lf 118209782210711)) (node (lf 3825655861) (lf 8043591150937750011934) (lf 3825655861) (lf 3825655861)) (node (lf 48933972369477) (lf 10805788698) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664461493) (lf 693631315811188748) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 52228882915351) (lf 6198808653873847435288) (lf 9224434977634488516646) (lf 52228882915351)) (node (lf 4228341815) (lf 9298140892434703007788) (lf 4228341815) (lf 4228341815)) (node (lf 67626072629275) (lf 1157540563961659428) (lf 67626072629275) (lf 67626072629275)) (node (lf 115457138711704186634616894) (lf 8707610878401625505806) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 110510650499205) (lf 3309863) (lf 137450094542886) (lf 110510650499205)) (node (lf 15704998062) (lf 7896044216647034552344) (lf 15704998062) (lf 15704998062)) (node (lf 1646665) (lf 9150666036628746534988) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 141301337997394) (lf 1826977) (lf 1826977))) (node (node (lf 113261375783055) (lf 3359067) (lf 801723204426416150) (lf 113261375783055)) (node (lf 1089973376486105234) (lf 7896026204447548293148) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 100949364644900102929465414) (lf 1157507577001721868) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639725) (lf 7453232278088559411208) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1269787) (lf 1144026468625399884) (lf 7453367401470543560740) (lf 1269787)) (node (lf 16711622825) (lf 9297996769550045495326) (lf 16711622825) (lf 16711622825)) (node (lf 1098997070630109380) (lf 15839010924) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69826975031351) (lf 882782500697964556) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8191210140627843104918) (lf 6715326495137909162008) (lf 909824988646293554) (lf 8191210140627843104918)) (node (lf 12819226783) (lf 7896026217641687826484) (lf 12819226783) (lf 12819226783)) (node (lf 138003407855771) (lf 891803996489564198) (lf 138003407855771) (lf 138003407855771)) (node (lf 3162371) (lf 7453376396575170412558) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1812062219) (lf 3506487) (lf 13154304068) (lf 1812062219)) (node (lf 8707709976289488437388) (lf 9371864807339775852568) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1663051) (lf 9150666042126304673878) (lf 1663051) (lf 1663051)) (node (lf 1990851) (lf 1126034055919255668) (lf 1990851) (lf 1990851))) (node (node (lf 7674638256168252850316) (lf 3441009) (lf 9224434968838395494422) (lf 7674638256168252850316)) (node (lf 9002857885867424759972) (lf 8855355975473992138780) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7583965261) (lf 88520082178060) (lf 7583965261) (lf 7583965261)) (node (lf 8523751535) (lf 9002902895471056437256) (lf 8523751535) (lf 8523751535))) (node (node (lf 102815008792731) (lf 7379409277394614468624) (lf 945846089083928612) (lf 102815008792731)) (node (lf 105015911276699) (lf 9150566932148176764958) (lf 105015911276699) (lf 105015911276699)) (node (lf 999917878962176198) (lf 88520753332246) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1702429936633724986) (lf 115458251046926) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1315079681179164676) (lf 6862945483724127797272) (lf 891820486278299716) (lf 1315079681179164676)) (node (lf 1564849) (lf 7896107283534492270646) (lf 1564849) (lf 1564849)) (node (lf 8389369933) (lf 1157532868319674418) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 78073245319182) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 4630814725) (lf 3408153) (lf 107762474844186) (lf 4630814725)) (node (lf 11678318759) (lf 7379481339386699038744) (lf 1098987168515080262) (lf 11678318759)) (node (lf 42336097181701) (lf 8043699252721969889338) (lf 42336097181701) (lf 42336097181701)) (node (lf 6376054815) (lf 1098986072023400516) (lf 6376054815) (lf 6376054815))) (node (node (lf 112711552835717) (lf 3424585) (lf 15838593132) (lf 112711552835717)) (node (lf 7583703081) (lf 7379409283991684235292) (lf 7583703081) (lf 7583703081)) (node (lf 100344237589254090412032012) (lf 725156514947497992) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16712081577) (lf 90169080578056) (lf 16712081577) (lf 16712081577))) (node (node (lf 10256632915856673923078) (lf 3277179) (lf 801725403449671706) (lf 10256632915856673923078)) (node (lf 101717107957927) (lf 6862963501421172195358) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410953392339) (lf 1062938032275816462) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007157) (lf 91268860657676) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663781805736280076) (lf 7822320286348798918672) (lf 9002902911963730853926) (lf 85837127663781805736280076)) (node (lf 8389107741) (lf 8855247897879028072492) (lf 8389107741) (lf 8389107741)) (node (lf 16711885013) (lf 88521021767706) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672658419772) (lf 7305649321597894688782) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4764917767) (lf 3522845) (lf 134151425392676) (lf 4764917767)) (node (lf 12416524453) (lf 6863008534118911098904) (lf 1062964968700084306) (lf 12416524453)) (node (lf 8412634141899923931268) (lf 9372081006510169096264) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 761945) (lf 111058593857569) (lf 761945) (lf 761945))) (node (node (lf 25840603750411) (lf 3457359) (lf 738672810179985430) (lf 25840603750411)) (node (lf 168229171806259) (lf 8855211860285916020764) (lf 168229171806259) (lf 168229171806259)) (node (lf 8117504253868195217548) (lf 1157554855733985288) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930637) (lf 675614718278418440) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 963870386419859607) (lf 878297595049787416) (lf 7305658340891777351716) (lf 963870386419859607)) (node (lf 8120639541) (lf 7896026205547059920926) (lf 8120639541) (lf 8120639541)) (node (lf 12544308438262711230546) (lf 17248321572) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9298276040563618513076) (lf 738667312621846540) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 34636696838159) (lf 6715317487938654404632) (lf 1098969576463302694) (lf 34636696838159)) (node (lf 4228309039) (lf 9371756733043346669614) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139091) (lf 141298250924068) (lf 138003542139091) (lf 138003542139091)) (node (lf 140754603163838) (lf 9224119712466432475150) (lf 140754603163838) (lf 140754603163838)))) (node (node (node (lf 92919001391241) (lf 3440941) (lf 115460666966066) (lf 92919001391241)) (node (lf 11068316686594672459788) (lf 9371783742546483036184) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912455614661) (lf 9372062994310682837068) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810593) (lf 1157559260491448428) (lf 1810593) (lf 1810593))) (node (node (lf 26939175854093) (lf 3408225) (lf 882787997719232534) (lf 26939175854093)) (node (lf 64325255864371) (lf 7527109337371195686940) (lf 64325255864371) (lf 64325255864371)) (node (lf 122609439695047) (lf 1157515273583230988) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104396091565) (lf 9002758780282980319240) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 32437539397643) (lf 5829855753602429288464) (lf 882795694837497892) (lf 32437539397643)) (node (lf 67624059232283) (lf 8043681222930297585694) (lf 67624059232283) (lf 67624059232283)) (node (lf 48934106587159) (lf 16375881844) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872528070710125068344) (lf 909804097925365772) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 270367) (lf 7600770210677578252312) (lf 945853785665323058) (lf 270367)) (node (lf 516157) (lf 8855355988668131672116) (lf 516157) (lf 516157)) (node (lf 9224371956933029675162) (lf 945847192018108454) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227907) (lf 9002902898769591320590) (lf 3227907) (lf 3227907)))) (node (node (node (lf 15944059559947) (lf 3375425) (lf 129755660517446) (lf 15944059559947)) (node (lf 11142328850567662002214) (lf 9150512885654113337368) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1486237360156401674) (lf 9372081014206750490710) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1876165) (lf 5239505895649074839560) (lf 1876165) (lf 1876165))) (node (node (lf 12013723795) (lf 3539313) (lf 1098960780370280470) (lf 12013723795)) (node (lf 1098981675520925860) (lf 8043744272225569259548) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 7583965201) (lf 141296640376844) (lf 7583965201) (lf 7583965201)) (node (lf 8523735119) (lf 909801899438981128) (lf 8523735119) (lf 8523735119))) (node (node (lf 120409073885339) (lf 8855148803294062952464) (lf 1062939679932645412) (lf 120409073885339)) (node (lf 138001528610971) (lf 9372026940224896368670) (lf 138001528610971) (lf 138001528610971)) (node (lf 999917878962077846) (lf 1157515274522755098) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 139105067032763) (lf 9530425358) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 125905692598437) (lf 7822176175558769311768) (lf 945863681806843972) (lf 125905692598437)) (node (lf 1548465) (lf 8043699250522946633782) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 1062947379399721010) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 1125977980356444174) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 141837671120900) (lf 3293455) (lf 107762206408726) (lf 141837671120900)) (node (lf 810742502202318980) (lf 9297915701458217795608) (lf 1126007667170394180) (lf 810742502202318980)) (node (lf 2105529) (lf 7896161326730020814902) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 1157559256599134258) (lf 14832803997) (lf 14832803997))) (node (node (lf 42334217707533) (lf 3522881) (lf 115462277578826) (lf 42334217707533)) (node (lf 11745419407) (lf 9150548914451132366872) (lf 11745419407) (lf 11745419407)) (node (lf 8634058124478226456770) (lf 9298276037806919712880) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16443547845) (lf 6051171642093026263048) (lf 16443547845) (lf 16443547845))) (node (node (lf 945853788618670227) (lf 3408249) (lf 7748371185964799000602) (lf 945853788618670227)) (node (lf 34638307680279) (lf 9371927859933582409756) (lf 34638307680279) (lf 34638307680279)) (node (lf 14027432137) (lf 725162012908371982) (lf 14027432137) (lf 14027432137)) (node (lf 13577380161132188794928) (lf 1098953083788886024) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 981871590655615122) (lf 7379481334988652527632) (lf 7748434242956652068902) (lf 981871590655615122)) (node (lf 9224227824150620029082) (lf 8043618178033072422952) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973401625) (lf 1157532866709061658) (lf 5973401625) (lf 5973401625)) (node (lf 9372081034555501134010) (lf 7231799294908138962958) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 13221601413) (lf 3162395) (lf 10335666202) (lf 13221601413)) (node (lf 26940786647049) (lf 8043564126041450856472) (lf 1126008766682021958) (lf 26940786647049)) (node (lf 1459212463857246212) (lf 9298122885732774887482) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 17114587355) (lf 909835987185123398) (lf 17114587355) (lf 17114587355))) (node (node (lf 918828892453732493) (lf 3195211) (lf 16778215534) (lf 918828892453732493)) (node (lf 16174686383) (lf 8855148809891132719132) (lf 16174686383) (lf 16174686383)) (node (lf 114912724082829) (lf 725164211529007112) (lf 114912724082829) (lf 114912724082829)) (node (lf 131956697792680) (lf 115457848393736) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 100615582834835) (lf 3416479) (lf 891797395997245466) (lf 100615582834835)) (node (lf 7010591510958326464662) (lf 7600842271570151194654) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 133605361344659) (lf 1157559254183215118) (lf 133605361344659) (lf 133605361344659)) (node (lf 1675405039931916340) (lf 129751768203276) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 846764701413228684) (lf 7896125277042280857616) (lf 909818392113397798) (lf 846764701413228684)) (node (lf 12685058221) (lf 7896125292435443646508) (lf 12685058221) (lf 12685058221)) (node (lf 1794139) (lf 801730902282879012) (lf 1794139) (lf 1794139)) (node (lf 139104664527037) (lf 9002749776382260445198) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 40133315338245) (lf 3178789) (lf 108862791794726) (lf 40133315338245)) (node (lf 15772016813) (lf 7896026202248525037592) (lf 1126029657402949740) (lf 15772016813)) (node (lf 5839118407) (lf 9150539935839179931724) (lf 5839118407) (lf 5839118407)) (node (lf 729121) (lf 1157562556744679498) (lf 729121) (lf 729121))) (node (node (lf 81605370723237347941498886) (lf 3293523) (lf 747680008897871894) (lf 81605370723237347941498886)) (node (lf 102816619585683) (lf 7527082315773431414812) (lf 102816619585683) (lf 102816619585683)) (node (lf 61028331806735) (lf 141296371941384) (lf 61028331806735) (lf 61028331806735)) (node (lf 1639378441600868396) (lf 7305649318299359805448) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 10330573028833030774792) (lf 878304192388087836) (lf 9224119724561060380708) (lf 10330573028833030774792)) (node (lf 12416639145) (lf 7527109338470707314718) (lf 12416639145) (lf 12416639145)) (node (lf 134705007206611) (lf 13154656324) (lf 134705007206611) (lf 134705007206611)) (node (lf 8523817079) (lf 747674511339733004) (lf 8523817079) (lf 8523817079))) (node (node (lf 87421577519247) (lf 7895909108658213191704) (lf 882803390882021426) (lf 87421577519247)) (node (lf 12819325111) (lf 9150512897748741242926) (lf 12819325111) (lf 12819325111)) (node (lf 122610245066955) (lf 1125990077601628196) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056893) (lf 801718806916775950) (lf 1056893) (lf 1056893)))) (node (node (node (lf 900803498022609028) (lf 3195187) (lf 137450899849266) (lf 900803498022609028)) (node (lf 12684992677) (lf 8043681219631762702360) (lf 12684992677) (lf 12684992677)) (node (lf 14564270279) (lf 9298122900026426048596) (lf 14564270279) (lf 14564270279)) (node (lf 1712289) (lf 141303619682414) (lf 1712289) (lf 1712289))) (node (node (lf 82209907429036952849072140) (lf 3539297) (lf 891795196973989910) (lf 82209907429036952849072140)) (node (lf 11363716799950966136868) (lf 9150422815860589019164) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8191291231262545068174) (lf 1157532865769537548) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127393965) (lf 801715508381892616) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 50031738740763) (lf 5829873768000938803216) (lf 891802894092255268) (lf 50031738740763)) (node (lf 12685107379) (lf 7896134291938117009438) (lf 12685107379) (lf 12685107379)) (node (lf 65427317907479) (lf 17249026170) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827377979483) (lf 84671925010446) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319069) (lf 9150296712871999160344) (lf 1098976173398802482) (lf 1319069)) (node (lf 1056829) (lf 8855392017465150701620) (lf 1056829) (lf 1056829)) (node (lf 6241869909) (lf 141298385141798) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 9002920913168100835342) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 13020315780) (lf 3490065) (lf 129752439291926) (lf 13020315780)) (node (lf 1026919682631049348) (lf 7527046284777389129752) (lf 909835984299442246) (lf 1026919682631049348)) (node (lf 9445588753034933305504) (lf 9298122883533751631926) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826911) (lf 1157562555134066738) (lf 1826911) (lf 1826911))) (node (node (lf 95117487743109) (lf 3227973) (lf 13556957258) (lf 95117487743109)) (node (lf 3288719405) (lf 9372062965723380514840) (lf 3288719405) (lf 3288719405)) (node (lf 1053962173398212802) (lf 141296371245064) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 909383) (lf 8707502788712033533960) (lf 909383) (lf 909383))) (node (node (lf 47830836387863) (lf 3506553) (lf 7453232287984164061210) (lf 47830836387863)) (node (lf 65424633258007) (lf 6346436652957855711262) (lf 65424633258007) (lf 65424633258007)) (node (lf 16174948497) (lf 747686058359308302) (lf 16174948497) (lf 16174948497)) (node (lf 16846332147) (lf 6124958620587021942796) (lf 16846332147) (lf 16846332147))) (node (node (lf 1286173) (lf 7822230214356251344912) (lf 7748515307749944885286) (lf 1286173)) (node (lf 4094124061) (lf 9298059825442386935848) (lf 4094124061) (lf 4094124061)) (node (lf 5973286937) (lf 945844442769276954) (lf 5973286937) (lf 5973286937)) (node (lf 9372076526007534436538) (lf 9002686725987477143566) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 1543577607) (lf 3293467) (lf 97867541135396) (lf 1543577607)) (node (lf 101716168335525) (lf 6715425574329711493144) (lf 9003074068540780544074) (lf 101716168335525)) (node (lf 117111478853765) (lf 9298140900131284402234) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967038111) (lf 141300532625478) (lf 14967038111) (lf 14967038111))) (node (node (lf 17043571204107) (lf 3342667) (lf 693636813369327638) (lf 17043571204107)) (node (lf 11879653521) (lf 6862945485923151052828) (lf 11879653521) (lf 11879653521)) (node (lf 130306960629963) (lf 801729253485199368) (lf 130306960629963) (lf 130306960629963)) (node (lf 16846266603) (lf 9127772168) (lf 16846266603) (lf 16846266603))) (node (node (lf 100615985488019) (lf 3539325) (lf 1062934181837635610) (lf 100615985488019)) (node (lf 855785096552431766) (lf 6715425577628246376478) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8929206032956583854226) (lf 1157562552718147598) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028053) (lf 6124994649384040972300) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1302559) (lf 9372026932528314974224) (lf 9224317884044176670758) (lf 1302559)) (node (lf 16980091053) (lf 9371900847131911159852) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694859) (lf 891802896977936420) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872510601273245884) (lf 7231871352502177021966) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 40134926082057) (lf 3326245) (lf 11140972582) (lf 40134926082057)) (node (lf 128655344124076) (lf 9371765728147973521432) (lf 1126034055449460852) (lf 128655344124076)) (node (lf 113263121064130) (lf 9371909871923351961676) (lf 113263121064130) (lf 113263121064130)) (node (lf 1827033) (lf 1098993768604794962) (lf 1827033) (lf 1827033))) (node (node (lf 113811198828687) (lf 3473749) (lf 7231925400095752077334) (lf 113811198828687)) (node (lf 837769598330101906) (lf 6863008536317934354460) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 61028197556239) (lf 10805673996) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057873101) (lf 738665113598590984) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 972878685320454294) (lf 981891931754414110) (lf 7748434241857140441124) (lf 972878685320454294)) (node (lf 12416622745) (lf 8043618172535514284062) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834406084) (lf 13557309514) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528440148023) (lf 801717706868277260) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 105014031999119) (lf 6346391613663047041048) (lf 891810590136778802) (lf 105014031999119)) (node (lf 12819292335) (lf 9372026949020989390894) (lf 12819292335) (lf 12819292335)) (node (lf 122610245001371) (lf 882796797234806822) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105597) (lf 882783599672721422) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1006739467) (lf 3391797) (lf 129755526299716) (lf 1006739467)) (node (lf 15906349229) (lf 9371846792941266337816) (lf 15906349229) (lf 15906349229)) (node (lf 13490495625) (lf 9372081013107238862932) (lf 13490495625) (lf 13490495625)) (node (lf 1876163) (lf 141303619698804) (lf 1876163) (lf 1876163))) (node (node (lf 114908697059465) (lf 3285391) (lf 945838393039405078) (lf 114908697059465)) (node (lf 134702322573477) (lf 7822338307344378200092) (lf 134702322573477) (lf 134702322573477)) (node (lf 999912930287337614) (lf 1157540562351046668) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9298240007368015970476) (lf 882780301674709000) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10404369013426366930954) (lf 6346391609265000529936) (lf 909817292064899108) (lf 10404369013426366930954)) (node (lf 16845873339) (lf 8043735266125826129950) (lf 16845873339) (lf 16845873339)) (node (lf 122609976631495) (lf 891801246972297238) (lf 122609976631495) (lf 122609976631495)) (node (lf 1702429936701104218) (lf 107761669537806) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 10773132750418941878276) (lf 6420223625954293252120) (lf 7453376426261984362564) (lf 10773132750418941878276)) (node (lf 96718788214909369626001440) (lf 9372080995515052818484) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820749) (lf 141298385207334) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 1062927584767868942) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 4630585349) (lf 3227927) (lf 90170288537626) (lf 4630585349)) (node (lf 10846928735012546469894) (lf 6641611576436974796824) (lf 945864781318471750) (lf 10846928735012546469894)) (node (lf 1728707) (lf 9372062982216054931510) (lf 1728707) (lf 1728707)) (node (lf 6376087583) (lf 1157554859760517188) (lf 6376087583) (lf 6376087583))) (node (node (lf 112711552868493) (lf 3162439) (lf 134154512400466) (lf 112711552868493)) (node (lf 3288702993) (lf 6641539521041959993372) (lf 3288702993) (lf 3288702993)) (node (lf 42336231399437) (lf 17247879201) (lf 42336231399437) (lf 42336231399437)) (node (lf 581671) (lf 9224011622776840503304) (lf 581671) (lf 581671))) (node (node (lf 30238650327047) (lf 3195259) (lf 747682208457998362) (lf 30238650327047)) (node (lf 93694038668630720082395158) (lf 6862945487022662680606) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 185823237144659) (lf 891801246435426318) (lf 185823237144659) (lf 185823237144659)) (node (lf 16846315699) (lf 82472767504396) (lf 16846315699) (lf 16846315699))) (node (node (lf 10478020867438799962124) (lf 9371765723749927010320) (lf 9224254833649393369126) (lf 10478020867438799962124)) (node (lf 8389107765) (lf 9372080988917983051816) (lf 8389107765) (lf 8389107765)) (node (lf 16711885015) (lf 141297579835418) (lf 16711885015) (lf 16711885015)) (node (lf 68727329366109) (lf 6125057700878335901710) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2617368583) (lf 3440925) (lf 115459727441956) (lf 2617368583)) (node (lf 12416524455) (lf 8043591147639215128600) (lf 1098989367672602698) (lf 12416524455)) (node (lf 125908377182341) (lf 9372080998813587701818) (lf 125908377182341) (lf 125908377182341)) (node (lf 778333) (lf 111061479833674) (lf 778333) (lf 778333))) (node (node (lf 25840603766799) (lf 3490125) (lf 7305649325995941199894) (lf 25840603766799)) (node (lf 32439284441139) (lf 6862963500321660567580) (lf 32439284441139) (lf 32439284441139)) (node (lf 121509793800333) (lf 945844441561317384) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056427) (lf 7231799291609604079624) (lf 2056427) (lf 2056427))) (node (node (lf 819742003801809042) (lf 3539327) (lf 1098962979393536026) (lf 819742003801809042)) (node (lf 3825655833) (lf 6863008537417445982238) (lf 3825655833) (lf 3825655833)) (node (lf 51132995625029) (lf 17248239642) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664330421) (lf 693631316348059660) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 34636696870927) (lf 6346382606463792283672) (lf 1098969576329035814) (lf 34636696870927)) (node (lf 4228341807) (lf 9372026947921477763116) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357961290) (lf 1062939682818326564) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 115457138711704186097745982) (lf 747675610851360782) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 92919001325701) (lf 3424553) (lf 107764085456946) (lf 92919001325701)) (node (lf 1417261) (lf 8043618169236979400728) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 9298239989218691383372) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810649) (lf 1126015366369067090) (lf 1810649) (lf 1810649))) (node (node (lf 113261375897743) (lf 3391835) (lf 9002812831175090257942) (lf 113261375897743)) (node (lf 1089973376620322962) (lf 8043600157037493141532) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 100949364644900102929432590) (lf 725164211797442572) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307900154029) (lf 7748380183268449107976) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 17044376608779) (lf 963883583041880142) (lf 8707745998485074772004) (lf 17044376608779)) (node (lf 16711622809) (lf 9371783745845017919518) (lf 16711622809) (lf 16711622809)) (node (lf 1098999269653364932) (lf 17248911468) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2039929) (lf 7453376395475658784780) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843104910) (lf 6862900447727854010392) (lf 9002920932959310135346) (lf 8191210140627843104910)) (node (lf 17114325167) (lf 9371765743541136310324) (lf 17114325167) (lf 17114325167)) (node (lf 138003407790235) (lf 891803994342080550) (lf 138003407790235) (lf 138003407790235)) (node (lf 3187075) (lf 7748524301755060109326) (lf 3187075) (lf 3187075)))) (node (node (node (lf 5033287691) (lf 3522871) (lf 137452107808836) (lf 5033287691)) (node (lf 1433647) (lf 7822347312344609701912) (lf 1433647) (lf 1433647)) (node (lf 50033081294923) (lf 9298239994716249522262) (lf 50033081294923) (lf 50033081294923)) (node (lf 133056612303042) (lf 1157562559563251828) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 7674638256168252850312) (lf 3457393) (lf 1098960780236013590) (lf 7674638256168252850312)) (node (lf 1098981675520925874) (lf 9371864809538799108124) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 5436448785) (lf 141296640311308) (lf 5436448785) (lf 5436448785)) (node (lf 7584210991) (lf 891787500929466376) (lf 7584210991) (lf 7584210991))) (node (node (lf 120407194837147) (lf 7526983229984559317008) (lf 945846089620799524) (lf 120407194837147)) (node (lf 138001528610995) (lf 9298140884738121613342) (lf 138001528610995) (lf 138001528610995)) (node (lf 8191327264458147414166) (lf 141297311465494) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204713140467) (lf 129751902421006) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1315079681447600132) (lf 7379454317788934766616) (lf 909834884250943556) (lf 1315079681447600132)) (node (lf 1564833) (lf 9371846809433940754486) (lf 1564833) (lf 1564833)) (node (lf 6241755165) (lf 891810593559330866) (lf 6241755165) (lf 6241755165)) (node (lf 3383707) (lf 1125977980356378638) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 9463472261) (lf 3424537) (lf 108861986488346) (lf 9463472261)) (node (lf 12215189671) (lf 7527055291976643887128) (lf 108859570896966) (lf 12215189671)) (node (lf 1459212463857270853) (lf 9371864826031473524794) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604047) (lf 1157559257807093828) (lf 8523604047) (lf 8523604047))) (node (node (lf 112711552966797) (lf 3457353) (lf 134156257230956) (lf 112711552966797)) (node (lf 7583703057) (lf 7526983236581629083676) (lf 7583703057) (lf 7583703057)) (node (lf 100344827939109294114947084) (lf 1157502079175065608) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16174882985) (lf 91268592222216) (lf 16174882985) (lf 16174882985))) (node (node (lf 10256777031044749778950) (lf 3309947) (lf 801725403986542618) (lf 10256777031044749778950)) (node (lf 101717107859607) (lf 7527046288075924013086) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211795902611) (lf 1157554856136638478) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867093) (lf 97865930522636) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10478164998020239958028) (lf 7896107262643771342864) (lf 891803993603883046) (lf 10478164998020239958028)) (node (lf 12685107381) (lf 9371756731943835041836) (lf 12685107381) (lf 12685107381)) (node (lf 14564368537) (lf 141297579900954) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672658288700) (lf 7453223274187839537166) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1122313) (lf 3359007) (lf 11006820388) (lf 1122313)) (node (lf 11342749833) (lf 7379517368183718068248) (lf 115456640663634) (lf 11342749833)) (node (lf 8412670170696942895236) (lf 8855365009061525962828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 761937) (lf 111061479899210) (lf 761937) (lf 761937))) (node (node (lf 43432789794827) (lf 3162451) (lf 6567788570245471715350) (lf 43432789794827)) (node (lf 102816619602099) (lf 9297933718055750565916) (lf 102816619602099) (lf 102816619602099)) (node (lf 8707854109071898132620) (lf 88519813742600) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930605) (lf 675614718815289352) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 963870386419851410) (lf 878301993096364056) (lf 7748380198661611896868) (lf 963870386419851410)) (node (lf 3825541145) (lf 8043600158137004769310) (lf 3825541145) (lf 3825541145)) (node (lf 12544308438262509879364) (lf 11141390374) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9298276040563618382004) (lf 6567788564747913576460) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 52228882882575) (lf 6862891440528599253016) (lf 9224471006431507546150) (lf 52228882882575)) (node (lf 4228309023) (lf 8855274920576303972398) (lf 4228309023) (lf 4228309023)) (node (lf 121510733439131) (lf 1098968479837356068) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153061709118423230) (lf 7231925395697705566222) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 110511187435657) (lf 3457325) (lf 129754318340146) (lf 110511187435657)) (node (lf 11068532865974057410572) (lf 7527172385566955733016) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 119310502125765) (lf 9372081008709192351820) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777873) (lf 141303082827884) (lf 1777873) (lf 1777873))) (node (node (lf 26939175854089) (lf 3440993) (lf 9002893895968383074326) (lf 26939175854089)) (node (lf 33538661834789) (lf 7600896313666168111132) (lf 33538661834789) (lf 33538661834789)) (node (lf 113813078204559) (lf 747686058225090572) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057627309) (lf 747672312853348360) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 50029725442059) (lf 6715299469142098378768) (lf 7453376408669798318116) (lf 50029725442059)) (node (lf 34638576115739) (lf 7822338308443889827870) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232641470487) (lf 17248977012) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712114393) (lf 909804098462236684) (lf 16712114393) (lf 16712114393))) (node (node (lf 270365) (lf 7822131139562495524888) (lf 945853786202193970) (lf 270365)) (node (lf 516153) (lf 9298077846437966217268) (lf 516153) (lf 516153)) (node (lf 9224371956933029609626) (lf 1157540564095877158) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3252619) (lf 891790799464349710) (lf 3252619) (lf 3252619)))) (node (node (node (lf 24740152582155) (lf 3408193) (lf 13288456262) (lf 24740152582155)) (node (lf 11879702695) (lf 9298086838244058185752) (lf 11879702695) (lf 11879702695)) (node (lf 1486237360290619402) (lf 9298239996915272777818) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1876133) (lf 76974940848136) (lf 1876133) (lf 1876133))) (node (node (lf 14161207443) (lf 3178869) (lf 9224470997635414523926) (lf 14161207443)) (node (lf 1499191) (lf 9371909845535072895004) (lf 1499191) (lf 1499191)) (node (lf 14027448525) (lf 1125988426924900364) (lf 14027448525) (lf 14027448525)) (node (lf 8523735087) (lf 1062924286232985608) (lf 8523735087) (lf 8523735087))) (node (node (lf 102815008776339) (lf 9150296708473952649232) (lf 90167873224740) (lf 102815008776339)) (node (lf 12550824091) (lf 9372080983420424912926) (lf 12550824091) (lf 12550824091)) (node (lf 999917328870719638) (lf 747686059164614682) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204578660539) (lf 137448483930126) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 99517145063557) (lf 7895963151853741735960) (lf 107760059269188) (lf 99517145063557)) (node (lf 1548449) (lf 9150503894947532996662) (lf 1548449) (lf 1548449)) (node (lf 16980353243) (lf 1157554858552557618) (lf 16980353243) (lf 16980353243)) (node (lf 3293453) (lf 84672461881366) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p38741 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc5406c801500220284134827122f90c4630c84c30ad20e741f385ed02c2011402181b110a60c4418a82ff032a063c07081e301b2005400880010c7623a43eb88131226047c2ad86910d2e13542d885b50d8d135630984d5117222ec45e87f70fda1fc446d88d7126a192c3dc855d0ee216da31dc569073a0f9c30c80150026078c06f8045008606c442986410c7611dc36646c7814209a436392b9001a041422991608d8f0e048c0463b802a004c0f180df008a010c429864101c2005c34888b08ad318642f680150026078c06f8045008606c4429864106220c0c0c791c5042a067c3fb8835107222e446987ed0fe221fc45a92bf0f96191431d8045008606c4429831501b2005c00a80110006000436580c9100220143eb87df11d2205c08f86970d8e15a42d888268d971f2c322863b008a010c0d880e101b2005c00980150022245c48d87d711d21b2c050826904e236e248dc853062a0004409811f0d221a5c2b485b109a9245e23b849c8c33005400981e301be011402181b110a619040c780e101b2005c008800300021864064880110061f5c3ed88e91052229c0b8847f071e1a4448d48278142028c134827122ae12b48b646198986005400981e301be011402181b110a619040c780d9002e004400180010c320e3c1ce8171104e20a43eb87db11d2205408f855b0d2e452c050826904e2458c95d844d8826113230cc0150026078c06f8045008606c4429864106220c0c0ca80e1002e000c00091c5042a1fdc43c88b912624ad448b8171105220b43ed87e3102a22ac08f86190d221a5c26a847d0bee12840cf88b511f220e248bc01303c6037c022804310a608543fb8931117221e41818311238a0ad40c780e101b20d8c348885306220c54008800300024adc3b78917123a1f6c3f188151156047c30c869709aa028c248847ca56f1f1430f87b8a56b214c188830300064ad40b888270fae23a434891510d8d4ad64298311056a0d8c348885306220c0c18a800122a21b1c47487d71026244c08f876f0c32474e3e287b8842b20cc43e8214a38b1f1c2fc83ef033e21fc8bdc927106945463e587051b4f0fbc47b88f9110519061cc825d10b6217c3f687f110fe20e410ac641257d06560c781b10086037c07081e301b2005c00980150022000c00092c1032a09ec05d82150616047440988150fae1f6c4748867114e0af41ad816108fe246e48d80a104d209c48bd491b92361f1c3e586c6842b063c02181e301b208541ce8011002a005c06c91511b4e000c051849108f64adc452514d800605c441687e3115611fa6d3c0a1014609a48a484ad229908560088015002e063c8a88da70026000c0008215023a204c40a87d70fb623a4453891b118f231c23d491b916217e40cf883510721fb43f888f3116a1c1424e86c891631b3436385f7093a1c1445986c5924e23ca223c8c31206246a0cac1b12582063c021804501b20054008800310a60c2c6d386c5071e0e740ca844702e222c48a8c0a104d209c48a848b180220364022804310a60c2c070800300021a4434b88b1019220043eb88e922971b34463c491014522c600b8013002a004400084c30c26231c2ad811f10261f5c47486cd08ee127426a91cd1161231e05082692292452c20884610899111e022804310a60c2c06c80150022000c000882710521f5c3ed88e910062054064811f0986111c2ad80a10146231c24886cc9b4f369c454c26901411b1602280430362214c18a830b2582063c06f80e103c6036400b8013002a00440018001257e21f443f88830fee1fb43f888d3106a23dc0cf86370c7a17b42f985f70bf21a5c36291c523a611f445388a90fb61f7c40a88c3256a047a362c0010d8a1b3408f88e9122a204a8e9d1d301414b060c780d90022095c05052bf86060c441f752bd8d1219da95dc46122ad473649988b8918f231c480c41308a5231e8e6827322951ca646387290fce240295cc2d70e2e42b28e2c0a3095a12cc8e251d3a3a609cc8a652b78fae23a436652b58a3215a2362c6910d2e1c142b486c50a3223a448a88bea56721bc43887ed0fde21fc41b83ef0c8319040cf48538002085c08e8853103323bc40c52b18cb6194c20683f90302177407f81d4a55f196c329810502021772956c6650cb6003c01192ab803e1302954c40b080200a40138274a54f1994206840b012e03d2952d27508fd1f763ee8006a54749cc41547e5800e1f9c3f252a1836205c40648829253f2464401529d8e1e1cea94dc023001d4a6648188a8909f19ec73347eb8fd6213a944c7d30f9e4a2294bd265117d4a363e987cf25194966003925903ed4a56390871f25270aec9428518a5232364463528f91de2312946c26b0dd54a2e23086a2a51312ac37452878a360af4942c8c711b221aa941ce6f0a723882940c027001d49fe330865b0052156293ec30b1aed49ee4328847922a211a93cc2e105751fee48a87fa90d323bc434527788fa49d600388a924e7240c3ee5271803a07ca937c7d10f9e0bbc39e526da4ce108a935c8d9115949a624a847ca4cf2294932c9151115498e07680d4a4c310a425d525f81fa003a92ec1f524b7001c92cc847122a1f5244cc9191131495e6cb8e390b62393292ac6730ce215c429852538d2a1a447344c7f8d821b0c63f485192322142928c55b0a29) (ReplayFast.packedGroup 6 0x2334485885c918f0ea415488c703f2027c6d590738d32110208ec03f002a004c00b81e301c2037c0228043008e05540d88195117607444ec89cd136600444e9811d25c20e241d683b1139e27a445b92dd13b6182c97189df0e4a41cc818903d08564b7a839c20f0d161a2483952e3885240c42ac8689041d4b860f381a9081e182c30682a913b627a44e78397116d4b7e3508744a5bb16042ca85a10b3627844f389df067a1c8c2f8825c916f17d436184a184c2128443088e5116d4b6e1f791d325b321f496ac9331261047600a800300021f0c3e687cf0fa227ac4f489e7072e1c8419e82e710de1fb443f83ef07760f040b5811d10524b4e48c8814a59f1f0c3e687cf0fa227ac4f489e707864afe1cb833d0ee31c843b841d1807e010c0aa81951176042405681e503a2074c1ea83f10c9a18cc0d48870a567287405d8a609b8f088412144b78e961d5454342e387160cd415b83ef096e0b8a58ac92710dd2c4e51680bb15012c4650c80bb14852c3e50b80bb146521c64dc80bb13891dc617383ef096f21bc493887e84bb1f242a088cb0fda2374483864b0ace1d620cac1b102aa0424021804501be078c0568013002a1dc43b2819506660fcc1fd8b8f096e27341a6834713a627541ca92bb11d20e1c15a82e310e24acc3f783bd10ba274412e8935848a273a25bc3fb07e60ccc1a7835306924afc58b8b1516260e1c1ca82b505c621c495987ef077a2174588825d048a2c3a0cac1950362042402180450026005401f89351176273425b92ce9a771464415c17111861cde481882a896f00fc0218109126a06c40238011002a004c00b81e3008a1dc445d89d9139a065406f84b707660fc41fa92d51b8e090c69d82fd05e61a8438e832113ce275419c92d30622277c39b89e89b8f03640f181b1021224d445d89cd13b2063c0fc80ab139e371c1cc89df0be6067c96bc8390fe2217c12e52d5802a004c0f180df008601144e6804713b20fe41f883b30eca274c1ca86a113ce0cf418892b305ce27a438e87230f5618144ef52d38b1217cc2a088cb119a1fb43f78907106e1d741f1819ea5970cf48e244b7807e010c49a818f096d36ae6d68dab081d12de0218045139a1d9406c8017002a00444549031096e09b405044b79a7234f420782a9056202ac4e789e5096e12e481c87ad25954b4633e843e8ee306540d881550212011c0218045015a004c00a803f0ee24b441f98b8f25a6273478d822f1e394b4e20281091b914b463b881950362042402180450026005401f893522ae2734967cf1b259b08cc78e52cb8d7e27a2964c69f13c94b1e1bb83210e2e0b5a0a5c1090295452e8a58f1aa58b1a844f3494b9e423c6c345820e918f0aa41d381f919ba336c20748bb8212455a3b8c18f0362055408480470086011406f81e301b202b40098015007e00443b8894b0142028c45d833307e60fec2038b8f258a27341a6834713a627541ca92bb11d2091413889d1077a0c4495989e905ce1c7446352bb872a4aea962c4051b930d4c48b48bb81b2063c05080ad126a22ec1fa83f7029627344ec826904860a1434f88b1044227941e983c713d6095437d86b72301371e2148233208922ee006815504c609b413488bb2586276434c8dc70d6e19dc38a81069b8f371c6e4840ea58707a43f18661081d36e60cf82e7106e242c438494b8ee2063c0d881550212010c02280d9015a005401f8011014209a46dc83f3171e252c4e6834713aa40bc187903e92970d4c4a5800e9b7324d48ab8939001d24d60aa80ad03ca07440aa893502c236e2960c1f9074e0bd295fc38f06660d3c1a9834916262c5495dc2b7076a4ad695982e2a2f31abc8b6c6790ced458e1d391618552103a8abc1e90295452e33f820e9b730fdc05681d307aa193c31486330fc6289c05d8a7a971f07940e8493587ee02b40e983cb07aa193c31987e31237294c05d8a1a922f2c64489c5a3029923a658b835313ad235e41d83ef0fe62212469cd3f1a82103a463c6090f5d22f65038803171d22ee45d81d1081e273433087e2917707940f489cc9173104c00748b1964a200c4e84771831e06c406c8017002a004405080a304d2124482090310ad212b413b90352076133c3b846758cea003a413c6830ced204e38b8676900707a42d181508fc707a40a847b98822003a3b8c00300021dbe064847b0d97200c48c88a68d8f0044007464188fa18ee94c88c28c33236448f45b78d6e19da0cac195002613563488f2886c71ae433b4311873a4712181c903100909e613b8568842b105435c848e832b010c0d88695031e037c0f180d9032a0c4413b827b04f202ec26a85b706c6004c0018001229a11fc1c788a711561f6c3f18815123a047c08e8303042a47143fb876f12621f1430d87b886c70ad402181e300060d8c23f455d8abe157432543638026000c00088a711561f6c3f18815105a0d8a2dbc5b10b6a036400a8011014209a42db856922f2105c00745698d6e15a21b1c171023a0e3c1b18215126621e22dbc105206d13560c78017002a004405080a304d213548b745698702095226ac4ad22b10c462b4839d07ce005400981e301be011402181b110a619040c780e101b2005c008800300020c44064880110061f5c3ed88e9114e1a44463818f1162209a188c1b1031e0c44022804310a6)) (q (ReplayFast.packedGroup 6 0xf541e883cb07f20ecc40a81e5023a011c021804501be078c009853f13ee26d450489f513e627bc3e2838f0176065c4fd8833106a18cc28087f70fda21e443f83ef06720c0450283650b421db43b48669140217fc503453f8cea0f641ea83d107960fe41f883b3102a079408e8109008e010c06f81e3015a004c5458a5b1e4a18cc29f81d29e4b0f641ea83d107960ecc9784a5b938229bc5288a3f0f8a0e3c0cb8833106a1fdc3f6887910fe0fbc19c830114d60d943b2876d0ed2299c53687310bfe1eaa29fc04301b2004c00891610b2a296c0808103257214fc7968f251e3e15941878a4694b7166c06c801700260054008818b11721404273853f082a12047908a5b1e354586280866901b2005c009801122c2040417981f90466028426ac4d51e394bc60f18b1125662c4c48d88710f8a0e3c0cb88350fda21fc1f7833925df1a8495dca7d017628a2545c67507b20f541e883cb102a011c02180df03c602b4009801515164ba431992baa5d34bbc537453f8a7e028a95cc45f04424ae296bc45f09cd4b2e20a848101463c6c79081fd08814aee28082212572118427652b9802e41148e2c69520e945860c585fd014626ea545c1e31622246c4388b0f11770cd495d4675902a079408480470086011406f80e103c603640568017002600540088b8f03b2193432986290c5e18cc31a88bb02e605d433a83a9081e2a2c4fb8a09140227fc4fd87c50fb602ec4fe89ef05420a9c0d68a03014a1be4214907095170ea4207810905464acc545914b846a0cba545c2a312362c4c1d48b110d4212dc52c82f3045a4194185905294b30b5c95c87130e2e1db43b487ab151519d633a893b001d19d652c81e322960a8c587891b05c62c44195867505a9452e20781a113771ee479048bb821202b40f281d90c6a18bc31486530c9a183c40a811d0086011407081e3002e004c45d89bb136a282450089ff0f8a17b43ed819913fa20cc41a87f70fda235446e864b0aba16142dc8a050eca1db43b3873313ea281c1cf87aa94b31f1451c86a114dd26ee00880150026037c0218109023a205445d8a59015a2e3c0f281d90ca618cc31486510c9e193400b89ba94b7080422049bba2c6078c4dd9163081e0364050818b001a040c7908f1b04020bc42a9844104a6085435984be91af078c58988711622065c1e0830111ad296605681e503b218cc32981e3073e103c15489bb854621c44dd89bd87324b5c0cb49bb941602ec50848bb821202b40f281d90c6a18bc314860f102a04740238043008a037c07081e3002e004c00a801125e228e44dd89f1136a281450089ff072a22ea4ddc043102a042405681e503b218d400880150026005c07080df008a011c08e92f1147218bc31486530c1e2e3c0f180d925d24bd408089bd137528e63e287c9151d26f6084832a937728dc8b0838913760ebc51c82e3149e292c4de8a4d07764b2a51cc9bf14b228f452e8a5b067a0f048e24a378142452a4ddca37137628d451c88bb8bda065c2c288baa5ef1fd447352f580220054009801701b202b40848b8f03ca076432992e90c52062a978c109015a07940ec86350c5e18a4329864d0c1e078c97889f1136a282450089ff072a065c3e285ed106620d43ed87f70fda27f446a88dd0aba16e43b2876d0ece27d450383a525e71cbc3d552f1815a07940ec86350c6618a43298b8f03c60364974818b02021a849598a6f25da4bbe3e292eaa5db086419352eb947e28c41718a50a5d307944a582a90742103a4a5c0a1129520560f28109015a00fc40a83f303b2193c0a652c98fde24226e4c1991177192c41a892711b920560f2814a8fb7179c45d431391ae065a0cac92710b5047608480470086011406f80e103c602b400b8015000600040aa81b1032a04741f983fb080a2e3c18989b3139a0d341a3835513a627544f387c905c605ac41487db102a047c0d485e58bca180430389e313be22ee30892e887cf10a405242e3876a0b8a189c405021200fc6e441d18f920b9c43787ed10fe241c1f783130eb104760ca81b102aa011c021804501be038400b8013002a00fc00888bb03a226cc49c89cd13b2079c08e83f107ce06a4303860b0c1a277c4ed89e925c207e44e7839b25914b8681882fd0cf61102964c4a1259114fe28384ec893b079c305809f03550f9e08e83f10362010c01f8013002e078c07080df02aa065445d81d11366079c4e981a90bca1804303860b0c1a278c4ef89db13d20f9c3e3872525c21dac3cf892912561fbc3f888cd116a14fc2d8849ca5d3160c289864b0a764b9e46e92e5924e232a970c3b3000600044eb816b078e0f3441489d513d61f6c19a87c5102a0fbc08f88850b06186c471c7f311c6192a459c3c925c2275a1f3c5ef023a0ecc0e8803f0026005c0f180e10086011c0d8819511760424001800107ce0e2c4eb816b078e0f341e4882913aa27ac45887db0176205408f85830c361d5432588db11ba1fdc3f6893111661ed424e85b522990f6e31883daa5c30ecc1e783d713aa27ac96fc7c505c504760d88043007e0054009801701c2037c022804702aa065445d81d11366079c4ec89cd1272004408e83a90352181c305860d118e276c4f489cf1b570e6c45b44a18bde1b04250485d8f9e1f443e989e913ce27942f8839b0e3e162435f854104c2) (q (ReplayFast.packedGroup 6 0x200c4e689fb09ce1404051855d13e222ec1fb83f907920f3c0c489f30c4a17f408d86690b2a27fa45dc01101420e9c15080151295214e38786768abb26d400980150aba0f241e789f5117627ca2aec01101420a840518a5d13f5139e0848d35202e34dc80e868b041a082c15083a7081e0f3c4f9811b13fe1654315844b0af90f360e6811d0212011c02180df03c6036400980150aba24c41e689d9138202dc0de8a1d09ce334478d8ccf10a60fc450c4853854626f420782671419139e4a0801500220284007810109ce4b2c52c44e79382004c00a92b3048a4bb45188a51117628fa1e6c9310aba073402180d9015a005c009801500220f3495a83f707f24b2c7908f1b0402214c58781890792139a429c3cd002203640e68931256a4b2c2ae8109008e010c01f88710792061400980151e3600fc02180470212073443883cf04ee011408088531e3d4b2e1f880a103f20bcc1ba92bb8202061295cc6250cd14ad61e6855d039a0424023804301b2004c00a803f00224ad495980a119a2333c43892b90546103a95cc03f0086011c08481cd0aba4ad44388277079a0054009801101b24acc0508f1b008a0bac78f92ed10a7214c966487190e22882959c2a925654ad61e68931039a036405680170026005400892b50552028411d8f1aa56b4acc0508cd11e423c6c6678201081e0e7c0c48b0f882214043128b0f11ae19a4240859b08814ace0fc83a71515455e311866899cb3394673840e9623194c32a840e946f10a430184bc879b24c42ae81cd0086037c0f180d9015a005c009801500220f340069157146e0fdc1fc83c9079e06248b080b9138a14043128b1301463c8478d868b08822c3c5884b138c4a14047924a37a2ae004400a8013002e03642ae8931079a28dc1548101001a0734084804301be078c05692ed256633447908f1b199e1a2c20783a10312458458780b9138a140458952b38022010c06f81e301b202b400980150146141c122818922c202e479e89c5938a28cc52988bb148545864d989d513ae22ec4e95157802200fc00a8013002e03642ae8931079a28dc00681cd0212011c02180ad10e22884280916107ee0fe48ab8f211e36139c34592b2962718945895157815a036408481cd126200442ae803f0086011c4388a210a02028c8ab80d9079a00440568109039a24c42ae800d007e00540098a370086011c4388a2106f2458628082a9002e004c00a801122c233447908f1b199e1a2c20783a1256706243128b0f16272c4c46b51618a020aa400880a314bb29748abc1891e7b1894792c48109d5297600a80110742252e4548a8a90e302ec05c88b0879b00442ae8931039a047402180df002e004c00a8a5d079a0f240c244e786ea0f1c78f88d50616088478e43cd87f20fdc06c80ad030e06144a583cd10e2140445c862509ce170c589d2cb1623166c334487190e21f145894a5d802224c40e680170026005452e4b0f8bf617f42204a5d81b206144a583a105522a2c52e8cd1199e103a545cd3d1a72103a52ec0d91151296e28388b90c4a12042734a5987ae0f241e792e89443277405b8a20947721fc1f74a1987ae0f241e78a5b25d1214e18588530172290a503c11b148521c61d981e310e22c3c1ca8197106a1fb443f83ef067a4bba498c11d00260054008881491af140496b866891ab275405b8a18902b036480b88a91e311576084803f22ad0d96881841125a2440a180c411087d073608e8109008e010c02280df01c2078c05680170026005401f801103ca20540e6833307e62e3c0ec860f0c5218bc31a830102ea05cc1b289f7141228044ff89f50f8a0eec3b6855d06960d1450289f10e920e2c33ac7b50b734b641f7455d94121f144ff87db13fa1db41dd89f30eaa0b8c3da89f112620d443fb8a0520ea236c2c284290c9617a44fc436583c60d341a392e9001e19443278411082611ca180c109015a07941f981d90c6a18bc314864d0c1e101c1fd81e3060226d45048a0113fe1f142f687db033227f441988350fee1fb446a88dd0c9615742c285b9140a1d943b392f3140d0c0608480ad03ca0fcc0ec86350c6618bc3148b8f0666078c06c834d068e0d5451c8301068e0d5451c834d06ca05fc51b867511ae12dc52387491495235e81f82691e5919d651d8a5d05c6293a1b2c34d031609144a5430183c62c4c4388b0f16220e541e088d72569073640a81e50212010c02280ad002219d41ea8301039a24ec4f780bb13f618cc0e98173001d0736180867507b20f541e883cb07f20fc41d9881503ca0424023804301be03840f180ad002e004c00a8011039a18cc0e9817302ee0d944a08a6f14a2287451f92e914ce1f143b6861512362a2c33485811e4a29ac3a5833914b21ed449887f710fa24141f78759071a1c749608a0c9e4b16742cb8a630fb62992545c6150f8a140c53486fb0f6e26ee49887f711e21c1248dc6070c16068c21d8f2086cb140445c84ec839b0c0433a83f103ca0d9432681cd03510d9602188150cea0f5400a81e301be0f2c48d83d116220f6458987c505c62c3c02392b306020fe40f2810901b202b400b80130022074c0b983650b2a168425b88791376027c12649bb9e7a07e4126436596262c4406c86a106ca4aec283874b10f340fc796853f83f202921b2c669034626ea180c67507b2) (ReplayFast.packedGroup 6 0x29fc53b885d8b122172401c8030fa21f344588a47151212dc6b148b18fa21f3408d8a4f137a292a3efca4502362a0a1f3c3f919a2352495983e68eb70a8c1d481e7081e0f5c1e483cf0d4228e43ef85b91502294c5218a7d0e960ce44638a770b1224c453d86010c4619a42838a710bde192c3ad88de8fbf0ea40f382a3081e0f5c1e483cf0d4228e445985010ee21f7c4388a47150e2a2452a8a83150a162425b893090e3046c52287db14911f7e1d481e70c0e06a40d6818d02021f7a1edc1bf016e04240f180d9015a21c449e85b9144a046c46a88b11446160c1ed87c30f9e1f445158a2910bb1c7c2f8864b25ce15021edc5010ee2289c3ed87c90d4228a21d9c1e301b202b41ed880313aa0ecc32b85950b42166c4f089e713be1f243a787db10ba278a1d9c80313aa0ecc4ee85b913c21a844f3874f1ac627544f089e70e9e1f24280877113c61f6c46389de8767200c4ea83b30f861f343e887d313d6279c4f2861f07821d2c37c89bb23a50ece40189d505460ea40f3840f07660f5c1e489eb13ae187c4dc86a113ce1d2c46389df0b1226d449889e30c02455a498c7c50bce1db432589310f6926e61d481e70546103c1eb89eb0f8a200c4ea89e10eaa231c4ef87db13c6180442ec85d0f7241d24dac61f0f8a141c28589db13ca17bc37c864b23a624c696a88da918f41d4214887887b724e40f180d9015a21c41ed86570b2a16842cd89e113ce277c3e487db13c622ee007885d8752079c0bd81a887b7140449c85b913c20f6c35089e70f9222c44ef87db13c61dc41fc885d118e273a458c3a903ce181c0d481ad001e0b043efc10305e615440fc83e687b716e44f089d50d42279c3a78d6313aa16e44f086a113ce1d3c3e485010752079c3b889e30fb6277c30383db035a4acc052842920e91dc60f389b487b714040f386070cd21bec1ed43cd802200fc00a801701c2037c0218047039a0c4c0a5811d03c602b41e681bd037e02e43ef87710b0219842ca85a10b3622c445988030546079c4988a47150e2a0c19a87c90e460b8c0e88a55071222ea498c11b149629143e4833d0e461f6c12e8a490bde2c4c52048b394f2200c5034771854622cc3b885010d4216e440181e71262291c54387c905c629541d183c9081e1f34544874b1ac524c608d8a4b126226e43e68a4f137b1d246b149b983ce103c1eb83c9149e28f43a48675149226d630092b892630cf43e4838907620fbc526887f0e421fb443782e68ee30a8c0f3880314860cd449886a114fa1f241718a530746103c3e7877114fd24c61eb83c915024b7c52948b3946616e4458ca35023628bc401c3cf10051f7e05b81e70212078c0568871142e14043ef85810c9e195c33085950b42166c5128a2914461f2419e87230fb6097451385f10bde28ac50f848111ae12f425d809f0dc2296c107881782f6440a3efc501016e06fc0de81e3015a1a8451487c9067a16e4512811b11aa205c3ef87cf14561dc61cb87708fbf079c3ef8668902f18043038a270fb6288a3efc585067a1f243128631144e28b43a48675143615741548a0b07260fbc440875b8fde24243ad4675867a1f2433a45b98a0218ac22584ec879b004401f8015002e038406f8043008e0734189814b03c602b44e983cd04ee0a8c459880313aa4b1418981e7039a010c06f81e3002a000c00087c9067a0b8c2dc89d701920e8c402840f0fbe1f3c40b89e9023e0e5c390858503a1200e15185e584320a322dcc33d0f92079c17189d70746103c3e687cf0fa627ac4f489e507821d2c1cb86f90b724ada1e6c9d303ce04240f180ad10e222c41e685810cae16542d0859b25ba27844f389df13d21f2419e87230fb60ec412e89e3035217bc0bd8a5b13b50f364e992cf0a0224e40f383bd13c2179435089e70f920f322f2c939077a27844e989d50d42279c3e482e313ae179437dc3a30a02079c0d4817911721ee4239460f893a276a1e6c3cd0bca19a21e6c33d0f92183c312863113c627ac3a483c3079a15744eb867587161db433a455d83ce0e8c1e3840e879b0f0c19e87c905520ac44e789e507261bec96d43bd8a02079c315844b0cd211cc303860b20e5052e0f3814a8627073408e80470086011406f81e300260f341998313077a27dc58c8ab1069e0d5c0de8b810aba2e321dec333069a0d4c1aa8a3113b227044018a6a86270f3419981cd023a010c02280df03c6004c01f83bd126227344da80b7037a27bc4a58313071e0e644fa824513d9252e3e487cb140a1a6c5014931880a244e0848912902b19fc10643bd879a101c2028333039a047402180df03c602b400b8013002a00441a6834706a60d5440a83bd12963c8478d868b041e09140c4893122c1252e1a98347069a101c20281e301b202b405080a311520914818818922c210ac498c0b9161e27121dec1e311aa24c405b83bd1366274c2ae89e6926327444dc8a171452200e0de855d872a1f2418944e7817602e44e843cd839a047408480470086011407081e3002600fc1e684e713ee2c6455887e3037e16042cf85a517122e342f987c91b91139e1e681cd023a0424021804501be078c06c80ad002e004c00a803f0022200c4e680b7017227bc4fd84e70aba33447908f1b199e1a2c106820b161e0e9c150818911770f24207455d8022005400b803f0212)))) (q (q (ReplayFast.packedGroup 6 0x1f0c332865b0ca61c1c27a84f109fa30046028997098203b4276429d853a0a7c5c28061132d22f6330840d080e054a45dc4a10f9a1f4c60987cf183210a460086bd08de32f245bc29f10f313f407544a18cf21acc3e687d1182e1f4c3e786610cb61ba425088790b1216346058bf708521542459c29f09fa1c1a458c3970f4521e625087d30f9e1acc37486eb0f9a196c206840110f222c456c809f035922c635d87cd0fa2305c3e98c130f9e30643e18661081a101c2fc839d0f4621c449283e906820d0c3f68b85149e23cc0a9870700c613e45fb48798f9a1f4460b87cf1832198432d871d0e3e154c6054871873a17e43ae87a310bb241c40bc9271249200e332840d0816025c07c47df8e3e16242f8875d0a7a4b9448344a189421f6e3e887d30d491dc6426875b91b2224a250c7d30f9e1acc37587cd0fa2305c60c8951080e1d6c33b8719258212823adc7110ced1bee3fa88248ceb027c1de460f80b6003a2dcc5f9073a06722c0c1f90d4912de3e887d30d4512865eb83e78e42357a1edc101001d0f363468e66877b196c206840103590e2638b838302020b5a199c07708f50c4e344871324dd0b8e28d825d800e231447787e08403071c0c341d18ae224020e6c103001d06fe3e987d1003a07cc11186a4829b1f4c3e786b30dd1052e15481f91b8d047615481f9048503860708391071a2afa070cab707362ba2023c3f90ca6075a022c0470086011406f80e103c602b400b8015007e004408e81cd0626079c0a58333080e05340e889cd13ee06f40df80b913f6252c280820113fa0e242c0864f0cae16542d089ff140a046c3ed89f314020d144f8872304ba17bc4fc848111ae12f404f8207102e296a100c5011276101c0f386070b3619a43b886310c56280450489ff023627cc1a58345140a27c43a48675079a27d20e8c14d0666078c056834d068e0d5410083db037a06fc05c82e3128228fc5188a6b0f924bac0bc83e714c6162439181d1072e29b430683bc87cf181c1dec3fb0727079c0d442e386aa0d1c1a68333077a0f9c17185b90fbe291c51a8a870b121c8c0e8839314260e2c1228a5485c70d541a3834d066628cc5218a7d14ee1f242c4872305c607445298393048a28421f3c55b02361f7c5218a2f14961624391825d0a021f242f788711e7a29021dec355068e0d341fd83e7094216e44a28a47146a2a1c3e482e3077a2952250c355068e0d341fd89431466290c53e87c905c60ef452943e78b36181c1aa8347069a101c1fd81e70236290c49f8a2f149614043b88669149218c452787490cea0ef451e43db86aa0d1c1a6833303c6274c4ea89e70f920b8c47483db13be162439181d1072624d21edc939079b0fec1dec60706cb079c0d4817982f2003a100c347029a02b427388d51442080405b811b143a16e45124201829a139c510834711aa0d541a6840707f60ccc0f189d913a6279c3e482e311d208044ef85890e4607441c989cf06ca16544f087db04ba278c2f7817d0c1d0d962808939077a1dc44f087db13c508062738a210c0e166c37d414d83ce04241a9834906ca08045c1811b171616640a6436586a6079c08489168403079c489414b8626073408480470086011406f80e103c6036405680170026005401f80110402052c4e689f7016e06f40df80b913de27ec1b283cd0f861f3c3e888bd140a0f6c42e89fc87b71f4c5018cd11a7a35243458429041627e413986bd1aad0f3649d894b079a27f41c486570b2a27fc3ed88bb14010f361d4850103ce181c2cd8669035a18ac4ff811b13e60f3c20782a1014a10a481883b38cfe082a1b2c10913e20d943e187cf0fa222f495f8a0486cb27c44fb850112960d944fe83890b02193c2ca85a113fe28143ed833d0e46280412e85ef1e4a27e21c4c9fd0a0224ec3b8838914021f6c4ff436593ee166c1b243898a02079c315844b0cd211cc305867d08810d964fb850103ce042430386690c5627fc08d89f3079e0d9420782a10c0e079c97180a503590d9630389f707120eb41d889ed117a22dc97189f884030c4c0f381cd023a011c02180df01c2078c06c80ad002e004c00a803f0022052c1d9894113b202dc0de81bf0172287453082a3079a0ea41b2840f04020f5c1e483cf0b02195c5378a51147e046c53285930b2e298c535874b126222ec53343658fa629a43e78a6d07f233446a492b3141a029435f84b91aad08061d482a31282079c20783d707920f3c5378a51147e046c532862b040229ac3a583db14c616244988a6706ca1dc21edc3a903ce181c33481ad09fe02940fc82fd20621ce421e420194a20ea40f3894107b6298c100891b0cd20d9628184ff14d2297c1b28a0d03f24b821b2c38d094108061b28201087e40721edc7330ec50f3615181e7146229641e6840f0f861f3c3e88a6d257e29aa1e6ca5905460e8c1d88a6d0f8e179497543b3802200fc00a8013002e038406f8043008e0734189814b03ce04240f180d9015a0f341d483b3037a06fc05c83db0b02195c33085950b42166c1f382a31166103c1eb83c9079e1f7c3ad8a471512295425b8931150a2c4c43c475b87ae0f3c51c811b10e2293c5258b130e9221e21f3c0b703c624f45128a2914461f243ed88bb144d0f6e05c81bf037a078c06c80ad07b61d6c3e187cf0fa20f9c40185b914fa) (ReplayFast.packedGroup 6 0x1f343328661081a102c203808d01f226a40248304811b1f443e68c5d0682088c01f80ab0f9e317c3e98c590f86198420684070802054c53a86a50b22012433d89a905fa023c0468be1175a2bdc39086bf10e102ae055802505ce0ecc40a82e70fa21f4c49d481585ce02ac012881485cf02ac03d81ed0f9a1f443e78c5f0fa631643e182e7187213e429f8bad03fa1a8a362c7d10f9e198432d873d0e7e1c442a8453f85321afc1cd82610e0e1b1442d42e7815601ec0f687cd0f9e317c3e98c590a7e00fc03089a903c60a7c27e80eb10121fb442d82e717c207e45d686bf07360982173c7cd0a7e018c53a806113521f4462e87cf18be1c84173453f815600943e689550fa231743e78c5f0cc2196c20384010a7e1c74390871f17c2312c4a5c553128b0bdc4a0c105001d14fe055802500f607b43e887cd18ba1f3c62f853f1352250457b80a90bf20e740fc8be1067a250e0ef8db8928302ac48687cd0f9e317c3e98c59012621be5d686bf1aad14fe055802501b214fc3e68661081a101c5f0830505cf1f443e68c5d0b220cf43e78c5f072e1f4c62c84fd053e078c055807b03da1f0c329840d07f20b9c43787ed1012207443f80e702860fbc0568109037a07645b2493f8cca1034205806101f102ae3e6867f0fa21f4c32d840d080206b457b80ab0d490c160a98a7481571f341828be1121a1f3c62f87d318b21994206840b03f207fc11f8bad01f202ac4d4493d8cfe1f4c3e882330d491d3649f8de2860b1f443e68c5d067a1f3c62f83970cfe1f4c62c8665081a102c20383f9127a0c4c352823f046603e419489a9053a078c14f84fd0e9a382c6f78691060a454249ec7cd0f9e317c3e88c5d0e4224f249fc329061a0a7249ec67f0fa61f4435282331bd61a44733493b840a1a9249cc423124f1dc40f9491b8fa21f3462e87cf18be101c200871d0e420bf45f04913906a249c40e48f78fe223da379c71d05f91bbe379866b0ddd243633c814c91e7102c200800f0406227e00f82748157063c12b86bf010602ac679489d8fa61f4435280630d451d1647c889e8e7f1d14336873e90f319e435146ad804a003a250c01f001d116e010800e853b1f4c3e887cf0f9a1f0c330865b1832304c60b829d17ee13e42c6891b12261ab45d082990d7e1c1c47a87ef113a1284486845a8943128403d87cd1272293c14e8bf70cca1034205803f009603e44cb44a18f9a1f4c609829d17ee13e43e88c170f9e30643568ba10d7e1f0c14c870711e61fb442d8913094239743908bd70736101c200826103da0bf2356c7cd12261f4460b829d0f9e3064203840110f21c845eb82fd0fa61f4410281f90d59243620c855890f31f343e88c171272293c1a189130fa6304c14e8bf70b1a13e425087cf18321f0c332865b1cba1d7435e890d18021fc444f893b08b621e420c84c092771f3449c8a4f053a2fdc01f804b1006265a49cc9131abe24e4489891b09421f343e88c170f9e30644a886610cb6101c200872117ae156417b92a9126124e6489891b0f9a1f4c60987d1182e12843e78c190cc2196c206840708022e8435f8e5d0e422f5c2ac82fd02a619f40118935847e082a489c7d30fa20a74489487980f61f343e98c130fa2305c14e8bf70b1a13e43e183430eba24243f7887903c2202c56c8093132e0a7c075487980f61f343e98c130fa2305c14e8bf70b1a1f3c60c87c310e221e435e8997012e3002498c661081a101c92f814e92371f343e88c17053a1f3c60c8c0b0e3e357c48bc7d30fa2244e33d86a291d31f443e7840708021a1c3a2873b08821c4c01482f291af07e417e429d8f9a1f4c60987cf18320a7460086bd0942355a46ac5710275231604e800e917703ec00744f5802e108a14ec4a11aae0a7401f84a10f9a1f4c60987cf18321994330865b0d7e23545d08803132e13d4260807b013e2b6445d8c0b11ae231443c48d7853a00fc3e687d1182e198420684070b22235a43cc7cf0f9a30641ce85f90fa6304c27e829f03c61f4460b87c3081a21e245dc7cf0f9a30641ce85f90fa6304c27e829f03c61f4460b87c3081a1c7c2c488798eba241c48487ed0fde20d440588df033a039c3258155037202b40238b4289eb1f343e78c1911aa1f4460b87c3083210a4605871f0b1217c43ae89070fda232c2a0429d89421f343e98c130f9e3064332865b09ea1afc35e8ba11802235414e88bb098201ec04b809f132e2b640f1829f0bf20e7443c88090fda20d40cf48d58f9a1f4460b8661081a101c1a188d511af054c527429d8f9a1f4460b8c0b0b121f3c60c871f0fa6304c27a86bd18021afc5d084a10f86102c200875d12121fbc405829d1006330c4cb867b053e1d1443c88c78b0209d214ec7cd0fa2305c60585890f9e306438f87c30eba24243f7880b0fa6304c27a86bd18021afc5d084a10cca196c14e887908de130243cc07b012e265c0f1887889eb12843e687d1182e1f4c60987cf18321f0c65e846b08de0a7427a88f50fde242446a88c718161c7c2c4875c918f1f343e88c17094232f446a846b08de1f4c609829d09ea23d43f788571c56231c2c88a4f00c62e1434b822891ab0d041a18b8500c6293a463c4a1197a11ac23787cd0fa6304c14e84f511ea1fbc48487d1182e1f0c330865b0eba231638e855889eb12843e687d31826)) (q (ReplayFast.packedGroup 6 0x241c48485510fda1fbc41a8881076a0b5c2dc88d503a916e63e687d310ee2a340f0807b0f9e322c0aa81750b722c221dac9df0f9a1f443e98c8910ee2a341a181e10f9e322c3e182bf043230d45e78391076e0fbc148828f135e023c5db431b86121c4c3e887cf13710c263e987cd0f9e322c4ac87d11912101c20083f906120cac097800f004a009c1798bed0e42357c33d86c486130a744ef87cd0fa21f4c6448877151a0d0c2c881e100f61f3c64589590cb6103420384010636003c01280271ac60bcc3a78bed18f21c841da8109061206a44f8cb090bf2273c4898142861304243e787cd0fa6322c20089590636003c203802505e62fb41cb8d63003e1f446448877151a0d0c2c881e10f861994206840b038e03dc4d781431a8a3414652881f0612037c3f789ed91020fba1dac6610ca610341fc81d90afa087c11080cf089e1a643628d5e86371f343e887d319121984329840d07f20c6c3a78c79026215e408181d486371f343e98877151a1984329831b01f6040c6bb857913f90c6e329840d07f2075408489df04221f343e887d3191221dc54683430b221f3c64587c30cb6103420083f913da06a438e8b090eb217e41ce8905120e1fdc3f68873124a0c6c3cf83b50eca0e1c61a49df8fa61f344ac87d1191227d44ef800f13e22df40978131053a31e43a792531bdd27c63e687d313be27d44ac800f10ee2a344f6871d0fa232241a185910f8627c44fcc7ed120e1d724f8c7cf0f9a1f4c645840113be27d44ac800f01f6196c20681a916120e742fc8877151a27b438e80ff03c201ec3e18653106a24940ce879f02b61d942ee8c8093db1f3c3e687d319161f446448407080203f417b89f093bf27d43e687d310ee2a344ac8653081a101c20083f913da003c4ff8a0113be27e417b49df8fa61f443e787cd0cc2194c20383f90d120c4c4ef83270e760a7408a8c790a3e15e2500c7d30fa21f3c3e68bed14021a244ef873c94031f3c3e687d319161f441f38c8893ff1f343e98877151a27b44ac89f5001e1f3c64587d1191227ec5f687211abe21dc4f687cd0fa62a344ac89f5001e27ec3e887cf1372277e3e987cd0cc2194c20383f90e220cbc2bc89de93fb045463c49fb8fa61f34329840d080e10041fc82f313f30b04080829d03aa04345be49f7880e100417e49f58f9a1f4c3e78c8b0fa2322420584070802009400f82430d4a19ec4f9c2fd13e30f9c5f649ef8cfa1a8a4f6d2531ad527ae08282f693d307840a380eb13cf207c485880a93bf31e408a829c93ab19fc351487793a6277c3fac1090fa61f343e78c8b0fa232243e1812513aa04a409380fd01fe03ec5be8b0918f20a742c2874f06720efc6cf8e551c16056c0ac92950eb2494c488831b0fea21da4efc9df13cb1f4c3e689e192b2003a4efc661081a101c00f815293ab196c206840113a603ec0d449d3881a101c330814e93a3239441149cf873a067a458c7211161273619e875c938b192c406c81f1216237a3f8c7f1101926f6499883e9377051c489819e937319ec39e46c18cc2194c2bc86c1076526d620383f9065125462058401014609d2360c7d30fa21f344a8414b8fa61f3c3e6814b0d82322a0f7c01d03de1dc4212474d9bfe397c20383f90e9926a607c89ae932f388424a8e4292ab2a3c3a78a8892a3246c35e8c8912771d3c63c491b8fa21f3c3e68c8d0e9e31f2360c6c11775224e340814c82971f4c3e6814a90df1f4c3e886aa8767382c93e8dee82971af43618bb681571f4c3e886650cc211cc351408d90de19ec3e987d10d4a023405587cd0fa631643e78c5f07661afc5d68955001e21bc33d840108160c143e886650cc2196c206840711261c4c08081050e7a1cec0d482c10aa2028c21e846f01ee090c143814a9127224c437867b0e3a02ac3e687cf0802102c04689550fa231743e186610ca6103420382f30e7a1b14338870f0e2210f4230846f0aea090c0a98c4f14ea16140f0875d121e1fcc411890d053a04540a1490d880e10041fc832b043203ec1c38254912702ac3e6808d12aa1f4462e840708020cf419c8be1053a003c16082f290df02ac3e687cf18be1f4462e840708020bf41f38be090b7109c40ac77103e9204633d87da8fcf1f4c3e8853f84721a921d9c90d1aad0c163e6890d0fa631643e78c5f0802102c055827510dd0236055890d0f9a1f3c62f87d318b21f4432d840d08161004046830504ea2eb435f8cf3197a06b457b80831352014c02a86aa860b0234055890d0fa21f3462e87cf18be1f4c62c87c30cc21034203807b003e246c65e8c8f02a61afc53a8bad0b220d0c047875d1352244414f84fd01d60b9e3fa8810811b24343e687cf18be1f4c62c82e7011a26a4047886e811b1f443e68c5d081a101c01f866105ce054c53a83430b220784013807b011a2e4c008890d0f9e317c3e98c59053e13f40258c390d320c145d6809915ee0e741d98be10d8a0f9a1d9c40101561f344aa87d118ba1f0c20382f305fa1c74389875d0cee242412382490fde2f0c60f8881076e0fba182c7c30d7e14fc3838e1711ea108c3f7889312121f9c3ae884d0e4207d2173c03f080e102c05587cd011a2e4c121890d0f9e317c3e98c590cca196c206840104ea03e45d689a90d7e33cc04180db15ee347c0d58287049a05d4068408d807e) (q (ReplayFast.packedGroup 6 0x6a628e855081c71f343e887d319121034203805d021219840a78a8d0686199420580ab01f226bc3e78c8b073a077c3e1812b0fda3344652887f01c60fba06ec7d30f9a008c21681a880bf04243e987cd0cc2103420382c7053a053c0868a8c80bb1f3c3e687d319160e742fc87d119121f0c203840100ba1fb4492805f01ba1aec45887a30de62fb206ec31700ba1fb405587d30f9a2564332865b098210fc3f192ad02560374636842918751f8e3e787cd0fa6322c02e87ed106a02ac66a87f513722a3221fc43f0f9a1f4c05584010816017c13a8bb70cb6199418b84bf081a020c12d89af01ea1ae4128828724a6369221fc7cd0fa6017c02e87ed124a1f3c645839d0bf21f4464487c311621e8c5f6871d13ed0c5e02f80ab0fa61f342058401011a0c5c13a8bb702960224679431780be01743f689250f9e1f343e98c8b0bf21f4464487c3080e100435d889311620bf45f6405f80ba1fb449287cf0f9a1f4c645839d0bf225643e88c890f86198432d84070802017c01083170d7622c43d18bed0e3a1c7c4a58c6c862f0c5c02e87ed11961f3c3e687d3191617e405587d11912199432d843f098210642148c6d0e3e16242a0443f80be008402e87ed0cc2196c21f87e313ca154407f8d328fe703fc00747e380be11bc18b461d90461fcc487875c887f023449287cf0f9a1f4c645839d0bf21f4464487c318da1c7c2c487a3119620d42fc81df139e126c2a043bf8d1610fa18bc05f047e21ba02fc05d0fda20d43e787cd0fa6322c2fc81df01561f446448665081a102c07c89af062e1c845f689cf01062edc0fc886f0f9a1f4c02e87ed0256017c63643178fa61f3402e87ed025631b449288350f9e322c1ce85f90f861e8c35d87cd0fa61994205840d015603e44d787cf191617e40ef865b139e021418284c1085206a661d87cd0fa61994205840d015603e44d78661080e054c652804b151904ae3e687d30cca102c20680ab01f226bc49288cb106a1f3c645839d0bf2077c3e88c890f86196c38f85890f461aec4e78541010a1064260830481bb1f343e986650816103405580f9135e19842038c9f0096054c546405f927a1f343e986650816103405580f9135e017c214808d010a494c670405f8cfe24f43e687d30cca102c20680ab01f226bc02e87ed124a1f3c64585f90fa232243e186610cb611cc352805f010602145db830503f213045f686bb1161017e330865b081a101c66a81530aa2156407f8571062626d409d405d8f9a1f4c0ef87d11912207402e8a8d0b220d0c0a1405d8cc21034203814f01561f343e887d30cca103420580dd135e03e402e805f0d5503763e687d10fa632240958c7901ba0d040d48b9481bb1f343e980dd17da04ac63c87cd0fa61f0c48387d119121614330840d080e10040a9831700420bf438e875c862f101c3e687d10fa632242c289590f8610040078931062e0bdc38e875883531034203866102a61f343e887d31912161446e87cf191617e40ef89590f86018c02b8c3b09f6192c30e8b7d024a003a095c7cd0fa621fc3e78c8b073a077c3e88c890f8604ac094812d16fa0a7419c83bf07de1f343e987d10cc21034203815303521f8c4d7805d0d551f8e3e987cd12b20a6c5ca8057001d06a63e987cd00be018c4d7829b1729037643f8841103a1f3c3e687d319160e740ef80ab0fa232243e18665081a102c19e81a9151a1fdc31c85850b1a31e461d89d3025604b45be829d077e0fbc0e280ad01ea26bc41f87d30f9a198420383e1053603745ca81c500c62df409587e2907f1f343e987d119121fdc2c68c3b0b0a31e431c881d03522a3419e887f10821f3c645839d03be02ac3e18cd5025604b45be829d077e0fbc0e2829b01be2e540318c9e8fef1f343e987d119120cf43e78c8b0e42241c3e1875c862f1f343e887d3191204a40938c790e9e0a720d4c33d03be16440a140ab8f9e1f343e98c8b0fa2322403d8877151a07842c8834311aa27c446a83170f9a1f4c0558b7d10ee2a340f089590cb6103420081a902aa05e4439800f186a248c0bd83b90fee320441f8617038121ce3e787cd0fa6322c3e88c8910e62fb43908397062e25643e18179001e30d40bd8c810bd61dac3cf48d58f9a1f4c0558b7d10ee2a3420383f90212043414e88d5065526e60f085f9139d23563e987cd10ee2a340558b7d021e31e4084831712b2198432989410af121ce4ef8407080224f417e89df127a23543e687d10fa621dc54687cf0e2619ec39d89b9102226ec07e82c113f621cc14e49bb8f9a1f4c18b89e093730c5c3e687d312b2198432d893b92821542482c1e1137523564ef8407080224f417948738f9a1f443e98c890cc2194c6bb8579127520463e887cf0a921c4439d45b987de051444083b59216207a18bc4070802009401383090cf61b1417987cd0fa21f4c6448877151a009401383090e3a0d0c2c887c310221d7448487ef110224143fb88730cf61b140558b7d13be084415a83b5053a04341df831686131f3c3e687d319161f446448407080227ca055c7cd0fa62564184831b001e00943e78c8b0fa232242038401015627ca18dc653081a0fe407e810103a902ae18d83090e261c743e687d10fa6322443b8a8d068616443e787c30cc2196c329840d07f2002400f8027102219ec3ae873b0156) (ReplayFast.packedGroup 6 0x10342038661029e100432d81ad01561c7402e87d10f9a194c2bc830906721b0435f85851616114c57f46c18fa21f345dc8bb108a71d3c22945858cc2194c2bc871d0156100432d840d035a101c0a783090672078402381550f861b0219cc7cf0f9a246c2298c7c861301743e887cf0f9a1f0c50a89cb151e2a4454487ed073617e419c86bf0b0a0c243d1461d83c20d0c2c8861d02851b062fc839d0f46066c189c92d060b239441d40ab906a011c20987d30fa21994330865b0ca602ac189826b0dae26d414e874d0de6003c07d81030d8215e418284c10b021f8a3f6c7d10f9a25523f1c4130fa21f3c39f842908a11bce10180290d891b0607d81030d811b5e023893d0155114e08a8d768157100441a84130fa21f3c33086530816101c05582750dae19dc388871305e61cfc22986c48b131c4c33b4453885210cc228800f01f615e2023c41308020fe40238589070e1c4c3e987cf0356114c3f74589808e104c38784530e1e104c0d58567811a1f4c3e787ec88a7199432d81ab0ace12fc26086b9062f1a1c33b41ab906a092433b40478cb6100420681ab08261f343fa86f30b1219b4338825304aa095c18b8491008e053442e826b107d05360a68b0715d6059c55640478826199432d8653081a0fe40ea8047019e1f8c229844f097a04c4216800e90bb1f4c3e88cd91afa006435286a30446115423089391b0d20fe20987f50de616243368671062e095412986650cb6102c20083f9097e09d43f1893d051905360a68b5702b630c218bc65b080210340d5805d0fa61f3c3e6808d091a1ba442e8d570d7a20fc18b485d80ba1f3c3e68b0d160e2bac3b586bd1cc5162632d866510ba1acc35c84bf011a162442e86b30fa21f3c335873d08021f4c20588c690bb104c12988350ced20fe6428161186d20d6205840110471a2434082748feb1f3c3e6870f0d6e1e1a379c6650cb6194c2ef85dd0d721c4412987f510461a1c37948238cb6194c2ef86b90bba1c443fbc4130ced1fd620992bd01551fbe04687ed8dde16223f1c4130fa21f3c332865b09be1224247866b0ce21ac4227873b0faf10a426046118fa61f3c34086ea8b13052c6ab45678fa61f3c34086b30dd510fe6d38706829b05840ac8b7882570d8494340e383f21b12055c40b0802224c13a405d8fa61f3432d840d080202ac02e81ad16110376231806680bb02ac3e687d30cca103420580dd01f226bc02e808d010a334202fc14d04e901763e687d10fa6322420583f90802101c02e810901ba4b0c5468665081a02ac07c89af00be1f3c64580e302561c7c3908c6d17da28dc61d886f0096327c04188d7176d04ae33280ab00be196c25f86bb0f9a1f443e98c8908160fe4200840700ba042406e92c3151a0d0c2c887cf19161f0c43840e38cca02ac02f865b097a12fc34186bb0f9a1f443e98c8908160fe4200840700ba042406e92c3151a0d0c2c8840d01f226bc3e78c8b073a17e40ef87c30cc2194c38e88110f4624943f688dd120e1d642bc8c790aca159c6778cb901ca192a06ec7cd0fa600fc06e8c6d0fc62a343e78c8b0bf20e7407187d11912164409543179b1a126466c40e380ba04243e987cd0cc2194c206840707f205540ea8b7d02b60c5c64040dd80be017408487cf0f9a1f4c645839d0bf21f4464487c30cb6194c20683f90e3e162406e815503aa2df40ad8c810bbe176c3b285110f3e24a43f788cd0a7903763e687d10fa632243e78c8b00ba04241ce85f90cc21034203843e80bf017408487cf0f9a1f4c645839d0bf21f446448661081a101c02f815501ba00fc0718c6d087f10fc2c4812b83be0d0c0a389130335038e06e805f0fa61f340718c810ba60174330865b025615443e987cd12b24a6a095c5d702121f4c3e68661081a101c1fc92af2562053c5be812b1519037602f87d30f9a038c64085d700ba0424205840708020fe49618a8d01ba4abc9588b7d02570434195829c81bb1f4c3e6812b01ba31b2095c7cd0fa21f4c644840b07f21004203805d02124b0c54683430b221f3c64587c30e3e27e409540dd8f9a1f4c4ac800f0a661f343e9840b07f21004203805d02124b0c5468665081a02ac07c89af00be038c64085d3002215f461d804b193e32e40428519060a22fc06e87d71962222c213457d8cc2196c217855081c7017408487cd0fa61984329840d07f2038c30986170c22318c5be8c7903b2137c2be40e380be055402e810901561f4c3e68661081a101c0a780e319a1017e02e810901561f4c3e68653081a0fe40ea8b7d00be32040ad861719b21f8c071ca8d0f9a1f443e98c89068616443e78c8b073a17e40ef80ab0f861994206840b033620d43f6881d11ba051c325803f01ca26a202fcd370f9a1f4c4ac805f01c6003a3f1c05d0212274a18bc317087f053c54643178f9a1f4c1fc865300ba042420681d516fa198418b430990ba1d6202fc7cd0fa60fe4329805d021210340ea8b7d02b230d4200805f070e174408340e38f9a1f4c1fc865300ba042420681d516fa056461a81b30f9e1f44330840701c610fc0a78a8d021a0c2414e873f057e0caa379c681098110fe3e687d307f2194c084840d03aa2df43308407029e2a3418bc10f18f20b1e28e857881c7017408487d30f9a198432d840d080e0084014814f151a043c63c80e318da))))) (q (q (q (ReplayFast.packedGroup 6 0x6c401a80c9000e49cc402481f83be0cfc0a3461d828e116430e88249023012c14b808313d1203e1d681ac901b189c3e047f5882e0634298862f03b11fbe1d887ac8fdb141c2fe86688e0b1f2c38246ef8a1a03d22c6c2930e05159e3e783510e621d8a0d6c1e7035912de1ce87a080bf04b41a4805e885f165431585010cd10ede0f180850bee067a14cc1df0732020c0cf416b85c241620a8c007254605aa0a5c3430b22192c406814280bf16640a7405380be10bc02987cf0f9a256c25b8d5f001e00841db405f8f9e1f343e88c8d081a1994205858d01f226c40f1805f021222f454883430b221bbc485881f0285017e3e687cf0cca102c206858d01f226c40f187d1191a1984203815115220d0c2c886ef1216207c02f8c3d0096051a02fc7cd0f9e1034203866102a22a44377890b103e1994205858d01f226c43e88c8d0b220d0c0f1805f172e01240a3405f8f9a1f3c332840d0b1a10bc203866102a22a44239814b0fa232343e1859106861bbc48589090eba256c34c805f0532159a02fc6650816103407c865b0ca6101c20083f904860a1c11080d101aa0cac0ea84df06fe12f402f824c8533014c3e787cd0fa232340ff927f05311bbe3e687cf0cca102c206858d01f226c4217805d03c6052c05687c3101623d402a86ef116516363e787cd0fda10bc012858c8fdb256c2b3c00f096f1f3c3e680530cc210bc32d855918de1f4464684070802357c6a487230a722fbc4f58d52885f12dc02987cf0f9a1f44646840d0cca198420584070802008c013802901f20bf40a989b117de2a446af8ca50e46012c637842f187912de3e787cd12b6003c02987cf0f9a1f44646840d0cc2101c20084b71abe11bc0a98a910ace31bc3918bef05ee0b0407e831b183234cc0868b7e8acf014c330865b0aa6041428f80ff0acd12de33e84b68fc700a400746d7850e0952309c7d30fa211844f744f9924e10920a5c6d7029613e4230858d80a60edc6af44f98c2601743e787cd187a13e43e88c8d0b1a052c22184591142239448786d700a61f4c3e1840708021a8c33e82fd076e27345f746138f9e1f3461e840d0cca102c01f80f70c2626c23a7c6b30e9b1a1494646ef80f61f3c3e686650cb61aec1de84c1161a021462f46d782961f3c3e687d10fa61034332840b0dae26c407b846b13a91b5e0a586d708d61b5c01080d9047e01a236bc14b00a61f3c3e687d1191a256c330865b080e100436b80250c2630f46af84610ab2352463785390e46354c4a28bee8c271f343e7840d080e19840a9861315211b5e6688ca501b63412360c4ad0145187644488a28c27012c652414b9a0a35340a58d5a8afb198432d8558885b17cc482414b8f9e1f34332865309a2052a1dbc0530f9e1f343e88c8d0cc2196c203840105fa156414ccbef0e4631ba0a5c4ed18c90166472880e80ab0a7c27e80e680a719ec38e87cf0f9a1f4464687d30f86103432d84010296014c48b8055035a2c3402c8a91068616443ae89091216202c47a8299127e1a9214cc1df007e01743e787cd0f86102c20089b100ca0a7c27e88b3047e0a640754059829619ec44e4055829619ec3e787cd00aa2274548405580f6052c01f871d0f9e1f343e88c8d00ba1f0c0f083430b221d74484890b1016015445b89b080ab1f440a589170cf61f4c03086a480a7052c01f867b0e3a1f3c3e687d1191a256c02e87d30f86103432d84010012008c00f86c5035a2c340ef8055187a1aac27c858d00ae014c54889b106860a7c3ae89091216202c47a80eb1166020c35d88f3177501563e787cd0802196c206801f035a2c340ef8021007e1c743e88c8d00ba1f0c205805900aa2a444d883430b220a7c27e875d1212242c40588f501d622cc14cc0830d7609d45dd414b8e3a1f3c3e687d1191a1f0c2068661080e054c548814b021218720a5c9170f9e1f344ad86650cc2052c14c8473067310b421788e88533052c48b87cf0f9a1f44646871d081a101c330815315220d0c3e185910eba2424485888111be078433d805d0816100402384610fb6009436282f304861c4c39d857d05320ce460c82bf043230dc5e98293076e0fbc1c7838d161a02645dd429980ba1f3c3e687c3089614746328c8509e2184c32585ed0bd22c3404d8c5e8297245c3e787cd0fa2323438e840d080e19840a98a9106861f0c2c8875d1212242c47a867b12b6196c36084610fb61b5c2258c6502961c4c39d85510a3e003a0a5c05d09e219ec36287cf0f9a256c3e186650cc2196c329840708020bcc0fc8bbb053215e438387110d76052c33b8c5f0d7212ea36bc6c1122e11843e687cf081a101c3308153152219ec4ad87d10cb6159c389893b0e751b0648b87cf0f9a1f4420684070cc2054c548867b12b61994329847308a615dc36087130e7a0ce460c82c1001d1b0633086530aee159e3e787cd080e0fe4195833918310c4e33d867686130a1c06b40ab8bf2273c18987a2808f02ac02384130fa61f3c18480fb0ace1fba2c2c5710271159e2c287d10f9e101c20086c1001e10cc01482f30e7d0c26055856708260c2414e840707f2011c2c2832b0d831a1c3e887cf0e26040439d8433001d1846209802308c610f2184c0ab0612114c2c2808d02961f3c3e985850dde355a2c2c6650cb612f426086b10c21114e34388108613) (ReplayFast.packedGroup 6 0x156c2284b0d84660872585c4ff09d52c2608282d6936311844d8421b9b8e086a513c46f144d2c1e3538aff854e290a56cc57103a211442808ad895ef005c01787dc95d712542134ad988a2295423385c8957f00bc556c7dd14964a644da4a91857a2a3e43487e0951b3a7400b9030951309dc4024a878e2a14bc296856b0b912a0e3c6878707a62032540c78f0f0a0e943d74a7f87561eba53ec34b0ec529ee232844e94f30c3c15e4a77820a0b52198c46308a10cb619883f3065929d638a846508ce172452a852f0ade151c3344a718b4e14bc2998a6b93fe109a534c423136b26d423d4a238d2a288a52fca590a5d17262de85c90cd129762a48a5b8a5a2966004844094ab1c542984a53846e0872527d2650845293628b88c3117e4a64932847b136a107a525c9ff084529260168e9c948b08dc18f821e9487140c3864a3f8c76146251ec235043928e60c381e7034619a2189c70f0625273e2d889ce94030c3c5004a3784ba145a51ac3150076048a519c68d209d28be480845109861154936847a945b008c231830094571174227478b88c2113a3c4c78b0ce21e224f5c22513d528a634690c6944f008c4ac4a258d1a450a511c6931435288600a89cc94371a348cd4a198ab6282250bd2d302452856170801512b5284e947851a942321141f74a0b8e2e280a504c46108a1281e35386a306aa28162cb87629407104433e867694030b8415c49ffa4ca001a4fec0ed00d127ee118820693f31f9443582b893ef1e4436649f5844208740e5837d868e0caa1b8c37106f927ce28480f686fb0df420749f18eee19da1d8c60d076206b2116c22d043913d624a84f493df036c04549eb802a07ca4f2c2ff0441278623f89df8ab62756261890093a716c422784510986156c4e7c47f0c76239a4e6c02f0fc9272e22a842293770ebc3d749b588aa26c6261844e935f00b406d80130fba1ff404549a985c2256e15c927b03ed250e191822092331c5c07e832305ad245600c81f2862f1044387831691d7104c475490b8e2e0e0c481c10105a923fe014820e91f3145c94b842691df1c3c95e48eb804a22ea473c5b10a35204647b88da8feb040c3fa461d8b1e18720efc4fb1021052e0f0814a8157077c05548e5872a250a438c7c710e110b62c5842c8fbf1f1c3ef44e789ce2882188c1df0621207e2c5881e8b1b1f2c2c646f38d121bca25bc7c7096d22c63e488b091b3077c4e74889869a458a43dc34725d91d763e4875c833b077c0ce419b83be066a0cbc1df032d06660ef8198833f077c0cf47b58f8a1ed23dbc7c50f6d1d663e487588f3b1f1c3ce40eb83c603aa073c1e301cd1c1e3e58706828f07840a3414383c2050a0a2c1e102891e7e3e3879e8f471f1c3d1479b8f8e1e6a3d0c7c70f411c0e3e58702907b222441e484591ca21123f4c87b0fd121b643d886c906321ec418481b90f6206a417c8d9105d1ffe46c87fe916b23e445a485f91f2217a466c90b119920b6477882c91c3240c47547fd92061ff23fcc9190ff1237648a88fe8c97239c32548db91c2192a442c8dd0c95220e46d864a87df22141f747d591060fba003c7d5000d1fa63f480068fb31f6400341dd88224a020e0c1dd0381070e0ee81c281d3078c07441c583ba0712407c099101d20363e6880c8fdf1f3c3f746ef83d61bba360c0270d810efe01483be8673104419c405583c60152459c7cb116504761a6811c91530094454495988224b424aac34d258103e60f580f881ef07ac07b443d882210f207ac1eb01e9069e0f381a68917105424541d983ca07620eac1e503a91c363e9870c8877104421d444188221102296c4170a5914ae20b852a8a53105c2944439882210e2228c41308a1113e209844e8a5f105c2974531882e14c2243c415090d123e20a848e82a707a40a9414f83d2053a244c4150911123620a848c92971ac494447af8f9e1eba3e0c7cd0f811d8e3e88762910303fc92a41d383ca074a0ebc1e503ad1efe3e687be8f7b1f343de47bb8f9a1eea3d6c7cf0f591eae3e787aa8f531f3c3d4405f83d2017a24ec3ad093908a611483ef1102215e4858856910f0fbc32592f7110d251630584ba90fb21f41f7493387de222444344ef81da0292274c4ef0ca213a2402c0751009218e4998862926324c4717868d1c6522b618d88ac92770bfc15e49318d1e1a4c73448c78d6e231a456c12f065518663ba86191159249e359827104a51f863f08006924b0a1c110492381b6031a48ec5a706b24a1a48dc075003a2012403c8d9100d231e3e787cd0e2e231a48bcb3d01722652484cb2b01722622483cb6d016e26b247ac5d3091d1d36332865b0e9a09a426048f38f9e1f342e8878491d323bc48e48df881a194c1fc81d701f6076246ace691c060c3c6b848cb8bae1e12463c3810f0d22f6047827490e7040c2ec429d90e621bc3e7829d10e61da460848b780f2097243bc7cf0f9a21dc4378c290ece309a451c6bd0119228603c889d8b6a11fa43bc7cf0f9a21dc61243b38aa21cea186c30d1ad60ecc1878dcc91271dd4223851a911703ec0e3813e90ff03ec0e3818c861b0ecc18683151ad921de638876918e521ce3e7829d17e21d9c5f9486f8eda1dac029485d892a361a41fcba30ed22ed241dcd010932398a41acc5318a21afc5d448258df22e9435f8c40900b)) (q (ReplayFast.packedGroup 6 0x14742ec494b803a49b2484cdbd1c36380c00e8423112a21b493c4365801224c4209865b08020d92479c6610ca6041407e857890f3095c0f947e78d6625f23edd265084906fe2488422808f252c35881bf1c36011c3e987cf0cca198432d86530d22374433c87db0fce1ba43758219196212442598257124a339c3e18bf28ee31c54479474f9202148410a41bf8fa61f440df845510f106fe35887d30f9e242433c82570d621f3c3e986e909661d3c248877119ee36f400d8423112a1fac0df49ef844649c23b8c68d09221f6c1118cfd0ee237124d7c25724e126b63488dea93570cac10f498b942622424c4d2910eb614e42128b2b0a29011e02389310826260e359916c93031acc138825092ff0414298497d8d0a19da484c6790dd522b6004820305a91bde03080f68177205c44240478176011c071c6ff0dee0172023c9310c2624c4456822105fe038c05d87d30f9e19b433886eb04ae011c71089091c3e19b43e987d10f62389438b86a3127a11ac6fa8dad142a32c2484c70f1c4a1ec47104047926222b410e822101c61f4c3e7866d0ce21bac3e887cd00a62f444848e1f04e2011a484c71d0e422ef4161895491e3184c49848ad8ffa02ea431c68d1cdd1ff6348868d1bdd1e561c282548c1f1a446e8458d9abe0f0e29c8d5281c71e5433687cf0fa619c437483c30966038c3758257092224c4209840107f2307c43188f104d609542c68387115a114411184550e36040c007860f0022108c44788950ffa1fac9388cdd1a1a32ac483c06f13dd22b645685710e3523c660f879511e208843ca82ff01c61c5433687cf0fa619c437486eb078612cc11180bb04ae12443e8826b04aa0d6448384550d45241e484890712b71a3472a490999f237043b8c01b0ee22452483c539083e22543f5886d24e20af46d448f18fa61f3c33686710dd624c420383f9065209ac2c6486389be035449f844e8f8701bc4d747958cda1f3c3e986710dd624c413582550592307c2c6c7d30fa2102c2038dc708d61a8a273ce550f623962266c68d1cf513161bf82548787106433687cf0fa619c437486650cb612f413886ea8527106400e8a8c81c719b4389841901c609f6203840105e61b12071c66d0f9e1f4c33880e30dd509ce6b387b11ac5038e20c80e30fb502ee33687cf0fa619c437486eb017638e44a58e1b096633dc00d827304fa0a4c34a8e688527379c10e8e0304ae12443e887cf0526399c38787111cd639341e185330e7e0b640fc895b1b790f0e2138895112221b494782bd10de1462149c2571bce26a449e8dbc84fb19b43e787d30ce21ba405d8e39096633dc4a58e1b0036124438987191cd2399c7268539084e224494792531bce08841918bcf1ae109ce17f8221100503062618478817711d43e987cf0cda19c437586e912621aec3e887cd0cca194c734827309d6348c95388030422088448088ad021204b409a80bb018226243a3898a81831aec33687cf0fa619c437486eb0cca11d4329827309d6348c9538803042224c41108901115a042409681350176325c3e887cd0f860a4c26284cd018225744be898312fe26041e183430b2209f2149c6bb0cda1f3c3e986710dd21bac33284750ca609cc2758d23254e200c1088931044224044568109025a04d405d8e690fa21f344d58747135909f6149858d11e223ec47e92d50f2902ee3e987cd09ce242405d890707860a4405b8b6b09fa1c0c478886304f9242664b87d30fa21f3c3e18b27098a133448480b9068616445948b2d053e1c0c47d89d111c605142fc80db152a027c67b4b278fa61f443e787cd0f862f2c5e28bc9178e13f414f870311e223ec47e92d5164e0d0c2c88621078a1e5649988e30f2a1eda456c6610ca6101c1fc832b0e3215e2401c8ad1cd109ce734847504e6200c456c6951bcd200e10e8239126208843e987cf0cda19c437586e90826101c1fc8803186a30dc04e80d1115a003a61bc93108ea1f4c3e7866d0ce21ba4332865b141212f261ac9310fa619b43e8844b0d4509ce49887d30f9e19b433886eb0dd2113c139821d01aa018440142739262113c3e987cf0cda19c437586e90cca196c20584070fb6184c23584bd04e6090a618c231043930a63c28e6a8ee31dc42114c278d6212cc245494b8d06252a612c6b10915307e33c87da98330a7c27e8ba791f61c1a4d3c07b174e020c4d3893f08a224c260bc5fb0bbd304e12a848b019e2fda608c0290879302e335846708a2165c3514c05846e087a600c2a70e192fde1ea81d680c7018c1a9815297e7344c68a866897df1c542ea81030a5d2fb615280f893cb09dc4f24be184662c3410f820d068a0f3c1954bd788aa11425e9c79f102e28ea5e7c5650a2d2f0e24a842708fa14cc2d3852e97770bfc10f4b658466087a156c67f047e11ac5b2820b089e0ab45214bb7845e0c7410f4bb1806a2ab20e6c41703992eb60ea80d6974b0e9c150840e974300b45564a7f8f1e1e1c2ff8a7e972f33bc676840e972b36446c7840e972715d409c4b8d8a7241425bec499092a3d025b6cb7d111e4a6423d84c316da24025c5c59f029d2e26156870c970b4b243ae4a358aca28d25c1c503089d27f6012823f08d627f25c0c2ef05a52dfe2d3851896fb107c22a845116db156c5264b658cfe08fc23586a69687145c595c4551627) (q (ReplayFast.packedGroup 6 0x39a449886131c361f4449881ab0cca196c0238613097613bc3e78495011a228c332865b008e24c430984bb09de06ac24a808d0fa21f4c07186a50d46262422a82231b7a1bac35f874718a9262649e88029197011c72484951c29228e3a38c5a90df0c2c15c47958d6e1e52427cc2f02b22c1241ac101031920a62b88530900f011c5de8e62899b133462a47858d7e2e6a307c7d30f9e20d219ec40b080e10041fc860f0932339424a860e81c70cf434c80e28c1f011c70b849719e505e6191813681c705e407184ef8f0a38e2094c01f09dd038e3fa867d02f219ac33286531262113c27580e304a20a1c401860f0cf626b433281790cb6011c33e84bb092a023437a882881c719940bc86530cfe0cf4498844f09d6130c22887f50cfa19ec111866f0cda19ac3e787cd0816101c12b81290486038c7338dbd1c3649c424a884d109249ac47084790d9a169c3c98c288253011c200840b04ea198420380ed003e003c0338129029d038e0bc8bc90cfa19940bc865b008e12ec40380e2905319940bc865b008e19f425d867f0cf6101c20082fd0869038e04687d301c61bd45e047f5808e081472d4523908e07d2266c7d10f9e316c35f8baa886b1f4c3e887cf18ae31543908bdc886316c428c433d867a148c02986f50f9e1f4c291843518c224c426687d30f9e10c462b867d0f9e1f443e98c8700a605e44cb86ab0e92112c63b443182f2011c332865b0861148e21a8931099a19fc19e8179008e1f4c3e886650cb619f425d86ab08d61fd402e880718aa2e4461f844b189a1d246e28cc7044a148c6f7480782f21a344cb47f58cca05e432d804709761af437a808c8f0b1a3472146fd80f211fa291cbc9043910d633e843489cf007421144358cca05e432d80470976133419e852309ce10d2291c6fd00a5139e37c88a2886b1bf402e4431897610d4215843112b113360238205067910de43482b8867b19b433e87d30fa219940bc865b008e12ec71c8e5b1c361254046867b1cce19ac3e787cd1cd2494c3a38de718b6315410e87930d7e39ac5d582450f0d06ae0238e5a82f3356c0bc833d0356133421b81ab099a05e43b284e700a513360d5833d0cf613343c98d5e899b196c33d866102f219f42a781ab0fa61f3c02987b10dea4a0c635412b8b6604aa21bc67b0f263942206c05d0d7a014a0d5c1ab0cd61f343e7866d0f0a359a0d5c1ab081a05e432d8653118e1772206c5a702f219b433587cf0f9a196c32981ab0bba1e1c1ac867b081a1a34705440d92621a3433e867f1caa39bc7108dc5003a49e44c4886a835706ac266433d808e08120d5c66d0cd61f3c3e688ca82f306ac3358771099a06ac0238179040b1a3472f4179867a24c426f81790cd61dc40d58205086e194c1fc81d90f9a10343d8805d00a61af435f87930cf602346b98d9b090206c45bc8b2310de148c5ab440d867a24c426f81790cd61dc40d58205086e194c1fc81d90fa61f3c6bb8d9f036219ec737879300a61bd45bd41798cd605e43a64205808e347c6978d2b0f62014c3c9867b1a4d06ae19e8b9f03561fd42d3866b081a1d3421b8771008e396c6b88e6b1b2e01d40d88171105e247c3b98793109d06ae0d5866b081a1d3419e84c3086e1dc4337866d06b2094c12a825704d235c47358d971b7a00d403a81b106c2380c0828a77001e0b6400881f704ee0324403884c83fb01d401a92a083572ebc056833d0fea169c335840d0e9a130c21b87710cde19b40238e5b1ae239ac6cb803500ea06c40fe835902e220a4417929f123e03243b982770f2609440d58e6683fb19ac21b866d008e102c203840107f2094c12a8275051a08140fe8a7713552ebe19e8b9f9262137c69147f58cd61034246474d8ba61232206c33d0e9a05e426f893082f3199432d80470cda0cf424081030a5e10c426084370cde103432983f903b21fd40c3809b02f11d363a6893090032d3459b811513ad1d3621b83f9067a120424884c30cd61dc4337866d0802137c6b88d971a4600d40d880750e9a094c1c38251020a09dc297800f019214cc21880111002386c932842692371d9c5ab474d8cd60cf426f8d231b2e1dc421b8d710986148c33580470816100412a874d04ee09d46de84ad1236386a291c66f008e102c20083f9070e1d340828b9e867b10dc33587710cde011c205840107f223d42918359070e0854082848b067a2e7c3a6c66b0d161d325cfc8c504e90cf624885a71262041432983f903aa144433780470cca196c20384011202003c227851d002210d422a84c1003e0244012867b01a60bf46ad8b9f04e601740298775067a247c35f875b0846385a5cfcd2f1c4a368c665802d0fbf01d4525433d8fa21f340298b9f17722ebc19e87de8a4719ac337804708161004498867f042a094c2458275013a003c29189008afb12b4245443797e603fc337866d0a5a003c21b867b01fe19b42be852c97e715c44984bd180ca1a640334bcfa4a636046ef8ddb13a701e44e94bcb84d200941054bc98cca194c14384ea978f0084118806a9273008449c4bc5882616da5dece47092a389242ec85d1b192dae9298dd0965b007421349398462082a023c8f1008d1bae00e8938808f011c3e987cf0cca196c35986790dd61ba4593c27109792a5694b8516942b163470f83c387863522509c65b0ca6) (ReplayFast.packedGroup 6 0x1c3c27888c70cc2196c3298407080203ec2ed855305ee0c341c18e550d1a495a1c1c4ef0b6234da186c7d118d22fac3928d5e835724c420984ef0fa21f3c32d865309e206ac07d85db190634dc2d88d52835724c420988c700a6032c3e887cf080e0fe419c8d77065631ec3aa8c14819724c420987d10f9e042406581ab02fe0c3419c8c7a861b05fc0d587f5061a032c084893108261f4c3e886bd067231d20d5c1ab1ace0c341c18565126213bc1d9861311950ece498841309e10e0e18687f51262184c4cb430d9262199432d804707060c3219cc6610ca613c42bc430d861a032c3fa81ab008e1f4c3e886650cb623c425d808d18aa1bd4735430d8196042449884130fa21984329840707f2231c278832b0af22ffc48084530619066e29c88f88197228c06588c70c3d032e1f388a3021206ac02386650cc2196c329840707f2066c065833909760ecc3878579065639ec403858c8767038c3e887cf0cc2196c1d943399262198432983390de715e422840cb9262184c1fc840702120cac0cd80cb11461fd402386650cb612ec3798747132d1bce32d86610a9e042432985790b1a39549418b5f1886046c5fc458d8e921d2c5fd419b914606ac2c687150335163645181ab0b1a066a30fc1ab033516360718bc5126110d621a8d9a8b032a8c08689c687cf228c0d5893108260f9c0cd84f181c6135e38a85b687cf24c4209800f021213bc0d586610ca6101c1fc85791202130c1f3832b0202231c6d18e5909ae39ea1f3c8a30356066c49881090ca619842bc890108a6104c45180e30f9e101c20088c70b6e0c3438782f71ac61d2460783e717a9135e03c89ac88a72f24110439b95e62d840ac8c1c872f040c2ea818686371f4c3e7882516c6056c57a42058fea13bc24c8cd084072a4c5908161163907fe3a38d9e819724c430980ca833b03b403340cb8212194c1fc81d50356032c5c88b9e819706ac0658d6682eb1adc1c2825281970424332865b008e12ec065865307f2075407187d30fa21f3c0ba819d03fe187c5ef41ff81c61f3c330865b05b21b146af85590e4631220cec0e30f9e102c203840107f22a2c0bb890b0d8a2f7c6a282e11abd05de07187d10f9e198432d840708020bf4179870f040a0eca0bac7f509de05ce24a8d488197042432983f903aa228c3fa81ab008e1f4c065839707360e740b9819d173e05d418d817725522ae435e8abc82ef06ac27780e303fe05dc403818b15722b1c101837f04f907fe07187d10f9e198432d840708021c3c39e873b0aa2081417980250de60cf455c40cb8212194c1fc81d5035624c427780e30fa21f3c330865b080e10040658173173e0c6c0ce817502fe1c3c39e873b0c261544102832b05e600940ff833d043e0c3456941778356038c3e887cf0cb6194c2ec84530e2239ec403873b0e92284c57841758212194c1fc81d503561f3c3e6817502ee2dea0cec1090ca60fe40ea87cf0f9a05fc0ce817502ee1e220cec17f0212194c1fc81ab02e607545cf831b080e10040ce85330e3e2fbc2c68e1f00520bf4278419d87ce067218dc0470cca196c5ab84be833b1fd427787d3080e10040ce82fd159a1af4563419d804a00a493f833d15dd066e3a38e7a82ff06ac6b341738212194c1fc81d5063605cc081817f1c1e396408486610ca6101c1fc832b0af239ec187856515a9032e2fc81090ca60fe40ea81550356032c38f819a8197042432983f903aa032c02386650cb612fc27780e30cc206742c084d700521b1419e855910770f9c5ed44d7808e199432d84bf035624c420984ef01c6003c0e6817f1076135c330865b1cee154c3c2c72117b516060ce81090ca60fe40ea80cb008e199432d84bf01c61f4c3e8898f0b021e124c7c1ab1262104c07187d30fa234040bf861f001d1e1607187d30fa2187c27787f50932042432983f903aa06ac498841301c6198400781cd041605fc72c85791cf615944d3461f83fe1a920bfc7cf0f9a06040bf8788833b042432983f903aa032c02386650cb612fc2fc81550fea06ac205840104ea06740cdc79f125a0c140cd44f19262038c6af84d78c261b120cec7d3080e100438e872105fa06745ce86c317b9067635e86bf1731032e2fc818f0212194c1fc81d502aa228c0d5807b033a20cc41c8305239a1fc4496879f0e3a1c7c39081090ca60fe40ea81d90fea24c422180470fa6199432d84070802263c26b84bb004e0284065844f085213c417b810103b913c63c28be689af02b43e986610cb6101c20080a9014e009c01280cb0ab20bf45f18be70c3e13c437c84d6931f042432983f903aa07643fa81ab0fa6198432d84070802263c5cd8b9f004e00942ac82fd17b61af45f34b9f917224c25cdc1090ca60fe40ea8b918f9e1f340c0817f16f71e246b3498f80f602b43e986610cb6101c200809716f60c6c081898f05ee154c02a8be696f7199432d804716af077425d498f8cc2196c20384010636040c17b8553131d2c8e3f88838935b15944e748a39262199432d80470fea02341c1c613097508163e787cd0baa0e0c3c441ab808e228c10281aa914706ac332865b008e24c430984bb011a1ec4451408d881a02324c4c7d30f9e183c5d48bb50d7a2eca451c1ab0cca196c02389310c2612ec3b2899704e60232307c2570fa61f3c63f860e8357)))) (q (q (ReplayFast.packedGroup 6 0x4a5c28c44ef83d6079406844cd9bee1a5c6e544538e3214b2220c62f03a510d62c9842f8c5605ca207c5d10919103638b82d485570aac45e440b803a13e2203c71705a504a6076801f0252028c1d68392858f164c16344018c7a1914323876907762f4a0cac19504bd0fe62558c2487cf0ebc37387ac879b16940a743c38d3219da1dec6d10e190ece18987ae8707244c0a143718cfe08221b2c66f0d490cf612883c904a50ce62fe86030a5d0c6e05480a3055603da186c035253e4b4c06489df0245011e0238ba485f7011c53a42f9808e2b6214ec047147109f60238a8684e7011c2e44265808e0dc20ffc0470fd907be023842e8357011c587417f808e22220bbc0470ab905ce023866881c7011c207409785f60fec17c408d84ca0942029c04704a208741108265068e103a023c09700a61ad43b8808d00a6038c04b84150b6e011c0bb8d9f24a637bc0b98d2b00ea1c3c49887d30fa21a8c309846b08aa38849418cc7002e00b44ff8424808f014c0718097082a16dc3878047079905ce0718097082a014c2db89310d6a1b5c26f87810429011e0b9830d012e014c35a804706b2094c12b80e31262494c3e987d10d1a1a9435186131bce088c22a8e1b127a14e46de82e103dd011e02980e3012e10542db870f12621ad492981730ee2011c3e987d10f9e198432d840708021a3435286a30c26396c6f3822308aa386c2a7893d0a7236f417a890905c207bc3618be882ef014c04b87cf0f9a175c1c2878882e7025c02986b5082a038c409408d92b63932029c0530ffa014c401405d8b4e0852029c053044205dc10e80970ce20954164841500ba2434007405d812e05dc338805304aa0fe4200822105920e1c128821d008e102c0bf81fb0e9a09d404781ab0e35014e3fa817700ba1c4c6b38d5b10c61e4c139805280bb01743fa81ff1262025c0bb86131ace038c3e987d10cc2196c20083f90e361d3c2ac8d5b0d46112c29585d309020e1c04687b11cde382c0b98d9e83ff24c449e80e30c2609f20d5c09906350176330865b0ca610041fc805d0a2207fc479857901f60e1c2ee81aa83ff00241438931008e025c0bb86710cca196c203840107f211440ff8245059a0e1c1b2818301f61234195821f0706028419e41ff9262114448081ff00ba14440048287008e025c0bb86710cb6194c20383f904a60a740d585dd090203ec0bd832b0766087a165c84f16ed0a7602981771ace4abc1658877053a1d546b141ff80ba1fd40bb8d670f260ce438980fd255e0b344798e6f03fe35ca19cc05d0a2200241438931008e05dc33880970cc2196c329840707f20ce42ee818301f605ec129857906562404228821f09020ece1c1893d12a10e0e332840b0ded0ce602e851100120a1c498809702ee19c433286610ca6102c203840107f212340d58245070e0d9407d85790656114410f8339008e199432d833d8c2613020d5c1770ce2025c246805d0a221c6c14380470816100412992a70cea06ac18dc09701c61b04134827c80bb0a1c3fa805d126105ce1b08172840b056c574405d9ac6237c0bb8d670f9e101c1fc805d1a46393438c80ff020608146b888d50656365c3c981b1168101766b380e30fa61f443d8805d00a6103435f8793040a1a94351893d0c26088c22a8db50dd63852102c1771ace101c20083f90e221c6429380ff0206381c6b9832b070e0c3c14e41ff8aca21da0d5c93d04e905fe02392a90cca196c04e84c082ef025c20a80e306c505ce3c980530fa61f3c37a8c3282632054212412f8462087a065c4df091d025e0bf89310826025c09784f1019504be02386650cb612fc01384ba8197025c27780e30fa21f3c330865b0ca6032c01380250aa204bc2ed813102e64a74330865b0aa228547288d9b0b6231120b9c6610cb615443e887cf080e100438e83c305fa31243c28c4682631f3c3e6865b0ca604bc2ed8789012e032c012802700221fd427780e3092a21744658b6b1b5a16c44c4860f048a231c110827d1bea0bfc4d48e1e825f025c06580270cc2196c2a880250fea13bc07181770d8a28540b987d10f9e312441d8c468197025c07180470fa61f442058401019609d40fd86a4819708143fa808d1262104c27780e319a2032c12d85b70d6e094c1c28781131204c40978d7d0b6236d2098c7d30fa21332097c6b704a60e1492984ef025e16c449e8d8081971fd404687d11756032c097c7471ca9032e3fa87d11756023427789310826038c2db86b704a60e143c089890b6207fa04bcb9f0196025c1de80470cca196c25f8931082613bc071866101fe494c2db870f0aa6110419e8131035611446a086650ca62f24229821d09d604bc49f80d0835724c407d80ff0266112c2298bce8263038c49884130b6e1c3c20380fd08020bdc3e787cd0cb603ec32980ff0bb61e249298901026604c40d58245044235020d5c65b0ca6176c3fa808d0f9e262492b8825063610d204bc9310f9e1f34332865b0ca6102c20081ab019603fc07d85db24a60e4c35b8789012e113c4808133026235041848221043e091419cc6f701410c363468e02812f194c3fa86651a822f2422984eb04a204bc0688d63012e1d1c04641ab861a06aa065c0cb1a650c3606589310826101c1fc88c7061a0ce46bb832b1202114c34a8d6a861b038c49884130b6e) (q (ReplayFast.packedGroup 6 0x2bc0ab80e71646065a058cca3009201041ff840508120fdc5458d4703ca2c640588b5c823300246678025003e014412f8ca3009201041ff840508120fdc5458acd1a8e00440f281e70c8604640c38b5d1a6a057c05a46438012333c012801f00a2097c651804900822b346a383ff080a10241fb8a8b002207940f38119030e02d40ab8d3484bf328c024840503ca079c20481e9153a2ac4121825f043204dc568810d1a61097e0f381e5153a07ac068877f15810466667801f19460144024804107fe1014012840907ee2a2c5668d47001200440f28119163202c612180b503d60794058825f07c313e4681425f83d607940f3807500ee02cc69a8d4f16b22c740c240b183d607940688b250162340a08ccd4707fe101420483f7151607ac0f281e70cce197405a80af02ae340c69a819901a603440c2883910be0464375825707320a5c053848109761aec12f411983d6079c2488245014d02d60f581e7000e292c423849115e207ca028cccf159a007c6518009002207940f381e913822764028815702b6299c08c85f3016904666a381e503d2298c21281a9112a04e43f4802f1a6102d66678acd1a8e01440aa81e903ca27640f389c102b60564528811914ce00941f080b50efa2c3c536892d060a236205acccf004a2b346a381e903ce27040f289d900a2056c533815502ae0564528811907c21edc1ff80110caa07ac32e85dd0a2218e43d68a6d11b220dc41c88cd0fe214f43218245014e28342488297149602d407347b783d207944ec81eb01a228743bfc0b71a0518e60f5865d09661b121f0c40507fe19740f4871d0a720bf46a88a310ba21c943d58a6c823307a453381e513b2079c4e086550cba177c3b2877f0efa29bc5368621078a236441992d50f6e1a343da405183d2079c4e083ff199e1014012840907ee2a2c00f8ca3159a002400881e51a6a061c02885f307c101460f481e513b2351c20283ff08120fdc531842503522234932813914ca1fe46988119000e014405782251a06163446943e183ca079c0048ccf1a6a061c3e885d5004a10141ff865d03d20f8438e82fd0f5628c43928a6c87c307a40f389c1033220e43f88837119a20cc4de87d10a2234d40f289d90012004429e86390c8629840e183e101cd29860f281e7030e174c6a785a703d2276405a80af01724a923e8c00903ce07946678d35030a061c0f489d913822b346a386630caa07ac32e8d510aa2298c2f9853903320c144968b0f0bb21f4405b80b9143a298458ec2450902029a587c7650efa29b456cc39d0f3d1f460f281e7001234d40c385d7030a07a44ec865503d60fdc68180d30fa21efc56c47d183d207944ec83f7106626f40e1862114de1dfc3e84af5800e211c0f581e7149607dc2488af184ae029a577ccad0d2a3312574ccdf0d2233d244bc1eb03d2088c024806d19391f6e3ed889695b30f1453741a98cc619740d44ad38d2e33a2566c027199d24262828908869b0d341a2821e958f16cc28d4abd81c60da41954ab9830a06b630081ac954711ac227472b8d4a1a9c2d083510e561d8a543cf690362405a4bcc979021a2592365c03909961b2c3ee49e7853e13f4382457f868616440a289e701d115ee2bf864f0af51d661a1875894eb16cc28c4a3f8ce228e6110821f05a60b5c1e482a3069a0bb40714a158b36164c2284a138bc2177c31289ff8ade24024fdc64d0cb213aa4efc48d09b2137418d86010bb9271e28b89ada52e1092145c28b01a20f4411049a789be122a4cbc3250441263e2b18516931308c4010867f161a083449c895b843e0f3c1a2804692a30d2410f493f84d2094a377c0650dde2f1a49ec7a90f5e19342ff87c10f1d1f4e2ff87ac825f1f4c1a2812e911f09fc122888e926308cc1a5821e92270914586488f846609441298b6506e20a141a2888e921709a4485490d8cfe008411f820b04d60ab2485c25104a60cf440a43e78c120f9a484c2a5019a03d22aec5390ab923ce134826b0981189e313877f0f7d23c635c83cf078e095246fc3d70f9923563c4878f0e1e1eba1f3c3e70f5a232e1d28252918f1ae445ec48b042a07fe22789010c4607fa451c62f17ed2056012826917961ff440a820e911f0e7c07148898b6221de51f86fc90c702ec3cf482584ee0942401c25304a2082c1078803073e209242ec021055920561cf881490770e140c548258792205615180e2900f181c0d64803841e0d3410547fd84d200945e5834d041d1fb601082310fd91fd630181728fdb082c1d3820c8fa700844fd42079152009405482070a1208c407b47d18c621efa3e7c26d0342029a3e6c6310f811dc62d787708cc3198436b43a184aa0e8412847858e9e18340c44781847208720ffc59503fd1dc623f863b0a351d5635986768e9f1adc1c287890f1e094c0c4870f075e1ebc49381ac8e9309bc391c36f04a51bde44786cba5320cca362c271124e029c0bec3a302fa0e4a33ac4a908be05ca334c6b90ccb0954330c21d04a20f1c1a382a88cb7095415482508ca70f4409a86478c5e076230fc3d10c6613a427581d90a0204d422840c988fe1b2c06446138d72094a154c2a90742038a307c2330d5116960f581e9004216920bcc1e503d205e22e4c1e503ce0dfc0c245a5846201922c6c1eb03ca13e22aec4f1084d13e614380d089e3) (ReplayFast.packedGroup 6 0x24100484386fe184a140c2890502038a3dbc10105aa0d1416b444783ee0aec12b835904a510d627f871506721c5452a84350a5d0efe20883be848714642238772817b0fe4312848c816719740f281eb0caa02f428880b30bb617643db824309f22ba403981308487079c0f28655080a07ac333840903d2210c01380a3097213e4454870d01a6139406e82431127118433e86a69087197433381e703ca07ac0ba838504e2061425d87f98012028a3dbc0b3038307046a743df87be01bc03b8cea87bf34640398ccc84bf096c48a40b38166097c194c1eb03ca1a5c34784f91bc902ce33386550166097c22184ec84bf050412f858d0c71097e12f83099066352a12fcd03028201d405e851104be0c2419485c91a850ca61ef8d8286131954059848103ce07ac05180250012029c2428415017a144420281e507fe19741228d43030a177438b840d05ae19dc17e87351505097e05980750902079c0f580a30012029c24280bd03ca169c12f8245030a34d212fc22104be0d6412a425f85fe0ad420281e507ee07a4943855b02720caa08ac40503ca0fdc0f48329026d02fe05f806f00ea335a05fcccd00e23422059c6b9082a0c2408a87f90cc6195405e85110af2169c3db80b30cf60c4c33b8713017e1a4c4808842817f195405e85110cc615e42d380b3017e240412f830f0d2637da12fc6931add02fe32e8655017a14442ee81e703ca169c05f8893030a097c681489383d607941ac84f91a22341c446c565250d1fe633d840507ee162419541158612105405e85110caa079432e81e9022a0bfc3fc4115822a04da3fcc3090cba195405e8511082a04540f281e703d2169c3fc8323062604e42ee855b030a0d6442fd2871a851fe633d8415080a0fdc2c4832887bf195432e85690bb9045607d83130bb902ce28881e503ce07a41ef8d2900ea36742e48e0910be01d46ce85c90cc6195420281eb03ca0fdc0f48579065635d405f888d0ff202cc4bc811512b922360f581e503d202bc08d89788ff307940f489dd022a2d9a05fc1eb03ca02fc4c980af167502fe0f581e5016602fc4b847b783d6079406980bd0a22198c32a840503d607941fb85a70ff201bc03a8cfb19ae1724671888d0af20cac6698565061e1eda446c1e503ce07a442fc0fb030a0d6409b813905fe156c94347f9817a07940f385a7199a34a40388d090bae34b43fc80fb10be06123fcc0711a1217246888d290a22198c32a840503d6079c1fb85791a0e0cac2b2830f0ff1217e1ac8d210f62224c2ad85611202345a421c6951ba91f4634b86931bd90c262d380bd0916124418481eb03ce1b046a38d5d07bb000c2ae4309861220cc31c430983ca0f7418486398c7201bc681422783d607940f381e9044d18e6666806f199d189e674806f1a2d0f761ee86268b031a4471643dd83d6079434b8cdf00de034c68742278b0201f44bc41c38cce197450186770cf2130205ec1c3044e20cc05e42278386089c038806f0fa1089e11381c3199a01d41ee43df83d6079406940bd844e07ac0f283df00ea01c405e8ccc87bf089c0e181eb03ca0f7431c806f0fa213e442185d307bd210e0e1822707ba01bc3e881eb03ca13e434b8ddc8c7318e471440bd89f202f2420cce90d2633ea419c1eb03ca203626f80d28ff3265403e8ad48fa3346c2e98d088f6f245c601477f88aa019a2e4c1010b91089e6a882270efe01d4690868d1a511dfe0e185d30c8736543468d9c8c73174c6c44227838607ac35c81e509de0a1c11381eb03ce1b0403d86630cce028c4d3801f08e6014431c8e110d1e386231ccaef08ae189e71686911ba91616714845708170894375425f83d607940f3800904bd0f7e34b8d7e87bb10141ff840907ee2e5c2e98cd68707362422b8ca684bf028c113c48101a5070e6a781a9038301dc68141bd88ae01420d4c58d028310141ff840907ee356434888d2826337643488e36823307940f480ff0b0902f65698cde816b376465a89eb1b6102c611186a880a307ac0f2805112ea07a44b081e712d6333c00f8025159a0024008840507fe10241fb8ca31926351c54580b1023206a405e899d0be6162c0988141016a070469a8621030a189c4d240b583d607944ba81e912c2079c4b581db07ee055c0ac89990c4e269431081c5005a02d457a833f044e0e540ccc143032f0ed44f641419082210c8bd83b5033e0f8c0a1413187ba0f7c1c1819e823307ac0f2897503ce25ac0c389a102b634d205ec405199e0ffc1fb8409004a2a2c00f8ca3002201445668d47017a0894469822703d607944ba81e912c2042c0a080090162324c0f3896b03b606a44ce85f302322bd41ca819f060a0fbc0de83e08233079c0f5805112d62b3400480b1035226742f983f703ca25d40ab8199106626f408c880d134a18841e281c2823300240f381e5199e07ac028897512d6055c69a8185003e328c1ff8405004a10241fb8a8b00222b346a380bd044e07a44b081410cba01dc0de8d4f06220e1431c87ad134502f60f581e512ea07a44b0810d1322042c1ff840508120fdc5458985016a090c10c80d1130e02f468140b183d607944ba81e912c204e44cf810f1a610146667801f004a2b340048011080a0ffc20483f71946351c54580510082012412f81190c7e17b42f9813108160e5414b80b1016a))) (q (ReplayFast.packedGroup 6 0x185c4b48a11029a1f145288ae509fa0ecc3d687af11aa1c7435a877913ae1cbc57085e70b1622146a792e50b6214f23bcc1e702ba056c528861703ca28440a687c50cba0ffc1d987af0e3a1eb446a86b5137e0d0c2c8866b0eae07ac0f3896915ca13f40ed86670cba1a8c3ae890f11c617a42f38add24c22b821d9c1eb03ce05740ad896914a22b9427e829f03ca28440a687c50766185c4df883f03b608143c485eb1cc21afc35e8ab715ba1de44eb83430b22221c4718799121e1d723bcc1eb03ce25a444f8cc90096012456d86a1155d0ece0f381e5153905760ae866708120ecc3868c2a876707a40ae8a570ef230b42c883430766254c0f38ae303d6266c0f28b4f03b60ffc32e81bb109e1eb43d7870f156206641ca8bd90e6a16da0ccc19909fa0a7c44383ef032601644e880550362050a0ccc29f033106ee14f859106860e743c88199837606d40cc4791873a17e427e829f0b220d0c44381b302951de61d9815d03d2295c0f381eb133607945a7883f0cc610145328791067e0cec5c38bd90d3a2844615814d09fa18843b181e914ae079c57181e5169e076c38e87330e62308c42785f30b16218a1d9c15d12a607945a7883f03ce0ffc32e87c50f8e326c0a6884f0ef20eca3c8c15d156229943c881e914ae079c57181eb133607945a7883f03b60ffc32e840907de28ec4f6805913a229b440b8857183629bc5c38049103e308c53387af109e1a6c2fc84b7045630ac0f684fd0d7e03ac5d1807b04e929be0ae8ab114ca1e445374ab183ca2d3c0f38a9d878a14ea532c1e702ba2b8c0f28b4f07fe19741ca839d17b229944274a6f83d2295c0f5899b03b60fbc53686a1183529b64e8858f1019299e38e872f109e17e43cf479183d6266c14d829f170e1a74615415d907e07ac0f281db126e1e440ac838f12f60574322863d0b16163c2c88b6f16ba2dd434c894f14c624cc14d829f16361a7c5b94a6383ca0cfc3508b1a929f198c20281e5125e1d8c38e872f129d1a660f281e714c505760f2879102b2079c0ae8b1b0d3214ea0cbc33f032d1a6649b833f03d607940ac897b071e076c3e283bb032d05760f2879102b224dc41f869902ba0cdc1a1833b167e2dd459a869d0f662dca532c7310f5d1ece0f281e702b228440a681eb12f613f41c7866303b6159c53e89dd16ee1e2438e8e790f3e24ac49688f711c61ecc4f3415d83ca079c0ae8a63877614ee508814c82bb1e440ac81eb03ca25ec333840902ba0a7c29d494f8f3e2dda0aec1db0f22056434c838f13da0ed449b815d028d15060a383b70a8201040218a4a901b012c0a3469983ca1f2c3e48b730d3a2dd20aec1e50f220564333840902ba1f2c29dc70d16e505763c881e502b224dc0f5897b0082057402187e9112a23240258b5d129e0e3c41f866303b6079c333865d126627b41f788d1076a0c140a183b7073614ec5b784210852388c25d86990d6a19dc18987150a9d14ee1db81eb03ca199c32e85f30532067c03d87c3098212fc6818419101a14ec6a585630a35065e024829b032e051a3c8c1e70f2228745824a618e8e1ed250ec65d07fe1eb43d7870f14221e5e35b878e8f2307940f38aa5077224dc1c88a1d16060d0c2c887970f2228443c4479783ce079441f865507ee39843df814d03ca079c55286210f8e07ac4b681db14a22c0414f84fd1266221c48887970eb9294633384090e1928763c8893714221e2450e4a318e662bea50ec83f1cc2079c0f5896d03ca287458086bd0d7e0e6c55d889f1992012c0248aed0d422aca44fc1eb0cce19740f4889f0d4211bc9558064913f07ac1ff840903d201b4033823f113d28760f381eb12da07a434e869b156601b40248cc8942319541fb87c08f1b1adc3c6483f8caa0fdc3b287bf107d28360f581e512e60a7c5a849d783ca079c5a9815b15cd08160f281e7040926fe0f281e703d226fc0ad89d693c72c0c0ac8b7493bb05642fc8b76926f07940f381e913c605644e4483f8cba0ffc3b287ad03d607940f38667029a273c4e0899b13ba24dc14b829f107e2e24615493783ce2b8c32e83ff0eca1eb461785f9073a07945a78621078a07a452b81eb13361f140ed8a0d126624dc8e98a1118561d1c616869b183613ec2c788869423076c49988fd03d6279c4cd4a0d83ca2d3c31081e914ae07ac4cd87c503b60cfc1a18b87185a1a7461584fd0d421c1460d88fb0b1e238a4eec1e503ce053432e83ff0eca1eb44e789c10cce102438686f5185527660868337142207124e7c1e503ce1db43b482ca938307940f38767040b08145aa49bd83d6079c1ff840904ea009c05144999b16335c24c8d92913b0d14197461980f20d842da889d0f6218624d2c0ff001208e410f806b0d520d241e649a3942a05ca4cfc2a104e92666227890108aa156c4e343f3933240f2168c0fd020218cc0ea83f107e60f441e582fd05a1267681e88778b6221dc4ccc5392061264e080836905a90d3e1a7859f02a52646143821c930f04d431781d4930b1ae4245497980ea1fa22a6c54b0a9a05ca4bac4ab0919229e03c89ce808b01dc267847f122a229c022929f018d0326267827b019125c62288501120125ae2cc859f0a511f6e3ed844890572b1c2d9882a92c3123427f848e922f1abc38787a50f19245601684cf25492336457847e8403) (q (ReplayFast.packedGroup 6 0x55c20081db0286191431e8299060a2ac41f74143813a0ffc32e871d032230bc3d586af03d6266c02a8ba301060a5c0f48a5712a6100433181e503ce077c60d81430c7e17dc2f989e90736308c0248429170e153c38a83c2828707ac4cd81e914ae01545d181df1836020c14b815703ca2d3c20081db0532241441b830500920ed45c381430d4206cc3bc87c907dd06460f887790e3e308c3908bd903d2295c1a1819103d6266c02a8ba301060a5c38e8157013a1aec331840507fe197417e855903da10a41308c1b14da21820f8c1eb133601545d1829703e230ac3e3815703d2295c20081db15621a7434d8b8718360cfc53683ee832307ac4cd805517460a5c0f88c2b010607a452b81e7183a029c0c887790d3a1a6c44b8b86832307ac4cd84f700aa2e8c04182970e3a198c20283ff0cba1c8438f8bd918460bf42ac81ed083236aa02ac71d03d6266c20283ff00aa0b2c0c8829b053e2e1c615869d0ef21c8446b8bd88323015416585f903d6266c0f28b4f013a1aec32a866703e230ac36f8c1d09ee02141ca87f1116a039c24f80ad017206421cac1eb1336027402a82cb03e230ac36f8c1d02ae20e41db41f18bf21f1c0f5899b03d2295c0f28b4f0802027435d81db03ce06ec27e8779156222cc47d88fd11ee01643e68b870d42284460d814d0b1e188446d405582ae07ac4cd809d0dba1b9c6158c1d010a17dc02a8839033d01560f5899b09fa0a7c04e86bb0caa199c3f888b511ee015424f8703015a133c0c8c47509d630820abc40103ca2d3c0ab81eb133607a452b8953013a0ffc32e83e5073206441ca839d17462f6461786dd0daa30ac3968049009607c45c38c1b0e3a25543d5871707851cb60f5899b09fa027435d80eb00b22e9a0f8cba3013a1b545ec81eb133607a452b89530092012c0218041170e306c3f281f9109a07c41e1872d1b7d02ee3d184f7017510fe14f84fd087d1e6e0f381eb12da2b8c200809d052e0a7c55d86dd0fad1e663898d428df71b6c4e046bf89fa204445940e583ca079c200809d122e202c0a3815b0a82053430a87c503d625cc2f689bf0e3a076c39787311696039459841478802202c4df809d122e1c7435d81eb03ca076c0f389691536150430b814d0f8a1e64397873115c22b142f380e58b160cec6b285b50b66353c29e86b10d7e23449728ccf0df6221407281468f33079c0f58969137e07a410289c10bd61e6c49588f711662b9434e869b0f322aba405c09d122e10040f281e70a8205343b68d6485cb07940f38401013a245c2a0814d154a0ee449b871d03b60d744e783610e622b2c19d8a3b162a0b923ebc1e503ce2c040ac8b728f2307940f384010caa0fdc3df814d126e07ac0f4869d0d3601b43eb87910092013c4d047d783ca079c559815916351f36024833f01d60644499479f83d6266c0f48a570d3a1a6c5c3879980da01243c8ccc9198a1ec465f477988021de461642cb880207940f382ca849f09ac127477983ca079c4f1476b880207940f38bf1166e056c567472985c21ca428b46e18d5e1b844f847258f9a1e22382c03525491c0620b86768df31ac435fc4b309191af6087810d1329161e0f581e9047e01921c1c1eb03d211bc03340519b0a198c333838308e601422a0c65507ee1efa29dc25704a512666c58d9303d6079c2488499092a029c45489bd1b09027604e840183ca079c0c48d3487671efc0aec15d0ed61da45bc415d92362d3a04ec3b303ce057404e816703d607940b0896714a22a9c27e829f0f9607a44d98663080a0ffc32e84010f5e2aac2f58391142205341dd853b0b221d8c554453b83ca07a40f389b30cc6076c443833706862a6453e8aa888030ecc0f3815d013a059c0f581e502c2259c5288aa709fa0a7c3e581e9136620fc0ed871d143a2aac2f583910f3e24b4471858b0b222a84554873314222a5c0a6833b08010ece0ae81e703ca14ea115c7c1029902760f581e50cce10241d98973013a13f43868b50813b199c204870d02ba26fc04e89d70b22076c0f281e707662a6c2f6822b1422053430a88e311f607ac4b98b510dea279a0afc6fb028d027611581e5076605740f38541013a057c29dc6150a7508ae0f281e70f8a14ea04ec1e50766079c0ae89bf107e162c2c3858f16962d345a28a11029a1af434d8a0d03ca2d44508854103d625cc32a83ff0cce197420481e90d422c5c024833f01d6202c02c885711f608ac38281ed0df22d2422584e50d72184c46a848d04ea332404e80648d7b07940f5897303ce2a6c333865d00f602143eb8b468a8307940f5897309fa13ec5a8869b1689057e0ae81e503ce0ecc54d85ed03d625cc4df81db11c62214325892d10b245ec97282e70df6057c5a8869d0d362c5c5a2833f1019057e0ae81e503ce0ecc54d815f0bda07ac4b989bf107e0ffc333865d0e020a7c2a0871d0f5e081425b86bd0d7e2d1c101872516961de4598833b1372203403d87d716891de60f281eb12e610141ff877900f603ac02482fd03f22c5a3bcc3ff0cce19742048275098219fc0fc84290d4d1c960f281eb12e6079c54d83ff08121c9446c8b3100f609d40f681f9162e012419f822a8a8307940f5897303ce2a6c1ff865d15b22d543d7872f0e622d2c598833b072a20342a043b382ba26fc0f581e503b6079c1ff865d02b6) (ReplayFast.packedGroup 6 0x79c02a8aa503d227240f5896d15c62524200809d080a0ffc0c8811d0362064c1f1838d06b60e2c55d8acb0daa039c3bc859102ae0514024804b15662bb40fc82fd0f320f0a0abc09d03ce01540c88ae3032610041c68abb0dba1f5c0ab86bb104223dc383419383ca079c200809d00aa25240c8811d015a2a940f5896d01722be40cb814d0f8a06c457183b903d22724331840503b6064c0db8779032a27b41da81450b161d8c3978afa836f16441a185b8832f195433383f70f7e13ac37086af0919064e0cb81e700aa079455281eb12da047405b8ac3080206e4056819115c60ee40f489c9129202740ed804900962acc57686a10ef21f241a1887d13da4b5496481b70d5e064c0e2814c8327079c20483f70f6a1d2c0c9419783ce01540f28aa50802064457183b903d227240ed83ff0cba065a08ec19103ce0154571840103ca2a941dc81e91392076c1ff865d023a065e3b2835d0f561c742a0814d0f8a0b943bc859106862e144f6411d8322079c02a8ae308020794552816303d227240f5896d013a065c01f80490086010455987e5109a06ec1c6838b157607cc56586d5023a07e436b8d0a837707a40f38055139206440f5896d032e0124559804b15da1a843bc83430f922b8c0f28aa50772252404e81db07de27b442292c9036e1abc0dd81c58eee0f0a0ddc09d0d5e079c02a8ae303ca2a941dc81e91392100420281db07ee05343c786210e2e07144ec810906562b5a0dbc1e903ce01544e48ab315da1a843bc83430b220ffc32e87ab0e3a1d720cbc19102ae079c02a8ae303ca2a941dc81eb12da0274331840503b603a402c81970ef21d8c0ca8567122e2b2c64d838b07dd065e0f381eb00aa25b40ab80e900b2064457181e5154a0ee40f489c9013a198c32a840503b60fdc3e483430afe0fbc084810d021e0e341c58ad715fa2aec565832b0af21b5437182c30e0106560f481e700aa272419d80e7159506460ab81e700aa2b8c20081e5154a058c0f5896d059606442fa85f107362bec0a18a110f1206540db819701d106de0f481e7139207ac4b6804b008601045768a4b033310a471141978286079c02a8ae305960e443e381e5154a0ee40f489c9013a1aec331840503b6202402c881707de1e741a1871d0ec61de20caca110f1207940f384010322050c02a82cb0be22bec2fa839b154a07ac4b6809d0cc61954333865d015a06c405c8d7915f213b42758119095615420c9c5e515ad0646165819102871d9432a83f703ca079c20082cb00aa050c571419183ce015457183910f8e055c0f28aa5077207a44e48401013a1aec331840503b61e84496892f12660d0c19d8779159628440a6862111c6162c518876282af079c02a8ae303ca2a941dc81e9139207ac4b68401013a1aec0ed86490c7e13dc27e839b0fae1b7c36d82cb01c2055c3d0892f12660cfc1a18ab302bb1a743bc4157880219540f281e707ee1d940a1c76901571efc0a64055880201540a181570d3202aa0abc1eb03ca100402a815912f602740f387cb0f8e1f5c5bb86db0dba2d8405380851921050e32a83f70f8207ac0f2840100aa05644bd829f0fae02740f3829704061b7c5b080850dba277416589370d76057425b892d060a26e2055c1e5080201540ac838f126e076c0f383ff0cba02ac31e858b0b22163c5b7877916ba2844531814d1266253c3b289cf0e5e1eaa055c1e5080201540ac893703ce02ac19b834306762cfc3bc8b35142205340738789139e1e443d987d681cf198c2b340ab83d60794200805502b225ec1c78937013a1aec0ed81e70faa28ec1f788f714da02ac0cb80e70286221c4ee85f707361b6c21f87d68287100402a815903ca2c6c5ae809d0d76050c381869f0fad050e05681e5080201540ac865503ce199c1fb84d316d213b42258b710c3608aa073c1db00aa0e3c51d80ab126624bc3ea87f103d60794200815912f6027435d865503ce0fdc0c980e70c6e020c042820307361b9c16587a10eca0eca055c1eb03ca100402a815912f60e3c04e86bb03ce13dc27e839b0fae1b7c101808303290156200809d03d607940ed81e703d22d3c52b899b02ae015405581430ef21f242c881b7122e15040a683c50332064461541938faa221c3f8819301cd06de0f48a5702861de42c887c90156055c0f5899b03ca2d3c4a98401013a076c0f383ff0cba077c61581bb053e13f40cc8c2f078a06dc0d987ab029a15fc35787770092012c5c383c31835077e0f28b4f080219540f383f703be0f1411541df83d2295c0a187790b2202ac02a815703d6266c04e81db03231f2435d88710eba30bc48886dd12660a5c5d14143815601540ab81eb133607a452b8401013a1aec0ed8ab10286326421f8c2b0d3a1a6c5c3806d009233020a1c401156202ac02a815703d6266c0f48a5703ca2d3c04e86bb03b6079c48b8541029a1f140a18c2b053e0664499863d0b1624bc61187a30e5e30ba0a1c1e503ce100404e89170a821e7c0a640ab80aa055c0f5899b03d2295c0f28b4f0802027435d81db03ce0fac1a1833b0ef22f64508814d0c42050c39887330596308c2fc858b0f4602ac4968083010a238c5d1839b09fa1b7c615414383d2295c1a18779066e1dac3318a7c80ab07a452b86630e3a015419b83430ed629f43bc405583d6266c02a8ba3052e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c483424f850a0872115c6690441081613f822c833b007c0ce42038d0e29720fcc6b3049d07c6358897483bf1c644bf41db81fe20a20e2c623058d06ee15083bc83731adc3a441b78d6a103a0bcc0fd02f106d633f860e83670dfc41a4199882e23d20cbc6b9091906561e88986832716944c441918b2e29f20b0c10508a5057e1ab83cc82bb1ae412a40638b46018a0abc7191611053e3458c1082971c6453b41458c0e203a08ec60d0fdd03ae20a836281d30d4c0a740e78a0a03d2072c68905e20822070c6b70e4502ee32c865f0a0210f421d86870aa502e625686c102f61232055c3f508060c9a04ec5e30c9a178202cc7130e8101562ff87aa80930e943bd87aa80871ebc8bc87aa808319540f281e707ee100411580e508020154020816103ca07a40f3816713660d0c2c881eb12ce1f2404e86bb03b61db430a83bb00862aac2f583910f4224b449788e3126613dc27e8297153e2a9c36f8202808701041dd805501ca10040b081e503d2079c0b389b3068607ac4b387c9013a1aec0ed80430bd22a7c36d86e7154e080c1c6843e808702742008055008205840b38043077618543b680e503ca07a40f389b30b221f240ed888325aa2982021c1e703d607944b384f709fa2a7c36d8aa6808303943e48055080202740f581e503b6079c4df85910686016448b804102b617b44b98541029a18540a3805503ca079c200809d00b2245c020815b0a82053430a81eb12e617b438e80e5137e16443e481db008613dc471890f0175010e02a84010082056c0f281e7013a016448b8541029a18540f589730bda03944df83430b221f2435d8b470086012436f82030732020c482404983ca07ac4b981db16a213f408e404383ca2d140f589730b221f2402480e7162d010604e8059122e100402a89bf03d607940f3896915360594055804b0086010456d80b90bd2179c2d58add1496066457040b980aa10040f281e7153607ac4b489bf013a016448b8541029a0f1430b871d01ca0d0c2c887c903b602e4074890f1222238c49984f709fa2b7457286df0db60382074c59101771d1c3ac40b983ce07ac4b4840100aa26fc055804b15b60124557829f0d3e2b92055c1e503ce100404e8059122e15040a680551536185c0f589690e3a03944df83430b221f2435d81db015602e457280e907ca0a5c55b86df0dba2b7405d820481d3079c0ed89bf03d625a40f28a9b0c2e02e457283c502ae13dc0ae86fb15b902e614f84fd02ad02ae200809d00b2245c02a85ab1ac901660f581e700aa10040a5815b12d205944df809d07fe197407585eb0bd2179c2d4820515ba2b843d586d300b201240748aae80b30274200805501d617ac102814b02b6079c0f5896901562b9427e829f128e03944df83430b221aec0f28059015a06c405c814515be20840cb88f7029a1bd438140e983ce2b744a381eb12d2012c021804115b6292c1e184290e2a384a02cc1eb03ce25a427e829f01d2016460c40eb83d6079c02a84010296056c4b480ab15ca185c07289bf0b221f2404e86bb03b61afa055c1e700aa10040a5815b0c2e03944df85910f92027432a81e503b60fdc0c8815f155e065432588e305ce24b40c98ab701d62b7436d81b3015608120c9c19103ce1aec20283ff0dba081445888d7158903ae0f581e712d20a5c04380eb0096064a0d9c1910d76079c36f86db01c21e84102419580aa10040a5815b03ce057c55781eb12d213ec0c9c69f15b5057e04e840100aa056c0c881eb03ce25a430b80e5137e0d0c2c887c90caa07940ed83f702be13dc56e86db040a064c055c7650ece02aa0c9c15b03ce07ac4b481db137e185c0c8815f09ee2b7436d82050dbe0384024829b0d7605743d081b312520ed40a2419183ce17ac2f482050db62b720afc0490536055e0ab864b05ce03a20aec1eb03ce25a435d81db0c7e13dc56e86df0db603841028933125e1e820a5c0e5080201544df8343013a198c0f581e503ce19744b98a9b02be2c5c0248a11029a052c0ae84f709fa2d1c5a886df0db6080c3c48399010633fc21684b90ab22d2a0afc05503ca079c54d85ed03d625cc0728401137e0d0c2c887c9013a1aec0ed8a11029a18540a380e71689052e200805503ca079c0a6815d0c2a2a6c2f680e5137e16443e4809d0d76198c32a840503b60ffc32e83f703d2238c49684b7040a1eac357878f0e2e1c540a58109065615e4400415d87fe19743b287ab1381039e0f281eb12e6076c34f80e6828f012c27d811d82be192a073c6bf16a1039602a840101ce056c0f2816116a602740f3811d122e1504072814d1382359208ec40100aa039c0b081e502b62d4c33184050ec5039e02a840101ce04720a1c01b14d504760f281e713ae059c55440e780aa198c20281470ec5015620081eb03ce0154571896d01ce0a6c14f8ab30fae057404e805501ce10040f38ae303d625b414f87d7023a1e6c165829715761b7c57985f509ee1b64368829b15660a4456183e907da079455281e91392252435d81db07ee16440a18145021204340da8ad711c621ec49688b115960b0c33b414380aa039c3cd82cb03ce07ac4b68297157602742008ae3053e1f5c36f8af30bea0f9435d881d102e050c3d04157836206e44e28144823b079c0f5896d05362acc0f489c900961a7c57640e783ca) (ReplayFast.packedGroup 6 0x1fac43680ec87e70a1c4c043ed8d260e4e34790a4863714e422941818a7213f20bdc06700ca115411186ea82d723049438125a5a6058c09140958012123424580b90a0a03dc18d83fd02f60252076c66b088d02e600483ed014a028c1d68392812f02ec004866b024a040c07d854101da02e41f6849107e607a40c0848f09c20d74238859900d2088c11c809720f610ac840816b20d2007436e885a88574594348913c812f0e2c38380970d9a10ac34790a2885710ac29c86e0885710ac80390570ac60b845f2442b803a2cb442d889105c24a3c4c79004830312040c080d287db0024246817b0145049605d85410cda19ac07683ed024a041c1f981e90856123c270896b06b910ae2408700829321b449041258cd603b41f683f303d204940a480d309c20d721f9c00917a10fb60768009091a1c0c09440bb8a820fb433d80bb0da2040407e81050cfa41ec1f990791d460054840901f201241a429c842a87e7457c1f98a8d216e4414763842b805e185a05dc6d1020203f405d842a87db1504368810101fa145421583ed020a03f427a43ed81fa04042a086d10a2a10ac33d810101fa0fb4328871f20263ffc74c8033002a185c29c867d200d1c7e38f80150cfa1b6480e849f20511c7e01e85631d3616c428d88c90776007433e8ea08db300f42b183bc8ca303f48058ea5211a005424f867d20d5127e22b8539093e10921f6c10101fa3a7481a90010ac6405c2d8851b117e499433e83f3151a0fb4818442b8db21934328864f0252067421586db8cf212ea0cec0ed0012067228ac5150da203f408280bb09eb1c7c36d872d210e0054080810520460eec44a84f50cfa41b227ac45709ea19e4849472d820a3a9a365c38104a502ee368810101fa041433c80ba8a2b19e428a46698a72185a28ac67b0cd2130c368810101fa041405d867d0a29185e2d8807905e1145608080fd0a2a005436590070066402c80786171ffd1b2e00a85630d9641ac453901c8e5301e42d883bb11991b2e2b1803308ae1f6c2248539113642341dd90288a2b3a6428a801d1d4114567508e9b007a158c7568ea50a721452334c67b0d96130c36881010cfa45548ad8877220502ee07680090cd202ec39184e50252193c215819d833a03a607480688d971b4420c83f30986040407e86cb0cd21ca4546872c8d9704040048271124e26041b380cd0d951ca626186690e511cb601984570fb61a3c2b190ba8e533b244ce8ec28cd31c8c33481288e47193432c84e48e4319e4909471f806600f475c47078d1e4252381c60101451c0607686d90c52034a37dd07f0ddf1a3484146e3802a3a8236ec53921011b4636e907f0d221b4482346e18d1e41c236ec68f0d2e413c368c58d0da11b6e082868f22e91b66076926301a61b561ea81d48da71b3481946d1850e15fa366c68f2075097601e825d131d14562d888b70a290e4e1c9809f0d9902561c980950d9b180424646cb8142029430583928d87038c58886630aed1afe3128c168d3b1d6c93589b509cd16a65518239043a087c0c885a88d372d0c21246998ae2114233ac35d02e61364245466f892a2ab2078c0f109d519a627f84ba8ccb19b4335837305ae0f3c12a464b891e122c31185fd0bb919267dc85391f65191626e835c8c7f02844f980a880d70024235806a8b2312cc2c88c268c7b079c0f580a08b2318942c8865909d918de1d3839f0c2518860fb86cd11c2212230ed2850a2d186e1e780468c33275437e4617892a0e6230ac3f5080608d44d544a7878e038a1aec4a706b9183e26e89fe8c1b08e410f45f9867e3dd22f8c3c70be117d633685f48bef0e8c1c945f58ad62854296442f891e258421745f1879208822f6c64d0c9e15622f1c52d0bc614c22f5c4c90c3117961ea81d88b53112c2d485e48bd3002405045e7854a03da2abc5571ef517962258a430d55178e2fd85588bc315ac23384508b733ea43468fa4886f07d421b884a8b530a9c35545918c4a1b1428284ec8aff19ac0ae8251043a088411b88f1055115b612b83590c25159e3f5886d0889155e1708f6c8aab0b8422245419ef214063468f7c89fb13c421244f78b6211f225cc84d096f21ac222c44503e9127e448928f131d114e170801d0a2e1ca445f884724ca07dc3618b2c888b088c5dd82b8887f1a3c7bc4435873611ac551823909b2087410f8c0103221aaa216c23900d510a646488950a2e1114212440f9f721a447f94401820a0b4a1f7c6951fe90f8e1f18fb687db115c21243eb88ce15b422843e98d223e921f2c7570e4d0f8e3468fba879b17ec301848c878b125423c43bd8776232447343bb80f21fa21dcc5b10df90ede07f8f64876b0e040a543b38cde12821d2c257104906de2e881b7086a123a1cec5fb02e50e4644a8390873711ac22843998b6201e493b4395915e11f21c8cbd708490e3e170886e871b0dfc481438b8aae195c2aa436386b209dc12a405d89860172070c26d01c10d76258817286af1774020434385c20d842d99292867f14e47bd43058b4e0c1219dc1ff091d0c16248848c85e3097428c40538d66014a022c02d00890b9e11886ee840f09a410342e5878e2af2165c0770d9507860f0861c858f00842c3429f8496223a14dc3c910290a6622e8674852f199411042918d72304a05dc4ff017502f625580bc84c3)) (q (ReplayFast.packedGroup 6 0x24ae0388f10925300bc74348fd9192225453584250922115424684510b4e494239ac7350f0d21be01d8a6a86c719ac01a807503621f84535882d0922123424585a7098605c41b188048e9322cc46a40b98cfe02e220fc66b0675063e2ad85a708a2123422a8491083d03660c780d8833b125447e412982520672320c6450b9a170433a42d1918e04bc14b40bb935e094205cc0bb0172190400e82d08c8340bc437857f8202405a168c0b901761254168857f0cf623dc3a486410f421e3634890268e9340a43a4803b073115fe168810111ee1e3c178c69120c10b461f68929120a190480f42078b520e6a05dc0b901761064288867b05e219b41c582070afe14e400e8293083a40bc40b846b1546040416884df150e2d6a2bfc0b9017619ec178849b0922081c29c88d5133215fc459878d0a8115fe2bf86bb0cd6215c78c84df012a409c21a88918d2240622bfc6bb0cd6055408088571e3e137c04a9061086a09ee3489042840f1e74103810104f50bc635d80bb0cf60bc400e8293073616a446c43dd8d2240b2178c0b9017619ec178866b04f614e421388f9133222442ad928f0736114428c845508ce169c1ee84e10afe1e3626f908b0d2220d22bfc66b1a063a0c7b9802f0c8a1dac78644e1806a1f7a1eec8571d36405c69a84df0c8a3d9c4418f1884f735748469029118e137c85184c311f6201413b827b0afe4142178c66b02aa040442b879d205e350c46384df0a7200747b684e111aa00d42ad87e908a201bc1ee84671e3e169c32240bb81720fb433d90810a721e34248849b07da24a43359059203e40cc83c8f23003a123405d85a7006a0bc23c6c0b907da24a4336866b20b2407c36e903320f22cb4466889111da4a3c28c8a750b4e421436583810f1924a608090588f1b1e3412b89f6817319fc05c491b82e2046c15e4917905a05c2487c277061923f627b89d3114a115452740b98172125448788fd0a72245c0018a4d0ab60e6c14949178172125448788fd0a7223dc575875b0e3e40ec348876c91fb23f447b867b0e92244634890a2921f0fb4487801d2065243e05c83ed120e14e457590330eb61c7a483c3ed120b19ec840490388d6274a47ec01d103923ee33d8f7a91ef01dc5d840b98cfe02e2322c48f0c8a123247ac1b11a7522d645a842691cb0fb48938691221902e605c888e867720cc19d48e189be20cc46348db918e04bc11548d59192225434d40b98e3a14e446a8817017223668168691207502e635d80b891af1a3488540b988a608441f6866b206634e43b68435052e231c01a829304fe13643ac80f700de3c6c05c84910c8a23e42338b1291ab14e41f6866b003a0c6c2ad871f0eb62334212845508a241e2466c75b252222de59688b5860a1462459c03512f11b46185803b0cd601d40d887e50fb221ac368830c9163227c33d8ff31cca137c463489f8cf6487244bc49b110507fe24081fe911f19ec442d0a30d1a42a2441c25b0f8521f61e68a150aa10cee4d384df06751666805900f0b32218c7ff41298cae197c25d812890f7417c082909290ef416c082908690b701e42d8926889ef01e427b47b58f6a041442d48718a722002437c67b0cfa40f48188863892a1902430c3cb03a9216e3da80ff200921663a381032035215e82d81012041213e33d9232909319b43358a80908b401c07f906c907f400c07f904a9073132c23f47578eae400a41bd04b0206406241ad04908a63dca417c4cb114d20a633f88258cf240e2410c67f101d207e19a88e4903b19fc3ea48178cfe40d2406c6791019205684380ff201520468108103210d203e80080ff206d203684980ff201d202e08190369013424c08190248f6720243d980ff1ffd20260aa81030f65200633c867b213d1ffe33c867b245d1fc633c90888c8301e42d88641086314e421847ef8d1e422a3edc01d00363ce23ebc7ff10991f5633d903c8f9b19ec81447cb8cf61d223e4c7e50e3d1f1e33d908c8bef006c78d416d83621f840a8882d06b205b412a85a70bed1f1689f84531f411efe3cf80ff0cf6404a3dad00d01fa41723d9d00d01f6408a3d5c63303a91e8e7ba845320951e867b3845320311e7e33d90968f3b19ec831479b8d1e40423ccc01920611e4629c85988f1f3db42299042874701c43f441a7834e0e8c1d6c3ad04a51dee00480171e3a39fc22982e7840a08c41738127043d1de678b801b200d1dde793801b20dd1db681684531ed11dae24d807114951da629c8f2a8ca306c432847678cfe40023aec30505c51d663358a6b0fd212444648b7f09191d5e07d90188e970b8425c4749a0a2114c7bd4747a0ba04048114733a53e0312398d06d020a415a397c171105e21aa09ec93b0279036606c80a08bef123c097c27709862012054c251067a02a42fb812e8e0319ac38080750362130c3ee9259091e1cdc12b85a704a60d640b8472d84f6201231fc68f204d081e00e903c825f22a4152826900120a3431f8207025e18dc17b471f85c21baa381c5d7091d1c0603a866b24b20e9440246eb909a21ac07646d186c60af2054c0090962123430080a88d9b19ec70e4661942e219a328c3611055166680980fd20c50bc603a82f08a2b401407d901a89fb03ec80b44f5a02603ec81444e1952a2cb2238c0fb204d114e2c6866b088f0a1c33089248857) (q (ReplayFast.packedGroup 6 0x40fa054c72f07d20edc054819f207102a61f4872f0a721d140c7841f0e3a0edc0aa82b50cd6002420c876d1eee01d405487770eb202e4016904d05ce3aa23b6c3b70116403a3a2c3e90e5e0edc336866b001a42244be819f20691cbe1db88008b071a3485043e9876e022c406418f8cd6232444a8519031e145a1dbc6bb02aa0ad420c858307d20edc00e872f0faa1c74546820720591cbe00d841f011619ac20c868901521dec3bc43b787d2160c20f86bb076e19fc20f86bb111e1c7429c819f11aa3da48168435149225e21dbc08b0f7e0edc410883f0e3a01d43e48207005a3a6407f8ea68e5b03fc80843e987d20074348867f20750fa63968583083e022c3978539033e235405c867f07d11cbe1db8075006e19fc3e4880e8e5b19ec48843b7876e1cba2c1c58303da205a2c1c08b102a40d43e3819f803a1ffa054c269015224fa05cc03712f1022e045867f0b05022e33f80b90206022c335872d033e12548168d39202e114c14b876d00f22a1c81d8277006a133c3b7472d842219fc04588d88e430c2c4fc40b98cfe022c05c90368e030c2c54846d18d1a3aba0cfc67f033e022c816419f8cfe067c2c1c08b1049067e33f85830d76067c081808b0cd640d469c90170eda231c14b84c304ee2014149881d0e3a10d22c1c67f01161b4a23bc02f0cdd067e0cf808b0172160c33f807505a1067e0cf80b901161c820cfc6d108ee067c04580b90b0619fc01a871d011602e438080171d9619e410347018cde19e48b94477833e02e43688477002e412c38e808b017219fc8b587011d9511de04580b908ee1c8633f913e88ef067c04580b908ee160e33f87c488ef19fc04580b90cd636cc8b588c7052e130c13b880505a3202c883408b8e4202e404582d1020a1e8a168c47701160ad405c858305a21c8604581050172148e348909485a3007429184770116041405c866b2096421c6a882d08da302e43cf45238116041415a80b90e8d11de0458105033f02e4057c3ed20f5022e390803b033e11dc057808b003a02e43688079155a12542914721833e022c3c747018cf210d2368cf6d083e416a0cfc477011602e40cf85839112148e33c887a833f067c00e80af08ee022c6a1905b118e130c3969060833f007401a80af00ea1f9442687d9036211dc045904302da088c9388257033e00740578477011619ac6a1904305a2416a23bc08b05eb0fb482c41298212041a057c08b01722162055c7eb10da155204bc2230a45022e04b808b003a02ac0578701025200ec3e4807905ea1fc2094c01d011602bc38080ab012e1d1409442f5883e1502094c1290cf24132094c01d0e3e2884380871d08a619e41038e8e815f025c05c8679101102ae04b808b07da02ac05786910cf24862057c01d0e0219e449d40ab812e02e41f680ab020619e489240ab87da1c8204bc08b012e106435d82e1003a042423b803b06160e3c3e489a910ca096c42381f5044a1a4405580af02aa01e42a0841f1df63d742358128815f11dc34880b9015b42540819026815719ac045801d08ee0c2c4d4825704a2094c1e4803b0f92084404b82e10e3a07b405c8109015a22243688811051a0ff42018409054a02ac17a88c7131a137405781d9165d11de00e808b012e160c38084770e8b01e43a28f6b083e20d223bc01d0e021c7c04b82e10e8a3dac20f84770d1a13ec8d3474588a61502380c03500ea1f222c1c0b90b061e8c08187a08b0702e441b80b90116025c0568889003a00d43e4806f0b061aec38088110e3a17843358f19086a183c04a8d3506b91c06895868d225917ce346922a8b07040c29ed0950d1a426204bc58305c21c7400e81ed01720fb449b821100760c2c1c787c91352219412d88470a7a07d4112869111ca01e49058ef3012e3d622c1c035003a02e43e4807507da407c1f6853d820641ea045c79d10ae14f42c1808b00ea01e42f9841f0d22213a2f9c5f30cf63f9a2f9c3ed0d2222c2045c03b003a200404588fb083e19bc3e3458387da1a4444f453d90ae241c04587ca89f7125434e4477803a469424a869d0dd511660f28b8f050a0a5a1b1c637069a0bca045c08b1001067e03a801d006a1f8441681b10cd6094c128835904ee05c4402847711ed05b610f821d05fe243a045c88900ea007401a87e11032001c3fd81b101720fb433587c70e020d8c0b682df0be6160c29e88d1119e20f43a2819f0936096c441876b011613ec22c45838b06162c08f493b87da46642298fd8926f0fb482384531ee124be03c866e89c7138c26d8172925b133c90a485790ae1f32444c01d092a23da42bc0b902061e7a397d087083e3dd205cc6790171186622a89d288571cbc15e40b98cfe02e400e8946817319fc05c40ed8b62232445788e70ab6186205cc0ed017224b42158101126e26642618889204910ae496893711aa02e481c905f08562002076c67f01d91d262eb848c81db03b400e894881db24bc07687490cf202e484445a9873619ec2d447ff8a722354215c2e108551d2620f80b90cf23dda076c93b206a253c49d892f017223543a487eb10da215c07682e10ffd253e49d80b90a721ffa49dc93b129319e44a3c0b9207124ee49b867906c602e449d8101204924ee05c866b119a417c38f8800926f14e405c8800926719e483e492f8cf224b605c83ed20f9) (ReplayFast.packedGroup 6 0x4f21f3c68d21450d8e04a82b78d1a11c209ec13d012a1a34845413d812a022c23c868d10210256325905306c60254409908f20a6025440e806b003a022c09e83e682e300d40d887e10fb2001c3d9816d105a211c17f8223044207d413b82b700bb201402e8170827b14440aa807511c2003433b870f056a1aec0048d61215a041c46382970b660d8426e84d917ee30043e381ff148a3abc0a9802d0fc20b8c434855b02790f9e4708f7c812b192c40e8511056a414c40f908f012a0d8e1c890a8812b106443e809483ff119c3af86a2812b022c00686770e1e01ac19d8f7d03da1aec0048d6106c61f1c75783e703fe025444b8f2c87cf358435d848d09220f9c441873f1e5a1d7c322481fa0a61ff4035801d092a10d447b8f7c872314e41c8481d8ce2022c00685b7215a1ae484784798b5e11e21c8c06b003a0b8418d85670ab60e4240bc5b306c2205603a80350362245c3f048138b6211e2408c671001a16dc8534479892a01ac00e8811098611e445288ab24ca4a3c2118b2b0a352046227890108aa156c4c584e6901f38fc4858f5e901b419407e90148dd71bac821480ba02203f483048099bb2242c7a147ff80363d8a3fed02b01f640523e4c7c920c11cae815810120c90b0640c8122833b0d840fe41338b4e0672035c06b031d0306687890b1e1d01ae03587470ff61aec04580090ede08cc2048667041a1c3439580ea80d701ac0c780c10a22022c004876f0466199c32a86630b1a087c2758901026615e2060c747031e0b0406086eb81fa400a060c747031e0b043ab800d00d61d1c0c787fd092a01e4431885b13a62db445288ab08aa14dc932882d10d2410c211801b01820d8482886eb20a91ff682480090116353c3b742c185821fee3f6904e8fe3159417147ed8d1a414a3eac5650c3a29e2118c5a504610b06045810900120b045f0418f817240ea060c0790b62063c06047cd8d1a45c2238c47120211f2e2d381968f93040481347b38fca1f64435830d057a09dc1ac815c8f3b1a4480847478d2a192e34890a48aff1a4484542d1801a0f7408342a18c962402060c2bd250e21ac2ad926b01822402105c57f205d057e35b825480d70a84045800902be0b44105806b0f9a20da105c0090fa901ae168874702be0a840458009021201ac3ce80172096022c0048419161a08cc3b782770416197433388331a36201447984c313091e460aa8109056a041a168c74702be0a8435d808b0012203c89f82d10f8e3b2c00b8db311c208ac463812f1f411d1e0af82a1011600243c887c90f661d1c168883702120ad45f047c982be0a8404580090f921f2c3eac83f0f9b35443b747cb81160024084851500d61e723e4c15f05421aec0458009101e44fc28a8ecb0f8f11ac11c821d0d4e01a42878c0082bf0a84291406b847e11ac0af806a8f8b16d423e47bf8266087a3c8c79122d51e8e03b803715591e8634691ac85830024119821f058208323cfc4650e191e7665b876f1dad1e4671a876f23451e361b6826d0499166635a881287bb1c5c2db415f82be1aa2150c0ff020a022c00482a1101e40445f08691107d0a86045810501fe040c00482a1202e409c5f08691106d0a8604583dd020a03fc004859917c20a84156d04f0d2a4292150c00901161aec08280ff07ba16645f082ad0d223a7c00b8e9f054201d44708f6a8b33022c20c903b0d2240b42cc8e9d0f1a2a34150478d80ea23847b442a1805e1fa444a80a884631fb461882311272087c10682a1079e0d3407143dd8206022c00483dd202e34d43b7883702061e321eec08b01fe1aec00483dd101e402c698849500f21dbc41f8791055a3a623c8c01700622ab21eec6bb07ba1e4400b800920760ab4755479187ba1aec004903b21160ab424a8079157e3aaa1eec791002e022c35d800907ba0ab4651876f0d223a7a1eec08b1d3a11ac4d283dc8f23022c35d80090f22125403c8aad005e00ec05c82ad19461dbc74f47918116002481a8d4f0ede1a44824478f8d2a44523bdc5250ced1de624a807914d11dbe5868233041a256c105476d8d1a447a3b3c171022e0af23acc34d008d1bae35b88ee8c8300bc01d8ed48b3311ac4d24515802e00bc4974447921609a431e44358b1a111a199c4cf06650b1635a8640850300b44bc41bf801209a43fe820f058a0bac140824c833f125403c8a2e8153022c35c80eb0a4a149c228848d08aa06fa045c3ed015224cc1f6808b0152067c21a80fd20b219ac33f9033003a145483c89050a720b8446686ea883f130c20f451587da10d4054808b033e03ec80f8863120910d61f680a90116402220fc4911309067e80480ff20f502a604580a9033e145407e81011ffd067e054808b0f6a05543ac80fd0cf219ec3c88599083e3d9403a819f006e00b480184351d311d660548745a0c21cbe34690648e3f3b9c27ec68d1dc90fa67e3868d1f890ede34690f0833f067c00e866b0fd223f2173c68d21b1067e054808b0cfe400407e902e81530b9c054867f09fa03ec04587b3033e1f32173c2e7011602a43d9867b033e404a173c08b0ecd0676248819681530674173819f01162034173801d033a02a403c84fb0e3d0b9e054819d05ce218c41442e7811620820cec0a9103a0074173819d10010b9e04587be831f05bc40f82ba815319e405440b98d1a)))) (q (q (ReplayFast.packedGroup 6 0x33c0a68619211e0b443d8908a90271a448c641298152055409482ac8f9740fc3469152855b0a8415647a78fd229ac46484910f961462054c2a101511e4602e868d23c509be359826f06da094a07bc2af01ed18b631687ba8f0b462c3bac68d2319025e04b88be829305243ba475380ee1f9223cc7530ee90ade3d282b6862312cc37842a185421e4418842a1854211e2188c2a106210f661ec87c08ef301d41b0870085430a8434a864b05411d9651291448c3b159429c861d14011d5e38785b68e7f1a348dd45518d1a46da150c2a10ff50ade3a1873d079a1542150c2b705411bae3468ff687cf159418787e105c62064434812302ce29e215bc08b00ba0ad4084881f0e7e0f9c375868d0eca003433b871b003a041c6ac84351ef2017484e808b106e0adc845473f8d66160a375c3e7103e02ac00e810900ba428485486b3086a3df441b908f0d660ad404581071ac20ada1f3c81f0156017404586eb07ce11c2375d0a1215220848564637861e159409542b7917a136426e87850c6e1d7c23386a885431cfc34687a7056a022c006805d056e207c0aa873f10261acc33b871b086a00747bc90a71ab21de484582a109b2137437587568ef301d43bc48138d1a42723abc36100ea007409582bd0ab621ac22887570fc91de64e987790eaf00b43ab47a78e7e0f9e40f80ab011600342db870f07cd1cfe15b8155103e02ac00e805d0116428435984351efa42a441090a51ac242b42d9883d211e0a8426c84dd10261bae17f821f0c6f1acc14b828504fe08dc37580e30ebe285431b87a70e7d204e1b0807502560af42ad886b08a21f940168812907b01d44e989151025207e40f818e906f00d441ac0770ef120a65478a789043003441048258e1e45e2410c6af10a502ae00e853901562352234c4690899207e045805d103e1a348508d610e55207e02e808b213a3564395481d89ba2402186c1b10619204e2358eae902300d43f447fd80ba160e2c1909c856f0adc3fe480d8d1a43b2405d0f10d1a43ca401c01713991cae359872a8f93125c55647c790da23523dac03b006a3ed2380c03b0e011ece0178af70fc20b8c39b886912351e860378f348f1f14e446a478589b213740b984af0b8612323bcc5af0ee71fa417188af13c1124e24988868d3714e434d475d8d2241523abc46b1d550d0e29c83428e57002413588028c33186439541818b660602395c539135a10c21abc3f70cba0ffc1c383568dd71ac40b98297095e09fc142819701c617fc13786f08d7716bc2f9c077122916762d891a88aa316742a8456da3be03f487742d185a2424228ac06b23b913d6346918a833f0d8453c803500ea2a3a0b7c7a1235505b644a88af0ef10366448878f226502ee3f5886d03ee15b415d4095870a175c3c2872480d71a348ef405d812a0174082874480bb01740358523209501ae0b7806b003a022c06c816d033e02ec109c00d02aa19dc1ee833b059a0a8412a84c304ee20142a040bb80ba02ec34887ec817705b40cf833b012a05bc02e80d900d600748278e011f8a00ec46380750986001c402884704ee084c05d419f82de204c02e86c882db05bc409805d0d721b2206cc05d012a1bac348880a80bb05bc04a806b033e10d406c87b51eea13d402e887681b3067c21a816f012a01ac409851501b2150402ec01d00ea00d40d887dd0fb2001c0b68737108e088c938825704a2094c13b835900b905463468fc681b310d404587f700d600740048f7300ea00d40d887dd0fb2001c0b68303108e088c938825704b60944129827706b20b34061815101b23d3228ac095055b0ab4405419f82de025435d808b00121ae42f987b510ee14540cf45f38d72204c396908a8a4b422c1b1c68d23b10ab6346880c833f1f1c75341718d1a47b20b7c09501531f24346872a812b0d8c035801d011600340b78677012a17cc292819f02e20ab436480a911c2225445987518d223daa364d08f0acf1a54824417180d6007404a808b001a05bc33b85f30a4a067c3888363056a10d4364872d015205c444a85570acd1cb6346908e8d933de40b8908a8be70d8c3c8809482e301d40b844f5892a01ac00e88f682df1ae40b7908b0d1a1ae4847816f812a1adc1b1806b092a01e427d886b11da247c0b790a5214e0d8453c44b18be648a204ac09508f302b43469099020640aa1e0c4df12010e46396909486c70254188c311058203fc18dc68d20210c4684c80ff20290b06346909482df05bc12cc68d215905be03c85b506c211f415d82bd0ee61dd445582db07821bd441686c902de096c12c831083ff01d401a81b1027b0b043f04095812a1a5404a868d027a204c04a806b003a022c00681ff0cee422c470831b0e1e428c1c8904e86371aec8278f79214e0d842d980090f8e3aac01689791192248456387510ee907fe35c908a827b025434a809500d604f40ff856506360f9a0ffc13d0eae0e4427a413d812a1a34827808b001a04f433b870f08f202541b185650212422c4708f79006a3de4045800d0cee1c3c28882b500d6007435d80090f8e18543d98d95117a137426c8a4303fe05cc2bc845108aa1d740378f350962277a3aec75d14951ece00486bb0f8e356475588bd09ba136452181ff02e6170c24686450922220c7944479812a11e4238c68d214d04f6045867101d6) (ReplayFast.packedGroup 6 0x7843b442178d1a46920f0c4130cf61d5c0f08565061e04ac34a873e83c319ec209875703c247042d98361102a3eec47080ed234d078633d84130eae078410b86912499085e1b0870100f2423a0f0c30b007619ec209875711c21ae4090855b0736078410b822506c242b2112c7010c9201d46948fa912163c5210bc6b9042e0af41ac83610c263ff412b807524b627aa10bc22510ce21944288847042e0e944f541e19e161de474a4121825607fc7fe40978452025c00880a91171025e1148413051e14e412182b502120cb405485110d6e025c2b2830f0c3a1f5428b88f903fe0d6446088bf11924b4c932886d05b6109415c84f305ba0a44512867f0622048430b8808824311540aa8109005e114422781e10c5604842bc81670cae164c2ed8c088623125c188845b0c810a4647086131f2e09ac33f80c109363ed204bc4130a7202a404b829106be00ec017914508b63b7a1afc61722e219fc407831111a90a463d388e11f523eec694867f0076242c0df40978a720b8405d8291234e218c2188617236622fc017867911ba3b7c1f28096852314e43e3838e84530a3c29c8243056a04241968229003a006c00880010a2204242bd815508321adc1488565061e1f5428b8c0706b22304969812302ce05646068ad50bf6153c327859b0bb62fd4309841d093a2fea148d1671eb619fc2234229851e14e40aa8229052215943ea851711824b4c50d82db807628d40b183e68523467c01d82128453090c35b828f04521444084857b0a720ad4196815508320b6c2b2830f0faa23e4603835909220f340cb854f0b9a167c1488a47167a058c08583e685b7467c7189167007619fc0d38748845314e4114861d0176483a147d0a90d2a4142121c2b50a221c6c3b482430036007400b828f0a720b6c1adc413208219fc3aa885d1e161a5477042db8b660d8444f8a750f46232443682bd06163eec8a28f4913fa3b7a147d0a90aca0c3c095835e84871da414782430c3214e428882b50e361b2407588e10f4e19fc3288faa84871da416d835b0a220ad438d8243068719fc075428f8ed20a3c29c86190686187491d80bb8d7202ea147c1ed0ed20a3c121835a86bf2244925435ba46e18dc91c42438ed2144415a871b01d61ae447086790486109c92542438b660d8412187a324910d060109032852b32cc3b78ec6845316c403c85350a7210c41708617117e4a4c390802f108e23741af835b1ba6375c0fa81f70e4e0d0414a82288a6b467401d86dd0c2d146611989908927007407680ab215503b62d8807906c203b4418886d0ece0eea16dc7372155025e1cd846b0ab61aa404b88e6851f007403c85190a6e14d439b8e751ce246fc01d830b0e021c841de87e506be0d6c16d855b0abe213442a839b1e1208944f58217051e124c1cc47378b6201e41b087010f66240c76e45198b6201e428c86171186232401d873710da21648df472180761c823fec8c9112a22d205dc01d05c202ec3fe465186c229d444f88c910da0af41858f9706863ee2324c01b00e21c02213c87d10ee232444a84270a722242213c5190a2e169c2ad848d073612442138b2d002e3b42207c5392119090e1b086910b661444121888d0c92156c03a865084870d842d9889f0486103c3c98fb4913f0d842d9807511e9224634891be911f1054007488d8a7214448ce839b07823b74324801700ea1eca444d16903263be23d3c075006a1e9a43ec691234121de436887711c221f4348914690fb007405d88b305c23fea43dc0bb11a921de8d09169071e489242cc3610ecd215e35b8446856f1ad438782b68e93242c7ad47039f3e0b4476443f39f4a0fcc79d437b8d1a482a154c58d050e1b5c4c8825106f608dc1544661803a271a0b5c6b50e9102a61f680a882d31ad438140a981521bea0b2c03d0ac60c3c1f3816b02d205943308a7882d700f42b1816b0a35049609288c090a73b3c1688fa8909f38c43b79166907f0b4477a483da33a488c2b2830f0faa07fc1ac86d71fb913c62d784f09057459c410c68d22c9207e35482b10e1913c62788aea90331ddc7d547fd912a232445b43a38eee3f82188c01b0745012618889270df217fc02443118d7209c418847bda1d220547ef4777850e0e843bb45918b221be23d1c30f11191dde36b8925078e0e1a3b4ca230ed2467a23cc47905791da63488695243d1cae874868d21cd160e7ef84598d1e3fd2168c23913210ab6349868d20fd0a261c99082842744a430b920e841717740cb40a98a2202a20dfc7a7034e01d478a41a7803601c43d34129a17a1a3485d40a982520a84054800d01160f7400e801b0006040407e805d0116069c0df9039207e40048208f1b04162a1c2b2892706b220aa0dfc009037e160a0d3c01d003601740458419031e00240d381bf8e5609ac31e8cce834f35540df87768153022c09487fd0d660ab4054821305120034045812907ba040404e80a9055a1ff43598677059a095413b8927034e1c4c07e82d108b20a1444287bd0a7205344cc84c3100a3df47bf87b11ef10b4614480a9055a04a43fe86b30116003433b82cd04aa09dc493871305a2266426188051ee618647bd42d18a7217e43b4908d20a2125c3d14289801a022c09483dd0ffa1acc33b82cd04aa0a243de8101013a02a449381a70e2603f444285391332)) (q (ReplayFast.packedGroup 6 0x166668d87c3172d165600d8cce8b13005c65144e58caa07ac0f2866709ca034a0bdc1eb03d205ea2afc7131701155e315857880b30bbc34480588a9f2424036453b8f521ebc2de8605083914de10f82a3044114d63d487d3094e1eb228cc2af01f1143e33f893489ef0f4409d81d286d70dac20644f3878e0cba274c65b043903d628780f489af09a412643a98752201a253c5470681127e1a284a6893b1c4c0068a38845b0a0c1164203868a080c30d856889271c4c16a44478c3e18cc5fb822083ab0c8419181d48863460488485b522dd10be4d184ec884f1ae41b9828504a9107e20f91af222216d48d1441f883e16cc2d7910e883f167488c441d8e320414297433f879a0cfa200c5fd0902177a1f9c6b904a10f9e177868904110e8e1d1809c87cb055c44e814a875b0eb40c243bd971a412a1d2c57b0af2165422743a38bba17f44c2437d8296103404e4365820206141e882d6841f099c17582530cd619c4107800905a90d7e06887ab01a90d6e38c8400868709d4359825485670dfc12640f5856603d21a0c7110a5d0a9e1e782a701c506ee119867f041206ec586433f8b2610ba196c5fb0b26188c0b9431180e6125c23e42dd868a0d2c39e42db91ce18ec27b42d18c5613aa15bc301087a164c3fa42a988ca2e0c351429f8b66205214ac30312450a4633d858884bb14e43fe42438d020ada04ac09502d1032603b80c8809319b4024423f882a16620dbc6b5036d089620b84d68427006c3cc42038d6e1b2a05ec6b10179037601180dc83c71c44101414783c6051a0fcc4b30d8a1be20c9c1930b9e19120d3c5a70319064e32285c30ce9059613b81f882c724944c886d7078e0df2092c27702bd04863468f78817711ac35440658a162e22000c001042602ec00d801d002e048409281210a22000422181090af602ec00b801d003600441098563056a02a40c98239043a183430a83cf06560d2c1a48065085a14342218155021226445c784e9001e0d944a689570e1a06c41f984c90e0504962b181250cfe08cc5e589911d0220bc73e41258d1e3b32090c163017503b63478eaa8177000405d86d902ca1a3c91a40bb80020594109803d0ac6055415a86b9017607843bb812105fe183407680751ffa049474a40ed85c603b42d984571e1502ee00081650426069c05d822500ea0a3c74a849f1ff1089601e856304ba03b429c84571e0d02ee15a85110e360d0c05d41a7882a084c000803d0ac602a411c860d1322003c17f801f03fe0cfc0d38f0c81771ae41098001007a158c0aa82b50eee089417f860d047e14e424f80bb0f4e3a1a11fc23f00ea3a4c7fd812588ae0494563423f85c603b42d984571e11089635c8155056a07fc095881901763fea109c0010d2e089400d8017047e19fc109423f803a1a4c8a2422580021a5c0b290528427084c11f8e9e84272f2c78e4163802202a4447413386b214ec92c4125918222fc44c92650892107c21140ed85c604cc52540bb8a7202ea000c0a901da004445c80008247089433d8242812f19fc3b7400181da005c00e80110002025c09281230cf60a540c9882082471594187812b042606c409192d311821b7428b4125a2ce064c77b40ed81da1594187812b03fe025c092841302120ad4054829102c619ec3ab86ea82c702a415a8109012e049414880ed0aca0c3c0ff84130a22090c0b18e83005e0f9c1de80711fce003c78880ab004a3e7a0b1c565061e07fc20980a9001e3a0c01783e700e20a7c29c87d511aa058c40d8122853f0ad42888f13004a3e9c2fc855710f5090e1038679044b2a8c1cd846b047218ac35481bf8b2e15e2076c109012e0ad4092841301520a440df867b0eae089412180ed00ea205c91d8f0b0b62245492640ed9fd203b47fe42439efa205c73c88da844b0e6c306855b05fe04820dfc0a9056a042404b8125052208940df82431166235429c90a88523104c4c882870b1a24941198237052e003c19586b307e217c41e8824d05560342121cfe90cd23fe20dfc125044a025c0df87a70a7239b446d41bf8d7223847fc8d290a7202ac11581bf1f520a7c49f4225812e00d4017822511c226441198239051e3b3c2498efc844b3fe474a80ab0326214a0f0c4150d6a0c4a092c09702aa0ad40f08565061e07fc0958125044a090c1de9211051e3f52121c565061e04ac0178243051e1a347ed428f8d6e0aa2121cfe105a23be2112c4150d720c4c1d141258aca0c3c09581ff024a084c01783bd241a3f5430e89910466457a109c2130a7218743ea888906b21adc36b8e8d03263e72092c565061e07fc35c822507ce090c29c87d5024a145a121c2110dba20f2112c6b9082a02a4017800f042614e430e87d506820d6436b8e8c842720fc7ee41e1812e055408482b51c6208940f092230cf60a3c109920f0a6601e42d883bb0fca22bc426885b24361acc121870f0eae1e94005873b0e8606e4427861506a20b6407181f50446093a121c155056a489c3bb8242851f055415a84150d721d5c91387770b66090e1b087bc83c3025c11281550a7207841094225806a00bc7ef82d11ded078629c809701761e9c8b385191fbd025e04b81e1044a1da2114c68d1db508962098017003a006c33d8757044a1594187812b20820d6c33886951e9637c44854225a07e243475741e1812e) (q (ReplayFast.packedGroup 6 0x18ec2398d11102222ba08bc0b1080a0fdc19381170c76372c239803b24e90e8e31d81e503d22ce4520810b0fba4a641d184739c1a11f40f281e70b4e16bc0c381031bf5045e31d81e503d21c046f883a308e611f445787e90223044408b89da88e707940f385a70b5e061c0818ddc874718ec0f281e9057a2ce4520886b02161f9214ac65503ca079c32e804110e606120fec4c32549067614a87dc818f18ec32a81eb03ca0ffc32e83f7070e01042d385df130a05742618277018e37cc6c28e2306c207f468984f910660e8a063c3f707fe0e1c32a865d0082177c0ae8277130a130c31d81eb03ca031c6c1819d0036201468884f9106613320cec63b03d6079c67186410c92028c1498473100a37dc4198d10818f0fdc1ff83870caa197402085df02ba09dc309898509861ae42d38357018e1c446b286d70dbe1554194819c8aab09dc4c284c30c82192414983290b02155236fc7110caa07ac0f2866709f213b436cc67b0fed1b5e03d80eb07fe102441145558c76343c4028d7e818f0fdc1ff83870caa197402085df130a031c6b2815d04ee261426180410b4e0ca40ce86410c920a4c69a863b100a340a0cec63b19ae067466640c78c760fdc1ff83870caa197402085df02ba09dc26180b303d6079400d80c71b3239cc40283611a4a1c0427c8de8818f006c31d83f707fe0e1c32a865d0082177c0ae8277098602cc36b83291a1200d43f287dd109a21ac18180c701b6329c2c08d7f0b4a15546bd458188120fdc108828c865320cc2c083288daf006c31d82770986201436b432983d6079427c883306511b5e31d81eb03ca3594681836109f21c0469f46cd9a8e02a46a846198c3237ca365c03524ed0f0e08183c28d8b1a043aa465183d6079c3284649803e192430b400b801618f225fc6670cba12fc25e86af062d1a5e3578411104d19d63898754878707940f383c28cd319e4378465181461926019863c8c8307ac0f388a88ad307940f381848787174c0c3427583d6079c1ff84090d061b0413a40438ad20e0438b861d082606a435b83ff0cba0f0c14880430c822a0c10f464188120fdc146461d88a206a4209861d0cf21adc18980b10cc61954333865d07ee113c27587c10af21744424463b816234c230ec0b10cc6195430e46378162198c32a867d1412187611285788c371c5c1c082d682f30e040ab40b19ac202c40bc840507fe10241fb869511a518660548dfa8c2f07ac0f3801f014511ce671801f004e32bc0de8df28773133c1dc438380460e0a0fac01d03e906f63318667088606f2058c0b11a8506f623981bc8233124452540b189a202c408c8e310d1a38b22cec1e503ce0ffc1fb87150a4201040c383868b3307940f381868aa7328c0098cce886710cc29743bf8d26370a17bd279002a2a3a0adc4f909d902c61f6859d02b603ec05880a9056a0d5c006871d0b321b343ab835682b7056c331865503ca07a45c9415b816216740f281e9026e04e42ad82ff08260ad40ad811506ad056e0f281e7030a24740c3415989d61e2a08ac67b0ead02c62ce82b50cc607ac0f2865d0aa6352c6ae83bf1a6a02c40ac81150b4a328c0ad8d470a72162446a828107c1056600480a90bf2351a058cd5d056a0ffc20282f71a720b840ac85391a8e02c400485f988c22562058c1e903d6037465180151aba0b840f2813702720bfc0c880b0877f357415a81eb03ca07a407d8115026e04e417f855b03220efc69c82e10156351c06e8ca3002a02c621b84610cfa02c21dfc413077e145c29c87e31a8d0efe0f281e7119221b415e83590309056e23083be82b307940f38ac91666056c0ac92928b3b394c3468e4a8b331a1c3ab43578caa0d5a2c2c0090caa07940f3865d008206142ed453f8d263312268c6931ac1123e2688e27091e38b2268c4cb09a238da1d1c3a31b9d138638a9178899307ac0f387f8891f13242678d168817002c33b43a38d2e3842184c65503ca079c32e8187030a0e142ec421b880a102410d4141880a0ffc20483f70b31013e6a780791a6900ce12b849103d60794333865d083223cc2fc8141015205ec02780ff01fa03ec1498cb71b66363c6fd82a1091e38a427c845700661f7c68d404f84ae05ec1d18d391a6202a420283ff08120fdc65188d31aa2102c081804f08ae0c22247c0a91bba37ec1508584874734e469881eb03ca13e412b80a9009e0b260818d50809f340c69a804d806a00740f581e503d201d40d884e10fca21349388ca3009e01344ae417b801205ec69c4243803a07ac0f48a4b000e115442389ef00d905060a084190cce19744798d390832199c32e88f307fe10242ce85f9082a003c00f82750dbe1b940088257048612040208359048a1d5410e822104460bfc16481f3109621a415e8d4284870ffc2048415001e007c13a86b9091e090c2e483a30ea9090e1ff8409082a003c00f8275080a0bcc12181e503ce34d40c282450f01090e35c848f0832198c32a84050cba055430b85dd04861d8c29f46178d72123c20a8755080a07941fb81e90a4204e4195860c874719541ee8719074516762ce85f88c0b005c0f581e503d2292c003884713d649c46878d69009a013c0d8895c8bf310642e1c6670cba2c9c25d459d882a23142ce4329865237522c0c6970b01167620c86670cba23cc20c802b111d) (ReplayFast.packedGroup 6 0x20e059807302f6362a026c1a9008a02dc6818d350c7600d403d81e503ce05d41c2839704ae06142c287c3015232dc2c3804c808b042c02281a91a9e125c0438d03092e18ec0f581e90362020c04287c304d63554651876b00421dfa043cd0300e218ec0d880830f86328c1218d38810707ac0f281e7010e2a7c0418976810f07ac0f281e70112021c4b3404d9b6605041218cb6808b0114085863b02aa02dc0f581e70d6e06a402688a919d6333405f83bb102a22bc44a85b119da105c38a91790cee022c088404d816e06a4022810b0c7605540268ccd017e20543f285a710d601041c08ce314f233ea026c1a9008a042c0268d030c7602dc058840507ee20542d3804107020cac10d404d83d6079c05382710c2e095c0d4840507fe10241fb80b500ea001c4238143151601d431d80c9196a125402640c9816227ac30284951bb102d60588d191a1634746508079092a1812022c10b016e07ac0f38359008202cc00388470352011405a8ccd1a1e029c45482570c2e133205ac0410166001c42387e9112a22bc32a865d02aa176c38a81eb03ce044c06484c9014e09c412b861702862f0c05a4143997636dc4f58de0819318ec0d880410b4e0322089c63b036201042d381eb03ce22a4064cceb19be032467a4111978633c2022c1a906b201042d381eb03ce011445485a519d6333464e85f319e901161ac804101661f6400388470fd222bc2d3804519d61bf40d482bd199901160d480410166169c0f581e7014e095c30b815f04ee011493882231a0618ec402848f17760c32022c63b1a1636c465480451b75042e0d4810a821f0084287410b8c7600d468140b78c7619540f581e503ce197405b82951a8e042c08781550222177c0208ccf014e09c43288649048a00440688113026300bc01a8ca08227195432e81550bbe044c0988075053e10742998a6b1a9e12542da8e60826334642da8d2c822718ec40a8d191a3a01e424a92768223042c66780b71a8e042c08781550c76065c2d385550e32041414a81eb03ce029c45486510c92004440a8485022200f40178cb310663282088c01104ae02cc92c800705b2211c16a81f3048a088c2778ca113d60874687410f816e1724321410b8652178c085807300e2362a085c6550cba0ca42f185df1a8e006c14a80b70c7607ac0f2810b09f2043c6c58da11afe125c01d92770b5e363c20e853310dd043e19485e3016e0a546a3810b03d6079427c86550cba177c00d863b03d2108409881110226050c72b85b1021d050e2da92768227195432e85df0c7607a401d8ddd083e0b6c0898a72822307ac0f284f90c7602c420283f7083a14cc0a1803b022237c42da832f17f904c605b82951a8e0ca42f1810b03d6079427c8130821f0b8c5b0810f14e5108624b8130866f1b142ac410b8216051e24b8d4e8217195432e85df003618ec20283ff08120fdc08581471b1636846848b950b5e1b2a0a3c1e9053e346469681470b6a29ca14fc63b053e38d430c8e56853f18ec40a829f0b6239120a3c63b1a32346c16d81130731042e32a865d0bbe006c31d81eb03ca07a408287190a6210742ad8533021632547228d8b1a3206c440a88b303fe276c4bb85ad0b56225419b84210b1e051a085c6550cba177c20e8533003618ec0f281e90b02177468485b516c229cc08592768bbb006c2ee46198b6a20522c0c01b0c76160469645e38b9202da2eec63b0b0300d45354329816e172419445558caa197410543298652190c31d8d4700360a540cb85a7102a340a266cd0b13d63282042c1eb03ca079c58f8a93010a25ba242cd0b195220cc0de8dae857b133c67a42958caa19741ac804103ca079c05b80c7020a06142ef80b107ee26141f2861304ae07940f38105030a055c17f814b05b21c6420b8041016618ec331865503d6199c27c800f09da004445682950ab6340c01a81ff24b235ea14ac719020a05842f189010e7212143fb40c7808219540f281e70cba4aec2ee40b78caa07940f38667018e351c05b8359030a0a5408182bc816f031c05b84cd0786353a266c0c71a8e02dc0bd85a71aa2350c31d83a38f46358212ec7e904b90af630c82a1130a0ca4276417b83ca079c0cb8187020602a471a40b79a8e031c20281e503ce0ffc20483f7016e02cc03981870992040c08bc0a9172d02de6a380b7022e00443288cce822f031c05b84751a8e18ec0f581e5022e12540bd83a319c61c0415e8cdf10d613e43f2803519990e8e0f581e7014e09c46aa417b818e0a546a3863b03d6079c17f817b014e09c410d8dfd061637820bdc63b19c60c3c67d411788ea0a5408b817b05fe333c10dc1eb03ce029c3208649048a086a0bdc1eb03ca045c27c863b0aaa07ac0f2811709f2079c66680a704ae05ea05bc0c708ea0a546a381eb03ca079c0f4801b092e045c1d182ff099a270c4ed89630106283c122817b016e287a266c1eb03ca006c24b811709f218ec2c0810b099916060f581e50036125c08b84f90c76079c4bb8a9f010605ec2aac035099b2a44266417b83d6079427c863b03ce344415e886b24d6200c23e8ca10b4e16940bd8186874707ac0f280c71a8e006c24b811708ea0a5431d81e7074616040868977153e020c2aa8b1e8b0307ac0f381e91386258c0418a0f0aab091411041118c7607940f48110899b))))) (q (q (q (ReplayFast.packedGroup 6 0x1c040ad8dd4807b020c0f281e700fe0fb402085a703120e1401e85af1ac900f601e8d5080ff0fb402085a7032e353a01ec083078601fc6818d4f0c76020c08185990b4e010401e807d00661fa4457883880ff020c08185990b4e01041e1844309c901f60f281e7010602cc0c3807d099202dc0cb84e507bd01f60f3800b03d601f403f86c1038101fe31c807d801602fc25681e503ce020c059818903d6034412280b7050e022442081e7010201fc03e80871569020606280b10caa020c0f281e70166061c0818663016e15dc31d81eb0d7a07ac0f281e712ce02044b740c58162195404181e503ce02cc0c381030cc602dc2bb863b03d607a4062896512be046c4ae40c583ce07a403f807d136d02fe27280b78166020c0f281e7030e040c00580b10cc619542bc8a0881470b2404140418082352c50c800a8113020c058840503d607941fb85c909f20c9a020c0410112028c04183c3016d028e419800b03ce07ac36086388113010408580830b920f0c00581e703d61b0431d80b1080a0ffc20483f70d8633a405f82270166189c2c6832718190106005863b03d607a40d48041006a022406e8d168083020c0f280a303ce0e5c1c280410166002c31b80bf80660b8c71440b7801618ec0f581e91a9602fc06e80b6817f00cc1718d50814700cc31d80a3017e389c68b803500ee1fa4457848f08fd02fe00586550cce056205ac4610871028e27280a30016282404181eb03ca002c08185990a4203442b4824b1405028e05181e9001607ac05886550cc603142bb80dd0cba17640208359017e353c019863b03d607946a88d43016a0b8c185807707c234fa062c6550cba176402083590c7607940f48a8516e2043405180b590be3542051c5c9010713446a5800b014600a4013800907ee020c208865507fe197405a8357070e01042ef815d0c26267c13a87550b3a282205ac6370015028e041800b07fe0fdc05a80410c6e0e1a041c00b010600a40518041016b002c0588a09038a17e2051c00b0822020c34580b50cee198c20286670812092447f82ef0ec6028a05ac083001600a420887170e32031c166800e814711840a786a30d9e1c32043c63b080a0ffc20483f71ac20c5446940838caa02c433180830af2012a041c0830cd6021c00586630caa1014333865d08121ae4359870d0bbe10742a487632515021e38c800b010e10742a48a03080a198c3b1800b0cce102433586af0e1a4a2a043c105001610141ff85d1010619ac3c1837d05fa15242fc8461004e12fc21c40838e32280c005407189561ac4374404b9412002a021c009086500ce0198383001500ce6518033080a0ffc20483f7002a2a2a019c641001600cc021801900260e0c65440438066002c66d801507063272019c2c70aa5002e01985c90086002c01983c30d99010e00580330786350c6a8863b03ca079c019818506b2061c2d383a28067002c20a804307fe0fdc019804b09661ac403881c301061c5438c838700821204290844c810701c401980b10cc6195437940718016010c02584b3010e00cc41980711a8e124422a846b0112292a03dc80513ca07fa027c6810ce9012e69a8d47001619743338043098219242c48033106602240388491149611543ec92d30fba0c0c31d804f1a0606c4227807b0986012c062407b88aa18ec589811e809f010c6a386670cba13043248ca28067010c6a380330cce197404184c100f61924027863c8107352c0058043096618ec0388d47006607ac0f4803d010e1fa444a8083021e028c22a806d04721f42051cd470086124427383be810701c400580430966021c6a3808308ae14fa043c0431a8e00cc008801d0036005c66d850f1939020e31d803d1a8e046402140719a6a01d4038800b0086351c0198ccf1a06192431e8833009f328c0de8d4a8017002c0598083009d002e05186630cba002c38e85591a8e021c2c48667008612f403d84bb0066124432a81eb03ce249c45480bf06b218f45258a6b08aa328c69c8539037a0bdc6a88d4b1a86107430e85de8147021c6a385890086124404185a7017e1fa41ca8d4e80a300bc17b400b816a19743338043097a028c25d808300a2351c019800b06121d543888d5c816b197433386db0085028e0218d470066197433384bd001612ec0519179014619743338043097a12ec4938d470066002c331865507fe0fdc2ef8387016a0cdc20e40b58cba028c3338043097a351c019800b09761b1405a40bf8c7602de0f581e5007600bc04484f9195902d60438d470b12010c24880b50c75028e333865d008612ec25e8927010e351c2c484910c760ffc1fb80a3070e1c4c38c80b59c7636646608e4f005e0e62051c63b07021c543878e051c9e00046cc4089826218ea043c6670cba010c25e86491a8d020e02186630caa07ac0f281e70cce197425e85c30bd20a72028c183124d013620b84e08087351c02180110b2a07ac0f380a2808b158c01e82e2808702dc022816b0c7619543338197130a06a42d385d10986013468d8d090002344402184ec809b18ec69a8815100a0d6409240458c7607ac0f38045009a020c66b8d8b014e06a41388d090ca2185c24c803500ee2ab40284083809a02dc20281e503ce0ffc20483f701060e5c2648116810b1df4334408383ca079c1cb8308809b011404181470099) (ReplayFast.packedGroup 6 0x22a1afc45f0ad61142157c2af06bd11f67ca80791f6111062208473807611ca220c4411f0600c47424441806e00d423e41d38882074c319890086a70d4c4a84481890247842da91d0890316c42d991da88db00b4236447d805a3aca239c035005e3a22237c30f03fd11b600387e5108e12da22bc6790b511126900868d240d10ee8fe868d23f510ce3469122885f1a347e8408b811641d4045868d20e11006346915c879b16ec043423d872e0b5a11dc23d0476020a0bec60102f9090e07f82428613040c1e642b78b420ada07dc01b0611036e00980da809703ec025437580f21f12153c67d054d079e07f81e686cb0dd41b243d982020f6216dc71505b5070e08081c280e31a0c03842638c4a1002107c367041d08c601288568043008411840bf81fe02fa0b9c10302e5062607f818881ef166c1314005800a1d9a046c27f01190186286806101ed10b6010888e867b002406a42a5854a0cf41464421903e1a8a20fc50309d50fbe1f78fb6816b02d452a44159f663e547d68f8300023eba204c6250b82136404344058746172c04342c586fe1314162825286931fa444d88af069210a21ffc5b10be50ba617482ed01050fde00f88b88293052453c430d80ea0c321f0c75b25221a6a1efc8e1073e07c405e83f900fe17ec0a7410b8d0a249c085898087b30dfc16743d588260a84007426d87f609b417d43cd8ba61d34244867109ba1364297853104ca164c303808682ff094c3c4860913750356230817e81a7034c36a80d48607105c181800e87970f543234319a0ea42648329015000240aa16fc8e3110e21d416f8318878703fc38c8323075b0eb416943bf8946021a1adc35b075b0e5c0ab439f89b228aa1cbc39f0be214dc1cb403d820a15c401e8160874714c4297839d8ade15140434399892a252c23e4397869a020a1cac66b0ce21d021c4c2ff03fd05fe33e845102fe113a1c1c4510aae113a1bec633019e1792021c6870a921c4421c804306010db617089f884c303f4130435d8f7e11421abc7e90f1d0576282815c85270d5c008809705250d5e00b8e9f0d223aaa1aac3550036005c73f43559d42004c79040db80de00b406d87330fb10b0e38b82c286931124289847e867f14c419bc52d120225c431285fb142a021a046c6b3011905661cf8158865b16843b143298d521e7c35243278cfa06de011839b144e184455185930c0618ac0db808680fb10442378023144e01f4007431580ba22e2161c381008f0b5402382d682bb03342f34047868a057430988f1008d0afe15f82c315050916068824501ad0c2624d825b0c4109960c3826503150c0e5f785d502ea0e140a2818a85f7094c128837906da0bda17cc5d7107505ce33685d302e614c217bc27f01050b968768571241d05ce336866b0ba605cc29740818cda020429842db8ba214ba166c66d0cd60afc39a42c983be05cc20e42c785ae0b3c338808904a50b1608082d50f6e011a15ec7170712057c1c642b78cbe165c22884ec854f11843c58a0907d618ac26c8117010e12a421c429f8c4a13aa14ec3870792094214dc4cf00ee1c1214cc7a9075e232a14ac545052e0a54225829b14be19c414c429b8a8a0a5414b844b0cd60a662468722852f10ec21c80090cda14ba14ac5290a5619b452c427d8cfa4a2c4498355140a282213ac67d087109ce3af808684cb0f2c0ec4201840222ea131c6030a0e021a130c3230cf61c4c088800b0ced09562a1808682d305a42eb83850e4909263358a06848b141428c41cf839e071c067825507420e1a121c9610ae2137c26e852b079a053a115d1b705c2462a113d0d9217a0b8487e421b88ca021a101d0cb0d2243e20ebc4f703ad07be83381eb85c242aa0f4c625120100f609c813f0b3e00f20f3c1d103b615c405f83eb0c4a06ac4b885bf010d0796314862f03bd071631a83d883870dfc16b41c186da0eb20dec26304fe09320dbc4ff08da10f20bfc62b087a13fc0bf41ab8a5a1afc298406988d601a20d4d1770d2a44fa0c9c2d705a617c41cf8082831319b40ed85710101002e005849c8307002c3ac417f80160ada0bdc00b054d05ce005833e82bf002c101415b80160cb20acc00b093d054e00584e8829f002c21741478016064a04bc00b012d050e005890a8283002c45e41318016138a093c00b0589049600586448237002c0db411980160d7208bc00b0a99044e00582e48223002c51f410d8016196a085c00b0535038e005829881bb002c46340c9801608aa063c00b052d014e0058052808f002c02340c580160bea05fc00b05f102de005827c816b002c13940b380160992058c00b03dd028e00581aa8113002c0bf4087801605ca041c00b01c5020600589010c4a25c429685f5073901fe2558683016901f6306842d024e0d245c5404b838e222c020c139007b0d240a940338fae0982005c3ed0216010401e800b006601f404181e503ce169c3f488af0fca21ac0c4849100960e1404181e503ce169c0c3810100fa01fc2398df880ff020c0f281e70b4e06241ac863b14f238fc2d78e788097020c0f281e70592061a005c08303ca079c02085a7030e028c04181e503ce01042d38187020201f401987e91192085403f80090016012c2ad85170a6617e203fc1e503ce020c02085a703120d6403e80330c7619540f586671bee)) (q (ReplayFast.packedGroup 6 0x1e42da85c3073217362e4868d130643ca2e4c98321e1170e86e868d21c1170608283ad035615bc23a871903ce170c2e0824885db3e343468f908493113c275850305da09222e1c4b70fed17060d58105075a194c2b785e108ca021c2df81b28b7b165c86345bba32a16b634691928b5746cc2d4c68d2361165608285bf0b2a1072202d0fb03fe3fda176c321063a0bb21d1c4050b7e0e8a176c67b0d4e117417689928b1f25c42c745a58ae225c40e88a0901fe163a2d0c50d09d5167e75f802d1f21167634691008b371d8c53e8c048b333b0429890fe894f040c25341ef83de11122cbc68d219516563038264894f16fc25345938ae225c40e880ff0ae211d4504858f89d60a7c286458d9f5a00d485f45898b123a2c01a8eb48b1300b40178f848b0f2824038c78b0ade27ec58584eb0a0601c413e41a3820619340d185bf04c9136e26d8a2a8607040c18145858626437a2c0c581238d0c2600e906a819f2a8c1fb80cf03820c2214ac56f05290c4603983108b031a348e443118fd222bc24b8a71062115f61898e928aef1fbc83c41a7835e069a2b4c2bd066d15665e28f888a9305b48f144a9811608920fec1fd15450f5e34a8e9481e33c0424e8eee816f471c24e91e2816b013438a867d08c202dc2a4854304fa02d43858a430f1501a67aa83f71ddd007e00f8aa3073601a431580f082bf1c5c0af43a188c2274a08ac41302290be6209831284bf104c1d0416b80f201d4495409f82d60be404f817482d3175c0b583850f2a05d412f816907ae1e221dfc4a9077d12ce00880d4877f15541df84d0854b007437141338fca21ac170813324f1094615282508953197c32b83df09c612a450442718d2a47fa042c6b50df212cc49382710109028e01384ad0afa123433e80a3087908fe11f808b0585155e00e87308aab13742e6821489f301cc00c92a486a301cc79b4325889e0e0c315865f09d50c7e349913285a71d8c53e835105a506564c8892509b614640ca84f882c726440b18925050e0c7c192810c8aa71adc50543b381160eca2a6c6b7062e10d4168c27d14121e2c28182d08a7f1584171453b807216bc9524283850628f229bc02d00ee1dca203c407224514c6170801508d9081e11c8781040e11ac551867b160d124e2d7829a8913447c346911c87431c5c8bc40e981fa1c5c19180e91231014e0b186b3050e265c1d08052866f0cdc81544878ae207441cd844703e102ee11c80ba880f1a3489043f5811e0d9c12643b58e221b621cbc30f006a27e21b5c61f03e10cde3469026857f141427541798d6e0dac1da82bf02f103162f0867b020a4b1c0d580c5072e15bc22780870a061a9c11a8406852b021c232827282bf057c30d426388c219f42a483f50f16098c21c40b789ca02da0afc38102be0b52139c29508a1055e112838102ae0f920edc57103b603fc19b413b8c36022c1ee40c5820a031209bc137114604ea08bc78b141218ac2308687043a224c3548aff0a0609cc08b84b508710ba6174849287cf08cc17783e71226052a14ac295089d1136098844c88bf041438c8571066e076a1d6c719075900a601480d4872f16f425340e9872e0b4a033c0e900cd11768a5808287fb15c407f852a85b70b6c0b0852b0ba60a72184cab903190a562b5813083af18c43dd40f781ee113a09cc1d702710a36504878b0ab6130c3b841f18ae203fc02041e387fa0a32058c50307f101c6343854903c602c421c40558d061ac403881f10dda0ebc02a413f852a04fa180c5d30e9a1224440830883571c64082833e832f26140518196816b15141ce80b5080a06ac22642958a86117c18085f5087104fe09f839f090e0ddc26e8294827f0a5c335867114b6150c2a2845108ba20740434041808204fa296c719020a011a294c7b10291144e3d883610291143e31485e48a1b14c429587110bd913de01187b889e7488490c879324390a5e279856f0ad60efc26c844b073a0ddc14b44f3945615bc2b583bf06ee1222243c39f06ee121a158c2b10d3e290c22744ef86ee021c24481190672040c07c430989be0c22274c08b0ef5139622e843909fe28aa271c4610cfa1082254c39f0b2e021c315878a86030024045830087eb118402140f981a603e45f683f517590efe25483be89a32614204819686870d0c358848509a2122a270c985032e134626c837682b719e43848a0680ff01fc1cf815b03e10a5614a8086895f269c2fe80ca893322bc24c42f78f2a1adc0e082f687a71a547e843cd8d2a3fb21bbc5c707990d0e25784a5010d0b5e1e783c707ea0fc41a1824c859b1acc21a424b83220d2c196845080b31c4c17780590abe0b543b084f282af19ac38b837702ae052c1e982cd14fd064e38c81050826064c11082d7049619da0f2c1e510c1133613f83670105132601a84288103022c04042558b8e16ec12a8160897f156c0ff44298a72159451b441b8cf23c9a203c2e9080d0dae082853b07560daa1d4c41d0206052c1d4818a86930d2420d8428897b007c44744b7811619b433586650589128e00e9038893f022c336801d093b1f743f49299093322545e1419b8aca066a11ec23d05a5097e1d786e7133d00ce24d825b0066097a157c3f5055d064e29b808b0cda064c1a682d2880f0dac203848f863a020a242c961091a12bc043408b8cfa) (q (ReplayFast.packedGroup 6 0x2de115871d08ea01341818337016a00d407891e50d1a02da078c1ab06b6156c1c440b78e2a08940bc808b016d0206026820708ea02d405f8715010203c47c08eb1217242d403b802d02e103c6040804d040e11d405a80bf08260c0c19b807901e23e1c75b86b70a621612078c079017e013410380f10e2a110c27d805d093a2134435859f088a1a3417081151f1e19ec2ac4115817e1c5414040f19d763e2c1128077068d0206026820708ea02d405f871501e20c0c19b811504b60894040915d0ab60c3c124425b80f2125402e8499155a22cc49441159f4645f4112830f097e0202078c11504b60c0c19b839d009a081c23a80b50e2a089404580810ab60e6403c803503fe0c3c901853101e10e7603c804d040e1c5420984fb092a017424c886b155a22cc0178e950d6e28042be425b809a081c23a80b506060cdc03c825b1f9a3bac11283478a62200212dc07904b619ec112425b84b60d1c7f88f010a6249121a3c30f097227e440180351d1d096e170822b900208920abc22b00a2013423a80b5017e1c5418180d900f208940ab808b0b1a461424e9188845701440268475016a02fc38a830301b201e411590b3228244ec2dd8f96845711d402880b5017e013418180d900f21c54209822b0d6e0894189825a845701e40268475016a1c5420986b7062608ac03c9195236616ec7dd422b861e08ac4fc82b9006a1ed4436858f1f5d08ae15a868d0455096e04590c9218243141708499093e1fac22081f70942096c7974071852e01c2157c34708b9065e0cb843c82b711940ad405589560152151c2a3055d090e12181d0816b0cf405a40538d66014a19ac28509990cce2a1839c85db1ac424242b78c9e0ada0f4c62303d10b7e00e85f68593105c274429b882e250214ac6b9059109f619a82de82ff1adc0bf41ef82060e8a002c0790dfa4a94455882d10d200120eec711094e0cfc0d1c56b0529014623a805100e22824028412984fa138c52184030ec5014623a80510ae203fc199405183ba0144094833707c610743c283610c3216f2094c3e302061d943c29045025219c438885bd006a01dc0998551237904a620b89830b7a00d4053c077093a16aa028c4750b0e178423a80a7066e121c02881291f323e040b6cfab1f523e941b085b50a5104a602885e1082e04a433687110b3602ec0b685b503460a6c1b08619217617cc75841299306081c094816d878a460a094c1a30a920514094405180f217840b681ef0cda1c442cd80bb00a23f247fe8f931d2e3fec187802f06d9014603c83e906c20bb4286868d1d2a01447fc450d9d2201447f943419f7e3f3c7e885131f0d07be20b8983040e0e6403c82ed06821a347f881ef1d290d067488fef03df00bc0b8c05d093905b603c85e102da19b4388859b01760d0428681710b3200d43a9884d10d607ba0b8c17123d5143603c85b505360d8430c85951d7a14c487b429b8b6a01e42c485490a1a186414d8aad06b2125c4938f4e868301e40d18ef1239614c4902416d882e260c10383410b721704459816d24861a3492345c18b3a43ea2ddc8b30b1d16e62da854906c2186414085958d1a17cc75f428180f2105c75e85c90502163e02e84988a9316d428688b305361522286d0d90d1a43521a0c449034716d40d183610c323adc2f990dc8347471c14d90ce828b0d8430c40a78bc211d420b8103001e051430a82fb067e260c2b78207034611941dd844f0b36130c3b081a10b4e029c1a085b8878b1a348c0434180ee1c1409440a788ea051417d8341014d0bee2f0850c814f040c23a81450c2a105c00785e1067e260c2b78207034611941dd844f0b36130c2818b0b0a0a19ec3b086a70342088c2d3851d0732029c426926b078a3fbc3468ff0828b105c081800f0ae2076c4808971148a19c4275829f05f607240c3814507f90d062f083410a1b19b4388859b055202ec23fc4170206003c0d1856f0b9614321a0c1030c2a01dc20b800f0bc211d419f89830ade081c0d184650776113c2cd84c30a062c2c282867b0ec21a9c11181a10b4e147423f88a5108e0d04053c1f524e20b6412b8743023a029c015434180ee1c142e141a1882e040c007834104ca00ac0a281a1010617c4142824c8347021c0d1802a87771194154844f0cd6140c06386ab050a0f2c11b81c101050eb62b883338b1e2402162c1c3058a0f3c26241dd8e320eb4199847503ce07741dd8336880b16d414d43bb864e11041dd88af080a107639f91c0880b26c445041dd8e3211d40f3810506fe070c1f281dd05ad0eb619983e308ea1c640f385bb00ee1c6408284170b7a00d41d6868d130612748d943ad8e32041420b8983093a46c2199c4750e32079c08281ab075a156c17f85870666086c19b85b903fe04a2124d0b503fe3e6a10dc105075a0c840d5856f0bc21c640f382c50b2a086c124433388ea1c640f385c1066e01e419982ed020a1c6420b8399083a1a344c182071fe2101474a441d8e32041420b8983040e3fbc7488405805e12721ccc42f1f9d0cce08283ad05fe06ac2ad84750e32079c20b81ff0732113c26189fb1426107429985cd080a438c4c190f5092a2bac93383328b9b228445292650b862bac2e643998356156c08283ad05fe07fc03c84750e32079c20b845508d60e6476090e3130600b424e90f48733) (ReplayFast.packedGroup 6 0xa47bc80190052223c045806100ba1a347f886b10fee05042f0852709ba0bb2030c42f005300640d68061014a40ec200888f00ba040c46b807506c2019c014903e80cf019c11284a30f621be42d38148814b06b400c8061014a41c44478511015a04be00e807506c200a485240a58032029444781030116007435c80eb0192037416487110a4e09dc2618451091a20143468455092244dc273875b0e95029600c888f0206029406480dd04ee130c4028432814b1a341124061911e018482040a1825e0322030d0a720ee0074081808b00c21a3489c4061806a01d400387e1108e21a4075871103d6111200cc00300321b22014c035105100660018061003206b445c8103066e05ac29280ff00060284014908f006a1f944358a7906c24242030c003117203fc03080a1901a43aa030c8b9039a0cdc001903500060c240508451120225c426189fb005201d401a88050fca09dc4268981043a12ec111806110f20292050c0030ab60b24359817b03fe01ec17f84c3043e08842278061048e02940508507128909268fb868d23f108ee3468fe484631a3487540198fb63d4c00c915484571c545e241ad895222e20bdcfcb00ba3f8a038d1f700ba48b2014cfe50d1a3fa2001c0710052000c0bd890d06a905ee0148067000701c40014025852641c2001c1ad000600a4012817a835b00a40018475014e05b2001c003020a0fda001c003035a11d405a4213a05a0b8482841ad835a00a4109890d00cd089683a801d207d084e0d680030e2a104c1d985b683771a54801401b803613520d6c00300520044209816d06aa08c4045800e82f70a4c822416d854a2a32033c21305be3c82011c5710735000e209802900221fcc00140178046007400b8ec48047452400a8ee28007008c486800302da00a40088e85002e03547c34023800605b401480231f0200740338f8682db06ec0b6890d02da000c01481ad02f60f4c00b83d6835b11d4053417b9d12005c7d7416d804605b4033c4630052004423a8451089e0d7c2b782bf00cd05b601480110006073419b817b02da3e620bdc003005200747e985b50681008e00180291d0600547b44003804624340018029002205ec06a869521c2005c75f417b8006008c23a80a72005000e011890d000600a400880d500520a4c82b4003804624340018025805201c4012869502f5009600b91c4800706ec0118003121a00a423a8293014e465a001c023121a008c0148003004a05ee1498eee804b00a400b9074800700a4001830f02f6009401484750526029c76940258052005c0d68025203906b60148017002611d40538f408047008c18d9014804706b43e581ad20ca11d401481ad044a005401184fc844b1f2c00e8580835b00a40d681bb88ea161a0d6c1ad2082004400181cd066e06c41b085b502f6453418784cf22fd06b600e81ad089106de3469200835b00740088003039a0cdc0d883610b6a05ec8a6830f099e47fa0bdc1b102cb0d842da842a8297041438c855f05de1a240a583c7065e0fec29a82dc82af1a54348807123fd05163db82fc821f43840b890f2805300a4087864a80e301c45044115a3d249241b6917e821f1a54014410b81060bac16a40f38e320dfc1c680db07ca0ea417581ad06c9039e08287190621036e38c837f03860b5c1f240c58b4604e2060ca89018d008e209835f066206dc01184630ade022c2278067094213ac07980e6816f460c3a5924e80a31bdc211402988ea014401480a7921a19fc20982330bc22d9410e80a701021c641f38bb70cee166c15486a503760bac0bd40a78bc20302014c0c5014e00a422f85bc805300a423a85a5217d029e028890d08e604240148475014e19bc03980771f5a11f4787871906fe070c1f283cf09ad029e01480510cfe104c05b80db0e32260c0828719014e3ed206dd18902161f2479f402980a2243423a82b5005217845b2808101830dac0e8408196ca08cc10e83cf0cfe1854195834506960dc413583288053014433f822500a2020406084750b4a00a486040c180a2243404080db0182164c22040db88ea01cc03b8f0f1f0623ac23e40c18cde1f8443487e9115e020402880db021e042c0608f0f1f7a04547ca40c18fd22254457810b018205148668f4b0d32125c4e541459142130c26781d1218d043e86291b52226074426188a081b711d406d85a51f05036e06d86b304d609bc129835906f20aec16c823b06e1036e48690c51db207441f588eb098607c47a281af01b5020604080c580a200a482240b780ee02dc7da408180a22434239847501020314337807708f9031602880c500e601dc7878025804a0732062c081092a014448684731559020608480510cfe16ac05b808104d6043c22087e110d21fa445787d900a2042c06080c51f7a3c3c08ac49706e903160628145238103161878a79061a0d640b240c18f923cca05bc07300ee1acc060408180a2040c040841308b5020608484410fc221a4359826b04a60d6453c905280a301440ab8081016e09240268475016a02fc1158115018a433a124c04d017e202a05bc08108ea02d405b822b022a0c0c19b8249009a03147df424981e2415a08ac71500ba045424e422b80f205e61818336822b013410380bf0b1203160628178816f02040268303066e08ac38e811500f202da08ac1791f85)))) (q (q (ReplayFast.packedGroup 6 0x1a442cb406384d2094445440618006018400dc01b0067000c056818901fe15c400c890d07d6030c4b886990c1e0ddc09c83fd069e018c106401b803602041f7801b01021d4200dc0030066000c209809b0036020406c80030d7200642e98301020605cc0cc896102861374132860b098223cc043826f0c2615ac50a82da8037000c209801b013703fc061800e80370064001809b02aa020406f826b04d2095c05280c5003606ec101401b8036029c7a891e500ba126c21687c31dcd006e03a83610036038c34887ff0e01038e7a491b300ba126c21687c31dbd006e00d819e818b020404d80c502d646ea06fc6b907e6184c1e481e305390316040809b0eb9029604080a504e2464a052c0a50103020400c40ad8ba6220412140a78d2a13d2050c81323d1019e00185d30602040c03340038006006405386c88137006433f822a80b70e7c14b825503bd006600c80330b0e0062019c297027e114448084dd01c500662a08033013645fc348801880671a5400cc09b0032451404d8a2500330064019809b0142041438c805b015a1a341e190bd01e2442a056c3c3221203c485d40a1820a02b204dc0330032041422f80c50a5a0a5403083590b4e026c05080d9102a1e72050c019020a00cc22f80c500c214b41ac82950b4e026c00e8156813702b4050868d01350316082871900b5030626c8a7a815b004444740a1a22e2054865409ba18e205488a40618e32041411e831d0a5a0cd406440338032117c0308003246a1a440018033234e018603080338032086c0019035066e000c019809b0e8e469a04dc03300c3000c2b340338032000c22181ab00663fa417291f9003a03c2019c003047600640d58719020a08f417f855b000600a400e81ff046100a634691f6803300a41f480290032000c030803323aa030c86a403380660184014801901860b9a030c02900320184178800900064754084918b0136012488e4061803200cc01486910012042404d87750d1a447c024c01101420372019c00306c600a600c8003005201247f2803301863e32019c04900520fbc00c80290092042400480031fca046c7d28011015a3fd4187810900063f9406e80c909b2137414280330e223fcc17089a9086e095c1118613043e0e1c1fd832a809300a400c80090022000c024916f22fe018406190ba80c3000c8b7811b230204240cf809b2211012600c80290092002403080c32021026e2e9830100cf016c338814112c21374060406180060eb48754049805200640048011021200d4030811b00920c2c34a924d0ef21ae489981990ba60c040b984dd01d60994388809b00ce0452024c02900c200640248009023600d40848011249a47fc8dc812f2266174c180805b0ce21c440a0924909ba1d2c13287e50136019e0378f62809300640148061006a04240088067033e00240088049222a174c18081730d72037420584dd0e2209948db809b026601bc7a340498012004405691210d7203742f083b500921374270811922621e4c79a82e101f501260a084dd09b244bc0198711226201243d0813280cf006400480610236042401480112376019c056913480cf0c3c03a81ff072e156c170833f0e22492a030c0290006422a014c501003200a403380610d1a030c85e40678d220024030801102121a348a280c901ba09dc26184d909ba201401982fb2215018600187cc80531a4400c800900c200a406180c50d1a438406e84d909ba00cc388822721fa019c2f0879309c203ec08c8f30818b006403080c30012046c014859c818700242b881db12e21a640e8867109ba090c2e980c506ed018601480190012000c221868d21da0b940ed897103a201842d0402980320024001803500521b2434686b9018601bc03a8f49222e051c2e9856b142a14aa061c01102660ed48de40c184ca182c0a780870ad614aa014c10900320024014868d01ba136426e803305f6002406e84d909ba00cc3888011019209dc26188050d7200d489b813300de3cdc2f08377024902b617d805b82e60c042e9833f0fee14bc2b7848301ed00ce19f856b09c20ce404340298032016c0848029066e1a3417d8615000647e40048413067e15ac2b78983040e48c477e847f077611942cd8761089e19ec0d084ff0a06141428e86a7044600cc7af87cf05e614d43a140618a4224044b8829e805300640048011000600a42ad833f120219c426180c080b70024001871502360cfc2ad8179005300d40088075036225e403d81ff0fb2225426184d3098e0bfc1878307253e4b4c227821f044247e47208e3d023e1154111805b04ee1094273925d1dfa030c2f7858b01be09f200cc029003201848c5869523d1018600c802904f5006601488d9005200640d68061111e3de407f81030a220544838801d209e0e442888779015905468dd9201226a43ec00e815082d71a549264151806e01d43f08869071e492c388867b01d50186014875100c200a400c81ad0eba029434880ff20060074081803501b2022c03a83610fc221a415d80eb0e22084a052c691208900a600c8029205e02948304149865a1a92052c88f02a203fc17385110aae040c06480dd04ee130c402876c80c3223c00c40298052006428880610722223a030c0290032223c07f806100ba019e34690f30bc21ac41a184dd0281018628888448053) (q (ReplayFast.packedGroup 6 0x1a617f8c0b09e210dc29982d9072a1d0c350811d13a6113c1c18337026217fc100406384b2429a030c6d11d5501762d7853680b700dc02180ab0d6e0be44424059803a01dc5d0404d8d1a11d415a80051d55008e4c88287124a01c417f8245035e071c011833680870064838403390fe00ca01fc991050e24940388135048900f60019098806f000c29e40319fd61a347f6402f8e8e008400d9042804300142bf8005211e006c10b4005864e1d1c00180310542006c0178413000a1284010803707362a8c2ad84c300773c74039877120a900de00182a10d6e1e541c2839b08d62a8c17c80cf0c56107c35186a704822812002c005066d00c600d9044805f022c017845707ee00c45be904501160fdc0018f1d00e62db433d83bc8063104c04584a1083601cc018849710e22db2018c679232100be00184572095001600286c90037006c00f402581060a144cb4005864e240c002801b0006148c010c00302dd006e1cd846b1546006c3064005921a000c0028021004a120400f89030006453c8c38fc1003a00dc03c81fc804b0084002801f1206000c81b8003004a00bc1e68fb2805f0d842da801d00f2000c55184c30dfa4a94455803710d223a423c91ac804b000c8d786952481007e001839b08d62a8c091860d04721e04096801f0a9d0086481800320d900164818747154600141cd8573000613ac010820702dd0086209882502b5001600181230736156c55184c3120600140aa81a90e8e007486191ad082a11bc8c34005914e1d1c8c74003800a15c400183c100420094364402380f20592010c475004200142b88003004600bc0ef816103d2305c0e3803c805f008c23a8021000600140f383eb03a219c40e781f0804b001407f8571000610d4338833e8047008c0024021817e0016002802100b6010a010c005020a1c6400184130bc20cfc2b781a30cb2057c4c1803f00421ab4017867f029603cc0404021807e001408280030e32018419f81a30cb215bc01280910d92000c0028719020a0cfc0d186590ade00fc0128091066e104c4c180210536004403c9075009a00c403c8719007605c4850404d9dbe432c23b91b2807f0184010908f121a001408283f700ba036c19b8aa30986104c38c8983004200fc14d801102be01648299015009a1c6401d806302e23d8202cd0e122ba46540349207007616d427c40319d7e00c4087402180060014082841300421ab438c845b035615ac2b7802f01e619fc0d187e70cb20164040c08101f100be2b78003000a0414209845b0d5a1c641438193005e06540ea80d680b304142a380588103112c1698420805f2edc11e822d02260c8408540218d2a020400280210356000c0d180250cb215bc017808f01221b22047c05d0d9100be002833708261c644c1829b0022023c0488a2900f216a40b8802f0451023e02e8a3281031a5400281ab0006068c04780258e320dfc1c6802501020512047c08f000a06ac00181a30cb215bc2d680918006001414d8287032626440ea80d106420abc1fa8518811f001402e86950b59018e01d80e68043000c14d871909be1ae44c28215004214b416285c703ca034c06b80910a12018c5f64081820a16fc1b4805f834a062a02ec46b15460e6c001835b003708e43c0805f003500863588080800b0014832800300ba001401080a680bb001402e80a100ba00140018287059a24944708a5323ca010c195808f2391017634a805c80c7000c03184df0d72269c06584af0b8e066426080ef01a50176002800300ba0b3427a405d80ba000c00288e10d1a475202ec47500860172047c31507e217c414582ab0499017600284f5000a104c0018287124a294c19583f10be20a2c12682ab001e1e4434691c6809b01e41a84005809a192c0268003000a00848294005809a405400187fb059a000c0308043009a17841438435051e114c1038991124a01740388a530ce2026c15882ff065605b41f885f107a20a2c179824d01ae095c0478093098604c40e68337014a169c2fd85ff0e86001491b89a922e1001600286fd06c249ac05b40a5829a1bfc37a8b29179a059c5df404d809a0c6a038c287124a294c16b832a809b1a54001804d004228ca026c061009a010e05a8042809b1a341878061000601343fd82cd00bb01840018413050e081c4c8892514a6088c19585f105ae0f44126828b011e035c12b81cd001e130c19b807102da01e4052802f1dfe017477640a5800e4a9442381f308610136001804d051e0c0c19b80a523621b248c991430572125403c869d10d5029600186b7051e0ed410940818006137c0cc8080804310d43358287132224940108a53065617c41e884d70489018e27b808b0006118c27b8a2d0a8a150c28f844c8087000c2f084db08c2282403180a503de148402140a584c6018e00185e109b61184504878b066609d40318272813718b40eb89008103122c0658c27094a171c1bb80f90ad611a2033c4570175018e25a812880c3178400184df06760f040608aa30ce215bc27740338656072c0c6402582060774001401b819a01b200cc68d20e9000e019806100ce03640198063000601841f740038032006c031800300b604142968295085a0d642d38025102a4042031c0610ea2006400d80610006016c08286b90a5a0a54216835902fa018c2d38355102a) (ReplayFast.packedGroup 6 0x1dc29d400980de220c182804480030fb40004005802a03b2000c18f0df61d142a0821100020024002908a8013003400e80010012004c00b80190d7600da00cc0010e59005e10880052121004e0108211000a3a92006c00100420034004803700263bb400a920100ba47da009c00d000200dc01080090026005483b86bb20d5004e10880051dd10006001801100024254346803c8023000c1cd845704721834235812306ba04b403686a7097a03d2000c00d00120064838801d0192037413b84c3214e3aac016801301ba1374064815d00060a847948011204e2fdc03a80010b66005c80840198032018c34680dd09ba03240ae80030542223c00e802b00222fdc757802d000640ac18c80750b66005e1f582e30ab60102008c0c904fe0a1406e86b90125003600680d5004e28243c5862b0ab6008419e80110cfa000c27584e5004614cc258851711923a9401687e900de00fa006c003073e19f42308a090f1601fc1ef842109ba06fa004c00905ea0034004809f000616040548514801b002482c8009013e0032007c07506ad00361f4800d00064172006c6b705f2003400b83370f2a05d41c2828504fe003c52283eb004a0bdc3b1805f075e07140e480870f0e19b4154400f870a1e54007890112e227ec1be88df053e1d3a00bc02f002e00b438f401780ea0554017801700921fa42ad88af120211442238467008201d405883b923d2471c8f384c921a9012603a87e91192239c28b91d70a72470a007c003079606340f483a50af2197c14f400d87d2104c363888f01ba0324026800311be0034007911b0092434a006c1e100ce037406486b711be003c244807500920032007c0c904fe015406e400d8b12435c12e90ce8013003c006882b0012000c1ea833d01710036007800d0952021403480a90189003603e800f01220214057800d0d6e0c4c2bb807701321a3404a921c81333bdc2989222812b14c4779409180fa00240458197095a0214057816901750216004800307aa008c19e82490d6e031c14285550f82037413f800300aa041c0ec8094801f063c37d809f0df6003c03380c904fe0a1444780dd00560384093808501060adc5218090801f1bec04f86fb00061adc0078f6f1eea02ac17c8f7a801f1bec35b8211001e0b8417c80052119003e010816d0d6e0be4007846d0169003e20986b700ea031c007833704fe00ac0ba838501c2026401281850a1e062a05ac0031d4202d475340bb817601d480f40bb8d6e3a8c18b8531210102ce4968fd680b3125402c405587d60094268840906de06e402a40af9fb61a347ef40898066000c14480030559017e2e280b300bd00ce147803280871a3c84e4033806600dc05780338112010c01940b981724562021c0a900850226044833d006502261f686fa80f302ec926406b8d264932034c0bd23e5018690685af244900ce0308033050e032403490612116008c81d4069850e032405c872d00461cba030c06100f20a1c492899114a60c84151810d010619c41b382d5074e0932019c03300d20cdc044909500d641ec84d90870bd64262044c033124a0bfc19b80bb017e41fc8538089214902fe05f91ce806701a41438032816b02ac75640b1a3b2159486840898ac204aa025c0cb0186002a01fcf5f0d1a3d72019c2830442294c3c0803f016a044c3918089006500fe0e380b1007e012a008c011001e10440b640cb8522030c08840c5a42e1a3490a40c386420c7408982e88183052435340b78d0e02da05fc69323d102f634691f481771a3c37740b78a9610e205ac9f501ad012e0c68177030d00fe01f85d90c9e012a058c64d0cae15d402040ad8aca04f40d387f0814f012444740a58146040406486b9084e210c06e827f03060df41ec81c1091d028e1bf81010646250c10f80a1850a0b1a03cc28700f219c4262406780ce0e6c0f081910c19027e1df854c8127051c1368657056e020c0fc8aff0123119c11b86aa802700b4009408f8d72028a044c6250bb101fe1cf8a0900fe1e2a040c3df073e28243c584e309ba020415b857881030e7c504807f854e0fac03f812880f30a1c0e1838d05660c84044899080e71ae4262884306fe109c1918183059d01c652286b9132e054a034c6b902c50186191892480b71c4c1624025948a009202ac17f0e1e1e5a029c3f9017a015405884ec802701bc009404d813e05a201fc6230bb2195c2ba40138026067201dc3ff066d008e3a380058046414c02980d5004e2824011803708ea0ad400283a1066e00ec02d8071007e013202dc0d5004e004403b853700d20a342d390a900b642b2026c0d5004e3ff478a8073051900ee0118475056a0014757402380a601e401d803700a6013400a878b09861184504855b00c201e40118470807700dc504855b0f16130c06a80270075008e06a8027006e0a3403980231e19018603b806080f31a34038904e80c300b4030407180a611d42a640618fd228dc457806080d301dc298406188f614cc248827480b70cf408b8237046a02cc0c5818d076207143c440538e8e1fec021805b00a5008e23a82b5000a008a029c475056a001401b800300c202ac00e8413110a19ec03185af0a6e01c43468f7d086a264402989250ce2088c1588069214101c633d8037003a0ad400184131ef210d44c88053124a19c411182b1213a))) (q (ReplayFast.packedGroup 6 0x304003870c8017004c00540098ff6000c102823300120092003c65f0a160042000c7fb08a60002002c0970ff5000e3fd80050006001a009c67f002624c403281b4802708bc49886a480231d8c0da400f8d0a0036119820504d61acc1298b6502b20822000c67f0001002e117834d0411001e36981ed000e413c0f680070fd9002613380e4800f02240004005806600060c7800107261a4c000c0050002000c841400580021a34001907e8003000400380308003000400387068003001c00692170002001c0068005056a43bc2b68029000100160028009000e0034005922b003a0424000923f2482133c2028337007a48f424a805108aa0c94228400b800e0024002801d000203a4007920900164392007c02f0001003600382c08017000415e802f066e02cc13c8804800f001c7be8121000f001400e80070026001c22180090aed001e005800700020014004801d001e004400690e88023002400d400f806a006c90f920f099e124c3948569244d001e0058009000a00740008007001e483c90f8ef721d20ffc00f400f800a02a4004801d000200bc01490ed0b3e20d4880400780160014004801d0002001c007921f241e124c913400f857a487c77b803b241d001e000802f000a104c01a801d001e01dc41b8aad0fc2001c24a928f24ca1a6c00c400f800a02a4000802f0136008c18e832105fe002400e8efd246a48ec00784b706fe00f491888971ebe06f404182e90f1a092c00a400f806a042419b81d3013a01d40d885b30fb22de437f830c8017002c0048005003a0004008860d0f020c8c18e8321015209fc19a82e90e5602a401a80270d6e00b2005c00b000a02a4000800f00521caa007c0050152002400e80010052003c01e8337046216c434685371d79003e0008005015200a4004800f076e1a3402c8ebc801f02a401183230461002e000800500161594054801d007a0084011400b801e001400480010aca02a400e8017006e002c3398109003a106401182ff03fe0cdc1bf802b07b5002e013800b052100de01a802d805a01dc1bd402d885201843f840278aca0bfc190831d03fe0cdc1bf84c5006e09fc03b806f010609b47ab40178aca0424054801d0832104c01182ff002e07fc335833706fe0f6c01b8077004e00ae02581bd0055009e2b2824b0552108422a840f0cc1008e110821f050a08dc011401788260a4417f824b03fe0cdc25b84c504fe005610c8328801f001400085650d6e02a400e861b0e2e0bfc0ff82c5066d0026004853c801b0c8c3064009801a10fc004800d000a00040138017003a003c054831f00e600542b090f8801f00e403a800f0a7e4292013c68f0019005e00e81090ac61a3c00b80750c7e0056054801d084e1ae42628843002a09fc12b85a70b9e146c0ec88bf0382211c04181f7063a0b641ec40178ac6042401c82e30b4e003c31f80158d7213140d9837d0429003e2d9806a801b1504002800100120034007801521d202a401f40158012003c0008005001a1a3401390e6801f00040028009001a00540548001005a005c007402d800200b401fc323043e250c21380a3058e00fc09b402d814a42c2007c0a9003a00040aa802d001e0f84426804112860c8c09b821f06a6088c0fa82d9066a0b3a020c0110b3d00b6000802721f9005600080050152005c000800500120034054802d0d1a00040528015215d00fe1a98334805b0014054801d02aa0104007802d0d1a055405480010192037444784dd008616cc0c0855d08aa124401f8657004e0e0a021d0fb1e0a0c8c09b8057043d0106000868d21ee00564a18323026e109c10f8353004500360069083002a029481540158152029a006c109003a10642b2800d002a15ec020806f0d1a449c7ac86b9058a1644389829909e60e2c36e8c66808313243469127243a1ae402d4015803a0034054868d0082005400bc713002d01062b28109003a14e40cd866109221154228844f070618ac32b803f814a082a00bc23d063a032419a8046802b0294898400d8aca00d403a82e30b66421403d84c301b90026002800101520b0a002c0050dc20052002c015001201f4002400980121c1c00a400980fa00540048017001a116200fc0fd06460cdc110821f06fe028200cd247009e493a006c0010032110c3f7800d00f1005e34980148013000400c841108861ae4013808f0522014c34985830d721a3c021879b1ec600247814015802e007c834801500fa3a8a00fc03f002e0a94008c011003d00fe2598017802e00fc05740198d6e1c5c2088697003100fe00b83990002020401f4019862e006201bc035015900a61918a450442087c1428022802f005c37d4027884e03f4191802700e1005e01b8001007e10ec0008017006e007c01f8041005206dc2d7868d0a6e3bb2020d1ff23f2481c35d8eee807f1e2c2308a0905a218ac58580b704c215e201ec6b306fe09bc2628253011a0a140c18083063a0f6201bc0810002109c05280c901ba09dc2618407100a170c07e8323004f291410f8023866a0b1a00bc0170002009c01791ef23e647c42678022805f097c20986b705220062013c5530001008e8f78381057a246419b90db006a1ca2010c389066d006638b838107ba1adc09d8a8301160c8449e83ab0819005e11f8000802701dc26580390fd20d24165400d8996) (q (ReplayFast.packedGroup 1 0xc000800d000d00263fd8003040a2edc1078083050a0dcc12781fb0499001e3fd8003000208cc5b2800b049e000c3fd8233001e0004102832b0012) (ReplayFast.packedGroup 0 0x3a38001000a000a000c0090ff6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38741 : (runProg 6 (evenMask 217) (s38741,get4 s38741 0) p38741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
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
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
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
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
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
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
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
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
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
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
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
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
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
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h10 h50 h51 h57 h67 h69 h74 h85 h116 h119 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s38741 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3382,(R (R Z7174 u10 10) u74 74),(R u1 Z3 1)⟩,⟨Z924,Z4947,(R Z7765 u119 119),Z924⟩,⟨(R u96 Z1651 96),Z5679,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2378 112),(R Z6518 u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z255,Z3616,(R (R Z7262 u10 10) u74 74),Z255⟩,⟨(R u85 Z1177 85),Z5035,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1899,Z5865,Z1899,Z1899⟩,⟨(R u113 Z2553 113),Z6723,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3848,(R Z7397 u123 123),(R u65 Z449 65)⟩,⟨Z1363,Z5183,Z1363,Z1363⟩,⟨(R u112 Z2061 112),Z6100,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2840,(R Z6876 u123 123),Z2840,Z2840⟩⟩,⟨⟨Z657,Z4782,(R Z7563 u119 119),Z657⟩,⟨(R u85 Z1510 85),Z5342,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2242,Z6300,Z2242,Z2242⟩,⟨Z3150,Z7054,Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3436,(R (R Z7194 u10 10) u74 74),(R u65 Z64 65)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4971,(R Z7793 u119 119),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1734 u33 33),Z5727,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2411 48),(R Z6564 u123 123),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R Z294 u69 69),Z3658,(R (R (R Z7285 u10 10) u74 74) u123 123),(R Z294 u69 69)⟩,⟨(R u96 Z1229 96),Z5066,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1950,Z5958,Z1950,Z1950⟩,⟨(R u116 Z2674 116),(R (R Z6754 u10 10) u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z535 u9 9),Z3872,(R Z7449 u119 119),(R Z535 u9 9)⟩,⟨Z1397,Z5217,Z1397,Z1397⟩,⟨Z2121,(R Z6154 u119 119),Z2121,Z2121⟩,⟨Z2959,(R (R Z6907 u10 10) u74 74),Z2959,Z2959⟩⟩,⟨⟨Z705,Z4863,Z7604,Z705⟩,⟨(R u96 Z1547 96),Z5453,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2285 112),Z6346,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3182,Z7088,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z146,Z3462,(R (R Z7214 u10 10) u74 74),Z146⟩,⟨(R u116 Z1035 116),Z4993,(R Z7832 u123 123),(R u116 Z1035 116)⟩,⟨Z1763,Z5794,Z1763,Z1763⟩,⟨(R u48 Z2463 48),(R Z6623 u123 123),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z320,Z3699,Z7322,Z320⟩,⟨Z1283,Z5105,Z1283,Z1283⟩,⟨Z1976,Z6018,Z1976,Z1976⟩,⟨Z2750,Z6778,Z2750,Z2750⟩⟩,⟨⟨Z573,Z4084,Z7496,Z573⟩,⟨(R u32 Z1431 32),Z5256,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2162 u10 10),(R (R Z6184 u10 10) u74 74),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2996,Z6961,Z2996,Z2996⟩⟩,⟨⟨Z747,Z4911,(R Z7632 u123 123),Z747⟩,⟨(R u32 Z1579 32),Z5555,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2329,Z6392,Z2329,Z2329⟩,⟨(R (R Z3262 u119 119) u123 123),Z7121,(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩⟩,⟨⟨⟨Z186,Z3533,(R (R (R Z7244 u10 10) u74 74) u119 119),Z186⟩,⟨Z1121,Z5013,Z1121,Z1121⟩,⟨(R u116 Z1847 116),Z5833,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2482 112),Z6686,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z360,Z3761,(R Z7360 u123 123),Z360⟩,⟨Z1316,Z5141,Z1316,Z1316⟩,⟨Z2018,Z6052,Z2018,Z2018⟩,⟨Z2777,Z6817,Z2777,Z2777⟩⟩,⟨⟨Z628,Z4741,Z7532,Z628⟩,⟨Z1485,Z5280,Z1485,Z1485⟩,⟨Z2203,(R (R (R Z6226 u10 10) u74 74) u123 123),Z2203,Z2203⟩,⟨(R u116 Z3093 116),(R Z7029 u123 123),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4931,Z7717,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1629 32),Z5624,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2346,Z6430,Z2346,Z2346⟩,⟨Z3323,Z7144,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3393,(R (R Z7179 u10 10) u74 74),(R u65 Z21 65)⟩,⟨(R Z931 u81 81),Z4951,Z7769,(R Z931 u81 81)⟩,⟨(R u96 Z1655 96),Z5688,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2388 112),(R Z6526 u123 123),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z267,Z3620,(R (R Z7267 u10 10) u74 74),Z267⟩,⟨(R u85 Z1188 85),Z5046,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z1919 u69 69),Z5870,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u113 Z2557 113),Z6735,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z512,Z3860,(R Z7407 u119 119),Z512⟩,⟨Z1373,Z5189,Z1373,Z1373⟩,⟨(R u112 Z2071 112),Z6110,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u116 Z2878 116),Z6882,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨(R Z668 u69 69),Z4823,Z7583,(R Z668 u69 69)⟩,⟨Z1519,Z5375,Z1519,Z1519⟩,⟨(R u48 Z2254 48),Z6314,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3154,Z7059,Z3154,Z3154⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3443,(R (R Z7199 u10 10) u74 74),(R u65 Z71 65)⟩,⟨(R Z1014 u52 52),Z4976,(R Z7799 u119 119),(R Z1014 u52 52)⟩,⟨Z1749,Z5742,Z1749,Z1749⟩,⟨(R u112 Z2431 112),Z6574,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3665,(R (R (R Z7290 u10 10) u74 74) u123 123),(R Z298 u69 69)⟩,⟨(R u96 Z1238 96),Z5070,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1955,Z5974,Z1955,Z1955⟩,⟨(R u116 (R Z2678 u115 115) 116),(R (R Z6759 u10 10) u74 74),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z542,Z3876,(R Z7459 u123 123),Z542⟩,⟨(R Z1408 u123 123),Z5231,(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨Z2130,(R Z6162 u123 123),Z2130,Z2130⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z6913 u10 10) u74 74) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z720 u74 74),Z4875,Z7611,(R Z720 u74 74)⟩,⟨(R u96 Z1557 96),Z5476,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2302,Z6360,Z2302,Z2302⟩,⟨Z3206,(R Z7093 u123 123),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z158,Z3491,(R (R Z7219 u10 10) u74 74),Z158⟩,⟨(R u85 Z1077 85),Z4997,(R (R Z7849 u119 119) u123 123),(R u85 Z1077 85)⟩,⟨(R Z1787 u33 33),Z5800,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2468 48),Z6636,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z326,Z3706,Z7329,Z326⟩,⟨Z1293,Z5120,Z1293,Z1293⟩,⟨Z1989,Z6026,Z1989,Z1989⟩,⟨(R (R Z2757 u50 50) u53 53),Z6798,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z600,Z4172,Z7512,Z600⟩,⟨(R u96 Z1445 96),Z5260,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2170,(R (R Z6196 u10 10) u74 74),Z2170,Z2170⟩,⟨Z3005,(R Z6969 u123 123),Z3005,Z3005⟩⟩,⟨⟨Z763,Z4916,(R Z7695 u123 123),Z763⟩,⟨(R u96 Z1600 96),Z5564,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2333,Z6400,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7127,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3559,(R (R Z7248 u10 10) u74 74),(R Z190 u67 67)⟩,⟨(R u85 Z1127 85),Z5017,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1853,Z5844,Z1853,Z1853⟩,⟨(R u112 Z2487 112),(R (R Z6696 u119 119) u123 123),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z378,Z3810,(R Z7368 u123 123),Z378⟩,⟨Z1337,Z5146,Z1337,Z1337⟩,⟨(R Z2026 u119 119),Z6066,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2781,Z6840,Z2781,Z2781⟩⟩,⟨⟨Z638,Z4757,Z7538,Z638⟩,⟨Z1498,Z5287,Z1498,Z1498⟩,⟨Z2210,Z6242,Z2210,Z2210⟩,⟨Z3109,(R (R Z7039 u10 10) u74 74),Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4935,(R (R Z7728 u119 119) u123 123),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1636 32),Z5636,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2350 48),Z6438,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3327,(R Z7150 u123 123),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3399,(R (R (R Z7184 u10 10) u74 74) u119 119),Z35⟩,⟨Z936,Z4958,Z7775,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5700,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2402 48),Z6534,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z286,Z3637,(R (R Z7271 u10 10) u74 74),Z286⟩,⟨(R u32 Z1209 32),Z5056,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1924,Z5879,Z1924,Z1924⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z6744 u119 119),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z520,Z3864,Z7416,Z520⟩,⟨Z1377,Z5194,Z1377,Z1377⟩,⟨Z2083,Z6126,Z2083,Z2083⟩,⟨(R u113 Z2927 113),Z6893,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z679,Z4839,Z7592,Z679⟩,⟨(R u32 Z1523 32),Z5386,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2261 48),Z6324,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3158,(R Z7066 u123 123),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3449,(R (R Z7205 u10 10) u74 74),(R u1 Z91 1)⟩,⟨Z1018,Z4981,(R Z7810 u123 123),Z1018⟩,⟨Z1755,Z5746,Z1755,Z1755⟩,⟨(R u112 Z2435 112),(R Z6594 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z303,Z3671,(R Z7305 u123 123),Z303⟩,⟨(R u96 Z1245 96),Z5078,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1959,Z5992,Z1959,Z1959⟩,⟨(R u113 Z2713 113),Z6765,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z551,Z3880,(R Z7483 u119 119),Z551⟩,⟨(R Z1412 u123 123),Z5236,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨Z2135,(R (R Z6170 u10 10) u74 74),Z2135,Z2135⟩,⟨Z2985,(R Z6930 u123 123),Z2985,Z2985⟩⟩,⟨⟨Z735,Z4903,(R Z7623 u119 119),Z735⟩,⟨(R u96 Z1561 96),Z5498,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2313,Z6370,Z2313,Z2313⟩,⟨Z3222,Z7099,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z165,Z3500,(R (R Z7224 u10 10) u74 74),Z165⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5002,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5807,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2474 112),Z6644,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3715,Z7345,(R (R Z347 u67 67) u69 69)⟩,⟨(R Z1302 u81 81),Z5128,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z1996,(R (R Z6036 u10 10) u74 74),Z1996,Z1996⟩,⟨Z2764,Z6805,Z2764,Z2764⟩⟩,⟨⟨Z616,Z4512,Z7517,Z616⟩,⟨(R u96 Z1452 96),Z5264,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2184 u74 74),(R (R Z6206 u10 10) u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u51 Z3016 51),(R Z6990 u123 123),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z771,Z4923,Z7705,Z771⟩,⟨(R u96 Z1604 96),Z5585,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2338,Z6412,Z2338,Z2338⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7135 u123 123),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3566,(R (R (R Z7253 u10 10) u74 74) u119 119),(R u1 Z199 1)⟩,⟨(R u85 Z1131 85),Z5021,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u116 Z1864 116),Z5855,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2515 113),Z6705,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z392,Z3826,(R Z7388 u119 119),Z392⟩,⟨Z1351,Z5159,Z1351,Z1351⟩,⟨(R u48 Z2038 48),Z6082,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2785,Z6847,Z2785,Z2785⟩⟩,⟨⟨(R Z644 u9 9),Z4772,(R Z7544 u123 123),(R Z644 u9 9)⟩,⟨Z1502,Z5298,Z1502,Z1502⟩,⟨Z2230,(R Z6280 u119 119),Z2230,Z2230⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7044 u10 10) u74 74),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4939,Z7734,(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1643 96),Z5658,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2360 48),Z6446,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3335,(R Z7165 u123 123),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3427,(R (R Z7189 u10 10) u74 74),(R u1 Z41 1)⟩,⟨Z967,Z4967,(R Z7787 u119 119),Z967⟩,⟨Z1712,Z5707,Z1712,Z1712⟩,⟨(R u48 Z2406 48),(R Z6554 u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z290,Z3644,(R (R (R Z7276 u10 10) u74 74) u123 123),Z290⟩,⟨(R u32 Z1216 32),Z5061,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1934,Z5943,Z1934,Z1934⟩,⟨(R u116 Z2670 116),(R (R Z6748 u10 10) u74 74),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z530,Z3868,Z7422,Z530⟩,⟨Z1382,Z5198,Z1382,Z1382⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6138,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2939 113),(R (R Z6902 u10 10) u74 74),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z693 u10 10),Z4849,Z7600,(R Z693 u10 10)⟩,⟨(R u32 Z1533 32),Z5434,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2275 112),Z6338,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3176,Z7084,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3455,(R (R Z7210 u10 10) u74 74),(R u1 Z101 1)⟩,⟨(R u116 Z1025 116),Z4988,Z7816,(R u116 Z1025 116)⟩,⟨Z1759,Z5760,Z1759,Z1759⟩,⟨(R u48 Z2457 48),(R Z6616 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z309,Z3680,Z7315,Z309⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5093,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1969,Z6004,Z1969,Z1969⟩,⟨(R u113 (R u85 Z2726 85) 113),Z6772,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨(R Z560 u67 67),Z4056,(R Z7488 u123 123),(R Z560 u67 67)⟩,⟨(R u32 Z1420 32),Z5249,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2144,(R (R Z6178 u10 10) u74 74),Z2144,Z2144⟩,⟨Z2992,Z6951,Z2992,Z2992⟩⟩,⟨⟨Z739,Z4907,(R (R Z7628 u119 119) u123 123),Z739⟩,⟨(R u32 Z1575 32),Z5507,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2318,Z6383,Z2318,Z2318⟩,⟨Z3236,Z7104,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z182,Z3514,(R (R Z7239 u10 10) u74 74),Z182⟩,⟨Z1108,Z5009,Z1108,Z1108⟩,⟨(R Z1843 u52 52),Z5813,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2478 112),Z6652,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z353,Z3756,(R Z7351 u123 123),Z353⟩,⟨Z1307,Z5137,Z1307,Z1307⟩,⟨Z2004,Z6044,Z2004,Z2004⟩,⟨Z2773,Z6813,Z2773,Z2773⟩⟩,⟨⟨Z621,Z4720,(R Z7527 u119 119),Z621⟩,⟨Z1466,Z5269,Z1466,Z1466⟩,⟨(R Z2188 u74 74),(R (R (R Z6218 u10 10) u74 74) u119 119),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3075,(R Z7005 u119 119),Z3075,Z3075⟩⟩,⟨⟨Z775,Z4927,(R Z7710 u123 123),Z775⟩,⟨(R u96 Z1608 96),Z5603,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2342,Z6418,Z2342,Z2342⟩,⟨Z3319,Z7140,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3589,(R (R Z7257 u10 10) u74 74),(R u1 Z212 1)⟩,⟨Z1165,Z5030,Z1165,Z1165⟩,⟨(R (R Z1892 u33 33) u53 53),Z5859,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z6710 u123 123),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨Z405,Z3830,(R (R Z7393 u119 119) u123 123),Z405⟩,⟨(R Z1357 u74 74),Z5167,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u48 Z2047 48),Z6092,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2795,Z6855,Z2795,Z2795⟩⟩,⟨⟨Z650,Z4778,Z7551,Z650⟩,⟨(R u85 Z1506 85),Z5306,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R Z2238 u123 123),Z6290,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3133,(R (R (R Z7049 u10 10) u74 74) u119 119),Z3133,Z3133⟩⟩,⟨⟨Z920,Z4943,(R Z7746 u123 123),Z920⟩,⟨(R u96 Z1647 96),Z5673,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),Z6502,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3352,(R Z7170 u123 123),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3384,(R (R Z7175 u10 10) u74 74),(R u1 Z4 1)⟩,⟨Z926,Z4948,(R Z7766 u123 123),Z926⟩,⟨(R u96 Z1652 96),Z5681,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2385 112),(R Z6520 u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z261,Z3617,(R (R (R Z7263 u10 10) u74 74) u123 123),Z261⟩,⟨Z1180,Z5036,Z1180,Z1180⟩,⟨Z1900,Z5866,Z1900,Z1900⟩,⟨(R u113 Z2554 113),(R (R Z6731 u10 10) u74 74),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3854,Z7401,(R u65 Z450 65)⟩,⟨Z1368,Z5184,Z1368,Z1368⟩,⟨(R u112 Z2064 112),(R (R Z6102 u10 10) u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2864,(R (R Z6879 u119 119) u123 123),Z2864,Z2864⟩⟩,⟨⟨Z663,Z4783,(R Z7566 u123 123),Z663⟩,⟨Z1511,Z5353,Z1511,Z1511⟩,⟨(R u48 Z2243 48),Z6306,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3151,Z7055,Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3437,(R (R Z7195 u10 10) u74 74),(R u65 Z65 65)⟩,⟨Z989,Z4972,(R Z7794 u123 123),Z989⟩,⟨(R (R Z1735 u33 33) u50 50),Z5733,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2428 112),Z6566,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3660,(R (R (R Z7287 u10 10) u74 74) u119 119),(R Z295 u69 69)⟩,⟨(R u96 Z1232 96),Z5067,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1951,(R (R Z5962 u10 10) u74 74),Z1951,Z1951⟩,⟨(R u116 (R Z2675 u115 115) 116),(R (R Z6755 u10 10) u74 74),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨(R Z538 u9 9),Z3873,(R Z7451 u123 123),(R Z538 u9 9)⟩,⟨Z1400,Z5221,Z1400,Z1400⟩,⟨Z2122,(R Z6156 u119 119),Z2122,Z2122⟩,⟨Z2962,(R (R Z6908 u10 10) u74 74),Z2962,Z2962⟩⟩,⟨⟨Z706,Z4866,Z7605,Z706⟩,⟨(R u96 Z1548 96),Z5459,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2286 112),Z6348,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3184,Z7090,Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z152,Z3463,(R (R Z7216 u10 10) u74 74),Z152⟩,⟨Z1036,Z4994,(R Z7845 u119 119),Z1036⟩,⟨Z1765,Z5796,Z1765,Z1765⟩,⟨(R u48 Z2465 48),(R Z6624 u123 123),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z321,Z3701,Z7325,Z321⟩,⟨Z1284,Z5110,Z1284,Z1284⟩,⟨Z1977,Z6020,Z1977,Z1977⟩,⟨Z2754,Z6779,Z2754,Z2754⟩⟩,⟨⟨(R Z588 u10 10),Z4092,(R Z7497 u119 119),(R Z588 u10 10)⟩,⟨(R u32 Z1432 32),Z5257,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2164,(R (R Z6190 u10 10) u74 74),Z2164,Z2164⟩,⟨Z2997,Z6963,Z2997,Z2997⟩⟩,⟨⟨Z748,Z4912,Z7689,Z748⟩,⟨(R u32 Z1581 32),Z5558,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2330,(R Z6394 u123 123),Z2330,Z2330⟩,⟨Z3264,Z7123,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z187,Z3536,(R (R Z7245 u10 10) u74 74),Z187⟩,⟨(R u85 Z1124 85),Z5014,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1848,Z5834,Z1848,Z1848⟩,⟨(R u112 Z2483 112),Z6688,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z365,Z3762,Z7361,Z365⟩,⟨(R Z1328 u10 10),Z5143,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2021,Z6058,Z2021,Z2021⟩,⟨Z2778,Z6829,Z2778,Z2778⟩⟩,⟨⟨Z632,Z4742,Z7534,Z632⟩,⟨(R Z1488 u21 21),Z5281,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2204,(R (R (R Z6228 u10 10) u74 74) u123 123),Z2204,Z2204⟩,⟨(R Z3101 u123 123),(R (R Z7032 u119 119) u123 123),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4932,(R Z7723 u119 119),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1632 32),Z5625,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2347,Z6432,Z2347,Z2347⟩,⟨Z3324,Z7147,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3394,(R (R Z7180 u10 10) u74 74),(R u65 Z23 65)⟩,⟨(R Z932 u81 81),Z4952,(R Z7772 u119 119),(R Z932 u81 81)⟩,⟨(R u96 Z1656 96),Z5692,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),(R Z6528 u123 123),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z270,Z3632,(R (R (R Z7268 u10 10) u74 74) u119 119),Z270⟩,⟨Z1191,Z5049,Z1191,Z1191⟩,⟨(R Z1920 u69 69),Z5871,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u113 Z2558 113),Z6737,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z517,Z3861,(R Z7409 u123 123),Z517⟩,⟨Z1374,Z5191,Z1374,Z1374⟩,⟨(R u112 Z2073 112),Z6114,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u116 Z2885 116),(R Z6883 u123 123),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨(R Z669 u69 69),Z4825,(R Z7584 u119 119),(R Z669 u69 69)⟩,⟨(R u32 Z1520 32),Z5376,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2255 48),Z6318,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3155,Z7063,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3445,(R (R (R Z7200 u10 10) u74 74) u123 123),(R Z87 u74 74)⟩,⟨(R Z1015 u52 52),Z4977,(R Z7801 u123 123),(R Z1015 u52 52)⟩,⟨Z1750,Z5743,Z1750,Z1750⟩,⟨(R u112 Z2432 112),Z6584,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z299,Z3666,(R (R Z7291 u10 10) u74 74),Z299⟩,⟨(R u96 Z1241 96),Z5071,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1956,Z5976,Z1956,Z1956⟩,⟨(R u116 (R Z2679 u115 115) 116),(R (R (R Z6760 u10 10) u74 74) u119 119),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z545,Z3877,(R Z7470 u119 119),Z545⟩,⟨(R Z1409 u123 123),Z5232,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨Z2131,(R Z6164 u123 123),Z2131,Z2131⟩,⟨Z2976,(R (R Z6914 u10 10) u74 74),Z2976,Z2976⟩⟩,⟨⟨Z721,Z4880,(R Z7614 u119 119),Z721⟩,⟨(R u96 Z1558 96),Z5478,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2305,Z6362,Z2305,Z2305⟩,⟨Z3207,Z7094,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z159,Z3493,(R (R Z7220 u10 10) u74 74),Z159⟩,⟨(R u85 Z1083 85),Z4999,(R Z7850 u119 119),(R u85 Z1083 85)⟩,⟨Z1796,Z5801,Z1796,Z1796⟩,⟨(R u48 Z2471 48),(R Z6638 u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z335,Z3708,(R Z7330 u123 123),Z335⟩,⟨Z1296,Z5122,Z1296,Z1296⟩,⟨Z1990,Z6028,Z1990,Z1990⟩,⟨(R Z2758 u53 53),Z6799,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨(R Z612 u74 74),Z4192,Z7513,(R Z612 u74 74)⟩,⟨(R u96 Z1446 96),Z5261,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2176,(R (R Z6198 u10 10) u74 74),Z2176,Z2176⟩,⟨Z3006,Z6970,Z3006,Z3006⟩⟩,⟨⟨Z764,Z4920,Z7696,Z764⟩,⟨(R u96 Z1601 96),Z5565,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2334,Z6406,Z2334,Z2334⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7129,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3560,(R (R Z7249 u10 10) u74 74),(R Z191 u67 67)⟩,⟨(R u85 Z1128 85),Z5018,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u116 Z1854 116),Z5848,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2507 113),(R Z6700 u119 119),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z379,Z3813,(R Z7373 u119 119),Z379⟩,⟨Z1338,Z5147,Z1338,Z1338⟩,⟨(R Z2027 u119 119),Z6070,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2782,Z6843,Z2782,Z2782⟩⟩,⟨⟨(R Z639 u9 9),Z4758,Z7539,(R Z639 u9 9)⟩,⟨Z1499,Z5288,Z1499,Z1499⟩,⟨Z2217,Z6244,Z2217,Z2217⟩,⟨Z3115,(R (R Z7040 u10 10) u74 74),Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4936,(R Z7729 u119 119),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1638 32),Z5644,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2351 48),Z6440,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3328,(R Z7154 u119 119),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3422,(R (R Z7185 u10 10) u74 74),(R u1 Z36 1)⟩,⟨(R u51 Z943 51),Z4960,Z7777,(R u51 Z943 51)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5704,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2403 48),Z6542,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z287,Z3639,(R (R Z7273 u10 10) u74 74),Z287⟩,⟨(R u32 Z1210 32),Z5058,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1925,(R (R Z5887 u10 10) u74 74),Z1925,Z1925⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6745,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z521,Z3865,Z7418,Z521⟩,⟨Z1379,Z5195,Z1379,Z1379⟩,⟨Z2084,Z6130,Z2084,Z2084⟩,⟨(R u113 Z2928 113),Z6898,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z680,Z4841,(R Z7593 u119 119),Z680⟩,⟨(R u32 Z1530 32),Z5389,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2269 112),Z6330,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3163,Z7067,Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3451,(R (R Z7206 u10 10) u74 74),(R u1 Z92 1)⟩,⟨(R u116 Z1019 116),Z4983,(R Z7812 u119 119),(R u116 Z1019 116)⟩,⟨Z1756,Z5748,Z1756,Z1756⟩,⟨(R u112 Z2436 112),(R Z6596 u123 123),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z304,Z3672,Z7307,Z304⟩,⟨(R u96 Z1247 96),Z5083,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1960,Z5994,Z1960,Z1960⟩,⟨(R u113 (R u85 Z2714 85) 113),Z6766,(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨Z554,Z3881,(R (R Z7484 u119 119) u123 123),Z554⟩,⟨Z1413,Z5240,Z1413,Z1413⟩,⟨Z2136,(R (R Z6172 u10 10) u74 74),Z2136,Z2136⟩,⟨Z2988,Z6933,Z2988,Z2988⟩⟩,⟨⟨Z736,Z4904,(R Z7625 u123 123),Z736⟩,⟨Z1572,Z5499,Z1572,Z1572⟩,⟨Z2314,Z6374,Z2314,Z2314⟩,⟨Z3228,Z7100,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z179,Z3503,(R (R (R Z7225 u10 10) u74 74) u123 123),Z179⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5004,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5809,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2475 112),(R Z6646 u123 123),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3716,Z7346,(R (R Z348 u67 67) u69 69)⟩,⟨(R Z1304 u81 81),Z5129,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1997,Z6038,Z1997,Z1997⟩,⟨Z2768,Z6808,Z2768,Z2768⟩⟩,⟨⟨(R Z617 u74 74),Z4536,(R Z7518 u119 119),(R Z617 u74 74)⟩,⟨(R u96 Z1456 96),Z5265,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2185 u74 74),(R (R Z6208 u10 10) u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u51 Z3017 51),Z6993,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z772,Z4924,Z7707,Z772⟩,⟨(R u96 Z1605 96),Z5586,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2339,Z6413,Z2339,Z2339⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7136,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3572,(R (R Z7254 u10 10) u74 74),(R u1 Z201 1)⟩,⟨Z1140,Z5024,Z1140,Z1140⟩,⟨Z1866,Z5856,Z1866,Z1866⟩,⟨(R u113 Z2516 113),Z6706,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z398,Z3827,(R Z7390 u123 123),Z398⟩,⟨(R Z1354 u74 74),Z5160,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u48 Z2041 48),Z6084,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2786,(R Z6852 u119 119),Z2786,Z2786⟩⟩,⟨⟨Z645,Z4773,Z7547,Z645⟩,⟨(R u85 Z1503 85),Z5303,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2233,Z6284,Z2233,Z2233⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7045 u10 10) u74 74),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4940,(R Z7737 u119 119),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1644 96),Z5661,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2361 48),Z6494,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3337,(R Z7167 u119 119),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3430,(R (R Z7191 u10 10) u74 74),(R u1 Z42 1)⟩,⟨(R (R Z984 u81 81) u115 115),Z4968,(R Z7789 u123 123),(R (R Z984 u81 81) u115 115)⟩,⟨Z1723,Z5712,Z1723,Z1723⟩,⟨(R u48 Z2407 48),(R Z6556 u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z291,Z3651,(R (R Z7277 u10 10) u74 74),Z291⟩,⟨(R u32 Z1218 32),Z5062,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1943,Z5951,Z1943,Z1943⟩,⟨(R u116 Z2671 116),(R (R Z6749 u10 10) u74 74),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z531,Z3869,Z7437,Z531⟩,⟨Z1385,Z5203,Z1385,Z1385⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6142,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2942 u123 123),(R (R Z6903 u10 10) u74 74),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R Z694 u10 10),Z4854,(R Z7601 u119 119),(R Z694 u10 10)⟩,⟨(R u32 Z1534 32),Z5436,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2279 112),Z6340,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3179,Z7085,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3456,(R (R (R Z7211 u10 10) u74 74) u119 119),(R u1 Z102 1)⟩,⟨(R u116 Z1028 116),Z4990,(R Z7817 u123 123),(R u116 Z1028 116)⟩,⟨Z1760,Z5785,Z1760,Z1760⟩,⟨(R u48 Z2459 48),Z6618,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z310,Z3682,(R Z7316 u119 119),Z310⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5097,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1971,Z6010,Z1971,Z1971⟩,⟨Z2734,Z6774,Z2734,Z2734⟩⟩,⟨⟨(R Z562 u67 67),Z4060,Z7491,(R Z562 u67 67)⟩,⟨(R u32 Z1425 32),Z5250,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2158 u10 10),(R (R Z6179 u10 10) u74 74),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2993,(R Z6955 u119 119),Z2993,Z2993⟩⟩,⟨⟨Z740,Z4908,(R Z7629 u119 119),Z740⟩,⟨(R u32 Z1576 32),Z5508,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2326,(R Z6386 u119 119),Z2326,Z2326⟩,⟨(R (R Z3258 u119 119) u123 123),(R Z7105 u123 123),(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩⟩⟩,⟨⟨⟨Z183,Z3528,(R (R Z7240 u10 10) u74 74),Z183⟩,⟨Z1114,Z5010,Z1114,Z1114⟩,⟨(R Z1844 u52 52),Z5814,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2479 112),(R Z6676 u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z354,Z3758,Z7353,Z354⟩,⟨Z1309,Z5138,Z1309,Z1309⟩,⟨Z2010,Z6046,Z2010,Z2010⟩,⟨Z2774,(R Z6814 u119 119),Z2774,Z2774⟩⟩,⟨⟨Z622,Z4732,Z7528,Z622⟩,⟨Z1472,Z5270,Z1472,Z1472⟩,⟨Z2189,(R (R (R Z6220 u10 10) u74 74) u119 119),Z2189,Z2189⟩,⟨(R Z3077 u52 52),(R Z7007 u123 123),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z777,Z4928,Z7711,Z777⟩,⟨Z1624,Z5618,Z1624,Z1624⟩,⟨Z2343,Z6420,Z2343,Z2343⟩,⟨Z3320,(R Z7141 u119 119),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z247,Z3613,(R (R Z7258 u10 10) u74 74),Z247⟩,⟨Z1167,Z5031,Z1167,Z1167⟩,⟨(R (R Z1894 u33 33) u53 53),Z5860,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z6712 u123 123),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3831,(R Z7394 u119 119),(R u65 Z443 65)⟩,⟨(R Z1358 u74 74),Z5173,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u48 Z2048 48),(R Z6094 u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2796,(R Z6859 u119 119),Z2796,Z2796⟩⟩,⟨⟨Z651,Z4779,(R Z7557 u119 119),Z651⟩,⟨(R u85 Z1507 85),Z5308,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R Z2239 u123 123),Z6294,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3138,(R (R Z7050 u10 10) u74 74),Z3138,Z3138⟩⟩,⟨⟨Z921,Z4944,(R Z7750 u119 119),Z921⟩,⟨(R u96 Z1648 96),Z5674,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),Z6506,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3372,Z7171,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3385,(R (R Z7177 u10 10) u74 74),(R u1 Z8 1)⟩,⟨Z927,Z4949,Z7767,Z927⟩,⟨(R u96 Z1653 96),Z5686,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2386 112),Z6522,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z262,Z3618,(R (R Z7264 u10 10) u74 74),Z262⟩,⟨(R u85 Z1185 85),Z5042,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1911,Z5868,Z1911,Z1911⟩,⟨(R u113 Z2555 113),Z6732,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3858,Z7402,(R u65 Z452 65)⟩,⟨Z1371,Z5185,Z1371,Z1371⟩,⟨(R u112 Z2065 112),(R (R Z6104 u10 10) u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2865 u52 52),(R Z6880 u119 119),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R Z665 u69 69),Z4789,Z7578,(R Z665 u69 69)⟩,⟨(R u85 Z1512 85),Z5362,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2248 48),Z6310,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3152,Z7057,Z3152,Z3152⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3439,(R (R Z7197 u10 10) u74 74),(R u65 Z67 65)⟩,⟨Z992,Z4973,Z7795,Z992⟩,⟨(R (R Z1736 u33 33) u50 50),Z5738,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2429 112),Z6568,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3661,(R (R (R (R Z7288 u10 10) u74 74) u119 119) u123 123),(R Z296 u69 69)⟩,⟨(R u96 Z1235 96),Z5068,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1953,(R (R Z5964 u10 10) u74 74),Z1953,Z1953⟩,⟨(R u116 (R Z2676 u115 115) 116),(R (R Z6756 u10 10) u74 74),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z539,Z3874,Z7456,Z539⟩,⟨Z1403,Z5225,Z1403,Z1403⟩,⟨Z2125,Z6158,Z2125,Z2125⟩,⟨Z2965,(R (R Z6910 u10 10) u74 74),Z2965,Z2965⟩⟩,⟨⟨Z707,Z4867,(R Z7608 u119 119),Z707⟩,⟨(R u96 Z1549 96),Z5473,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2287 112),Z6352,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3189,(R Z7091 u119 119),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z153,Z3465,(R (R Z7217 u10 10) u74 74),Z153⟩,⟨(R u85 Z1070 85),Z4995,(R Z7846 u123 123),(R u85 Z1070 85)⟩,⟨(R u51 Z1773 51),Z5797,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2466 48),Z6626,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z322,Z3703,Z7327,Z322⟩,⟨Z1286,Z5116,Z1286,Z1286⟩,⟨Z1981,(R Z6022 u123 123),Z1981,Z1981⟩,⟨(R (R Z2755 u50 50) u53 53),Z6795,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z590,Z4100,(R Z7499 u123 123),Z590⟩,⟨(R u96 Z1440 96),Z5258,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2167,(R (R Z6192 u10 10) u74 74),Z2167,Z2167⟩,⟨Z2998,Z6966,Z2998,Z2998⟩⟩,⟨⟨Z749,Z4913,Z7692,Z749⟩,⟨(R u32 Z1582 32),Z5562,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2331,(R Z6396 u123 123),Z2331,Z2331⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7124 u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3553,(R (R (R Z7246 u10 10) u74 74) u123 123),(R Z188 u67 67)⟩,⟨(R u85 Z1125 85),Z5015,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u116 Z1850 116),Z5837,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2484 112),(R Z6690 u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z366,Z3763,Z7363,Z366⟩,⟨(R Z1330 u10 10),Z5144,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2024 u119 119),Z6062,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2779,(R Z6835 u119 119),Z2779,Z2779⟩⟩,⟨⟨Z633,Z4745,(R Z7535 u119 119),Z633⟩,⟨Z1489,Z5284,Z1489,Z1489⟩,⟨Z2205,(R (R Z6230 u10 10) u74 74),Z2205,Z2205⟩,⟨Z3105,(R (R Z7037 u10 10) u74 74),Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4933,(R Z7725 u123 123),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1633 32),Z5632,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2348,(R Z6434 u119 119),Z2348,Z2348⟩,⟨Z3325,(R Z7148 u119 119),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3395,(R (R Z7181 u10 10) u74 74),(R u65 Z32 65)⟩,⟨(R Z933 u81 81),Z4956,Z7773,(R Z933 u81 81)⟩,⟨(R u96 Z1657 96),Z5693,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2390 112),Z6530,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z284,Z3633,(R (R Z7269 u10 10) u74 74),Z284⟩,⟨(R Z1199 u119 119),Z5053,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z1922 u69 69),Z5872,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u51 (R u49 Z2586 49) 51),Z6739,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z518,Z3862,Z7414,Z518⟩,⟨Z1375,Z5192,Z1375,Z1375⟩,⟨(R u112 Z2074 112),Z6116,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2890 u119 119),(R (R Z6884 u10 10) u74 74),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R Z670 u69 69),Z4826,(R Z7586 u123 123),(R Z670 u69 69)⟩,⟨(R u32 Z1521 32),Z5379,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2259 48),Z6320,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3156,(R Z7064 u119 119),Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3446,(R (R Z7202 u10 10) u74 74),(R u1 Z89 1)⟩,⟨Z1016,Z4978,(R Z7808 u119 119),Z1016⟩,⟨Z1751,Z5744,Z1751,Z1751⟩,⟨(R u112 Z2433 112),(R Z6586 u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z300,Z3668,(R (R (R Z7292 u10 10) u74 74) u123 123),Z300⟩,⟨(R u96 Z1242 96),Z5072,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1957,Z5978,Z1957,Z1957⟩,⟨(R u116 Z2680 116),(R (R Z6761 u10 10) u74 74),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z548,Z3878,(R Z7472 u123 123),Z548⟩,⟨(R Z1410 u123 123),Z5233,(R Z1410 u123 123),(R Z1410 u123 123)⟩,⟨Z2133,Z6166,Z2133,Z2133⟩,⟨Z2979,(R (R (R Z6915 u10 10) u74 74) u123 123),Z2979,Z2979⟩⟩,⟨⟨(R Z723 u74 74),Z4882,(R Z7616 u123 123),(R Z723 u74 74)⟩,⟨(R u96 Z1559 96),Z5480,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2311,Z6364,Z2311,Z2311⟩,⟨Z3208,Z7096,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z160,Z3495,(R (R Z7222 u10 10) u74 74),Z160⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5000,(R (R Z7851 u119 119) u123 123),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1812 u115 115),Z5803,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2472 112),(R Z6640 u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z336,Z3710,Z7331,Z336⟩,⟨Z1299,Z5123,Z1299,Z1299⟩,⟨Z1992,Z6030,Z1992,Z1992⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6802 u119 119),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z613 u74 74),Z4232,Z7514,(R Z613 u74 74)⟩,⟨(R u96 Z1450 96),Z5262,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2179,(R (R Z6200 u10 10) u74 74),Z2179,Z2179⟩,⟨(R u51 Z3008 51),Z6984,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z766,Z4921,Z7700,Z766⟩,⟨(R u96 Z1602 96),Z5577,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2335,Z6408,Z2335,Z2335⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7132,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3561,(R (R Z7250 u10 10) u74 74),(R Z192 u67 67)⟩,⟨(R u85 Z1129 85),Z5019,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u116 Z1856 116),Z5849,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2508 113),(R Z6702 u123 123),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z380,Z3816,(R Z7375 u123 123),Z380⟩,⟨Z1340,Z5152,Z1340,Z1340⟩,⟨(R Z2028 u119 119),Z6074,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2783,(R Z6844 u119 119),Z2783,Z2783⟩⟩,⟨⟨(R Z640 u9 9),Z4763,Z7541,(R Z640 u9 9)⟩,⟨(R u85 Z1500 85),Z5291,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2224,Z6252,Z2224,Z2224⟩,⟨Z3121,(R (R Z7042 u10 10) u74 74),Z3121,Z3121⟩⟩,⟨⟨Z883,Z4937,(R Z7732 u123 123),Z883⟩,⟨(R u32 Z1640 32),Z5649,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2352 48),(R Z6442 u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3331,(R Z7156 u123 123),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3424,(R (R (R Z7186 u10 10) u74 74) u123 123),(R u1 Z38 1)⟩,⟨(R u51 Z954 51),Z4965,(R Z7778 u119 119),(R u51 Z954 51)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5705,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2404 48),Z6544,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z288,Z3641,(R (R (R Z7274 u10 10) u74 74) u119 119),Z288⟩,⟨(R u32 Z1212 32),Z5059,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1930,Z5923,Z1930,Z1930⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6746 u123 123),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z522,Z3866,(R Z7419 u119 119),Z522⟩,⟨Z1380,Z5196,Z1380,Z1380⟩,⟨(R (R Z2105 u9 9) u33 33),Z6132,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u113 Z2936 113),(R Z6899 u123 123),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z681,Z4843,(R Z7595 u123 123),Z681⟩,⟨(R u32 Z1531 32),Z5414,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2273 112),(R Z6334 u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3168,Z7069,Z3168,Z3168⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3452,(R (R Z7207 u10 10) u74 74),(R u1 Z99 1)⟩,⟨(R u116 Z1022 116),Z4985,(R (R Z7813 u119 119) u123 123),(R u116 Z1022 116)⟩,⟨Z1757,Z5749,Z1757,Z1757⟩,⟨(R u112 Z2437 112),Z6602,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z305,Z3675,Z7310,Z305⟩,⟨Z1254,Z5090,Z1254,Z1254⟩,⟨Z1967,Z5998,Z1967,Z1967⟩,⟨(R u113 Z2724 113),Z6768,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z557,Z3884,(R Z7485 u119 119),Z557⟩,⟨(R u32 Z1414 32),Z5242,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2138,(R (R Z6174 u10 10) u74 74),Z2138,Z2138⟩,⟨Z2990,(R Z6942 u119 119),Z2990,Z2990⟩⟩,⟨⟨Z737,Z4905,Z7626,Z737⟩,⟨(R u32 Z1573 32),Z5501,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2315,Z6376,Z2315,Z2315⟩,⟨Z3234,Z7102,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z180,Z3505,(R (R Z7226 u10 10) u74 74),Z180⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5006,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1818,Z5811,Z1818,Z1818⟩,⟨(R u112 Z2476 112),(R Z6648 u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3733,(R Z7349 u119 119),(R (R Z349 u67 67) u69 69)⟩,⟨(R Z1305 u81 81),Z5132,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z1998,Z6040,Z1998,Z1998⟩,⟨Z2769,Z6810,Z2769,Z2769⟩⟩,⟨⟨Z618,Z4620,Z7523,Z618⟩,⟨(R u96 Z1457 96),Z5266,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2186 u74 74),(R (R Z6214 u10 10) u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3018,(R Z6999 u123 123),Z3018,Z3018⟩⟩,⟨⟨Z773,Z4925,(R Z7708 u119 119),Z773⟩,⟨(R u96 Z1606 96),Z5592,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2340,Z6414,Z2340,Z2340⟩,⟨Z3317,Z7137,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3578,(R (R (R Z7255 u10 10) u74 74) u123 123),(R u1 Z205 1)⟩,⟨Z1147,Z5028,Z1147,Z1147⟩,⟨Z1871,Z5857,Z1871,Z1871⟩,⟨(R u113 Z2518 113),Z6707,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z403,Z3828,Z7391,Z403⟩,⟨Z1355,Z5161,Z1355,Z1355⟩,⟨(R u48 Z2044 48),(R Z6086 u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u51 Z2792 51),Z6853,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z647,Z4774,(R Z7548 u119 119),Z647⟩,⟨Z1504,Z5304,Z1504,Z1504⟩,⟨(R Z2236 u123 123),(R Z6286 u123 123),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7046 u10 10) u74 74),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4941,(R Z7739 u123 123),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1645 96),Z5666,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2362 48),Z6496,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3339,(R (R Z7168 u119 119) u123 123),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3433,(R (R Z7192 u10 10) u74 74),(R u1 Z45 1)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4969,(R Z7791 u119 119),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1725,Z5720,Z1725,Z1725⟩,⟨(R u48 Z2408 48),Z6558,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z292,Z3654,(R (R (R Z7283 u10 10) u74 74) u119 119),Z292⟩,⟨(R u32 Z1219 32),Z5063,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1946,Z5954,Z1946,Z1946⟩,⟨(R u116 Z2672 116),(R (R Z6750 u10 10) u74 74),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R Z533 u9 9),Z3870,(R Z7440 u119 119),(R Z533 u9 9)⟩,⟨Z1388,Z5211,Z1388,Z1388⟩,⟨Z2110,Z6150,Z2110,Z2110⟩,⟨Z2946,(R (R Z6904 u10 10) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z695,Z4861,Z7602,Z695⟩,⟨(R u32 Z1535 32),Z5439,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2280 112),(R Z6342 u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3180,Z7086,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3458,(R (R Z7212 u10 10) u74 74),(R u1 Z103 1)⟩,⟨(R u116 Z1030 116),Z4991,(R Z7825 u123 123),(R u116 Z1030 116)⟩,⟨Z1761,Z5788,Z1761,Z1761⟩,⟨(R u48 Z2461 48),(R Z6621 u123 123),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z314,Z3684,(R Z7318 u123 123),Z314⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5098,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z1972,Z6012,Z1972,Z1972⟩,⟨Z2748,(R Z6775 u119 119),Z2748,Z2748⟩⟩,⟨⟨(R Z563 u67 67),Z4068,Z7492,(R Z563 u67 67)⟩,⟨(R u32 Z1426 32),Z5252,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2159 u10 10),(R (R Z6180 u10 10) u74 74),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2994,(R Z6957 u123 123),Z2994,Z2994⟩⟩,⟨⟨Z741,Z4909,(R Z7630 u123 123),Z741⟩,⟨(R u32 Z1577 32),Z5520,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2327,(R Z6388 u119 119),Z2327,Z2327⟩,⟨(R (R Z3259 u119 119) u123 123),Z7106,(R (R Z3259 u119 119) u123 123),(R (R Z3259 u119 119) u123 123)⟩⟩⟩,⟨⟨⟨Z184,Z3530,(R (R Z7241 u10 10) u74 74),Z184⟩,⟨(R Z1116 u21 21),Z5011,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1845,Z5815,Z1845,Z1845⟩,⟨(R u112 Z2480 112),Z6680,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z356,Z3759,(R Z7358 u119 119),Z356⟩,⟨Z1311,Z5139,Z1311,Z1311⟩,⟨Z2014,Z6048,Z2014,Z2014⟩,⟨Z2775,Z6815,Z2775,Z2775⟩⟩,⟨⟨Z626,Z4734,(R Z7529 u123 123),Z626⟩,⟨Z1476,Z5272,Z1476,Z1476⟩,⟨Z2193,(R (R Z6222 u10 10) u74 74),Z2193,Z2193⟩,⟨(R Z3078 u52 52),(R Z7012 u119 119),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4929,(R Z7714 u119 119),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1627 32),Z5621,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2344,Z6422,Z2344,Z2344⟩,⟨Z3321,Z7142,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z249,Z3614,(R (R Z7260 u10 10) u74 74),Z249⟩,⟨(R Z1170 u21 21),Z5033,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5862,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6713,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨(R u65 Z446 65),Z3832,(R Z7395 u123 123),(R u65 Z446 65)⟩,⟨(R Z1359 u74 74),Z5178,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2050 48),(R Z6096 u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u51 Z2804 51),(R Z6861 u123 123),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z654,Z4780,(R Z7559 u123 123),Z654⟩,⟨Z1508,Z5309,Z1508,Z1508⟩,⟨(R Z2240 u123 123),Z6296,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3141,(R (R (R Z7051 u10 10) u74 74) u123 123),Z3141,Z3141⟩⟩,⟨⟨Z922,Z4945,(R Z7752 u123 123),Z922⟩,⟨(R u96 Z1649 96),Z5675,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),Z6514,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3375,(R Z7172 u123 123),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3388,(R (R Z7178 u10 10) u74 74),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z930 u81 81),Z4950,(R Z7768 u123 123),(R Z930 u81 81)⟩,⟨(R u96 Z1654 96),Z5687,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),Z6524,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z263,Z3619,(R (R Z7265 u10 10) u74 74),Z263⟩,⟨(R u85 Z1186 85),Z5044,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1918,Z5869,Z1918,Z1918⟩,⟨(R u113 Z2556 113),Z6734,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z455 u74 74),Z3859,Z7404,(R Z455 u74 74)⟩,⟨Z1372,Z5186,Z1372,Z1372⟩,⟨(R u112 Z2067 112),Z6106,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2866 u52 52),(R Z6881 u123 123),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z666 u69 69),Z4816,Z7581,(R Z666 u69 69)⟩,⟨Z1515,Z5368,Z1515,Z1515⟩,⟨(R u48 Z2249 48),Z6312,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3153,Z7058,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3441,(R (R (R Z7198 u10 10) u74 74) u119 119),(R u65 Z68 65)⟩,⟨Z1001,Z4974,(R Z7796 u123 123),Z1001⟩,⟨(R (R Z1737 u33 33) u50 50),Z5741,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2430 112),Z6570,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3663,(R (R (R Z7289 u10 10) u74 74) u119 119),(R Z297 u69 69)⟩,⟨(R u96 Z1236 96),Z5069,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1954,Z5970,Z1954,Z1954⟩,⟨(R u116 (R Z2677 u115 115) 116),(R (R Z6757 u10 10) u74 74),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z541,Z3875,(R Z7457 u119 119),Z541⟩,⟨Z1407,Z5227,Z1407,Z1407⟩,⟨Z2128,Z6160,Z2128,Z2128⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6912 u10 10) u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z718 u74 74),Z4870,(R Z7610 u123 123),(R Z718 u74 74)⟩,⟨(R u96 Z1556 96),Z5475,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2295,Z6359,Z2295,Z2295⟩,⟨Z3202,Z7092,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z154,Z3488,(R (R Z7218 u10 10) u74 74),Z154⟩,⟨(R u85 Z1072 85),Z4996,(R Z7848 u123 123),(R u85 Z1072 85)⟩,⟨(R u51 Z1782 51),Z5799,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2467 48),Z6628,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z323,Z3704,(R Z7328 u119 119),Z323⟩,⟨Z1292,Z5118,Z1292,Z1292⟩,⟨Z1987,(R Z6024 u123 123),Z1987,Z1987⟩,⟨(R (R Z2756 u50 50) u53 53),Z6797,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z591 u10 10),Z4148,Z7500,(R Z591 u10 10)⟩,⟨(R u96 Z1444 96),Z5259,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2168,(R (R Z6194 u10 10) u74 74),Z2168,Z2168⟩,⟨(R u51 Z3004 51),(R Z6967 u119 119),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z761,Z4915,(R Z7693 u119 119),Z761⟩,⟨(R u96 Z1599 96),Z5563,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2332,Z6398,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7126 u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3555,(R (R Z7247 u10 10) u74 74),(R Z189 u67 67)⟩,⟨(R u85 Z1126 85),Z5016,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u116 Z1852 116),Z5841,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2485 112),(R Z6692 u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z377,Z3764,(R Z7366 u119 119),Z377⟩,⟨(R Z1333 u10 10),Z5145,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2025,Z6064,Z2025,Z2025⟩,⟨Z2780,(R Z6837 u123 123),Z2780,Z2780⟩⟩,⟨⟨Z634,Z4751,(R Z7537 u123 123),Z634⟩,⟨(R u85 Z1497 85),Z5286,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2208,(R (R Z6232 u10 10) u74 74),Z2208,Z2208⟩,⟨Z3108,(R (R Z7038 u10 10) u74 74),Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4934,(R Z7727 u119 119),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1635 32),Z5634,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2349 48),(R Z6436 u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3326,Z7149,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3397,(R (R Z7183 u10 10) u74 74),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨(R Z934 u81 81),Z4957,(R Z7774 u123 123),(R Z934 u81 81)⟩,⟨(R u96 Z1658 96),Z5696,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2401,Z6532,Z2401,Z2401⟩⟩,⟨⟨Z285,Z3635,(R (R (R Z7270 u10 10) u74 74) u123 123),Z285⟩,⟨(R u32 Z1203 32),Z5055,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1923 u69 69),Z5874,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u51 (R u49 Z2587 49) 51),Z6743,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z519,Z3863,Z7415,Z519⟩,⟨Z1376,Z5193,Z1376,Z1376⟩,⟨(R u112 Z2076 112),Z6118,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2924 113),Z6888,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z671,Z4831,Z7590,Z671⟩,⟨(R u32 Z1522 32),Z5380,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2260 48),Z6322,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3157,Z7065,Z3157,Z3157⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3447,(R (R Z7204 u10 10) u74 74),(R u1 Z90 1)⟩,⟨Z1017,Z4979,Z7809,Z1017⟩,⟨Z1753,Z5745,Z1753,Z1753⟩,⟨(R u112 Z2434 112),(R Z6588 u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z302,Z3670,(R Z7303 u119 119),Z302⟩,⟨(R u96 Z1244 96),Z5077,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1958,Z5986,Z1958,Z1958⟩,⟨(R u113 Z2712 113),(R (R (R Z6762 u10 10) u74 74) u123 123),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z550,Z3879,(R Z7479 u119 119),Z550⟩,⟨(R Z1411 u123 123),Z5235,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2134,Z6168,Z2134,Z2134⟩,⟨Z2984,Z6919,Z2984,Z2984⟩⟩,⟨⟨Z724,Z4900,Z7617,Z724⟩,⟨(R u96 Z1560 96),Z5493,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2312,Z6366,Z2312,Z2312⟩,⟨Z3210,Z7097,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z161,Z3496,(R (R (R Z7223 u10 10) u74 74) u119 119),Z161⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5001,(R Z7852 u123 123),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5806,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2473 112),Z6642,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z346,Z3712,Z7343,Z346⟩,⟨(R Z1301 u81 81),Z5127,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z1993,(R (R Z6034 u10 10) u74 74),Z1993,Z1993⟩,⟨Z2763,(R Z6804 u123 123),Z2763,Z2763⟩⟩,⟨⟨(R Z614 u74 74),Z4236,Z7515,(R Z614 u74 74)⟩,⟨(R u96 Z1451 96),Z5263,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2183,(R (R Z6202 u10 10) u74 74),Z2183,Z2183⟩,⟨Z3009,(R Z6988 u119 119),Z3009,Z3009⟩⟩,⟨⟨Z767,Z4922,(R Z7701 u119 119),Z767⟩,⟨(R u96 Z1603 96),Z5583,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2336,Z6410,Z2336,Z2336⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7133 u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3564,(R (R Z7252 u10 10) u74 74),(R u1 Z195 1)⟩,⟨(R u85 Z1130 85),Z5020,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u116 Z1860 116),Z5852,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2509 113),(R Z6704 u123 123),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z386,Z3823,(R Z7381 u123 123),Z386⟩,⟨Z1342,Z5158,Z1342,Z1342⟩,⟨(R Z2029 u119 119),Z6076,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2784,(R Z6846 u123 123),Z2784,Z2784⟩⟩,⟨⟨(R Z643 u9 9),Z4769,(R Z7542 u119 119),(R Z643 u9 9)⟩,⟨(R u85 Z1501 85),Z5293,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2226,Z6258,Z2226,Z2226⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7043 u10 10) u74 74),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z904 u17 17),Z4938,Z7733,(R Z904 u17 17)⟩,⟨(R u32 Z1642 32),Z5652,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2359 48),(R Z6444 u123 123),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3333,(R Z7163 u119 119),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3425,(R (R Z7188 u10 10) u74 74),(R u1 Z39 1)⟩,⟨(R Z957 u17 17),Z4966,(R Z7780 u123 123),(R Z957 u17 17)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5706,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2405 48),Z6552,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z289,Z3642,(R (R Z7275 u10 10) u74 74),Z289⟩,⟨(R u32 Z1215 32),Z5060,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1931,(R Z5938 u119 119),Z1931,Z1931⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6747,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z529,Z3867,(R Z7421 u123 123),Z529⟩,⟨Z1381,Z5197,Z1381,Z1381⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6134,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2937 113),(R (R Z6901 u10 10) u74 74),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z692 u10 10),Z4848,Z7596,(R Z692 u10 10)⟩,⟨(R u32 Z1532 32),Z5417,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2274 112),(R Z6336 u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3175,Z7082,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3454,(R (R Z7208 u10 10) u74 74),(R u1 Z100 1)⟩,⟨(R u116 Z1024 116),Z4986,(R Z7815 u123 123),(R u116 Z1024 116)⟩,⟨Z1758,Z5752,Z1758,Z1758⟩,⟨(R u48 Z2456 48),(R Z6614 u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z308,Z3677,Z7311,Z308⟩,⟨Z1255,Z5091,Z1255,Z1255⟩,⟨Z1968,Z6002,Z1968,Z1968⟩,⟨(R u113 (R u85 Z2725 85) 113),Z6769,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨(R Z559 u67 67),Z3886,(R Z7486 u123 123),(R Z559 u67 67)⟩,⟨(R u32 Z1419 32),Z5247,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2141,(R (R Z6176 u10 10) u74 74),Z2141,Z2141⟩,⟨Z2991,(R Z6944 u123 123),Z2991,Z2991⟩⟩,⟨⟨Z738,Z4906,(R Z7627 u119 119),Z738⟩,⟨(R u32 Z1574 32),Z5505,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2316,Z6382,Z2316,Z2316⟩,⟨Z3235,(R Z7103 u119 119),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z181,Z3510,(R (R Z7238 u10 10) u74 74),Z181⟩,⟨Z1095,Z5007,Z1095,Z1095⟩,⟨Z1822,Z5812,Z1822,Z1822⟩,⟨(R u112 Z2477 112),Z6650,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3735,Z7350,(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1306 u81 81),Z5133,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2002,Z6042,Z2002,Z2002⟩,⟨Z2770,Z6811,Z2770,Z2770⟩⟩,⟨⟨Z620,Z4628,Z7526,Z620⟩,⟨(R u96 Z1458 96),Z5267,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2187 u74 74),(R (R Z6216 u10 10) u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3052,Z7001,Z3052,Z3052⟩⟩,⟨⟨Z774,Z4926,Z7709,Z774⟩,⟨(R u96 Z1607 96),Z5597,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2341,Z6415,Z2341,Z2341⟩,⟨Z3318,Z7138,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3579,(R (R Z7256 u10 10) u74 74),(R u1 Z207 1)⟩,⟨Z1148,Z5029,Z1148,Z1148⟩,⟨Z1873,Z5858,Z1873,Z1873⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z6708,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨Z404,Z3829,(R Z7392 u119 119),Z404⟩,⟨(R Z1356 u74 74),Z5164,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u48 Z2045 48),(R Z6088 u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u51 Z2794 51),(R Z6854 u123 123),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z648,Z4775,(R Z7550 u123 123),Z648⟩,⟨Z1505,Z5305,Z1505,Z1505⟩,⟨Z2237,(R Z6288 u123 123),Z2237,Z2237⟩,⟨Z3132,(R (R Z7048 u10 10) u74 74),Z3132,Z3132⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4942,(R Z7744 u119 119),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1646 96),Z5671,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2363 48),Z6498,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3341,(R Z7169 u119 119),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3434,(R (R Z7193 u10 10) u74 74),(R u65 Z62 65)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4970,(R (R Z7792 u119 119) u123 123),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5724,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2409 48),Z6560,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z293,Z3656,(R (R Z7284 u10 10) u74 74),Z293⟩,⟨(R u32 Z1221 32),Z5064,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1948,Z5956,Z1948,Z1948⟩,⟨(R u116 Z2673 116),(R (R Z6751 u10 10) u74 74),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R Z534 u9 9),Z3871,(R Z7442 u123 123),(R Z534 u9 9)⟩,⟨Z1394,Z5213,Z1394,Z1394⟩,⟨Z2113,Z6152,Z2113,Z2113⟩,⟨Z2958,(R (R Z6906 u10 10) u74 74),Z2958,Z2958⟩⟩,⟨⟨(R Z697 u10 10),Z4862,(R Z7603 u123 123),(R Z697 u10 10)⟩,⟨(R u96 Z1546 96),Z5442,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2281 112),(R Z6344 u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3181,Z7087,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z141,Z3460,(R (R (R Z7213 u10 10) u74 74) u123 123),Z141⟩,⟨(R u116 Z1031 116),Z4992,(R (R Z7828 u119 119) u123 123),(R u116 Z1031 116)⟩,⟨Z1762,Z5792,Z1762,Z1762⟩,⟨(R u48 Z2462 48),(R Z6622 u123 123),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z315,Z3697,Z7321,Z315⟩,⟨Z1281,Z5100,Z1281,Z1281⟩,⟨Z1974,(R Z6014 u119 119),Z1974,Z1974⟩,⟨Z2749,(R Z6777 u123 123),Z2749,Z2749⟩⟩,⟨⟨(R Z564 u67 67),Z4076,Z7494,(R Z564 u67 67)⟩,⟨(R u32 Z1430 32),Z5253,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2161 u10 10),(R (R Z6182 u10 10) u74 74),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z2995,Z6960,Z2995,Z2995⟩⟩,⟨⟨Z742,Z4910,Z7631,Z742⟩,⟨(R u32 Z1578 32),Z5538,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2328,Z6390,Z2328,Z2328⟩,⟨(R Z3260 u123 123),Z7118,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨Z185,Z3531,(R (R Z7243 u10 10) u74 74),Z185⟩,⟨(R Z1119 u21 21),Z5012,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1846,Z5816,Z1846,Z1846⟩,⟨(R u112 Z2481 112),(R Z6684 u123 123),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z359,Z3760,Z7359,Z359⟩,⟨Z1312,Z5140,Z1312,Z1312⟩,⟨Z2016,Z6050,Z2016,Z2016⟩,⟨Z2776,(R Z6816 u123 123),Z2776,Z2776⟩⟩,⟨⟨Z627,Z4739,Z7531,Z627⟩,⟨Z1478,Z5278,Z1478,Z1478⟩,⟨Z2202,(R (R Z6224 u10 10) u74 74),Z2202,Z2202⟩,⟨(R u116 Z3092 116),(R Z7014 u123 123),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4930,(R Z7716 u123 123),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1628 32),Z5623,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2345,Z6424,Z2345,Z2345⟩,⟨Z3322,(R Z7143 u123 123),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z250,Z3615,(R (R (R Z7261 u10 10) u74 74) u119 119),Z250⟩,⟨(R u85 Z1175 85),Z5034,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5864,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R (R Z6714 u10 10) u74 74),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3842,Z7396,(R u65 Z447 65)⟩,⟨Z1360,Z5182,Z1360,Z1360⟩,⟨(R u112 Z2058 112),Z6098,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u51 Z2805 51),(R Z6874 u119 119),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z656,Z4781,(R (R Z7562 u119 119) u123 123),Z656⟩,⟨(R u85 Z1509 85),Z5312,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R Z2241 u123 123),Z6298,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3147,(R (R Z7052 u10 10) u74 74),Z3147,Z3147⟩⟩,⟨⟨Z923,Z4946,(R (R Z7764 u119 119) u123 123),Z923⟩,⟨(R u96 Z1650 96),Z5677,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2377 112),Z6516,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3378,(R (R Z7173 u10 10) u74 74),Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38741 ok38741)
