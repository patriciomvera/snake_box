import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s26711 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134996726496591896) (lf 57349) (lf 57349)) (node (lf 6789194545579406164104) (lf 9372026963314640552008) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100949364644900102929465358) (lf 7305604285601620901902) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 68727329169461)) (node (node (lf 81000834017453136196747268) (lf 1135002774548742190) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1378131176279400466) (lf 1098968479837356068) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 1761367) (lf 9076545766473557393434) (lf 1761367) (lf 1761367)) (lf 115457138711701987074490430)) (node (node (lf 14295474329) (lf 6420151563962208682000) (lf 14295474329) (lf 14295474329)) (node (lf 8389107765) (lf 6051171642093026263048) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 1071947978161602598) (lf 6241820701) (lf 6241820701)) (lf 3211559)) (node (node (lf 86441664369572614550798350) (lf 6862999529118679597084) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630279) (lf 6124958620587021942796) (lf 1630279) (lf 1630279)) (node (lf 1892519) (lf 9002956972751445442630) (lf 1892519) (lf 1892519)) (lf 3490145))) (node (node (node (lf 4765048839) (lf 756694358199435294) (lf 4765048839) (lf 4765048839)) (node (lf 103915460010125) (lf 725164211797442572) (lf 103915460010125) (lf 103915460010125)) (node (lf 8191291231262545068174) (lf 7453232281387094294542) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1684415537923154006)) (node (node (lf 1171471) (lf 927841589735833654) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 108856349114401) (lf 1499191) (lf 1499191)) (node (lf 14967038151) (lf 9002902905366661087258) (lf 14967038151) (lf 14967038151)) (lf 3162371)) (node (node (lf 1261056277933719577) (lf 7379454313390888255504) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 4228341815) (lf 8781343808202534502408) (lf 4228341815) (lf 4228341815)) (node (lf 6376087583) (lf 9076707902657212792870) (lf 6376087583) (lf 6376087583)) (lf 3277107)) (node (node (lf 1319069) (lf 7527046288075924013086) (lf 1319069) (lf 1319069)) (node (lf 14564270279) (lf 9002704739286475030540) (lf 14564270279) (lf 14564270279)) (lf 136354878521512) (lf 3277175))) (node (node (node (lf 92369178460297) (lf 774711505823563816) (lf 92369178460297) (lf 92369178460297)) (node (lf 105015105872015) (lf 78073983025166) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948559) (lf 1098956382189010958) (lf 16174948559) (lf 16174948559)) (lf 16712130805)) (node (node (lf 96217938911371) (lf 963880282359513160) (lf 96217938911371) (lf 96217938911371)) (node (lf 3825639449) (lf 115459526115378) (lf 3825639449) (lf 3825639449)) (node (lf 14564384921) (lf 8781397866791225835556) (lf 14564384921) (lf 14564384921)) (lf 3383707)) (node (node (lf 50031738707987) (lf 6420169582758764707864) (lf 50031738707987) (lf 50031738707987)) (node (lf 17114325167) (lf 8781397851398063046664) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 1098987168514752554) (lf 17114587295) (lf 17114587295)) (lf 3162439)) (node (node (lf 810742502202319010) (lf 8855337967672552390696) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 50033081278475) (lf 9002758782482003574796) (lf 50033081278475) (lf 50033081278475)) (lf 1648379043718479918) (lf 3408255))) (node (node (node (lf 9597722763) (lf 810742501865848876) (lf 9597722763) (lf 9597722763)) (node (lf 7583703081) (lf 909811792090505242) (lf 7583703081) (lf 7583703081)) (node (lf 120410953392339) (lf 6125057707475405668378) (lf 120410953392339) (lf 120410953392339)) (lf 16309248187)) (node (node (lf 79724190736521) (lf 1080981569252753494) (lf 79724190736521) (lf 79724190736521)) (node (lf 1531963) (lf 1099009161767583854) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 7748524313849688014884) (lf 121510733373595) (lf 121510733373595)) (lf 3424537)) (node (node (lf 981886983952629915) (lf 9297870665461944008728) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548473) (lf 7453376393276635529224) (lf 1548473) (lf 1548473)) (node (lf 1810641) (lf 1107994367903711282) (lf 1810641) (lf 1810641)) (lf 3227987)) (node (node (lf 31338833174565) (lf 9371873825534146887724) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679563) (lf 7748524300655548481548) (lf 1679563) (lf 1679563)) (lf 16175194321) (lf 927831143100301328)))) (node (node (node (node (lf 155659) (lf 783715955829489692) (lf 155659) (lf 155659)) (node (lf 1342097980676988938) (lf 9372081028500401651824) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 131405666967751) (lf 6125057700878335901710) (lf 131405666967751) (lf 131405666967751)) (lf 136905641074869)) (node (node (lf 112709673787531) (lf 900818892459933748) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339638579237) (lf 91270269976614) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104422856315822162) (lf 1071941381091835930) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 17114718399)) (node (node (lf 14228357272) (lf 5829873768000938803216) (lf 14228357272) (lf 14228357272)) (node (lf 12685107381) (lf 7305550239107557474312) (lf 12685107381) (lf 12685107381)) (node (lf 14832853205) (lf 909818389160411174) (lf 14832853205) (lf 14832853205)) (lf 3326247)) (node (node (lf 14966579355) (lf 9371765730346996776988) (lf 14966579355) (lf 14966579355)) (node (lf 1468216364308684806) (lf 7453124193896525578252) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 16577781959) (lf 9076897071433748742214) (lf 16577781959) (lf 16577781959)) (lf 3244399))) (node (node (node (lf 40134925950981) (lf 819744752982736926) (lf 40134925950981) (lf 40134925950981)) (node (lf 846773498580074636) (lf 88520081686540) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8781650092016033906830) (lf 9076545759876487626766) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140204444672183)) (node (node (lf 43433863553039) (lf 1135007172595253302) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639143) (lf 141300800765994) (lf 12416639143) (lf 12416639143)) (node (lf 5973401685) (lf 9076707896060143026202) (lf 5973401685) (lf 5973401685)) (lf 3252619)) (node (node (lf 1777817) (lf 6420241635954756255760) (lf 1777817) (lf 1777817)) (node (lf 4228309023) (lf 738665108498317320) (lf 4228309023) (lf 4228309023)) (node (lf 8523604047) (lf 9003083055948826001446) (lf 8523604047) (lf 8523604047)) (lf 3359035)) (node (node (lf 1368227) (lf 6863008537417445982238) (lf 1368227) (lf 1368227)) (node (lf 114912455614601) (lf 738667308058443788) (lf 114912455614601) (lf 114912455614601)) (lf 16174915757) (lf 3449251))) (node (node (node (lf 900812294652559497) (lf 837761900606865448) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1071961176731410598) (lf 945833992576573454) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027432081) (lf 8781541969884674048014) (lf 14027432081) (lf 14027432081)) (lf 16712114393)) (node (node (lf 927837190414786698) (lf 1135019267223158860) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8120639513) (lf 909835981346619425) (lf 8120639513) (lf 8120639513)) (node (lf 16711885001) (lf 891802890870800420) (lf 16711885001) (lf 16711885001)) (lf 3326217)) (node (node (lf 87421711769739) (lf 7600761203478323494936) (lf 87421711769739) (lf 87421711769739)) (node (lf 516145) (lf 891787497708011528) (lf 516145) (lf 516145)) (node (lf 778321) (lf 1098989367538040874) (lf 778321) (lf 778321)) (lf 3293511)) (node (node (lf 1368103) (lf 9298086847040151207976) (lf 1368103) (lf 1368103)) (node (lf 1486237360290619402) (lf 909804095509184524) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 140203907735727) (lf 3539327))) (node (node (node (lf 13624270987) (lf 1080958479508570156) (lf 13624270987) (lf 13624270987)) (node (lf 11879702673) (lf 1071945232335880218) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 7453223280784909303834) (lf 1744981) (lf 1744981)) (lf 138554707230906)) (node (node (lf 114910844559503) (lf 1080983768276009050) (lf 114910844559503) (lf 114910844559503)) (node (lf 11584834534455804051498) (lf 5239505895649074839560) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14698569931) (lf 7748542328248197529636) (lf 14698569931) (lf 14698569931)) (lf 3293467)) (node (node (lf 10478164998020239958042) (lf 9371765728147973521432) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1515697) (lf 9076689871766028861448) (lf 1515697) (lf 1515697)) (node (lf 1777825) (lf 1107996566926999602) (lf 1777825) (lf 1777825)) (lf 3424597)) (node (node (lf 10920724719606218129416) (lf 9371765743541136310324) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1712333) (lf 7748542315054057996300) (lf 1712333) (lf 1712333)) (lf 16577896691) (lf 1134996725959720976)))) (node (node (node (node (lf 872488965) (lf 927831143905607708) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 747686057956655112) (lf 26941055131685) (lf 26941055131685)) (node (lf 113813078204559) (lf 7453223274187839537166) (lf 113813078204559) (lf 113813078204559)) (lf 1117027414004367540)) (node (node (lf 112710479126669) (lf 981883685752750132) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987412517) (lf 909818389160312865) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564384979) (lf 909811792090644506) (lf 14564384979) (lf 14564384979)) (lf 1056895)) (node (node (lf 14429708441) (lf 6198817656675055681552) (lf 14429708441) (lf 14429708441)) (node (lf 12685058221) (lf 9076437670186895654920) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 1107976775717503014) (lf 16980353237) (lf 16980353237)) (lf 3244331)) (node (node (lf 14966841503) (lf 9150566931048665137180) (lf 14966841503) (lf 14966841503)) (node (lf 1035945575865450695) (lf 9076437672385918910476) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16711999657) (lf 9003083075740035301450) (lf 16711999657) (lf 16711999657)) (lf 3375473))) (node (node (node (lf 79791760533807327459983364) (lf 927831144039825438) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 61026049810471) (lf 1157536164304470028) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965263) (lf 945833992576647182) (lf 7583965263) (lf 7583965263)) (lf 135805189939383)) (node (node (lf 81605370651179753903570950) (lf 927843788759089210) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16577388711) (lf 141303216980010) (lf 16577388711) (lf 16577388711)) (node (lf 5973385289) (lf 9003083049351756234778) (lf 5973385289) (lf 5973385289)) (lf 3318163)) (node (node (lf 1269787) (lf 7379481334988652527632) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 7748371176069194350600) (lf 12819325111) (lf 12819325111)) (node (lf 14967070927) (lf 111055640870954) (lf 14967070927) (lf 14967070927)) (lf 3350935)) (node (node (lf 3020234789) (lf 9372026940224896368670) (lf 3020234789) (lf 3020234789)) (node (lf 14027399305) (lf 8781388846397831544844) (lf 14027399305) (lf 14027399305)) (lf 16107798700) (lf 3375485))) (node (node (node (lf 2885787659) (lf 954855490918711336) (lf 2885787659) (lf 2885787659)) (node (lf 1450033) (lf 1098956383061966862) (lf 1450033) (lf 1450033)) (node (lf 8855378520966094717072) (lf 9002920913168100835342) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 9445854497302812229816)) (node (node (lf 9346855575561) (lf 1080977171206242382) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622839) (lf 1098987171535028294) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 1098968476816850980) (lf 1794139) (lf 1794139)) (lf 3162383)) (node (node (lf 120407060603019) (lf 6198817661073102192664) (lf 120407060603019) (lf 120407060603019)) (node (lf 466977) (lf 1098953083654062088) (lf 466977) (lf 466977)) (node (lf 663585) (lf 1108000964973576234) (lf 663585) (lf 663585)) (lf 3195211)) (node (node (lf 1324087979945549830) (lf 9372026945722454507560) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 119860459298954) (lf 1107962482066276364) (lf 119860459298954) (lf 119860459298954)) (lf 1144046262788145326) (lf 756694357259911184))) (node (node (node (lf 24740152582149) (lf 819750800632234030) (lf 24740152582149) (lf 24740152582149)) (node (lf 16174686381) (lf 90162772344865) (lf 16174686381) (lf 16174686381)) (node (lf 16443416787) (lf 9076536759274302636058) (lf 16443416787) (lf 16443416787)) (lf 1711438235534327868)) (node (node (lf 7674566190327676371080) (lf 1135039058432458864) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819325083) (lf 630578717441228808) (lf 12819325083) (lf 12819325083)) (node (lf 8191345281055680184474) (lf 8781596025174830497828) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3490077)) (node (node (lf 12684861595) (lf 9297870667660967264284) (lf 12684861595) (lf 12684861595)) (node (lf 2105521) (lf 9076707886164538376200) (lf 2105521) (lf 2105521)) (node (lf 1990887) (lf 1099009158747635762) (lf 1990887) (lf 1990887)) (lf 3391835)) (node (node (lf 12416524455) (lf 9371846809433940754486) (lf 12416524455) (lf 12416524455)) (node (lf 1679501) (lf 9002956940865608237068) (lf 1679501) (lf 1679501)) (lf 16577880275) (lf 756694357796782104)))) (node (node (node (node (lf 2617319431) (lf 1080953531236483100) (lf 2617319431) (lf 2617319431)) (node (lf 11068316686594672508940) (lf 88519813251080) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 131406606491847) (lf 9076536752677232869390) (lf 131406606491847) (lf 131406606491847)) (lf 69827109511255)) (node (node (lf 918820095555379338) (lf 1144013272338382900) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12685058213) (lf 1098969579348983846) (lf 12685058213) (lf 12685058213)) (node (lf 14967038163) (lf 1107970178647736346) (lf 14967038163) (lf 14967038163)) (lf 2105599)) (node (node (lf 14362591384) (lf 7895918111459421437968) (lf 14362591384) (lf 14362591384)) (node (lf 16980091053) (lf 693629112761401352) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 9002902911963730853926) (lf 16980353181) (lf 16980353181)) (lf 3375405)) (node (node (lf 270365) (lf 7822176178857304195102) (lf 270365) (lf 270365)) (node (lf 126458200178887) (lf 693631311784656908) (lf 126458200178887) (lf 126458200178887)) (node (lf 16711753897) (lf 9076870056433054236754) (lf 16711753897) (lf 16711753897)) (lf 3482023))) (node (node (node (lf 92919001391241) (lf 1080953531370700830) (lf 92919001391241) (lf 92919001391241)) (node (lf 91277957943850287122169870) (lf 693632416597884942) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436416017) (lf 891790796242960398) (lf 5436416017) (lf 5436416017)) (lf 9372058511608756486326)) (node (node (lf 96216999387275) (lf 1080966176089964602) (lf 96216999387275) (lf 96216999387275)) (node (lf 3825655849) (lf 135247849406497) (lf 3825655849) (lf 3825655849)) (node (lf 8120901657) (lf 747687701452734500) (lf 8120901657) (lf 8120901657)) (lf 3449251)) (node (node (lf 32437673615379) (lf 7527172381168909221904) (lf 32437673615379) (lf 32437673615379)) (node (lf 12819292335) (lf 747672308289945608) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 135247849472042) (lf 17114587351) (lf 17114587351)) (lf 3473729)) (node (node (lf 3557138469) (lf 8855256902879259574312) (lf 3557138469) (lf 3557138469)) (node (lf 14027399305) (lf 7305658327697637818380) (lf 14027399305) (lf 14027399305)) (lf 69826572574799) (lf 3473789))) (node (node (node (lf 5033287691) (lf 1116985077504344104) (lf 5033287691) (lf 5033287691)) (node (lf 3288703017) (lf 84665214181402) (lf 3288703017) (lf 3288703017)) (node (lf 12470404365078758055954) (lf 9076743918260092289038) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 16980533467)) (node (node (lf 44531361898505) (lf 981901277938794580) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416524441) (lf 1157555959674814538) (lf 12416524441) (lf 12416524441)) (node (lf 12765570287955625000986) (lf 945846087204618276) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3293455)) (node (node (lf 120409073901723) (lf 6862900447727854010392) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564857) (lf 945830694041829384) (lf 1564857) (lf 1564857)) (node (lf 1827025) (lf 909835981346619442) (lf 1827025) (lf 1827025)) (lf 3342667)) (node (node (lf 1035927981128999074) (lf 8855220876281263800364) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 14027432139) (lf 1071933684510507020) (lf 14027432139) (lf 14027432139)) (lf 13577380161132323012656) (lf 819744752043212816))) (node (node (node (lf 42334217805837) (lf 963865988708352046) (lf 42334217805837) (lf 42334217805837)) (node (lf 32439284441139) (lf 891802890870751265) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443482325) (lf 7453232287984164061210) (lf 16443482325) (lf 16443482325)) (lf 2089087)) (node (node (lf 3422773267) (lf 1144052854756982908) (lf 3422773267) (lf 3422773267)) (node (lf 4094124077) (lf 7748263089678137262088) (lf 4094124077) (lf 4094124077)) (node (lf 8389369947) (lf 91262820892710) (lf 8389369947) (lf 8389369947)) (lf 3473695)) (node (node (lf 8117414157133615939724) (lf 9297915703657241051164) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14228750536) (lf 9003083039456151584776) (lf 14228750536) (lf 14228750536)) (node (lf 958501) (lf 8781560015069509140550) (lf 958501) (lf 958501)) (lf 3375457)) (node (node (lf 101716168319113) (lf 9372080996614564446262) (lf 101716168319113) (lf 101716168319113)) (node (lf 43435743043599) (lf 6051225688587089690638) (lf 43435743043599) (lf 43435743043599)) (lf 68727597867093) (lf 819744752580083736))))) (node (node (node (node (node (lf 90117) (lf 734173611149213724) (lf 90117) (lf 90117)) (node (lf 32438747504683) (lf 9372026969911710318676) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912858300615) (lf 7748326143371455447054) (lf 114912858300615) (lf 114912858300615)) (lf 7852433461)) (node (node (lf 81000834017453136398098436) (lf 1144009973803499566) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1378133375302656018) (lf 1107975676205760545) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 48934106587207) (lf 84665751126042) (lf 48934106587207) (lf 48934106587207)) (lf 17114783983)) (node (node (lf 14295670937) (lf 6862873421732043227152) (lf 14295670937) (lf 14295670937)) (node (lf 4094009373) (lf 6124958618387998687240) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 1098969576328478758) (lf 8389369933) (lf 8389369933)) (lf 3227943)) (node (node (lf 10551960982613844549646) (lf 7896017197248293535772) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 47834058006599) (lf 639588115719241740) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577847527) (lf 9076743949046417866822) (lf 16577847527) (lf 16577847527)) (lf 3514795))) (node (node (node (lf 1122313) (lf 774708756708950046) (lf 1122313) (lf 1122313)) (node (lf 12684992677) (lf 76968632786956) (lf 12684992677) (lf 12684992677)) (node (lf 8781587041621250719886) (lf 7748380186566983991310) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1684412239320891446)) (node (node (lf 17043571204103) (lf 963870386754863158) (lf 17043571204103) (lf 17043571204103)) (node (lf 31339772796967) (lf 141300532297770) (lf 31339772796967) (lf 31339772796967)) (node (lf 16577716439) (lf 9076689881661633511450) (lf 16577716439) (lf 16577716439)) (lf 3195139)) (node (node (lf 10330573028833030774792) (lf 7600815242275805528080) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228341791) (lf 9002704737087451774984) (lf 4228341791) (lf 4228341791)) (node (lf 6376054863) (lf 8781596026274342125606) (lf 6376054863) (lf 6376054863)) (lf 3309875)) (node (node (lf 1319065) (lf 7600833264370896437278) (lf 1319065) (lf 1319065)) (node (lf 1646791) (lf 9076491715581447454732) (lf 1646791) (lf 1646791)) (lf 136355549610152) (lf 3309943))) (node (node (node (lf 109961364504713) (lf 783718705078321192) (lf 109961364504713) (lf 109961364504713)) (node (lf 131404458746023) (lf 891801246435426318) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027448465) (lf 1107963581577969678) (lf 14027448465) (lf 14027448465)) (lf 136905775554777)) (node (node (lf 113811198697611) (lf 1135017068199903304) (lf 113811198697611) (lf 113811198697611)) (node (lf 8120639541) (lf 141303216980018) (lf 8120639541) (lf 8120639541)) (node (lf 14564368585) (lf 9002758795676143108132) (lf 14564368585) (lf 14564368585)) (lf 3178761)) (node (node (lf 85232590831888008332066826) (lf 6862891440528599253016) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17114325151) (lf 9002758780282980319240) (lf 17114325151) (lf 17114325151)) (node (lf 9371950412022486253726) (lf 1107994367903711274) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3211591)) (node (node (lf 94569275629730) (lf 9298059825442386935848) (lf 94569275629730) (lf 94569275629730)) (node (lf 12175256455500821782538) (lf 9076545758776975998988) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 13503584177088541343790) (lf 3441023))) (node (node (node (lf 10403029131) (lf 918828892922937388) (lf 10403029131) (lf 10403029131)) (node (lf 7583703057) (lf 909815645750247450) (lf 7583703057) (lf 7583703057)) (node (lf 133055269994707) (lf 738675004102967322) (lf 133055269994707) (lf 133055269994707)) (lf 139654890143962)) (node (node (lf 114908697059469) (lf 1117010366271782998) (lf 114908697059469) (lf 114908697059469)) (node (lf 33539064487979) (lf 1157560360137310318) (lf 33539064487979) (lf 33539064487979)) (node (lf 14967070931) (lf 8781541981979301953572) (lf 14967070931) (lf 14967070931)) (lf 3490073)) (node (node (lf 981886983818403978) (lf 9371657641756916432920) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1548465) (lf 7748524298456525225992) (lf 1548465) (lf 1548465)) (node (lf 2105565) (lf 945866977925742642) (lf 2105565) (lf 2105565)) (lf 3277139)) (node (node (lf 22542605918217) (lf 7896134300734210031662) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980237) (lf 8781541968785162420236) (lf 13758980237) (lf 13758980237)) (lf 16175194289) (lf 981874338628845584)))) (node (node (node (node (lf 1161938600137375748) (lf 837759151358033948) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1342104577746755594) (lf 1157502079175065608) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 131405666967695) (lf 738668407033200654) (lf 131405666967695) (lf 131405666967695)) (lf 139104664330421)) (node (node (lf 95118293049483) (lf 918833290969448500) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864371) (lf 141298384584742) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104422856315822150) (lf 1098962979258712090) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 17114587327)) (node (node (lf 14228553880) (lf 6198808649475800924176) (lf 14228553880) (lf 14228553880)) (node (lf 12685107373) (lf 7453124191697502322696) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 945847186716246054) (lf 14832853197) (lf 14832853197)) (lf 3424553)) (node (node (lf 122606218076303) (lf 9150422815860589019164) (lf 122606218076303) (lf 122606218076303)) (node (lf 1468220762355195910) (lf 7748272099076415275020) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16577781927) (lf 8781596046065551425610) (lf 16577781927) (lf 16577781927)) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 837759151492251678) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433647) (lf 891801246301208588) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 78068681359374) (lf 1712209) (lf 1712209)) (lf 136905775308983)) (node (node (lf 25840603750407) (lf 1144014371850010678) (lf 25840603750407) (lf 25840603750407)) (node (lf 16577405111) (lf 115454224187425) (lf 16577405111) (lf 16577405111)) (node (lf 5973401673) (lf 8781596019677272358938) (lf 5973401673) (lf 5973401673)) (lf 3260675)) (node (node (lf 14563877001) (lf 7379472327789397770256) (lf 14563877001) (lf 14563877001)) (node (lf 4228243487) (lf 738665109035188232) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 9076870032243798425638) (lf 6375989279) (lf 6375989279)) (lf 3391803)) (node (node (lf 1351717) (lf 9150422816960100646942) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 7305649320498383061004) (lf 14564270279) (lf 14564270279)) (lf 16980222125) (lf 3506553))) (node (node (node (lf 1138699) (lf 900812295390167080) (lf 1138699) (lf 1138699)) (node (lf 1071953480082833550) (lf 945833995731091470) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16174948553) (lf 9002902898769591320590) (lf 16174948553) (lf 16174948553)) (lf 16712114361)) (node (node (lf 927837191354318991) (lf 1144026466477916236) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639157) (lf 1157536168196784198) (lf 12416639157) (lf 12416639157)) (node (lf 14564270233) (lf 909817289648717860) (lf 14564270233) (lf 14564270233)) (lf 3178765)) (node (node (lf 102815008792731) (lf 7895909108658213191704) (lf 102815008792731) (lf 102815008792731)) (node (lf 516129) (lf 909801896485928968) (lf 516129) (lf 516129)) (node (lf 778273) (lf 1107996566926999594) (lf 778273) (lf 778273)) (lf 3342663)) (node (node (lf 30239724216359) (lf 8855392010868080934952) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416455883) (lf 945832893065019404) (lf 120410416455883) (lf 120410416455883)) (lf 1144046262788341966) (lf 734170311808974864))) (node (node (node (lf 13624369291) (lf 1116987276527599660) (lf 13624369291) (lf 13624369291)) (node (lf 16174686383) (lf 1098966830100152346) (lf 16174686383) (lf 16174686383)) (node (lf 1531287651155116117) (lf 7748371185964799000602) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 139654218858682)) (node (node (lf 97316510998665) (lf 1135026963804553306) (lf 97316510998665) (lf 97316510998665)) (node (lf 11584834534455804051482) (lf 5682227753418909384712) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 120410684874907) (lf 8781559996377811468324) (lf 120410684874907) (lf 120410684874907)) (lf 3375389)) (node (node (lf 85837127663781805736280076) (lf 9372026936926361485336) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515681) (lf 7748542312855034740744) (lf 1515681) (lf 1515681)) (node (lf 2105553) (lf 1071972167417741362) (lf 2105553) (lf 2105553)) (lf 3359063)) (node (node (lf 92919941079177) (lf 8043618184630142189620) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027432077) (lf 9002920912068589207564) (lf 14027432077) (lf 14027432077)) (lf 2007283) (lf 1144003925214478352)))) (node (node (node (node (lf 2483101701) (lf 954852741669879836) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 1157516372826439688) (lf 26941055131661) (lf 26941055131661)) (node (lf 131406606491851) (lf 7748371179367729233934) (lf 131406606491851) (lf 131406606491851)) (lf 1135041812513849524)) (node (node (lf 112711552868493) (lf 1080962877555081268) (lf 112711552868493) (lf 112711552868493)) (node (lf 11363716799950966136868) (lf 1157536166049300518) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804250415303) (lf 945840589646479386) (lf 135804250415303) (lf 135804250415303)) (lf 1056893)) (node (node (lf 14429905049) (lf 6346391609265000529936) (lf 14429905049) (lf 14429905049)) (node (lf 12685058205) (lf 6051225685288554807304) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 7453376409769309945894) (lf 14832803997) (lf 14832803997)) (lf 3260715)) (node (node (lf 8191210140627843104910) (lf 9372026939125384740892) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117661570236615) (lf 6051225687487578062860) (lf 117661570236615) (lf 117661570236615)) (node (lf 16712081609) (lf 9076870052035007725642) (lf 16712081609) (lf 16712081609)) (lf 3408241))) (node (node (node (lf 79791760605864921497911300) (lf 954852741804097566) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61026049810447) (lf 945844441829752844) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436465169) (lf 1071934784022069262) (lf 5436465169) (lf 5436465169)) (lf 9372063017957968363734)) (node (node (lf 81605370723237347941498886) (lf 954865386523361338) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1107989974287311014) (lf 134148203560993) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8120901717) (lf 9076870025646728658970) (lf 8120901717) (lf 8120901717)) (lf 3326211)) (node (node (lf 32437673631771) (lf 7600842263873569800208) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325103) (lf 8781388844198808289288) (lf 12819325103) (lf 12819325103)) (node (lf 17114587355) (lf 115454224252970) (lf 17114587355) (lf 17114587355)) (lf 3375425)) (node (node (lf 29139809902597) (lf 7379481348182792060968) (lf 29139809902597) (lf 29139809902597)) (node (lf 1777865) (lf 9076536751577721241612) (lf 1777865) (lf 1777865)) (lf 16913105068) (lf 3391869))) (node (node (node (lf 5033271307) (lf 963862690173468712) (lf 5033271307) (lf 5033271307)) (node (lf 3288719405) (lf 738675003700289562) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 9076707889463073259534) (lf 1728595) (lf 1728595)) (lf 17114833139)) (node (node (lf 26939175854093) (lf 1135020366734786638) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416622761) (lf 1157559257941311558) (lf 12416622761) (lf 12416622761)) (node (lf 51133398212635) (lf 1107975676205809700) (lf 51133398212635) (lf 51133398212635)) (lf 3211535)) (node (node (lf 120409073885339) (lf 6346391613663047041048) (lf 120409073885339) (lf 120409073885339)) (node (lf 401441) (lf 1107960283043020808) (lf 401441) (lf 401441)) (node (lf 106390194915959185433296928) (lf 1099009158747635754) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3244363)) (node (node (lf 1324087980348203014) (lf 9372062974519473537064) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 119860593516682) (lf 891789696731332620) (lf 119860593516682) (lf 119860593516682)) (lf 1144045712428351662) (lf 774708755769425936))) (node (node (node (lf 24740957921293) (lf 837765199141748782) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879653521) (lf 90170758348836) (lf 11879653521) (lf 11879653521)) (node (lf 16443449557) (lf 747682203357724698) (lf 16443449557) (lf 16443449557)) (lf 14020102025498824769596)) (node (node (lf 7674638256168252850316) (lf 1144046257687216240) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 104466222637210) (lf 630578717978099720) (lf 104466222637210) (lf 104466222637210)) (node (lf 1810525) (lf 9076743930354720194596) (lf 1810525) (lf 1810525)) (lf 3359007)) (node (node (lf 121506572230797) (lf 6346436651858344083484) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105505) (lf 8781596009781667708936) (lf 2105505) (lf 2105505)) (node (lf 1892515) (lf 1108016358136594482) (lf 1892515) (lf 1892515)) (lf 3440987)) (node (node (lf 11342766217) (lf 9371900852629469298742) (lf 11342766217) (lf 11342766217)) (node (lf 14832738445) (lf 9076743917160580661260) (lf 14832738445) (lf 14832738445)) (lf 1990867) (lf 774708756306296856)))) (node (node (node (node (lf 4764803079) (lf 1116982328255512604) (lf 4764803079) (lf 4764803079)) (node (lf 97318390243469) (lf 1157533965012746248) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532684431) (lf 747675606287958030) (lf 131405532684431) (lf 131405532684431)) (lf 69827109511223)) (node (node (lf 918828891648401546) (lf 837769597188259894) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16443220149) (lf 1157559255793827878) (lf 16443220149) (lf 16443220149)) (node (lf 14430134471) (lf 7453376403172240179226) (lf 14430134471) (lf 14430134471)) (lf 2105597)) (node (node (lf 117659959279768) (lf 9297870661063897497616) (lf 117659959279768) (lf 117659959279768)) (node (lf 16980091037) (lf 7305604282303086018568) (lf 16980091037) (lf 16980091037)) (node (lf 1826911) (lf 7748542329347709157414) (lf 1826911) (lf 1826911)) (lf 3457327)) (node (node (lf 270361) (lf 8855193846986918133790) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 7305604284502109274124) (lf 1646665) (lf 1646665)) (node (lf 136355549855944) (lf 9076897078030818508882) (lf 136355549855944) (lf 136355549855944)) (lf 3506545))) (node (node (node (lf 110511187435657) (lf 1116982328389730334) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318524477583) (lf 738668412871671822) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965201) (lf 909805195020877838) (lf 7583965201) (lf 7583965201)) (lf 2039929)) (node (node (lf 96217938927759) (lf 1116994973108994106) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655833) (lf 108862456250418) (lf 3825655833) (lf 3825655833)) (node (lf 14564384981) (lf 7305658340891777351716) (lf 14564384981) (lf 14564384981)) (lf 3482023)) (node (node (lf 50029859659795) (lf 9372026932528314974224) (lf 50029859659795) (lf 50029859659795)) (node (lf 12819292319) (lf 7305658325498614562824) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 909835981346619434) (lf 14967038111) (lf 14967038111)) (lf 3506497)) (node (node (lf 3020201989) (lf 9297978760649094119464) (lf 3020201989) (lf 3020201989)) (node (lf 14564270217) (lf 7453232280287582666764) (lf 14564270217) (lf 14564270217)) (lf 69826572574767) (lf 3506557))) (node (node (node (lf 2885902347) (lf 1134999476013858856) (lf 2885902347) (lf 2885902347)) (node (lf 3288702993) (lf 88521021145114) (lf 3288702993) (lf 3288702993)) (node (lf 1522263958689046546) (lf 9003083042754686468110) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 16980336827)) (node (node (lf 82209907429036952849072140) (lf 1080980469741125716) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622825) (lf 1098989370558283850) (lf 16711622825) (lf 16711622825)) (node (lf 12765570287955624935450) (lf 1071946878650040356) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3457297)) (node (node (lf 120409073868939) (lf 7379409281792660979736) (lf 120409073868939) (lf 120409073868939)) (node (lf 1564849) (lf 1071931485487251464) (lf 1564849) (lf 1564849)) (node (lf 2105567) (lf 945864778902454322) (lf 2105567) (lf 2105567)) (lf 3375437)) (node (node (lf 1035927981531652258) (lf 9371729710346070769708) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14027432139) (lf 1098955282677383180) (lf 14027432139) (lf 14027432139)) (lf 1657395039200477232) (lf 837759150552727568))) (node (node (node (lf 80999653353768227677749252) (lf 981880387217866798) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 30240126951443) (lf 891802896977936420) (lf 30240126951443) (lf 30240126951443)) (node (lf 1810645) (lf 7748380193164053757978) (lf 1810645) (lf 1810645)) (lf 14093889002893308969022)) (node (node (lf 5570256915) (lf 5756068777307456864272) (lf 5570256915) (lf 5570256915)) (node (lf 4094124061) (lf 8781280757807751200776) (lf 4094124061) (lf 4094124061)) (node (lf 6241869853) (lf 891803990382428198) (lf 6241869853) (lf 6241869853)) (lf 3490079)) (node (node (lf 1302559) (lf 6420241642551826022428) (lf 1302559) (lf 1302559)) (node (lf 1671368) (lf 9076870015751124008968) (lf 1671368) (lf 1671368)) (node (lf 1958119) (lf 9002920943954426413126) (lf 1958119) (lf 1958119)) (lf 3408225)) (node (node (lf 12416524453) (lf 8043744288718243676218) (lf 12416524453) (lf 12416524453)) (node (lf 52232104534031) (lf 6125012664882062114830) (lf 52232104534031) (lf 52232104534031)) (lf 68727597867061) (lf 837759151089598488))))) (node (node (node (node (node (lf 155653) (lf 756694358065217564) (lf 155653) (lf 155653)) (node (lf 10994520702001000833034) (lf 9372026971011221946454) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 131405666967755) (lf 8781343811501069385742) (lf 131405666967755) (lf 131405666967755)) (lf 139104933028053)) (node (node (lf 86321394720907) (lf 819754099167117364) (lf 86321394720907) (lf 86321394720907)) (node (lf 1378133375436873746) (lf 1107975676944629796) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 52232641470535) (lf 891797393312661530) (lf 52232641470535) (lf 52232641470535)) (lf 17114783967)) (node (node (lf 14295670941) (lf 7822104113566684741648) (lf 14295670941) (lf 14295670941)) (node (lf 8389107757) (lf 639585916695986184) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 1107976775717437478) (lf 6241755165) (lf 6241755165)) (lf 3260711)) (node (node (lf 10671579279) (lf 8043591149838238384156) (lf 10671579279) (lf 10671579279)) (node (lf 47834057990151) (lf 639588116256112652) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911047) (lf 9003083073541012045894) (lf 16040911047) (lf 16040911047)) (lf 3539297))) (node (node (node (lf 22541666164743) (lf 783715955963707422) (lf 22541666164743) (lf 22541666164743)) (node (lf 11611185293) (lf 88520081621004) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092566125297806) (lf 8781397854696597929998) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1684415537855774774)) (node (node (lf 25840603766799) (lf 981884785264377910) (lf 25840603766799) (lf 25840603766799)) (node (lf 34638307680295) (lf 111055640805409) (lf 34638307680295) (lf 34638307680295)) (node (lf 16577650887) (lf 7748542322750639390746) (lf 16577650887) (lf 16577650887)) (lf 3219847)) (node (node (lf 10330573028833030774792) (lf 8043537100045640073232) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8523341883) (lf 9076491713382424199176) (lf 8523341883) (lf 8523341883)) (node (lf 8523604055) (lf 9002956955159259398182) (lf 8523604055) (lf 8523604055)) (lf 3326259)) (node (node (lf 1319057) (lf 6862999530218191224862) (lf 1319057) (lf 1319057)) (node (lf 13490512009) (lf 6125057699778824273932) (lf 13490512009) (lf 13490512009)) (lf 16980517069) (lf 3408249))) (node (node (node (lf 109962438246537) (lf 810740302842593320) (lf 109962438246537) (lf 109962438246537)) (node (lf 131403384938639) (lf 909805195020738574) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432137) (lf 7453376396575170412558) (lf 14027432137) (lf 14027432137)) (lf 16712130777)) (node (node (lf 783713206245908618) (lf 1144024267454660680) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825541145) (lf 134151224066098) (lf 3825541145) (lf 3825541145)) (node (lf 16711885013) (lf 9076545771971115532324) (lf 16711885013) (lf 16711885013)) (lf 3211529)) (node (node (lf 85232590957988797898440714) (lf 7379400274593406222360) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9371806279240076607646) (lf 9076545756577952743432) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 778333) (lf 945866977925742634) (lf 778333) (lf 778333)) (lf 3227975)) (node (node (lf 98967322140834) (lf 7822347321140702724136) (lf 98967322140834) (lf 98967322140834)) (node (lf 1486230763086635018) (lf 76969169731596) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 1648386740299874350) (lf 3473791))) (node (node (node (lf 13624254603) (lf 927836092177694764) (lf 13624254603) (lf 13624254603)) (node (lf 11879702701) (lf 945844442769276954) (lf 11879702701) (lf 11879702701)) (node (lf 133055538430163) (lf 738675004639838234) (lf 133055538430163) (lf 133055538430163)) (lf 139654890143930)) (node (node (lf 97316511015049) (lf 1135024764781297750) (lf 97316511015049) (lf 97316511015049)) (node (lf 34638576115755) (lf 1108019659557224564) (lf 34638576115755) (lf 34638576115755)) (node (lf 14967070923) (lf 9002902910864219226148) (lf 14967070923) (lf 14967070923)) (lf 3244315)) (node (node (lf 981886983952621706) (lf 8855193843688383250456) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1548449) (lf 8781541966586139164680) (lf 1548449) (lf 1548449)) (node (lf 1810593) (lf 1071967769371164722) (lf 1810593) (lf 1810593)) (lf 3293523)) (node (node (lf 89462576903014139050622984) (lf 9150512897748741242926) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14832738507) (lf 9002902897670079692812) (lf 14832738507) (lf 14832738507)) (lf 1974481) (lf 1080953530431176720)))) (node (node (node (node (lf 1335435) (lf 900809546141335580) (lf 1335435) (lf 1335435)) (node (lf 1342104577880973322) (lf 725164211529007112) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 122609439695047) (lf 738668407570071566) (lf 122609439695047) (lf 122609439695047)) (lf 1135043461982863572)) (node (node (lf 112710479093899) (lf 927840490224205876) (lf 112710479093899) (lf 112710479093899)) (node (lf 33538661834789) (lf 891803996489564198) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441748167) (lf 1107970178647670810) (lf 119311441748167) (lf 119311441748167)) (lf 9445881518900173848766)) (node (node (lf 14228553884) (lf 7379400270195359711248) (lf 14228553884) (lf 14228553884)) (node (lf 12685107357) (lf 7748272096877392019464) (lf 12685107357) (lf 12685107357)) (node (lf 14832853149) (lf 1071947978161668134) (lf 14832853149) (lf 14832853149)) (lf 3522857)) (node (node (lf 122608365592731) (lf 7527172387765978988572) (lf 122608365592731) (lf 122608365592731)) (node (lf 1468220762757849094) (lf 8781289767206029213708) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 15503777959) (lf 9002956974950468698186) (lf 15503777959) (lf 15503777959)) (lf 3309935))) (node (node (node (lf 40133852274697) (lf 900809546275553310) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941189349415) (lf 1157533965281181708) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465229) (lf 891790796242894862) (lf 5436465229) (lf 5436465229)) (lf 135805995245751)) (node (node (lf 43433863667727) (lf 900822190994817082) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819292327) (lf 115459526115370) (lf 12819292327) (lf 12819292327)) (node (lf 8120901719) (lf 9002956948562189631514) (lf 8120901719) (lf 8120901719)) (lf 3285391)) (node (node (lf 14564139161) (lf 7600833256674315042832) (lf 14564139161) (lf 14564139161)) (node (lf 8523341871) (lf 7305649318299359805448) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 9076897053841562697766) (lf 8523603999) (lf 8523603999)) (lf 3473723)) (node (node (lf 29140078370853) (lf 8043744273325080887326) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490512009) (lf 7453223273088327909388) (lf 13490512009) (lf 13490512009)) (lf 16913400012) (lf 3187075))) (node (node (node (lf 1006739467) (lf 918826693899681832) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176731410574) (lf 1071934785297694734) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027399313) (lf 9076689875064563744782) (lf 14027399313) (lf 14027399313)) (lf 136905641107641)) (node (node (lf 927837191354310794) (lf 963883580894396494) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416639145) (lf 945864784204152902) (lf 12416639145) (lf 12416639145)) (node (lf 16711884953) (lf 945846087204552740) (lf 16711884953) (lf 16711884953)) (lf 3244301)) (node (node (lf 120407194837147) (lf 8043483061248158040088) (lf 120407194837147) (lf 120407194837147)) (node (lf 499745) (lf 945830694041763848) (lf 499745) (lf 499745)) (node (lf 761889) (lf 1071972167417741354) (lf 761889) (lf 761889)) (lf 3424585)) (node (node (lf 1324087980348211239) (lf 9298113868637915480104) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 119860593524939) (lf 1071933684510441484) (lf 119860593524939) (lf 119860593524939)) (lf 1144046262788341934) (lf 734172510832263184))) (node (node (node (lf 909811796654784651) (lf 1144008874291871788) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 11879686313) (lf 1107974029354909722) (lf 11879686313) (lf 11879686313)) (node (lf 16443416787) (lf 8781388854094412939290) (lf 16443416787) (lf 16443416787)) (lf 2072701)) (node (node (lf 114908697043081) (lf 1144034163059310682) (lf 114908697043081) (lf 114908697043081)) (node (lf 11584834534455803985946) (lf 6051162634893771505672) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14698569883) (lf 9002920925262728740900) (lf 14698569883) (lf 14698569883)) (lf 3391773)) (node (node (lf 10478164998020239958028) (lf 6641539521041959993372) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105529) (lf 8781559980984648679432) (lf 2105529) (lf 2105529)) (node (lf 1712289) (lf 1098993765584617522) (lf 1712289) (lf 1712289)) (lf 3424599)) (node (node (lf 11342766245) (lf 9372026952319524274228) (lf 11342766245) (lf 11342766245)) (node (lf 14027432077) (lf 9076707888363561631756) (lf 14027432077) (lf 14027432077)) (lf 16443662547) (lf 734172511369134104)))) (node (node (node (node (lf 2483134469) (lf 963859940924637212) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898341) (lf 74769609531400) (lf 33538124898341) (lf 33538124898341)) (node (lf 122609439694991) (lf 8781388847497343172622) (lf 122609439694991) (lf 122609439694991)) (lf 1135043461982617780)) (node (node (lf 112711552966797) (lf 1116991674574110772) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622757) (lf 1071947978161569825) (lf 12416622757) (lf 12416622757)) (node (lf 14564384967) (lf 1071941381091901466) (lf 14564384967) (lf 14564384967)) (lf 1056889)) (node (node (lf 14429905055) (lf 6641539514444890226704) (lf 14429905055) (lf 14429905055)) (node (lf 16980091061) (lf 6125012661583527231496) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 7748524314949199642662) (lf 16980353229) (lf 16980353229)) (lf 3309867)) (node (node (lf 1318945) (lf 6420223629252828135454) (lf 1318945) (lf 1318945)) (node (lf 126457663258823) (lf 6125012663782550487052) (lf 126457663258823) (lf 126457663258823)) (node (lf 16712081577) (lf 9076897073632771997770) (lf 16712081577) (lf 16712081577)) (lf 3441009))) (node (node (node (lf 79791760605869320014209030) (lf 963859941058854942) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 34637770711055) (lf 1157540562351046668) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436448841) (lf 1098956382188945422) (lf 5436448841) (lf 5436448841)) (lf 9372063017957968363702)) (node (node (lf 81605370723245044522893318) (lf 963872585778118714) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1515577) (lf 134151224066090) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 9076897047244492931098) (lf 8120901705) (lf 8120901705)) (lf 3350935)) (node (node (lf 50029859676187) (lf 9371765723749927010320) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325087) (lf 9076536749378697986056) (lf 12819325087) (lf 12819325087)) (node (lf 14967070879) (lf 130849266090026) (lf 14967070879) (lf 14967070879)) (lf 3408193)) (node (node (lf 3557105701) (lf 7822203205952626606120) (lf 3557105701) (lf 3557105701)) (node (lf 14564270217) (lf 747674506776330252) (lf 14564270217) (lf 14564270217)) (lf 138554572898476) (lf 3416479))) (node (node (node (lf 1812062219) (lf 981877088682983464) (lf 1812062219) (lf 1812062219)) (node (lf 3288719401) (lf 738678859909857306) (lf 3288719401) (lf 3288719401)) (node (lf 50033618231379) (lf 8781596013080202592270) (lf 50033618231379) (lf 50033618231379)) (lf 17114833115)) (node (node (lf 44531361898509) (lf 1144027565989544014) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416622745) (lf 945866983227408458) (lf 12416622745) (lf 12416622745)) (node (lf 52232909840411) (lf 891802890870865956) (lf 52232909840411) (lf 52232909840411)) (lf 3244303)) (node (node (lf 102815008776331) (lf 6420178589958019465240) (lf 102815008776331) (lf 102815008776331)) (node (lf 96718788214909369626001440) (lf 891787497708077064) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827037) (lf 1108016358136594474) (lf 1827037) (lf 1827037)) (lf 3260747)) (node (node (lf 100617059377319) (lf 9372080988917983051816) (lf 100617059377319) (lf 100617059377319)) (node (lf 1679437) (lf 909804095509250060) (lf 1679437) (lf 1679437)) (lf 1974385) (lf 783715955024183312))) (node (node (node (lf 42333143965709) (lf 900815593925050414) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686377) (lf 90163309215777) (lf 16174686377) (lf 16174686377)) (node (lf 1777877) (lf 747682203894595610) (lf 1777877) (lf 1777877)) (lf 2072821)) (node (node (lf 7674638256168252850312) (lf 1135043456478969976) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1548349) (lf 7305541231908302716936) (lf 1548349) (lf 1548349)) (node (lf 6241869909) (lf 9076870031144286797860) (lf 6241869909) (lf 6241869909)) (lf 3408159)) (node (node (lf 12684861581) (lf 7600815248872875294748) (lf 12684861581) (lf 12684861581)) (node (lf 9445588753034933305504) (lf 9002956938666584981512) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1990819) (lf 1108019656671526962) (lf 1990819) (lf 1990819)) (lf 3539291)) (node (node (lf 97318121808009) (lf 9372026953419035902006) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695823) (lf 9076870017950147264524) (lf 1695823) (lf 1695823)) (lf 2007157) (lf 783715955561054232)))) (node (node (node (node (lf 2617368583) (lf 1134996726765027356) (lf 2617368583) (lf 2617368583)) (node (lf 11879686309) (lf 1157536164036034568) (lf 11879686309) (lf 11879686309)) (node (lf 131406606491791) (lf 747675606824828942) (lf 131406606491791) (lf 131406606491791)) (lf 66528440148023)) (node (node (lf 918828892453707914) (lf 900819991971561526) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16443154597) (lf 3355787297) (lf 16443154597) (lf 16443154597)) (node (lf 16577650899) (lf 7748524308352129875994) (lf 16577650899) (lf 16577650899)) (lf 2105593)) (node (node (lf 14362787992) (lf 6346436645261274316816) (lf 14362787992) (lf 14362787992)) (node (lf 9298010295745849426076) (lf 7453178234893030866952) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6376087639) (lf 8781559997477323096102) (lf 6376087639) (lf 6376087639)) (lf 3195187)) (node (node (lf 270353) (lf 9297915704756752678942) (lf 270353) (lf 270353)) (node (lf 1477229061658451976) (lf 7453178237092054122508) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 136355549855912) (lf 9076897093423981297774) (lf 136355549855912) (lf 136355549855912)) (lf 3211639))) (node (node (node (lf 110512261177481) (lf 1134996726899245086) (lf 110512261177481) (lf 110512261177481)) (node (lf 131403519221927) (lf 78068144414734) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448525) (lf 945833992576712718) (lf 14027448525) (lf 14027448525)) (lf 113643749955258445950812216)) (node (node (lf 113810124972175) (lf 1144016570873266234) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639543) (lf 111055640870945) (lf 8120639543) (lf 8120639543)) (node (lf 14564384969) (lf 7453232293481722200100) (lf 14564384969) (lf 14564384969)) (lf 3514795)) (node (node (lf 32437673615371) (lf 5829873772398985314328) (lf 32437673615371) (lf 32437673615371)) (node (lf 17114325175) (lf 7453232278088559411208) (lf 17114325175) (lf 17114325175)) (node (lf 17114587343) (lf 945864778902454314) (lf 17114587343) (lf 17114587343)) (lf 3522881)) (node (node (lf 3557072901) (lf 9371765736944066543656) (lf 3557072901) (lf 3557072901)) (node (lf 1663051) (lf 7748380185467472363532) (lf 1663051) (lf 1663051)) (lf 62129856700463) (lf 3359103))) (node (node (node (lf 5033385995) (lf 1144006675268616232) (lf 5033385995) (lf 5033385995)) (node (lf 7583703085) (lf 88521021210650) (lf 7583703085) (lf 7583703085)) (node (lf 1522266157712302098) (lf 9076870019049658892302) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 17114751195)) (node (node (lf 82209907429036952849072136) (lf 1135023665269669972) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622809) (lf 1157555960211685458) (lf 16711622809) (lf 16711622809)) (node (lf 14832853203) (lf 1107975676205875236) (lf 14832853203) (lf 14832853203)) (lf 3490065)) (node (node (lf 837756402579759242) (lf 8855148807692109463576) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1564833) (lf 1098953083654127624) (lf 1564833) (lf 1564833)) (node (lf 1826977) (lf 1071965570347876402) (lf 1826977) (lf 1826977)) (lf 3457359)) (node (node (lf 1384489) (lf 7527172396562072010796) (lf 1384489) (lf 1384489)) (node (lf 114912724082829) (lf 1107962482066341900) (lf 114912724082829) (lf 114912724082829)) (lf 1974511) (lf 900809545336029200))) (node (node (node (lf 81000833945388945089052676) (lf 1080959579020197934) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32439150206995) (lf 891802894830452772) (lf 32439150206995) (lf 32439150206995)) (node (lf 16443482325) (lf 8781397861293667696666) (lf 16443482325) (lf 16443482325)) (lf 14093889002893308837950)) (node (node (lf 5570453523) (lf 5829855753602429288464) (lf 5570453523) (lf 5570453523)) (node (lf 8389107771) (lf 9002641686692668473352) (lf 8389107771) (lf 8389107771)) (node (lf 6241820749) (lf 909818389160345638) (lf 6241820749) (lf 6241820749)) (lf 3522847)) (node (node (lf 10551960966121102983182) (lf 7379472334386467536924) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1736904) (lf 5682236762817187397644) (lf 1736904) (lf 1736904)) (node (lf 2023655) (lf 9076707920249398837318) (lf 2023655) (lf 2023655)) (lf 3440993)) (node (node (lf 11342749833) (lf 9150566947541339553850) (lf 11342749833) (lf 11342749833)) (node (lf 61028197556239) (lf 693632410759413774) (lf 61028197556239) (lf 61028197556239)) (lf 8121131061) (lf 927831143637172248))))) (node (node (node (node (node (lf 90119) (lf 774708756574732316) (lf 90119) (lf 90119)) (node (lf 1342104577880981547) (lf 9372063014101892137072) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 114912858300559) (lf 9002704740385986658318) (lf 114912858300559) (lf 114912858300559)) (lf 139104933028021)) (node (node (lf 95117487743115) (lf 837768497676632116) (lf 95117487743115) (lf 95117487743115)) (node (lf 1482805) (lf 91262283989025) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 945840589646413850) (lf 65426781003847) (lf 65426781003847)) (lf 17114718431)) (node (node (lf 12080873624) (lf 8043465042451602014224) (lf 12080873624) (lf 12080873624)) (node (lf 8389107741) (lf 639585917232857096) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 891803990382493734) (lf 8389369885) (lf 8389369885)) (lf 3309863)) (node (node (lf 12819095707) (lf 6863008536317934354460) (lf 12819095707) (lf 12819095707)) (node (lf 1468220762757857351) (lf 7305550241306580729868) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16040911015) (lf 9076870049835984470086) (lf 16040911015) (lf 16040911015)) (lf 3211631))) (node (node (node (lf 22541129293829) (lf 810737553727979550) (lf 22541129293829) (lf 22541129293829)) (node (lf 12684992653) (lf 141296639754252) (lf 12684992653) (lf 12684992653)) (node (lf 8781650092566125265038) (lf 9002758783581515202574) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140204444672215)) (node (node (lf 43432789811215) (lf 1080963977066709046) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633258023) (lf 111061479538730) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571270) (lf 9002920919765170602010) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3227907)) (node (node (lf 1253513) (lf 8855193839290336739344) (lf 1253513) (lf 1253513)) (node (lf 4228309039) (lf 6125057697579801018376) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 9076743931454231822374) (lf 6376054815) (lf 6376054815)) (lf 3424565)) (node (node (lf 1351843) (lf 8043591150937750011934) (lf 1351843) (lf 1351843)) (node (lf 14027399367) (lf 738667307521572876) (lf 14027399367) (lf 14027399367)) (lf 16980517037) (lf 3424633))) (node (node (node (lf 109962438312073) (lf 819747502097350696) (lf 109962438312073) (lf 109962438312073)) (node (lf 855780697969049742) (lf 1157536164438687758) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948557) (lf 7748524301755060109326) (lf 16174948557) (lf 16174948557)) (lf 16712130745)) (node (node (lf 927828394321764490) (lf 1080976071694614604) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8120639529) (lf 135247849472033) (lf 8120639529) (lf 8120639529)) (node (lf 14564368537) (lf 90163309264932) (lf 14564368537) (lf 14564368537)) (lf 3227913)) (node (node (lf 85232590957989897410068490) (lf 7526974227183351070744) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 516153) (lf 74770146476040) (lf 516153) (lf 516153)) (node (lf 778329) (lf 1071967769371164714) (lf 778329) (lf 778329)) (lf 3260743)) (node (node (lf 98967590576290) (lf 8855364989270316662824) (lf 98967590576290) (lf 98967590576290)) (node (lf 1486237360156401674) (lf 891789696731267084) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 140203907735759) (lf 3506559))) (node (node (node (lf 10403045515) (lf 963864889196724268) (lf 10403045515) (lf 10403045515)) (node (lf 11879702697) (lf 1157540563290570778) (lf 11879702697) (lf 11879702697)) (node (lf 133055538446547) (lf 7305649328194964455450) (lf 133055538446547) (lf 133055538446547)) (lf 139654889947322)) (node (node (lf 114908697059465) (lf 1144031964036055126) (lf 114908697059465) (lf 114908697059465)) (node (lf 32439015923739) (lf 1108019657409740916) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967070875) (lf 9076689887159191650340) (lf 14967070875) (lf 14967070875)) (lf 3277083)) (node (node (lf 1286173) (lf 9297915701458217795608) (lf 1286173) (lf 1286173)) (node (lf 2105533) (lf 9002902895471056437256) (lf 2105533) (lf 2105533)) (node (lf 1777873) (lf 1098989367538040882) (lf 1777873) (lf 1777873)) (lf 3342675)) (node (node (lf 10920724719606218145800) (lf 9298086850338686091310) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13758980237) (lf 9076689873965052117004) (lf 13758980237) (lf 13758980237)) (lf 16174948529) (lf 1116982327450206224)))) (node (node (node (node (lf 1327242) (lf 918823944650850332) (lf 1327242) (lf 1327242)) (node (lf 1417261) (lf 738678858701897736) (lf 1417261) (lf 1417261)) (node (lf 131405532717255) (lf 7305649321597894688782) (lf 131405532717255) (lf 131405532717255)) (lf 1135043461982863540)) (node (node (lf 95118293082253) (lf 963869287243235380) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325524299827) (lf 1157533967026012198) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804250415315) (lf 891797393312727066) (lf 135804250415315) (lf 135804250415315)) (lf 2105473)) (node (node (lf 12282224793) (lf 7600761199080276983824) (lf 12282224793) (lf 12282224793)) (node (lf 16980091067) (lf 9002650693891923230728) (lf 16980091067) (lf 16980091067)) (node (lf 14832804045) (lf 1098969576328544294) (lf 14832804045) (lf 14832804045)) (lf 3195179)) (node (node (lf 14966579343) (lf 8043744272225569259548) (lf 14966579343) (lf 14966579343)) (node (lf 118211393167559) (lf 9002650696090946486284) (lf 118211393167559) (lf 118211393167559)) (node (lf 16711999689) (lf 9076743951245441122378) (lf 16711999689) (lf 16711999689)) (lf 3342703))) (node (node (node (lf 40134926082057) (lf 918823944785068062) (lf 40134926082057) (lf 40134926082057)) (node (lf 25841409253391) (lf 909815644810723340) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465225) (lf 909805195020812302) (lf 5436465225) (lf 5436465225)) (lf 140204310192311)) (node (node (lf 81604190059559036492267526) (lf 918836589504331834) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16577454263) (lf 130849266024481) (lf 16577454263) (lf 16577454263)) (node (lf 5973401625) (lf 9076743924857162055706) (lf 5973401625) (lf 5973401625)) (lf 3293443)) (node (node (lf 14563877001) (lf 8043555114444149587984) (lf 14563877001) (lf 14563877001)) (node (lf 8523341855) (lf 7453223270889304653832) (lf 8523341855) (lf 8523341855)) (node (lf 14967070935) (lf 108856349179946) (lf 14967070935) (lf 14967070935)) (lf 3506491)) (node (node (lf 24741763391493) (lf 9150566932148176764958) (lf 24741763391493) (lf 24741763391493)) (node (lf 1712329) (lf 7748371178268217606156) (lf 1712329) (lf 1712329)) (lf 16913399980) (lf 3219847))) (node (node (node (lf 1812045835) (lf 927833893154439208) (lf 1812045835) (lf 1812045835)) (node (lf 1071961176664227982) (lf 1157555955648282638) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16174948497) (lf 7748542316153569624078) (lf 16174948497) (lf 16174948497)) (lf 16711884985)) (node (node (lf 1187857) (lf 981897979403911246) (lf 1187857) (lf 1187857)) (node (lf 12416639129) (lf 1157555959406379078) (lf 12416639129) (lf 12416639129)) (node (lf 9150562459341049888920) (lf 1071946878649974820) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3293453)) (node (node (lf 102814874558603) (lf 9371648634557661675544) (lf 102814874558603) (lf 102814874558603)) (node (lf 466993) (lf 1071931485487185928) (lf 466993) (lf 466993)) (node (lf 729121) (lf 1098993765584617514) (lf 729121) (lf 729121)) (lf 3162443)) (node (node (lf 1324083581899038726) (lf 9298239969427482083368) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 113263389532298) (lf 1098955282677317644) (lf 113263389532298) (lf 113263389532298)) (lf 1080995317645164718) (lf 734173610343907344))) (node (node (node (lf 1155085) (lf 810743601377476654) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 747687708901818404) (lf 11879686289) (lf 11879686289)) (node (lf 1745107) (lf 9002749782979330211866) (lf 1745107) (lf 1745107)) (lf 1711438235534524508)) (node (node (lf 6493974569610265067656) (lf 1117024659922944112) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12685107355) (lf 6124949611188743929864) (lf 12685107355) (lf 12685107355)) (node (lf 14698504347) (lf 9076707901557701165092) (lf 14698504347) (lf 14698504347)) (lf 3440925)) (node (node (lf 10537361549) (lf 9150296715071022415900) (lf 10537361549) (lf 10537361549)) (node (lf 1450145) (lf 9002920909869565952008) (lf 1450145) (lf 1450145)) (node (lf 9445732885817342951584) (lf 1108000964973576242) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3359067)) (node (node (lf 11879653543) (lf 8043618185729653817398) (lf 11879653543) (lf 11879653543)) (node (lf 1810637) (lf 8781596011980690964492) (lf 1810637) (lf 1810637)) (lf 2023667) (lf 734173610880778264)))) (node (node (node (node (lf 1006706695) (lf 981874339434151964) (lf 1006706695) (lf 1006706695)) (node (lf 24741897609229) (lf 88519813185544) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532717199) (lf 9002749776382260445198) (lf 131405532717199) (lf 131405532717199)) (lf 2023543)) (node (node (lf 774704907479523466) (lf 1135006073083625524) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16443187381) (lf 1157555957258895398) (lf 16443187381) (lf 16443187381)) (node (lf 16577667287) (lf 1098962979258777626) (lf 16577667287) (lf 16577667287)) (lf 1056881)) (node (node (lf 12215107736) (lf 7822131135164449013776) (lf 12215107736) (lf 12215107736)) (node (lf 12684992669) (lf 693629112224530440) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 8781541983078813581350) (lf 14832738461) (lf 14832738461)) (lf 3326251)) (node (node (lf 270367) (lf 7379454321087469649950) (lf 270367) (lf 270367)) (node (lf 126458200129735) (lf 693631311247785996) (lf 126458200129735) (lf 126458200129735)) (node (lf 16174882985) (lf 9003083080138081812562) (lf 16174882985) (lf 16174882985)) (lf 3457393))) (node (node (node (lf 79791760605869320014209028) (lf 981874339568369694) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 61026049777679) (lf 725164211931660302) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965257) (lf 1107963581577904142) (lf 7583965257) (lf 7583965257)) (lf 9150697582724241866934)) (node (node (lf 87420906365067) (lf 981886984287633466) (lf 87420906365067) (lf 87420906365067)) (node (lf 3825655861) (lf 134149076582442) (lf 3825655861) (lf 3825655861)) (node (lf 5973286937) (lf 747687700915863588) (lf 5973286937) (lf 5973286937)) (lf 3416479)) (node (node (lf 50031738724379) (lf 8043618164838932889616) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325179) (lf 747672307753074696) (lf 17114325179) (lf 17114325179)) (node (lf 14967038159) (lf 134148203626538) (lf 14967038159) (lf 14967038159)) (lf 3440961)) (node (node (lf 2751766533) (lf 9297942731852075089960) (lf 2751766533) (lf 2751766533)) (node (lf 1646729) (lf 747674507313201164) (lf 1646729) (lf 1646729)) (lf 1957999) (lf 3441021))) (node (node (node (lf 2885804043) (lf 1080956280485314600) (lf 2885804043) (lf 2885804043)) (node (lf 7583703087) (lf 747686059164614682) (lf 7583703087) (lf 7583703087)) (node (lf 1522266157846528083) (lf 9002956941965119864846) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 17114833083)) (node (node (lf 26939175854089) (lf 963886879429279828) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622837) (lf 1071967769371164705) (lf 16711622837) (lf 16711622837)) (node (lf 50033349713947) (lf 909817289648783396) (lf 50033349713947) (lf 50033349713947)) (lf 3260687)) (node (node (lf 120407194820747) (lf 6641539518842936737816) (lf 120407194820747) (lf 120407194820747)) (node (lf 1564861) (lf 909801896485994504) (lf 1564861) (lf 1564861)) (node (lf 1827033) (lf 1108019656671526954) (lf 1827033) (lf 1827033)) (lf 3293515)) (node (node (lf 1035923583082487970) (lf 7600842279266732589100) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 12249052440094493458444) (lf 945832893065084940) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1657395039200722992) (lf 810737552788455440))) (node (node (node (lf 42334217707533) (lf 927837191689322542) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686353) (lf 90170758414372) (lf 16174686353) (lf 16174686353)) (node (lf 16443449557) (lf 7305658335394219212826) (lf 16443449557) (lf 16443449557)) (lf 2072765)) (node (node (lf 7674638256168252833928) (lf 1144050655733727352) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094124085) (lf 7453115184498247565320) (lf 4094124085) (lf 4094124085)) (node (lf 6241869901) (lf 9076897052742051069988) (lf 6241869901) (lf 6241869901)) (lf 3440927)) (node (node (lf 14832345229) (lf 7822176177757792567324) (lf 14832345229) (lf 14832345229)) (node (lf 14295867593) (lf 9076743914961557405704) (lf 14295867593) (lf 14295867593)) (node (lf 16242229410) (lf 7748542346939895201862) (lf 16242229410) (lf 16242229410)) (lf 3318163)) (node (node (lf 11879653541) (lf 9372062982216054931510) (lf 11879653541) (lf 11879653541)) (node (lf 61028197556295) (lf 9076897039547911536652) (lf 61028197556295) (lf 61028197556295)) (lf 8389599349) (lf 810737553325326360)))) (node (node (node (node (lf 4764852231) (lf 1144003926019784732) (lf 4764852231) (lf 4764852231)) (node (lf 11879686285) (lf 1098966828892192776) (lf 11879686285) (lf 11879686285)) (node (lf 8781650092566125297862) (lf 7305658328797149446158) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 69826975031351)) (node (node (lf 918828892453732493) (lf 918834390481076278) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1098981675520925860) (lf 10804936746) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804653068487) (lf 8781541976481743814682) (lf 135804653068487) (lf 135804653068487)) (lf 2105585)) (node (node (lf 14362787998) (lf 6420223621556246741008) (lf 14362787998) (lf 14362787998)) (node (lf 1564735) (lf 7748326140072920563720) (lf 1564735) (lf 1564735)) (node (lf 6376087631) (lf 9002920926362240368678) (lf 6376087631) (lf 6376087631)) (lf 3227955)) (node (node (lf 1319071) (lf 6420241643651337650206) (lf 1319071) (lf 1319071)) (node (lf 14027399367) (lf 7748326142271943819276) (lf 14027399367) (lf 14027399367)) (lf 131956832010408) (lf 3252619))) (node (node (node (lf 110512261243017) (lf 1144003926154002462) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403519221903) (lf 88520215904270) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448521) (lf 1071934784022134798) (lf 14027448521) (lf 14027448521)) (lf 13872528070710125068344)) (node (node (lf 113811198713999) (lf 927851485340483656) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825639465) (lf 111061479538738) (lf 3825639465) (lf 3825639465)) (node (lf 16711885015) (lf 7748380198661611896868) (lf 16711885015) (lf 16711885015)) (lf 3547567)) (node (node (lf 50031738740763) (lf 6346382606463792283672) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819226783) (lf 7748380183268449107976) (lf 12819226783) (lf 12819226783)) (node (lf 14966972575) (lf 1071965570347876394) (lf 14966972575) (lf 14966972575)) (lf 3547567)) (node (node (lf 99517413531813) (lf 7600959370658021179432) (lf 99517413531813) (lf 99517413531813)) (node (lf 50033081294923) (lf 8781397853597086302220) (lf 50033081294923) (lf 50033081294923)) (lf 69826438094895) (lf 3383707))) (node (node (node (lf 5033517067) (lf 783720904101576748) (lf 5033517067) (lf 5033517067)) (node (lf 3288670225) (lf 891801247240732698) (lf 3288670225) (lf 3288670225)) (node (lf 1522266157846519826) (lf 9076897040647423164430) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 17114554555)) (node (node (lf 82209907429036952849055752) (lf 1144030864524427348) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9150418326558640242840) (lf 1098993768604794962) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14832853195) (lf 7453376408669798318116) (lf 14832853195) (lf 14832853195)) (lf 3408153)) (node (node (lf 981871590655615114) (lf 9150296712871999160344) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 2105535) (lf 1107960283043086344) (lf 2105535) (lf 2105535)) (node (lf 1810649) (lf 1098987168514752562) (lf 1810649) (lf 1810649)) (lf 3195219)) (node (node (lf 26940786663461) (lf 8855364991469339918380) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832738507) (lf 7453376395475658784780) (lf 14832738507) (lf 14832738507)) (lf 16175194321) (lf 918823943845543952))) (node (node (node (lf 81000834017446539126980612) (lf 1116988376039227438) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 32439284424723) (lf 1157536165915082788) (lf 32439284424723) (lf 32439284424723)) (node (lf 2007253) (lf 9002758790178584969242) (lf 2007253) (lf 2007253)) (lf 14093889002892771967038)) (node (node (lf 12147990681) (lf 6346364587667236257808) (lf 12147990681) (lf 12147990681)) (node (lf 4094074925) (lf 9076428662987640897544) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 945847186716180518) (lf 8389369941) (lf 8389369941)) (lf 3162407)) (node (node (lf 10551960982613844549658) (lf 8043555121041219354652) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1736908) (lf 6051171644292049518604) (lf 1736908) (lf 1736908)) (node (lf 1892551) (lf 8781596043866528170054) (lf 1892551) (lf 1892551)) (lf 3473761)) (node (node (lf 12416524425) (lf 9372026955618059157562) (lf 12416524425) (lf 12416524425)) (node (lf 61028197523471) (lf 693632411296284686) (lf 61028197523471) (lf 61028197523471)) (lf 66528305913909) (lf 1080953530968047640))))))
set_option maxRecDepth 524288 in
private def p26711 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb0c35e896b0f56151c2568a050222044c4d8812506520d540c180a101e624ec06b869f0d320d240698183022226c206bc6990d3e1a7450387ab096a28042568a050a8e1b7c35e896b05861cd437a869b14120c1c0cc808b0d1e044408989b1024a0ca41aa818304be035c4e8803f14151eae34c869f0d3a281c161869b141217ec3d546ed8ef61bd434d86990d3e2824283819901161a74503868f0ad60dcc1b8861d024a043c4d885270aa605f405080d501e624ea35ec2c3033212e4090408b8d361a6434f8a090d3a281c03786bd12d6066c25c82c90dda1a6434f88f30116003a370c7a90dc11bb64c985071d4a1bb40904eb78e6e0d5275ac3ad00853ace2bd859c8d7b01bc34f869911e61a6c504868f001e022c4c981990a0e0c1c75286f10d7a1eec33985f98d361a6434f8a090d3a281c2fc85fb1406040c4f64eb184662a5a045c69b0d3e023404585b49d5b095c2ed4eab951e2a8c1188ace9d5301a40074ea5860e05b2751c69f0d3616ba36dc6e10f521df235dc6bb0db51dd635f87749d3f1e44379c7bf0de527e62bd85cc8ed33a7c3b449f782220422360c5530ef21b04379817e8f3b1ebc3ce49f588b627ce6f1828093e31c146eb828093d3049c08e49bd8ae6166a0e2c1a70389262623f837e92d30edc1bd49358d3e1a742c081f30b391eae34787a50c7d1e9e34f869d0b0207b42ce46ed8dda1ed436f470d8d761e5a371c6bf0e191ae6035800e858f12cc31f41258d321a744fb869f0d3616b409284b3096a3a944f941258d361a6434e89f713f21a3c09285f90bf627cc4f48103020a25a44c48507060e0b1c35b87b30ce10b1e34c869d13ee0b240cd86df0241049634c869d13ee1a7c4fa869b13f21a3c2b5837306e204944c481990a0e0c1c7548673069e0b1c16487b30f7626f44b486b70d7a1e4c37885db02da10dc21d806f13e224d401f80f6824b1a7c34d85ad0b5e1a6434e89f713ea1a3c755863f0f4a1e9c3d586b70d721af43d987950dc63ab44b4819b024a008c75189351d5f098c21d85da9d5b1a6c34c89f90d1e040407f89f313d213fc18086729d570b24161896901fe27a2754c3070a0e18fc33987a51d4f1ed43d94ea38ad60dcc1b88ea29d4b0ddc4f84ea3812603da750c5f30aed3a7e3d487b69d3b018c0074e9b8de21af43dd86729d3301641e24de581fa379274bc06702c93a5622f876380161d8c3c586aa9d27160c2e54e098b0a0e623d6c0330dff1bfc361c7ad0d851c263848e0907153a4624d83989d1f019c0074e8d88fe1832745c6990a7a15ba744c50d02a205e2743c33502aa064a742c26d037e08020a7c14f001d3a0e2a9867d0f7a1de273ac1a10a1a39d2740c1a1061a0cc41ba4e7f8a2e0dfa73ec10106f939ee73584f09b430da41ac8da09cf317ac2bb4e778e860e2a73ac5310add399e21f85311ce2399c2b783cb1ce7130c1bf4e718a12142c1bf4e6f87961082736c73506a9399e21f8e670add39ae2f984629cb339641aa4e69834e06a41004e6787421082732c063012d398e2f786328f0b1afc3c249d38d221a544e94e618d721e9a72fc1a10a2e02540bc47818d7a1e042a94e5d8aae108272dc3550d02396639987bd8f7e1ef20a3c45d028e1d84372c79f0dc925862cb85b092bf25842fd895e9caf09b418881bf04511c9e3d487269cab17bc2bb4e53837e3946188829e9c9f0b4c0834e4d8b1a15da725c47f053d3926188826d06e9391e34485cc9c8b2a2454583749c8716042bb4e4186620bca71fc78b0e2538f61e28dc3041538ee2c385769c731d4c3b04e37816a38d671687449c6736ac3a84e318b0a15da717c0b50e0638b63cf86d49c57160c2bb46a58e861a943a883c48e531efc3944e2987e20262713c6410c6d38962bd86830c711aa636a86a90e06073a340c6910d01388e3da86ec9c430d543cb87990e711b9e23784648d5b001400181470dce1ab43aa83c887230e8c1c8476b8f7e1daa70fcdc31b9138766e5870e9c370a740e34e059c0a0e223a4c7770e9138661e48e179b86083270ac0571c2708bc1064717824e042235ac6b50e2d384638a86b180161abe35886ae9c1f36ec1c44e0d8d6a1c22705c709071a382635a874a8da71ebc36947018e02074a703c0210d3e1a742cd859d073607741c481cf1c0b1d243bb87069c0711a41bf4db19b620e22700c45f1bff377c1c64dfd8af615da6fdc487071a36946efc7430f5e1d7a3a9c79f0ea5371634d86991bbe37143334df9854e0a126fbc3a3072d377e2b1855b1bbe379c2784df587c60dfa6f9c2831bc611726f8c7770ec937be3c587629bdb0e8c2cd4deb804207426f4c2310411379e34f869b07c216b26f2c45f050a378e3b287770e45378600e823703a5377e2f9869b0d32371433247018e021a9438e82849bbb36ac38e4ddb850e0a0a6ecc29105051b2e3d686ca9baf1e2c3904dd5878e374e00587531ba31e7c3534dcf81c2373603080c89b9736ac0e74dc980be0f1a6e3c757079137161b3835f05e5370e38a87578eee1d5a6e0c05d079136fe1e48dbd871a36ee6d987509b7301840074db780b608326dac715041936ce3d787428e231e7c3884db18736166a6d7c1d31b5b1c3c6d5c7af0e0136a61fb838c9b4f016c118820c9b4b03ec22f4da38042074a6d0c1a9048d367e21b82610bb1) (q (ReplayFast.packedGroup 6 0x3aba77fc6d90e293bf63b1845a9df71ad41044ef9873e0e5277bc233041137de2bf8df69deb0fdc1c34ef3854e38fa778c16f02b93bbe37d83549ddb08bc00e81d29b5f36bc104475d80420e2a2a9c75d0aa53bae23f837c9dd30df41bd84bb0a1e15ba773c4bf0ca13b9609380469dc70a441404ee1873611a41be4edf8e22082276ec22f04113b0e6f8875709ae03ec7614edb83ba070a6dec01f07f236f41e24ed986f60dfc1cd84690716377c7584ed7802e1ac276ac6b10e460a02769c2ef05e20dd2768c4cd02153b3e32985769d9b0b841054ecb81a201fa764c4d7072a0e5c1fa84811d5f0f2471c879e9d5b09140eb4de580be135c3cf82e70ec2379438882a1041a08ac0ed4e49802e034400886a70d9a01fa71ec2d506e91ebe07e805f0f5d3696173828304162b8e143820f038d28261e28993873625ae1ea837a8f7f38f43514799803e1e623dac06302de058a3d7c4d705ce0f2414287a98e4a1d623cfc4d71b491e661fc838c8f0700ec07a46fd832e1bf23bfc5b715c51df634c896a895f066c257477b8d26264a3bbc6971d591cc61698e4882d706640b54169833205a233ec6910cf919fe348867e8cf71a4433d463d8d2a18f206fc19d01bd036e0ce80da8baf1a5c2eb45db8d2e176a090c19b0241048e0cd81228ce71a4c339466f8d2619ba338c6930ce11bee3c186fa8d671cc435947258e621c92364c7310d911ba63bb86e88d9f1ddc367475d8f321d7238dc7990e351db63d4876c8e9b1ea43a647718f6a1dc2395c7b50e551dbe3df876e8d9b1e7c36646c58f5e1b122a9c77f0aa51de63be85528e771dec2a947398ef2154a1aac73b06a91a8639c835480171a8400546b38d66002a351c6a3001505f60cb817c82ff065c0bf4181832e060206ec19d01b9060e0cb818293db14c44f64a058d3228124d8c1a514111eae0d289b086030c043d546f1833a1bc2744c6971d5d3a1e0d08e889d0b067c7434e5f85a63a12729c2d31ca503de0d280f681e3069407840ef834a03ba07ac1a501e903ce0d280f282f306840bc4d9f8d2e367a0ebc1a903ad07660d481d883b706a40ed468d8d321a32328c69d0ca1070e0d381c28383069c0e041c7834e071a0c9c19f032527fe0d289fe8e6f0c5c72f41e783ce0d5439b870b8f521c2a3c2c2850e42082a39ec3550aa61e1439e47338e660d5239fc3550e7e1cf271fc285041a1c8671f87209d8f06140634ec5830a3a5a761cdc91d7b1174710c3d51c052b0e0338e2088530f2471c845e884708dc1198cfa849f10a42ac84228497092c1ad824e95372b0c54b45f78bee2a6a384c0210e113ac607e845a8f2f10ec2a9877f0f321e5c7574e2f87c20f3a6dfc01f1b7d2b8e55883f7148d1aae355800a8c5b045c316811895872b0c1538ae29c0f03440594add9b661c723d0c15b1c0d1e2e71781d28db31ddc36c46a78d4e002a311c38d0c461d1c3c587a095b32b745714ab19d7a2b645674a8b951608bc11b8ab095173ac45454ec1871a3afe6d9870e9d7b0ff41ff8aca95bb2b3c2438adc95b30fe456c4ebb871a17043c487449d7300847028da29d373a6c3a247898f3e1e22569c5f715a53a966e983c88d5f002c35787069c3f008470f4e9b8f3e1e242e247658eee1d9422f4e77830a047a737c38d0e87002c3a187af0d4538f63d78e7682b7056c2b9800e9c43061406647878f5e1e1a70fce0b03a53716240838c93b3017c71e415b82b637124ebc9d90b72275a6e8ce1f0415022e2df85bd0115056e2b8869b0d3219940ad866294170fc42d646d5816a002c6e886d4941309bc0794a078b820f143ab878c940b14cc3464a038a72129a500cdad040d27fe227827701e927b621e8e6e93a31114285856e8bb31a5c2ec49b1889a03ca4c9c3070ce125ae2a083430d1a24ee2f786bc8eeb12f429b843f0add1bf60bf84d90eea1bf23d9c5ab06fd12be257812082db067403a850502d91eae34984ff0c0219ca238c5ed08e2119236dc5530db60482384c70903a11e96237810a8f370e8c34f869d0afe166a39ac3e300ca026236ec79b0f061b72378c2630876036a376c47f0dbf0edc1be46bf8bd21af62be85768d6f11fc084468f83320c1c2838e9b1d4918fe24d81188c3b0e941bd45f9834e003a2b1c7bb0a8f1e0c37843738bd215da1a7c57f0aed0d2635f86fc868f38842ed42c78afe0e8c1ca40d387460df2045c3670116158c1b986990d3e034c4c9817911e61a6c007814f1d12199a092c2291d45036611485ae81af0f841e840d381a61adc3d9869b0d321a7c50483070a0e1a3c33840d5860e141c0cc816c81a71a6434f81990d3a281c36f80d312d612e4164812081a7022c34c869d0d3e15ac1b9837101a624ec07b80390076168a069c6990d3a1a7c50380d3140a12b43bd86f50d362824283819901161a3c06b8347057a049408781271362149c2a9818301b2035450540d78f4a1a6434f869d140e034c50284ad01ae1dec39a86f50d36282418385070332022c347836706be0d542fc81270c7a1874092810f1362149c191855313fe0bcc09886ed02fa036450540d7869e1a6434e869f140e1a3c2fc863e81a71a6434f80d313da1e9434e8a070d1e044c09282bd0bf2040c1638a0281a71cd437a86df0d361a6434f8a09060e0664045869d140e1a3c2b5837306e2) (ReplayFast.packedGroup 6 0x3dae7b58f6f9ede0ff41ff8d589edf35941fc8d5c9edb0d0c2a081929ed730fc61c83f718753da61bf83d106f6130c2988509087e15ba765c52f1d953d9e36586d083f307e40e24f658b0e09140ed4f5d83da070a79ac6790cd53bee2438eae9dd313a47874ed383e6075a765c4bd13a13b1e1fe83c89d570f7c1d0856e9d4714fc2a085d29d0709b41858374871f0e3c2104e818ece116a73ac0570d6539b600d8021167939ae29b856e9ccf160c34186329c9301a41e8462b8c563c9271ec57b1cf138ae19082b71cd9386616185fb0c7925f612e85d8925725f403a8079125525f64be80771219385e13b80f69be712f4265811c9bcf05d40834dcf8ae616726e6c5ef1c55371e1f8837a95b317742bd8ad30682172a569c57b0bba173a567c50b0a1e1192565c09d013209bc07a4a678bba16c2045c08b14cd126e045849a9563022c71e4aa981163ba20b9c08b02e51236045848c9547022c76949d1811627423bac08b0ee92a6e0458e66952f022c73a473181161cc2549c08b1d0115be045856e86eb022c1ba4387890e0e1a30fc61f0b892a3e00f8388840f3b6c1034a8b93b6176253fc52d065e3a0a527c32f0cfd291e3de867e946313b40af4a2d88c213c2513c0a7014a1a6250ec5750cc605643324a1b81c2010a509c22b1c7d282e2ec86dd01b9279e0338ec693cb129415949e180c6277e0b7809c93af37bc22e493580ae02ca3d3c16f02191a7e77f80b48d370e6c1b8c3f9003e383c74c436780ba3b221afc2a71c3d056e02f8e17083d030e0f581c28117022c34f869b06e20d9c1af89df0b5e16b41f882290f4e0924123815b0186003a3d0c05f1c311bc607e8df28d33017c378415b82b61a7c34c85ca8f37077479a46f19df60f12364c237003a073a34ec8830b7221f22fbce890dba1bc22b5cdc70e29156e1ea841f80be0f12045c79b01150db60268eca824b013472440d980a21e12045cf5d02b61a7c34e869b0b3616741cd81dd01162b3c0928a9706da03642d6857706ee17bc54d8709090239ac56c436d81163d746f38acf024a2a5c1b68a4f0d3a1a7c0ad859d0ad6156c20f8dcf13ad0db655889e0824b1e9c34f869b06e20d9c7518a0b0451022e1b88367126a022c3d3812481171a7c0ad869d0b3624d41db86c90b3a07741cd869b0116286c2fb836d004208c41c48a270e8a014c3d0436d8d3e1a6c1b8836d06ce0d7c7228a1300be006c1c487450f431d4c1e283d50b5917de50d8f5d0d3e056c34e859b0b3a077436489351bce0edc04580d90ad6156c20f869b13ce27943d08e790bed286e7ae869f02b61a742cd859d03ba1b2449a8de7076e022c06c856b0ab6107c34d8eab13ce279473c8ad281171a7c34d808b07ee2a8c5478a1b145a00640e787030e223d7c10785ae93c32a2c3d049d78d3e1a6c1b8836d04020fc411285b4926b1a7c34d8a0a8eff06a474e46c98d3a1a7c0ad859d03ba166c1cd856b1eba156c6f3841f06e20d9c5658aa913c229fc4eb82290efe022c1198a471b9e373450e80cf0036004c01983890d921d2a3bfc3671bce27841b889d70452083c5548acb0d3a1a7c0ad859b073615ac7ae855b083e28c45498935143a006c7b18a470efe015c1c48ebf04113d8e0d48db894631a7434f815b0b3a0dc41b681c90f4208046e7877e93af379c4f08a7f15521a7c2b58f5d0ab6107c34d85b513ae085c1f88a3093af1a7c34c89d693c32aa4565869d0d3e056c2ce81dd0d361e9c54982310042073c38187110b5e083c1128f5f1461277e34f869b141603624edc70d0f89036634f869b06e20d9c0d380d893af277c4eb89da93bf022c34f869913be16ec4f04f6180ca0f9c1e74f5f80a208227aec15b0d3e1a642e64f5b81e603c413980469eb305e4189810a9eaf144c18681789eab0cfc0c94f538be613b42324f518e860e227a7c39b0b3d3bce07c8ef29e9b0ce47a5c2cf05653d2613480f69e8f0fdc1e24add95ba0a02779c2e71de5073611881cc95c703f45714f4585423c2a7a1c33505e53d062768f0e9e7f069c2bb4edb841e3b6a79ec30905e53cee14e81c494cf0c441328374946b16141ca4a33946a28cc1ba4a6594ce29941ba4e478486391a70dc1a71c353cde0ee8f3695c70a9c14041cd81fa0a9c0e687030e0a1c446eb820915c60a0279cc4a702313cde0e281c3050e083c140872104113cd614381c49e5f16047974a09803e2822799c0670bf13cc6243875c9e5f07b40eb4e599cb219fa766c20f1d993cb622489b09b4b03f402f8ec30e2a1c8c6d24f2b81f23692794c3d506fd3bee77d87588c7718ec3064e9187360df226ec57f0729126e24d8e91072e10fc1cb8f0f07561372793cdd70d5512362f9846508c6123426e4a058cd2199419e8a049e4b0b443284ef988123be2504c3f914113c8e3908282941328241c44f2181f20b9c6fc4f1f89a20f546e44f1d827e02d237ec5210df93c6e1d1837a9e3313442408f0e9e2f167c2cd8f1585b61942789c1ff0ca1138e1cd837a89bb1374271856e9e2311b41bf4f0f8be6119a0f8c1f103ad38f6031816f0f6a057c084810d05de0bc40cf8e3c9e1b16040f882a903b13c2e14382809e130fdc3528da89e0f0e6c1bc4f059c721172781c01b071508f62c0823d03df07bc0eb4f01863619a20b9c15f034205cc2b74eaf89ae))) (q (q (ReplayFast.packedGroup 6 0x261c1738ab48b2f0dac2b48a210ca215741ae8981130a262c2b885f3134a17743468667132216942cb49a58ad215741b5819f06ba068c4d2498b8aba0d744c549a58b3a166c0f683a3056628924c8c5a71f89262e335868d034e37f24c2c36b06ca0a7a4c0c09f033e06844c08985026e04fc4b685fd12dd26160cf81a1131617f44d381331309262e0cf81a11321260604f898113fa17f44f54981833e06844c585fd134a04d44c04987813e067c0d089ef135204d44c3489b85ce0a9c44d4a21941a0dac0d0836503460a7c08340cb8aba15b40654a0d834e24ea065c0d707c201a421383cc813f3d9c0cf81a102c2032c5108a6b034a28dc506809e946f067c0d0816101960fc45104a0d844a3f724bfc36b0ad23d9c328855d06ba15fc2cd85dd0b4e1a3433340cb833e06840b0836b06ca0dbc1ae80cb141a25fc2f985ef14ba29945368a3714b60df407e819f0342068c2348eb10ece045c08387251e89296e1bb81a10346042251bc481090e37dc52f4a0d833e06840b0836b06ca0dbc1ae81a3146e17cc52e8a6506f6380c5068a5789020462506c39b1d621d7c6d983a312d2297c7818a0c94ab121c76c4a378cd6032c0d4855d06ba28dc06581a912e528de71d868c92ff19a433581a90aba0d74767858b0b0e1a324b9c58b0aed032e065819f0342058452b8f6714d615e452a80d707c2012c1e68a5b07ea3fac7f440cb833e06840b08a571ece15a41b58a6300a6296c4b980cb078a1d443ac8db31b561ad44bf86991fda3b7411582311fb628dc534841b0bba15ec6e68a5f0ca200846d8497f841e085c52a81a7038607740fe8a0d0032073c115823114d217746fe89f90ca616ba065c19f034205845318a5b14ae25fc107821714aa0fd41b7835d019609242ee857b0b9616bc3298f3e81970fd40d2819f01962b4c51b83fd14d125fe0cf81a102c20fd47e380531ece29ac7f6870f1b5615e452a897f038607740fe81cf003228327e3c1a5033e08ac1178fc69fdb06940cf8edd041228dc11580ca92ff067c0d081611ece15a41b5836506de0d744bf85ab0b5219a42b885f30bde29745328a6d0ca20a9c2ce859b03ba0e6c1d18a5f090e1c224bfc1a707ea3fb24b9c19f034205845318a5b00a601bc1b2836f07aa3fac4b983f5077e25fc11481a71fdb0dec1d18a5f07ee29a42ee857b1bfa16b432985ca9fd7083c10b85b114aa165e0e1859706f525ce1ea8969141a296c52b806f06d606940d0836506de3fa452a82290402078c4b9807512393fa64b48a0d0032069c1bd839b0746297c1c487450e220824115823114d23f9e2ee8dfd13f2194c2d6497f834a0684497807512fd3f96176872f1fc71bec0bf4fe18bba172a7efc5f10dcd27e62ee89f886e7160c1b94fdd8af229527edc1a5033e00340d48a57018a08bc51b47918f223f66379817e9faf0dbc1ae82470b0e09327eac2630bb1158e38685da82d7158c0b54fd380ca0f9c1e84fd183fa01027e7c1fd03853f36320859a9f97121c1af4fc987fa08cc34c4fc7819628da7e2ce530b392a2e7538670949f2a2c33f49af8a5a293a3bcc77913571db4244498b833e06844d58135131526464c88133135d3f0e35d86a09f830aec7dfceef03053b261d18ec89f7b08c47794fbb87c63d841e88f7d15360dea77acfa900421d2c1c446a587ee0df41bf839b07aa1a9477a4edd80ae3b727dcc6e502852b1e11985c095072b1c1488a829f6f14340bc4fb5808e03d27d9c26f01ed3ec602a80f90d6511e623984790add3ebe07e8e949f5b38247658a349f57016c3594fa980421aca7d3c01b07193abe02e8eae9f4b0e5c21f83989f470c6413282289f4317bc335469f8d3e08327cfc3d1087a0f4a7b3c5eb0cea19a2714c3a5072d2b563ac83c8955b1c7c3b0828308ba0a1c234810c954f013400880d101663d9c03d4a2b9c5e275e29883d0800f001c517804b0342069471444eb8afe0e8c2cf44e389c60e22003ca2b09d6134455683f5154e11a41e58009000e0dec1cd838913ae1d1a553caad151b0f2c1bf4a2b9456012c521c1a9001d28ae4f28aad0796012c56a8a8d034a067c0d0804b148628ac0278a5f1576057417080c5033e068c004800704562a9c38049e586d6067c1ae81a3022e279408c4e938d063a4a7cec19f03460ac408b4a43945601345214f9983ba1682556c04b1c5d2a9e1508116946706940cf8411018d2896253811a89d72a9c0258a2500b60144556836b06ca0dbc1ae8a3309d62882556c1a503420f9c04c4a25954e2ab42758a5b009e28940d281a10e692b560d281a101312a9e0cf81a100962a9c56a805f14622ab256ac19f034228c456a4a2f945e3e6231fc19f034618fa553cf9d154e016c5314f9d80ba017c52d4f9b8c82183a517c05f00a228ba7ccca2500a62a9a375c16902fe1bcc3754f978c8216827cac2cf03b13e4e11281c6945b14242978a2c875b0eb41ca4f91803e0fe47374f8f859607127c6c047008212f4226856e9f17098c21d85d89f1312f42534f87814a0cac0c14f85803a005c59d4f8387c60dea7c0c223043a0dd2110c21b04420dd27bfc33d0a7218be317868c9efb01a420883ce9d5b161c75647b38cea199230ac7b30c293dee2c58e549ef3105c1e74f77855a076a7bac44d01e93dce0ec83390596022a7b8c7450711) (ReplayFast.packedGroup 6 0x340b18e3918e541d683a90779dd641ba83ac1a91512111425e856f0a7215d433190738cea41ba71cc79f1c720f1a838c00d02de057a837c1a9034e32dc2bc8d02a0db14e4335506b86fe3b2c232506987de0dfa833c57305a60b5c2d05065911222341c1888e9e2f15cc78b5063809a4072830c22f046e34d2703ce2d1c0d417e0358c62828f03ec0a34ae181f22b82562c32915893c1607d8f0489c301ac2704dbf80b236fa7c7c01f1f1d1c8607c87209d9f12ec7674797833a1e5a1a3c697068d29fe3488a7e92e706a44b9468f8d261a3a2ecc4310bb13f760358fdc9f5f01ac7d7505d8afe380a82dc57f1c512b962c48ae4a0b30b5414f505788d2042a7bdc1a91ef541561178e3ea0a70c2c17950518cea198a704c40f1c11413e1fa83cca09b16040d48e78a09716040f981d8a0930fd4569504783fa071256fc06908222b7a822c1a91d51408e8118f4ea08719d42d95041854e3bb281fc5dd0b3540f62bc8d36a07719d42d750338e8e1d2c6eb8e0d15c640cc6fc4ddf8042116c6ef838a9e9f00846d98dab07123d3c4fd465d87a619742e547a98f520f1a80dc5eb20352f766b48f6117b940e62438a0108b61d7c3b38dab0e4a40cc57150378e520bb281ac0210462081a819c28704f20714755c1dd1bd528062438eab1bf1081e500828705061c7438f8dab0e22081c0e74a01838a071c0ee820f1402073a7cdc5e91f3540c637981829ee716047b9502f8bd2190430649738bd225ca816c7070d9140ae33a85aca05301640268bd49f2f07747cb4dc189ae37027a7c1dd1e9d409e16682b2a04b0d0c34650238baa1702810c20f0b61407e00e8055203b1abc6f04fef8cea3fbc7b3501b8cea184a80cc2a71bc1405e00e8e74a02b08ac569501389e2027a808c0511711403e07a81f7130d403602e8055189d402e2bc8b749e0b135c78283c6a01308cc10644e1880610342b783e509c20f423b5c76b0915401e02f83c89dbf08c476f50058e0e0742801c5eb1aa540062f58d489fff0a8408d4adf872a2b7c1cc4f9180ae3e427fec711041e3caa7f8c7151fe13fee02c805317013fe63408ff583060d261a487c89efb016c11886b10e0e1c547fa4adf935a104456f8f7c9fef08c47fac2091db6073a7f9c6410c653fc63918ad09ee73cbc0f681c51ee6070a7f7c6631fdb0cdc3464f91803a3e421f9c0eb06e90fb61f683f29fd70ff46bf4fe989de3f4a7eec4ef07a1170e33c85c29fb7013c5c44b9d80a22e7222cc48108b13e463588f909fab0ff45034fcd9be21e8a6d3c2e71b4d3f1e19c8246878f01741e34fc589e219aa56ac05d07f23d1456a4dbf87f236fa390c2e71e561c846ec4f2b80b63caa707c3850f3d0f1670783c49f831d647a34dc587ea37127dec0410f56011a7ddc04d0d6127c64f881d09c6f007c71b83889f5f13bc1e94c8987fe32227d6c02100362cfa7c8c7151db93e3e11983ff1d753e1600f80550d613da633c85c49e8b007c7a24dff9bfe116a7a2c0550d653cae173820a94270a845094709854e1c22781c48707151d8e26b805d0ec53bee13483749df3121c1c643f387e615ba779c29f06260422767c4c1097a042404280429d930c2414f4eab9bc6116a735c33106e9399e1d480429c9b0f4c7cf8e6a9c8f0cf42e94e3b834606840834e2b84d203d2712c227043e0dd2378c4d705ce1bc21e3c4d7078d385e20783d31f5a0f3a701c3ab092a0e5a6eac5090a1e0f426e8c29115c536f6260810a87bb019420283dd079d36c626b805d1ba92b96252839695c3016c1738f271bb12b7e76583d295b709ac12347638ec61172504c05914112b4602d8f2a958b066c7e04aad81fa2ab23cbc6970f2d0d1e0ce8346956b01647c8469f80ae1a7a53fc19714fd2a9e02d8ef2893715fc24d417380c605ca350c3210d412a6602d8fbc950301947dd4a6d80ba3bea535c017154d29a617b8e2a94cb0e7c7554a639ed20f3a52fc0591b7916762bd859c932310f44c846dd84c61b722ecc2570bb128de1668f8e94570f845154a3380be37421b6c01106d928962be8fcc9443007c7c24a1f8bde38924fec5ef1ccd27ee01081ce93df161c72349eb8b0a3be23bdc5070ef526b60348a32875b15fc1d6462b897e18aa4d4c44f1c2d269e22180f2934b06a4726459d8bba16724c8c43f06f51b7621d80db0dba3f524c7c58b0562076a4c5c265048d261e11281c28d430bdc15b86a08bb316f42ec41d584ce0ce40ea82469303141c339409f9ece027a1a3c26308760d1a4bfc4f90cdd165e2d4837a819711bc1be409f813e1574510835d0be619ac346836b0ad219441b7857b0bba37f42ce859b076e39a204fc597158a288404f836506de2b7c4c08a81019625fc4c384d715b63f4c114497f874625fa4c3cadf15ca027c2b4855d033e068456884a7090e263c4fd81331359032e2cb8adf14422b941b585690ca2027c065857b0bba166c2d883b707460f8450f8ad115b6004c00d8487130b017426b8fae8197165c56f8a2115ca027c2ae835d0d1a2b84335857101962b6c02e8ec915a20fdc77d40cb87c23c6c0654981813e165c5628a2115ca0dac2b4865106ba262c2b889850bba16740f68980930b0dac2b48651131615c42ae835d0d1a199c4c281ed0b3a169c0e14985958a2b9404f836b06ba26061598a99054e)) (q (ReplayFast.packedGroup 6 0xa6e07583f305360dd238fc195150e049c38f8a71033606640ce8a23002a379c143829b05020dd43918e49147a0394482810511f5392600e8fba9bcf049c4b7c47f02151e9618b837504da1e9238fcf811c3507060e0850d88d21b7a0facfb90ec107ae2bc8ab283832acc0cd819d032e2a7409381eb050e0a440838a7103ea23f42fc81c10a1a019c04287ab01e60fa41bd41f595662a7409381eb050e041c1488a71146e065419d896f008207d438f496f820e06540e0871f86ea0c5c0e341c184de09cc0e043f39bce0fca0f5c2a1153a119455580fd024e07ac54382810e4637c4758845d09021c7c4b78ab88e3f04641508a9d01fa0a0438e8dab0da6066c0cc819d032e1c7c47d87ed001e02dc0258a3d003a378405780b1155e08ac1fa858307322a841fc8aa500d63db42e9471f89a20a8454e80fd0502375c156871f1d8a05bc0a48a3d1446007402686ab002a17e4538471f89a2296426b8aa50bde19a4335851906363db40bc83f11c910ab60a582a9861a39020f5c46515560a8415482b1055a2ae454e8ab3024e07ac38f8971890225be243905b15411c7e07e871f1d6107ae0ca846902160424189829f06ea07ac06187a584de010238fc1950ece1c9414082911ee629c22fdc39b1dd5119623281270f491436083810b033606740cb88fd02320214315872d063617ea232c19b0332065c23281270a1a041449e81151e8114367a98465850e2a740cc819d032e0a8452c80f90a1a040c07f846509a21c7c0a1804f00aa3b445118a3d01c21f3238fc6e50e3e0a02286ca9d14b203e4143819b0332065c150850d0fda24f4768811505021c8c374814309a23c3a286c105062611942868fb712de045429a84631cf615d4032800e92df066c0ce81970fde23f44afc085001d11962f984648bf706640cb895f020225b44b885fb12dd257e0cd819712be255a768c04f00aa3a365118e6b9b7228f2682c32b030134061658e6a959f0b9c7918f2a951303ec3584a258462073a4fbc6751ece1994299850909e127ce17387150e463cac0dc828293e33c8402d8f268487090c7bb48e381fa00447c848dd8a563f8c1aa479d838e070c14381dd13e11cb6083810b0a2605e2384c4870e1119b61d7859e88e73754239464d8e1a1cb2321c3f51c5d18ee17b863a8c8314640bc463b857e1cca319c27701e5184619c826b06e914562f6846d08c511ce25d8e4c852f11cc14b44678a1212ec297856e852f119c0d48a89052e14542978611075e0df2310c4430729184e835837c8a2b0a5c23381a9151215cc309851519f63e94308ce710add145628a83f50c2206a467c857508c633fc07e846709a241bc2b986211a0a121c700801b024e2cda310c6410c6640ba28ac1a90c260a5c2338a890a2a27441bf4515835215d42318cff0ae60e6467d846709a233e407e862108be121c68286110a2a41bc83282d50c8228942d08275024e39a2310c1a90aea118c67f8573073233ec3af879d0a2a33e407e87670e4a0a0c14082a10c42389c8374621835215d42318cff08ce41bc68284870c8619e431086550c75190e28a888f05c241bc2ba88e70c36238c30386648c2706a467c857508c633fc07e851508ce13442b985310a6a0e6467d86431a0a121c309811e8c8715cc23385330aea3fcc837461188ce184429a81188c27117c15089f28c23119c084850d035215d4231810b052e41bc544800d0ae615bc30886070c26190c1e789d1088e166a321c573087e11042cd461388ce143432184f08c2306a4544829708ce0424286856f20ee274422585ac852f41bc14b84bd1dd50a5e83785750c1e0a5c308860d08ce15cc30986338caa18ca321c14d0231184e0d481291d19184683781a9097e190c326460f9da2184228ac1a9034e32dc143846720de2a242ba85731dd611fc308861306fe132476589d10b5616941f085310a66172c67e83991a0233ec1fb81b910c9119e233837f08e711fc8374467a0de06a454485750a2a119c67f89f70c1e23746828acf19fa11cc83990790ade1114336907d0c0a0df283ec1a9151214542ba846719fe237423989f71a0a2b3c67e907320f215bc83dc447088a26f2839c1a90a2a15d446e811f02320b3c159833d20e541e60d485730a7e063c1cc8c1b19f60fe424388cc88e711cc8374acf8a2a23748378acf08e719242b98473023a37cc095c12b025a41d62d08f9f8b3609d47344acf801a0f4c7cf8515035215d446e89f715122b3c2b7853f023e046416782b320e70cc43354473a0de06a42ba84730c220b2c159812906760462239c47320dd193632684cd1d1b047408c8e3986760aca46ed06f0ae615d428a8ff320e6183c4fb81a90aea14542338cff20de2a2447288eb08aa2374342866d08ee15ba336c8e5035215cc222843d1f4a230c33688d2959f3e7c74583d28cdb0e0c67d460f8cda15d4334866d035215d4331833713ee14548378e39159e0acc16582d10c1d2b3e19b906f0aea047c08e8541159e06a45448573099a0b742b78445088e167c74185ae9c7319b42ba86630a2a41bc2b98e2720de15d43148e8c959f183c081860c93ef143c834451587aa06a42ba90750a2e143c567851513ee0f7c67e49f78aea41bc3098287035233e467f80fd0902003471c82e105061c8c6f8879f18e627dc0af4e398352) (ReplayFast.packedGroup 6 0x6fc2a5806703f10d46033815e849b160479f41f98c62067c0d0854b02ba07e40af41bf8a9a18c47978fd706de0d74126854d0c6206fc0ea854d06a20dac2b4871f8ca216720dfc1bf03b11c2e36286a28c631534316c36b033e0d740d1811702320acc31686311e7d1b8e1ea8a328ce73b74330cdad1dd918ce0af82f28acb00840cf81a31b6636ac1c68da309023ffa2a5c55d06ca15941ae854a8b6b067c0d08a308a9b06940d0836506de08a42a68dc706fe026400683a3127615a42ae819f0346046423784a68ad70edc6e345518ad608222a7c2010b3d15361b7836507e208a22a5c2f320250e4e6df8aba86a30a7471d41bf837e38ea1a5c22f13f505ce2b4855d033e0d942b6835d013e05cc17942ad84620fdc34c41f98cc215a42ae819f03420d941ae81a3134a0bcc5188f9d1e71076e23a847b0add055e0ab81db067e0dd20e0c1c51d06071a0cac4c91e49055e0ec826703b5055626084c708c503de13980f682a316040ed414f984230941fb8c1e81cb12ec288856e81c314a434882630b72396a061c3bf09ee1cec3b884da81771b8c3e440b78aa20d4c1a5854b0b72293a043c5dd0af6167a01ec127017602dc0cc819b032e24f408a894b06761fb40ce88fb001e00f449f826f010e03cc4d387ab0ab211244a48393128a064c4a3838300d6055c56483bf129900f60cd819901761fb40cb893d038202dc007819d11f6030c226803d01e60d8c13489410406250c0aa8e40807b06640cd819d017623ec061803d0fda065c49e81c1016e003c025833b05423a7404480651eda064c4a3894f0a6a14fc4a68949077e291453080e1157a0b9c07c8e3e81c308ac2df822f15ae2a442c381d68187066c0cc80bb0fda065c49e81c1016e04544a5800f033a23ec4a2804704e607544a0820312863a142ac85350a7e03cc4a68949072602240328383128e0efc56440b78332066c05d87ed033a23ec0cb893d016e003a05dc0c30676038405d8313032a0b2c1ba815101ca07e40a4834d04de0704156814f0c6507e60c9855502f105460e080c3055a0cec189819505960dd40a7819b033a1e94020826706a102ee0a780c30382066c0ce81f90a9a06a40a8830d0a9e16d42a78151061a02ea2a7c151061a0d8c0fc814f01c2030c19d81c10336067433981d506a203cc2ac854f0292064a339c14f01c23ef22a6c14f01c2030c2a68673030a1cb2339c54d03f2053c06181c10336067418680bb0f9616d61a880c1001d02ee0fc814f018602ec0e0454d83f2053c07081c1033606740a88363061a0c6c7e38351053603cc22485b482a3030c38581f9029e038419d81c103360654339872d06ea05240a8854d04d2099c020470b83f2053c07080c303820da41668fbd0ce6010405dc0bb016e18ce0cd854f82a215362a6800e86a3240447f8203120507e60a780e101860cec0ca83170f4a0da40fc8228829f043c06140e18186043c0cd819d029e038403087cb001d053e06181c10336053c047808501d60ab40a8800f14861fcc7e383508a9b1fcc1a8c2030fe905463fd800e829f030c19d81c1033606540ce871f008223fc0ea890104060ab448140c3829e05bc061414f833a065c0cd812711fa030c0a8814f12a609bc1a8854d12b63ccc3d5435183fa05420a7c1970336049c3f780c30382153c0a7895906a21da22a7c20f03860546061817102a10d4674781d482a3030c093819703361fbc0a781c10186049c0cb819b06a211944a9819d11fa1fbc0ca8959040625541a682cd0a9a256c3d581511d2d15361cd804688cb0c5c1144351833a065c0cd812711fa0704137826912a6255410189590186065c0cd81270fde053a1a6c3391df50796137822882a3054400740c3818607941a6819d032e1f3c00741e58186065c0cd87ef001d030e06181c1033606540ce819700c2079409388fd01ca02e44aa820312b20c34680863285271edc393829283cb030c030819b033a065c1a888fd12260c5c0f24351818601840ca80e506a20c5c1148e8702f228dc28c8a9306ea0cf433343518336065c4a9834d807639f2154c82b001d030e09380c283cb06740cb817901fe040428c8915122e246c300854f0a9a0d3423240c3833606740cb88fd01860c5c04789070ac205e2061c19d032e066c47e81c10aa20d4c1a8834b0a960654011895305522564101895503aa0ce4134824d048e25442db81c901860dd41898957035a079438587c30f2a19fc4be89630b922572061c1970336254c0e082cb0186255c0d68a5305ce29d24afc30d05e5241e04789b08ed3080c4aa471f80820b343d24673829618ce7ab810a88d70a6c2d141f9859607e2232c46b0ed219ca0a1c4d702850fce22485b08537113c31941c1824e119455581c1053611a40cd8199033a065c150810b050e0a745388a9d01fa0a0439186cf0e3e1fbc47e800f07e6012c51180151e5201f238fc4651556070414d846906760424775837f07620ed40cd8195033a145c2b781891eb202443e5871e920b0074724900485370704093896f05422a742328aab05362ae407e828705021c8c6f889711d611c7e0cd819d032e23f40078e9d1b72019452c8193154a14d426b890687e7066c0cc81970fde257c49e429b83821194555819b032a067415082b105560abc54e80fd024e1c7c14d847f1209)))) (q (q (ReplayFast.packedGroup 6 0x4bc084451384da39a226fd061187d05de26f83d081ab069c06a85170a3216b42d9827102ee11920a2c7150dd20512216c1a704da10b2288c1a7085b0c2c1144401885a0efc200426583520994124450986160bcc1ad822881ab03542b0855503b60432279c0fd0505035606a9068807f00fc734447d80e601d443142fd8ae6167a090c1a7024103560d3850f0a2203540378915062204862d682710451035623e81a70206142428985110a1e00346ea85b30b5a0c44728827106b20ad416b822901320bf4279812101aa2002279c8f501ab03542a387bb0ef504860cc85610aaa15d400686950972048446488eb0cc619a4179813102be030c48d88d28243035409086ee85fb15842aa84f30aea003440b881d101e1fb440d8693033612e448b87b70ce20bf440582f30262057c33180c31022246e05e85c70849030e28f842d0185245e25c81218dc2048248ac50f0a2216ca489c3351e79242e2378006920f14c42a54903801a38c2480c05f00a22eea47fc127023123f6582806115e1188629b837b087a18b22f6c5ed08da001a1f5c37b07d618b21d4c4bb094d0cee29f80bd08863db40c98f5506ae0d641ad833b01ea03cc4f483a900ca27e42124473803a08bc34f43a9888603d407984730bf20ea2239c44301e603d4093842108e6119c54643a9824e0ea40bb8107021211f414f447388e60f4404881088753049c24a800f0a9615cc1d486211ccd1fee07e810702120a1c23489f4800f001c231469b86fe0df41ea869a8f4b382c4fd4613887e112c74943dd87ba137c2a54007800e184a1a6c0070699076e00381da81cb001c0724611800e1842239c00708e51e560038e4c88cf001c23341c1800e07020abc00702ad0fb600383ec8eeb001c7b944e1800e13823aac0071c2d1d3e0038e2488f3001c23c4743800e2a02110c00704411cd60038f808e63001c7c64727800e3b2a385c0071d0519860038a648c7f001c531408b800e022a24dc007093518b60038aa8891b001c24645b5800e2a8a2d1c00713a115be00387748adb001c54d4565800e3a2a2aec0070e61152e003856e86eb001c1ba44fb87b20dea208c4111c5d115e0498fb28793070c0e2837b06fa16a42cf85a30afa131430482d70ca10e4e3c4871107fe08cc56382090baa40821b7c06914550db602c83f906d7007c3a18a8e86cb121c52f435d8d661d641e480ad03d90d4610b8124849b01a47bc41ed8d6236d20dfce070d4d069622e838908d23c1a0d1c01f0d61009e01381ce83431c2c019419f83c605ce3d681d0826b008435789fa813f0ff46e0400783da001c04f81731451027e1b28007013e0d7409a82f3033e06841a8413583da28fc2da856508ae06fc003836b034a067c0d0836506de0d7431f82470402068c7228a1714e6078c06889251216244448f891d09f60c0c09a8521046a1baa0d1c36f0aca0dac2da863f04020d74123862d08ae01bc51781bf000e027c17081a5034609345378a0f0a9608bc0688a7b123e240401783a3126109360d2819f0342085c10587150d9e0934508822f1252267c4bd8075144d093610b855d034a067c2b681a301a20e4c1b6891311fe247405683d5049a00bc21083a30ff518fe2da862d08ae01bc5178565037e001c04f82e103da15740d2856d03522a7c53b8a19042e005c068820b125e1c3c38a86d30d9e0db41ea83bf049a02cc212822b1fcd18b622b81ed157d16d61db89028ad3085c4ec456588ae06fc7ae862c8a970fe41178e150aca1c3a22cc0d11265115e003809f033e06841b2835d05e61e940af439381a2085c494407f8cc23852003c4d103da067c0d1845909de2afc00385b5147e0e4c08c400783da11642778abf037e2a7c268819f03462b04003854b1b921d546f7807f14b60df42348a5708ad01fe03f81c28a97070c1ea807f92c20dea003c45909de07b455f81bf153e07b453b836b034a06841b28e651452005410b800707aa16cc33a829f1c75001e00384d103da06940cf8dc90e9e1d6436586b500fe08241158569000e13446e487590d6a08243a786cb034a067c0d18a3f06da289c50c80a913423ad44f689a2872712040f6863f072511660d281a10f2a152c39a81ed145229743ca8ac101f6152c54f84d1034a067c0d081a30e4e2aec4d68eb5147e286400b80111f561d9c084811908d21162393c1ed1452241c53b88fd00221c9a47ec1ed14ba2b0407d854b0342068c08488fd08d228fc22e8f450ecd241e1b2836b0342068c0d58e3b1c960422393c727143116d603385b4920706940d1804291fb06940cf836f06ba411403480c7018a105c12447fb834a0684495898d127201cc4ee47f3845e2a9a3d2c36506ba01ac17941ed83da1e560d081a308de04223b4c3e106f516360d48e4283db0dac2c683651c760a7c50681ec8d531aa4059472d8b52167a393c1a503463f4235bcdd900263c9a318c3f7078916360d181a10d6d15a603380c483db07b41c085690aba067c0d18f3883db07b40d081a3021238ec234828701fa067c0d1811702320a8424089f483f33c9c14141ed959a27940fc858d0ad20dac0d08365034638ec084847f0ca20a7c1d181ed0b4115361d18ae4849b06940d0892d00f2243a0dfc631037e162c2a685ef1e7d07e60cf81a3094a04620dfc1bf0be618c4126854c837f) (q (ReplayFast.packedGroup 6 0xcac01744b780c601840c94123805a0aec25b8122909309a4079481d8b5a3e8c2d847fd8af2357a3fcc2a71da91d5648187548e170cc438547f7883e017c6e947dd860e2602350c3b306f9192e30c867c8c0b181432844b386c2192a0c8c4b3032119b622a851d0ef1115e224845685bb133416e86508c9f189c773464b86c60c5418c81c70401191e07e80fb192116e607e80fb192d15b671780d70ada1da22acc3f704621e8228cc05f1b5d03de22180f6893f03ec74a42d187fe08dc354402585a20b744928024851f132421f854a84f7245c2a54025804a03542b982db0c9e24742a5425f90ee23442dd88d483cf00341e988cf11223daa012c0251235011e24f8398805f3a7c0c140258d420b5c16e8047004a1fdc28c802f0fae1134444404785b615cc12f8047089e167a023c2dd05ae0b6c02381e704be0b4444286a103520da41ac855904f6092212fc2dd05ae0b6c02381e705a2221421586a1089a112c3eb889304be0a3c2acc7d7111a06a4006886f0192072c0548b02851f06a41b483591b42092405085b71415011e020844d008d00961d7802505b609ee2b985e10b3d00ae3fa802b0fa9053e6048579184d009616e82db0d420da41ac81a904920b442dc828f052e1564325800d034e191c34687dd0736113422283a701920f3c33687cb114a1fac3ea80251ed6053c2df827904f6015c69486b7198119b60d4802b0ffa19b43fa47dd835200342b9859f072a113c22387dd01920f3c3fe87f50f9619b6054814e8b731fe444e802b089a1f62147c81d039600bc0158875089a1f520f3c5590d42192c0d481a706b20a3c33686470d1a16e40e581e68cdb15cc16d85e10cd9079e0d4836906b2079c4418849049116e616881e711550a3e59c8b4305222c9a0f3c6910c96069c35081a905a20b7415a836906b2212412488b70b7221dc45087fd064e09540e5819b16722d0c14781e68b7316fc2dc85e510f921262b985e10b951a8632580d50352069c16d82d705a20b741b48359108a2124323891f117e213c48d8559023a1a8439882490d1a210c42e85bf116f2ccc45b8b5a9253152c492c817023922fe48f82db0ae60b4416e891d117d247e16882dd097e047248ec43f122f11042cf48b785222de2424c64705b60b743f8891b116e213c2ac864f05ae211416888470c9606a42b9836906b21a84124868d108621742df88490b3e212c22789169093210c42781a9001a113422283a70fa203241e780a91ed630941538c5c8d431fc40cd88470ae60d841ac85b70bc2173c42b8f171b42045c34b844d030a1f4417982631f16212438686a092370b74168811d0c9e0b7416880d5102e152a45fc0d50a9614fc08b48b7888610fc3e8802d1095229645f844d0fc12246452889104f222da48bc02d0fa11f76015802f0fb9245629c866291eb210c0d6885e913b211c017889c91d714ec25348c9901a20541c188108dd70bec09986ea903b1fc40e587f4902f14ec08b480185ca14b4400480b8352409a400c2e7069305fc1a4867c8e8f1a5c13087328933149c29688e6832317fc161863c82e705cc298855901aa155c2b2853f0a6e06a40c8818b823e04641988f4a82e705cc0c7818b02e6003433880cc832315d4335418b801a05cc29d80cd018e09a429c852f0aea06a42b9866b06663f8412441738aea06a42b981730a5e14e40c587470495062e0b9818b0322128462641918ae605cc29c85d303160594117887707fa12846c34173831605942b98399189a08bc0c8887707fa05cc6c3418b831612640d4824b0aea15cc29785390e8f172c1358247066619aa24cc18b032306a41258573100215040c88adb0b950e7e2bc8c5e831705942b9818b045e08c462e85d31d4614e4374418b8ae621dc1fc83f718ba05ce34385d282cb06a414b839f119237dc6a1816502e630dc1fc84991aaa092c11b887682e7205c0b983b716a505ce0508165052e0e7c4648df71a86008469c881d1aa203f440b839b034e334c0098173191a017477a83f7031e1ba20b9c1a719a6004c14b81e3001a062c40580c7019e05ca0b2c297073e23246fb8d43004234e440e8d5101fa205c1cd800d07ea14c429f83890e8a1d1c3a98dd71b82323447a816506da0b8461b880b0509232640b80d511920ebc2a548c98766205a1cfc81d102e035425e88c90a960e7c7c448c9890220746a8881707360a5c464879f0ebe36cc47548c98a7614bc2408d39103a354407e881707360a5c64688c9186e016400e88f50d661d2c475c75d11d523d60d38cd3002a41c45e848c9801a14ec2978c8d02ca0b8440b80d50ade120440e8d51073634e40d38cd3052e033411588c911d712846a148c98eba1d1c3a58dd71c1a13cc0da89fa903b15d44854817834e334c775868090170a8473b4801835215cc08c8671023e174c167833d05651a062bc8d56893315cc34385d30456200446785b70a3634e414b85730b962354135880b090214ec70f8831054a1a043e384990df6354426b817e901706a42a1833f031e091a400c5730a6614bc29a86710ba51fb613382468f7712fc81f46ef81aa15cc1cb8a350a6e1026204854a8dd306a400685730232047c33882cf019a0acc7238c5c8ce306a408c8f4d023d15860f180130269151e10b80151c223d7a28cc02d005622242cc8844825f) (ReplayFast.packedGroup 6 0x7ae29c80c0833f111c2a5414987aa138a0a1c57916a103062f590508163242c2ba86b8810b15ec7f0408386de01a423c84071c5d011e2c48046806b10fc22680c6806300c4550803509362aaa03ec5f3121500f60938116806300c401e86de806300d45558031144601ee237803787e20dfa018ca15006e0024002801b033606640ce807b073600c436386cd00fa0f5401e837e80f70df401ec03508de2aaa01bc035155611bc01a8aab006e288c6fa837d06fe2a941cd83d506e2001c51e40378036066c0ce801106fa0e6c01886c50d861a8c3a0804b00a60e243218aa4800f36e42ba8006806b00d449f8aa1006e2a1c0108a9d007a069c5388ed900f600541f88a2280f724fc5508035006e2a1c54e8021007a3b6406a85750ae6066c0ce807b073611143ae87410e961b0c70680310c4628546f98127125101ee01e81a700f500f60078a9d01fa00dc5438035127e2a84229804b018229640fa8aa500ca01a451e808507fe0fd4557803d142a020c23480b0807b00f44f48127022e14ec7b68f550ba617442c1829b1f12010a060c04b006e2a1c01a893f15423a3c35c8a3d154a0fe404240b1927e2a8401b8a87006a28f40588059009a2a945118ddf07363e0a058c93f154200dc5438035010a0fd41fc8aa51ec2288c0088fa91d01020e50a80b100b2013404140b1806a24fc5508143010a00441fc8082810b00840ce8197016238d41c64037953a021407e904b018206a4007804b142a00dc0a1c93f1542006c0cd819d0d461b147488030810b03040d4800f009600d449f8aa1033a065c150803d142a2a7400d80fd02860a1c085810d0226043c48c80851446004474887be828703f449f8aa1003600dc76a40c18352003c025893f154211fc559877514e20304150803d142a2a7400d801301fa046e1488ed48183046c3ba8a7108fe2acc23a81a9001e00d449f84530332065c06081010292050c4b64149833204444c1814385222a72060c107023a045c0a488eb0182263a08dc035033606640ce8197020604144a588fb127a14ec0ed80bd889a11241bd4083944637d45524035927e2a842408487157200d4158858b010629c42bc897b1565020e3ba8034806f004c3ba8a70806b00d401b807b94e23bac0f54037890200dc01e89e8806f00d41be837b07aa24fc5508a870902285401b807b0386071c081811b020a066c0cc819d11f625142248273070603d405e894880f728541be837b0a1e050c49f8aa10902066c0cc819d032e115c03d88fb121224341c1890f132214fc263854a80f7083c1ea8737012a39dc5118125147900de0a181a7127e2a840108487157206640ce82a1055e0aac54e879d041e08845118011024a020c51e86cd1d1e1a9c0278a58806b24fc5508a87004206741cd8035054200f450a8a9d033e106403d80fd14e2077436b81c51bae3c2a01ac3b7073624fc5508a870042066c0ce8a15006a1b443618037006207740f1801114e2261c5114035942a0e6c49f8aa1150e00840cd819d032e01ec01a86c7006e00c40f181cb0006004453880af1446069c735407b927e2a84010819b033a067c53881a7028610640ee81c5050e2a74140871d0e4636cc362838900620fd4008807b1d191066010819b033a1bfc6f5419f8026067a01ac6e507362a1c01a8a15127e2a84010819b033a065c0f181cb14e2069c20c8031000600440578e8c883328540f18a71127e1064550414381fa2a7201aca15073624fc55080210336067401a86c50d861d041c483f5096e29c40098143154a38bc025806b0d4603ec52c4143927e2a842408199032e0fe451e8e7714b203ec02e8142896f24fc55080210736066c50a819d006a10662438ab90afa2a7407e893f1542121c55c80210bde120449f8aa1090e2ae43628a150c7212042fc811f00960d0c2a086a3096e00445114409883210224bece290c420e5201bc037000200d237fc6ff006907d602e80fb0332065c26b81f50f3d25ee2f48e26817f110c05f49718afa3e5a367c48708b501ee3a486cf12e20fe45528199033a070c7b0820f14460134008807a92e306740cb80b1151e0164026839b154a3e0c5114623807a285415081d103c63cfc53845ff81fa121c311838d1bfe17fc56e496f9d26174c1358fc692c70b9c3d0424184823dda4aec9ff07e603d24adc1f7038525662f98dfc92af017c02d8b9c92ab159c72e48498e921d5c50441f383e621224a9c0591d8d25460bd8481023d01c603880b2929f0bdc13c8a690c3b1cac175460184b20bfc1aa43018a6210f42a542938c020a4c18044c9899219421d6d05b0dbe18741d684bb0a1e14dc4c8854a929b11a41ea8f04909316040eb83b712d201142248a430172022442449478b0622424a1c057201125061fc8a8e927f37dc16383a30c4124e677b83ff1d7e2a3a05fc0bf1c5524c67e98f610a620f9c3b4899106fe130c738854a925f08c47af44a185960acc1ab829e872316141ca8391074212842a5492d87c20932495c37b06fa10f40ed491f824e23fc021818f01ce076a48ec2a11d55030629d80c11ea9246e779810a922f0d8c1b4829e920711bc7a948cf9eb2042245fc2691ee9192e292864a916f09d41668374913b3cfc11448918d06173236dc19b0a021b6a444c52d015a16fc7fc45d985b20802017c5d9015a))) (q (q (ReplayFast.packedGroup 6 0x18444368883019a138c05682031815066646a819703523a4c47987470de6060c05080ad0496220a0b4c0b7007e15cc73180250aea18e40068199117a235440f831b06ea22dc13682671d26097c4368883019a02b40b44199893215cc2ba8639004a185c197836f0f8a1f1c38686fb030602840ea875d06360dd445b825104e6097c2eb87e5014e234205bc1a70ae6398c01f8371004a15d431c8617001a0aa441a883f100620c441383250a4a0c6c33e83750f7a02dc41088b704da099c1398e931046033412f88250f9e02a40b4c203186502de1288691064a18ec0ce80b70f9e09dc41c41538ae615d431c8e63023200fc32d81a706e2185c00681670332054c17a8691057614940b4830b05520c9433e87bd05f60432185c617035215cc197836f02661f1c45886fb096e060c43980a112de092a17dc1030b32164c41388211072098431d41698c2e0aec2928153001a0d2415482fb064a19f43e08e2302d21414280882f06ee20ca17ac617007e196c0a9883f11aa196c45e81330646239c293817f0df21c342b98e63004a19dc1ba82510b2610c4479415382a6239c41f88bd11aa2314293832302660e0c255817f0527122c3b686f682a70c2c15d8153115a0a4c41642bb906a22d4149c1330691054e00684ab02a60aa441883250706162433e415389560d241b781330f8622c43b68383091500fe2b98e630aea18e430b80d50cca198c1988119099a0aec180803f02a60a4c18584b105ea230c472883d11a612ac1c1858906dd12c6401881506162324406836f095616220a9c15312bd0c2e2a2830a85eb00fc2b980d50aea198c73186390cca0cc408c84cd05760c0430b850705260bd4185c5490a4a14a418588c085eb15cc73185750cca198c31c83310232133415d80d506020a4c2838307033200fc348861705ea0dbc54587c085eb20d441884b110590a4e2d184e720a6164c2d7403f8ae603542ba86631cc618e401286650662046426682bb0602185c473883f11f2235429381970d2613fc179905306c60bd4184830d10da226440f85070962231401f885d057e06b4149837711bd12c62558383085e12c227fc69301aa0c0446a84e702a6168c2a5881f118a10ac28384ab070612c63b58738886f20bc465834989320cbc1a4425f84be0c4634e85bf0b7a23ca185c8cd106223542558a7e857715cc73180250aea199431c8331057616ca067c0cf08861134452882d118a12dc43a42d7834e3b22162c40b0a950aee185874f0241079634b869511dd048e006842713ae093a017c1230bd619d43068593005d05661a083330cc9048e21b8597005d025629a833502b2064a045c5391fd900be2f586750c1a00bc2bb858f1dd500be33a85ad0bd61834324902f0576048c80d8437012a00bc18882d70bea15cc00681a90a46167c222854b0a360d4c0458ad303ca032448682c511a623c43f488a9110202a4257c1cb0b7a30920f2c1a7012607921a9c6690a661992162c3530f721c3416287e11d122342162c3530f721c343db86e1058a12bc1308430895f206447087e511b606642198780858b1cdc07f85b504a210c43ff88e1058a12ba218c4310bb50d4e4bf84ff0fba23644448812812b192433a85ad05ae17ac2fa85910aba15dc72b806f01260fb404a868b0cca022c258868f10121f344088353103112c646988f10fd222041a9c0a90bed0aee2f580d51bfa142a091c43d06021594060402f8bd619d43068649205e16b480d843706220b5c2fa83530a4615dc1a78dfd0b02163c486850b0ac61994060808b11121b942158449005e044419a837504a2048c33789cd13aa270c4dd897912ce1a4425882bb139214a436d466f89fe1f744bb41238f6e1ee4370870d0bb627044b28927024626e22b1c77d0e3a14e4501854b1ea610ac2248737005f00bc2a285630f263a9c33789c90a5626722b1c5630a56248c74489c68ac7266c3bb8994805f00bc4ba89bf1246271c4e289c90a0e12c43cb402f8e76158c4e789b7005e267239dc999136a00bc4e54563921e13fc39d87b109621bcc4cb89b31f0e2482291c6750b5a15cc06a859f088a1c9c0f5854a86a717ac33a860d0bea3bac2c78577109e214c42d885110ae10c4291878109fe0d4c2b187b8921f065c0ce89108a1717ac285490d940a242619882b281170ccc04548fb81f22b3a444c1530e6d1eee05681828f0312a439d475d903e202425b881089ff13fc337473b8d2613fc39d47418a5a3fe239dc73b1d4e19ba285c5550a163fba38ec34101151bfe2ee868c8dcb142c297854a886f19d42d785eb0c1a164c1be41fd84ba10dc2ed4049876e1b7c82381fd00911b5e1f08e730ed11b461fe8f1d12a518fe1f0863e8093040c02445f980ca17e2366c0210c851b1e1178edd003a38721e4c1fd076e0f22362c01b00221ac2330c16f1cc9190e5128dad125d074615381d08b8315fc1d1859b098a034a206c3ff0d9208dc38187890b81100e206840303b624ac330837e87270ffc00f804b0ed20f841cd83931ee1188e09380428c0f121c70045d180263b5a2c4c7c30eda122a2c1c19d0f010dc618a83708a1f22644468827096e21ba271c8f5035a208c4368865096f0cac44444578d22396220cc691064a291c31d437185ae181c14f436f865e19f2155c3cf09ca0a3a0fac4bd0f75) (ReplayFast.packedGroup 6 0x4c47f8b448553035400681a71cf6057415d816f176600441548b3485770054009816f15fe0aa61bf837d076a168a147c57508c603540d4800d034e349c6c78cf302e639ec0ae828f002a05bc5f9428f8aea118c02f81a91a4e05cc268837f06fa0f542d18dc907421d647d48d8282cb003431f40ab89320b9c02d88bd050a0cbc1b787230ce21f1c35888730df602ac0c1413d8aea19ac0cc8463019e126401f81a902ca35446a580fd09de3234338811f02320b3c1598357051e04f418f88b5117a22cc142836f09521c8c3e187c70eda1bec2458f85030504f60b28d4b09de3234006813d055230dc54680cc85530a3c0b28d4b09ca13bc0d38cd3052e15d400e8ed50d460a1c1488dab1aae3784307810d1aaa0f747db428f82ca352c0d38cd3002a37d45e84199823e15d40cc866b09a219940b68469019e00fc0d481a70ce2046416784c705661814091831f051e03e415482bb02ca334c6a18d4b00423ba46a8845d0ebe1d9c6d587251bd60a0414281b3027a1aca15dc2e7055722f44398231045e1d02154c1a9034e33142bc86751a590a3e24c81970352069c1a4817f11ce220c45e88f70dea1bdc3798695095a1cac730876d091203f422e87670e4a0a0417b82c30e660bb431e822d052233120ccc03f01b9064602b905483170a24146845682db0a8408f412381aa15cc7d289070731033e0678833107e1a4441a8525007e15d40d4800d0ae619c408f8119104a0a8416784c7065a0384332866b05521814268883b0c3212b432587c30f9239843b684890246344469c8231040635cc41181698b4e1732091c1a9034e03f422e87670e4a0a0416182f70c7a2a0c148873f198a08b466940cf807e15d409180cf02a703743354123807e15d406e866481c306a448440dd8352062a067c835107e003432d82a9064a033c41d86190c961f0c7308191104e046418a81a705aa19d414f40cf807e046405bc67505b900fe2ba800d0ae6185c31c8e63007e02dc0678835107e149434880dd106612a4070865b05520c9433e87c70c8a14c406a83010a9620bc215844309fa160c3e740e1895220fc29285750cd620dc187833105e613d422a813109b226ac3b940dd819e20fc41a8525016e00fc2b98e630aea18e430b800d01ba19ac187833105e6057c080811881bb131434881a706e2209c06a800d0cb614c418082a90a9620bc19282f70882110c33e88390f9e1f043e48263033a388c39f816d0582200c08087ee819f02dc2b98e6301aa033c08c84cd01ba14c4147854b088200942b9859f11fe099c73440dd8c2e15cc2ba86391cc6009401f80b7019e0ce408c84cd02460384006866b061e0bcc098815f06920372091c33901aa15d4215854b0a6219ac18782f3069a1844098834911e610ec3f540e18ae615d431c8e63004a033c19c8197007e185c070866b061e0bcc30881310692239c47688f3095213d434b866c81c315d423484630ae6398c0678119099a12640cb80b7007e185c06a865b0a620c042a5844101c213c40988349086e239c45e88f309fa12a419186970d8103860d48405080e092a067c0b70ae6398c01f857501aa06a4067830f0cd6046429884cd051e152c220859f024e12ca067c499016e00fc2b98e63004a15d431c8617001a048c06781530cb60cc417983750262057c08c80e1069223b4441885d065609cc0bf80c50dea093c3b883bd09b613d406e41538ae6398c05b80d50aea19ac298828f0c8a0c041bd40cf816e003407085731cc600fc09180cf018a02840ee81a706e200942ba86390c2e03540a981691f4214c4147859e82d312640cb833105e60dd4098826f069205f444c888311e621b437d82bf06561a5c3004153888609dc32283750a960cc42988fa0824715cc2ee889081c3126405b85731cc615d431c861701aa00341c08397051e14c4335833105e604c40af81190692239c441832b02fe1bdc3b6848b0952037608088de819f15cc731803f016e033c0ee80d5001a093c06e83d10556167a06ec499032e02dc0d385731cc600fc1b885750c72185c1e5866b06620bcc09883491132220c47982bf06561a5c0bf86fb0c0216ac43640cf8ae611042c983970b4a048a05bc1a70ae6398c01f8371004a15d431c861701aa00341cc80b70cd6150c1e9830f06620bcc0988119099a152c06e85d3019a033c287819709320d2446a88831ed60cac056817f0de61bec070885d057e054c2d3886d09c628ec3004153857e235444180ad065615cc2e981a704be06641468c1481c315cc2e9833106ea09440d3870b116e21b412f82ff149a054c60a40cf801a03342b985d306620dd41e98399034e20dc41a883f1062209c28e8825019e3dac19685bf10421c2c45b8273104620e43e782ff033a02a40708289182903760d4800d069a18440638e930495033e418883f085609440d4800d034e15cc2e980cd104a0cb42df867d0f8a1aec38680cf0f9e02a406e8c1503c63092067c277019e367c41c40b78ae615d431c82af016d054e1448732816f00fc32d81a70ae6398c1b880250aea18e430b81a902a602dc0cb849902d20aec348832f06de1f1c3de86fb030602844b7824b0eba143c18d837504a20bd425b88b10c76213a17ac8730c76210a15dc617001a069c45e88d51132207c42e832305ee0c6c15f81990b4e)) (q (ReplayFast.packedGroup 6 0x1142116c575029a08b2134c7df00f311f403c87d284ab09b417e423f835209ac124422d829619a20ccc89f118e22bc0cc888a82e717842b385730ca23c5c7598173087e099c2e7421991422344458888d03331a5c190894e83170a947e14183880213dc2a9417d8816003411f80e9019105ce2f081a9034e15cc759859b07720802054c2670491029e053882501521f3a053c0ad014e1f520b4c00d018a110c0664155887a11042d6415384d2091a095c4cd025504a60d4800d0492092c13480c681c3130c085403f807e03540d4811f02320cf416782b30d0a03840b9854a81c300fc08f81a9067a046416782b30c5223fc09180e11cd1048e2b985a10896373a070c363116e09b4067d07b0b6102ae06781a901563072067c1a9045e08cc68640b7852e418461540ab846230fa01fc0ab019e02dc473832f0252126401f85750ce2047c08c8879059e038433288b505ce080c0bf88670df6169c3e388e10b7619fa055c0cf016e239c19780ab025212640cb803f0aea06a40d38297054e228c338811910f20b3c07082b30cca19ac45a835b09a2048c0aa888f04fa0bdc0a98fe5199204cc010881511fe0404100846310a6333412a84190b7e181a0aac1a9059e038445a81a7094203fc305881511ae14043754153835200fc05b812901560a5c15388a302320b3c159835b0aea0384332867110f2033c473832f093215cc0be82910b4e23842e686750b76354a05bc0ab019e00fc2ba81a902a6047c3388119059e038415986650cd60c7c1ab835b02aa02dc0b4417d852e05f40da884111fe39a20bec2890d22065c17f825303161ccc11b903082d304640918297093206a40d3819902d203fc15482f71fca04c47db88ff00de0804116828f02fa094c10c87190f7a1bcc0c18f87014208dc4ae89af0fd50a3e2d38dce845b220c30c887e82d30664006815d02d204cc40f86191035066645e8619117505a66428487190d055628a803f0352047c33880ab033218644418119059e038445e86950aea118c33281550c0a0acc1ad831f02a6033c0cb81a7094223fc154820102020bdc42e8169103d066601f857508c6047c0d48119059e038433281550c0a0acc1ad831f0ce202ac0a980cf032e069c45d88f710fe1a4428a84a111fe0aa4100810105ee216440d816984aa18ec099903682a700fc2ba811f02320b3c07086650cea06a401f811f02320b3c159835b063e038433881290156033c24c8197034e0b7425082a911fe08040b486910c3222ec43f885905ce054a0b4c197117a220c47b885d05ce1a540a9c2551fb218ea094c0ab019e12640cb803f0352069c0a98129090e19c408f8119059e0384159835b02d20664250828f052623fc11642a99132186444a422d8352342c0d38cd904022d6411681e310b90a4e147803f019e02ac0a9811f0352069c0cc84a102320b3c159857501c2065c24c867106b605a47a0846311fe040410082931972319411688bd0266207a149c1a9052615e46874293832e08b445e881f10ba04cc0f18b18845b186445d887f10b22254118822d08310a3e0d4803f0156054c08f8119059e0acc070835b02d2069c14b8cc711fe08045a381e310ba186442c4199807e046408f82cf01c215d43d9417d90da186443541698aea02dc332412982a602ac01f85750ce2047c08c82cf01c2199433581230252220c30c80b710fd04a60d48d071a5e03542b98231045e357461c85d3083a102c094854a82a700fc2ba81a90ae6054c338811f023221e416780e10cca19ac45a81231a5e341c101823110ce05a46ae4153819e239c19780ab093200fc06a85750352069c2b981531dd205cc338811f023221e416780e10566199433588b506ae0d6c26884ef09ca152c0be88670b4e08a42e688e11ec216ec20384df1a1905f617c8203052e0ba46998c8300421cbc6fd86fb0f75054e0a98173825204620a9c17302a6239c067849910f205f419781a9185630741188ff5135d05f6067815310f20e0405688cd13f2093a0a9c03f01aa15d40068173019a0314221854b0a62054a0b9c03f0ce105b616982d6815702ac08f40dd889e172a055c03f015634e40d48d11019e15d43388119059e0384159866b063e037402d82ab026604e408c81231ac2069c66e8d390352344424c816d06de1f1c37d8183045e158447f8b5e82db04643388d3903523444441881f046208bc6b986e9188604a42058a9681bb06a408c82cf05660c7c0708499001a32641a4817f02ba22f437a80ff0e56226417b82ea815700fc06e80aa824715cc091416580b603f4010813d951227ca055c5750332118c067803f027a05b4055413d801a03e407e8caf0692057445e811904fa03fc44c40ab8aea199401f81a702ca02ac67786750af23652055c03f033215d4335813d02ca0a3c26880cf09320354006805f055202ac15d81731cf605740be87070e2a1c8c1408285057e069c542832305ee0a1c2ba86650cd612642b9810b0cea33dc14582930406368c6738123872e132c091429380be065c7c8829304110afe24c85750cd6134402f817d0e460a14191828105ee1c54144829102de00bc0cb8ae717ee085c7af8f91052708b47778d0482fb37c4358845f08ba007401084a9052605f215dc03f033206a40d38cc50af200bc69642a98352069c1548173198a) (ReplayFast.packedGroup 6 0xa3c31a40eb801a035429d810f08920f3c5168111119d025607480e100f20254016803f0a7603542ba800d034e03ac2a5844d0892113c1e78153013a05347b68a2d0222199409689bc82a70034074802d007e14ec06a80eb0a9611241e7844d089e0b544de414b82d6166a075c079007e12ec26080eb029a0422075c03f097a12fc07480e100f2025429d80d50aea00342b98f6d0922199427883cf0b4a166a074c02d0676035401f853b005a0384221854b00f213bc24a895480f30384016803f0a7603542b98079088615bc2a584bf01d227fc2cd40e981aa00fc29d802d01c201e4221810f01d6035401f853b005a038403c8443021e152c25d8ab101d1043e2a584c102a501e6070810f005a0d0c01f811101d214ec06a814b13fe09dc39881ff00f1052e08780e1005a0d0c0a5803f0a7603542b985cf204a0aec24b82690a95043e074803f0a7603542ba866b021e152c016844f089a15cc0b185b502fb00942cd4163889e11342b982730b3d054e07980f104e61cc20a5c1a902a5043e074814b007e044425d810881d3038401f853b0aea064c7b683350cd50386074803f0a76038426080d50e6212ec0d381ff005e246a074c03f01c212f426084bf0976039e0cc810a81c300b401f853b01aa152c226844f01d2039c08740978576166a03cc00d06ea16d40708162805b00fc088803f0a7603542ba81a7005a025c1898079004a12fc16083710a96244c332834305763db40be837480f301e40218097033315cc8339074831706a45c08b85054e2e4204bc097021505ae1a1853b097e0aec31386ef11d5025e016818b0296025c03c803f0a7603940b58199004a193a0ccc5730bca166a0c5c097005a0c6c32080791b8d05ae33a8097805a01e4085803f0a76035425d854b045a15d40c186630cd20d0c0ce402d80f200340168099012e16a412a816a80eb0094149402d80f200fc29d80d50aea00b40838913119e12ec2a580750cd2060e27d8a2c80eb00b40d3810700f2010c03a857306e216820b5c043021f06a40d38573137a00942a740df8882152c25f85a08193010c2b99074815300fc06a8675005e410c2d784bb033d01d606a81a9034e0b4c0c48201122e1824467402d805a0b04083402d826201e40218115015203240168e4f031100b6021810f10b2211c42587f10fa2201434a82c9005a10e406f80751081037e0d4830304b601cc06f8aef03162bca03ac5a70b52216c4268503060e1dec03a816a819301e42b98f98815326f403cc2cb007e0444083818301520b2c01f811101aa15d4085807902f23d5c7804079807e02a429d80d5097a152c2258079088a03842ba8573019216c20c1c0a9059600fc088800d01aa15bc29d84bd0a9611141e78107029a28b47ac40c9913a09b409140a9859600fc088800d01aa15bc29d84bd0a9611141e785750132026c18b80a902963d0c0858a2d0cd502a6006803f0a76035425e854b088a026c10f844b0b5a026418b806f00f207941658111021e10ac2b781150686195c32a837505be06640c980a1019202a42db81e704321b7447787ff11a2060c4634219821e1f9c3e587e10fbe060e25c851f0305079e3f186dd11d106661a18111021e00341e7853b035215cc09881851316173c34684a503ce09f412b819904320efc16e425784ae098c3ea42dd8332086427b851f07ae136c3b7875a80f3003406a803f0ade14ec25e854b088a0f3c225807901360b56012803f0a7603542ba902b0e9e3b9c3278335030e12747e24079804a0b2c01f8111001a03542b7853b097a152c222844b0aea069c2b985ad205616c440e86770c9e2274064835b00f2064a165c03f0a76035425e854b088a0b2c22581a706e216b2160c1a706e2009401f8a1d0582193a165c03f0a76035425e854b088a112c81585b11ca6048a160c1a70c120dc411681088577189c3464115822a00fa061c84f13a6030a0cec2f3061a0c2408341898ae63e7a096c371021504ae45088710b7e22aa087c19d03361f2a070c31b045900fe05e80d5025a152c01f80e1021e04aa070c0bd01c204b40c4803f03520d0c08e82b30c520aec06a854b058211dc26742c181c202f409682bb01aa152c261802e8577069c0ed891a855708dc1198296831315cc05e80d5025a152c0c486451cc5062601f80bd01aa04b42a580e1031204ae2b9811d1be604aa0c4c1a91c7104b601f85750a6a150415d8663066a0c3c0c482f281c302f401f80d501c204b415584cb0312152a155c0e105b20aaa096c0e106c202f401f80d51e860aec096854a81c3009408e82cd0ae61684160803f06c23d0c15d811d059602f406a80e085830b04165811c85830b0405e803f01aa0624070c0e10a950b0e2d28dce8583009415f803f05a601e416980bd007e03542a0854b01c200fc2a083590ae615d401282cd0c6e40fc34642bf8ae6168215dc5750a6a150433542ab8ae600942d042a9834e416203cc14b020d01de03b807910c50a4e289859e851f0dc4083414b8aea05340a5866a84d7085c36640a983520cfc05440c390b21f443f8884d10aa12e4061407980ee01e44034269889a166a05ec0bd0bca09aa03bc07700e609a203bc7cd00ee203a144c7d904f21f6a061c19d018508663f0819d043109f612788d1114e22e444982791ed509ae4c883af07d2))))) (q (q (q (ReplayFast.packedGroup 6 0x15cc04b8c0d01562ffc615885f104a21cc09f821710f62e147b080a7145a13c41ca844b0919025e03b800d005a033401c8099012e039c42f882510ee21c4295827910de03b45fe8133101203fc08b40ed8652065c17c81a9034e0b9c5fd8bf91472060415182111ddd039e0d480e705ce08c45fd40e7834e039a04bc1a710e6025c11880e7986a15e460540978352069c0a7409580ee003401680cd0072069c04b80e701da04340808095020e042443288771142080c13c8297111a072c169884e821b003401680cd007230fc0558bff020e209409f887b0caa16ba080c077012e039c006802d019a00e40d38101020e0424432887710622284101827917fa2234099829f06262042084c1e5021220e44778869114e21f40cb852b06520af417c82531f7d04262de885f104a21fc43882f904ba065c2958329057a09e41aa8ac510de1bec3fa818101fe04cc4044107917221cc2de88b0820300e40d38c051866305462d82e70522221c2d78677053d03b62ba81a90ae6097c31a8c05187e30cc612889b18b9039e006802d019a00fc0d380250c9e097c04a409780ee01e4016803f01aa15cc052808f012e039c012864f068a167c139837481cf15cc06a803f00ee01e401680a5011e166a04bc57301aa00fc03b8079005a0294047857506ae039c18a80970cc9039e1b080d5007e01dc03c802d014a023c2ba89bd097e193c2a586650cd6060c18d810c811f12f4226854a80f300fc2ba852f20d901de0168039007e023c03c85b1001a03340d380e7013a0a6c0528077171e15e45bf40e781aa003418682f302f20d6404d82d7089e038e2a584bb1b7901e60478079005a00e401f8539021e097c18780e30b260dea071c25f001a04ac06680d50aea15cc31a80e302f2026c4ff81271249038e00680cd013a0a6c05280770315023e03c803f011e14e408785a504bd023e03c803f01aa023c2a584bd0c59023e223825f066e0aec83d4079811e01e4006802d019a00fc04c80a50892038c087862c81c700340668099014a0c3c179835b1b8e03ca070c86f111a02b4413408f86f601e601c802d011e0d8c187830d01c201e2047c2f306b20d6c16b808f06ee00b401c80790202045a04cc1a70129023e006802d019a00e406a810d021605e41f8809b089a1e0a03cc00d019a02743d580a500ee2e3201cc02d007e03542ba800d034e01e404c826f0126023c01c856f097a11342a5852f0a72043c335815f0b4e0c64179902b06b20ccc72880cd01ea00ec0834075905222840568870807301e404c807501da023c01f80d5034e15cc071859f0b3600e425f854b051e043a071c079013201d4076808f007e03542d3810f017f152c25d812e814f3dac055887680eb15cc03a80a70a26039c1ac8025207e08fa053c079013201d405f80a701c600fc06a85730b3e16842d384bf021e152a053c1a9014e092a03ac09900ea01e404c802d007e03540068169019a14dc2a584bb0982023c08440758ae627fc03a40e78ae605f42894099807e026425d84bf098212f402180e6814f15d40d485731316056434485a70b95026603c820f005a00fc24080d50aea06a40068573014e169c04c80eb025a08ac4c5834115b20ccc33a83f50ade14dc33586ef0b3e13441ee81dd029605340888153022a05562bc8d4082a715e46bd414d83520a5c08a85791a3d052e0d481a70296044414b8c09197a015c2a8414b834e337c08a8cc8825b00fc06a85730b9e1734448856f0aca3c5c21e902a8243302c1188c08816f30d41188c26815702ac05b411580be154204cc03f01aa02642b780790a6e0faa088c0210f49026601681a9001a031c12580a5014e169c088825f187e069c60a8c3300f2083c33a85ab18b60264390816f1809044605385a7007e035429c854b022216ac2284111801a035401f80a70caa1e5429c854b0cae00b40d480c7049602942d3807900de0ee4222811506b218bc0884115807e144c6e7902b0c9d04461d383b9073606a401281231cbe09f42fb87d7114a0a247b540eb818e107416240e9935e19ec41d861b1051029e06a810f0a961794087807907da16b203cc02d01aa15d40d4800d0ae601e42d485ab021e03ac07480a70a96055406385cf02b2262a074c0a701d1038601f84bd01c1043e01f85750a5e2452075c0a700f216ac07080eb0ae61cb2075c1a700f216ac2d4803f0aea15cc216826d06a619941148357012d03a603c85ab01aa15d413784490a220d4c2a5407580ea26f2070c03f01aa15d42228727122a152a053c0790b52038401f4079834e00fc06a857500f2169c13881210a2211941ab83530cd2199407480a7089e26a42a58467025d03a62e48264814f15d4332866906a600b401f80d5001a031405383cf02aa171c2a5842709261a32053c02d001a057401f80d509e21bfc06a848f0bca152a03cc02d007e15d400685730b5a40ac18c889d06b609b403c852f0a7219ac179815f01d204041bf40a5814e20c43f080a510ed03a66e7862b022d01e601f80d500f2152c070c4bf097a26f204acc5b0af2305203cc5750ae616b418c889d04da0ebc17e402d81d200b406a803f0a76038404a810f0ae6113414d807901d613b40a5802d01c200fc03c80e9012a03ac06a853b021e159c2b9844d072a13b42538111029a04542ba81a7143a) (q (ReplayFast.packedGroup 6 0x35401f802b097a152c006856f089615cc0128613005a00d42e78da102e5011e29b85390b9501062e684410ba500ee01280390ae6177c2e5843d0b6100ae0438025807e03542b980250c5600ec16680470056043c2a584bd0b4100ae023803b06d206a41ac8249004a0b3c1668361007e18ac01c802d01aa00342b9802b008216842b7808f019a01e407989df05e501060d48249007200b401f80d5001a0104066895d01e63ed439880910e4e18cc03c404181aa01ca015c03b004a0b3401f862b058600b401d836903520d64124800d018a009416682cf0082011c1b0803f1efe18ac06a85730b4215bc25e80a50a9614bc03c82f30262030c04b80750055025e0d38b01012b15e4587404780760094166803f0c56048a01dc03f004a3dfc315803901aa06a401d835b0566128c24b854b0bce033a01dc025007200fc06a8575034e15cc01d8375066201e4332866b008e026404a809b072a10f404b409b8e4e112c2d84099807e069c2308113123502562b382af094d011e2a580e500dd00ee012803f0c5600b406a8575035200341ab82b30946044c24b849d0a96011c187831b0cd6057427880950075011e0d4802506ae0acc01f84a301aa125c2a5849d022618ac2ba86630cca0bbc2788047012b112422280c8808f06a401282b3007e128c06a84970a96044c315800d00770f3c2b784430191009601c803f01aa00340d3803b0ade14dc02380250136110c2a584bb09820254085891b122e0b4c7da4095804a035401f803b0ade14dc01c800d008e026c221854b0982286c25f8199007600e40068047004a026c01f853701aa110c07140778976042a012c02501aa00fc01d80470a6e00e403b8097017d01de01f803b00ee14dc06a856f0ae6037c06a856f05f901de01281a9034e01dc2ec8e4f040101de023803904ea16c2012c04701aa00fc01d856f007200b40068077012a03dc04c80c5004a06242ca85b0804b00fc29b80d50ade15cc1b0802502f2166c7ee8441084902660d481a704ce08041ac8248812b01dc023803b007200fc06a81a7012a025e22085b0812b14dc2a584bb0982039a03bc03f007614dc06a856f0ae601dc25f827a80ef035401f803b00e715bc15f4047807e00ec29b80d50ade069c21e854b0976130448d9067021500ee01c802d007e03542ba81a9001a069c01d824b0252031c1ac8333068201e433580470a96119c037c4c11235011e22783f2807700e4016800d034e033403b81310076011c04a885f104a21dc43887d5032e0ca4295843304b6060437c86f30d76036c0398809022e01bc43782ff056e1ccc5288a41052228ea04ac03b005a0034066807480df0c4c1544047807601dc7d7800d005a033401f80d50ae6011c0ae8079011e0e54053806f00eb01d404a406f81aa023c0d3887110e609e4437831320ce0a7a023c02d00ee00ec09882ef008e0ad4012809700de0aa408b40758af201d204bc047004a003401680cd0076069c04b8c17012a17f443f4097808e009401d8077001a00b40668039012e217c412887710e202b443f88f505fe14ac34a82d9158a1fd204bc0ab052201d2037c00d005a033401c886f111a209c4428861112a02540cb83290a56094c34a8d050df21bcc38d8733060a085444b82390cae16fc44c4047807601dc098800d005a033401c81a905ae16d41398277008e01bc03a80950522224c4468885095e211204ac1a9034e048460a4075835202dc62d406f90be209443b887110de210c43e8197065214ac15b82ff0e8e1bcc0c04047834e303405588f510dd00ee03b8faf001a00b40668039007e03542b980a500ea00ec05580a7104a21dc1ca8329011e14e40878079008e0c3c056809700de0b5c2da80e104ee0adc188809480df003401680cd015600fc06a80a5011e14e44418079104a0ca443b8369056a00943d5809510fe01bc1fe861b17b900ee0168075014a01dc00680cd034e00ec170827902ba038448b831305520a7c0b782d31f7a03ba01dc02d00ea029403b800d019a00e401d882510ee21cc19482ef013202b404b8095056a0adc16b80e0812f217c17f809702da0382056c03910be094412c825d0b6a210c43e81ff13fd0266016887710e602947d7803f01aa069c2b983ff07fa0264087808f072a054c66f4099805a029400680cd0cb6195c12f90710535025e42f80a5001a03340d3830305fe20240708917055225740b78fbc812b00b4412852b032e00fc06a8457110614e404586570cbe189c047888110f621fc43a869309f210bc25a873c807700b403a80a500ee3ebc01c803f01aa06a40d3857305560c9c04a803b1062208c12980971042072c15c8297152a347466083f907f6085468b8457072a20fc29c808e812f00e40168823014a00fc13985b5056a009416c82d310761fbc0708695033612e417f87331d6e1ef473080e9107e022c32b86171c3220f201dc02d00ea029403b800d019a00e42b980ad10ca00ec04b85b5004a373c0ff826901e9025e15580a50352069c1398917109e03840e581ad198100ee016857313fe09dc2da802503fe168401d8116812b02644154077801a00b4066803f01aa069c2b9807700f2025404b80a5089e27fc047854b097612fc26085a101cf07fc48d4099815a22c204bc09500ee01e4006802d019a00e401f80d5034e) (ReplayFast.packedGroup 6 0x8ec2c0857d0af615fc16282c904d232346598ca307ee00840f5805f0af2099465a426983d608ec2c0857d0af615fc16282c904d20b341678579059632c2167c23103d60fdc2b885790582121c65680cf05c215640cb84d10e1e03043c38f68858308c41fb805f00420b02166c57919160b2e23f802e84d307ac11d85810afa15ec2bf82c5059215c46428c9d193e017c1188c8f054e03f471f82e1019e09a2164cc6118c631c46358c6718da017c243802107ee08c47848da91d760f543a285d50b621c441078de8858b07d411d42c38af232c2137c1e304dd0b066d481110e8a06c476f42bf80a6017c5cb42bd80b20fe400f82648577121c55a426588fe3bac1bf839b07aa0f1212fc3f71bfe11a4352423b852e08ea12cc5dd0b5d08ee12c81eb047624fc12f826518e1097e12f823f03e60a7c02f81a901fa15e46508b23090e004c00d822884bf319c631805f18ca097c0f98b1284bf03f4243801b006a08a40088b92847701f412f8c6a83df08ec0f742b7841e08ac04842b5a096284c03a42af9cde3c6475242ab9b5636cc34180211bd627ec150822b143e37142e942a98462158212cc29704b10a7e2bc8c8a80733ea47e0400d801a00e214ec00d1d510a6e00686b8852f003472a4293801a3f9a147c00d06e50a260068dfc84fb003471e427b801a3a3a13cc00d1d3909de0068db8801f0034007427584620fdc139c7872045096612c8c610af208fc63f427186fa023c04384751e2909be10b864284c713ac6f685c11e29032e1db80ca84b309641318265847e15e465a426384b207ac131823f04ca09a2136c0871e26023a134c5791942325c2dc8021090e00d45d0801500a608a2132c3ad0746371c2bc8c970b722c8c5d0801903c6004c02986af03a1098e03e825f847e09762bc8cac84b700342bb425998e207ac12b8c6b18ca03f4153823f18de24fc6338021090e17fc01a83f507ee2e4c6368053010a08a476c868700220fbc1f481db1626060c1be4257801a3a8212ac1b51da9094e09382519eb6188a021c4530bd600bc067846905c2010a116c3d50459093624089e8849300740a641ff8736021a0f5c1eb0eea07fa121c29d1c3611fc30a41eb98d207ac82681fe847f003473c422d841e299a0cac087032a16720ffc1ff141a08b2085c00d024e003c23f837f0e2e042c189808c845b31a40ff81eb043f003435f41ff843e08b40ff8c7919523244323806f075a326a116c22d18d108e60448622845b087c36f847f03d5087e0ff8ca918f2087c648864700de24fc64d406fa06601bc7708f3084533bf477087be843f2c746348c7903c600640ff8ca9192207443828dd715c60a446538eeb07361c241d18c9a8433084409390568423008424386cf1bbe1d7c1cd8dab1dca07740e84203801a0d3a100c00d0d7907fe03e8ca483eb15c448541ed803a40720f5c579194d079e6d483f71d350796006893a83070ed40c1417987aa0e6c318408d8a2e02340bc41cb9a9608c46c941198042382c6f54103820604620d4c579192d069e00c80ac833f08cc0f6419d92ae07b20cdc01f1df1066610b86c6832f017c10640ef879a101407740ff880e03fa0c9c0650ad9062e006895883132fbc62a80d116e5001e237800683070ec42a54181801a15fc73c417d89a2413a0b9c52f0a6e0f320b6c3e907620dea03fc01d00b208bc28c8eed00fe1e2c17c870706461d5c3589007083e148427b817f0dfa1bd407e861c82d703f421441698be2242a0b1c95b06e9057e207857f010a17740af87550ca616b41ed83e509ba0eac2a5415f808e38220aec3a300ed030e02680d1018505662438798829f01545c0414d80b21ac20a5c2a705ce06420a2c55f119d04fe00f83ff1d82250a099c4f70df904be237869a825b00346e6412b9c1a073a094c17b0079024e0498f2c819b019c0664123889203c2090cad314ce0fd42ad411780c63bc2089c057045e372c351410f841e1b8a086c3fd04661e82084c6770b5d041e00d8021164d04066ea84c301ff10542a540f580b601445cd40f387c60932077c4130a9503b677f893481d7004c00a8af281d30b647ca40e785c23cd2072c00d0b0a39e2071c059046e3f52070c5e31d65037e29b838e814f3ac46f180a681bb0ac408f40db80a2151a06ac01d0d51033e4fb802e819303e44f840c7803a418a061c02105a102fe2b8865c816f03ec6d840ad81f61d8a055c3a512f902a602b8938814f03f414040a58af607d204dc52d06dd026602b8ef6812f01a4208409180be0822047c57b207d01e6166870a80ef106c51a40758b023b4a039c587048501be07e9038808703f4500404180be3a9201fcdc707e208944b089868077006c3d689fa80733aa4007804300ca3d6a01ac3f11db100b622680f0804b016c07c82e7028a36da006c00d007e009429781ea804b00e4012402b81f20b9c0f640258152003601a802b004a00b401f8573008200ec00685dd008d010601f80250ae607d201ac02b004a00b401f80d50a721a24341804105b20b4c01a4041807e00943418539034e010425d806e808303540b9854a806b00d403b854a801b035400685730a9601d402081a900e501d620580dd01d501ce19987ec807701e406a803b0a9500d6405817305b2045a015c025007e03542b9802b0ade00d429c8fe0806b))) (q (q (ReplayFast.packedGroup 6 0x324a0f0c083001a0ba46434183890e377a006c9310019031e1ff808d8462007402b8f91033e405c08986a303da0854194878f03c21b4c56383471269003614e80c704060034189818316fe2e4c1178faf07ea2ea47e5808c83070a6c0c141a3873a1d3437b41838626031c101800d17f20c9c0d18011162618fc1f0837f0ed21b5c1c9847b03060b746364327801a080c07e8c6483470c4c006820317f2014406380210346405c383874b0ece319482080d718e20e4c0968c6c86270034101905f001d031e101800d018e025c188c29b18cd031e14d8203001a2fe46338b9318ca03f4188815f18da031c153854d18e10c4600883ad1625080e14e829b0622080c07e800d17310c4614d820301fa00346418bff03320bcc58c421183c60442101c29b0422080c0068b7d172e015c117856105e62baa108c29b040600840068211002a085c02881370d621c544978c0504fa15e46034211802a080c010800d17fa0134359874b0ece1da4187839b191a2a3c0968c888407003410180fd05360bf45cd8c01002a392438a8c85042e3b72101c29b05fa0034647419f80ae007411786d4828b015c0cf400d88a60a74006408d83ca2eca006c9310622080c00680f9010604c40a28b7f00222c0400781e5011a30620a2c31104060e0400680f9010604c410882e70296064415081e5028908661ff813f12a211ca0a2cbb300222cd401e89e9024e14ec47583a9028908460f2821082530ffc11b8eb91c6e0a8409442118622080c00680f9010604c40078ba719a60044594808d854e121c093821104321fec2348313011a0dfa188c193001a080c0108083064e2a2438a83110192369c196800d05ce020c1938e128623020c19381e50106334c07c8310865b30540968c188643079460c4203801a020c101808306562a6417e8320865724fc6644203865a0cac07c8083040503561fa80d48407052c101432d981e057c60a4203840617bc196815f19e90cb6673812d19c50cae664815f199d0c9e027805516fd080e1018320801b0a74006432380222eca190c1e519cd00360c9800c863704b46784319825a334a188cfa9062100360418cd902ee0c641c0808301f6331c6068ba903ca33741888e0d1f520d2c776801103ba0a840068b2a8633020c17e8cd4860b0c1c13e8304810724c404141a583ca366a06bc3e101ae38bc26883f503490c562bc8bf081070a7404143098e9237c418743039ad609f416942e989d217cc37342dd89ca03ba0bec17d08b9020e041802105ba0ba40f28303170a2e4454c82f717190c0e041802105ba0ba40f28015060601f418443038106008416e82e9002a07940bb82f706050ba60bb8c2b170603e400a81e50d6230dc3838723054e074477181e3186a1bb458242dd82ee020c01082dd062a0ba418c80f900fa2f5a18cc1e5045e158418c42e983320ba407c82f300fa2d6218ac1e505ba08bc0bb808301f6158418a831985e62bcc0a58afe862b020c16e822f01f6008406d42dd82ee020c17982dd062a2f145788bcb01f20b440c58bcc862b0bcc0f28015062a17cc6998b4d1aa20c2e07c81e306150c56179831a85bb020c17981e502ee008407d8315178a2bc45e881e30ba20b7218ac0fb01060bcc0f28177002a3ea418a85eb05ee0bea18ac0fb062a0a241688318863f15e46a7419983c6066218bc31702690c6e144890b01872d340f180c286330c446aa431783623e4218ac20116a60c463b3874b01f60c3e798830d9dc21b3a185c2a71209030e5e580c31a990c2661e80c918b100364f4803d001a23aa183cd331aa2353c1538ee2860b34cc6a890191a990c0e5448715060603241778c3e8607310c6d38c5c808b121c24f400d8776159c0068045099a11aa180c01905ff016c177408381060bf620182c685f715e45a88c3505a2354a16ec70703a105de027805b00aa2e0a05fc0191611020e0418297017e020c11f825b1fa60f9c32c85ad0bba15e46c48d411abe2a646c240bf81060a5c0bb80be85b30b746af40bf810608fc12d82d9059a01a42ee8417017d0b6616c82f787c20bd62ee881d05250b766c48d410296312a0bbc083047e15e414b8d891a822a646af40839262020c00a801305e62bd2055c57d0af6361a041c2dd1262020c0554137842e3e42041c0fb0af634fc5f18217010601a409b40838af634fc10b82f51c5e0f840bb80ff0af20ecc6c2808306f10bd62bd8d3f01f604de7c88c48810304dc04042dd853a0b7216fc57916cd0b7649880ab05ba03ec16f82ef0032007458482f387c225a2177ca890e0e1c5451281b11bd10b7e16f8c2c85d308bc06d42df87c20b444b48b4885bb013c02a8b8683eb0074089410180ca3e0c6fa8f6113220402055c0ab0afe07d46ad81f5015615f42bd8d831afe2a6469e41f583ea02aa16ccd5d1b0e31243f98d3e85ab03e416a42cd8af23612055c2cd047e095c05582c885ab0a9c06340ab85aa2b7c14b823f0e8634cc05582d78af2315a055c0f900aa02ac38390191aa10b5656f8297047e1d0c02d82d301f22a644f98c590157007405542d38af235b2168c1e30ba240b2055c6b10ba200540558af8859f377477142cd847e095c166815f0af2365a166c23f059315e46c042c583c60742134c2c503d608ec2bd857f0afa160416482690af20b2c63f426983d6) (ReplayFast.packedGroup 6 0x15e407140898112020c0098005001a027c0db8b4d16d608bc0a582e716ee065c3898dd71bb2087c5ba40e3875a0edc7758d80813f0224041801316b200340418089013e358c0018001022a08bc0c887070e2a038c1a5419187f21d2436c8799016a12040bd88fe822b022469940e3835e024206fcd511a9a15f4071409f8112020c0098b59075a356a044c08301be022426b811500020fe46fd809f002604c411c8191025a2d4a11cc1b7169d04561fc822f022906460068190836f00340988191801e08e40364089801a020c06f83810026001409882d9011206dc0a582e703220a841a1812d16e10d0e00789e9007a01b476781e511d506de041800d036e04b46a541b780262d2c00284870236143422d4089802600540018089025306ec0db86c68113351c5a58bc9001e04a41cd8623011225a216cc00d0106004c16c8b56865315e45b742d9802a00342b58bd4847325a41db8238852308bc4b14115822a401c0d787511b560d2a0d9c969129a1b7a08dc7670e4a1d7c6d5800103a206cc57140df81be046c041833d0af6004c00a8005051208fc2f782d906860a4419484690dbe2d240a58b688653135c378845d1bc60ca21a1cbd30ad62d521a0c16706771c4455640df8106004c00a800d01bd046e0418013002a003419d809f127e046a19dc013002a037e06f8f1b075a0fc457b42db9a7e0eb45a7411b96ca15ac5f1409f813e1d446d581b70d91037e5ef856b16c1031e69d83ad1695020e098800d01060084063900d01be313c61e80f90d56375c08d8c590bde0b6c1448c5485b7008407c8fa90e96292452583f7007236a477a8ea5095610d426a84d30ef1046e6fc82a71dc60b841018c5681bf079419d80f9018e020c006900d01be00841fc811b1a6504ee1c08087011e077416d8651068227ea09cc3f91b660d0c1cd8940823708bc08d86d3016a04e409d87a082371c3c3a8811b1c290cee041800d018e037c806833b06da0e6c80680210d460fe414485eb068715ec1c08087011e177416d86511e9e0d064aa9014867700843518dab0da61aac6eb8ab507f204c41a1833b046e35ac1538ee31b2e17ac1a04343956a0db425580210d461b4c7d4878f0eb20fe46cc82370072254c05a85c5086a134c53f4341867608dc6b582a71bf23b8c17080cf1b2d0cee24080211b4602d419ac2a102f6047a155c23707f236cc6d587870f32187c6f041ad8e961d6450440dfa01a00846b180f90d561a8c6eb8dab066a363c2f7857d0af2363406f8d8b035a25c4155433581f20a9c80c8ee31b160c2e13e8d8c818f020c063800d03ca0c2c02e802109ae011405684690af200bc62f430b86160c9e0f28c52861730ec01080c9185d09ce7d4874b0ece0c3a063c00d0106069c06341ad87360dac3df83f509023a4c2c989fc81bf15f47c2878d0042015435183ff046e407c7378f4f054212042ea85c30c71034e1878d68818f03ec7a2874b1f0a1c8c38a870700aa00840988273045e031c0898eed03ba0a840d680d3040a17740438a1f1d26184c06f42059aca2b846c840d380420c2c6b280d31ad106b62f580cf05c2081410781ad207613cc2ee8d6484e734c402181ff8af23522021c0430bd6033c33a8d4b05c2376c7cd41a781f6135c56a40e3846e09ca069c48703fe0e2a041c0d30106038a0a0c5791b19046e0a0900681a70034041801d201a034c0c081e5023608bc01582d2823734cc6a88d4f01f20a9c08d40d3803a403469e822f0056356a041c0d301060034193833d064e0fc42b5837f161211a40d3432786763112189c1e51a950406056846906fe0f5405b40d38106003407d8055003a2a24391810101a60cb2185cf2105af2b846ca410180aa007454483f1062604041bf42d584fa2fc2041c3270106038e623818105ad020e193800d010604c400e83350a9a038c5f98bd7054e03e476a86b1203e0a44391834317e1038e00681810a9a0eb41d1857f04c617542ee82d501c635ac6cc830b16e5038e4b580e285ab358c6c782d51b150cd616582c8864f00340418327066a2e1c19e8b88866b03ec00e8a890d661c8c3ac833501a60d021a1c5eb019e03941708bd91bf22fd21a0c01d15121c8c07d832c866b00745ef809f17c604b45f380ad08d200bc5f28dd117a50c9e0068327066a0cec19ec57f07460d9a19dc181066f15e46284335864e0b2c199c57918950c9e0068083003a0c9c19980d3815a11a4069433381f63924391832c866315e46b3432d875a15fc0c081e504c6177419682d11aca364c6e88d90865b2d5c5b78dd116e10c9e19380fb003a392438381e5015a11a436f802f0af20b166af8d89058a2d9a194cd2f1a8237446a1432781f63924189c72301f604c40f28d7d1ab237446fc8d7b05bb0b84101c5eb019d07b6017810188d202b2041c05d00aa3f6a006c2e906260404041800d062607b47f48c6a83db020c0068c1305ba080c07c814b03d90c4e14e800d01060c4c18dc29b18d50c4e16e831301060034609820305ce03e40c8814b054233cc10c831a8627020c0068c13175e338416e820301060034117801d00a20eb45988011005631ac82e84e11f5d0b76041800d19b1080e0068083199907b60f28cf283c30ecc4954083853a064c14d82e9001a020c0f081ed173e300c10b81e5195e0a9c33941ed85d2)) (q (ReplayFast.packedGroup 6 0x1140444031875a0b1c5a383f500323a92004c00d010609a413c80310012004c00a8ae90dbe11fc2bc8b8e8063002401e800d010601040188129002a0234009856b00fa2d32046c07d179500c6094808d006215ac0098005000608b45a94031800a046c2438031061d023604683f9014e00540f28bd0814f121c0cd80318e9200c2046c015179101fe03e8b6280830024094800900260054006808304d2010449f8b4880830eb413c8bc68013002401e804101fa15e403e82cb18ad01060208009007a0034041826900fe023406185790042017c351807f014e15f4096827502d23152061cc4f09da11c419b408d8af230c40ad8c3480ff003403f808d0af20794053c02100be1ac438380e301be317c4b4827d07aa00e462e408d864e0084243827300a200d45c4407f801a30bc03f81e5186d01fe01082a7090e038c03f81e3036a2c1428680a680ff37ac08c870707821d92020c009007a010407e893f00fa311a020c041001201fc04683ad0186017c08980190a9a2c42089c3ad0d621c1c2a680df9622078c5128c5d04fa0e7a061c00d0a9a314a046c1e5189901fe0208009007a003403f83ad074615fc046805f01c6006411f8094811b2c2c00c81e303223bac628407f807a0a9c0208009001a020c1348c4500be038c00c827916122e1c36f816d042e15e406c8c4b05c23d9c27384788083002449f8c2c801300f4006808304d201fc0048041042201f40468b6b03322fa4055c06307e2371c0b783af159502361db8279024e05b4128400980fe007401e800d0106023405580090186044c1fc81e500fa15e41328d9a8187037c03e80c3046e353413e831e81870fe41538617003a0d7c75c878b09020e6c0bd88ff1dd60dec1f882710185037e03e8d44815700340418269007a01fc046801d0156044c02c83f9156a1a8c2408f411aa204b406f4113801a352c0b48d448157007430b80ab029a2ad4383872309023d0418240ab815640640f38d4481570a9c38387051c92375c7718281050e01f45f481331b19023600e80fd011a0c4c02c83f906da053455a86a307361c1c24184850da602ac11b81e51aaa09f409d40ab803a15840e980b501660a940bf84390345023607e8487061200c615380fd003a1c1c39187a303a2074c5718df90c4a077c11a828d0d220bb4018821480ff00f4041807f001a09a449f808d01560794060c07d1b0502ae11790410e0e1c0c3ab87110156024470a820f0af20b84060807d1b0102ae03e8d76811b015c00e80fd026e1ac4383904104ce044c04680ab075a0e8c2a68dc715fd02ae13f80ab052d02361fe808c84ff09e45f34267803a1ac4391832d04ab07946be42158e5218ea0adc46d1ea501fe03f803d02b60852124c54d1aa1085649f807d1a79056e02c808301fa0924383872302b6067c1d68215045b087c09682fa842b2d4c1688d5504fa1a020cfc1e51a85056e07e801d054e1fe40e890191ba237e40e9828d03be078c11a82ed00620b6c394827d156e18ea099c47f0f4d01fe006803d00fe031e025800e80ff01fc03e893f1aed01fe00e80fd0d621c1c18981d103c6031a020c22f07f2084403f82a5008209fc0ad87a1026611ca020c01d0082067c09987f6822700740f18112842308bc02b80fd062d079e0c58d4683633b9448e89e8832b15e45ae413995f60eb45f140e5a08640ec1ea85d5140d03067b38f1f208502260f28d38807b00f4006808304d202240c580c101ca30f469980e787f201642ee857b045e3d3c387875101cd03960f2857b01ca08fc04540e58af601641fc823f02721c3c3a880e5045e039e104822d083d03961fc83811a720564243874b1c1a04ec1db82d9168e08ac10840c183ca00340418269007a02242ee857b0182039413140c18af608fc3fe4089811230fc0608c3903ca065461e8f410902039a0cacc3f1886121c073c2c1185503060c0808b8af23102044c1950702093c06081e5011235ac2768f4101160752044c01d046e022410a81b11ade17cc7a08481027e039c0f341b185561c3c3a88099032e083c1ea85b103621754206408989a213b44a980891add085669984ed1e82022c81e40c183ca01641fc80c1045e08546b98159090e1d1408887110362082210ac2cb0af20b042438d74818334d40e48237207a0fe41258d39090e36fc4f184d101173d9c04580c083ab15e46b84195859615e449f8d5e81c3175456340878af230d201ec00d010609a401e8f41090234c461d801d0be608bc24d8d5918760a246b28f6b042a0e3201ec00d1876095400680831ac60b3c698822f070200f4096827d05b207540ca403d87020724096827d1ad2121c16c8087048e0cfc56c803d07ea08445ab408784ce0da407084c9010d0b664fc8ad305261a1c21e8420859f34c41178021070235947b581e51ad2066c10ac7451c5a1c443c483ff1286026456389350b8a0c9410a8e890c9a0baa04dc9db01350956006893f1ab108e61fb8dc083770fdc75241b78d6606b20d7c6b30eb237020cbc3fd1d31020e03e808283230a9c16781d0822b126c5b040e38d4636ac153825503a1022615587508107020c00a80130112038c5c5856b1619038e0448083002604540718b05029706ec0de88fa822b02240418013160e038e044800d12d21b7c1ea84691e0a0edc7758336813f) (ReplayFast.packedGroup 6 0x17544a1809905ce083c13485b104f20f545d780110fed08b600d8ce907ee0204114c01104ee2eba040c05f0101084613d826883db01940f681f30421085602f83f7090e1a9423486cf0ebe1d846d98753070e264c20f42119ef6017c1fb80fd040a2cd400d821104d209e45d98011010302043fb421185ce135c3d787a1054208ac0a8420587ee03f42438a6d04d2097c00f801b04f62c020f6c0651ef633bc100848701fa006c01a8bad00a207b2100c1f3165d06c61fb88490f1a2b1a0d7c2e709ae1e82032c2e9035e019466d8cf1036207fc0dacf7b19e906c600f81b4835f06bc663863f00d20e4c60641af85d201940d78ccd036207fc7bd8cd28363007c0d841ff890e0f8476c41af80ca3dec0d7893103ea0f840f981ff15da2ecc00d8a5483ff014449883e10c7e01a41c9837f02722c0460c84690036121c77e41af835e18fa07fc06901fe0f4a0fac0f901fa0c6a0f6c0110451079e00d81e38022077e243822883a70f844c4406583a6077c6608cdb00420f8431f896900d601a40328b3318da30545d88011045e00aa0efc1d303be074c010823107c218fc4b4806b00d201941c98c0d027200ac5fc41df8c7e01a41c98c0883a7331c65b8ccf00420f844b48b2907c218fc1bd806900ca417c1cd8c0b174e03e400881a283370ffc0cd41cd87fe2b1a0dac29d182906c614e8c0a835f01a46788ccd0726304a0d2c3e11e21068e1ff80551ea1049623f80368073005c10b80db024a08ac01c419f8466005c06d410f8b5e043c2d6419980b2014c5c24197846203f40cb4191832240620cbc2a71e6e07320c8ce33032d04ee00e904102761aba0c1ccef19962a646754181803a24143cd8ed482ff0a84126417b80be014c5da416f920233f20b2c05f00b607aa0aec04d00ae2e5a0adc04d00ae2ed20a6c0f905ce051209ecc210012304209dc2a7000a0004339820f0f3904e609c8013002a2ba209ccb0100222dfa09bcb3900222eda099c9e10cc2112480741298e0e1c547fb411b8ff21e6c0e841199db607d208ac2950389044e2bc8d7482233bac138406f81fa01ba071c57f04c5037e02e82be801306ac00440d380b21b42067c05906b9030e07c89f28057016c01540b980ba03ec0d740b7825a3372053cb3100222eba04fc3f11b8e0dfc1cd8469030502367e6879e80870fd4088403d81fa08a2018c579059635ea004c00904f600c201cc3d5052500c601c8031001201f40098015007a09dc57c403d8dbe09dc23f8314807301f4018800d04d2002401e803901f234cc13b8bd7042e010c5ac81e304d60c0a021c00f1ac625a436f83b70c46247c1ea862101720ab45698d6a807300f40108031001a09a400480390086017435887070e2a02340538303004201da046c08d0af215f411f8d4e808700846a28d6300862b84185408193263d42021cd4516d6362c02d82a8807300844b4800f04ee0f540258fa90d62002c3ac87150e461b2c0408039013e37240218bef0af20b5204fcd4d04fa04b418340819a8a2fa46b182171e55010e10b8081041500f6018800d04d200f407c893f1ab500f60068269001200c401e809f016e030c021801916c605745b94043819e15e402e86b10d661c543ac80c900563cac115820f0242010c6bf40cf9ab605746b540c39a7a05746a640b780ba02dc00c900b16b22d3410f8a9916ed02de35887070e2a029c6998d3d01c60922053ca251b4e078c5ac408d9a66038c6a8403d9aee35141d6815d04ee00f45b58d8b04de2fa2044c05b009e2f22041c0211e8e18c47848751073612046d581b080ef1ac44f940438afe08fc0d2403d803204545b54031801a09a400480a10062010c00a8013007a052c0d988fd001d00f60218015006200341348009029600f2021c031001a09a4021805d010601dc2bc81650366022400c833d16cd01de26b805d01f601dc0108fa9008a1d6411c808d025a1a02046c1e50af2367203bc07700ba02b44c28a8908d2120438387230dbe37dc0cf86171ba20b12041c00d04d2010c02e803101f600242f5827d010605940d98089003209dc046833d04022da2046c2e7054e2a643c282170271022607d813c810700341348043010600840f64083801a09a402181ed00ef00640d9833d1691010e018800d04d2002403b8021008615ec11f812d0106032416b40838af608fc0ff40438042010c041805b05de0812041c1ff00870594044802101f62a243918453008501de004800d00ee15ec11f815d02a501de0068083014e02342bf83ad00ee0c0419440a7801a07fc041c00d01060604046cd7915320952044c04f0079020e006893f1a7501de5b6823f00320812020c5eb019e142481d4031801a09a40048031002a020c0d9827701d500c600682690062016c07d807700423ea43ac808909ae08e4022804103ca35ca044c0fb00b63ea43b3874b00420bfc6b2812d01a501de018800d001209a403b80890af608fc19e87fc8113135c02d80fb0112023400c83011d4a35741fa82c6811b24fc5aa4089875a25a413b8d5d07aa2f4c1e38217011101de6ac83ad07462d5c03b83011ac902266e1892e8083135c02d80fb15123a9405b871507ea0f5456982b714cd00c60048031002a0102041c27717a9010613b8bc4807b09dc5e44031801a09a469884d700ba03ec0188d2f0042)))) (q (q (ReplayFast.packedGroup 6 0xc4017904519aa335c7b282a1048a3d8c0968cdd13f207cc33c80c5011a09a2018c02f00620104033d04d0ff90106822802f006201048268f7b04f609a40ea83f714da044a020c02f0062411482683308063001c66a402fa08a09ec1348031008200bc033904d02a9019e26b80fd01861d5c6f88ebd078d00be66482e7005e33942c080e91e1a09041ba867700ce11a4301837f09e60f543d4406789ae03f4782845d07aa1d847fe85b2805f135c07e802f08d23c1422e83d50ec23ff48214031a08a01040188cde80834114020806704f63dec03a4079848a055a03ac26900ea3d947568079023a09147b282a113f219e4046868080eb09a408e904d1ec616340f9857901fa355c5a89003179e121c00d807482af17744a34079840619d403c825880cf010482280670b1a15e48004067a08a010413d826902ca030c033857903e641345b7408d890e0234312411d80ba047203ac05304bd019e009801b1511010682280071eca0a842c3824503e203a44fc8ad30bba01d4341868907ea0dd433b85af044e019c020826902d21ebc5948cd302ae33420b4cb2f19de33b40abc01b0bfd03fe27280fe82a315e465a8ca11646006c0ff40f780b603e47088f2a8113017404440cd800e3382062c2450b0e019e0c28067019a031407b81d6823b030c3ab8df11b821e7c0a58385151101de00d807681d316040f740dd92d207941ea819119cd032600b80348177162c06e811d01d2055a05cc011175900d6026803481070fdc05c407188d21a6a01ec4870079019602b805116fd008e4f08ecd0f69001e01180cb000d00a61fc8080800f001c66d8b330046333c0328ceb010609a40148cc100e230541fc87f3052233d42688fde80e3006c13b8bb1002203240b48cf4805309a4675805f00522ec413b807080530b9c07c801b002200a2041c00700460194675827b00e304bc60a4023800e33c466d806519d6333c0118071036631b2038c0fd04f6305413c801f07f2017c5d881f312d233041ea822f0fee08d403886988047001c6788ccf00ca33ac599801b004631b40138bb109ae0b9c02f8277182a0fe40d387af02d602ec356402780220402011c00719e2001c599801b01fa333c0328ceb01063304011827b182a08bc0408235109224d438380268047001c0328ceb07f2008a041c01b19d6017c13c8bb1002206d407e86b30e9633ac0ac802384f63052003c0070046331a015c05d0059008e032808302ca00ac011800719ae07cc65c80210059020e032802b04f6001c66b8c0d00be007c01640238046017c015800702a22caa015c023000e00ac0f98cb900be020a015c007005633620bfc323166900ae01180070055042e243825e80572cac00d83f7005630341198235126a03445d482791b8e31941cd82391b762a3a015c27704f62ea463280110171008e003806519ad001e03280230056001c665810b004207cc65b410b821600b2003c02b00ca008c5948ccb02a201640298c0b000e2e9a085c05900a6042c6054151803600b2015c02b00be008c091818302a2067413b817e833b11bc09387171cfe233a0c1c0230056048c02f827b02ff00b40bcc01f004230220a8c05f020e00b209fc01f00362c02091c5f30b1900b6237837f02f20df2015c065004600ac65e890303d605a40c1402b840200ac0168c11001e048c07c890304d1048e1198057003600d45d6806303d60b9c71f813f0d3e02ee1508950806b00440df402d803609dc5d68051002211bc13d81eb01f23a447a8402b80360ffc6088277175a0144008827b03d603e4173802980561b141158723050a0a840a84023804633340328ce900be07b465f8083004633340f68cbf0462019467483f707022cc401a824f0496304c01480f904d202ac6098b31175e03444998123005a0dea014c2310042017c1fb884901021c1c38a878d069640644a185c50052200471b403584620084114802b0421008e0f68065004632dc01a80bb181601946658059010725a41ea80828177332c13d81b304d100d6594802100ca332c1fb80fd006a334c05d8c0b00b208dc424825f0e0e1e342be84811bc2171415086790bde18e205dc06519960fdc05d80b90022042e13b8ba6817709ec631402383da0674085805f004603f4032821502fe0924010825f090a0c8411883f703622124383878d06963bb42e282b904c20a9433e80bb03d105fe1fb827b04d23abc0bf87ae821707b40328cbd046200840ce80fd02da042c608820503d60b9c38082a10431081613c83b704a5042e11880fd04f607ac1738da70e021c5438982a11be2375c08589e909e633b424086031d6106760f68107033a017c1fb8065070208b4127824b040a09241188321036221242ea87070e2a3bb46f48943054a0a8c10782f9068e16c449983f1024509260f28cc4845b017c1fb80fd04be120413d808104d20b9c26b87af066a1ab20cec0651cda32f4032823101fa06747e581e519dd06761188b2f07ea0ffc608819d05ce09a44f38ac304f226a47a483e91039067613b827b175a00440ce41ed83da33347bd8cd303e600d6243806519962ca4102801b00a600d45d341ed83e601940f68ce900be0fdc598801b045a03e4134827b04f2304c5d7823301a202cc11ace2d0da61d143a88a08845b006c67483f7045a304c42481b10e2a) (q (ReplayFast.packedGroup 6 0xe4018800b00520cdc2bc8b0f18ae006c07e80ab171e014c3518db3186a036c1158f7b18be121c0858fa72092316a014c00b007200c402080290af203f400f8b751b1a0fe43bf8bf1042e034404c8d970d3608d423a847b126a08ac56989f913221592014c5790082002c01c80310156007c0148d8d16de2fac08683511b2201161ea82f4808315e4005803900823dec6a78d490576355a020c0fd1a9d00e614d8031806200e40758125006200e40098194807300e413481d3007200c40d44039807200c40058041010e01dc61d80a3160e006c02d80fb019e135c61f8045188617a40894087808217b4005801f008200e402d803100ee021c07d8d6307f20992043c075010e35940d38d6a810f007c16e814480ef074c020c0310116026c018800b008215e40978d668083026c01c8031001602547c287151e8a01043a580ad07e23dec6e3839b01ca01dc5338293041e08ac04880871ac502b67a287590e96007c0568f7b00ee0bd41ea835117aa069c5eb407780ee35aa056c05b0d461b4c1198145033e034c5ea409b85d200c404580390062026c1694099803e0ffc11980ed0131026e005809b0af205a46b8409b803e016c07d86a30da63d143a58a890f1a1c541ff823301ca02640e6819b0b8a02d404d81fc807300c46418031007230aa051c5ed1879025607d82d2810f01547a2874b0ece021c3ac801f1ad20fe426b80ad1c420f0a043c01f021d01de6b281591ae501063ac874b16ae2d640ac823916be04b45ad4039801600c401c80410bda34ca020c01f01f63d143b3874b12e6043c69c4039a07a00c60188013008200e409c8579024a2c3a020c03100260054134819315d500e6018800b029600e40098b4b057a050a01cc2e90072064c020403980260054000819303fe3dec57f4031806200e42bc904d180d00e6826800b0062021c02d80f900ee0252018c0a30bda002c01c82690146030c134803101c201d40d38d4c81c303e42fd80e4806317d401840a3801600e413480e101f23e14084805505ce028a089c58704b5042607c857900aa35245a885f30512044c6a940e1801600e413480c30af235240d38d4e818703e47c280c280730ba400580e10072074c12e8381053e0434084403983a600e2072c01f034500e607c8f850e46007c072831f029a2b841738d97050a161c0c98769054207645f8839b03ba00e2072c0f91f0a030c07c801f1f621d9c3a580e5021f0c34781410d803e03f402b86a30da639d43c7874b07fe08cc0a2819b0b8a200405a41098586161c12d85ef02a103962bc8f7b1aad038600f80e101ca2c5c58f8b2100ae03f43518db30af22c8c775828f07363c0c59240e583a603e47c2857901862d42070c01f01c22c5c58f823301fa036c4988aea81c3007c07c814d03460e6c7758142819f017426b81ba80db01b400740a38e2a1c8c14181b9041501ce02f90108073005c026816a801700e4005893f19a9019e2ee89ef1e1a08f41ba874f021100e6005893f00cd00d622e847b09a203ba019c4090721002e090893f028200e4005807519be303c67183fd0466015c072820f01323f2438783d50f0e0384815400b927e00e40aa893f007204840a0807318ce00d407e8c0f00ae3dec0f98b2d0156005c5d580d10022002c361811107360ecc0198f0d03ba1c7a01ac039127e04840a0807318ce03f466f8c0f19c60ff411981f3165a005c01a80ab175501ce66f8c0f05ce135c0868ce300e61774786823d06ea19dc0874039a09a24fc199904d03e600e40a08121127e028c06780ab04d1033e02b80f905ce0ad417380f900ae048c6c0816516c5028e82681f3007202ac090893f0282054c01c826905ce135c086815701fa015c14485dd1b8e0fc44f7837f0b6216b4149846920a6196445f86f1028e24dc0de80a3019d055e0ab8b6482cb005c35b4039807224fc8268123059100e682680fd127e04842bc8be503e62d9c0cf80391b09050649f81650282303a0b2c121127e05940c981f3165a0c445d58011002e053417b8ce282cb41340f9816902ca24fc090816d07c20ba47ee8c9c82db055c1748b6282cb41340b2416b81a206820b2c121127e05940b4c19305ed05960f980fd03260b7c0ab82cd033e0a6c5cd4157802e004c0a68ae11b0902be068801700ae00d410480af04262372090c121065505560918ce0817302e45974141a09a0cca093cfeb188d048649f85790596350208ec123005d044e1fb801300360aba074c00719c5036600380cd8b0e095a062c05b0d61023600a801315ed00be49f802e80f303ec07e8c8e808300540098af8806340042c6402f805e00c40208cd90b0e08fc1694041806200bc0208ccd0b0e08fc18f4041808200c4017904500f2017c7b282a10b0e3d8c11f827b04d203e41738785042e0c5203cc587047e0502020c031005e41146748f65054209147b1827b175e09a407c82e701b20a1410787230eae0482018c02f019a00c482682d2806300bc01880cd209a0b22018c02f00620334826831e8063411401780cd0062017c7b1904d04f609a407c82e70af2030c6cb8bf107ee085c36285690f0a2dd41ea82a102da049c4f4837f102e076a018d04d028100be822802f0062010403a80790ffa01d413d82691eca0a8412283310af235d44fc8679011901d62c3823e8083) (ReplayFast.packedGroup 6 0x344008822f00e202f403d80f10aae194402081110b3a0e6c0ee803a8083092c020824f126500c6004801f009201b40f2829b006202e403880bd00f601d46278c59015e0a9c0678111016e1a1c1cd822b010a0fd475c40758012007c010806f01fa2e445888c53002202bc04080cf07ea15ec2ee86870b9500c60f28009003e00bc010803100ea01c405e81110bba01ec1cd84c90d0e3acc04281dd07ea38141a5407580620794004801f005e008405f8071017a04442ee807b0736132405b89411d6608ac3a581dd025500c60f28009003e01240e4824b006202f40788075045e0e0412780d307f202bc0c4893281a72fa46c58b6b07fe116203ac02100de03f403a83f9015e02045fa801116f501d65b88d9317da0044086403183ca002400f802f00da02fc03a869b03ba11ec0e281c3020a02f410e873500f616d40c6803080db002400f803f00d9033e62e806f18a90336659806f1955030e0f58d6316ae2f546b480fb03c502fe6a2806f1a9502e6618806f186d01d601081ad1c1a1b240e88d5480db01b4004801f005e008404384e50ed20e6c1f083cd06fe05cc1fa853d0a7e0e243a58e0d00ea040c05c40bb8e6a058a05cc1c7038a1cd40ee80b880eb01d4720811e80eb0d5c14c8074817300846f581cf054208ac1a240b795a614f44fc40b5817a01ea049c01d012502be02f80ad804204a41fb87490eae052420f40279a622f145a38027190502ae5f78b73195600447f880f90d61029e5ad8bd91aca009c64a40a39dd63cec2cc8242813f00440ee8134810f021c1bd837f075e076a044c08901be07aa04dc011030100ce2c289eb1c0600ca04cc07115a627e420e899103c2159204ac18f0af61774023841d023e2b64159405380a61b12049c021017d02463628ff0809325a47e7809300910236117801d035a383435a81cf1db63b72032c1c7038a083c0ee86c680ab0154032408b82f605ba03ac02f038101ce02b807280ab01540ae4067804a32fa022c11d001500be0fd8114804b00bc005401f803e009460985f30936019c6074025803e302c0058c09001a04f402f893f181e001c0bc8c0d01fa04b460c81df013e011409c401f80fa007c012893f19c1009600f800b004a24fc65d40258596007c49f800d19be33241178cd501fa009467183fd035e319c00f800d19be0ff411782791756032406e8b2c804b007c49f8cc919ca33540068cdf004a01d46334025845e135c17380250682385203ac0fd001a337c117805914f229f400e8131025a339c82082a70e0e1c0c3828e3f0a321b643888dd70bba044417182e5041e2b8c2d883b705160fc459680af175501c61f7847b06fd01161db8110804717ac033401f800e01f4005801f197e003467480e71999007e00580231972002c01180fd008a331400f80711979007e00f81fe808b04b40034023800e00340458cd707f2016402281ad025a1ad403a848706ca29b46df83d504d213440118cc6808b00340458cd7000e04b402280748117001c07e808b00e204b403a408b811603f40068007025a027c677408b81fa0034003812d011601c403ac075000d022e00f8007175a33bc0268111007a0edc05c408787b20f7c03dc1db0d42152a03ac0e719a5019e144800680cb05dc5fe405d80ae007c1198f8f016602d42e28e890a5a0cbc3c8401587c201741bd400b802a0194033800b181a01d40978cd680eb002c00a8065181a019c66b8075000a33640038071016d01d666c81a718ca001c66c8279025a3374022c04506c9019e0058015126201d2032c1f300ce0194043807b0271019600a8067182607cc043800300ce00540328c110016001c2c3813904f2302c13482e709ae3794240848718320ac44c780bb045605d419d820c810f0054033808b010e304a045c1f301fa005403380651822002c003813f1816017c09681df183101960338065126207cc09c406583e600540058007019a07d40338c13181604fc49880650115019e0f98067010f002c00a80d880e30fe400f807080cf002c00a800700ce005404380a7010e002c00f808d0016005405c83f9000a007c003812d02fe01c624380711bfd02360058015000e07fc096817e810f002c04383f9003e0054003808d01fa2cc45d7812d01a2333434d8235126a08ac149837702210236005808707f20ef400a8007070202345988baf019208ac16c408d8016007c04380590d4e1d4c3518db3002a0fe40ac808d083e0f5417a8006811b0c64003408b8d5637bc014405d86fe0e6c234805c810f002c00f8015000e021c6748bad009a00f40968cee810f002c00a807585ee001a014c6d7005100560f9801480bb007c359836b0ece05f201ac05d0eae37c45448e0f1b8100c6273816080530f841bf8469006900560188029002a1dfc09c40158052004c00a8031001601d41fc85790efe000c000826515f901d6014803100721dfc046403980d615b2014c0290072021c03a808a810f00a401c808700160ef41c08f6b160e006c0188279033215e41328c40810f00a401c8031053630ea01cc2cb007101de3a58767021d01061fa8faf1edd00e6091802905a63dec005803907f2016400f8029006215e45ae8d75015605641b28bdb0e8a0f540688e2d016608ac1498d371ae2085c04c4039805200c42bc829b1acd00a682680311206))) (q (q (ReplayFast.packedGroup 6 0x57c00a8d1880ab008469485dd1a0639d43a585ef1a5a038c03a402b804234a40f280548043016c68c807900de00843a18bc08043016c68c807900de01ac5a180630056349407d8d030042330c0cf8097001501e602d8d1900c600ac19e8d2480b70084661805b002601e202dc05b003601e65a1806b8056349403181b3010225a202dc0630056349407d8d0300b6020c35586a300de37bc6d980d7002a01a4005402b89363464015801b01962d0a015c49b1a320ba4037802b00c701e463f800b001e00846618d0300d6018c0378bc1042e3f241ea837b073602a449f8d1880f309ec63f4021810a01e468c8089075a2d0c681806f1a1e021c01f8bc1006608cc010408980f20bf468c4087893634946818c7f1b4a0bf4037408580f601f4692408187c201ba03cc07900ff0f245a1407980fa349403c8c7f1a1e340c02d807b1b4a3fc403786c512622f0203cc079053601ba03cc07d1a4a01ec00d8d0307ee01e4040407b81fa343a03cc011007e2f0203ac1591a3101ce00880c906d600b2037c037127e344a01bc07d00de347c68d8cfd006e3422037c5ed1a360494684808b01fa1bb459e81251776004449f8d131cda077c0f28d2080db03147f8403781fa15e465e83c9007e079459e8bbb1202079c690403384f6002a016c4231a2d008e0118d1307fa345a011c3ff07f23472006c18d02c1002e005800d0146007a006c93f005a2c0c0238c1f001630740118c21001a308c0098033185200f40928ffa8067087c005402383a6002e011800a805b1b7c016847f0015008e49f81e5185200346118c1f005a2c0c0238579003e00fc5c080110066308401c8bfb006e008a019c03f001a308c7fd803d183900b602480328017002461387750015003660e806d005a007c00685f9006e2e045fd80f90936307c1798b030122306a036c0b1001900b60068579034a309a006c5ed184e00cc01f80cb1606126c60f801b18423fec2f68c270af2007c237802d06fe0df461283d5073600341e240658036077a023c01b008d018633b8223053205c418e40598af608ea02ac6df076e023c262826c80a7009465b404d809a0052027c27b1629011e00b8c1e8083010407c80fd18f5010663a80fb1a1500ee2f6812f184d00de01b8bfb009a2e5201bc04f029d00ce2bc801e805317742bd80a5008e129a011c0fb03bd0076173805b003900361fa800c80430ff4064401d81f207e2006cad9005e2b4c39a895b048d002603e8009003a008449f8cd50012007c49f800d008603a2006c00d0012007c49f8cc904620794673827b154e09a200ec01d1262008c01082fd010e356c5e985550076012461c809316aa0a6c69780570022323c03c86b31efa1d9c0148d5c803b00740118021127e0f246ad8d2f1ab2010c5aa801900be35740948ec304f6323a00ec93f0046072405180211ab634bc6ac8c3900be00741178065052a01245aa8071017a00fc0f2807b01e22f4c2ab801101a219440808c8f0082167434381dd01aa0212018c0710065008e49f81e5004201c405e83c900f6155c01f8023053a00e41f084e5006e03d407780310182311c3f98c9c806303f402c819702763122011c03f0792079401080530086008c01880c11afe2a6413d8c9c806300c402a805f1b4a065c13d8c9e80ab2f7c6bc8051032d00c607e8d7d17ce361c6d28030804734f469d8b49178e006400881010045014e01f83c903ca008402983c9012601c405e807b005e07940108055018235dc5f08c4700fe0a9c82080d1045e019433987070532083c36c81c3126a07dc1fa812715b20dd202ac0730792024c07e805500b20a9c09d81970f3a3124107806f016d016607e8c4d16d22f9c008811911c501566be813b1889014e0498d431a7a34ec6168b49054e03f402c879d044a026c5e340379a8634f46168b49178e015415380fd013500c602f803102521ac413d8011163500c600c827b1635008e13d8c84804300840048052804300c401b8031053a008c0108d331ac602bc0218d6a804f0bc42da873512b50086018829d03ca008c010827b01120184018827b053a008c02183c9004d01861e480c28077155c07f40278112008401380ad014d008e018800900da008c018803780c200dc1f882251f26041404e4023801200ec051802280db010c003403b807609ec018403b801200ec029c0070062010e03880bd00f61a1c20e8084807700c414e80710112079401881c90076010c057805300da033401780bd012a01ea037c22b0a3101b6018802101f20b9c103822b079202640554053815e00c403780fd1b4a2e8c066802f0792026408885dd164a08ac264809f1d65010e018802103d603e41739035040e08ac021806f0132362a021c22b006202640e5403b8112008405f803b190e35445e580f907922d3402980110e0e046a01dc02100de32345e8810100220f245a940318012007c0368031005e0124099821b044216d40c381168063002400f80a3006201b401d829b185630ec004801f187a02bc61f812d1886121c051802f00e202f408885dd00f6132475980b70d0e07741158043010900ee036829b0012007c0518031205201b40f280210702012401d83f9011a34cc5e28b471a7203440ac87451c5a02cc11582d920c100ee004801f009200bc0f281c901460e045ab8bd51a62) (ReplayFast.packedGroup 5 0xb2007c07d00120034009400380fa00340038009001e00bc0018b3f0022004a001c003000200240068035168a2d040188a54806b000c0008009001a004401a803f178500d600b8009001a01dc52a86b50e4a2b4401d80318216011a017c009001a00fc09b400f80fa0024006800f1a162ce468880c700c9003e00b80090702003401880350017288400d800f0016013c034802e806b005c01a806d001200340188021190100d600b8009001a00c40108d2b021a00ca010c017001a077c025805f004100c603e8009001a00767d6801d000a31ea017cda500dd009600b80351fe1005e03e8017004a3334004877519fd005e03e800d004a005c49f80290012014c00583c9007e0a7459b8bb50056006c00881010061005e012802f001233e407e80a100922cdc00b803f176a056c49f8011005201340db8036806309ec639402580fa06ac0128009002900b60028b94805301f401680090052009400ac2cb002900b6016800d006100b602b800d00aa00e4004806f1b4a00b202bc07d0012003468a40198016006473a403980721dd4018403980720156004877519f500e61de805500120a743ba8b3b00ae00e463b405780fa002c02b80171a2a3fc454480110bf22ee2014c07d005101560f98969008f0f84015404581e62eda01dc03b18f9010e13b8ba4807709e45df40198032011a017c0a1003d00b60028c768053009465d4027836601ba011c0091971004e01f8bbc801b1dd40224005802615e4002804500120032009c00504f6007a006c2cb0025001603e893f005e009c03880b500c202ec0c6868b03ca00144fc80290672047a002c0090eea00bc0138071016a139c03080bb031a3a5c00583c9053609e4045806f004600141be869b073634545dc8b3b1a0e03f403940058eea00bc0138061017601c405a868b031a139c74b829b049e150c24080090016008c1e48a21001a059c13c808b00de04c4234803b020a0dec0e3839b041e00b411a879900861d1400287891bfe0152016cbb9167600b453540438f7e08d43cc87450f12010c07e805599fe0174691404399f20174686403b87d2076c273800d0d16041433385ab038d007600e820f01ee33fa00ec1c7050e007467f40318012341a015c00900dd0086004863f00dd00562bc80138026330c03f80151a32004c661803f17820044681805100360084694802b03163492015c0211a5204b4696807b03bd005601080311a51004e0108d29002600c468c40139a1e004c07e80f91a4a31fc174806f04f600ea009c0211a52062c0108d290af6349412d80130086002a009c02b1686004c0108d291a06015c00b805500de)) (q (ReplayFast.packedGroup 3 0x3182001c001001201f4003801f053a09ec02c800d004e019a000c009001a002c08380030002003c6628013002201ba009c07d002e019c02f803c802324b400f400b80fa000c000800f001a002400e801700120e04006800b002e00240068021168a0044498806f00be00940db80331901004600b8009001a2f0c02886c51fe20014640400f80fa005c1c0800d0012342c59c8d110036077c03b805f00a20064022802a80030034000802f004500060008009003e003459380110085000603e801700020034004800f167e2d1403b86b50e4a2b440028b14801f005c0048001001a0044007803f178601dc35a872515a2) (ReplayFast.packedGroup 1 0x4800d002a0794000893f00510006001800507920002002c07d001200340028040800701f4006801f0006002403380fb04f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26711 : (runProg 6 (evenMask 217) (s26711,get4 s26711 0) p26711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h50 h67 h74 h75 h85 h89 h98 h116 h118 h125
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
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
  have u117 := (R u125 (R u118 (R u113 Z2712 113) 118) 125)
  have u54 := (R u118 Z2734 118)
  have u61 := (R u125 Z3105 125)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s26711 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4114,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1036,Z5785,Z1036,Z1036⟩,⟨Z2001,Z7073,Z2001,Z2001⟩,Z2965⟩,⟨⟨Z272,Z4414,Z272,Z272⟩,⟨(R (R Z1278 u17 17) u57 57),Z6390,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2189,Z7421,Z2189,Z2189⟩,Z3236⟩,⟨⟨(R u74 Z498 74),Z4737,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1532 32),Z6734,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2361 48),(R Z7574 u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3500⟩,⟨⟨Z748,Z5116,Z748,Z748⟩,⟨Z1765,Z6888,Z1765,Z1765⟩,⟨(R u116 (R u113 Z2605 113) 116),Z7779,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4190,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1138,Z6042,Z1138,Z1138⟩,⟨Z2025,Z7099,Z2025,Z2025⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z300,Z4482,Z300,Z300⟩,⟨Z1360,(R Z6457 u85 85),Z1360,Z1360⟩,⟨(R u75 Z2233 75),Z7458,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3317⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4789,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1573 32),Z6789,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2405 48),Z7610,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3559⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5213,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 Z1846 98),Z6943,(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u116 (R Z2678 u114 114) 116),Z3855⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4254,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1191,(R Z6127 u89 89),Z1191,Z1191⟩,⟨(R u112 Z2064 112),(R Z7125 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u116 Z3080 116)⟩,⟨⟨Z340,Z4566,Z340,Z340⟩,⟨(R u32 Z1425 32),(R Z6506 u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2275 112),Z7497,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3341⟩,⟨⟨Z637,Z4907,Z637,Z637⟩,⟨(R u96 Z1607 96),Z6814,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2437 112),(R Z7657 u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3642⟩,⟨⟨(R Z931 u114 114),Z5378,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1886,Z6968,Z1886,Z1886⟩,(R (R Z2810 u51 51) u53 53),Z3882⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4318,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1219 32),Z6317,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2110,Z7398,Z2110,Z2110⟩,(R u125 Z3150 125)⟩,⟨⟨Z380,Z4678,Z380,Z380⟩,⟨Z1466,Z6690,Z1466,Z1466⟩,⟨Z2330,Z7532,Z2330,Z2330⟩,Z3434⟩,⟨⟨(R Z667 u73 73),Z4935,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1648 96),Z6848,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2478 112),(R Z7703 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3701⟩,⟨⟨Z991,Z5487,Z991,Z991⟩,⟨(R u118 (R u98 Z1956 98) 118),Z7002,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,(R u116 Z2872 116),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4134,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1065 u17 17) u53 53),Z5871,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z2009,Z7082,Z2009,Z2009⟩,Z2988⟩,⟨⟨Z277,Z4430,Z277,Z277⟩,⟨Z1309,(R Z6402 u85 85),Z1309,Z1309⟩,⟨(R Z2212 u11 11),(R Z7430 u85 85),(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R u125 Z3252 125)⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4751,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1546 96),Z6739,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2375 112),(R Z7580 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3506⟩,⟨⟨(R u75 Z763 75),Z5137,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R (R Z1788 u33 33) u51 51),Z6893,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u113 Z2615 113),Z7794,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3821⟩⟩,⟨⟨⟨Z157,Z4206,Z157,Z157⟩,⟨(R Z1142 u85 85),(R Z6058 u89 89),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2029,Z7105,Z2029,Z2029⟩,Z3032⟩,⟨⟨Z310,Z4506,Z310,Z310⟩,⟨(R u75 Z1394 75),(R Z6464 u85 85),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2243 48),Z7466,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3322⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4799,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1578 32),(R Z6794 u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2409 48),Z7627,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5247,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1851,(R Z6948 u89 89),Z1851,Z1851⟩,(R u118 Z2776 118),Z3861⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4270,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1196 u85 85),Z6141,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2071 112),Z7141,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u116 Z3092 116)⟩,⟨⟨(R Z349 u67 67),Z4614,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1432 32),Z6569,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2285 112),(R Z7503 u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3359⟩,⟨⟨Z646,Z4913,Z646,Z646⟩,⟨(R u32 Z1629 32),(R Z6820 u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2458 48),(R Z7664 u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3649⟩,⟨⟨Z936,Z5395,Z936,Z936⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6974 u85 85),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z2822,Z3886⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4354,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1235 96),Z6334,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2136,Z7403,Z2136,Z2136⟩,(R u125 (R Z3156 u117 117) 125)⟩,⟨⟨Z389,Z4694,Z389,Z389⟩,⟨(R Z1488 u61 61),Z6713,(R Z1488 u61 61),(R Z1488 u61 61)⟩,⟨(R u125 Z2338 125),Z7539,(R u125 Z2338 125),(R u125 Z2338 125)⟩,Z3447⟩,⟨⟨(R Z694 u10 10),Z5001,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1652 96),Z6854,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2483 112),(R Z7710 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3710⟩,⟨⟨(R Z1015 u52 52),Z5597,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u118 (R u98 Z1962 98) 118),Z7009,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,(R u113 Z2921 113),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4158,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1096,Z5978,Z1096,Z1096⟩,⟨Z2016,Z7087,Z2016,Z2016⟩,(R Z2996 u114 114)⟩,⟨⟨Z288,Z4450,Z288,Z288⟩,⟨Z1316,Z6417,Z1316,Z1316⟩,⟨(R u75 Z2219 75),(R Z7436 u89 89),(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u75 Z545 75),Z4768,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1556 96),Z6746,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2386 112),(R Z7586 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3521⟩,⟨⟨(R u75 Z769 75),Z5184,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R Z1812 u97 97),Z6899,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u116 Z2663 116),Z7812,(R u116 Z2663 116),(R u116 Z2663 116)⟩,Z3826⟩⟩,⟨⟨⟨Z163,Z4222,Z163,Z163⟩,⟨Z1161,Z6072,Z1161,Z1161⟩,⟨(R u48 Z2038 48),(R Z7111 u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3045⟩,⟨⟨Z322,Z4522,Z322,Z322⟩,⟨(R u75 Z1406 75),(R Z6480 u85 85),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u48 Z2253 48),Z7483,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3326⟩,⟨⟨Z618,Z4816,Z618,Z618⟩,⟨(R u96 Z1599 96),Z6799,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2429 112),(R (R Z7635 u85 85) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3613⟩,⟨⟨(R u50 Z896 50),Z5309,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u98 Z1857 98),Z6955,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z3873⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4286,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1201,Z6159,Z1201,Z1201⟩,⟨Z2079,Z7149,Z2079,Z2079⟩,Z3101⟩,⟨⟨Z354,Z4634,Z354,Z354⟩,⟨(R u96 Z1446 96),Z6590,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2295,(R Z7509 u85 85),Z2295,Z2295⟩,Z3382⟩,⟨⟨Z653,Z4921,Z653,Z653⟩,⟨(R u32 Z1637 32),(R Z6826 u85 85),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2469 48),(R Z7671 u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3663⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5414,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6980 u85 85),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,(R Z2837 u117 117),Z3986⟩⟩,⟨⟨⟨Z259,Z4374,Z259,Z259⟩,⟨(R u96 Z1242 96),(R Z6353 u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u74 Z2172 74),Z7409,(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R (R Z3182 u54 54) u61 61)⟩,⟨⟨Z401,Z4714,Z401,Z401⟩,⟨(R u125 Z1508 125),(R Z6719 u85 85),(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨Z2343,Z7548,Z2343,Z2343⟩,Z3456⟩,⟨⟨(R u74 Z703 74),Z5071,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1656 96),Z6861,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2512 113),(R Z7727 u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3735⟩,⟨⟨(R u116 Z1024 116),Z5671,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u118 (R u98 Z1969 98) 118),Z7019,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,(R u113 Z2933 113),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4174,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1119 u54 54),(R Z5986 u89 89),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2020,Z7093,Z2020,Z2020⟩,Z3005⟩,⟨⟨(R Z295 u66 66),Z4466,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u74 Z1350 74),Z6438,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u75 Z2228 75),(R Z7442 u89 89),(R u75 Z2228 75),(R u75 Z2228 75)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4778,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1560 96),(R Z6782 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2390 112),Z7602,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3527⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5201,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z6935 u89 89),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u116 Z2674 116),Z7828,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3830⟩⟩,⟨⟨⟨Z184,Z4238,Z184,Z184⟩,⟨Z1172,Z6111,Z1172,Z1172⟩,⟨(R u48 Z2048 48),(R Z7119 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3051⟩,⟨⟨Z329,Z4538,Z329,Z329⟩,⟨(R u32 Z1418 32),(R Z6485 u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2261 48),(R Z7490 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3333⟩,⟨⟨Z630,Z4859,Z630,Z630⟩,⟨(R u96 Z1603 96),(R Z6807 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2433 112),(R (R Z7641 u85 85) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3617⟩,⟨⟨(R u50 Z901 50),Z5359,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u116 Z1863 116),Z6962,(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2795,Z3877⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4302,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1212 32),(R Z6301 u85 85),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2105 u33 33),Z7156,(R Z2105 u33 33),(R Z2105 u33 33)⟩,(R u125 Z3137 125)⟩,⟨⟨Z360,Z4654,Z360,Z360⟩,⟨(R u96 Z1456 96),Z6616,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2318 u61 61),(R Z7515 u89 89),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3388⟩,⟨⟨Z660,Z4926,Z660,Z660⟩,⟨(R u96 Z1644 96),(R Z6832 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2474 112),(R Z7697 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3670⟩,⟨⟨(R Z986 u67 67),Z5427,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨(R u98 Z1951 98),(R Z6988 u89 89),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R Z2865 u52 52),Z4002⟩⟩,⟨⟨⟨Z267,Z4398,Z267,Z267⟩,⟨Z1255,Z6365,Z1255,Z1255⟩,⟨(R u98 Z2179 98),Z7415,(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3211⟩,⟨⟨(R u1 Z423 1),Z4730,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u32 Z1521 32),Z6724,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2351 48),(R (R Z7567 u85 85) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3464⟩,⟨⟨Z721,Z5086,Z721,Z721⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6878,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7772,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3758⟩,⟨⟨Z1029,Z5707,Z1029,Z1029⟩,⟨Z1990,Z7068,Z1990,Z1990⟩,Z2958,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4122,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1044,Z5849,Z1044,Z1044⟩,⟨Z2004,Z7075,Z2004,Z2004⟩,(R u50 Z2966 50)⟩,⟨⟨Z273,Z4418,Z273,Z273⟩,⟨(R (R Z1279 u17 17) u57 57),Z6393,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2191,(R (R Z7423 u85 85) u89 89),Z2191,Z2191⟩,(R u125 Z3248 125)⟩,⟨⟨(R u74 Z501 74),Z4740,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1533 32),Z6735,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2362 48),(R Z7575 u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3501⟩,⟨⟨(R Z749 u11 11),Z5121,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1770,(R Z6889 u85 85),Z1770,Z1770⟩,⟨(R u113 Z2612 113),Z7780,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3763⟩⟩,⟨⟨⟨Z141,Z4194,Z141,Z141⟩,⟨(R u118 Z1139 118),(R Z6053 u85 85),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2026,Z7100,Z2026,Z2026⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z305,Z4490,Z305,Z305⟩,⟨Z1362,(R Z6460 u85 85),Z1362,Z1362⟩,⟨(R u75 Z2234 75),Z7459,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3319⟩,⟨⟨(R Z590 u11 11),Z4791,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1575 32),Z6790,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2406 48),Z7614,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3560⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5214,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6944,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,(R u116 (R Z2680 u114 114) 116),Z3856⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4258,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1192,Z6134,Z1192,Z1192⟩,⟨(R u112 Z2065 112),(R Z7126 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3081⟩,⟨⟨Z342,Z4582,Z342,Z342⟩,⟨(R u32 Z1426 32),(R Z6520 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2279 112),Z7498,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3351⟩,⟨⟨Z640,Z4910,Z640,Z640⟩,⟨(R u96 Z1608 96),Z6815,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2453,(R Z7658 u85 85),Z2453,Z2453⟩,Z3644⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z5380,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R Z1893 u33 33),Z6969,(R Z1893 u33 33),(R Z1893 u33 33)⟩,(R Z2812 u51 51),Z3883⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4334,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1221 32),Z6318,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7399 u85 85),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R u125 (R Z3152 u117 117) 125)⟩,⟨⟨Z383,Z4682,Z383,Z383⟩,⟨Z1471,Z6696,Z1471,Z1471⟩,⟨(R u125 Z2333 125),Z7535,(R u125 Z2333 125),(R u125 Z2333 125)⟩,Z3437⟩,⟨⟨(R Z669 u73 73),Z4936,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1649 96),Z6849,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2479 112),(R Z7705 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3703⟩,⟨⟨Z992,Z5560,Z992,Z992⟩,⟨(R u98 Z1957 98),Z7005,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u116 Z2873 116),Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4146,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z1067 u17 17) u53 53),Z5956,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z2013,(R Z7083 u85 85),Z2013,Z2013⟩,Z2991⟩,⟨⟨Z281,Z4434,Z281,Z281⟩,⟨Z1311,(R Z6404 u85 85),Z1311,Z1311⟩,⟨(R Z2214 u11 11),(R Z7431 u85 85),(R Z2214 u11 11),(R Z2214 u11 11)⟩,(R u125 Z3253 125)⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4752,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1547 96),Z6740,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2376 112),(R Z7581 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3510⟩,⟨⟨Z765,Z5145,Z765,Z765⟩,⟨(R (R Z1789 u33 33) u51 51),Z6894,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u113 Z2616 113),Z7799,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3823⟩⟩,⟨⟨⟨Z158,Z4210,Z158,Z158⟩,⟨Z1148,Z6066,Z1148,Z1148⟩,⟨Z2030,(R (R Z7107 u85 85) u89 89),Z2030,Z2030⟩,Z3035⟩,⟨⟨Z317,Z4510,Z317,Z317⟩,⟨(R u75 Z1396 75),(R Z6465 u85 85),(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u48 Z2247 48),Z7470,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3323⟩,⟨⟨(R u75 Z600 75),Z4803,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1580 32),(R Z6795 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2410 48),Z7628,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3591⟩,⟨⟨Z883,Z5265,Z883,Z883⟩,⟨(R u116 Z1852 116),Z6950,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u118 Z2780 118),Z3863⟩⟩,⟨⟨⟨Z194,Z4274,Z194,Z194⟩,⟨(R Z1197 u85 85),Z6143,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2073 112),Z7142,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u116 Z3093 116)⟩,⟨⟨(R Z351 u67 67),Z4618,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1440 96),Z6572,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2286 112),(R Z7504 u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3372⟩,⟨⟨Z647,Z4915,Z647,Z647⟩,⟨(R u32 Z1630 32),(R Z6821 u85 85),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2460 48),(R Z7665 u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3651⟩,⟨⟨Z941,Z5399,Z941,Z941⟩,⟨Z1899,(R Z6975 u85 85),Z1899,Z1899⟩,(R Z2834 u117 117),Z3974⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4358,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1236 96),Z6338,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2162 u10 10) u34 34),Z7404,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,(R u125 (R Z3157 u117 117) 125)⟩,⟨⟨Z391,Z4702,Z391,Z391⟩,⟨(R Z1489 u61 61),Z6716,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2339,Z7542,Z2339,Z2339⟩,Z3451⟩,⟨⟨Z695,Z5053,Z695,Z695⟩,⟨(R u96 Z1653 96),Z6856,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2484 112),(R Z7714 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3716⟩,⟨⟨Z1018,Z5603,Z1018,Z1018⟩,⟨(R u98 Z1963 98),Z7013,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u125 (R u113 Z2924 113) 125),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4162,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1098,Z5980,Z1098,Z1098⟩,⟨Z2017,Z7088,Z2017,Z2017⟩,(R Z2997 u114 114)⟩,⟨⟨Z289,Z4454,Z289,Z289⟩,⟨(R Z1333 u10 10),Z6420,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2223,(R Z7437 u89 89),Z2223,Z2223⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u75 Z548 75),Z4769,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1557 96),Z6779,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2387 112),Z7597,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3522⟩,⟨⟨Z774,Z5189,Z774,Z774⟩,⟨(R (R Z1813 u67 67) u97 97),Z6932,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u116 Z2671 116),Z7813,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3827⟩⟩,⟨⟨⟨Z164,Z4226,Z164,Z164⟩,⟨Z1164,Z6074,Z1164,Z1164⟩,⟨(R u48 Z2039 48),(R Z7114 u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3046⟩,⟨⟨Z323,Z4526,Z323,Z323⟩,⟨(R Z1408 u89 89),(R Z6481 u85 85),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2254 48),Z7484,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3327⟩,⟨⟨Z621,Z4818,Z621,Z621⟩,⟨(R u96 Z1600 96),Z6802,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2430 112),(R (R Z7636 u85 85) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3614⟩,⟨⟨Z897,Z5330,Z897,Z897⟩,⟨(R u116 (R u98 Z1858 98) 116),Z6957,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z3874⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4290,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1203 32),Z6293,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2083,Z7150,Z2083,Z2083⟩,(R u125 Z3132 125)⟩,⟨⟨Z356,Z4642,Z356,Z356⟩,⟨(R u96 Z1450 96),Z6592,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2304,(R Z7510 u85 85),Z2304,Z2304⟩,Z3384⟩,⟨⟨Z654,Z4922,Z654,Z654⟩,⟨(R u32 Z1639 32),(R Z6827 u85 85),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2471 48),(R Z7682 u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3665⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5416,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6983 u89 89),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R Z2839 u117 117),Z3990⟩⟩,⟨⟨⟨Z261,Z4378,Z261,Z261⟩,⟨(R u96 Z1244 96),(R Z6354 u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u98 Z2176 98),(R Z7411 u85 85),(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R Z3184 u54 54)⟩,⟨⟨Z403,Z4718,Z403,Z403⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6720 u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2348,Z7550,Z2348,Z2348⟩,Z3460⟩,⟨⟨Z706,Z5073,Z706,Z706⟩,⟨(R u96 Z1657 96),Z6865,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2514 113),(R Z7728 u89 89),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3737⟩,⟨⟨(R u116 Z1025 116),Z5692,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u118 Z1970 118),Z7020,(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R u125 (R u113 Z2936 113) 125),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4178,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1133,Z5996,Z1133,Z1133⟩,⟨Z2022,(R Z7095 u85 85),Z2022,Z2022⟩,Z3006⟩,⟨⟨(R Z296 u66 66),Z4470,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u74 Z1352 74),Z6440,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u75 Z2230 75),Z7453,(R u75 Z2230 75),(R u75 Z2230 75)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4782,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1561 96),Z6784,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2401,Z7605,Z2401,Z2401⟩,Z3540⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5204,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1818,Z6937,Z1818,Z1818⟩,⟨(R u116 (R Z2675 u114 114) 116),Z7830,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3831⟩⟩,⟨⟨⟨Z185,Z4242,Z185,Z185⟩,⟨Z1180,Z6115,Z1180,Z1180⟩,⟨(R u48 Z2050 48),(R Z7120 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3052⟩,⟨⟨Z334,Z4542,Z334,Z334⟩,⟨(R u32 Z1419 32),(R Z6498 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2269 112),Z7492,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3335⟩,⟨⟨Z631,Z4900,Z631,Z631⟩,⟨(R u96 Z1604 96),Z6809,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2434 112),(R Z7652 u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3618⟩,⟨⟨(R u50 Z902 50),Z5361,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u116 Z1864 116),Z6963,(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z2796,Z3878⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4306,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u32 Z1215 32),(R Z6302 u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2107 u33 33) u57 57),Z7167,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,(R u125 Z3141 125)⟩,⟨⟨Z377,Z4658,Z377,Z377⟩,⟨(R u96 Z1457 96),Z6618,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2319 u61 61),(R Z7518 u89 89),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3395⟩,⟨⟨Z664,Z4927,Z664,Z664⟩,⟨(R u96 Z1645 96),(R Z6835 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2475 112),(R Z7698 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3671⟩,⟨⟨(R Z988 u67 67),Z5430,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R u118 Z1953 118),(R Z6989 u89 89),(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R (R Z2866 u52 52) u54 54),Z4006⟩⟩,⟨⟨⟨Z268,Z4402,Z268,Z268⟩,⟨Z1257,Z6366,Z1257,Z1257⟩,⟨(R u98 (R u74 Z2180 74) 98),Z7416,(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,(R Z3233 u61 61)⟩,⟨⟨(R u1 Z424 1),Z4733,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 Z1522 32),Z6727,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2352 48),(R Z7569 u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3465⟩,⟨⟨Z724,Z5088,Z724,Z724⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6879,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z7773,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3759⟩,⟨⟨(R u116 Z1030 116),Z5738,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1992,Z7069,Z1992,Z1992⟩,Z2959,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4126,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1063 u17 17),Z5859,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z2006,Z7078,Z2006,Z2006⟩,Z2984⟩,⟨⟨Z275,Z4422,Z275,Z275⟩,⟨(R (R Z1280 u17 17) u57 57),Z6395,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2200,(R Z7425 u85 85),Z2200,Z2200⟩,(R u125 Z3249 125)⟩,⟨⟨(R u74 Z504 74),Z4744,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1534 32),(R Z6736 u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2363 48),(R Z7576 u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3503⟩,⟨⟨(R u75 Z761 75),Z5122,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1783,(R Z6890 u89 89),Z1783,Z1783⟩,⟨(R u113 Z2613 113),Z7791,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3764⟩⟩,⟨⟨⟨Z149,Z4198,Z149,Z149⟩,⟨(R u118 Z1140 118),(R Z6054 u85 85),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2027,Z7103,Z2027,Z2027⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z308,Z4494,Z308,Z308⟩,⟨Z1371,(R Z6461 u85 85),Z1371,Z1371⟩,⟨(R u75 Z2235 75),Z7461,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3320⟩,⟨⟨(R Z591 u10 10),Z4794,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1576 32),Z6791,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2407 48),Z7615,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3561⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5236,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u98 Z1848 98),Z6946,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u118 Z2774 118),Z3859⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4262,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1193,Z6137,Z1193,Z1193⟩,⟨(R u112 Z2067 112),Z7137,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u116 Z3086 116)⟩,⟨⟨(R Z347 u67 67),Z4586,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1430 32),(R Z6522 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2280 112),Z7499,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3352⟩,⟨⟨Z643,Z4911,Z643,Z643⟩,⟨Z1624,Z6816,Z1624,Z1624⟩,⟨(R u48 Z2456 48),(R Z7660 u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3645⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z5390,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z6971 u85 85) u89 89),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R (R Z2813 u51 51) u53 53),Z3884⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4338,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1229 96),Z6322,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7400 u89 89),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R u125 (R Z3153 u117 117) 125)⟩,⟨⟨Z385,Z4686,Z385,Z385⟩,⟨Z1477,Z6702,Z1477,Z1477⟩,⟨(R u125 Z2335 125),Z7536,(R u125 Z2335 125),(R u125 Z2335 125)⟩,Z3445⟩,⟨⟨(R Z670 u73 73),Z4948,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1650 96),Z6852,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2480 112),(R Z7708 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3704⟩,⟨⟨Z1010,Z5563,Z1010,Z1010⟩,⟨(R u118 Z1958 118),Z7006,(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u118 (R u116 Z2878 116) 118),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4150,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1068 u17 17) u53 53),Z5970,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z2014,(R Z7084 u89 89),Z2014,Z2014⟩,(R Z2993 u114 114)⟩,⟨⟨Z282,Z4438,Z282,Z282⟩,⟨Z1312,Z6414,Z1312,Z1312⟩,⟨Z2217,(R Z7432 u85 85),Z2217,Z2217⟩,Z3262⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4758,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1548 96),Z6741,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2378 112),(R Z7584 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3515⟩,⟨⟨Z766,Z5148,Z766,Z766⟩,⟨(R (R Z1791 u33 33) u51 51),Z6897,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2617 113),Z7800,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3824⟩⟩,⟨⟨⟨Z159,Z4214,Z159,Z159⟩,⟨Z1149,Z6068,Z1149,Z1149⟩,⟨(R u48 Z2032 48),(R Z7109 u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3041⟩,⟨⟨Z320,Z4514,Z320,Z320⟩,⟨(R u75 Z1403 75),(R Z6466 u85 85),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u48 Z2248 48),Z7471,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3324⟩,⟨⟨(R u75 Z601 75),Z4805,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1581 32),Z6797,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2411 48),Z7630,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3594⟩,⟨⟨Z894,Z5298,Z894,Z894⟩,⟨(R u116 Z1854 116),Z6951,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z3866⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4278,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1198 u85 85),Z6155,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2074 112),Z7143,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3094⟩,⟨⟨(R Z352 u67 67),Z4626,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1444 96),Z6574,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2287 112),(R Z7505 u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3375⟩,⟨⟨Z648,Z4916,Z648,Z648⟩,⟨(R u32 Z1634 32),(R Z6822 u85 85),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2464 48),(R Z7669 u85 85),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3654⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5401,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6978 u85 85),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R Z2835 u117 117),Z3978⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4366,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1238 96),Z6342,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u98 Z2170 98),Z7407,(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3158⟩,⟨⟨Z392,Z4706,Z392,Z392⟩,⟨(R Z1490 u61 61),Z6717,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R u125 Z2340 125),Z7543,(R u125 Z2340 125),(R u125 Z2340 125)⟩,Z3452⟩,⟨⟨(R Z697 u10 10),Z5060,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1654 96),Z6859,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2485 112),(R Z7715 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3719⟩,⟨⟨(R u116 Z1019 116),Z5649,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u118 Z1966 118),Z7014,(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R u113 Z2927 113),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4166,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1100,(R Z5981 u85 85),Z1100,Z1100⟩,⟨Z2018,Z7091,Z2018,Z2018⟩,(R Z2998 u114 114)⟩,⟨⟨Z293,Z4458,Z293,Z293⟩,⟨(R u74 Z1347 74),Z6433,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u75 Z2224 75),(R Z7440 u89 89),(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u75 Z557 75),Z4771,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1558 96),Z6780,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2388 112),Z7598,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3524⟩,⟨⟨Z777,Z5194,Z777,Z777⟩,⟨(R (R Z1814 u67 67) u97 97),Z6933,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u116 Z2672 116),Z7815,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3828⟩⟩,⟨⟨⟨Z166,Z4230,Z166,Z166⟩,⟨Z1165,Z6076,Z1165,Z1165⟩,⟨(R u48 Z2041 48),(R Z7115 u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3047⟩,⟨⟨Z326,Z4530,Z326,Z326⟩,⟨Z1413,(R Z6482 u85 85),Z1413,Z1413⟩,⟨(R u48 Z2259 48),Z7486,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3328⟩,⟨⟨Z622,Z4848,Z622,Z622⟩,⟨(R u96 Z1601 96),Z6804,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2431 112),(R (R Z7639 u85 85) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3615⟩,⟨⟨(R u50 Z898 50),Z5333,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u98 Z1859 98),(R Z6959 u85 85),(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R u118 (R Z2786 u114 114) 118),Z3875⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4294,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1206 32),Z6294,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2084,Z7154,Z2084,Z2084⟩,(R u125 Z3134 125)⟩,⟨⟨Z357,Z4646,Z357,Z357⟩,⟨(R u96 Z1451 96),Z6602,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2310,(R Z7513 u89 89),Z2310,Z2310⟩,Z3385⟩,⟨⟨Z658,Z4923,Z658,Z658⟩,⟨(R u32 Z1642 32),(R Z6830 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2472 112),(R Z7683 u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3666⟩,⟨⟨Z967,Z5417,Z967,Z967⟩,⟨Z1924,(R Z6984 u89 89),Z1924,Z1924⟩,Z2840,Z3994⟩⟩,⟨⟨⟨Z262,Z4382,Z262,Z262⟩,⟨(R u96 Z1245 96),(R Z6357 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u98 (R u74 Z2177 74) 98),(R Z7412 u89 89),(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,(R u125 (R u118 Z3189 118) 125)⟩,⟨⟨Z404,Z4722,Z404,Z404⟩,⟨Z1519,Z6722,Z1519,Z1519⟩,⟨(R u48 Z2349 48),Z7562,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3462⟩,⟨⟨(R u74 Z714 74),Z5080,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1658 96),Z6866,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2519 113),(R Z7730 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3741⟩,⟨⟨Z1027,Z5704,Z1027,Z1027⟩,⟨Z1977,Z7032,Z1977,Z1977⟩,Z2946,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4182,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u118 Z1134 118),Z6000,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2023,(R Z7096 u89 89),Z2023,Z2023⟩,Z3009⟩,⟨⟨(R Z298 u66 66),Z4474,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u74 Z1353 74),(R (R Z6449 u85 85) u89 89),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u75 Z2231 75),Z7454,(R u75 Z2231 75),(R u75 Z2231 75)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4784,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1570,Z6785,Z1570,Z1570⟩,⟨(R u48 Z2402 48),Z7608,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3555⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5206,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1844 u34 34) u52 52),Z6938,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u116 (R Z2676 u114 114) 116),Z7849,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3852⟩⟩,⟨⟨⟨Z186,Z4246,Z186,Z186⟩,⟨Z1181,(R Z6121 u85 85),Z1181,Z1181⟩,⟨(R u112 Z2058 112),(R Z7121 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3075⟩,⟨⟨Z335,Z4550,Z335,Z335⟩,⟨(R u32 Z1420 32),(R Z6501 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2273 112),Z7493,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3337⟩,⟨⟨Z632,Z4904,Z632,Z632⟩,⟨(R u96 Z1605 96),Z6810,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2435 112),(R Z7653 u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3619⟩,⟨⟨(R u50 Z903 50),Z5362,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1871,Z6964,Z1871,Z1871⟩,Z2797,Z3880⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4310,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1216 32),(R Z6306 u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2108 u33 33) u57 57),Z7168,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,(R u125 Z3143 125)⟩,⟨⟨Z378,Z4666,Z378,Z378⟩,⟨(R u96 Z1458 96),Z6640,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u125 Z2327 125),(R Z7520 u89 89),(R u125 Z2327 125),(R u125 Z2327 125)⟩,Z3397⟩,⟨⟨(R Z665 u73 73),Z4933,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1646 96),(R Z6836 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2476 112),(R Z7701 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3684⟩,⟨⟨Z989,Z5464,Z989,Z989⟩,⟨Z1954,(R Z6990 u89 89),Z1954,Z1954⟩,(R u118 (R u116 Z2867 116) 118),Z4010⟩⟩,⟨⟨⟨Z269,Z4406,Z269,Z269⟩,⟨Z1260,Z6367,Z1260,Z1260⟩,⟨(R u74 Z2181 74),Z7419,(R u74 Z2181 74),(R u74 Z2181 74)⟩,(R Z3234 u61 61)⟩,⟨⟨(R u1 Z426 1),Z4734,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1523 32),Z6728,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2359 48),(R Z7570 u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3467⟩,⟨⟨(R Z746 u11 11),Z5092,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z6886,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z7774,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3760⟩,⟨⟨(R u116 Z1031 116),Z5744,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1993,(R Z7070 u85 85),Z1993,Z1993⟩,(R u50 Z2961 50),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4130,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5870,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2007,Z7079,Z2007,Z2007⟩,Z2985⟩,⟨⟨Z276,Z4426,Z276,Z276⟩,⟨Z1307,(R Z6401 u85 85),Z1307,Z1307⟩,⟨Z2203,(R Z7427 u85 85),Z2203,Z2203⟩,(R u125 Z3251 125)⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4746,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1535 32),(R Z6737 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2364 48),(R Z7579 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3505⟩,⟨⟨(R u75 Z762 75),Z5127,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6892,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2614 113),Z7792,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3820⟩⟩,⟨⟨⟨Z153,Z4202,Z153,Z153⟩,⟨(R u118 Z1141 118),(R Z6056 u85 85),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2028,Z7104,Z2028,Z2028⟩,Z3031⟩,⟨⟨Z309,Z4498,Z309,Z309⟩,⟨Z1375,(R Z6462 u85 85),Z1375,Z1375⟩,⟨Z2236,Z7465,Z2236,Z2236⟩,Z3321⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4795,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u32 Z1577 32),Z6793,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2408 48),Z7616,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3566⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5242,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u116 Z1850 116),(R Z6947 u85 85),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u118 Z2775 118),Z3860⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4266,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1195 u85 85),Z6140,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2070 112),Z7138,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u116 Z3087 116)⟩,⟨⟨(R Z348 u67 67),Z4606,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1431 32),(R Z6525 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2281 112),(R (R Z7501 u85 85) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3353⟩,⟨⟨Z644,Z4912,Z644,Z644⟩,⟨(R u32 Z1628 32),(R (R Z6818 u85 85) u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2457 48),(R Z7663 u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3647⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z5393,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6973 u85 85),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z2821,Z3885⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4346,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1232 96),Z6324,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2135 u73 73) u97 97),Z7402,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R u125 (R Z3155 u117 117) 125)⟩,⟨⟨Z386,Z4690,Z386,Z386⟩,⟨Z1483,Z6703,Z1483,Z1483⟩,⟨(R u125 Z2337 125),Z7537,(R u125 Z2337 125),(R u125 Z2337 125)⟩,Z3446⟩,⟨⟨Z671,Z4950,Z671,Z671⟩,⟨(R u96 Z1651 96),Z6853,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2481 112),(R Z7709 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3706⟩,⟨⟨(R Z1014 u52 52),Z5564,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u118 Z1960 118),Z7007,(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u118 Z2882 118),Z4038⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),Z4154,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,⟨Z1095,Z5974,Z1095,Z1095⟩,⟨Z2015,Z7086,Z2015,Z2015⟩,(R Z2994 u114 114)⟩,⟨⟨Z287,Z4446,Z287,Z287⟩,⟨Z1314,Z6416,Z1314,Z1314⟩,⟨Z2218,(R Z7435 u89 89),Z2218,Z2218⟩,Z3264⟩,⟨⟨(R u75 Z544 75),Z4760,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1549 96),Z6745,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2385 112),(R Z7585 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3519⟩,⟨⟨(R u75 Z768 75),Z5178,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1796,Z6898,Z1796,Z1796⟩,⟨(R u116 Z2662 116),Z7801,(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3825⟩⟩,⟨⟨⟨Z161,Z4218,Z161,Z161⟩,⟨Z1160,Z6070,Z1160,Z1160⟩,⟨(R u48 Z2035 48),(R Z7110 u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3044⟩,⟨⟨Z321,Z4518,Z321,Z321⟩,⟨(R u75 Z1405 75),(R Z6477 u85 85),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u48 Z2249 48),Z7472,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3325⟩,⟨⟨(R u74 Z606 74),Z4808,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1582 32),Z6798,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2428 112),(R (R Z7634 u85 85) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3595⟩,⟨⟨Z895,Z5304,Z895,Z895⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6952,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z3868⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4282,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1200 u85 85),Z6156,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2076 112),Z7145,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u116 Z3098 116)⟩,⟨⟨Z353,Z4630,Z353,Z353⟩,⟨(R u96 Z1445 96),Z6588,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2292,(R Z7508 u85 85),Z2292,Z2292⟩,Z3378⟩,⟨⟨Z652,Z4920,Z652,Z652⟩,⟨(R u32 Z1636 32),(R Z6825 u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2467 48),(R Z7670 u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3661⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5413,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6979 u85 85),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,(R Z2836 u117 117),Z3982⟩⟩,⟨⟨⟨Z247,Z4370,Z247,Z247⟩,⟨(R u96 Z1241 96),Z6350,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u98 (R u74 Z2171 74) 98),Z7408,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,(R (R Z3179 u54 54) u61 61)⟩,⟨⟨Z400,Z4710,Z400,Z400⟩,⟨(R u125 Z1502 125),Z6718,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u125 Z2341 125),Z7544,(R u125 Z2341 125),(R u125 Z2341 125)⟩,Z3454⟩,⟨⟨(R u74 Z702 74),Z5070,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1655 96),Z6860,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2487 112),(R Z7716 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3733⟩,⟨⟨(R u116 Z1022 116),Z5658,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u118 (R u98 Z1967 98) 118),Z7018,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,(R u125 (R u113 Z2930 113) 125),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4170,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1101,(R Z5982 u85 85),Z1101,Z1101⟩,⟨Z2019,Z7092,Z2019,Z2019⟩,Z2999⟩,⟨⟨(R Z294 u66 66),Z4462,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u74 Z1349 74),Z6436,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u75 Z2225 75),(R Z7441 u89 89),(R u75 Z2225 75),(R u75 Z2225 75)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4777,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1559 96),(R Z6781 u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2389 112),Z7601,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3525⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5198,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6934 u85 85),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u116 Z2673 116),Z7827,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3829⟩⟩,⟨⟨⟨Z167,Z4234,Z167,Z167⟩,⟨Z1167,Z6110,Z1167,Z1167⟩,⟨(R u48 Z2047 48),(R Z7116 u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3049⟩,⟨⟨Z328,Z4534,Z328,Z328⟩,⟨(R u32 Z1414 32),(R Z6483 u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2260 48),(R Z7489 u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3331⟩,⟨⟨Z628,Z4854,Z628,Z628⟩,⟨(R u96 Z1602 96),(R Z6806 u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2432 112),(R (R Z7640 u85 85) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3616⟩,⟨⟨(R u50 Z899 50),Z5338,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u116 (R u98 Z1860 98) 116),(R Z6960 u89 89),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,Z2787,Z3876⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4298,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u32 Z1210 32),Z6298,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2104 u33 33) u57 57),Z7155,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,(R u125 Z3135 125)⟩,⟨⟨Z359,Z4650,Z359,Z359⟩,⟨(R u96 Z1452 96),Z6613,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2313,(R Z7514 u89 89),Z2313,Z2313⟩,Z3386⟩,⟨⟨Z659,Z4924,Z659,Z659⟩,⟨(R u96 Z1643 96),(R Z6831 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2473 112),(R Z7685 u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3668⟩,⟨⟨(R Z985 u67 67),Z5423,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R Z1948 u54 54),(R Z6985 u89 89),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R (R Z2862 u52 52) u54 54),Z3998⟩⟩,⟨⟨⟨Z263,Z4390,Z263,Z263⟩,⟨(R u96 Z1247 96),(R Z6358 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u74 Z2178 74),Z7414,(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R u125 (R u118 Z3193 118) 125)⟩,⟨⟨Z405,Z4726,Z405,Z405⟩,⟨(R u32 Z1520 32),Z6723,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2350 48),Z7564,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3463⟩,⟨⟨(R u74 Z715 74),Z5081,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u98 Z1749 98),Z6867,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u117 117),Z7769,(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u117 117)⟩,Z3756⟩,⟨⟨(R u116 Z1028 116),Z5706,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1989,Z7034,Z1989,Z1989⟩,(R u50 Z2957 50),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4186,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u118 Z1137 118),Z6018,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2024,Z7098,Z2024,Z2024⟩,Z3018⟩,⟨⟨(R Z299 u66 66),Z4478,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1355 u89 89),(R (R Z6450 u85 85) u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2232,Z7457,Z2232,Z2232⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4785,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1572,Z6786,Z1572,Z1572⟩,⟨(R u48 Z2403 48),Z7609,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3557⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5208,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 Z1845 98),Z6939,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u116 (R Z2677 u114 114) 116),Z3854⟩⟩,⟨⟨⟨Z187,Z4250,Z187,Z187⟩,⟨Z1184,(R Z6126 u89 89),Z1184,Z1184⟩,⟨(R u112 Z2061 112),(R Z7124 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3078 u52 52)⟩,⟨⟨Z336,Z4558,Z336,Z336⟩,⟨(R u32 Z1424 32),(R Z6502 u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2274 112),Z7494,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3339⟩,⟨⟨Z634,Z4906,Z634,Z634⟩,⟨(R u96 Z1606 96),Z6811,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2436 112),(R Z7656 u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3620⟩,⟨⟨Z920,Z5374,Z920,Z920⟩,⟨Z1873,Z6967,Z1873,Z1873⟩,Z2807,Z3881⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4314,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u32 Z1218 32),Z6314,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2109 u33 33) u57 57),Z7170,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,(R u125 Z3147 125)⟩,⟨⟨Z379,Z4670,Z379,Z379⟩,⟨Z1463,Z6642,Z1463,Z1463⟩,⟨(R u125 Z2329 125),Z7531,(R u125 Z2329 125),(R u125 Z2329 125)⟩,Z3433⟩,⟨⟨(R Z666 u73 73),Z4934,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1647 96),(R Z6837 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2477 112),(R Z7702 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3699⟩,⟨⟨Z990,Z5484,Z990,Z990⟩,⟨(R u98 Z1955 98),Z7001,(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R u118 Z2869 118),Z4014⟩⟩,⟨⟨⟨Z270,Z4410,Z270,Z270⟩,⟨Z1266,Z6372,Z1266,Z1266⟩,⟨(R u98 (R u74 Z2182 74) 98),Z7420,(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,(R Z3235 u61 61)⟩,⟨⟨(R u74 Z497 74),Z4736,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1530 32),Z6729,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2360 48),(R Z7571 u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3498⟩,⟨⟨(R Z747 u11 11),Z5097,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6887,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7778,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3761⟩,⟨⟨(R u116 Z1035 116),Z5749,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1996,(R Z7071 u89 89),Z1996,Z1996⟩,Z2962,Z4106⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26711 ok26711)
