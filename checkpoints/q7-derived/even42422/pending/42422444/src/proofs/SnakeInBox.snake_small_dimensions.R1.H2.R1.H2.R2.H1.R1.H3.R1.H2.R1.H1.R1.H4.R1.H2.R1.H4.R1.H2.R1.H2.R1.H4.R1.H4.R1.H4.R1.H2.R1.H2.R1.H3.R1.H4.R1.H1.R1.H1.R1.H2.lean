import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s37099 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3424599) (lf 8781596028473365381162) (lf 1106053)) (node (lf 61026049777679) (lf 9150485872852442087464) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921925) (lf 882794047180668942) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960523) (lf 107761535320076) (lf 7449960523) (lf 7449960523))) (node (node (lf 9346855575561) (lf 1144026468625399884) (lf 134153975529546) (lf 9346855575561)) (node (lf 65425170161703) (lf 8043708253324154880046) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728595) (lf 945847192018108454) (lf 1728595) (lf 1728595)) (node (lf 136905641074869) (lf 8560181040999756775438) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120409073901723) (lf 7896044212248988041232) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091037) (lf 9298276008120105762874) (lf 16980091037) (lf 16980091037)) (node (lf 14564384969) (lf 17248977012) (lf 14564384969) (lf 14564384969)) (node (lf 13946306035956746764346) (lf 9076689881661633511450) (lf 13946306035956746764346) (lf 13946306035956746764346))) (node (node (lf 127004935774343) (lf 7379454321087469649950) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412670170696942895236) (lf 9372063014101892137072) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114587295) (lf 1071950177184858120) (lf 17114587295) (lf 17114587295)) (node (lf 3195173) (lf 9076843009546522525732) (lf 3195173) (lf 3195173)))) (node (node (node (lf 22541666230281) (lf 3178857) (lf 8781541999571487998020) (lf 22541666230281)) (node (lf 8781505959783715651750) (lf 9298140890235679752232) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 990904631520952460) (lf 1157555955648282638) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826438094895) (lf 134149814779916) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 679963) (lf 6198808649475800924176) (lf 9076897090125446414440) (lf 679963)) (node (lf 16577454263) (lf 9372026949020989390894) (lf 16577454263) (lf 16577454263)) (node (lf 64327403610181) (lf 11408850977) (lf 64327403610181) (lf 64327403610181)) (node (lf 65428660084791) (lf 8781695092272004923406) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10551960982613844549646) (lf 9372062961325334003728) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12819226783) (lf 9150666034429723279432) (lf 12819226783) (lf 12819226783)) (node (lf 6107586587) (lf 1107962482066030600) (lf 6107586587) (lf 6107586587)) (node (lf 1153061708313116862) (lf 9076897047244492931098) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 97318121824421) (lf 7896044219945569435678) (lf 97318121824421) (lf 97318121824421)) (node (lf 127007486173319) (lf 107762944606216) (lf 127007486173319) (lf 127007486173319)) (node (lf 1712289) (lf 1044946171204288520) (lf 1712289) (lf 1712289)) (node (lf 3457325) (lf 7305793449980110340134) (lf 3457325) (lf 3457325)))) (node (node (node (lf 95117487743109) (lf 3539313) (lf 9003083072441500418116) (lf 95117487743109)) (node (lf 16174686383) (lf 9298077842039919706156) (lf 16174686383) (lf 16174686383)) (node (lf 131405532717255) (lf 945844442769276954) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 7453223274187839537166) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 116560313417860) (lf 7526983229984559317008) (lf 116560313417860) (lf 116560313417860)) (node (lf 16711622837) (lf 7896134305132256542774) (lf 16711622837) (lf 16711622837)) (node (lf 16443416773) (lf 1157560357318737988) (lf 16443416773) (lf 16443416773)) (node (lf 2039929) (lf 9002749782979330211866) (lf 2039929) (lf 2039929))) (node (node (lf 1351717) (lf 6420178592157042720796) (lf 1351717) (lf 1351717)) (node (lf 2105533) (lf 9298122896727891165262) (lf 2105533) (lf 2105533)) (node (lf 6241869901) (lf 882790193923571720) (lf 6241869901) (lf 6241869901)) (node (lf 3416479) (lf 93469494558756) (lf 3416479) (lf 3416479))) (node (node (lf 1342130966160048171) (lf 8855419026968287068190) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 57729259970569) (lf 141303753916424) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 1108019656671526920) (lf 15369543845) (lf 15369543845)) (node (lf 3178821) (lf 115459861659686) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1216014782356914191) (lf 3244411) (lf 9076843028238220197958) (lf 1216014782356914191)) (node (lf 1387172460931514421) (lf 7896026214343152943150) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 5436448841) (lf 891802896977936420) (lf 5436448841) (lf 5436448841)) (node (lf 7852679251) (lf 7748398200965493506062) (lf 7852679251) (lf 7852679251))) (node (node (lf 1253401) (lf 7895981161854204739600) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 7896134307331279798330) (lf 105015911211163) (lf 105015911211163)) (node (lf 14430134471) (lf 1157555959674814538) (lf 14430134471) (lf 14430134471)) (node (lf 8523849787) (lf 8781415875692177211418) (lf 8523849787) (lf 8523849787))) (node (node (lf 1026919682631073957) (lf 8855274910680699322396) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 178125984563269) (lf 8855419057754612645974) (lf 178125984563269) (lf 178125984563269)) (node (lf 1826911) (lf 1098968476816801800) (lf 1826911) (lf 1826911)) (node (lf 3490065) (lf 8781541981979301953572) (lf 3490065) (lf 3490065))) (node (node (lf 97318390292621) (lf 7379517376979811090472) (lf 97318390292621) (lf 97318390292621)) (node (lf 50033081294923) (lf 10805673996) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129453998121) (lf 7231862344203410636812) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260747) (lf 9002893906963499352106) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1155205) (lf 3408225) (lf 8781695107665167712298) (lf 1155205)) (node (lf 97318524477583) (lf 9371864816135868874792) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249052440094493409292) (lf 909805195020738574) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 7181262891) (lf 108861046964236) (lf 7181262891) (lf 7181262891))) (node (node (lf 44531361898505) (lf 1144034165206794330) (lf 8781695129655400267858) (lf 44531361898505)) (node (lf 1515703) (lf 9371873826633658515502) (lf 1515703) (lf 1515703)) (node (lf 6107603027) (lf 17248337958) (lf 6107603027) (lf 6107603027)) (node (lf 1135043461982748852) (lf 9076689875064563744782) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 119859250954395) (lf 7527172381168909221904) (lf 119859250954395) (lf 119859250954395)) (node (lf 4228309023) (lf 8855365006862502707272) (lf 4228309023) (lf 4228309023)) (node (lf 16711885013) (lf 1157560360539963508) (lf 16711885013) (lf 16711885013)) (node (lf 14020102025498824769596) (lf 8781596019677272358938) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1035927981531660455) (lf 7379481342685233922078) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1468220762757857351) (lf 141303216980001) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827033) (lf 909834881834975240) (lf 1827033) (lf 1827033)) (node (lf 3162407) (lf 9003083054849314373668) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188972293469110281) (lf 3211631) (lf 8781560013969997512772) (lf 1188972293469110281)) (node (lf 8781505959233624260750) (lf 9298275998224501112872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232104534087) (lf 1107974028549603342) (lf 52232104534087) (lf 52232104534087)) (node (lf 13503584176538449985582) (lf 9076897039547911536652) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14295474329) (lf 7379400270195359711248) (lf 9076897093423981297774) (lf 14295474329)) (node (lf 8120639543) (lf 9371765743541136310324) (lf 8120639543) (lf 8120639543)) (node (lf 119311307530437) (lf 1071950180607967274) (lf 119311307530437) (lf 119311307530437)) (node (lf 13798705064518622036022) (lf 135249460641806) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 12819095695) (lf 8043483061248158040088) (lf 12819095695) (lf 12819095695)) (node (lf 516145) (lf 9372062992111659581512) (lf 516145) (lf 516145)) (node (lf 121510733373595) (lf 882783596853706760) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056893) (lf 7453232293481722200100) (lf 1056893) (lf 1056893))) (node (node (lf 128105521160359) (lf 9297996769550045495326) (lf 128105521160359) (lf 128105521160359)) (node (lf 8486466154191170060422) (lf 141300532297736) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892581) (lf 1044950569250865160) (lf 1892581) (lf 1892581)) (node (lf 3506485) (lf 8781532975879558823974) (lf 3506485) (lf 3506485)))) (node (node (node (lf 112711552966797) (lf 3252619) (lf 8560199086184591867974) (lf 112711552966797)) (node (lf 11879653521) (lf 9371873825534146887724) (lf 11879653521) (lf 11879653521)) (node (lf 131405532717199) (lf 10805788698) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 8781388847497343172622) (lf 1974385) (lf 1974385))) (node (node (lf 12282175623) (lf 8855148803294062952464) (lf 12282175623) (lf 12282175623)) (node (lf 9150418326558640242840) (lf 8855419040162426601526) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 65426915254343) (lf 1044943976006484038) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955258445950812216) (lf 7305658335394219212826) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 160531650773029) (lf 9371657643955939688476) (lf 160531650773029) (lf 160531650773029)) (node (lf 1450145) (lf 9298140911126400680014) (lf 1450145) (lf 1450145)) (node (lf 6241755165) (lf 10334978056) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 7305793448880598712356) (lf 3547567) (lf 3547567))) (node (node (lf 129205167038635) (lf 9372026940224896368670) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595147973) (lf 1157515273583230988) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 7305550241306580729868) (lf 15638257863) (lf 15638257863)) (node (lf 3293509) (lf 9003056034351061729318) (lf 3293509) (lf 3293509)))) (node (node (node (lf 96216999387271) (lf 3391869) (lf 9003083073541012045894) (lf 96216999387271)) (node (lf 16443187381) (lf 7896044228741662457902) (lf 16443187381) (lf 16443187381)) (node (lf 5436416017) (lf 945846092506480676) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 9002776797980024717326) (lf 2007157) (lf 2007157))) (node (node (lf 1515673) (lf 6862972500923845558288) (lf 1515673) (lf 1515673)) (node (lf 4094074925) (lf 9371873833230728282170) (lf 4094074925) (lf 4094074925)) (node (lf 16577650887) (lf 14094180434) (lf 16577650887) (lf 16577650887)) (node (lf 8389484603) (lf 7748515301152875118618) (lf 8389484603) (lf 8389484603))) (node (node (lf 1368103) (lf 7527172387765978988572) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 9150666042126304673878) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376054815) (lf 891803990382395400) (lf 6376054815) (lf 6376054815)) (node (lf 3473689) (lf 8560199067492894195748) (lf 3473689) (lf 3473689))) (node (node (lf 97318390243469) (lf 9371765736944066543656) (lf 97318390243469) (lf 97318390243469)) (node (lf 1486246157188956235) (lf 1098955282677243916) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 128108608430249) (lf 90169349013516) (lf 128108608430249) (lf 128108608430249)) (node (lf 3457357) (lf 8560181056392919564330) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1613957) (lf 3514795) (lf 134151828045866) (lf 1613957)) (node (lf 131403384971431) (lf 9150512894450206359592) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713566560397) (lf 945833995731091470) (lf 112713566560397) (lf 112713566560397)) (node (lf 130857655943338) (lf 8560235083095773691916) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 82209907429036952849055752) (lf 1144052856904466556) (lf 134154512400466) (lf 82209907429036952849055752)) (node (lf 16577405111) (lf 9150548926545760272430) (lf 16577405111) (lf 16577405111)) (node (lf 12470512453668972429395) (lf 1107976778603741222) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 9298276040562678857908) (lf 8781559984283183562766) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10537361549) (lf 7600977371862391160848) (lf 10537361549) (lf 10537361549)) (node (lf 8523341855) (lf 8043744296414825070664) (lf 8523341855) (lf 8523341855)) (node (lf 16711884953) (lf 882782497342062600) (lf 16711884953) (lf 16711884953)) (node (lf 2089087) (lf 8781695098869074690074) (lf 2089087) (lf 2089087))) (node (node (lf 1384489) (lf 8855220868584682405918) (lf 1384489) (lf 1384489)) (node (lf 179226167328839) (lf 141296773742600) (lf 179226167328839) (lf 179226167328839)) (node (lf 1810649) (lf 1107993268392067080) (lf 1810649) (lf 1810649)) (node (lf 3326247) (lf 7305676356389798494246) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1155085) (lf 3309935) (lf 8781596042767016542276) (lf 1155085)) (node (lf 3288702993) (lf 7527055302971760164908) (lf 3288702993) (lf 3288702993)) (node (lf 61029271330887) (lf 747686059164614682) (lf 61029271330887) (lf 61029271330887)) (node (lf 140203907735727) (lf 84671925010446) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12147990661) (lf 9371648630159615164432) (lf 12147990661) (lf 12147990661)) (node (lf 8120639529) (lf 8043618185729653817398) (lf 8120639529) (lf 8120639529)) (node (lf 14832804051) (lf 1157560355573907498) (lf 14832804051) (lf 14832804051)) (node (lf 136905775308983) (lf 6272631660065350516762) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 270367) (lf 8043492068447412797464) (lf 270367) (lf 270367)) (node (lf 1564861) (lf 9150666036628746534988) (lf 1564861) (lf 1564861)) (node (lf 120410684874907) (lf 1044913185854963720) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105597) (lf 8781397866791225835556) (lf 2105597) (lf 2105597))) (node (node (lf 1044931881915957412) (lf 9150485867354883948574) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 48933166964805) (lf 141302814277640) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892547) (lf 1108000964973576200) (lf 1892547) (lf 1892547)) (node (lf 3522871) (lf 108862791794726) (lf 3522871) (lf 3522871)))) (node (node (node (lf 918828892453732493) (lf 3408249) (lf 9076707920249398837318) (lf 918828892453732493)) (node (lf 12483739828) (lf 9372026947921477763116) (lf 12483739828) (lf 12483739828)) (node (lf 8191291231262545068174) (lf 1157559254988521498) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192074449) (lf 7453232281387094294542) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14429708423) (lf 6420223621556246741008) (lf 14429708423) (lf 14429708423)) (node (lf 4228341803) (lf 9372026953419035902006) (lf 4228341803) (lf 4228341803)) (node (lf 119311441748167) (lf 1157555959406379078) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456473) (lf 91269800181786) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 95119098552453) (lf 6715398554930970476572) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 9372026966613175435342) (lf 1614019) (lf 1614019)) (node (lf 16980353243) (lf 765702099425329160) (lf 16980353243) (lf 16980353243)) (node (lf 3326217) (lf 107763145932836) (lf 3326217) (lf 3326217))) (node (node (lf 128655344107691) (lf 7600842277067709333544) (lf 128655344107691) (lf 128655344107691)) (node (lf 128107668906181) (lf 882794047046451212) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 9002650696090946486284) (lf 16040911015) (lf 16040911015)) (node (lf 3227975) (lf 135251071254566) (lf 3227975) (lf 3227975)))) (node (node (node (lf 113811198697607) (lf 3539327) (lf 115462277578826) (lf 113811198697607)) (node (lf 1482917) (lf 9297996778346138517550) (lf 1482917) (lf 1482917)) (node (lf 16174948559) (lf 1157560355171254308) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867093) (lf 7748515294555805351950) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 32437673631771) (lf 8855220860888101011472) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107381) (lf 9371909862027747311674) (lf 12685107381) (lf 12685107381)) (node (lf 5973401625) (lf 1157560358258262098) (lf 5973401625) (lf 5973401625)) (node (lf 8523702363) (lf 9002893898167406329882) (lf 8523702363) (lf 8523702363))) (node (node (lf 161631296618535) (lf 8043744272225569259548) (lf 161631296618535) (lf 161631296618535)) (node (lf 125907571875973) (lf 9372062999808240975958) (lf 125907571875973) (lf 125907571875973)) (node (lf 14967070935) (lf 1071947978161569800) (lf 14967070935) (lf 14967070935)) (node (lf 3440925) (lf 9076707901557701165092) (lf 3440925) (lf 3440925))) (node (node (lf 846773498580123788) (lf 9150422822457658785832) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 129207314784459) (lf 738668406630522894) (lf 129207314784459) (lf 129207314784459)) (node (lf 9150666052579048063176) (lf 8560036924712169029644) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195219) (lf 9076689890457726533674) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 13355835527) (lf 3228003) (lf 9076897056040585953322) (lf 13355835527)) (node (lf 131404458746023) (lf 9150548923247225389096) (lf 131404458746023) (lf 131404458746023)) (node (lf 990906280989769924) (lf 9529729038) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129856929839) (lf 9076743917160580661260) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 114910844559501) (lf 6715299469142098378768) (lf 9076897078030818508882) (lf 114910844559501)) (node (lf 16577388711) (lf 9298140893534214635566) (lf 16577388711) (lf 16577388711)) (node (lf 119860996235458) (lf 1157533967294447658) (lf 119860996235458) (lf 119860996235458)) (node (lf 69827109511255) (lf 115458251046926) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12684861581) (lf 7896134284241535614992) (lf 12684861581) (lf 12684861581)) (node (lf 17114325179) (lf 9371909869724328706120) (lf 17114325179) (lf 17114325179)) (node (lf 6376087627) (lf 1044912086343319560) (lf 6376087627) (lf 6376087627)) (node (lf 115457138711701987074490430) (lf 134150754304026) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 57727112241189) (lf 7379517371482252951582) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023060679) (lf 91270269943816) (lf 127008023060679) (lf 127008023060679)) (node (lf 1777873) (lf 1071965570347876360) (lf 1777873) (lf 1777873)) (node (lf 3244331) (lf 93469628776486) (lf 3244331) (lf 3244331)))) (node (node (node (lf 42334217805837) (lf 3441009) (lf 8781695121958818873412) (lf 42334217805837)) (node (lf 7583703057) (lf 8043618180232095678508) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967755) (lf 891801247240732698) (lf 131405666967755) (lf 131405666967755)) (node (lf 131407143362735) (lf 6125057700878335901710) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 98966516727940) (lf 6641539514444890226704) (lf 98966516727940) (lf 98966516727940)) (node (lf 12416639129) (lf 9150485880549023481910) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771141) (lf 1044942876494856260) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144050661371723958) (lf 7748371185964799000602) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1319071) (lf 9371765728147973521432) (lf 1319071) (lf 1319071)) (node (lf 2105535) (lf 9372081008709192351820) (lf 2105535) (lf 2105535)) (node (lf 999920078253801626) (lf 1107963581577674760) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3219847) (lf 7305676355290286866468) (lf 3219847) (lf 3219847))) (node (node (lf 1400875) (lf 8855364983772758523934) (lf 1400875) (lf 1400875)) (node (lf 57730333745223) (lf 130852689133576) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241477) (lf 1108013059601661960) (lf 15638241477) (lf 15638241477)) (node (lf 3440961) (lf 8560199068592405823526) (lf 3440961) (lf 3440961)))) (node (node (node (lf 43432789811215) (lf 3506553) (lf 9002956972751445442630) (lf 43432789811215)) (node (lf 1523894) (lf 7600869301964008489006) (lf 1523894) (lf 1523894)) (node (lf 8781650092016033906830) (lf 1157516374705487908) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818464106941382832) (lf 9076545759876487626766) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 117658348617862) (lf 6420241635954756255760) (lf 117658348617862) (lf 117658348617862)) (node (lf 12685107355) (lf 8043681238323460374586) (lf 12685107355) (lf 12685107355)) (node (lf 122609976631495) (lf 1157540566511796298) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854496202495295672) (lf 7231889373497756303386) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 125905424130181) (lf 7895990175650529263644) (lf 125905424130181) (lf 125905424130181)) (node (lf 1613893) (lf 9150566961834990714964) (lf 1613893) (lf 1613893)) (node (lf 14832803997) (lf 945846087204503560) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 7453376408669798318116) (lf 3244303) (lf 3244303))) (node (node (lf 33538124898341) (lf 9150368779262130241576) (lf 33538124898341) (lf 33538124898341)) (node (lf 1044953874296258756) (lf 945844441829752844) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9076870068535266164902) (lf 84671790792716) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539273) (lf 7748515309948968140842) (lf 3539273) (lf 3539273)))) (node (node (node (lf 927837190414786694) (lf 1135014320159031342) (lf 127556905664586) (lf 927837190414786694)) (node (lf 12685058213) (lf 9150485876150976970798) (lf 12685058213) (lf 12685058213)) (node (lf 14027432081) (lf 1157532867514368038) (lf 14027432081) (lf 14027432081)) (node (lf 13724936103172250681428) (lf 9002893891570336563214) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 3959676955) (lf 7379517363785671557136) (lf 3959676955) (lf 3959676955)) (node (lf 12685058221) (lf 9371927876426256826426) (lf 12685058221) (lf 12685058221)) (node (lf 8120901705) (lf 1157559260223012968) (lf 8120901705) (lf 8120901705)) (node (lf 7181393979) (lf 8560181047596826542106) (lf 7181393979) (lf 7181393979))) (node (node (lf 96218610196615) (lf 9371927859933582409756) (lf 96218610196615) (lf 96218610196615)) (node (lf 125908377182341) (lf 9298276025712291807322) (lf 125908377182341) (lf 125908377182341)) (node (lf 14967038159) (lf 909820588183601160) (lf 14967038159) (lf 14967038159)) (node (lf 3473695) (lf 9002956954059747770404) (lf 3473695) (lf 3473695))) (node (node (lf 25841409253391) (lf 7600959370658021179432) (lf 25841409253391) (lf 25841409253391)) (node (lf 1053955576194228418) (lf 747686058359308302) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 9150666052579047833768) (lf 93467883945996) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3391829) (lf 9002920928561263624234) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 1597573) (lf 3490135) (lf 9002956957358282653738) (lf 1597573)) (node (lf 97318524510375) (lf 9298059825442386935848) (lf 97318524510375) (lf 97318524510375)) (node (lf 51132458688581) (lf 1157532865903755278) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449960491) (lf 8781532961585907662860) (lf 7449960491) (lf 7449960491))) (node (node (lf 26939175854093) (lf 981897981551394894) (lf 9076870052035007725642) (lf 26939175854093)) (node (lf 1396180759832100919) (lf 8855364992568851546158) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 50033618231379) (lf 1157540564095877158) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664330421) (lf 108861181181966) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 102265185861787) (lf 8043618164838932889616) (lf 102265185861787) (lf 102265185861787)) (node (lf 4228341791) (lf 9372062984415078187066) (lf 4228341791) (lf 4228341791)) (node (lf 16711885015) (lf 17248993398) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 111061009776666) (lf 2072701) (lf 2072701))) (node (node (lf 127005875364007) (lf 9150341752166807830558) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172895966150788) (lf 9372081028500401651824) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 778329) (lf 1098971775351734280) (lf 778329) (lf 778329)) (node (lf 3227941) (lf 130852890460196) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40133852274697) (lf 3211625) (lf 7748542345840383574084) (lf 40133852274697)) (node (lf 8781442908838841073806) (lf 9371927866530652176424) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 990906280989720716) (lf 1098956382188871694) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13503584177088541573198) (lf 135249326424076) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 18388500506) (lf 6420169578360718196752) (lf 134156391448686) (lf 18388500506)) (node (lf 16577388711) (lf 9298276001523035996206) (lf 16577388711) (lf 16577388711)) (node (lf 64327672045637) (lf 11409825834) (lf 64327672045637) (lf 64327672045637)) (node (lf 69826975031351) (lf 9076842997451894620174) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10671579279) (lf 9372080975723843518480) (lf 10671579279) (lf 10671579279)) (node (lf 17114325167) (lf 9298239987019668127816) (lf 17114325167) (lf 17114325167)) (node (lf 6107521051) (lf 693632409685573640) (lf 6107521051) (lf 6107521051)) (node (lf 9445881518900173848766) (lf 6272640672762163413028) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 101716168335525) (lf 8043618172535514284062) (lf 101716168335525) (lf 101716168335525)) (node (lf 127008023044231) (lf 107760797122568) (lf 127008023044231) (lf 127008023044231)) (node (lf 9445732885817342951584) (lf 13556596744) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391797) (lf 7453367402570055188518) (lf 3391797) (lf 3391797)))) (node (node (node (lf 112709673787525) (lf 3178869) (lf 9076870048736472842308) (lf 112709673787525)) (node (lf 11879686313) (lf 9371864818334892130348) (lf 11879686313) (lf 11879686313)) (node (lf 113813078204559) (lf 945840592800858138) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372026984762365821102) (lf 7748371179367729233934) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10671562887) (lf 7600770206279531741200) (lf 10671562887) (lf 10671562887)) (node (lf 12416524441) (lf 9298086854736732602422) (lf 12416524441) (lf 12416524441)) (node (lf 9003002018649834406084) (lf 1157536168196784198) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528440393833) (lf 9076536759274302636058) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 29140078370853) (lf 6715326497336932417564) (lf 29140078370853) (lf 29140078370853)) (node (lf 1515697) (lf 9371909873022863589454) (lf 1515697) (lf 1515697)) (node (lf 6241820749) (lf 891797393312530440) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 8781415881189735350308) (lf 3449251) (lf 3449251))) (node (node (lf 1342130966965354539) (lf 9150566932148176764958) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 99135754527527676485861384) (lf 725157614727577612) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1099005867796758692) (lf 6051171644292049518604) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3195205) (lf 8781596026274342125606) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1216014783430656015) (lf 3277179) (lf 130855172161606) (lf 1216014783430656015)) (node (lf 11363716799950966136868) (lf 9150404811357684154414) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965261) (lf 1157533966891794468) (lf 7583965261) (lf 7583965261)) (node (lf 974963) (lf 8560054940210190172174) (lf 974963) (lf 974963))) (node (node (lf 1261056277933719577) (lf 8043555114444149587984) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12550758555) (lf 8043708259921224646714) (lf 12550758555) (lf 12550758555)) (node (lf 16577650899) (lf 1157559258209747018) (lf 16577650899) (lf 16577650899)) (node (lf 8389550171) (lf 9076563780872066908186) (lf 8389550171) (lf 8389550171))) (node (node (lf 1026915284316102788) (lf 9150422815860589019164) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 178126521434181) (lf 9150566962934502342742) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376087639) (lf 1107975676205760520) (lf 6376087639) (lf 6376087639)) (node (lf 3391763) (lf 9002902910864219226148) (lf 3391763) (lf 3391763))) (node (node (lf 103915460059301) (lf 8043600163634562908200) (lf 103915460059301) (lf 103915460059301)) (node (lf 58829174317131) (lf 9396297740) (lf 58829174317131) (lf 58829174317131)) (node (lf 66527500509225) (lf 7305649320498383061004) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293515) (lf 9076680883258471776298) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 11074117765) (lf 3440993) (lf 9003056036550084984874) (lf 11074117765)) (node (lf 131403519221903) (lf 7896134297435675148328) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082885) (lf 909805198712061966) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 8781541968785162420236) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398537) (lf 1135039060579942512) (lf 9003056058540317540434) (lf 44533509398537)) (node (lf 16577405111) (lf 9371900848231422787630) (lf 16577405111) (lf 16577405111)) (node (lf 7718215763) (lf 1071947981584711718) (lf 7718215763) (lf 7718215763)) (node (lf 1135043461982617780) (lf 7748542316153569624078) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 119859250970779) (lf 7600959357463881646096) (lf 119859250970779) (lf 119859250970779)) (node (lf 8523341879) (lf 9150512912042392404040) (lf 8523341879) (lf 8523341879)) (node (lf 14564368537) (lf 639588113840177160) (lf 14564368537) (lf 14564368537)) (node (lf 140754468896956) (lf 9002956948562189631514) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 1035923583082487942) (lf 7600842271570151194654) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1468220762757857351) (lf 88520081375240) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827025) (lf 945863679390810120) (lf 1827025) (lf 1827025)) (node (lf 3211559) (lf 9076870031144286797860) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188989885655154697) (lf 3244399) (lf 9076707919149887209540) (lf 1188989885655154697)) (node (lf 3288719405) (lf 9372062974519473537064) (lf 3288719405) (lf 3288719405)) (node (lf 61028197556295) (lf 1157560353694859278) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203907735787) (lf 6051225688587089690638) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12147957893) (lf 7600761199080276983824) (lf 12147957893) (lf 12147957893)) (node (lf 3825639449) (lf 9371864822732938641460) (lf 3825639449) (lf 3825639449)) (node (lf 14564368595) (lf 1157555957527330858) (lf 14564368595) (lf 14564368595)) (node (lf 13798732086116386258998) (lf 9076870019049658892302) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 14966579343) (lf 6198817661073102192664) (lf 14966579343) (lf 14966579343)) (node (lf 1056831) (lf 9372081006510169096264) (lf 1056831) (lf 1056831)) (node (lf 122610245066955) (lf 891790796242665480) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056889) (lf 7748380198661611896868) (lf 1056889) (lf 1056889))) (node (node (lf 128105521160357) (lf 9371783745845017919518) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486466157489704943750) (lf 141300800765960) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925349) (lf 14093533192) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 9076680881059448520742) (lf 3359031) (lf 3359031)))) (node (node (node (lf 774704907479523460) (lf 3277175) (lf 111063962566726) (lf 774704907479523460)) (node (lf 16174686377) (lf 8043744281021662281772) (lf 16174686377) (lf 16174686377)) (node (lf 122609439662223) (lf 17248239642) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577380161132323012656) (lf 9002749776382260445198) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14429659271) (lf 9150296708473952649232) (lf 14429659271) (lf 14429659271)) (node (lf 1531963) (lf 9150566945342316298294) (lf 1531963) (lf 1531963)) (node (lf 52232641470535) (lf 1157552660871446598) (lf 52232641470535) (lf 52232641470535)) (node (lf 113643749955258445145505848) (lf 7453232287984164061210) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 160532187643941) (lf 7379454319987958022172) (lf 160532187643941) (lf 160532187643941)) (node (lf 2105521) (lf 9371927887421373104206) (lf 2105521) (lf 2105521)) (node (lf 8389369885) (lf 1071941381091704840) (lf 8389369885) (lf 8389369885)) (node (lf 3178761) (lf 7453367401470543560740) (lf 3178761) (lf 3178761))) (node (node (lf 129205167055019) (lf 8043555127638289121320) (lf 129205167055019) (lf 129205167055019)) (node (lf 128107132035271) (lf 747686058225090572) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 8559928838321111941132) (lf 15638257831) (lf 15638257831)) (node (lf 3342661) (lf 9076843010646034153510) (lf 3342661) (lf 3342661)))) (node (node (node (lf 113809185431687) (lf 3416479) (lf 9076870049835984470086) (lf 113809185431687)) (node (lf 12685058213) (lf 8043618181331607306286) (lf 12685058213) (lf 12685058213)) (node (lf 7583965201) (lf 1157540563961659428) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867123) (lf 9076563774274997141518) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1777817) (lf 7379481334988652527632) (lf 1777817) (lf 1777817)) (node (lf 4094009373) (lf 8043744288718243676218) (lf 4094009373) (lf 4094009373)) (node (lf 9076798002144061571270) (lf 17248698450) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389353531) (lf 8560172040397571784730) (lf 8389353531) (lf 8389353531))) (node (node (lf 30239724216359) (lf 9371864809538799108124) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713432342661) (lf 9298239994716249522262) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523604047) (lf 945847186716147720) (lf 8523604047) (lf 8523604047)) (node (lf 3490073) (lf 111061680865316) (lf 3490073) (lf 3490073))) (node (node (lf 103915460010125) (lf 7379535391378320605224) (lf 103915460010125) (lf 103915460010125)) (node (lf 1486246157188972619) (lf 1157559254048997388) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 136904835899593) (lf 8781388846397831544844) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490125) (lf 108863060230186) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 13221798021) (lf 3539297) (lf 135251339690026) (lf 13221798021)) (node (lf 105015105904783) (lf 9371873823335123632168) (lf 105015105904783) (lf 105015105904783)) (node (lf 121509793849485) (lf 1157540562485264398) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 115458116829196) (lf 1957999) (lf 1957999))) (node (node (lf 97316511015053) (lf 5756068777307456864272) (lf 135254024044626) (lf 97316511015053)) (node (lf 12819292327) (lf 9298122879135705120814) (lf 12819292327) (lf 12819292327)) (node (lf 120410953392339) (lf 1157560355305472038) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 9002920913168100835342) (lf 2023543) (lf 2023543))) (node (node (lf 12684861595) (lf 7896125277042280857616) (lf 12684861595) (lf 12684861595)) (node (lf 12819325111) (lf 8855401035659521736776) (lf 12819325111) (lf 12819325111)) (node (lf 1794139) (lf 891789696731021320) (lf 1794139) (lf 1794139)) (node (lf 8523800687) (lf 9003056027753991962650) (lf 8523800687) (lf 8523800687))) (node (node (lf 26940786663461) (lf 9150368773764572102686) (lf 26940786663461) (lf 26940786663461)) (node (lf 118211393167559) (lf 88521021014024) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810641) (lf 909835981346619400) (lf 1810641) (lf 1810641)) (node (lf 3522857) (lf 7453250308979743342630) (lf 3522857) (lf 3522857)))) (node (node (node (lf 24740957921293) (lf 3342703) (lf 9002956971651933814852) (lf 24740957921293)) (node (lf 7583703085) (lf 7895990184446622285868) (lf 7583703085) (lf 7583703085)) (node (lf 61028197523471) (lf 1157516374034399258) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507191861423) (lf 8781343811501069385742) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14295474309) (lf 6198817656675055681552) (lf 14295474309) (lf 14295474309)) (node (lf 8120639513) (lf 8855274924974350483510) (lf 8120639513) (lf 8120639513)) (node (lf 134704470319301) (lf 891820489163980868) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310192311) (lf 7231862351899992031258) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 270365) (lf 6715398552731947221016) (lf 270365) (lf 270365)) (node (lf 1564857) (lf 9298239989218691383372) (lf 1564857) (lf 1564857)) (node (lf 999920078253867210) (lf 9529573384) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2105593) (lf 9002758795676143108132) (lf 2105593) (lf 2105593))) (node (node (lf 1044936279962468516) (lf 7600977379558972555294) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259987013) (lf 270344) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925315) (lf 15570108424) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 8781541983078813581350) (lf 3350935) (lf 3350935)))) (node (node (node (lf 918828892453707908) (lf 3424633) (lf 8560235114981610897478) (lf 918828892453707908)) (node (lf 12483739828) (lf 9298276000423524368428) (lf 12483739828) (lf 12483739828)) (node (lf 8781587041621250719886) (lf 1107974029354909722) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192074417) (lf 7748380186566983991310) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14429905055) (lf 6715371526736136437776) (lf 14429905055) (lf 14429905055)) (node (lf 4228341787) (lf 9372062982216054931510) (lf 4228341787) (lf 4228341787)) (node (lf 135804250415315) (lf 1157559257941311558) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641238745) (lf 8781397861293667696666) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 125905692598437) (lf 6862972507520915324956) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 9298276019115222040654) (lf 1630403) (lf 1630403)) (node (lf 14832853149) (lf 882795691481792520) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 8781532974780047196196) (lf 3178765) (lf 3178765))) (node (node (lf 128655344124075) (lf 7895990182247599030312) (lf 128655344124075) (lf 128655344124075)) (node (lf 8560262142083443769540) (lf 1157532865769537548) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781959) (lf 7231817308207136849932) (lf 16577781959) (lf 16577781959)) (node (lf 3260743) (lf 9076897053841562697766) (lf 3260743) (lf 3260743)))) (node (node (node (lf 113811198828687) (lf 981891931620196380) (lf 8781596046065551425610) (lf 113811198828687)) (node (lf 16443154597) (lf 9371783754641110941742) (lf 16443154597) (lf 16443154597)) (node (lf 14027448465) (lf 765703206922960934) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867061) (lf 8560172033800502018062) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50029859676187) (lf 9150368766067990708240) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107373) (lf 8855419042361449857082) (lf 12685107373) (lf 12685107373)) (node (lf 5973385289) (lf 17248878696) (lf 5973385289) (lf 5973385289)) (node (lf 8523702331) (lf 9076680874462378754074) (lf 8523702331) (lf 8523702331))) (node (node (lf 161631833489447) (lf 8855419025868775440412) (lf 161631833489447) (lf 161631833489447)) (node (lf 125908377247941) (lf 9150666044325327929434) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070927) (lf 1107976775717404680) (lf 14967070927) (lf 14967070927)) (node (lf 3359007) (lf 8560235096289913225252) (lf 3359007) (lf 3359007))) (node (node (lf 846773498580074636) (lf 9297996775047603634216) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 129207314800843) (lf 738678859104550926) (lf 129207314800843) (lf 129207314800843)) (node (lf 9150666052579048063144) (lf 91268860657676) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227987) (lf 7748542331546732412970) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1368199) (lf 3260771) (lf 7453376426261984362564) (lf 1368199)) (node (lf 131403384938639) (lf 9371909852132142661672) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 10805690382) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574799) (lf 127552744914956) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7674638256168252850316) (lf 7600743184681767469072) (lf 130857453863016) (lf 7674638256168252850316)) (node (lf 2023607) (lf 9371927869829187059758) (lf 2023607) (lf 2023607)) (node (lf 119861130453186) (lf 945849391041364010) (lf 119861130453186) (lf 119861130453186)) (node (lf 69827109511223) (lf 9002956941965119864846) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8117414157133615939724) (lf 9150512881256066826256) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819292335) (lf 8855419050058031251528) (lf 12819292335) (lf 12819292335)) (node (lf 6376087579) (lf 9395339272) (lf 6376087579) (lf 6376087579)) (node (lf 140204310388959) (lf 135250265948186) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 57727112241161) (lf 9150404802561591132190) (lf 57727112241161) (lf 57727112241161)) (node (lf 118210990497927) (lf 141298384551944) (lf 118210990497927) (lf 118210990497927)) (node (lf 2105561) (lf 1098987168514752520) (lf 2105561) (lf 2105561)) (node (lf 3260715) (lf 8781415882289246978086) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1207006483456327693) (lf 3457393) (lf 9076843027138708570180) (lf 1207006483456327693)) (node (lf 11879702701) (lf 9297996777246626889772) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300559) (lf 1157533966220705818) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773255855) (lf 6272631653468280750094) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 116558702772356) (lf 6715326490739862650896) (lf 116558702772356) (lf 116558702772356)) (node (lf 16711622839) (lf 9371846809433940754486) (lf 16711622839) (lf 16711622839)) (node (lf 14564368581) (lf 1157552660737228868) (lf 14564368581) (lf 14564368581)) (node (lf 1144050661371592886) (lf 8560027925209495666714) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1319069) (lf 8043618169236979400728) (lf 1319069) (lf 1319069)) (node (lf 1548473) (lf 8043744299713359953998) (lf 1548473) (lf 1548473)) (node (lf 990912328639266970) (lf 738675003700232200) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3252619) (lf 7453250307880231714852) (lf 3252619) (lf 3252619))) (node (node (lf 32438747504683) (lf 9150512888952648220702) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933166964745) (lf 141303216979976) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241445) (lf 15972810760) (lf 15638241445) (lf 15638241445)) (node (lf 3473729) (lf 111061815083046) (lf 3473729) (lf 3473729)))) (node (node (node (lf 43433863553039) (lf 3539321) (lf 9076743949046417866822) (lf 43433863553039)) (node (lf 1482805) (lf 7379517380278345973806) (lf 1482805) (lf 1482805)) (node (lf 5436465229) (lf 765702107411333156) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011328954544) (lf 7231889366900686536718) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 117659959279768) (lf 6715389541134645952528) (lf 117659959279768) (lf 117659959279768)) (node (lf 103916399583387) (lf 8855337977568157040698) (lf 103916399583387) (lf 103916399583387)) (node (lf 135804653068499) (lf 1157552661139882058) (lf 135804653068499) (lf 135804653068499)) (node (lf 8523849843) (lf 7305676349792728727578) (lf 8523849843) (lf 8523849843))) (node (node (lf 125906229502117) (lf 9371765730346996776988) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 9298140914424935563348) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353229) (lf 1044925280483049480) (lf 16980353229) (lf 16980353229)) (node (lf 3293455) (lf 7748524313849688014884) (lf 3293455) (lf 3293455))) (node (node (lf 24741897609229) (lf 9297942731852075089960) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874766045382) (lf 1157540562351046668) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1908841) (lf 9076491715581447454732) (lf 1908841) (lf 1908841)) (node (lf 3162443) (lf 8560172049193664806954) (lf 3162443) (lf 3162443)))) (node (node (node (lf 927837191354318991) (lf 1144021519950659638) (lf 8781695125257353756746) (lf 927837191354318991)) (node (lf 16443154597) (lf 9371846805035894243374) (lf 16443154597) (lf 16443154597)) (node (lf 16174948553) (lf 891803996489564198) (lf 16174948553) (lf 16174948553)) (node (lf 13724936103172250681396) (lf 9076680867865308987406) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 50031738740763) (lf 7527091316375616405520) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058205) (lf 9150666026733141884986) (lf 12685058205) (lf 12685058205)) (node (lf 5973286937) (lf 1157560359734657128) (lf 5973286937) (lf 5973286937)) (node (lf 13946306041454841905242) (lf 108861986488346) (lf 13946306041454841905242) (lf 13946306041454841905242))) (node (node (lf 127005338443943) (lf 9372026939125384740892) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670172896167502018) (lf 9372063002007264231514) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587351) (lf 945849385739436040) (lf 17114587351) (lf 17114587351)) (node (lf 3490079) (lf 9076743930354720194596) (lf 3490079) (lf 3490079))) (node (node (lf 61026049810471) (lf 7896107275837910876200) (lf 61026049810471) (lf 61026049810471)) (node (lf 1053962173263995074) (lf 1157516373229092878) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 9150666052578913616040) (lf 7305793435686459179020) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3424597) (lf 9076707904856236048426) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 1597575) (lf 3539287) (lf 9076743933653255077930) (lf 1597575)) (node (lf 97318524510351) (lf 9371846801737359360040) (lf 97318524510351) (lf 97318524510351)) (node (lf 42336231399437) (lf 891801246435426318) (lf 42336231399437) (lf 42336231399437)) (node (lf 876619) (lf 9076680866765797359628) (lf 876619) (lf 876619))) (node (node (lf 44531361898509) (lf 1135020368882270286) (lf 9076897073632771997770) (lf 44531361898509)) (node (lf 1396180759832092710) (lf 9150512897748741242926) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 63227757764691) (lf 1157552658723962918) (lf 63227757764691) (lf 63227757764691)) (node (lf 134705544077493) (lf 8781541969884674048014) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 119857371906203) (lf 9150422809263519252496) (lf 119857371906203) (lf 119857371906203)) (node (lf 8523341883) (lf 9372080998813587701818) (lf 8523341883) (lf 8523341883)) (node (lf 14564384921) (lf 1157559260625666158) (lf 14564384921) (lf 14564384921)) (node (lf 8389566557) (lf 8560235090792355086362) (lf 8389566557) (lf 8389566557))) (node (node (lf 127005338427527) (lf 6715389548831227346974) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630279) (lf 9372081032898448162936) (lf 1630279) (lf 1630279)) (node (lf 106390194915959185433296928) (lf 1107978974740693000) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309861) (lf 134151425392676) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40134926016521) (lf 3309929) (lf 8560199085085080240196) (lf 40134926016521)) (node (lf 8781505959783715651726) (lf 9298239969427482083368) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1695823) (lf 1098956383061966862) (lf 1695823) (lf 1695823)) (node (lf 13503584177088541573166) (lf 9003083041655174840332) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 10537345157) (lf 6715317483540607893520) (lf 135255903092846) (lf 10537345157)) (node (lf 3825655861) (lf 9372062977818008420398) (lf 3825655861) (lf 3825655861)) (node (lf 12544308438262711230546) (lf 11409563690) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 13798732086666477846614) (lf 130851414065166) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 14966579355) (lf 6198808653873847435288) (lf 14966579355) (lf 14966579355)) (node (lf 17114325151) (lf 9372026963314640552008) (lf 17114325151) (lf 17114325151)) (node (lf 121510733439179) (lf 738668406630367240) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105473) (lf 7231871364596804927524) (lf 2105473) (lf 2105473))) (node (node (lf 128104447402149) (lf 8855274911780210950174) (lf 128104447402149) (lf 128104447402149)) (node (lf 7896134315035445444742) (lf 141300398063624) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 942187) (lf 1071967769371164680) (lf 942187) (lf 942187)) (node (lf 3424565) (lf 8560172046994641551398) (lf 3424565) (lf 3424565)))) (node (node (node (lf 112711552868493) (lf 3277173) (lf 9076897070334237114436) (lf 112711552868493)) (node (lf 11879686289) (lf 8855364991469339918380) (lf 11879686289) (lf 11879686289)) (node (lf 131406606491851) (lf 1157540563290570778) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762097385646) (lf 8560027918612425900046) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12282224793) (lf 7895918111459421437968) (lf 12282224793) (lf 12282224793)) (node (lf 16711622825) (lf 9371873831031705026614) (lf 16711622825) (lf 16711622825)) (node (lf 1761367) (lf 945864784204152902) (lf 1761367) (lf 1761367)) (node (lf 66528440393785) (lf 6272640667264605274138) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1315079681447624741) (lf 7600770212876601507868) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1515681) (lf 8855419053356566134862) (lf 1515681) (lf 1515681)) (node (lf 8389369941) (lf 945840589646282760) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 9002776810074652622884) (lf 3482023) (lf 3482023))) (node (node (lf 1342130966965370923) (lf 9298140884738121613342) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 114912455614661) (lf 725164211797442572) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 6272532573176966791180) (lf 16040927463) (lf 16040927463)) (node (lf 3227973) (lf 127554489745446) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1216014783430770703) (lf 3309947) (lf 134153707094086) (lf 1216014783430770703)) (node (lf 12416622757) (lf 9371765740242601426990) (lf 12416622757) (lf 12416622757)) (node (lf 5436448785) (lf 909817295487451172) (lf 5436448785) (lf 5436448785)) (node (lf 7986896979) (lf 93468018163726) (lf 7986896979) (lf 7986896979))) (node (node (lf 10330573028833030774792) (lf 9371720687753653223440) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 855787295844155546) (lf 8855364999165921312826) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 135804653068487) (lf 1157560357721391178) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389550139) (lf 7305793443383040573466) (lf 8389550139) (lf 8389550139))) (node (node (lf 1026919682362613892) (lf 9297996768450533867548) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 178126521466949) (lf 9298140915524447191126) (lf 178126521466949) (lf 178126521466949)) (node (lf 6376087631) (lf 765703198936973320) (lf 6376087631) (lf 6376087631)) (node (lf 3408153) (lf 9076689887159191650340) (lf 3408153) (lf 3408153))) (node (node (lf 95119232770189) (lf 8855256902879259574312) (lf 95119232770189) (lf 95119232770189)) (node (lf 1486237360290627659) (lf 17248124940) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1621357445551554600) (lf 7748371178268217606156) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3342667) (lf 7453376411968333201450) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 13221601413) (lf 3473761) (lf 9076843012845057409066) (lf 13221601413)) (node (lf 105015105904807) (lf 8043708250025619996712) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912724082829) (lf 1157536164438687758) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 7748542315054057996300) (lf 16040943787) (lf 16040943787))) (node (node (lf 82208726765350394861289480) (lf 1144046259834699888) (lf 9076843034835289964626) (lf 82208726765350394861289480)) (node (lf 12416639143) (lf 8043744282121173909550) (lf 12416639143) (lf 12416639143)) (node (lf 6107619411) (lf 1157555957258895398) (lf 6107619411) (lf 6107619411)) (node (lf 1117027413064843444) (lf 8560199055398266290190) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 1286173) (lf 7896107262643771342864) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 9298086864632337252424) (lf 4228243487) (lf 4228243487)) (node (lf 16711885001) (lf 693631310173929480) (lf 16711885001) (lf 16711885001)) (node (lf 1153060609204125884) (lf 9076743924857162055706) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1035927981128999046) (lf 7895990176750040891422) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 179225630408775) (lf 141296639508488) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105567) (lf 13153894408) (lf 2105567) (lf 2105567)) (node (lf 3227943) (lf 9076897052742051069988) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1188989886728896521) (lf 3260783) (lf 8560235113882099269700) (lf 1188989886728896521)) (node (lf 3288719377) (lf 9372080988917983051816) (lf 3288719377) (lf 3288719377)) (node (lf 43435743043599) (lf 738678859909857306) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192090799) (lf 7231817309306648477710) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14295441541) (lf 7895909104260166680592) (lf 14295441541) (lf 14295441541)) (node (lf 8120639541) (lf 8855419039062914973748) (lf 8120639541) (lf 8120639541)) (node (lf 121510330785989) (lf 1157559256062263338) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204444672215) (lf 9076897040647423164430) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8191210140627843104910) (lf 6715326495137909162008) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 466993) (lf 8043744298613848326220) (lf 466993) (lf 466993)) (node (lf 122610245066907) (lf 909805195020582920) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056881) (lf 8560036937906308562980) (lf 1056881) (lf 1056881))) (node (node (lf 828759099802173604) (lf 7600959365160463040542) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1646665) (lf 115459526115336) (lf 1646665) (lf 1646665)) (node (lf 1876163) (lf 1071972167417741320) (lf 1876163) (lf 1876163)) (node (lf 3424567) (lf 7453376409769309945894) (lf 3424567) (lf 3424567)))) (node (node (node (lf 918820095555379332) (lf 3342711) (lf 8781560015069509140550) (lf 918820095555379332)) (node (lf 16174686353) (lf 9298140892434703007788) (lf 16174686353) (lf 16174686353)) (node (lf 131405532684431) (lf 1157555956453589018) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991730552880) (lf 9076536752677232869390) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14429905049) (lf 9297870661063897497616) (lf 14429905049) (lf 14429905049)) (node (lf 4094124075) (lf 9150666024534118629430) (lf 4094124075) (lf 4094124075)) (node (lf 65426781003847) (lf 13288874054) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955257345633878072) (lf 7748380193164053757978) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 160532187676709) (lf 7379472334386467536924) (lf 160532187676709) (lf 160532187676709)) (node (lf 2105505) (lf 9150666037728258162766) (lf 2105505) (lf 2105505)) (node (lf 14832853205) (lf 1107970178647539720) (lf 14832853205) (lf 14832853205)) (node (lf 3211529) (lf 7748515306650433257508) (lf 3211529) (lf 3211529))) (node (node (lf 102266259734699) (lf 6715398561528040243240) (lf 102266259734699) (lf 102266259734699)) (node (lf 128107668906183) (lf 1157516373094875148) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577847527) (lf 78074720927756) (lf 16577847527) (lf 16577847527)) (node (lf 3162439) (lf 130853024677926) (lf 3162439) (lf 3162439)))) (node (node (node (lf 113810124972175) (lf 3383707) (lf 9076897071433748742214) (lf 113810124972175)) (node (lf 1548469) (lf 8855274920576303972398) (lf 1548469) (lf 1548469)) (node (lf 14027448525) (lf 1157552658589745188) (lf 14027448525) (lf 14027448525)) (node (lf 68727329415253) (lf 7305793436785970806798) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1269787) (lf 7527055287578597376016) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 9150548933142830039098) (lf 8389107757) (lf 8389107757)) (node (lf 5973401685) (lf 1071972170840522834) (lf 5973401685) (lf 5973401685)) (node (lf 8523767899) (lf 107762474844186) (lf 8523767899) (lf 8523767899))) (node (node (lf 1324087980348211239) (lf 8043708243428550230044) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 125908377215173) (lf 9372026971011221946454) (lf 125908377215173) (lf 125908377215173)) (node (lf 6375989279) (lf 1044926379994693640) (lf 6375989279) (lf 6375989279)) (node (lf 3522841) (lf 8781559996377811468324) (lf 3522841) (lf 3522841))) (node (node (lf 6936768500368374268044) (lf 8043618178033072422952) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 120410416455883) (lf 725164211931660302) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108474212521) (lf 9002749775282748817420) (lf 128108474212521) (lf 128108474212521)) (node (lf 3457359) (lf 8781541985277836836906) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1171591) (lf 3162467) (lf 9003083058147849257002) (lf 1171591)) (node (lf 131404458746027) (lf 8043744278822639026216) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912724033677) (lf 1044923633766301710) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574827) (lf 8781596011980690964492) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 114908697059469) (lf 5829855753602429288464) (lf 9003083080138081812562) (lf 114908697059469)) (node (lf 1564855) (lf 9371909855430677545006) (lf 1564855) (lf 1564855)) (node (lf 981902380739748034) (lf 882798996258062378) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 69827109511283) (lf 9076707889463073259534) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 14832345243) (lf 8043699229632225706000) (lf 14832345243) (lf 14832345243)) (node (lf 12819325103) (lf 9150548940839411433544) (lf 12819325103) (lf 12819325103)) (node (lf 6241869899) (lf 909804095508938760) (lf 6241869899) (lf 6241869899)) (node (lf 8523800671) (lf 9076843004048964386842) (lf 8523800671) (lf 8523800671))) (node (node (lf 31338833174565) (lf 9297942726354516951070) (lf 31338833174565) (lf 31338833174565)) (node (lf 127007486189767) (lf 90170758299656) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105565) (lf 945864778902454280) (lf 2105565) (lf 2105565)) (node (lf 3162411) (lf 7748398214159633039398) (lf 3162411) (lf 3162411)))) (node (node (node (lf 42333143965709) (lf 3375473) (lf 9076743947946906239044) (lf 42333143965709)) (node (lf 3288670225) (lf 9297942734051098345516) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929465358) (lf 765700457674129434) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773485263) (lf 9002704740385986658318) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14295670941) (lf 6346391609265000529936) (lf 14295670941) (lf 14295670941)) (node (lf 12416639157) (lf 7896107283534492270646) (lf 12416639157) (lf 12416639157)) (node (lf 14295916741) (lf 1157533969039278148) (lf 14295916741) (lf 14295916741)) (node (lf 135805189939383) (lf 7305649328194964455450) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 270361) (lf 7600842268271616311320) (lf 270361) (lf 270361)) (node (lf 1564849) (lf 9298276018015710412876) (lf 1564849) (lf 1564849)) (node (lf 8191345281055680184474) (lf 1071934784021839880) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105585) (lf 9076545771971115532324) (lf 2105585) (lf 2105585))) (node (node (lf 1044936280432255142) (lf 7896134291938117009438) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 40136939708425) (lf 1318920) (lf 40136939708425) (lf 40136939708425)) (node (lf 128658297356482) (lf 1071984262045827080) (lf 128658297356482) (lf 128658297356482)) (node (lf 3375425) (lf 9076689888258703278118) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1171471) (lf 3449251) (lf 115462009143366) (lf 1171471)) (node (lf 1491124) (lf 9372062976718496792620) (lf 1491124) (lf 1491124)) (node (lf 8781650092566125297806) (lf 1157560354500165658) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507191877809) (lf 91268994875406) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14429905031) (lf 7379454313390888255504) (lf 14429905031) (lf 14429905031)) (node (lf 3959775259) (lf 9372080996614564446262) (lf 3959775259) (lf 3959775259)) (node (lf 14564384979) (lf 1157560357452955718) (lf 14564384979) (lf 14564384979)) (node (lf 9445854497302812229816) (lf 9002758790178584969242) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 99517145063557) (lf 7527055294175667142684) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663171) (lf 9372062995410194464846) (lf 1663171) (lf 1663171)) (node (lf 14832804045) (lf 891802890870751240) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 9002893903664964468772) (lf 3293453) (lf 3293453))) (node (node (lf 1417261) (lf 8043564134837543878696) (lf 1417261) (lf 1417261)) (node (lf 972891882211819716) (lf 891801246301208588) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16577781927) (lf 7305604284502109274124) (lf 16577781927) (lf 16577781927)) (node (lf 3293511) (lf 7305793452179133595690) (lf 3293511) (lf 3293511)))) (node (node (node (lf 783713206245908614) (lf 1135014319756378152) (lf 9002956974950468698186) (lf 783713206245908614)) (node (lf 2007221) (lf 7600959373956556062766) (lf 2007221) (lf 2007221)) (node (lf 14027432137) (lf 1157518573862993958) (lf 14027432137) (lf 14027432137)) (node (lf 66528305913909) (lf 107761669537806) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6107144219) (lf 9297942718657935556624) (lf 6107144219) (lf 6107144219)) (node (lf 12685107357) (lf 9150566947541339553850) (lf 12685107357) (lf 12685107357)) (node (lf 8120901717) (lf 1071984265468428392) (lf 8120901717) (lf 8120901717)) (node (lf 8523571259) (lf 7453376403172240179226) (lf 8523571259) (lf 8523571259))) (node (node (lf 161631833538599) (lf 9150566931048665137180) (lf 161631833538599) (lf 161631833538599)) (node (lf 117111747289221) (lf 9298239996915272777818) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587355) (lf 882798990016725000) (lf 17114587355) (lf 17114587355)) (node (lf 3408159) (lf 115459727441956) (lf 3408159) (lf 3408159))) (node (node (lf 1433647) (lf 9371783751342576058408) (lf 1433647) (lf 1433647)) (node (lf 8634058124478226456770) (lf 738668412871671822) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8855486620552901755048) (lf 9076545758776975998988) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3277139) (lf 111062083518506) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1630343) (lf 3309923) (lf 7748524331441874059332) (lf 1630343)) (node (lf 131404458745999) (lf 8855419032465845207080) (lf 131404458745999) (lf 131404458745999)) (node (lf 936861435992506508) (lf 17248141326) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826572574767) (lf 9076842996352382992396) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 936845490254913678) (lf 8043465042451602014224) (lf 134155988795496) (lf 936845490254913678)) (node (lf 12819292327) (lf 9150666020136072118318) (lf 12819292327) (lf 12819292327)) (node (lf 1744981) (lf 1044928582843695146) (lf 1744981) (lf 1744981)) (node (lf 66528440148023) (lf 9076743918260092289038) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1302559) (lf 9371873810140984098832) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 9150566955237920948296) (lf 12819292319) (lf 12819292319)) (node (lf 6107586635) (lf 1071933684510195720) (lf 6107586635) (lf 6107586635)) (node (lf 1153061708850118878) (lf 9003083049351756234778) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 57727112224777) (lf 7379535385880762466334) (lf 57727112224777) (lf 57727112224777)) (node (lf 127007083520135) (lf 93469293232136) (lf 127007083520135) (lf 127007083520135)) (node (lf 1777825) (lf 1107994367903711240) (lf 1777825) (lf 1777825)) (node (lf 3309867) (lf 9002776811174164250662) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1207006484530069517) (lf 3482023) (lf 130855037943876) (lf 1207006484530069517)) (node (lf 11879702697) (lf 7527172396562072010796) (lf 11879702697) (lf 11879702697)) (node (lf 131405666967751) (lf 1157536165243994138) (lf 131405666967751) (lf 131405666967751)) (node (lf 9372026984762366017742) (lf 7231862345302922264590) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 116560313417880) (lf 6862900443329807499280) (lf 116560313417880) (lf 116560313417880)) (node (lf 12416622761) (lf 9371864823832450269238) (lf 12416622761) (lf 12416622761)) (node (lf 134705007206597) (lf 17248583748) (lf 134705007206597) (lf 134705007206597)) (node (lf 1117028512710705334) (lf 90170288537626) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1319065) (lf 9372026936926361485336) (lf 1319065) (lf 1319065)) (node (lf 1548465) (lf 8855401038958056620110) (lf 1548465) (lf 1548465)) (node (lf 999919527894007962) (lf 747682203089190920) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3318163) (lf 7748398213060121411620) (lf 3318163) (lf 3318163))) (node (node (lf 58827026571307) (lf 9371873817837565493278) (lf 58827026571307) (lf 58827026571307)) (node (lf 57729259986953) (lf 141303619682312) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 16375513096) (lf 16443547845) (lf 16443547845)) (node (lf 3522881) (lf 8781559997477323096102) (lf 3522881) (lf 3522881)))) (node (node (node (lf 43433863667727) (lf 3187075) (lf 127556637229126) (lf 43433863667727)) (node (lf 64325255864357) (lf 7527091332868290822190) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965263) (lf 882795697723179044) (lf 7583965263) (lf 7583965263)) (node (lf 7986913395) (lf 7305676343195658960910) (lf 7986913395) (lf 7986913395))) (node (node (lf 117659959230598) (lf 7379472327789397770256) (lf 117659959230598) (lf 117659959230598)) (node (lf 12819325099) (lf 9150485882748046737466) (lf 12819325099) (lf 12819325099)) (node (lf 14967038163) (lf 13557309514) (lf 14967038163) (lf 14967038163)) (node (lf 8523849835) (lf 7748398207562563272730) (lf 8523849835) (lf 8523849835))) (node (node (lf 125906229436549) (lf 7600896313666168111132) (lf 125906229436549) (lf 125906229436549)) (node (lf 1459212463857270853) (lf 9371927890719907987540) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832738461) (lf 11006148616) (lf 14832738461) (lf 14832738461)) (node (lf 3440913) (lf 8560181053094384680996) (lf 3440913) (lf 3440913))) (node (node (lf 11068316686594672508940) (lf 9371729708147047514152) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1044953874766045380) (lf 1157552656979132428) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 66528037642313) (lf 6125057699778824273932) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195211) (lf 107763548586026) (lf 3195211) (lf 3195211)))) (node (node (node (lf 927837191354310790) (lf 981894683016511560) (lf 9076843030437243453514) (lf 927837191354310790)) (node (lf 1499191) (lf 9298077843139431333934) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 1157533967026012198) (lf 14027399313) (lf 14027399313)) (node (lf 13724918087124272185396) (lf 7453376396575170412558) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 102815008792731) (lf 9150404794865009737744) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091061) (lf 9298239979323086733370) (lf 16980091061) (lf 16980091061)) (node (lf 8120901657) (lf 17248927854) (lf 8120901657) (lf 8120901657)) (node (lf 13946306041454841905210) (lf 8781541976481743814682) (lf 13946306041454841905210) (lf 13946306041454841905210))) (node (node (lf 100616656707719) (lf 9372080982320913285148) (lf 100616656707719) (lf 100616656707719)) (node (lf 7822338331541218279556) (lf 9372081016405773746266) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967038111) (lf 1044928579017981960) (lf 14967038111) (lf 14967038111)) (node (lf 3522847) (lf 127554355527716) (lf 3522847) (lf 3522847))) (node (node (lf 61026049810447) (lf 8043681228427855724584) (lf 61026049810447) (lf 61026049810447)) (node (lf 1053962173398212802) (lf 765700456868823054) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1925227) (lf 7748515293456293724172) (lf 1925227) (lf 1925227)) (node (lf 3490133) (lf 8560235099588448108586) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 13020217476) (lf 3318163) (lf 127554758180906) (lf 13020217476)) (node (lf 131403519221931) (lf 9298077839840896450600) (lf 131403519221931) (lf 131403519221931)) (node (lf 12249052440094493458444) (lf 1157533965415399438) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 876587) (lf 7748524300655548481548) (lf 876587) (lf 876587))) (node (node (lf 26939175854089) (lf 981902379597906006) (lf 127557442535506) (lf 26939175854089)) (node (lf 12416639143) (lf 9298086850338686091310) (lf 12416639143) (lf 12416639143)) (node (lf 5839167571) (lf 11141390374) (lf 5839167571) (lf 5839167571)) (node (lf 1135043461982748884) (lf 9002902898769591320590) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 981886983952629915) (lf 9371783738148436525072) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228309039) (lf 7896134315027861192776) (lf 4228309039) (lf 4228309039)) (node (lf 14564368585) (lf 1157560360137310318) (lf 14564368585) (lf 14564368585)) (node (lf 8389566525) (lf 115459056353306) (lf 8389566525) (lf 8389566525))) (node (node (lf 819750800968704134) (lf 6715398556030482104350) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 47834058006599) (lf 2105377) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827037) (lf 891820483057057800) (lf 1827037) (lf 1827037)) (node (lf 3326245) (lf 135250937036836) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40134926082057) (lf 3342697) (lf 111063828348996) (lf 40134926082057)) (node (lf 8781505959783715618958) (lf 9372026945722454507560) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523106831) (lf 1157559254183215118) (lf 44535523106831) (lf 44535523106831)) (node (lf 13503521126143666798638) (lf 9076870017950147264524) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 12147990681) (lf 6862891436130552741904) (lf 135256305746036) (lf 12147990681)) (node (lf 3825655833) (lf 9372080992216517935150) (lf 3825655833) (lf 3825655833)) (node (lf 12544308438262711230532) (lf 17248370730) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 13798732086666477846582) (lf 134149948997646) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 122606218076303) (lf 6862891440528599253016) (lf 122606218076303) (lf 122606218076303)) (node (lf 516153) (lf 9298276015816687157320) (lf 516153) (lf 516153)) (node (lf 121510733439131) (lf 765690004797243400) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056895) (lf 7305658340891777351716) (lf 1056895) (lf 1056895))) (node (node (lf 128104984289447) (lf 9150422816960100646942) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486430125394151096454) (lf 108862456250376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 23757471850) (lf 1107996566926999560) (lf 23757471850) (lf 23757471850)) (node (lf 3473717) (lf 107763280150566) (lf 3473717) (lf 3473717)))) (node (node (node (lf 112711552835717) (lf 3211639) (lf 7748542346939895201862) (lf 112711552835717)) (node (lf 16174686381) (lf 9298086849239174463532) (lf 16174686381) (lf 16174686381)) (node (lf 122609439694991) (lf 1157552657918656538) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372022478413690945710) (lf 90169483231246) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429708441) (lf 8043492064049366286352) (lf 14429708441) (lf 14429708441)) (node (lf 16711622809) (lf 9371900852629469298742) (lf 16711622809) (lf 16711622809)) (node (lf 48934106587207) (lf 1157540566243360838) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943288) (lf 7231871359099246788634) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1315079681447624741) (lf 9297870667660967264284) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105529) (lf 9150566958536455831630) (lf 2105529) (lf 2105529)) (node (lf 8389369933) (lf 1044919782924828680) (lf 8389369933) (lf 8389369933)) (node (lf 3514795) (lf 9076563786369625047076) (lf 3514795) (lf 3514795))) (node (node (lf 102816082665643) (lf 9371927861033094037534) (lf 102816082665643) (lf 102816082665643)) (node (lf 119310502125765) (lf 738678858970333196) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577798375) (lf 7231763265011608305676) (lf 16577798375) (lf 16577798375)) (node (lf 3260741) (lf 8781695105466144456742) (lf 3260741) (lf 3260741)))) (node (node (node (lf 87420906365063) (lf 3342715) (lf 135253218738246) (lf 87420906365063)) (node (lf 1515701) (lf 7600896323561772761134) (lf 1515701) (lf 1515701)) (node (lf 7583965257) (lf 1157536165915082788) (lf 7583965257) (lf 7583965257)) (node (lf 942163) (lf 8781415869095107444750) (lf 942163) (lf 942163))) (node (node (lf 10330573028833030774792) (lf 6715398548333900709904) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107771) (lf 9298086856935755857978) (lf 8389107771) (lf 8389107771)) (node (lf 14967038151) (lf 1157552661676752978) (lf 14967038151) (lf 14967038151)) (node (lf 8389484635) (lf 7453367395972985421850) (lf 8389484635) (lf 8389484635))) (node (node (lf 1026919682631049348) (lf 9371783744745506291740) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117111747322053) (lf 9371927891819419615318) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054863) (lf 882796790993436680) (lf 6376054863) (lf 6376054863)) (node (lf 3424537) (lf 7748542328248197529636) (lf 3424537) (lf 3424537))) (node (node (lf 103915460059277) (lf 9150404808059149271080) (lf 103915460059277) (lf 103915460059277)) (node (lf 1486246156383649867) (lf 1071945231396356108) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1621361843598065704) (lf 8560027917512914272268) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3391821) (lf 7748524317148222898218) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1351813) (lf 3490145) (lf 130853293113386) (lf 1351813)) (node (lf 96218744414351) (lf 8855364989270316662824) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793849541) (lf 945844441963970574) (lf 121509793849541) (lf 121509793849541)) (node (lf 15772246187) (lf 111060070252556) (lf 15772246187) (lf 15772246187))) (node (node (lf 82209907429036952849072140) (lf 1135043458626453624) (lf 130855977467986) (lf 82209907429036952849072140)) (node (lf 135802102669479) (lf 8855401021365870575662) (lf 135802102669479) (lf 135802102669479)) (node (lf 7718232147) (lf 1157559255793827878) (lf 7718232147) (lf 7718232147)) (node (lf 1135041811574325428) (lf 111060204470286) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10478164998020239958028) (lf 9150485859658302554128) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8523341871) (lf 9371873840927309676616) (lf 8523341871) (lf 8523341871)) (node (lf 14564270233) (lf 747674506507681800) (lf 14564270233) (lf 14564270233)) (node (lf 140754468700348) (lf 127553684439066) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 1035927981531652230) (lf 8043564129339985739806) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 179226167279687) (lf 88520215609352) (lf 179226167279687) (lf 179226167279687)) (node (lf 1826977) (lf 1071964470836232200) (lf 1826977) (lf 1826977)) (node (lf 3309863) (lf 7231889380094826070054) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188989886728962057) (lf 3285391) (lf 115461874925636) (lf 1188989886728962057)) (node (lf 7583703087) (lf 6715398563727063498796) (lf 7583703087) (lf 7583703087)) (node (lf 61028197556239) (lf 1157515274522755098) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735759) (lf 7305604285601620901902) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295670937) (lf 8043483056850111528976) (lf 14295670937) (lf 14295670937)) (node (lf 3825541145) (lf 9372026952319524274228) (lf 3825541145) (lf 3825541145)) (node (lf 134705007206611) (lf 1107978977626996778) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204444672183) (lf 6125057707475405668378) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1318945) (lf 6862900447727854010392) (lf 1318945) (lf 1318945)) (node (lf 96718788214909369626001440) (lf 9298140910026889052236) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 122610245001371) (lf 945833992576417800) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105599) (lf 91270471270436) (lf 2105599) (lf 2105599))) (node (node (lf 8560118009301034123428) (lf 7896107270340352737310) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535120453701) (lf 127554154201096) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925351) (lf 1098993765584617480) (lf 1925351) (lf 1925351)) (node (lf 3506487) (lf 8560181054193896308774) (lf 3506487) (lf 3506487)))) (node (node (node (lf 918828891648401540) (lf 3375481) (lf 9002920943954426413126) (lf 918828891648401540)) (node (lf 12550856885) (lf 9371927868729675431980) (lf 12550856885) (lf 12550856885)) (node (lf 8781650092566125297862) (lf 1098966830100152346) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577380161131920359472) (lf 7231871352502177021966) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 12282224775) (lf 9371657637358869921808) (lf 12282224775) (lf 12282224775)) (node (lf 4094124059) (lf 9298239977124063477814) (lf 4094124059) (lf 4094124059)) (node (lf 12618104422856315822162) (lf 17248600134) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 136905775554793) (lf 8560036932408750424090) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 99517413531813) (lf 9371720694350722990108) (lf 99517413531813) (lf 99517413531813)) (node (lf 9445588753034933305504) (lf 9298239990318203011150) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853197) (lf 747687700647411720) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 8560172045895129923620) (lf 3293449) (lf 3293449))) (node (node (lf 128654538801323) (lf 7379481348182792060968) (lf 128654538801323) (lf 128654538801323)) (node (lf 128107132035269) (lf 765700456734605324) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 8781289767206029213708) (lf 16040911047) (lf 16040911047)) (node (lf 3211591) (lf 134151559610406) (lf 3211591) (lf 3211591)))) (node (node (node (lf 113811198713999) (lf 3506559) (lf 8560235117180634153034) (lf 113811198713999)) (node (lf 16443220149) (lf 9150422825756193669166) (lf 16443220149) (lf 16443220149)) (node (lf 14027448521) (lf 17248321572) (lf 14027448521) (lf 14027448521)) (node (lf 64329148440629) (lf 7453367389375915655182) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 2080612379) (lf 7895990169053459496976) (lf 2080612379) (lf 2080612379)) (node (lf 8389107741) (lf 9298122885732774887482) (lf 8389107741) (lf 8389107741)) (node (lf 8120901719) (lf 1157555960211685458) (lf 8120901719) (lf 8120901719)) (node (lf 8523767867) (lf 8781532969282489057306) (lf 8523767867) (lf 8523767867))) (node (node (lf 1324087980348211239) (lf 9371873816738053865500) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117111478853765) (lf 9298276023513268551766) (lf 117111478853765) (lf 117111478853765)) (node (lf 8523603999) (lf 11140382728) (lf 8523603999) (lf 8523603999)) (node (lf 3391773) (lf 9002920925262728740900) (lf 3391773) (lf 3391773))) (node (node (lf 846773498580123812) (lf 8855274917277769089064) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 129206509478091) (lf 1157509776159227918) (lf 129206509478091) (lf 129206509478091)) (node (lf 132506789159081) (lf 9076536751577721241612) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162451) (lf 9002902914162754109482) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 11208351879) (lf 3195235) (lf 9076870034442821681194) (lf 11208351879)) (node (lf 131403384971407) (lf 8855401018067335692328) (lf 131403384971407) (lf 131403384971407)) (node (lf 121509793800333) (lf 1157552657113350158) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856929871) (lf 9002956940865608237068) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 114910844559503) (lf 6420151563962208682000) (lf 9076870056433054236754) (lf 114910844559503)) (node (lf 1499303) (lf 8855419035764380090414) (lf 1499303) (lf 1499303)) (node (lf 117661972979906) (lf 891806195512819754) (lf 117661972979906) (lf 117661972979906)) (node (lf 66528440377431) (lf 8560235084195285319694) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 121506572230797) (lf 9371864802941729341456) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325087) (lf 9298122893429356281928) (lf 12819325087) (lf 12819325087)) (node (lf 6241869851) (lf 945832893064773640) (lf 6241869851) (lf 6241869851)) (node (lf 8523800639) (lf 130852219371546) (lf 8523800639) (lf 8523800639))) (node (node (lf 22542605918217) (lf 9371729702649489375262) (lf 22542605918217) (lf 22542605918217)) (node (lf 113812943986823) (lf 141298250317832) (lf 113812943986823) (lf 113812943986823)) (node (lf 1810593) (lf 13288128520) (lf 1810593) (lf 1810593)) (node (lf 3195179) (lf 8560054953404329705510) (lf 3195179) (lf 3195179)))) (node (node (node (lf 42334217707533) (lf 3408241) (lf 127556503011396) (lf 42334217707533)) (node (lf 7583703081) (lf 9371765739143089799212) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300615) (lf 882794047985975322) (lf 114912858300615) (lf 114912858300615)) (node (lf 131407411798191) (lf 9076491716680959082510) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 14295670917) (lf 6420178585559972954128) (lf 14295670917) (lf 14295670917)) (node (lf 12416639145) (lf 8855337975369133785142) (lf 12416639145) (lf 12416639145)) (node (lf 16443416787) (lf 1157540566109143108) (lf 16443416787) (lf 16443416787)) (node (lf 1144050661371723990) (lf 7453223280784909303834) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 270353) (lf 7379517368183718068248) (lf 270353) (lf 270353)) (node (lf 1564833) (lf 9372062994310682837068) (lf 1564833) (lf 1564833)) (node (lf 999920078253867162) (lf 1098956382188716040) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3187075) (lf 7231889378995314442276) (lf 3187075) (lf 3187075))) (node (node (lf 1044936280432255140) (lf 8043708244528061857822) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 57729796874311) (lf 2105352) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443580645) (lf 1099005860212703240) (lf 16443580645) (lf 16443580645)) (node (lf 3408193) (lf 7748542329347709157414) (lf 3408193) (lf 3408193)))) (node (node (node (lf 25840603766799) (lf 3473785) (lf 8781596043866528170054) (lf 25840603766799)) (node (lf 1523892) (lf 9372080991117006307372) (lf 1523892) (lf 1523892)) (node (lf 8781650092566125265038) (lf 747687708901818404) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731607728) (lf 9002758783581515202574) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 100066162573446) (lf 9150341744470226436112) (lf 100066162573446) (lf 100066162573446)) (node (lf 12685107371) (lf 7896107285733515526202) (lf 12685107371) (lf 12685107371)) (node (lf 14564384967) (lf 945866983227408458) (lf 14564384967) (lf 14564384967)) (node (lf 9445854497302006923448) (lf 9076545766473557393434) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 125906229469349) (lf 7600842270470639566876) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728707) (lf 9372081009808703979598) (lf 1728707) (lf 1728707)) (node (lf 16980353237) (lf 909817289648668680) (lf 16980353237) (lf 16980353237)) (node (lf 3211535) (lf 9076680879959936892964) (lf 3211535) (lf 3211535))) (node (node (lf 26941055131685) (lf 8855220874082240544808) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044949476249747652) (lf 1157533965281181708) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15503777959) (lf 7748326142271943819276) (lf 15503777959) (lf 15503777959)) (node (lf 3342663) (lf 7453367404769078444074) (lf 3342663) (lf 3342663)))) (node (node (node (lf 927828394321764486) (lf 927848737299611694) (lf 9076743951245441122378) (lf 927828394321764486)) (node (lf 12416622757) (lf 8855337970971087274030) (lf 12416622757) (lf 12416622757)) (node (lf 16174948557) (lf 882796797234806822) (lf 16174948557) (lf 16174948557)) (node (lf 68727329169461) (lf 8781532962685419290638) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738724379) (lf 9371729694952907980816) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091067) (lf 9298140900131284402234) (lf 16980091067) (lf 16980091067)) (node (lf 5973385241) (lf 1157555961688080488) (lf 5973385241) (lf 5973385241)) (node (lf 7718264891) (lf 7748524308352129875994) (lf 7718264891) (lf 7718264891))) (node (node (lf 100617059377319) (lf 9298140883638609985564) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840311429) (lf 9372026973210245202010) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967070879) (lf 891806189405683720) (lf 14967070879) (lf 14967070879)) (node (lf 3440927) (lf 8781596025174830497828) (lf 3440927) (lf 3440927))) (node (node (lf 26941189316623) (lf 7527172394363048755240) (lf 26941189316623) (lf 26941189316623)) (node (lf 981897982156300482) (lf 1157515273717448718) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 9150634525732254580904) (lf 7748398199865981878284) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3293523) (lf 8781559999676346351658) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 13356032135) (lf 3342691) (lf 108864805060676) (lf 13356032135)) (node (lf 7010555477762724118670) (lf 9150566937645734903848) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 990906280989769868) (lf 1071945231530573838) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129856700463) (lf 130851279847436) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 936845490254913676) (lf 5829873768000938803216) (lf 135255500439656) (lf 936845490254913676)) (node (lf 135802505322663) (lf 9298239972726016966702) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327135158341) (lf 1157552658992398378) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826975260759) (lf 127552879132686) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10551960982613844549658) (lf 9372026932528314974224) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 17114325175) (lf 9371927884122838220872) (lf 17114325175) (lf 17114325175)) (node (lf 50033349713947) (lf 1098955282677071880) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153061708849987774) (lf 9076870025646728658970) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 89464347826477860678565896) (lf 7600896314765679738910) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 127008023109831) (lf 107756703195144) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105553) (lf 945866977925742600) (lf 2105553) (lf 2105553)) (node (lf 3326251) (lf 9076563787469136674854) (lf 3326251) (lf 3326251)))) (node (node (node (lf 86321394720901) (lf 3506545) (lf 134153572876356) (lf 86321394720901)) (node (lf 11879702673) (lf 9150503889449974857772) (lf 11879702673) (lf 11879702673)) (node (lf 122609439695047) (lf 945840589646340122) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372026984762366017710) (lf 7305649321597894688782) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 116560313385092) (lf 7379409277394614468624) (lf 116560313385092) (lf 116560313385092)) (node (lf 12416622745) (lf 7822347328837284118582) (lf 12416622745) (lf 12416622745)) (node (lf 14832804037) (lf 1157555959272161348) (lf 14832804037) (lf 14832804037)) (node (lf 1144050110474928310) (lf 8781388854094412939290) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1319057) (lf 6346391615862070296604) (lf 1319057) (lf 1319057)) (node (lf 1548449) (lf 9150548944137946316878) (lf 1548449) (lf 1548449)) (node (lf 6241869909) (lf 765696601867108360) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 8560054952304818077732) (lf 3350935) (lf 3350935))) (node (node (lf 58827831894059) (lf 8043744273325080887326) (lf 58827831894059) (lf 58827831894059)) (node (lf 57730333745221) (lf 135250735710216) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547813) (lf 16509747208) (lf 16443547813) (lf 16443547813)) (node (lf 3547567) (lf 9076707902657212792870) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1215997190170869775) (lf 3219847) (lf 8781695123058330501190) (lf 1215997190170869775)) (node (lf 64325524299813) (lf 7600878309163263246382) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436465169) (lf 1157532867380150308) (lf 5436465169) (lf 5436465169)) (node (lf 958579) (lf 7453250295785603809294) (lf 958579) (lf 958579))) (node (node (lf 117659959279750) (lf 7600833256674315042832) (lf 117659959279750) (lf 117659959279750)) (node (lf 12819325083) (lf 8043699252721969889338) (lf 12819325083) (lf 12819325083)) (node (lf 135804116164807) (lf 17248632906) (lf 135804116164807) (lf 135804116164807)) (node (lf 8523849819) (lf 93468823470106) (lf 8523849819) (lf 8523849819))) (node (node (lf 810742502202318980) (lf 8043618171436002656284) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1459212463857270853) (lf 9372026969911710318676) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980353181) (lf 1071946878649925640) (lf 16980353181) (lf 16980353181)) (node (lf 3457297) (lf 108862657576996) (lf 3457297) (lf 3457297))) (node (node (lf 97318390292645) (lf 8043591156435308150824) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 9395511308) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 6272631652368769122316) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244363) (lf 8781532978078582079530) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1187857) (lf 1135017070347386952) (lf 130855440597066) (lf 1187857)) (node (lf 65424767508519) (lf 7896134300734210031662) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948497) (lf 1157536166049300518) (lf 16174948497) (lf 16174948497)) (node (lf 136905641205941) (lf 7748524301755060109326) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 120409073885339) (lf 9371765723749927010320) (lf 120409073885339) (lf 120409073885339)) (node (lf 12684992669) (lf 9372026955618059157562) (lf 12684992669) (lf 12684992669)) (node (lf 14564384981) (lf 16375881844) (lf 14564384981) (lf 14564384981)) (node (lf 13946297028757492023354) (lf 9002902905366661087258) (lf 13946297028757492023354) (lf 13946297028757492023354))) (node (node (lf 127005875314855) (lf 6715371534432717832222) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412634141899923931268) (lf 9298276037806919712880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587343) (lf 11408850952) (lf 17114587343) (lf 17114587343)) (node (lf 3178789) (lf 8781695104366632828964) (lf 3178789) (lf 3178789))) (node (node (lf 34637770711055) (lf 8855337967672552390696) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 1157518572252381198) (lf 1679437) (lf 1679437)) (node (lf 909419) (lf 8560172032700990390284) (lf 909419) (lf 909419)) (node (lf 3539285) (lf 115460130095146) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p37099 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x312c29989148fe713143f98d03099a333c00a91cf8b9e46d248ac11111c7048c08247f38e661cbc2e686b68e77329c304803f19d61cd439785950b1a30742168ccf06a6173c32291c50a6646d41d3851d098a238c1a58339043e33ac65387350e66167c2cd834d0682027439d83dd0be606940f78009009d1cee333800d0706127424887f30e761e640e081d5009d238e1a98c1d194e167c1a6834b06822f940f8809b176e020448a88e3238710140ed8cbd18de443e009800695631014887403f8e6a1cbc8e18001007e19145588c890436307421691bf199d47362cf859b001a0f72558c0010e6a1ccc2cf859b06960d1c19c8169043e2ac467985f30be206b400991bf07a92ac600091bf1562333c03b807f2396002c0068c6f197a2edc0cc83b5239305c48e3c02d0f121d2e42e874a9563329c1ab87330e5e16542c683410672048c62582e50a72148c16a849b15f22bd427180d31a061a6c558403f8e6a1cbc1a583390b5e17442e28643043e322467991c70246329c304800100ee472428991cb001600fc6378bb70206065c165873d8e7a07128e5c59f069a0d2c04f51c986ae12640598104a38f329c30487350e6616542c683410672312c17285390a460b5457a8af3038a177c39e51c386ae1cd4397834b0672470c2d785d10c86439410f51c38e6a1cbc8e18644a2b71e448ad838ea38b0d2c19c801f0032087a8e1c357000e47061a583390036005410f51bf89c246d28dec01d236946ee39a872f0b5216ac31e8cfca3731cd43978cdf19fa183431e86430b9e085c667842d183946de121814f035946d61a983aaa35711d48d5455d8aba043a8cbc58d0e5e465a8d9c3390b1a04b28d8c5b90705469609d8553234946be2dd8164a35b08ec0f851ab86ce0f528d2c5730b450f1e1a8846f0ae646941e385a307da141c1c1465b8e6a11ec32d51a982f206b25e9cbd117a60d3a8d3c7350cb546962a6854f0705468e1f68450a17f169c85f81c0878f11bc1e385a2935b26b402d8059131126b64d6805714e946860d681b7233f172c0c7519d86a20e028cdc14f036d0f1e1e38450a3330d4c1cb8006a32f114422b860b0c7d204e3a4881290a71d0c429455d8b0a1dbc4358808809304ec2ae80490235465643587f8901f1d1c40785848fd720443f55193836a007c1ed4bc98b220f725e3c5b907011e965e48bc7069d1dc608782630ee221543d251918b9616d28c7cc7318ea0d3a0d1c277034605928bfc35122fd463613880b890cb201c43251338b4e44cc0b8518585de46128c5c60d231317342da475990921d628c3c3550c1e0ff238cc7270e314616394854b065e043c3db886b0edd460e396864d23030cbc41d883d0f7545fe25a8498a2fb2124430517b83ca012a8bcc27104ea37b28bbc5cd0d792d3e39a87310e5e2d5c30e8b4ea2eb07ec1008bfe96fb197c2d34b0586960ce4305860f044127c61a58341002600340f946f98b3e0d341a5804501351b9e398872f0dce1ba437986f916f927be39a873313e227ac2ee89ee8dcf1cc4397917515f21b9c58251758de21b7457b5153a2a60e328b9c8070fa9435e39d90d6a2e307d40e2516f83f207128b6d0e118a1453e8a7838c8e7b1cd439787970f3a1ce439e878b0fc605c41f581f5084a190a8b5c17122d3052c8b3d1230f112da639a873316d11cfe39f879ea2cb1824886c3eb221a07128b1d0f7071945860ba915f8e7e1e428aec7910722456e39f87d68eaf217c3ab515989c2007406f515783362f028aac7350e6617c42f983ad03220e340b891538faa201c3c75151801e001a8a7c3bd17812b3639a87330bc2178c566514da29a0e425b4c5e10bc62da28a6c7cf10be1fc288ad1150b4d452e42487dea29331340508cee8f0f1cfc3c351478142312a8a2c355001a10441c15143829a1e568918794a163180c8585141816e001a89fc8070fed44f601b8be4a277169c40d87f5905e1fd289cc3c90be144de0b791358b4e44ce3c5885f102d44c60cc814aa25f08040ba512d9a0e10ac66a512b87660e32894c00d000d449e2d487350e66167c2cd85c907aa17ea892c4b30d0d448e42e877e8ea721743a95109a2120fa2890d0bd0fbd447e2e38d06a23b1a8c552511b85361aea88cc6a30d3a2d5288bc7330e6209cc3445115903a444e88583eaa2232064870510f87d243cc1b0510d8f3a442e40387e298cf319c0cc8cda98bf317c0cc8cbaa2131f8c2d3873d1039441e0fd9105a17642ca881c7370f820d8a880c7390f1643fe8758258a1fb006400350fb885643e61f5839121ef43643ee50f587d20d94879c7db21e321743e050ef8e661cbc26f86b6a1db03740568006a1d709f40ba50e98016439e1388166952f1cd43978a971536186c1f550e5802a001a871c7330e6209d434450e18cba169a86fd0b9038943762d3839121b7205c86cc85f0f9d435e3cc81c2a1ab169c85f81c4a1a721243cc50d1989a338428f8ceea19f42ec0e250cd82ea1cec3c650cb8e76432640c85a694b31ccc3988a59150a19cc54350c78e721e2c0ba50c5969618745a250c389c2126a858d0b12183169c85fc799217b212440c50bb82ea42e63cb90b790be1e2a85ac7350e5e084431f50b383f6180c0e250b183f60712857c1fb02e942b621583eaa1571ccc398872f0d761adc12785a90d11) (ReplayFast.packedGroup 6 0x2aba8d8c7490f6121b60fe8c8c8f5721b43d551938e621cbc39a8b830e662e0405480a716be19c439787330e6a2e0406480cb033e1aec5b6869d1a111dae42c88110ed532de1d98cc1099a32da555c5e1155544862a5858495ab332c66d842b19ed299615186b88d2329943488cb5077a32ea55dc7350e5e2aec2ee8ad495771cd43978abb164942d61a58347233520d624e80ba8ee71d143af476f906a21b43b9410f802246c2073c0e70ede043a5d2c85f108d2b1e399872f158d2cde13a8915852e0952440c91511012b1e27486b6922b0d4448a4a658d220f045324aa9999e33ac2668d0291032204554859f0b360f7439a87330e5e2b1c6798b81164a2b562f18a2695a716fc0b24aa986960d1c3998731155206da568c59f0b360f745218ac78b3e166c1ee87330e5e33cc65e8bb707822ca455dc5df1409029e39987310152029c3454aab804a2ec2554c27b0b7e1a2252bc7310e5e167c1a6834b0682027c0f98923227a295a532c3b51995290e39a87330bf61cbc5c0893d144e2c942f18027176128de39a87330b3e166c1a58347035a0f542e585f0922b130448a4a098036001a34bc6970b4d27a61b2896ba3a2052a440c5b721c520ee41d896b0e5e2204003483b80362edc41d8c6f0e5e0d2c1a389e8922f25ac41d872f0696472c48b8881000e2f946378347176e020460e801713d306b46448197141125ae5db8009068e0d2c41d872f13d228240d680010b3e16541a6834103e6027c52189170c8a2f94019808112d6307408d820f039a03f403a49e990761cbc2cf834d06960d0400481f3013e290c48b8c6f17ca050c0198aab016225aa4add0db0b4d24e600b818a8ee304cc3b848ff8c1a42d243dc59f0b360d2c1a3919290771cbc41d8271155521a62dd87350e66172c0d285f290771ccc3978b370e622ce4339873b1a0120e62d3912107cd20de00b80068fb30d843c9d1d102911dbe3b7886b0ec91c263a2883a8bf717ec2d485f88d232ea45d283b317610f0e00981b686bf0d2c176c3470369067e397873515a20d7c55d84670e662b4c2ee819f146e1c94119864f10721d0c3b3870912720acc09a84f901c5067e397870912721a4439a8ad10e662b4c1af8abb0bba1cc456a887b0b3e0d341a5834706820bb43398aa9033e33cc1e181f3016e02d45db8007009a009c04e89e9002e46da1e1c7350e66056c0a785fa833f1cbc3998ad30e1224e4159813506be2aec27c873515a220dc0cf804511fe08e48f491de833f20dc397873315a61cc456a82ed0ce62aa4384893905661cd4568835f1576177427c84670b3e16541a58341084607cc1ac8141029e0f0c4f487d9046e067c3a4879285db0bb468048378e5e1c2449c835f1576008c8eb88fe8e130bb4348872f0e662b4c3988ad51a0219cc0578aa885db1a44397873515a21ccc569835f15761774233873115aa1c943348a650b6e1a245638a3704660bb432788370e8221a4384854b016a256a563ca650b6e1ccc398873506be17c434485cb0bf62af61a391b68d231cc43978ad50e662b4c56386710d222996397873515a20d7c55d873315a61ce62ee8cf286bf1cbc3998ad30e622b5443d859f0b360d7c39c8ac70ce2340448a91e707b924562de87e780220e0a39cc72f0e6a2b441af8abd08c61cc456a85470e662b4c392859f0b3647b41ac873907b6176c48a8a6511fe08e432788370e821f9c204803512b602d42608aa90ce63402532c72f0e6a2b442cf834d06960274034806b14ca2b14321861f19f924568f6836f12291ce68f6836f0e7147b6397835f157a167c2cd834d06960f5400e91ed013e2f9447f8035122a02cc4ad51ed8012166c2cf83d50e73007448a435f8e5e21ec2cf859b0b2a0d7c1b391ab0846002439bc01d000d0d7e398872f15aa1ccc5698ac70ce21cd4568835f13d2177c67986919a0216dc39b435f8e661cc42cf859b06960d1c8f68d0106be176c1ee81b706ce0da413d869086bf47b4680859f0b2a33cc2f6873706ce0d7c21147378e661cc4343435f83220ffc1d6859b093a0d9c8d58cbd06be1f043e187370e721e243a691ef0e5e21ec8f8c009000d47be5db83ad0e5e006400f8397005a30746448ac500b605b28f6c72f0e662b4c3988ad510f6167c2cd8595069a0d2c1a386710ce62b1c5548367235602d42118009000e006400f809d236e012a1cdc39b000d47ae04891e98eba1d0c072c76701c9479e2db8686a3bf00c402288ff026e477a8f2c38f23c70d8c8f0d0f10f99477e2358090a3bb148c66c51db847211ac32751d9a182070a8ebc59f069a0d2c022809ea32b19c427a85450d9a12948ca8850a3ab0d943e587870299474e8b38172a3a31e148e1c8070f911db63a4876ca377130434351b986c22d862d387c11497217440a4645994e2f940ed8c6e8c8719142d78642922b1cbc43d80068fe7198c2d3473d994e33f40fd8c888e7716fc88b403f99be46e48dd8cfd007e1cd4399872f0b2a16341a58341194e33ac39d87f30a3a24540f88533228e1cf431e85b314962cb614d86b894972f942cf834d0696292c00c8123013e01da525c59b0b1a13ac00a8a4b23862cb239ec6090e6a1ccc397859b0b1a16bc2e685d10b9e171464484eb19e62d845b38b630bbe1b8439e491599fa46e48dd803f0e7633ac2ca858d0142)) (q (ReplayFast.packedGroup 6 0x1cc42cf834b069a027449180830e662e140728b2b0bba00044488c171762202434880810b820dfc2088bdc88631cd439987450bf5039639a87310e5e167c2cd858d0862248c0728425072e114449e83db0b8a465c0fa84310e6a1ccc2cf859b06960d1c19c83db07aa16e42f98179035a087c4a4897912f645545cd8081179925ee5d4808117ad25e600081e50822013a4a4cc0722aa2fea072c72f0e6210c449187350b3e166c1a5833916ae252400e801b07b6259c11391c10b8a03924b3c7310e5e2d5c39a8aa70c86016c610494f907e1d86408876092931cc4397808306960ce4309861f154e006c113493d8b3e16341cb8456923f08e4235808e91cb1ccc39785c70d6d22c60088380911b02ac00348818b6e21462e385b49013020c398872f0b3e166c1a58347036e0f6c5168aab16551dae1a988810ed61ff600880068ff3138406c476b8b3e1654211475f8b7a1d7a366c135056613f4071876b0d990eae1a9859f0b360eac1d287b98b920f723dbc5d719111e8e2c1897912ce03ec4a445838b0626ac0798af88efb1cc4397897d12f21bac4b3477184ea095a3a4c7490ef9022e045883a8ecb177c15891810c9d1d0604187330e5e2c0c2ef89f48b0703dc07889c68a8b020c397861f1896337c2918b4a894f30cc63a86e7065b0b540e1426385aa29ca053c16b1909022e397834b06822f940f8808b116200e4472408b806a00dc4a740838b06022c041832d17d5020e131808b0b2a1cc4399859f01061a2c260842281071cbc39a808312f61d9444687370e6a1cbc0458595010625ec05a8b5f0a8a1d943998b81014e24f415984fd04c6160c44687250b3e166c21183590b7a129c1c087f907b61d042ed88510d991d963998731016202cc345432d84c61cbc39a859f06960d34045809f123e160c2ca8bbd0102309c196801108450cb63978735111a4392131c08b069a1cbc39a88810b062fac2cf834b013e247c5de8081184e0cb413145838e5e1cd4041897b0e622e0c3998b810ce219cc3fe432d81160d043978735111a0d2c0f98327801e4392131c83b01161cd4397913d14a102161a083390c1e0b92041c72f0e6a022c1a0834b010607cc528859f069a2f940198084846b00e45f240878b820e02041c14101061d043d187310e5e1cd45c182ef0e662e040438271155d0226271911a810f19cc156826281071cbc39a81330e662e043b28083127a13f415980e28107022c39787350b3e0d341a58083010b027c48f40838e5e1ccc39a8b810b062db427788090eea1cc45c1854b0266022c3928083064e0aa40cf80c5139215a42c28121011202145c6408390a21cbc39a8083155e1ccc5c0858316da13bc04387b70e622e0c17781330e4a0cbc8e886c90d3a067c06289c90606093c57f40878e6a1cbc19682350462289c528872f0e661cd45c0872523a2021c36645838e5e1cd40418aaf10a21edc3988b8305de04cc045873317021c942cf834d0696031c06689c9033e0aa4184832f23a202bc04f8b5f123e13d411a82310d9a289c52880878bb642d2041c7b70eea1d94398872f0e6a2e0c177813301161ccc5c087250b3e0d341a582ad0f7224f43b8858309de2db406380cd1392067c184832f0242015404d891f0106021a48bc0cb000d020e39a872f0652020c09080c71391021e39787350e662e043b884ef16da160c3b287b9127a0ab43db87750e622e0c177813301161c9406380cd1392067c184832f0242021c5c647718e5e1ccc39a8b81055a1cc45c186730e4a214436687710bb61cbc39987351702096c086808b111a167c1a6834b068e027c48f8035122e290c55d81b5036e006c8a84a438b3e166c1ee801106ce03023b8c5db0e5e1ccc39a8b81055a1cc45c1867305de152c045834b068e1dc40a08b8d036e067451347b9855a04cc27e80e281171cbc39a80090116475a3b3c7330e5e175453240e7826a039a2a2c7310e5e1cd45c1854b0a8a25ec05a8b5e8ebf1ccc39891248ebb21543b347438f720cba2aec5b90be1022e04580150863167c1a6834b0139023639a872f0b3e465c321408b811a1cbc39a891f011624f42cf834b068e00742ae8b25004611a400a87430e8a06d434881790302465c21847458e6a1ccc397834b068e17142f885ab0b7646a431f474397222ea439a872f0b3e163422b8bbb08662d422aec0150e6a023400e859b0b3e0f5443d85e9000216341a58347067215742188451232e10440bc821f009e07940d64431811a1cbc39a891f0e662e04045893d09fa04d4018873117061c945a887431542190c02d822d1842301c047843108561d7c60687450822203441d85470b091d0e39a872f06960ce40bc821f044e0396306863c811b1cbc39a891f0002022c49e81350062289c0108235148603943a1875d0122023422f805516a246642ae40e580421cbc399873517020acc27e813501c9461609a91ea8ffb2d7c05a8aae8e8f1d1c3fe455d8e5e1cd42cf834b069a027448f859b0b1a117c234846516a22c9441d845108220f52045c0310e621cbc39a8b830e662e04392859f069a0d2c8ef80c30192032c00a91931392067c35d8b6d013a25ec09882a9061213bc2b4869d123e152c17791850aba022c5e051df80121cd439791d7911a001a8e8c7310e5e1cd45c18733170219c43398b5f015e) (q (ReplayFast.packedGroup 6 0x29d25e6c1f5152d29865a1861d16791f7e01f86e5183a167c2c6834b067208843ef85c9089e2a5a423c847179a1a6c34c8a60979b1cbc3998847033e1a7454a4a97802a048c03e47df8dca0d2c19c82210c12176400c8bd7152e198c3ef86e70596435254bc6e506960ce41108bd70bb2006430485b11a0e1f7c37382cb038a1e7440387e3152e14748618cf08fbf18245e687df0fc6212440388190f3a06fe0df81c49053217c4144bd78dca1cf25e6c5130efa10941f54a3ba2ba05d23bec07d020228e2372c5c50ba2173437281f50efa31fc67286070cc628ea581c5dd143128ee53591328efb1b940fa8b030b9a182451d81c50f32212440c877c96cb2d943708b66947316c451c4baba26a05d256fc81f0b4d1b962e78b030b9a17442e287350e5e190c21286e519ca330c303866315be2b9c86e4b8390be2d7e40b85a695cf16c426284cd0936336256fcce50cc6181c63f8513147629ac56cc5a70cc6205c40c885f10921f3c3c58861072205cc351870094d7336c0cd8baa947716c41658a3984ae272e00a81231393001c4dcc0b102051b9639a872f0c8610942e785cd0b621824372877d102e207442f88070f9e1f8c1f5851d199e33ac24d8911898a0e423f9cb7f144a178c59147b78b3e166c1ed477d8c121fcc68147398dea1bac07246e78246042a372c6090b9e17342e2851307d61f743ef885f10921f3c40c8cf30fe6453c66a42358016058a0dfc5a700db1bbc37280e4807f01b401f8ca682f706ec5a586e1169100fe2ca858d0a720d0419c82e50e6200fc11a8c3d05aa06fc66d817b17062a6a0bdcce106960ce4110817b0baa26e43a041bf99c20d2c19c85cb0b8e08840df8ce4846b00fc2ca858d0a720d0419c82e5069608d42eb85d304422a6c85a85838e26340a11ac609007e16542c6853906820ce4172859f089e2f5c0e281bb0f32212440c82350b4d129e5af8cfc846b1cbc1a583390cc644b42ea822114d61bb453941bf8e262a6a01fc5950b1a14e41a0833905ca16a42e285d10b9a00fc61e8c7f19ca1b9c16a81c50f2e1e6442f88490f1620640b890e118ce445c671403f8b2a163429c86090b9a184c1a0833905ca1cc45eb81c50f3a1e6440388490fc620640df852314d645941f48af70c720ffc01f406d994e01b42ca858d0a720d0419c82e50b3e2f5c67e81fb16ae06ec3db844e83771cc43978ae315d21b7c573406d99be16541a0833905ca17142e685cf03ea1cd43978643084a01b42c183ff0b1a14e4398860907ce1f7c4248819037606fc2918af915ee1b6c2d341bf8fe631520ddc5c50ba217342e781f50e6a1cbc32184250b2a167c1a0833905ca01b411a8583083218241ff83e70fbe212440c87e3100e1e742c6853906960d1c0dd81bf05aa129c0d78c2f188e24440cc89ca8b0716542c685390b3e166c2c183d317ae337c39a87331896148c5798af50e722b622c1c5b10b52167c2cd800d07b60dfa0dfc1f50e6a1cbc32184250b9a16a40df4235868207540fa87350e5e190c21285cd0b2a163429c833905ca2f5c373823519ca198c8ec423583861e7440387e317ba0faa036c1f50e6a1cbc321806d160506fe0df9117179a207440387e307ce0b5461e406d8b2a0d041a6811b0b1a14e419c82e50b3e0d2c0f8841f00da160c0dd823517ba337a11ac95f046a2b7a2c1c5950b1a14e43988bd714721b7c51d406d8b2a0d041a6811b0b1a14e419c82e50e5e27243be806d0b06312a54dc72f01ca2a6c3758a7291e3186c4788059132142d63988b391705314633190c897d7167c2c685d10bae113a5eec52318952f5e16a8c4a979b0b548b68c54971b167c2c68b0308a92e0e53586df14e12e0616a81c522021e5a5b6c3b306c12d7e2158cce949b28e43708a4c96af188430f808296a3148c6264b3985aa3132488cc550a3a4384622875f18a12306476891100ba23024dcc71319c9262e39a872f137a26e430e898a9657148c3898b4a964b169c86d838c960716bc2cf858d155e173c2284aff94ea2c3c30e8b08921726b44854aaf8e6a1cbc1a583390c8618f42e8821e9557008c11880332309298e8858830908f298c88e8a9082df1e2c414884702de2a9e31285df0d4d0f6614a8259062e035a1ebc3d70b320f62550c3010e1d295e23691a294a311d42a785a28d071cb4326422f845e192a2abc6830aae1c32521c1c7235928b62c3858b083d289e280857908de168a4e3c35b08c210224bec01500e9224600791ae826704cc39491208e8b0d5c25b849881cb039400a872f0e6225f44e388910e8a001a4bec7310e5e2244004897c93eb33dc0fd8c84938f00444e349c98b3e165420f808a938f0394398872f112243924d5d15b02e525f6003801501c925ee10781d292f309c448a49678e6a1ccc2e4855d879215724a4c5d321dd1e4e3c98362927b0a5c06f4923801202fa404cc27182e1b0c61541798b8a17ca072c0e50e5e1cc40bc40e581ca00443a2c00f0b3e1cc439785950846295c59c443188220132072c0e50e621cbc44891f082f30394448800681cb007404187310e5e1ccc5c280e5165617742cf858d02f2305c665874519b611442168b5682f31cbc398859f06960d3404e892301ca1cd4399858d067217ec2188457101205e411348098e621cbc5ab8083154e187c4b347458e5e) (ReplayFast.packedGroup 6 0x5d40b9870116ae18741c690cb8bc62d325b2c5a90e661cc42498b650d0e197c6134c0d8b6216bc39a872f07fa30342158523172343145404b65898a16bc01f81d3059617fc39a87330a26169c40b881910be21243e7878b10c20e441c7870116ae186c54e85e302e12026603872f0b3e16341a58339185646a44048c13099a2d941138c2108ae1c4c5308b5715292d966098c2b099a468c5fd4aeb8e621cbc5b28aea901346a46158663007e16c42d7834b0672126c2898809044e30840e985ff0e260b2c56cc70121962182404cbfb180e00fc2d487330e620d342e28c1715b20b8c8d991c104fa093c8868b910d1205cc40487910f66209c2f351c18b62125c12a8bd7815e036a56cc5c5182e30ac5fd873315b24484892910d17222f5c8d7c699140146a66158c0717f600fc2d885af0e5e167c2cd858d06960ce426284eb2346089c610845703a617fc38982cb23520ff4606842b16960b8c2918beea353198c2d487330e62144c24987010d0e2184613884910322df28d1c7330b8a449460b910d172226ac890877d0d3628025c8c3bd17212b6601f85af03a609640fa827d15b205d28ccccc7014230ea8c9c5ff21b9461664180a11865287639a873316362dcc2f18a1c93af1cd439989d6a303177c56e4acd802a2b328bacc8318661c4c266852116cd45b60089126a2b717fc389912d909220ac31450b596aa2a1430e8b4c94c31cd43978a6114fd314627186ba95b31e443d9884d0f1e201c3ea8c1718560e3c35483b315b2202250ccb691431300e14b8b82837f1cd40df4b838b62001c1a5834704aa061c0aa91a095f7339c572c0a1188d2b6e0508cf09577180c86a4ab7884a28960fa8642807f00fc6534a178efa1cd439987f30dc227bc57d85e315b51fce39a87330e621fca0b7c7350e6205ac30e8a250dbe287201fc16f052e00fa131d173072106fe50b8b69162500fe0b782630b62095401f8017037e001a3bec7330e5e020c55d8bd70bc22ca20dfc123015500fe0b785d50bae098c0df803f0b6216bc397859f0b3616341a58339184208946158457180e1c4c1fe8531182613ac266884716ae2d0a0b7c263037e00fc1a5833904422adc2e485d30efa308460b8bfb1856181c57281fb0cc61c4c13e8b8302dd1df62d885af088600643be83fc95cb174c2e487330e5e308460b8bfb185607ec389884701062a941cc85dd14f52ade0df8263156e300c14d8ae493a71cd439989d293b7177c2f08a7893ab1cc439789dd13b61b7c4ea49d7953a275c2f18a76980730845fd860703f60a6c2e38c1704b20b2c86f910d02e12ade1a58339037e0884131803f0b620d342cf8c03024600544be8ab7000d300e2d885af0e5e167c2cd858d18422fec6158457180e07ec38983fd0a62304c27584cd15292e062d88ae98a62126a572c123002a43ba566c12301bd286e399872f01062dc42ef8a1a9573048c00a80070206029406c426386820ce417289f504c52ace39a873315f61a6c14b8ab293a72a444e985df151d098e131834106720b94537c29b04b11bce5ab87350e5e2b9430e8ae884c70d2c19c81bf0442098c2ed834105ca00fc39785d914de30843798bee94df16c42d7834d0b3e0d2c221801915720fe2131c34106720b9413189f5852e09624f3c79f0e021ecc433426386820ce417281bf0e6a1ccc397834b0442098c2e385d319ee311c4fa8c851996181c16a81c5180629cc536879704fa186c42f86bb0f9e2442131c34b067206fc11089e706820b9401f872f18a21724566873d14de32346198263192529be21286070e661cbc2ca858d1702096413e915b14e629bc38990b50d32334429b912d14d1456e3038b39219b1c4c31490cd10552e063038b8118a944f68a08498a25b16a43998731098a124c1c886870f9e341442f881721c131463978cf7188e27d467d82638e26098a566c5b10b5e0d342cf834b07f2005455cc079000e010c04f49e786820ce417281bf0e5e0d2c6108225182e2fbc2e585c70de70b545fd8c2b22ea1c4c53941bf837e329a374c6e90de603920dfc03f0b6216bc4f3844907fa06fc51c81011571206e40d85a6957316c41a6859f069600540038077156f002404f49e58e6a1ccc4f28acd156e177c55c41bf8892174439a872f0c8607d42e6834106720b9412c827d037e30cc649860705aa31420dfc1750f221e2c3d9885f103e1e5c30381be9807311c30382d5219d279e2e885cf0b9a17142d78c2b182e2fec6038aaf0c0e10944f3827d221a05cc3c78791100e1ecc3ea881f07220e3487084cd0766309c6098ad98ebe300a4f3c5cf180e173461586630ba22fec2e28c170e661cc412c82cb221a44848928bd713ca1a6c51486df15b1279639a873313ca279c2ee89e0a24b173c2e287b6a24317442e2835ea23b44d40b9510d83362e4201fc03f194d26e64dc8256a1df16c43efc00704aa02ae05580d6807f00fc66f46e58596096201fc03f0dca167c2c6834b06721f7c2ea85d30442113c54b8c1ca1b729b43708a9e99c71824398872f15122a1c5f5c6e10dbe4432507ca0f142217744fc4bd78e661cbc55d8a2a8fbf182401f8c1d0fbe2fac5e68d0317ae060c12c82cb18a307143ccc79910923142633c7130c5130be05280d697af2fac54b48478e661cbc4234a758e6a1ccc5428a830bba)))) (q (q (ReplayFast.packedGroup 6 0x31f46658c630efa066434c89ef0dc228a24fdc34b068e06bc3998387099a339c6418c6b142e06642ee8a10860b0d2c1a381af037e321463681750f16217c3c0814c85cf0d2c1a381af0e660b9c4fd84cd18fa332c1828c6293f70d2c1a381af0e66339c6418c6b060b1df40cc91ae85cf1cd439987310e5e2c1c58c8b13162e2c544fd8ad7121a11742ef82b1046e0c14173813723052dee2d8918716f6331e084810b019e02c40034b7b86960d1c0d7873315d62b9c63e8ccb18c61df489681990d32287a581c59b0b1a13ac01f80550b5e1cd4399859f0b2a0d2c1a381cf03a60b8c29b8b7b04fa093c58185c508ae461c8618cc7075a46a2861c58d0b3e015422b8cd119c2305c2168b10998f16342ca85370b3e00fc02a8457230e1cc42d487330d12331c63e8cc319a608042178a58998f16342ca85370b3613ac01f8433198e08045774c1799a213346774b03807e01542c685950a6e16c42d787350e5e167c1a583410bb2190c22883fb0092305c02381f2837f1ccc0df8b691605305e2d880071827032405c4a79936229e402b890e96f716342ca85af03a60b8c29b859b09d600fc4238b7b0c2608046638c7c96f716bc0e982e3039e2dec2e29148980710b46704b7b8b3616342758847069a00fc02a91b30e6a1cbc2cf85d90c8611445bd800101bd2dee2d885af0b1a165429b83fb16f60d04024803f00aa1be41a58347035e300c60989e515f5304e34880a694331ccc3be869b0d462862053c7330e5e2fbc3be80a71409300e1a58341086207ca5bdc59f0b360f4c1b38b7a97df1a6c3518b1496f716a41a58341228a07ca01fc03f18392b6e02081f2949706fc58a85df13f528e60a6877f8b4e292c3bf40ab83a6060c12c403f815600fc1078017180502ae56d85950b1a00fc0558a390a722b9460e85b10b5e0064221800707f2138424b8375075528e62e785af06960ce451c40a5814a040a572c5cf0b5e16542c6834b067214dc51cc2e303a628e41134adb815616c4861803f0156173c2e991750b921ccc3978adb230e0e542218c21182e30ac6098bef0e2614840418b7b0bba2c7a56dc03f0156173c2e9917515ca2b6a8bac5af06960ce48b6c2e316b3074c373822695cb2d6438980ab0b9244b41af8ae51446339a572c7130b920d7c5118ae4a25b30f48ee8c44987b148428e8c3c96b302ac2e7803f18422b2c17186e69597173c8a44ac999de33dc68387330b36165468280110d86130c65f849f16b1278e39a873315962b242ef89e294471ccc397808316f6177c51151278bc22c7250ac7330e5e1c4c34e8b7a90131cd4398808316ea1b8457940ab807e202450a80ab22370b8c53750dd8722189c5b9cc270fa102ae01f8809015628542718b3a82df16c42d489f106fd02ae667858d0b2a14dc50a85c70f6e0d7c2e68b3b098a1ad412a816f01562dcc56a877d229210ac30d8cd9187a148450e40ab8b620054003918700e602aa5b9c59f0b1a113c67e8afb0bfe1cc43be90dd13ab1bb436d8b4882df1ccc8a48afb02de27544ed89d682df1df44f2861d02de2874641852118652cee399872f22352ab639a87330e622dd450e8aad16e619cc67c4aff8e6a1cbc57f4b118e621cbc5a08b430dbe2cea578c7310e5e2c6458886df162d2bbe8a9817495d71cc43978aeb0e722bc436f8aeea15744b43e84c27909220aa50aca15042e17642d8834b068e00540038011001e42aa4b7c72f069a167c2ca83410236107c67e8cdf0e2610ac524896f17ca00e441d4a15984e16bc0e982e3142a17640e785b1002a449a663c72f22ea32325c8c7350e5e341c6728cf1085614745c84a158b1a166c27587350e5e171432187b7084a112450a8cd5198e30ec66186630a4229ae3029114942b0d7c2c685950a6e28545738ada942b0d7c3998a6b190a320c61981bf0a422d8c2ef8a1495cf1ccc57384cd19ce31143be85230d32443650e8b1d0bc2287a56dcadb18a9309e2d885950b1a309c24b849b22da468c8f382e3221a14e28e0c5ff0cc61c4c56c510d8bb200542d88007015a44342d880070b5e470406c807307f1479e2d88c27092e095c8efc0152281468e2d88c27093645b42ec80152345449e003910d224d475e33187130e0145b62d787350e5e16542c682170c86074c22482e30a71309e6678c270bb213148b68c88a34744348d151d196c20d928b6c015221a16c400385af234607d48e0916d07f233f42ff8cdf08560e443e888491056160c314516d83ea16c400a8007084a0e443ea88070f1e05c40c8916ca3831cd4399859f0b2a0d2c1a3842306d6004c8d4c1ad0bf5468e2d880070b5e073c893c34b068227c40f98151224d44362d8800706960d1c894800b215706b48934c27898a16bc39a872f0b8a085c892864303a6109422482e3184e33546618c3b0cc61814623c5232229309e2ca858d0a720d7c5358c3318fe181429190f894d70e443e7885f0fba205c606877d14d61bb437885a694d730343be8a6b0b4e198c1f58ce494d71cc430286dd14d62882606cc4719b62d96302852307d5202601f85af0b3e16542c6834b06722fec60388090b9a171c1138c2108ae305c0e982e317de30342898c2716ca14da613c2cb0b9a30842ff85c7182e1cd4399872f0d7642ac13e8c270cbe169c40b881910be21243e7878b10c2) (ReplayFast.packedGroup 6 0x173c4df886d00aa0ce41a582270ba617242d885af0b2a16344e9839f07320e8c4eb8c8519ee33ec6738665141610bc66d83fd0f3e14dc12c800701a626e23cfc513193e180c165916f0f3e1ecc38988670e01282e2e985c919f6173c67b85d7007e015419c834b044e1cbc58149d3807e01542eb83390696173c11385d30b921cbc54a89d319ee1c4c67d49bf814e175c1a585c9068e06d450584250b5e00fc02a80a70bae0ce41a585cf044e17242d889bf0732287c5ab842f13ae336c1fe8a61814e175c5724a1f814e173c2eb85af007e015419c834b044e074c1718aca937f282c01f8055014e175c19c834b0b9e089c39a872f137e2d5c547861b152926fe505803f00aa029c2eb83390696173c11385c919ee274c02e80a70b9e33bc2d7803f00aa175c19c834b044e074c1a685950b1a0b8c29b91b3189a14844df4a0b814e175c1a585c9068e06d401f8055014e175c19c834b0b9e089c2e985c90e5e29d4505839914c2287c6428cfb04022c0e3898a88943f2bfc39a8733143e1df2530c5d70b9e17246468cf71522283a505c7350e66282c59e8b3f14c2177c67b4a75807e01542eb83390696173c11385d30b921cbc1ca839f037e321467b8cfb04021c4c54a40ab8f6e275a053c0a70baa2aa401f80a70ba2163402a859b0baa13ac1a583390156089453a818102fe2e0a53ac58d0b3e00fc02a85d108ae29d42e58ae70b362b061ed81be94eb17542e885cb0e6a1ccc3978b3d16862cfc5308d0719ee1a6c2ef8ac102fe282a50fca0f143e29d2573cccb086633da4dac9b500ae2462570cc171a0d231602d805d118902ae05385af0156166c2c680a70baa13ac2cf803f00aa174422b859505c614dc8c3838115520b9a549c58d0b2a14dc2cd84eb0e6a1ccc39782e7225a2d1c5a28b4b0d32187468349d78e66275a525c05506720d2c113858d0b3e115c39a8733191a32145568aff0efa283c50fc61d2195283e39a8733141d27f6399918113dd276e5258c928fef332c67d84cd19cd1ad639989fc814f00fc05385cd0b8e1fdc43689db0d6a09641af82cb143e2a4c556cc7d08663232549ca9319323344665860321be05c40cd8ba8952700fc2198cab19ee181c86f81711523066c5dd4a1f807e21b402a83390696089c2c6859f08ae1cd43998a83150a27442ef8cf2941b16342cf803f00aa115c2d885af0e621cbc1fe838115122a1c36f8a8093c70d0419c82e48fef00fc02a83390696029c2e682270b1a167c22b85c70b5e16540e982e30a6e461c1c089db0d6a0d7c3fb89d893b72cec05343818702300c66849d98b1a165429b912d15011fde2c685950a6e167c02a84570e6a1cbc3fb8c7d191a320c2198c3d21891fde2c6859f00aa115c1008cd119ee434467089e3085a05ac50640a7807e01542cf858d06960ce40538cd5192633c43fb821f13b2115c68384330e6200fc65881f9150e1cbc54486030cce1b84860916e93b300fc6498cb103f20d2c19c8055043e1ccc2e28cfb224a0d7c4ebc9d713b627642ee89ce8fef029c66a803f00aa16bc2cf85950b1a0d2c19c87f708ae089c0e982e30a6e461c5c847f7814e33c43338c930e661cc42e28cfb224a0d7c3be87f703ea287c13e81750f221ecc40f8a91142e169c37486dd13de177c5804a9199f633c42d487330e6216542c682e3049e14dc62a91570d12148434a8aac943f33c439985950b1a0c1412c8c7105c6066429b8c550a4227f634a8a1c8fef171467d8cf1007e01542d885af0e6a1ccc397834d0b3e16542c681cf03a6190c17184510a6e46cc62a83fb0a421be450e86950bbe178453c4695943e17744fe42e78e621cbc2ca858d16862d0458886e10a6e0b8c57040a78b361634275803f00aa0d2c19c82e7043e029c4368aa9108e09f42c6859f007e015422b85b10b5e16a439a87330e621cbc53f8a8f152a2a4c548861b0d2a32346688cef02ea10b43c78ce1100e0ff43fb8513092212743388a198d0e3412436c86d03f20804655486d90da31d2053c2e7007e01542cd858d09d616bc2e28aaf084a4494053827d06be2aa450c4ad78336273a525cc7d099a320a50cc1bf007e332c6428ad7147506fe39981bf1495029e89285c506960ce401f8055043e211c8908ad713ca28640534ad7993e07e46424ab5872227ee86c879685cf166c2c684eb007e01542d7859f0b2a0d2c19c82e708ae089c0e982e30a6e461c8618381155229821c0c42f0866330a173c2e70b8a0e0418289fb142309c412b49fb8b520d2c1a381c7049e06d40b043818b8a16bc173803f00aa16c42d487350e5e167c2ca858d06960d1c0e781d30c86079417184510a6e0fec21180130702093c0da816487030b9c182c27104a90b9e2cd858d09d600fc02a85af0b521ccc398859506960d1c19c8b0303ea089c2e28639035e0b9c0e882e30a6e461c1c0827d049e4494344830515ce31f46658c6319a644b40cc86c3143d0c1601f89fb037e332c642830519b527ee2c685950a6e2bc21c0c34d007e01548d9858d0b8a166c27585b10b52036c06f912504aa000405783810d222aa4399872f156a2fbc58c4305885a28ea173c34b068e00fc02a83391606089c2e281af0c72184c0fa859b0b1a13ac2d885af0e661cc42ca81d5038e096413e912504ae096c5bd853307f21be4173830513f6)) (q (ReplayFast.packedGroup 6 0x1a6c2f188b10d211b1e01f85a90e661cc4363827d049e05d434487910f66207c66f842d19a6181487046c78b2a163429c877d007e1ccc4f2869b19be10b461d852322191a8e01f805506720d2c04482270c7244943be82810b9e0d348d981bf0d3200fc02a8733069a167c1a5809d0bc60e1c66745e39362016448742818e6a283c14085e30bbe2c22140c7350e662d342f08b0a82df1a8c0df4089814e00fc02a85b10b5e1cd4399872f069a073c0b780890b9e17242e98c9319f6341c10089d7072a1a5c2178ce507f2282c37c91b311e22772044c16f007e01542cf858d0502022464985cd0b8e115c556869719091b1601f83810e661cbc2ec8ccb19ee336c30a86df07d61f7442f87cf0f160e4489784c504fa1aea044c03f050205bc02a87350e661cbc392859f0b1a1b1422b80890bb6171c2fd83a119aa0eb421985ff071a2a2454289d115de1f3c18582b10506217c3d888170f7e2df442d86c68113029c399872f01121762362c5c50b9a1b1467d428182de00fc2cf859b0502324c2e685c707b6292a140c16f007e080414083a18b8a447a140c3a105020a6c2ec428182de0a021d5c19b02e50e86053816f0e661cbc1408c510bb10a062e68d0282df05bc05384e1003a16bc0e9803f00aa16c41a682e323660eac05385b1073e0e844c1849682df05bc01f80550e5e167c2c6828110c6171422b8c8d155a2c0a506c381141714c41fe4281814e16bc01f816f039e074c02a85b10e6a1ccc2cf85950b1a0d0417188630bb617142fd8457075a0a041278a0d0a720fe40248a0b143f033424980bc9417029c2d8859b2356125a140c58d0b3e00fc02a8457014e16bc2d885a90e661cc439788470502262c1c0843307fa124c389868701ca2a94545867119a5262e46b8a5e8503211c262858d0b3e00fc02a8457014e16bc2d885a90e661cc43978b8919a20e3c3e787d510be201c3ee878f141605d40b883fd050209fc24986871a0a235c213898b0d3603943388a8a93171cd43998731153a2a8c11b8a7491af1ccc3978a890d362a12431c16f0d26176467986c5a24a275a0b7c16f0b9216342cf803f00aa171422b85af03a61cbc1a6834b05c646cc3628c8d155a262c3898057013a2472362c34d007e01542d781d305c646cc05387330e6a05bc2fd83ad0b9216342cf85c508ae176c0e785b10b521cc41a082011712334443184c5071e1f3c42f87dd14160fe41fe86f90092124c3438d050d8a093c06680bc8d8b07dc0ff82010e6a1ccc39888d70d8a287c02d805d084e23344648a758e0e460a50fc7310e5e287c5618671157d287e0b5869b1425282e1c08ce116a226fe30283ea90c700fc02a80a70b1a167c22b85b10b5e166c2ca849b092e14e48d583f882df05bc2e78693007e218c6468c85137e1c4c1ca877c90c70d3401f80550b5e074c17191b3014e05bc2e781cf0b62080467b8863003a13841d5c007074a125c1b783aa90c700fc10085cf00aa16c43998395074229d43be80070d322764548879e82df05bc644484b905e212a0b7c16f19e50e8e417886282df0d3401f80550b5e074c17191b3014e1cd439786930bb2190c0e785b10e66167c2c6834b0746131424d8a57224a1df40b78699013a1a4453c4983800e02b406c46a38d46279246bc79f02d6266c02b88fc8f3f260c02b88d6874700fc02a86930bb216c42d487330e620e8c892879f04fa093c06a8689000e27644f8869114f21b0c6698bbd033626aa4ecc34d0b3e0d2c020809a8f3f1df401f80550e660d342cf834b13ca05ac34d898300ae027446b43a3a24a06fa053c3a3014e175c2e4835e8747282c4ec803f014e175c2e7879f10da015419c834b044e174c2e485b10b5e167c2ca8a1f074633ec4eb839d0d2e10bc67283f9000e47341b584228d2f1cd439989d1150a177c54143a39416276401f80a70bae173c3cf886d0746131402a83390696089c399872f108e09f489787910f66207c5308a8f01062a9430b8696951f1cd439986990c362a72530c7330e5e2a2434c8a84943f1ccc3978c8519261c4c4eec083154a177c4ee4a0b93b200fc05385d70b9e1e7c43683a3098a015419c834b044e174c2e48425072a275c6428cfb193e211c301827d2199276601f80a70bae173c3cf886d00aa0ce41a582270b9216c42cf859b19ee275c1ce800700220f723cfc0a70bae0d2c2e48347036a1e7a4dfc7330e5e2d5c1008c8519261c4c0418b550bbe284a3cfc79f137e16bc01f8055014e175c19c834b0b9e089c0e985d30b9216542c682e30a6e461c505820113b210bc66d8ce50e2644b45114a0b990a324c6418c7f0a3a1c4c511479f814e1e7c1ce80a70b9e0e8c2e98cef0b5e00fc02a85d706720d2c11381d3098a17242d885a90e661cc41a682e314c246cc626800701be148456489d3849e1a224dfc5af007e015405385d706720d2c2e78227039e17242d88347072a0e843cf81af02a2001a3cfc5af007e015405385d706720d2c2e7822703a60e8c26285d30b9216a439987310f3e26fc10089d719f6211c13e824f02ea1a243c88cf90f6617fc40f8b7c937f321464988678e261df23cfc5af007e015405385d706720d2c2e7822703a60e8c2e985c90e66341c6778cf70efa1a641718a61189a148488643a3814e175c1a585c9068e06d401f80a70bae) (q (ReplayFast.packedGroup 6 0xd2c1a3803f0b9606040bf800704aa05540db403f81120d2c1a3803f0b9206d201fc0ab014e00fc02a85b10b5e167c2c68457009204cc1c08a0b13c6096413e869e826700fc05580490b1a167c02a84570696029c04485b10b5e0d1c0998a0b0d8a176c0da4133807e02ac024886d0b1a167c02a84570e620ce41a58227150e1cbc544834105ca0e62024c0ab0b1a167c01f805508ae0ce41a582270b6216bc1a68341039e074c17191b302a207fc1c083f90df2012409982ad0b8e0e842198cd482671ccc01f805506720d2c11382ed155a02240c881710f221ecc40f85af0b6216342cf845707020ff405385a90e6a1cc439786930bb2176c2f4813300b223dc47a88f10d3223bc36e849316fa2862099c73305da1cd4398872f0e4a22dc4cb8991132a26244a0846b047215ac47884f902661934384880c85db264c02c88f283ff054401f805501560ce41a582270b1a167c22b808903221cd4398872f15122a1c54181ff055a171c1d08c930c2a1b6c89942ad86960bb404441ff82a200fc02a80ab06720d2c11386930d2e176c2ec4151869a00fc02a85af01560ce41a5822703a60b8c8d981cf0b1a167c22b80890b6216a439a87330e621cbc1a3834102a20e04556805b00ba2d5c1fc81ff03ee2e2466886f90092109c466889f1192233c46582ef055a0e840d79117029e341433988b8855b1a4c34d85d91176176c1279183055a22e20a8c03f01560d2c044834702a20e542e381b4872b324c1008d0682a30d3401f80550b5e02ac19c834b044e074c17191b3039e16342cf8457014e16c4399872f0b2a0d040a8853907f21be40248395049e0e743638699143e26d2363c9bd00ae24721cec9bb00ae246a0a8c0ab0b5e00fc02a83390696089c0e780a7011216c41a3849b072a0354003815103590e5601f80550b5e02ac19c834b044e073c0448347236e0952055d121011302ac363834b01120ce401f80550ba208942eb858d0b3e115c2ea85cb0e5e0e544eb8cf715ce2c0c67d4395815617442e58089007e0e5464f81fd19ed0e5605580a70d8e175c2c6859f007e01542e884570baa02242d885af069a0d0419c877d05020e0402e879f16ae282c59c8d0723660b9455989ef0bc22672055c0ab072a1724679439581560224053803f00aa16c42d7859f0b1a0e5422b839d14161b162c6859f007e015422b872f06960ce410f886d07022a243988a870e6a2a0c36285c70d2e1ec2362c6c519091ec66728ce319611a5e2c6859f007e015422b8733150a1c944c58a610d2e29fc12780cd14b21b3449a439d807e02241ca886d0b1a167c02a845706960ce410f87310e5e0d04172825904fa0e7434fc03f10da2ab40ba878b10be1e5c3cf834106720b9434f8b3905aa10cc61d479f993210cc655469f90da0d2c19c8055043e1cd4398872f14e229b453986dd0c36071465546978e621cbc1ceca89150e0e663708a66872b02ac2e28cf2830709f437240ab8bb60d2c19c8089007e015410f80a70b62167c2cd80ab0b9e21b41cc40ab814e0d2c19c8089007e015410f85b10b5e167c2c681830156115c4368a0d0d2d02ae1ca85db06960ce4044803f00aa087c2e68cb1192607e405543958d26176c1a58339011200fc02a821f014e16c42d7859f0b360e54557886d0bb20e664eb839d0732001c24b836f07b90e561a58339011200fc02a821f171a1a7c2e7839510da275a34fc0a70b62060c5c0853109321a7c06980d5020a1a8e05980068d3f029c2ed87b70efa14c44f2869b030a16c40538531093212d434841858e661cc459386df1639060e2ed834b0672022401f8055043e0d342cf834123660b943db809d13ae1ccc50b81830bba17843cf4183942e1df439987310d4629e2044c0890bae16342cf803f00aa174422b85d50b961b1c0c18cfb19aa341c2198280830702242eb858d0b3e00fc02a85d108ae172c0c28ccb19ee2b9c2ff87130f6207d40c18629033e20c48b9869e8f6300fc02a85af069a074c17191b300360a5c87741858112029c36385d70b1a167c01f80550ba2115c2d885af069a0a041c08a0b23661ec40c181850fbd213644680d68f630d3401f80550b5e16c405380890bae16342cf85d108ae0a041c08a0b23660fe439a81cf13ae1be402d805d119222fc2f088b28d8f175c2e587b68113022464445e38bbe280a044c03f00aa0ce41a58089044e17342f18d028d4727f42ef86e11405178e01f805506720d2c04482270b8a178c679469f8e661cbc88c83908bc7029c01f805506720d2c04482270b9e171431c81f50b6216bc2f182e31416096412b827d02ea1edc3c882810f66207c34f81bf01a603544e4469f8efa1a6434f86a3198618142d346a38e661cc41c38add0dc22c9a2f1c0a70b5e00fc02a83390696022411385cf0b8a18e40fa85b10b521ccc398834d2366449414086a3098a1b1c0e8825904ae09f406a8175000e1e3c4ec88070faa1ec41fe89f109261a4434385e3071e1b0c66947b18b62029c2ca858d0a7244f2363c6a3098a00fc02a8339069602241138639014e16bc89282810b9e0d348d981f50b6216a439987310d8e0ff424986870f6209f40ba878f0f22201c3d987d5109a22c466986630d861aa2458c38f10c70ef45db47b18e6616a42cf803f00aa0d341a5809d0efa173c2e285b113ca) (ReplayFast.packedGroup 6 0x470467d404982d207241af81530376022405384c5092601243be85831a0e198c17785a7102e217c3e7838f077a2eea024c5ad0b3e166c1e9804906e20542053c16903920d7c0a985ad0e6a125c053877d037e17e438985e9070e186c8ab89fe8bd312742d680890b3e16341408457002a001c1bc85e9198117e63be80890e66341c34c85f9070e2a4450045f9893a16b4044859f0b1a0a0422b8015000e0de465f85e987660d768f1838c837706ec0e485ad0b5605a4044918707f6126424d842507fe012424e8373098a0d7c1c887cd10ba1f041b28cbb1982219c65f4153839216b42d581690112166c2c6834b067213ac0a982e306b9054e2cd858d09d606ec0e485ad0b5605a4044859f0b2a14dc8c383fb084a115c1ff804915f6054c570801506be001c3be83770e2632dc660914f06db47841b0415387222bc43eb915f0b5605a41a5834716d206fc0b881af03ea054c0e741bb999e1ccc397803f165a02240e485ad0b5605a41a583390bd206ec12b80ab06da074c4e5822686db167c044858d089e07242d681690b2a14e40bd849915aa029c1b685f8837707242d685950b1a14cc1cc81ba8bd3167c044858d089e07242d681690b2a0b8c29c81bb0932126c05384c50bd22b542fc842b19ca1c4c1af877c8bf316542c685390e6633845a8835f0d6a28742ef91268bd305a41c887cf0faa217c40387dd0f1e30341408191015615160b9827d04a906ee04481690b2a163429c912d03762b54173842b19ca1c4c1af8a2285cf02248a441bb8b361634275859f0112113c398872f05ce2d2c5a48ae10fee275436e81ba884f0d2c19c8b5883771cd4399872f16962d1c5a285df0c3a44ca0bdc1bb0e7205ea0e4c1c9074300fc399872f16590db63be861b142d05ee398872f02f507261b6860f199e17f40e482e304b209f404483a11a06167c2c6844f02d21c4c67980830e661cbc1a5834719be10ac5aa86c30bbe3404509873b035d0e8667b8d070cc6169c40b885f0f162a440b9436d86da0d5c1b443818246001c617810483930db41ab803f0b2a16342da860f0a72126c24c81c904b2095c06a9140839300fc1b683570b6a07240e5858d0b2a183c29c849b0112333c2cf844f072a0e841c0896f084e03548f843818b2a163429c859f089e31546158ce5070208042918a80884f1c4c0cf85950b1a14e42cf844f0a8a235c2538cde874305a41af801500fa031c681871312de44a45684395811233f21b6c5950b1a0db42d9860f0a660e541ccc2e304b2331c12b43958b2a16341b6860f0a66166c275839515522baa1cac36d0c1e0224896859f0b1a113c2ca85330b3613ac0e58aa905ce2a345ab8cfc86db05a42cf859b06d20d441e98355011216542c6834b067214cc8b685950b1a0d54299872f06da334466a8713225a22221b6c5950b1a0d54299859f089e166c275912d10fa220c1c3888686d300fc2da435d83a62ae411342ef8bfe33f20a3c36b07a902260a3911b01110bb61d982ad893e0d8a0a3c72f007e1cd4306863d0c7e085c47f858d028e167c228835502b507fe1d9835c828f00fc39787350c1a18fc10b88ff028e02242cf863d0b1a11441aa82e303fe14c412c849b01a6042a0ffcc850b3e166c2c6834b068e13ac4ed81b51581051e01f872f0e6a183431f82170b3e18f42c6845106aa23fc0a3815b82de16d20a3c59f0e5e00fc39a860d0c7a163431f821708a2022417181d103ea109447f81d506aa00fc2da825904ae09f412d80ab02b607fc6658c63033205d48b3814683ff095c0ad825b04b209f41aa8a3b02ea2bbc262878b10be1e0457483ad03aa1fdc1de8a170bc2051c5cb4181807e1ccc39786b90d6e09f42628a3a82ff201c3ad4089807e167c39787350c1a18f42c6863f042e11441aa85b511fe02240b7c5bb0b7204ce01f87350e66167c2cd834b068e06b41ea85f8811300fc47f8c890b3e1cbc01f87350c1a18f42c6863f042e11441aa85b5026602240b7868504e2170a0b7cccf007e1cbc39a860d0c7e07d412a827d02ea1e3c40387d50c7a022421286910719022604484b5026700fc39787350c1a18fc10b859f0c7a1634228835511fe07d404485b50266125c262816f02fe09c413a85c282ff00fc39787350c1a18fc31e81f5084a095413e8a3b199d05be00881518b3e166c1ed837c8267167c2c6845106aa10941ff8a5709361264262849d06e604cc63e8c8518f20e441d987cd21e20d72099c49d098a04cc12a827d02ea28ec3c78cb5100e1f241b24133893a096c138869102660e2c6658c63196a06644f441338f9a1f5442e88070f821e3c1ae8c5f02e102ae1a5834702ae06ba053c59f0b360db41e94089807e1ccc3978b2d0b3e1cbc01f87350c1a18f42c6863f042e11441aa88ff06960d1c04480a7035a16ec2da40a7807e1cd4399859f0b3617e42f985b907a9022601f88ff0e5e1cd4306863d084a18fc10b859f0b1a11441aa85950a6e0fec0448cf118aa148467d8c930b3e166c1a58347036a0f6c5e0819b0d6902262cd858d09d6029c8c2827d0b1a165429b81f5007e0d2c1a3817515f61e3c3c888070f661f5440f80890b6a06d433187330e6201242d3877d0dba1bc434c8b78814f167c2cd834b068e06d41ed8afb02de1df2044c391233101262cf859b06d20f4a01fc0890b62))))) (q (q (q (ReplayFast.packedGroup 6 0x23c60c18baa84a7096c165825291cb0d9424483e891af07e40e048cf877a0e3a466c3c11a85232e361867c91930eb41c748bb824625f245cc425107122c623c809c911309e40b348878596070a441c48d07d500f6040803c90fb096c346486b876a0e3a433c7110c8d208e41183a690cb06740a44861898a10948da485f81423be242ec0a11d75215610d818a9093063c0c681f5032207043ca8148908b07d4324864090870a5c0c7483d859627d2417c0a11da120ae13e8304904710941f3482187ce0eb41ff837e903f0444084481d86a61cda40bc1c30596205a40cc2cb04b6095a40bc25704b6053240ac42d07212046088800901811d963848584846f08dc3b2446988d22aaa403c7292329200e01f9196845f1cb411746cd8e561b32365c543138d1b2639586ca8c9f1cac3644091826e0242047c137011d04d6396864e81c704d4071464b8e5a192a3d9c81110051dee408877a8ea31ecc3a84755900e1d523a7c8070e9d1fb641e87ec8fd320f43f447a1907a1e82400c85510011fee42a87fa8f5b21543d640a390d6028a409c82f1089203642f88228e9b217c3a6480b90ba210a3ddc85d1041169e40e85a68b0b20342c2476390161612197c7bb065d028e3b180a28fef1cd401f872f0c791f9e38987e38bfe18a2098c3512251047e098811e824304c409047df8ae6295a2abc7310aad1f563988aa08863003421840878026021a3e7c2f314851f2609b891e8f831cb48ed47bf86a21f9a3dec01d237d023601f808c821f0d4408747b7807e2b1a3dac50723551ec6005917a8f3f0d445e341a3801e068a3c8cb57169d027e09f809e813b04fc04e437f86a20dfa04dc13f0135046e09d811a87f30d541fc46598e6a196232bc7350cad0df61a8837c87070d441c1449786ae125a24ac35709291e2e30483e886f70d441bd43a986a60ea21d2c35307490e9e1a983a689330d5c24c43f586aa0fd21fec35507f90fde1aa83f687f70d541fd46d98e661b62391c72f0e451b5e39986d68dab1ccc36a412d827204b2390c72f0e411c7e397871e8e3b1cbc38e470f8e621c3a386c7310e191c2e398870a8c9b012464c45f98ba223fa2c1c32f0b0a204c3de449b8f6a0cba22cc32f0f7e1ef222bc12300ed114e2e7844d084f00648da4399833205ca1b8c6050c0e3fd21b7c605099a147487c42298b4e42f44154223840207f47c840a788b2162c229408984460cd411440498092029c04484e311c90b9e24e836282f7180466f416f8fba0faa0adc869007e1cd43998a370be502260ad80a70112183c2c14089809200fc05383570b6a16e42ca859f02f61634044816f08ae0fe4211815b037f0024504417b814e160c0ad416f8c9a056e667816f0c1e056a0b7c03f0e66012439a815b0b5617cc04485950b1a0d2c19c816f044e05ec29c82e304ae2af40e6417b82b605bc053803f0e66012439a85ab0be606442f883ad0b3e02242c6844f06ae1cbc24d8399098a05ec13e89ab1926323463f8c3317f62ab4595417b82b60d2c01f873300921cd42d585f3068e095413881ac82df029c01f873300921cd42d585f306ae16542c6834b068e05bc29c82e304ae00540038155035905be01f873300921cd42d585f1014e0d5c2cf859b09320054003836f07a9056e0538357009200fc0ad4153871a051e86c8780814f333c1d081bf0b3616342758595014e183c299859f0112113c2d985ab07320b9c0a983710f2210ac3c540a7874206fc0a3808906720d2c113858d0b3e115c2ca817b06aa0ff405381d2828f00fc2fc842706aa166c2c684eb009200fc39a87330b2a051c1aa82e31571051e29b83fb002a001c0a3816f0be1051e2cf859b028d109e01f85f902f70b9c2ca858d0a66167c044844f0b3613ac398872f06e2054c2ff8791085605ec171912d1696275421385a68f2333942668cd88f17167c044858d089e012401f8a9322a9109e40b885f0f161e44213817b225a2d5c2158175142a33923c8c8191092218440e88070fc617fc16582e3225a1c0438990ad19c90b9e2ca858d0a66166c275808915c22bac17182e68eb71dfc0a446f9902a169a024c049199d1bc617181d280930e84024469f86ae126a2f4c601222905462899114809317a4024860f02a20d5c01f834b068e1a7c2da46e9803624f2362c7330e5e020c5aa85dd161d01260248c888d6b1c0443287e28bd301240a885e90b3e02242c6844f0b061ccc397859f0b3632146498c7f0e2610ac0418b550d8617746478b0f0ebe0f4a2f4c1510bd200fc1ab860f0b6a01240448c8d06960d1c34fc01b052e001c0c6825502ba06da34bd1e1071d193601f85f9852e07222f4c15101120124646858393ea0d5c2ca858d05c614e424c801b052e450412a4395a1ee0faa1b8c5950b1a14cc2cd84eb13b631fc2158b10869b006c06f4151872a06fc0a841c9841e005c0c741bf8b361634275803f069a006c14b818f01be083c8d981bb85c609620a9c5950b1a14cc3978b1115d610ac1718ce5225a1c4c5b341518b361634275804906960d1c6428c9313b61c4c0a88a1b0d8606bc39d8c8e82a31ccc398872f0b2a16345b78b710dc21b7c5768b63014f0b8c29b4049999e1ccc397803f165a07242d58049059601b4374825903a6169c13e81f5218e205a024c1530376144c044804919ee) (ReplayFast.packedGroup 6 0x129a447c0490c0a00fc2cf858d0cf233f43af845500320ea4262886316be2e9435284e91a051a9638986a490c7199c331881399d62524681475f807e30ec54e467980920d4c01f85e18c1a16d2233c6050e6a1cbc1f3878b084a1ce48b88642877f177466f8aa3077e100e681894910c6333a1dfc5db075a177466f85e1139600c4551888f04661ccc398872f170a1814233859f0b2a198c38a87131036192c409883f077e2cd420c80870ebe127433c8d00877f1fac5c387250d9619e4680875f197a0efc201880e93971ccc398859f0b2a107c5f28b35080a2f0465e488f8e661cc4447872f170a176c1a5834114a6272c59a8aa316a6340c3898cfd193207cc5f28b67080a32f25a9c03f06960d044a480490b6a07c464c861095471ccc39885950b1a33ac299851d16f1272e398873314a61cbc5c2859f0b2a16341a5834707fe107c64c8cfd0c3a186c55189cb16a6329c22a81e5041e06ba64cc7330e620d2c1a08c9903de329c0a78ab70cbe1a246804bc187860dfa55bc60515be432439f914b17822ada64cc34b068e07942fc81ae956f1cd439781c1156e0faa649c80b0df10f0e1a583470785021e1a88086991f13048ce4a658cbe2992514c19902e117861d687330e621fcc2f085dd145130ee61d83a699071f441c64c7f8cba169a63ec425147531e62ca858d092614ca63ac49f180d272e30489ca98e306640a48b01a2ce05c2510d15f104d27ce13e89ed84b609524e5c9cb07cd1d064f687410e72288a4f6c7350e661cc44f687390dbe2bf458085df13e527b6398880918da177c51086e113d931b6399873116f21b8457a4c6b8c0a20e262fc03f06960ce41128221002e063262cc03f0e6a1cbc1a583390442087c224863c98ab0ecc59246a386aa14c408286a3093131462ff85a6989b180c0e04c45807e1cd439784410c7931068b9838c93cf279c0e2479b87461e6a532c03f0e661cbc3318a651a1130f600b915098770d2c19c8019003e089a1b4c35306d130ce1008170985f12745564c2b8cc2127c2484bc783f605c25abd0d3229607145ab83ea8f0705243c28bc70f05305e39a873121b530360918074980f2d841b14c0397b21aaa5fdd1130f392a7654e87350e661cbc85a4a9f8c362a7a5f7c65f0d861c4c5edc6a717b3212c40d4bc7a216434c1f58bc18e72070a043c34b068e021c0db4bbd87da14ca533ca6714db1cd43978a730c3629b25ddc07508a9185630a85a69763007c0d64ba98c1220e25cdd1d302912e5e5af880d0bcd2e468b183e6971b32b432f8b24967310bc2158c0693fb07f40fd8bfa93c707ec85f454799ee32ac01f87350316151c4f189ff167227f25c4c6db0dbe445257fc6e121a92a765ab87350e661cbc54e861b154929ee8a586db21911b8e37186ed01c929165ab87350e5e291430e8a4894ef1cd43978aff16ae29dc30d8a7a8eb7076c3ad4b83802e0d7a1b6c3b306d92e068f0838c96fb1cfc0e2436d86da0e322a3cbbb19ee066c64644f9807e01ac0c584f9172e31640cd8c6c89f313e45d88199173513e60cb819d190910262a387250dbe146404184630812203c27c84f506c52dee15d86d685f7046c17d80be96e30bd408d4b6f8a9a14e25b4c1d307f201cc5a74b6780260dfa5b1c2410cad2d6600f818e96a30224112801f047a06325a7c32102592d361d685f49693095c12a82cb04fa44125a3c07d168b01dc5a1c23f013d2d062668390967f0a5c0c34b3d899a267259dc5ad000d2cb621583e696570eb41d44b19893a2aaa58bc4c5162b127424b4b13884a0e42588c357000d2c2e17c823b069d2c262e783a6960f2f6c5ec834e96073114620834e95f71b0c2f3467b8d8619ea578c477234d2bb6123865695d743242d3914b22e62082574d1f11c052b262e58ac895cf035c28284ea95cb38b41da8d2295c307540e14add885a0f9a56ac3b51a8d2b46266838e959711c41d34ac9834a062a563c27304a92b0e00580069397272c3f24ac18e7e20ca55fc5c9074d2af61f58ab98a261a7c559c4c5133910f621e89c8955f0aec36a4aad89c2125a555c5130931208621688209543435c3c14a95852e2122410c82107192a4e1d884c9071d2a460fc899722dd2a3e86485a72296470c1f48a858a262a12546c4b50f3d2a2e262838e950b126424e83649507138434f4a81884a1ef253fc4b10931208e1d6882294f30e4453ac4c5143d298616286d494b317142da4a57895a1262525c4b5092d290e2598496946f0fac50fc5130d3d239686485a72296470c4724a1d89120d9250dc093009528562e58a149433169c50bc42d04c528560d4828d0319283e0508eb2941b028475a4a0988e2195a441d0c92296220a501d173071d27c60d3818a93df041409d81170b4527962db85b493bb02846a049db82fe1e724ecc01b0315275e0508efc93ab007c4b749d1847e08824e5c73f038127261e283a6938f17241e483a69377065c0a449b592b626724d8c1fd038125be2e4896e933b10ac1c8438988560e224cbc2cb21fd23c686490d311e207124cac51307d5264e1d6849d0f3d26462128866931707e40ba498980220dfa3f6c7ed0b0925be1e483a89283256c1c7493d8a061b5249ac5c5123f0d442dc85b4923b43cc1f3491b833644ca487d0c903f2434c0e048ff832e44ca479c3b3071d)) (q (ReplayFast.packedGroup 6 0x19ae33586730efd19c639a87330e6220ec4e58b330ce22cc24e5c61d144919c6339867113d124e663787330e6219145f28149080a1e145208a3f238619c41b247b785020d2c1a387b70b7e06da3bfc77f02951ede6798cfd1a0228ac1408939015617040bd8191197a272c01f87330e5e2e5c3618d030d6e13142d3917307121edc6674a2b8cbe340249cc28106960d1c0db417b82f633f2429c8530ec50a060558cfd02f6167c2c6834b0672337c1408049089e129c653839b19c6317c11086850546340a342c7e70cc608a21cdcca7007e07d40fe873d12723072140ccfd0f6e340c14080ab19be1cbc2cd85950b1a1c4c072839b14561a142998a2319e616e42db84c31a0219c45ae46858f6e340c0558cdf14564704165817b0cc61be487887350e66125c24e825904ae09f43428d0117de12d46798cbd0bf60eb41b14a2b8a26147434f8cea873733f43db80ab19be28ac28e839a9457340c055817b0cc6206c4258713098a1aac505c27d13a71b948e0439b89c233aa140c28118de33f41cd85b919e6282c38989d294171ccc3978a2b033a2eda1cdccfd0b3e166c1cd85b719e61edc681871307ba1df2503ca8107d527fe00f818c8d4b198c5ec86a487370a0465e8cfd0e6a1ccc2e18d010bf60eb440980ab19be05ec2d686f921e20d8c1b0849d093e10146758be5092e00241cd4281815617042df85bb197a340414089ff093a127c5568cea93ff33f42e085bf0b7602ac1408d01102605ec4ff86f90b82440c65e49ff8b8216ec5298cf293b7470c1b149d38f6e340a140ccf319be167c2cd858d089e0f4c2538280939f1cd439987311666281c2ef8b3490130444029480386960d1c5d847378b5a47c2055c0ab0b56202462286a38092329a058c0090b5a1cda055c0b10b5602ac6228cfc8157333c05885ab0e6a1cbc01f8803037202ac2d58c590ece2aa42d581b918b21d9c35180b1007e1cd43978cfd1a0618f43328425072243643038b5e908f16ec6794809816233f2401c63f19f91a8e0558cea85df039439a8731153e2a1a0cfc111018102c60558ceb0c2616ac2ca858d0cce0bbc0588c4b0a6e14843518ca70092461c3db84251a061c4c8e08b5f059620a40e981f50c5102c630982ef015633ac33385ad007e0e846818713016213144e9801d236a001c2218c1d033e09f414b8c890de744d4897419f8e661cbc1a5834104b209540cf82e302ba1a7400481ef0c8a2952058c3a11a061c4c30982ef015633ac33385ad0b3e166c2ca858d06961bcc5af84eb174a0074355800723e209f4008809f04b2095421182e30162022a379cd030c260d2c19c8b5f174a1aac13e8259159a0b8c1128c1d194e07f442346a38c0606e4076872f0b2a16341a083390cce148416a853705ca2be4404861d21a91a460cb89aa89f307144ed806482af1bcc53340ab89f216ac19c85ad0156282c1a0803f0f7a0124172859f0b2a055c12c8015052e0fe40038c590846010c03c44f98b560ce42d680ab14160d0401f87bd00920b942ca81330236095c0ab8015002212d444680ba826710441fc40ab826613e40554379999e32f41da8bb6826716b424b84f9000e0de40998547896e125a099c5ad0d3e13e40038531092e163419c8983001e02b409685c301ba110c14b813289f316ac39a859f003a005400d804918b2200a055cb270d46138402485ab007e1cd4397859f06820ce453b85b70d0a16fc24c853105ca096414b80d318b202ac31f880312fa1cd42cf88030b360f4c024872f09f21a442a389ff140a18744e746a389c201241a0833904ae095417280d30d4529de13880490b5616b42cf859506820ce42e18133052e0964172853123e2108c1fd41578b5616b401f834b06820ce43fb8a0b0f7a2bf411282e504ae096414b8b2702ae04cc1a583390b561fdc112859f0b360f4c0558a7682af16ac3fb859f0b3616ec0ab83d314ef1a4453b8546964f16b43fe4afd8b560ce41a085ad14160b9412c82570b3e16541a5800101aa0fe404e849706e6108c05a827103de012a409c65d0cc2204a567c42d17212a8e1ff8b90944b197c864910921a61ce40e2488fa1c6337c0438d01111e166c2cf85db144a0f4c8718d0119be01246538087007e1ccc398872f098a1adc68186c316520efc5934a25a1c6337c0438d01111e131452589d387422aa2447c65f0092329c3048941199d21b6399873123751fce00b88428ebf007c1d4423583ca08d2362c86d18411776100913288072df441943699a021b0c681408786d21cd43988cdf0bba021c5ba851d0e7233ac57e84030e621ccc39a8b7f01061b0c34d8d0113a62b3a043c7310e661cd41b485dd16fe0eb43f98083010e340c36186991a022dac63c8686810f16542c68533075a176c01f87330e5e252466786b7076631e40438cbc8bbb337c1b480830b2a163436f83bf194e012433c8cfd0e26340c4a48ceb0a6620241719146877f1b6c36f86e10c0a1cd43978b8915be4324212873f16ae07145128cfc86d30eb42ed834b068e0efc1b486630cbe1b6c6818d010efa1cec3b381ae86d3337c1d685dd077e223c653875f07fe0da467e8ab70d8a294e65e89cb87822eda362cb6706fe003432243698c0a167c2c686130c220da4253844f17121b123afc6050b4e442c56f873f1072119c2128cfd0ebe) (q (ReplayFast.packedGroup 6 0x21c024896710c601c439a803f0e6617c44a48cfd026a329c6818cbd170e0eb42f981910bb6181439890c90b4e1be455b90d32296470c89181d508ce0d8c2008159093a07244348c6f03ae07640a5825b0d16340433b867504ba03945bf8717230507261a5834700e243a40d6413580e219e2043c04906a601c401f8135194e021c2f08cfc810f01240c289491a06218c09a8ca719e601c40438cdf0c0a023401f87330e5e167c1a5871305021dac5f28d010d862fbc13e809f176e2d7c490880d0102179c60e819b03923222140c04906a60234003800b05010da60cd8170835f004c0b14185830a00241e1418599be18140c28ceb0cce337c2cf8595083e01240468071007e44240d78159093a1efa0c2ccdf0a3a33aa09accdf06d2147437187390c0a02340c290c921a6070c253800d0269129e0dc864500260f0a0c2c3690dc6337c30287350e62167c2ca8419030a056441d86df1666432441c90d32296186c2338cfc830b0da466f851d011a06140058134830b0d2c1a381b703090f0e0248353011a001a0c2ccf306d2144c038808700920d4c04687350e62001c8e68281030a1b7c2f18b2286d3337c3028049007e16542c683690a66252468186632192452c50343bf8cc6340a1b4ccdf0c0a1cc42cf859506d210641df83e9107629ec59743bf86d2337c3028049077e32f44318ceb19be01240468071007e43242d3914b227e0fac21291b5098a30ac8718d00877f33cc0468cdf06d20564038808716221cd4399834b068e47340058b1d163606dc2ef869486d30da48bf83be86d30da40388cf3010e337c30287330e621cbc1a58347144620ec58f8367221206d43438a64877f33cc66f860500920234038803f07fe0da4511886319d60f0c1c190c90b4e12748a5913f07d62184248436999e6012466f834b068e218c1df82cb0e8231b40db81b50e761d9c1b443bf8c0a43241df917d0dfd06be89d8491098a46d4212911482f7198c56f404980e2223c0248cf282b70b540e2404982b601240b4834b00e2223c01f87350e6617b20adc08d00e200fc39a87330b3e166c2f883d501170d4488740498c3a01c439a803f0e66129c2f8859f0b1a05ec228844f009202341a58341191221a40ad821b035e07bc0988c0d0b3e165420f8cdf0e6216341a0833905ca14e408d808b17ba293230ec4a7011a32242fcc04900e221a4339815a894f05ec038888f190a167c2c6844f08a2023401f821b108505ee30e8c8900e21cd401f87330be20eb42f9804919be1cbc434815b02f6190c3fb81f5043605dc2fe84a70c9a2ffc21685f8894f167c1a5809d00920d040f78cdf094e19140068ccf183a2b3c1ff804e894f01241a0834b03de337c25387310e5e29245f58a46894f337c046803f1092318c2168bf682f7337c2538cfd00e21cd401f87330be20eb4434815b0cd605ec0248341069607bc0468ccf071a1f4486986710ce704c43224671948a0702335ccdf02f60124038864d195610ac2fcc86d17190236046801d0d45115613e89aa811b007400a86710bf2075466f8609037201c401f87350e660d2c19c821f011a19ac0e0879721b242dc30e85f30be206441d6845516720e34667461d80e21872338c1b906820d2c2fc81ef00e2007c434861d911e33ca2fcc01b0c3a01c400e888f0bf119ae0dc89fd0d891876038800121cd17e6038803f0e6a1ccc1a585ed868e33cc0d685f288ab05c4646435f8cc6169a0d7c59f0b36472c09883d481572bdc078897680e302ac66f81af000201c440e804885030d2c1a391cd036e1df2038c071035f1cdc0d74135962233aa038c5ab0e6a1cbc01f81350c7e18f4055859f0b1a47140388450835f0a040d781590b7a34040ac85b90c0a197c6378cf306be329c3228ab702690d7e2d587350e5e00fc09a863f03ea17e46448199226506be0d7865f06bd06be0d78cf30b6e34020d7c2810156167c2ca841f026a11542ed8341069607cc3988347139e29040d785f90c89115630280ab0b3e165420f883b0db61152140c847050202ac2cf8595083e17040ac89cf10761b6c1afc72f0b5600fc39a81350c7a109463542818b820564055813505020d7c2fc83710cbe115639785ab007e1cd409a88b90c790d7e2dd835e850316fc6804159997a10145f24135826a0a042f6845510f6056459d4455826a0d1c140834b0bda06da204c29701ad04d6055813519bd0de68858784826b1edc2dd85b7015605ec140819106960d046378d01026a07540f781490092448c40986f8826b0a043db85bb0b6e34042cf80ab02f606442d5803f0b1a04d40248803074e204c22a81cf03ea083c8998c88826b0a043db85bb081233f42db85b901561cc42cf858d026a18742278379161918760728cbd1a0202ac398859b0b2a16343898d031292130c6758533093e14745ad4409807e10942538803074d04d6055817b19fa329c14081910f6e16ec2cf85950b7210642db8d01197a24e43358c6f0ce200c42ed85ad026a1cf40fe8c1d002e47c209ac0ab02f633f4653861d08022e1c14081910f06075c09a883f0ec21fac3bf867302961e148e1910b08120faa3bfc7330e5e0d2c19c8aa516aa089402a806f0f92248230ec61d0c362faa335c281032202ac0bd87b70b7216ec63785b71a0216b439a87330cd62c841bc880323e1) (ReplayFast.packedGroup 6 0x2f440008345027e04e419f8349066e04f45e58a071716003c3d2819711aa26044f08a21144605b2510c13b027a1e3c3c491c322460d8c0a5849d04b602f24f0c001027e04e45104937827e04f44f08937004223e2511c27d01ad28860fa805700ea2f0a503c3450692003c0d649fd87820ecc5d349fb857206324f7c2bd056a06324e7c3c10d860d8c44785e6939709c4448497b84aa0bc412c496b86860cec15a81f102bd259e219912a92cb18045964683847211ac341494d88ca150c3b14177856e08f40bb81b49293197460149219242096449cc317025a247626e891c92430c74069812d123b15dc34f48dd8a0e13fc1d448b98aa614da0f4c1e903d606122abc2fd0aad223e8e1882490f7110c1fc431fa36a0c7c321465b8cb62b2c8d3486d8bae007c2cf91b50a020f7242ac0170ba22152434c60b08920fe214ec01b053a063a431c5cb031921860c6831b056a00fa423c5c102c9210e0318759190520ee1ee83a8905b1544387481388e6027a0aac00102aa062a401c4751792108a3fbc70f0d1d1fce0ef81e30b9606942dd81c715920624000831302ca0ad40c2423583ca08d22f0c4710bc2073c0ef91a6846b073c0e8834104691fae0f284228f9315d438f47b786460c640e946458c1e0c6c32242418c7a191c12091a68efb183c1fc9187074e46d4140c57105011d9e20283608afb15f45a742358016079411a87670efa059a3d7c1f5039d1df6178877c8f2318340e74783880a24741b2477f8c1e19c40e783150efb08f40c2476b87820d823b3c1e5001608d415e81668b3f007c2cf4761810200b232cc47b0cb11d0600b85d10436063a39ec55503911cee27480dc8e7306942e5816300020632210c01f23691076210859308391cd635c86bf0a061b62399c3b506c11cc616180d68e5f175c5ac47258b46179a386c5730af21a7a34ac20f002e18342e8869512f51b8e0e982f3039d1b6e30685d10c8d0a0628082808d8b10bc1f546b7909620b2351c60f0d3b175c00f81d30d2b062c0e78679862619de15b866a8ce7074c33581ce8b37183410885d10b360c5c0e7801b031e062c146866a8b3718342cd46718c1e0742335c24305e60612326c1a50b9617da322c31303a5102609c813d081118b609c813b05c6040a30dc13f0272186a30ec00f027604f48c6461b841e01d22fcc011017517b609d813d0175178e2ad870c8bc311c431982410cb1177e1d985e5071a168e8b988248b3f175c1d3459b8422074a2cac4ff0b1b15e40e444a7800243643a690b7071e00bc0b984c501c209f406e4467848a2b6a22ed0b721b20e3c34e81728803140c36b43ef8b8a27921e3c4e3092d0c7e2bd831f0d661c7a1e1c3c3006a00e446e43c3929a00dc45443bf849a027a1d0c19b0bce28840b9439b8a02143c06e43818c5a195a1a7c1190697002405c43478a221b621a0c1cf062a074219cc54f0aaa1262177c053009a0b46122809c835306a4147818c807f00fc58542cd807e27ba140c03f14a108de01f8a26844b00fc1e341d7807e46920e4c03f0b45061601f834e830327ec1c641578c0e43520a7c513084a0ff2072c787029502ae1ff809b884a0fe2038c77b0f5d01b605589c4809303cc4b2403f80920d54038803f00da021630785b480db01241aa8071007e01b4041c60b0b6901b667e8ca7007e01b40fa873d03fa1fcc60e406d813633f46538607170e01b4397872506960ce404182cb05a20b3412c827d052e08846448a9d030a07243708a8908ba08dc89b4083813633f4653860700da07143cb90b701061d9c681871313ce144c038804906aa00fc2da834b0672006c14b8259031e02141c08224810701c40248355007e16d467e87350e660d2c19c82211912055c54e808507422a5c6818c1d0e2630cc04181910bbe17cc679409b884a329c303806d0302026c072873d217d039639d8d0119fa329c30387330e5e21a43b38cf31a061c4c3618a5517de1a1413e839b029e095204dc1810e763404024807106aa00fc2da83f307de109467e8ca70c0e07540eb809b01ca21a43b38cf31a062fbc342827d03ea07f41cd818f17063072072ccfd194e181c036873d01ca08a6114862881cb181c0368afe81372f94024807106aa00fc2da83ef084a33f439987310e5e167c1a580e50e26340c35b86b90ece131413e8b0519121cf451d8a7d199e00dc221809b11e90606024807106aa00fc2da83f319fa1cc41a5834103de0a0407287131a061d9c582873d153228d439c8180850301240388355007e16d41a0834b03de0fcc14082ef03022c1439e82cb0dc22a6a0c0c049084a33f4653860700da43041778c890e7a45bc3428c1d1a06110c0c08cce85df01242128cfd194e181c1a583470ece340c34281fd0736307422180170bf206da140cca70c0e01b417790c105010bbe39787390dc2293a140c1c3194d0766550814c83af01241aa859f0696002c02783f7000e01ac04e41c98f220bba0c2cc17010501b6024807106aa00fc2da860f0c160efc3b38b050e661cbc35c806d0cbe1cc44318d01191233f439e8ccf0d1206041278a6c826b25ac1b1408d88860ff2043c131083101260248cdf0b3e1654302808712ce106409a8863011a20ec3898d03129233ac0acc51d2211023666f8049010e259c0ac8353011a47c209ac18519be)))) (q (q (ReplayFast.packedGroup 6 0x3a3c74c8541098a0e1c51b454195be457c2d391730dbe09540fa827d0b5616a41c889911291075e2d581d71a6621cc1da819706c61e4c3e181d5216e073c0fa8170886b0ed48f241d78b56169c8e891c310b60ffc1b184c507f20ed421c85ab07f60fe40048d2f05de125c25581d687c3053c75483e11d1e182473280a1129a38c21f0c4cd1036169c8e887f522e612445498ad1072215041d783e10aca10d46058c090fd9053e2d58ea9099a25ac1ff83650f861f1c86c87f50722053c248496b87f60fe42898425229a12424b1c197137605c43d7c1d50f5d16562ca83fc90b716ac8b991c310b52586284849692bf15340e4454595be457c2a2495d95be09f48af817292a7002440e494f816239fa4a6c2e304ad251e274893b803a0ea2498c14b0cea179a497c48706c524a60fa8a28924f0ecc60349038c0a3a3a465c3b5032e04d2463c413039122be14083fc90e7181c732485b872202ac1b2485983c2081c0e7485783f62d22352c5ff0d491a16396868490a7181c4f3484f826e253218fc5cf063d19de2df86768d3b1a74397467b8cba19ea420c60f16d120fe32e88ca901f18145f5446989f611a2047c239011d202615b896a8d471a8c39744fd88d613f207dc5c701f506ce2de8011191d06c60d98343036120061e88a548ff3002440446958d2a1d021c0c23b070106a62e381a88e7316ec39c459b8272166a326c5bb0c991b6e10886da8fab183c1fd46ab86321aaa3e4c50915591eae00e87f88843175c210475f864a2a0223fc5d70ebd0d1e1638346877f11fc1df47a386321f223b6c60f03a51d9600d8a148e57157c3ea408586aa0212375c45d0bcd1b7e87582548d930f041b1453d85ae084a203c543080d023e235808f129e13f224dc663093514ee29e85870a751ace14d82548d5f3a04750842b1d191ab623783f88d5715d4390468588d61d943e04683827604f424e80bc8c9f04e409e800101b1192e30189e28c770e341d689888c6317fc342462f89c61a7a2b4c44914a5152e560862889fb08e4325449b8e261aaa22fc66714710cae2598498809304e409d810700923122194c5a10b2e0d541a88418859f0cfc1a4861d03dd08b68e1812f906a0d9207dc5b70d9e17c2036c49b0f560a0a024c58f02720cdc09e806d0e3e012435786ad01b503de3b18801099d01260368597067e1c3c09c813b045a012407d80f70dd6251a024c58f066e1c7c3498721027e04ec2b482cf00920cac07988a708d6117c4b0862f12b9012619484fd0566165c19f870f00921ca428d8517027e04bc09d85a106921e8c40785db10b2469c32787070b06152c07988a7047225822a5c13f027222f411c89a4859f0ca42c783370e42184c38f86930a960b3a2b4c1390276269c0798962809304e409d80488a9704fc09d832b01e60c34453895308d618c44b0432b827e04e445e846b08be2694317899e865304e409d813d124e03cc49742cf86520cac28d8517027204bc09d85a1069213f43d1880f0bb620fc8d3864b134a03cc4b0422d8b1e0cdc03687210c26165c19f870f027e16841a4813d045a469c2b482cf120624ec57a8af3056613f422cc23908d6152c169c76d01c50b3e09f8139025e0b3c169885301e2270c4e288c708b227022b4c13f025e04ec09e895f12ee25d4457892912e60b3c16984598e520acc11c846b08b2152e420864a845b163c19b806d0e3e1a4c3908597067e1c3c09c813b0bb61b7c16782d30a9608b44ba80f1138508b64298693027e04bc09d872b056613f4364884f10ae216c3d5870908b221cc3d1868301e215b42b488af12da25c4141822d0c761acc4a846838c2604fc09c88c70d0608b44e08631131d21ce309813f027221cc07888c70d06117c4e0862f136d21ce309813f027622bc341845f12e618bc4b6454b85aa165c19f870f027204ec2a5887312ee1c1467f8ca30c1a22022a5c0f10a962712429c139027604f449880f112511e8e39582b309fa214c36446df8c2604fc09c812f027604f44d1890315ee257c49d8af50e52152c15984fd0d92215c42c87090d062bcc3178ae30ada117c407406d827204ec3d18597067e1c3c03686df0272268c09d80ef12bd01b609c813b0dea1b8403646df827204ec36f8049809226a2580c23b03e52bfe16c825695fb0b5c12b4af983b6052241dcaa110752b6e1d9894095a718343204acf8aa6046a55bc60f07f12ab616086810db112f6122809e897312e425e81c89553183410b81d2954b473c1408b0895430ea423791b483b316940ec4a9f87f611b41fe4a9d901a1e0254dc2e314212a6617186709503160438f4a7d8c06169a53dc5310d3d084e1098205030929de12b82b504b129b620883f68f7316242c591b50f720e9233bc31302ce19dc5694a678856267487b8b648b2b11b419c869f0b2a1262532c36107c60e3252ac4a90f3d294e30583fc923f171c48f4a518b920f242dc85f4949f17fc8994a4d84fa036a524c0d701b600742754a47802a01da522c5a10b2e247c2114a35946a3312520c13f027228fe00c844300ed28d62988c389457065c58089ba944f065c3ec4a25868a0cfc1a48337160e14c45e24a2198720ed45c94a07876a05b23fcc139027a1fe20b6c00902d91d0e071875d0e8527860ea814c804300845c5416d82da0004204416d8022) (q (ReplayFast.packedGroup 6 0x6644d54729834a218a393cf410c1e3daa32bc4770cad1bf639387290df9318e2fb86578496195a4edc3b313b61eba62fc60b231121862e5886098b31b3c3434c4b8c0e3faa3d7c7850f1e1eba622d15f0f5d30ee2ff8f6c8df71c4c37d451f8a3e0faa617c57b0e392d3638988528e4706445a64325864a1c8a5f7c5ff17dd30863248626834722240d18184970b2e147fa4c1d880a37ca60cc5ff1f99305e30385ff2001304e3028f66981b181c3028ff2981718142ff907e981307f40e24b1b84b62c6c3464c0396f61a325c4c66717112ffe3c781728da715ec39043cd879a1b4c2f848af874e22bc8da47038e061bfa5fbc11b017921f6360887c97df206c425849a9113078c444487183fa13e23a4c5930b1611d429b83f68d3b0844306869c82431c64090874910e12fae367868c915f290422188af10f52f960fa82cb0ed92f7628983f697b307d48994117822e0bba5e8c1e502cd1ece3d987a89793148c1f44bc18cc641da5dbc8c7039214a41fb4861959206940b2886102c50c7e226821b063e1d025d8c68f0d0e0b0420045eb8c1617aa5d2c3ad07492e463318f0c971b198c7bd4b898cc640125c3c5a909d21af25c2c60320fd2e0e3008ade97033a7c2db8ea696ff41742db906496fb1e14411d1c32216208c1b04b798c0210bc88a4b758c0218248074b6b8c02169a3d7c1990f5d2d9e5208b6696d3110c520877c96cf21ec221859f115e10821cac42d072a2052594d0270b823daa560cac10b762ca25b0c7e90b092c3658685bd0b7242725aecf6b0b7e42025abcf410b7e40425aacb5716a92d6e7e285b71f9d2d6680385b720212d5e2dd85bf21392d567c285b71ef92d4e83c85bb1ed51fee3fd84a496632cc48434b49a0f216dc8404b3b9bd217047004b398b7a380259ad02f0b7a4242488c42512212cce78785b71e312cc62db9090965f066457c4b2196421be217fc2ff03a12cb62df8de89657091c8d34b299582170481b4b279c8a17047394b23836a057a590d0f116d92bd61da8af481370ffc04d838c963f0e340558b6c963b07f421990dc96371b042f34b0da07e16dc81b4b0b833216ac3c2878f0f5f05243d78a28960b01fc0314af784b6052a57acb810e652bce1d98d5a95c717fc7c14931833a24c2560cf510b723df2556c3b507191f661e0819d0fb12a960cc819d1ad52a7e2ff908e950308fc0c24a558bfe418a51bd0630c063faa50ac07500fe00aa4f3ce4b0cc2390a4f1c57316dd27162628420829f0eb4212859e816302c40a7408f811e17924e1c199032e34c24e0c111017526de2d582dd04b20c6c0e942f985ae0be40e848b187fa0fe42b8854f0a6d128e02588b100a50c2e17c81ee829f053c251830a93530b0436c49a78c0226d209ac3c1026926965b086c8934718143038e5e826b067409a4991827604fc02549178c9217ea2b5c74f0f09128e1ac85c30eca006c2d4826d052e102412c818f031a0c540d38184894306440a5430b829e245c4c88e831d4e39542b58e470946128424e84990a26125c262825b0b56240c37c881b15be169c89183a322be45cc885814d02960e3c0ea8193032a0d6c1d7830b1d1e1e2c732430b8722240c0e881cf059607d418581748ad7391c24e84990a4a125c2b885ab0ad617fc60d8ea50f8e13540e4456b84b6395437c91230296065c699430b8e021bfc393856b06161c1c60c8582933f0c6c12c4917922e26460a78e4704b63a0c72a88cb1a65263e3018ade92ef0c8c35c48c7881a231a4bac31312e925c62d4897092eb0c54397497189a2237424b47318a4644222c6c3fd153e1632146c01b051a1cc40c6494f827a04ec05c409d847e0272328c65108ea17ea341c70d08a111fe1d6847e829f24540a745eb88820ff455283f88a8317ac35e41d7853209520cfc0a11c55053e0eb814f0d06067c617854110b717fc3028e908a83127442d85410b4e45cc24b84c5133a0e3c1da8d2c90b712747488e85092e169c24c84c522e6442c289838f06b60fa20cfc683093a25c40cf849d093e394c42d894e92e3392c24f8e428d07245c6178975093a1a0c24b496b83f628a2341c49d0d06169c8b985ab0932149429584d5039210341fc84c5084a0e4474149179d32127c753414f92e217fc0a7896b122d25c60eb8ea4922f075c4b88ea5122e075c0a789711d4a3a0c2d391731d1e10ac4ce8151898a054434f4971829e075c4ba89710b5647441ff83f9086e0fec295852506b216a42e18c1b09ae07224b8c97112eb17fc752497385aa42ca4b8c5a723860d8c74183b51a65220e1da8362829f075c0a78e9901623a9448b85a722e63a0c747842b1106267248bc6011d1d053e058814e89af00741e684d70751053e48b8e990d66053a4b6c54d0aaa0fea0cfc19f1d35150624e8e87093e150473f41d783ae02c4741496b89c216a42d391c306c6007459549498c120faa48bce7f0b5a0284717887384aa1fb608891f10012304a2b2c4d50956125a0ebce470d66075c2b287ec90b73a2c49180e11a5e0ed40cb802f0e9a1d2c3e18b5f0f9a29923f6ce99093a125c2d680090dbd1f1e21c840d07f11e4e26a84968dbf245c05f4565893a127c0cfc0090142067c71a45418012125c05f80cd04a90f861b191e115a1075e7538e550c260f840eb8ea91206169c8e1910b06c6) (ReplayFast.packedGroup 6 0x7e404088ee947b18243d581390276168409e84c5072a31ec8b781f90f2e1e7485b8175221609f43c580d707fe00d400082ef17a925a62ce85a1070a25a2503c2cf132125a61ea8a06921304fc09c88d500b226021e1c13f02760f0c4b48909006628f22fcc13b027a12d42fc4c7d885a205487b83e486eb0dd424c4c158e9e00b25fdc19718592f4e0cb817097732ee45c74bbf971e0ef460a4bb988662ee24a2c3c90f3d24fe5df84e3175914d62c781390276165c02481030a6918de2c7813f02721684228863700e918ae2e686b90c5617c244fc139027a2fea01bc13f027200d404088c0806b04fc09c8945006a00dc01c88b500ba236201bc13f027204ec451805d113d00d609c813b006e016401a893e928b2f4c01a894497a704fc09d88df007222aa5c5c345067e0d2419b8b8b17aa0ed45e94b4d8cc62d32633c1fd0c612e5621781fd18cd242e5ca890b196506260d285cb0311070630481c097f70a6c06b4baf877a1b0c1d04b95921632e41de8ba094bf07e46544a4da172262a4c3c1f518f9255e09c813d21b242dc1c88175098a29324a2c1390276255c02b894491cf297c4738059130d291e1a2833f06920cdc0fe8201231d26c630189b0944f2fec0e04a21986227a60508c809297028463447eb88660e42023c2cf06b216842cb87eb067e0d2402381f2906b2604077894a845b04fc09c8a46808f33245d783ed059e0d541ac85a10b2e1fac1ff8047000e00741aa8007002a333411688350c5a2e4a41ac5a106b216741ea81d5106a289c3168a20906b04e409d8c6117e630b41da8103038e235a116c5a106b216741ea822d13d239cc41a49e998c22fcc1da873311ae1f0c0fa81c7220120d609d813d032e20d44f4422d81da075409d813d172a38d412d814d045a1e1271ac51304ae1acc16581c7177e38d48e08bb8999b0d540038ccd06aa001c0ea801b18f61ccc3e5878718ae0534739c25b129d38d6307858f027216841a4876d198a1e8c66c8cc699930d642d0859708312ebe1678baf008e33245da4ccd80362e62664c3ff06aa001c8c3801d084a2bd46664baf859e0d642d085970fd60cfc1a481f291af04fc09c88d693fb112411049ad83f205c2485c9fd175e0ed466448d7935a235c475805d117d235e09f813912151e563ca88d69c633cf4717c0a11d6112fe25d84bf03911cee00e873a9c3b090c0da4d0986320b92683c26504a934162c983da9a0716e42fb4cf9801e16ec67c4d0184b2006c19a831523422cfa67fc3b323c933f620290f499f7142c06d4cf9912219ac0b34cf78aea1a7a200c6d708022582679c4330c512bf60c6823d031d1c2e385882d06da1c3a540c2f705c926a6282850b092d140e28189a88f4f0c7406e47a1802a037233bc72122ee1c7a30cc5df1dea148482345df8a3a148c77b44f5847e190a257c5d113b1118e18d8a80820f09cc33b40b5849e1a7c24c80b501a6041a1b6c4af09310aa60648006845f06641d9836d0bbe0e341ae84630f9a1f5c86c854322461eec8af814b0bce05cc0b882e9055213d433a82610f4e1ea43848747045e129430c823389162d7a0eec2330f421c240ee81fb045d0be62d582f915f90a2e145826704a9086610c829c99e31d3c8e1802f06c60384677c49d017d046e05c80bf0ab2046a33cc25504ae059433c816699d7065c8b54c8d842a3232673cce70a42148c8114ce79dd214747734ce599ca3ae428e8eb699cb148c2908f6699c7183c16e820d03a52d8e00d80d6908f004c42346338c663b342918fb68c67148428e8eca8b1b25b42c6447188e218cc5b14ce18c1e073a66fc54f0a71336e14d86be99b30f1c271829b17ae1aca66ac5cd15a5331e663853a99970a1c00d8ccb04a9055610181548bd700742f54cd38fba334641487e685ff0bfc0814ccf9d861c4c75f4ccb85120afc06b4cc78a6e153c55b4cc58c8e190c2e291a69987040c18e8258834309ac12b415583420552564c2d704a1157e2af811a82ab077c56485af0b56055259fc01b167d073617181cc99830b7438f4ac983be080c0e746778cee095a1c0c1a50b7605940b0800107022b2265fc1a50b961ce41c0818880d70134239806b05dd16562d7859507f5163627f858c996b32d48ce4cbd880a0fa265dc111009932de0888104996b0e0c14084988e7b46741bf84ff0e792b2e1d98a6487970f2c56585f0996310441bf4cad9fbe08047c74cab83f207f47e14c59a16e0eaa3a4c1fb22c2263a348c3b50d211a162378748826f04dc3424b7596ea2e121e6c5c90799000e2dd8002865b181c19649478b6e316218fc017063d2226007888882b7181c0ad44d78b92135a3e3c60b0f8d1a562e989468c371a5400b861a8813006c2044ca786aa43f2651c1110205042e0328513059604740854c9f86aa001a64cc0091c39323e1a990fc8bc3178431f4c8d840e061232dc24b0cb532261e0819d0ec10fd61ff83f4990b06645cd4c838b5616a410b8449039e2b4c55b824715e1058e22091ce82ab05840aa816290c316ec4304c799ede18247a240038006001443048af888600644574c2186aa20da213c443084d2da600c8b688e47308439143bf877e01e2391d0d9216e0e34391817098e30ecc58fc7af22e6470c58f4c6f83aa31c2250c25b094131b62e8908298d707ec87548638766))) (q (ReplayFast.packedGroup 6 0x40c38f82cb238232a430585cf0882191a01ac13900420d2419b8409043e04fc09d833f006a0b2c081803901422fb430e81f903da30b45e2808103b6236201cc345027e04e409d833f06920cdc6078b07160607e404088a301e222da01ac139027a000406b889f068a04fc09d833f06920cdc01a8c0f160e07e404088a3116e23a43d188f701de028c2b783110eea047a01ac27d0a2604e409d81450072028412782750c3a00440818bc5186e30b46278035185505162d28665149a30a201cc513068a0cfc1a483370c3a00e43d28bc3032e04be0fc8607226501c630390de807304ec09e861d017a127424887f1216e00d44c58bf2806b1fbc89181db137500ce1a48337043e144c09f813902760cfc6408c9117f231cc5e58b9901020284618861d020607b462b82cb03b6236445a91c100ba322c22088de8043102401b85130b3a163c09c813d004209f406d8a4909d21acc12d8259140e0b2c01a8c8118e62f2c01987d30fea17b430e849d18ae12440ed81d8806731ec12d8349066e087c503803300e22c4c01c40718fd6322a01ac409006e04f42ce858f0272008413e8a4901b613a4359825b06920cdc10f8a07006609641658035173a2e9c0388391084a00e45dc40718fa2434c303916e806b102401b813d0b3a163c09c802104fa292406d84e90d66096c1a48337043e281c019813f067e16840388c9717aa07e4040812f11d60f541ed85c702ba247c47683f303e200d2097c13f06920cdc10f813d112e281c1a283ad059e009c1f281b511a101c62048037027a16742c78139004209f452480db09d21acc12d8349066e087c503803300e20e441c7842508660eb416783bd00720f9467a407184fa04f42ce858f0272292401b8349066e102410f80db09d2281c349813f0fae457c5f0808100e20eb416783bd07ca32740fc8171004e225a038c7d10eb21f343a5813f02760204015802d055e05ac02f8063114615b418480ef023e01c4141403397f22ff45e18b8f180a00cc1c787cd224618745f981db01cf065c0a24033971e0eb45df83b507ca3002010c349066e102410f8037027a04bc14d873b04b20b2c503802117f22ff45c78c050066109401c9107183d00e62d083490c1617341fc8641148a469a019c3910fae457c0b9861d073900861a48337043e281c2ce833f0b4200841ea83db0b8e247c0ae860b07e607c401c8033148e2f9a010c349066e087c50383450c6e0b3c1f281b500420dfc1f883ed0b9a00e45238a5f191500e609f813911cd008631b859d068a04ec19f8349027a16f40f886d901760dcc07382b112a224cc4e68a5d145e00e401040e7827e04ec09e88db11f6229444c88fd11a600e41758549004e13ec15980e6856304e409d813d00ae250c4bf8985125a266c158846887e30d542da83f106fd0f962e385b902ba0dfa167ca0706aa0b3c48583f307c918de09f813911f2296c02b899887cb16742cb8881098617b2167c33f0692235c4858b8b0b8e05740f8803282bb0fc4522412f940e0d2419f812f0c3a07b2097c13d0b3a163c09c8a4906920cdc204821f006e0d5409f813b025e2fe45e5815d07da001c06a8b99010222b44708039122505761aa8409027e04e400380d51732057404088c5123104be09e859d0b1e04e4524803706aa04bc0034033827e04e409d803511820b3c518803312a90b3e02b805b136504be1a483370812087c01b813f027204ec00e80d5025e2ff45e78b9d02ba020446288ad11c2246401c83ed122504be0978c1a82bb04fc09d895911de00cc519412f827e04e409d81f912b226344778a3300b200cc51d8bd4810f028462940378b1e165c01b853280a31874634403799ba1eac16784090a260d1409f8139067e16841a48337027a00dc64b918f010e1a0c10f8bfd085a01441f28c7d0fba131486c90b701b60e3413e8173173a0094013889a80a304fc09d83ff006a01445e74087866e0d1419f84090692463c3d58c97027204f445540378f560b3c09f813b0b42165c01b8015025e05745ea808700a105760978037002a18243d583570812144c09f813906920cdc4be8077000e07d411084250c6e18e41f591650b6a1f94165873f04ae07040ae81db18c104be0978139027a00dc455c01501ae09f406c84c50d8f005409f813912fa261c03b412f806e00543d582cf081231ec0978bcb026226445cc896918ed04be20487ab006e00541ab851306920cdc0978221045a07d430484250c6e18e41f59165000e16d43f282cb0e7e095c0e0815d03b6315a097c139002a04fc03a40378c121eac09c82cf0812144c09f813b0b420d2419b8683043e00dc09786c718f630c42168395098a193c4c88b991796020445580ef11851b1e30487ab0a2604fc09d81f90d8e255c3c583ff006a01445ea49578fba1f9485b87338e7e2a42363c513085a0fac4ab87dc825f1eac1678513180a17e4600812f178610143c587db21e21ccc5c7412f827e04ec09e805107fe1e2c3ed90f1001204ba01bc2cf06920cdc204821f006e306a1cec19717e500de2c783370272336438f85a10f561a0c30484090a2616741a2813f0276165c09e8103059628f432780db009609f46598cb9085a45940fc86c719222e645e58699006e0e7420d8a430da932e663d8a4d949a45ba659c609027e0e5463d8bd5174e) (q (ReplayFast.packedGroup 6 0x1e0a051c0110171021e2e081ae810b10ac5b240718a3a0fa2028c4b704ea1a3a024c78715ed011e202878a80730b2c8e0403584221e42013c2cb03b1009602f80ef007500860108bb4804708043184021881200843168023186200d40138024806b1024010862d004630c401a83450692187401c4027806a10243d585f918f60ed463b4023828a00d402387ab004a008c09c801d0f560d4c01a83ad08120084316858f068a04fc2d08597069206b40da85c90b760e9c29b8049010a16d40e5860d1775009601a80210c5a163c09f81390276165c09e8025004e224c44a80f30a6e2272023c035004218b42c7813f027204ec2cb813d00a201c4012802711262254079889d0a6e011c30e8c60808f00d41da804680e30d24204834500e218740d64071804600d2028c035032e0d242048345028200e60d68023827204ec09e803900462494077892a807304fc09c813b014500d620480210c5a0d1409f813902760d2409e803900a218740d68035001202ec026832923e2007461c8c7b18c21ed40cb8834806b0d24204834500a218740d68039027e04e409d803500e2021c5ea8c7b18c202040cb80a3914203bc459408780e20d1419f8349066e1eac04380a1160d021e01a8051010204e409e801d01ae09f43d580710c3a102405189e9032e021a051c7ab1295021e8e3817280e3014401a861d00721024010862d027204f46188c39178a30b400e8081032e035c016827d0e9e2ffa01ac039004218b401a8c3900e22fb201ac34908120d14028861d035a00e42ce858f027204ec2d0813d006a005444f80d900e231ec63084eb032e17e41ea883480e300541a98070806b00e460287ab006901c6038800680a300e45d387ab00a20082038c139027a007406c87ab06a6008409f85a10b2e08b44be8393073e05b45208535038e072c1e185b506ee106a028c62d172602845d6403980a201c409c813d007209f406b80db098a0e3c3e690f1000216742c78a490bf217b41738ba080a304f4038859d0b1e04e401c827d1492102406b80db098a0e3c3e690f12246095412d80010c3a17e42f6849d00a20d8c0ad8c7680a30d8c62e40478c3a17e462e4039807210246434039976a028c09c813d01aa131432780d9002a00e46078497093a253c12d8086807303542628bb5014600e43eb838d084a10b4219804701460084316858f0b2e17e429b8ced14a6335a023cbb50812028c06a84c500721f5c1c6842d084a04f409c80d9002a036c3278385004216742d08349066e0f5446b82270c1a10942048021068a0d2430e894f035a093c48481d1032e319462e804707f100e609e813901b6193c010862d0b1e165c8af817502e607d40cb80510d3e14e401c876c81ab2ed405183850b3a16841c789ab0fae065c8af817501aa039c07883d50bf20142078c13f0272243402b89ae81cf039c0788c0e81ab2ed40738071070a16742c784eb01e216741c2858f00e213ac1c787d722be05d40fa8bb51356039c0a2813f027204ec2d081ed01aa17e41ea88d70d06327c0b68081115203bc45f41ed83222ed41c2859d0b4224dc2fc83d482bb183449a4145804218b462440e7827204f400a8a230d8d028e0388409004218b42ce858f027204f42408a4904fa02846188b9318a613340a289aa80e300843168139027a1a4c14d80db00e22e4c050893e80e304e466c807101461f3489186b301ce096c30e8c6902b7065c0a540e782723364010807101461f34891874b113e005400086b304b618b40508bed01ce2f14040802d028b18745fd40e7804218b409f813b0f62264461681d501cd028e20480210c5a2882038c139053604f454580da806f180428f40358142303a019c609219d0086010804902720cdc09d833f020a0b92010c13f02720d2419b8409006e008400a897d13fa01da010c409006e008424087ab0a620cdc19f82e504b209f401a80710066028c5c780f18c3a17e45f986911801028e01080710066102401b84810f5614c419b833f05ca096413e80350a620cdc19f82e504b209f40518b9d0c3a17e462d86911929028e0fc898b0f1a434c0ad8c4880e300cc0108409006e14c419b833f05ca0d2410f8bf918e630c416a807109262e642f682d5027e04e409d80a3117a03bc45340a3810200245e54071827e04e453489a100ae2402019c409006e0084240813919b21eac2988337067e0b9412c827d006a095c262864f00e200cc6484035992e28d460282d5006901c62988337067e0b9412b84970aae12742c7871f0692087c0388b9d0bf2125c24e825b192a232c30e8c5a80e314c419b833f05ca096413e825704b601c45c780878c3a17e45f988cb180101c62988337067e0b940fc898b0f1a434c5038071010e04fc16a8b93010223d437088f6810f12040ad8a2480e307e45398a710dba45ba019c337067e0b942c7871f17f231cc5cc8c3105aa00cc5038bca806716741a2813f0102241c34c82750daa2412010c02119d204f409c84c501b6193c09d8033020600e6127894e806b181c65c4033827a04e426280d9003a036c14d8087099a028461c40218042002420480370042000444f859d0b1e193c2758033027204f406b827d06920cdc10f813b007200d45c78bad03f2262c0508b9302060b2c03840398a26163c09c813b066e32bc64d80a1186a) (ReplayFast.packedGroup 6 0x62a368c52f14d90a0600d82808d97044402543cd978e42e43d342c58b920f242dc85f1079a1b4428482c48b3b20d43f345958e96448c878802f01c216721e1c3c90785164637686288b0b1bd43144233871a0d7486c823285a70aac25282d30ffd15b62c48591177913ce1a883530b2a13ca288c445048113ce279858d07820ed47ae44f39aa63d3c0cd8f2481b315b406c431d863a04f2163c511058e1b5a187c54309e616143f486ca82430c3c09048d9832e06646be459591b216546b848d9832e06646da48d79e7a3d1424f8f368ab7156c387430983b215c400684150611234e009828091a3006c14b88c4919b102c09f48cb83321dca125c2590d7a1aec2e686aa835b00042b9857700f903ee36785ab0b5e03ec2fb824b0359231e33386f8918b0954461c5a104b103c621b80f09183127c8f248bf8d7a1ae418c86d28b432bf40c789ef0b4122f62dc84be869704441a54493892603fc05e48b78cbe360a41fc65d192620fa3f7c0110b8209c43f78254916b16f425f468d8b521a32459c46f08fa01da33fc5a90d7a19fc12a48ad8cba360a3b1c3b30ec623ca2bcc43b07f10f0e2dc83a9074e0f0c2dc857886eb16f4259837b06ea4672455cb17071d22a613880208a03140424b48a7a28a10442d583f8914b185c1fc43778c0a0dda451c015026111ce302842d06ed01be239806e914309d435945598ab2130a44fc27504a9020e2e28082913b09d444dc25704aa0b2c13e8a4c913309c435948978ae214e244ac313063a040a449c3b315a1222654b89111599218633386632131214e32f8667206520d65b983908ff70a1c68340738aee1fec29b853b00e6153c1fc46c58c021b123fdc577169d102613384088fe71a7c24b91b5154215cc2a688dd027d18d62e991b50d7e15fc18c86350e41157e3318c5085eb0bd407f855e81c70a9c07147b78ae611b409f41df83be1edc09e47f18a1a1b522bcc5790611000e2dd800323211fbe189816702ca0adc0da47df8412061a3dec42d07190ad612b82b504b11e0e4b789c7079215e43c144d38932125c29284d3027d1ee61a88011017e1ec61548254830326c4219818080df01bc04e47ab8cba1b0c5cb41c183b607023d3c1fb18990ad615a876d0ce2191401f47318c0a1cc23d2c29505ba09423cfc00f111205940b3824302791e2e2eb89fe82a70ef40a9886481cb0674072478380220dfc8ce846d05d51dfe07582fa87bb007449d80d901d60f723bec77d07662b523bec8cd1df11dd63b485a68ee7474c0a54769a2e6470c1c78763898a2c541b1473d83b64762384c42b18822daa055d17323860e3405583608d330ecc34c409b96be2c8486c809a8d3b2db41b086998782365230bc0010d3113f60fe90d489df2d7c899874d21b20ef434e838c856706741de814b0f0243643a6880d071e0e34017802d0bca179c27782b301c6185c27e87090ed10b9e29882e70d3d1bce2d3917314f2445204ac095009904e627081388dbb149c53f467d992619f2079c0f30d3d1a5e1d9869716d90bee17d80ba85cf16ac29882e68d8f141405d46a382e21a7602d802c8d330444035413982721a7a348c92317ed1a0e2b980010fbe0df423784510cf3125c292816c8ce71a7c173c2e7093119ae20d892119b1196614b872e8c9f095c53b803e81231dcc048462186260952090c56f00ba18840904637803a0f244e3896f09ae15e421b821f027e103c1bd432386461c7a162c5b9128a44e45288001058a24f44b7462d862606d2083c107158d08f62d685b10bea17c411e82c50279187612585ef0cb113d612684f48bf30f443cf444b87aa112c3dc4563802a47c2241c4830ac603da2f6c55508ea04fa077c47901dd17ae7af8feb03b6382226dc4db0d3d16967298cab1f291686178831502790566333815886ef199c1bb459d8002052c1b1825b19dd0e5e1cb846f07b5166e21581fb22c9165e332895b15a116567e3819d1e61163e09180d68b1b35545798d528adb1e9c09645499eea14f60508ebc8a6b076c6f9451f8246040a27dcdd903b63b7a275c7fb0ec512fe00884b5067d12e60dd894d05c61bc413381d1063600fa146c2110b3617440e9879103160a7414681b488d3006c1ab82a309c643b41e344638ae61ee2210c5d708422a842b9813e883733642718a6f02021a7a204c2e30eda00fc54c43f383b6053217fc5c9003a1ef454184e109ae15cc1cf8aa10a4e04fa16dc2db05fd0fc62ff86f287db17fc2178cd307d50f96331871305aa07ec42943c388da0f3c1bf439f892e278c34f439d8cce2e421c9c33b057a046a1bbc51d22290cfe19f8496869345740b843458336273a010c0210cf1041e0108106867f008465a43378042118a194c02119190c26010873c85d7008425f42e780421632167c0210b290ac601085ea855f008467c40038042000a0d1c02103450a060108860846f008434e423580422eda116c0210469089601088c6843f008425c4213804214f20f4c02103d107b6010821283b3008414041cb80421fca0e4c0210ce5071e010877e836b008433541af80421df20c2c0210d4500fe010803e82db008411b41458042089209fc021039104f601081848277127c87a4139803a03ce01085a9236a15cc550849712e2257a078c40b07f103be02284bc81cf049c5a340d58b4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45cc8e180ab15be299470740f3898a058c6fc801d1a3603fc12d85bf0b6e0d642d585a901e620ec1d491b51c26143446e88030a1e109434583771c1e1f543db80bd03a2074c1808b0082c71314334803d0d6237cc68d8b2d033a16ac2d481b902c6373400c88af08a603cc70f8b751c2607ec247913282c719a401e86b11be6346c07f825b07822cb40ce81f902e21e2444d86090c06383c70f859502c5288e24e91e4857712642db82570f6e0aea510c3b3140f236c1b1439b965a19a401e839b13be384a501c4c50a8d277e0cc89b311b612263eb8762873719a401e8b2d03320ecc4d988db0fae0d8c24288f2826b0e1409a89ef1c2504d62db83590cca0e6c71140ff965a19a401e83c1026a19a4596803d127e1e0424e8a031c261d340ce85bf0b6e00bc07080a10912376435882750362095c05e80ff13bd280e596893f0f021d340ce802f01c2124a4ffcb391c4127be09c8e088f7309d43dc49e985c62aa24f1c26d15fd27362198ab5125526be216836e9187290c1958873898a144c1ca439b89d20e6c14d867f0b8502d612c80b504ad1cde14d86bc8717386c2dd8de8807b00f45bf8b550d622d6c43989ae807b007401e8737118500f64e68b8107162d245868b55080a278c5ac81db135e00f43aa89ee93c70e2c5a48b0d080a27345c089e316fe10b457a89ae939b27a44e641c183ea07024f4c9e9135d27be3ce878507162d245aa8609102f076c40b49e993d22dfc4f78b5913c7278c05082d9166527f63c2878f12c527be4f48b7f0032323c5aa8b0d07162d240cb89ef0c1216a44fdc40516fa2be24f7c009118527a65aa8873832e26cc58683b507162d243eb87cb14ca21ac1b18adf098a1274242849716610e2e4398b5905b22ccc4d780a107162cc2439c873135d278e09c8b3090e7278c5c08b5510e61e0485b86b116b6065c4d6487387162cc40508b3310e627363588b5a90e72d542d689bb032e076c0a588c304b621ca1c5c9cd0f961f5c58685ab02720e2a4f1c9cd0f961f5c58685ab0b5222bc1c5cb7f076a0d841b183ff093a0fe4212838b098a125c2438b30939b2d543588b5b1366065c4d749b3a2be1e1c41a49af9b7a16dc6d948c39c4216dc70d46b180360a5c46145a184b6245216cc5ab136e0b62200c0170b410aee24b82550d160aec35884009343003420a837c918716a446245058a0a230a4cdc01500f900fe15f803e8f471aac3d18cd51a11266615b82bd04a92646331898e931b079401a498b85720afc12a46178c2e47c24c3d13513151d861e08760930b10bc0fe916492ff0b74145813c8f8f16ac0e786e3048e2cac3e381f292fb1b0c32e8bda92e3099c4b7c28904a925a6223813e92bf0b54476495983362f1a4abc41110d1255632f909092a30b0c4fd494f882e0df24a5c333036d189e41486268caf1e1c62245f18bee195c2f8494598c617c247ec94511fa393a4a2ccad03f207f47d449438a4a04fa455c6c10bf51a26344868f0a122dea3dac19b078233c2225c3bd0336203437541798ca605e21b3c54f145a14e21a6c58106ce1ed400c844a85470a8c1a644218a9a2374210462d801e16ec1388a111396095431681668db3004454641ff876622ac0ff439b803a16fc2d4829b0d2a095427486bd0736099436c493f833a052a225c58b0895120e27684828c5716ac3154295852a3402486c90d04a903be30680ee9277180487d42d3876608ca0f1c4f705a5077e0f181de82b318140ac40e78b16039a454c00f11511bee2ff86fa8c6f16e431b47b989821ee2210c01f084124de16f8cc28347003c0d149338c062c7243cc2bd10f115b62b685ec925b14c48bf46cb80121b2a071c4f101c51f7e00b87de9257180c60447838b721e0a492c35518bd10f62e7843c9233003465841a185ae0682473c5b717d518b615b862c905b113447347b785ee20b22f6c54f0f6d160628385ec8433174410c43258b020c9242cc60d10b1244e3318bee834705540d149118d9e16dc34382fd17d515ee35e857b0d71243600a849712422f5a485c01b052e0372484c3510ff90f0e2e483c2920f183c0994341811208fc1a08226883f11e420f84190086467218dc3210636035a482ce4703b63732480c1db1cc923f647e8e768d8f13fc36348fd83f6396a47dc609144d14fe24f8cfe890714fc24148f9818a0d2a445cedb099a3b72442d135073104b62bb8317020204b243fc315007d21e6121919a90eb02846a344f386a20d4c23a83d4800b00142d8818b10fe222c442887910ea187c27948c38a9e15c409f47c98866319a35fc4332325193e501835e8c6b0a6c53784e30d56092a0ebc1d705321754461424b84aa1a7c24b824b0d7e171c3e442d985c61bc432781d0853f00741a9829b14de174c31a85b4822700745504075852e006c0918ccb0206096416f813d0fbe082412480748207044c16c8102851f0a7c147813c91df23bc47bc65f1f0923be4778f7511eb151c13a8255019a124e13a82570a8e12dc3a280bd1246124c2a98b7091df19943308f8711423e1237dc6630df523b62ff8c0903fa33443cb409b8766026a475c3bd18820d7a474c2e3056903be10b81cf01de01e2473c019161114462c5860b0a2123860a181bd2239237e171825091b71f2c3c387c3216e20d60b987ff93e6052a3f4c01f0bae) (ReplayFast.packedGroup 6 0x1e7a1e1c01d07850d262198201069128be12d91308a7f133429f488f855a223c57d48e7893a239a516c00f020d07761da81dc944f065c5af86f9216e448c512c17313e6056a428c5bb10a1281e2d488a8883b1a7c24b841d19b121f60ab887d065d1ce657d8a9d029506260c4887f0e7127fe2e588d0906b09f444f44df8b5212fa26cc4df09b213442de84b3107620d409f47f389c200743f945518b7a12cc1958a430d1e15c42a8853893ef0a5c56349ef893e20fa4e8c99d085642aa4e7c201149d2726212875e8c6b18d434f49b3885607ec4a244f9939a13e44b6c4c5023a1ba2310c62104ad25a61de83c11bf51abe357896920f610b482f4969886610bc824450d83b614322bfc57f0e39253e26a813e861f0e1c1878490928b0ef48a9836885330a642ea801b1189247600a835323e119f654b89d108ad10de24f867c883b24745b740f1878a10dc07883a70839250e6b58da903323562037c06f156d0bde17b831305c9134e269852b093111be18c872082db00440b64053801a014a0b6ca4b096a05b41be441d8b560dfa1c1c37d070611bc20e443b887625a2482c4e114952406697819b1d2d2386470820103fa3e4a470ce5103f6397a1d3c00107f216bc1d345018a0e140246ec52514ad1fde55b81450fa91b5e30583f907f610e43964495892a21ea17ec2fd0dae0cec16087f685fb1a3417e868688af005422b48cd849211e4021809e915f005403c488780320e9204ec47901391c3e254872c892b16bc21342fd85fa1c3a23ac4b509290f4e23a83d290c7384c0ed8f74838f003464f41b5856a266416b82dd036a071a422cce3027920ee2de8bb10aa20caa256c00d095a253a32ac13d065219543204835878a46741bd800108da2722401c5c9079216e44a247ff881e2332356c6ad06f51ff65a28a968fb3170425f43e18bae125c1f0869e8e67457c399465b8a620b3a2f7c5ef0cb51f1630587a786aa27923b5c6071ffd14462ba85108ebf0da4422868a8e77043401d472d8a56250a392c24106461c7c320833515e11c360508eea8d932a940a5468b8336179233ccded093e378233ac9051b8a240471d450f8b9a1d7a0f8d1ad03e2091c320450d83f642ec3d34503876602aa27fc36523aa1f1412d90d3110e095a232c4ff19f5114e43485690892153c54b899b025614da227c4cd102908a6300822888831974430442185b214da20ec5ab0e1a113c20e8679093110764b68507027d0ea62d585a90c7e2b4c2bf871e8717197c3318e28826b080c16b813c81e703cc1c58b3b026a0ea2203c5030d710f8600f842087430664180c7ff073101261d085e704fa209c024825484631eec89183c1033a24c44e741638df22b7c891915f106904be331860515bd03fe14d80fe81e704bc6ec80f30142384a079c0f3070a27ba097c1630bb6050411886690b8603cc2d6812f1b9a00643fe412f86020b646fc8163025e383c304839b07531ac46f9439b833207e489943018cbe08c2097c2d91bf208c40b182e71c2619843588df3033204ba0b1c3010d62058c6f9432f927e051e0a388ce83bb127c1f040f38d6203ca0abc19d077a1c9446740f39be638241d481dd07321e3c8b991c301e61d8c07983a903ba0e643c79173028227fc33485db0b8612d424b84c5073503ce1d481dd01e627fc7098661075207744658c850142055c6ec40f387321e243dd91230f1e470c8af819901e60ecc431814b06c617942f3872d0cea2fa470b832f090a2b7a1f1c425179907760ee83a99be6386c2dc81631c0107766f9813503b906f632f81bc83bb27fc32f827d03320f8c1d48e09098a09540ee825b22e6052c3c090b702e2101c6ec80a11496384a203c1f505b222246fc81f91b990f8e0cc8dfb04aa096c0a591230df20acc68843a9833238240ee91730737233c68d432f8f961f5c1d9838d071e2db453283630ace116c203854309da2d82180ce1b0b723802118c9ff01e638820eec7850f1e20d20b1c0f31c42058c7098661026a0e2c68d81970142376416c8df903ba096c0ab8255045f09f45cd41dd832e052c89181bd8c0e1be20abc2d91bf2096c12a825704fa0b2c470815682c727bc68d81350716065c0b1849d092e131443589b30fad058e1da81350716065c50341359a3603cc710819b078204d43c7878922e6470c3dd86c9055a179c24e8e130d86125c3b18e2309be382209ac0f306b2176c2e1882b075503fe39d8347170d03ce2d585a90cd216dc59685bf007a2f7c5f18d1b033a03fc12d86b11be603cc09a81630c0a383c4578dcd037a0da461981f503f2387c6fc84410f8e19020dec3c1033a1e3c3c4874f23861eec01786c90bce038424e86c1017a1cac3454135826a03ca0b1c3c1033a44cc56f8b5f0b4e1d443c3915f101a470c016802f13760eac2f2876b0462119415582e903ba0c1c19740f381e619a468d86b11be616dc2df81b1007a0f04596819d06b238241eb81630736054c56d8e0f083a0f8c4fb40f38cd200f43588df30b6e16fc0d88d1b07822cb40ce835901e638241eb839b02a6058c707841d13ee0f8c49385a7090e1da47094163965a19a401e8d1b0d6237cc7048153084a0e6c1e085ab07f202ac0b183ff0f1e169c6fc87d9037a0da20a9c22f02a5058e3588df3073619a401e8d1b07822cb42d58b0b0cae)) (q (ReplayFast.packedGroup 6 0x1d6c3de808e871312fc77543178766169c4939173093a125c26288cf0712352c2e88d3c825718240ed840509fd037e42c85cb0b8e17142e4812b01be3b5c7698ec91e06225c76640df90b2171c09580df1e063c6c2e385c50b9211c430283171e12293c6a543178b8a171c2e48471062e0e743028a71073a18142d784710df22d7c89190b712c6351218bc6050b92171c78084031ded04ae42c85c90b8a171c2e585a91e0604ac76b8ed31d9210ac2af917309ca12fc763412b825621642e28f030c0a171c2d483170c2a3c7c4558f210cbe1ae206ac42b01a9185678185c50c0a18543318a271a9518567818615062d22ae02887450f6e1dc230ac6050c291b9632488aa8c2b198c35c43178c0a17242e383168afb08043f3426984d225ba095c8590b9217142e385cb1e063abc7618eb51d7e10ac2af863122e607d4100899d1c56131400a839f092e1a7c03e812b16dd152e3a286e50a8d137e30086b8883b45cc8858abc8807293c6a140df89be3c0c42c85c5083a17242e385cb01be3b5c7698a791d91037e78188590b8e17142e484df1d7a037c20e84031e3e3c04786842b03663c843308a271a99100e78188590b8a172426f841d0a9615f478b84031e0515f620e8ee11dba222c33289b48a97254442c44df90b2137c06fcf0310b2171420e85c90b8e172c06f839d0c2a152c53f8a51148e3c6a2a5cf0114923bda238cec31d723ad444b8ebe81bf172c2e385c50b92037c20e84711d8e3bcc7778ee508063b62238c5c71e3611c42e2841d0b96152c2be8ed28a9717142e4854a88e3171420e85c90b8e172c76483179e02198c5138d4281bf10747578eb11d86333c75a8ebf08e207ec4e8827d098a09644bd890d01be0c5c1724615883a3b1c7798eef1dca3b64774842b03f61994266899d21ba27448b9861494ff3b4c76b8a799d9a29ce3328a7192b62cf2536c73315bd035606a849d127529a60ed864a94c70ed41d049518b923bea3dfc01121c9130678b8f07112e3bea0dbc951036d0b0636a8aaf058209520d9c5bd098206cc3df83ad1545298625a84970dca45fa3a0c2970e81285e50b835e94bf0ccc19d82e514ed27c6361819d0bcd051e0a3886490ab005c10489f08bdf10bc1bb431f803e20b418f85ef10a929760048cf08b0b181456f873f16be20a40fe892b16f210bc2c242bb84ea12dc15d49d5885a2ab24cac98f21aa1e1c4a3c2cb0296096c128485991a209ba35ac6050d6a2522388c27d12251bd621583768d7310ac2d3911522e62ae2310c3b30c120e861c6835d0fa212748a58995093109be1378ed086730d442de918884df0ce41378f030c0a199c5af86f9216e448c78783a11d79156e2de84c104ea1dc43108a810d1d101e53a8814821f043c26089110ab6251a1e4c00d191d09be19c826f0b720d442da8ebd0bfa199c4ea40fb879203ea137c6f504de0ce478186b90c0a14743338a6f080e0b2c3888ad88d73228437a426f84de3bb234ac3d905c909be19c826f0de913a628e854084df3c0c274860504de1474333829f1e32150477d426f8b6e1b3c3598a6f14b609bc13482dd065204f40bc82430f2113a678184e90cce3c6430286b314de0a6c12d82f11a121ae4360843689d31b3c3598a6f053613a22a0c5a7238644fc1569115070e30aa274c26f1a121ae217cc85905f226dc09e429f853613a434a8541053d05ae0b5814a8a973bec78b854b1dbd296e537829b117d295e25b83c694a33b74784854b1ded1c8e32f8f0a8cff122c1b140ff81fe13a414d867f053d107630086091dc10ce619c8f06880f1acc14d840719b50ce637a825f89c6107212ec8290e45043e260810e80db197c56f878716be42dc1b4893f01ba26ec183806c8457241419c406d84be0974115806c93271994266864f13261242527c665144d0dee5138d448673004425a917f092e135426e85390b260ce41ed837c86eb12cc1ba8a4306f615c466f455d8c0a289a162ca510aba0b14530489788560dba41dc4b314860cac41d8896845f08bc013493b8932125c372c513098a24ea26cc4d91485100e0fd8471085609f43f386e50805291630284cd06be44fc5224545a262096c2a24a4989020e7477d8a478c0a206c3fa851d099a29162cb849106b605624eaca271a911bd64ea8f1a8a9718140fd842b0452152c37786f70c52298c4a4454b885607ec302859b038a1bb42a5422983f6181486a91150dea08a24eaced113aa3c0c30286631d7a09f406e8d48945f10148e849d59e06198c3028ebd15be1e1c12a825b02b635224bbc25b19e111c60fd84708afb0d7c8b9842b09cb2ab469e447182ea10ac8ad878c87971014547428f8332058a013c25504b2096c013421f945e095206ec1972239035e06b857d01b906a61de8596834f1b3c2dc85d5003e275423883cb035213940d3828f043e2442397c01f0f0511c600f89c70fd211c4528428f8baa0a3c09e89770e5d290656f86f9180e1e1c3dd849d1636052a4e2c7e90f1607d413e8631122610944e24a3d86be28ee8b98a35899a21aa3f7c1910fd21e2c0fa827d154d1c861658a6e8c571fbc508457b832e2b7c88e878704fa27b449f40fb8b8e0d44367888101f6340c19982b70af61ae4315872094670f2434a40ff89d203fc14f45a3899a0ef446785a315f528c6138879f8f4a) (q (ReplayFast.packedGroup 6 0x2d245a28b32969318142708497093a2a0c289801d16712d1625b854709a22cea59ec60d09712cee15d889f04ea300a504c7f30b9e1814270849715061534289801d0cd644548648425184e0e94280813f078a282259cc403222920ee599883b163528267278a091f1d2cce32f86631fa52cc63318f349637198c7d54839833a0f04520414f880a1be48788839029e0d82523c1f50c6129162028b1a8fdf1be488a90f1084a0e941d68363148a393a23fd111184e1b0c33187130d4a1fbc262847f15f529165bc8fa8943f17243f946b78d6e07f42628a1f07d928267d588ed1f5125fe0058106868710141a149438cca2912476c607172919563328a4687bb183432a411382260f723fbc14112850dd62de8374886f198421b47238fee0dfa356c2d712fd0e4e1618392852b25e414a41a78cce1c8a07dc1a701f5083620586ac826b083409a434d8a0e0d32231c57108c501ae000806a863f175c18f429f8b920a7a12fc41b04bd110634984409007183c33943438c0a2f22028c2bb00a103c620580f08083183402042c58b920b144018a0906861b5235bc42f0d6e060c4764b198bae234235bc60909361adc5ca452783fa0fb21b6c52706d912f63308f8c8083173c1a990fd089a20b410b801915a601e40e7847b008212f2117c1db045e2caa459c35716311ff645987fc965b1e3c412875e8cff1f0c33f8b5e9657432437c90d32246205a58ec6090c023f7a58dc8230b4d238e330848c8167439405988e295ab09f444449fb8c1227ea3fec1230ff912365af911521b212341c84965a16e448c4b1463b8856265c4b2917307fe18ea4b2cad512c92c662b18e1e962b0e841da8d7e883b1824215841d132d2c366bc8b0b8ed228960cb8a24961331fc8b98aac82d709f412c82550596096c0b590d4825704ac58c8609197a1f6c3f291230e7e205a227c44f0cca256a052c0a5063500de215803682af1b0c0ab43a1885618041d04769876a1da2583c6c314012c0e30481c495ff173c3f94af3a2161b121a4cc3306921e3c262910b0d3e144c3624ad5a216265a545ca8b15a92bc6219820104b928a60fc8199113628a412d91688bd307e42f44ad58c122a424a1c169032e250a55ec0a1205d156605c8559017d0f462dc83d112312ae676d82b11dc12ad600a890881df00540774aaf8866098c3d14aa7803a24222f4c5e919d52a96399898e81df1124077886895470ed405547a38f3a1e3c3d14aa183f61d240c18aba95231e3c3ce8a9086830d542b14045808a0d0254ec3550f7d265e3ce878f03f6265c8594a258f0a1e3c5124a8f81020ef40164a8184b633aa53fc3b5015627f24e8c197155a0ed435143418682073a4b7c66120311e8e3018a908deb002464f4145801a104409983fb0b7205141bf46b983f6180c89946338f46190a1e6c1970799185630181fb11fd17a612d889a8bbf19ac7f845d383320ef419789f3135514660ea837b842e1e4207bc37b01ee1bd478143b7885617a21bdcf030c2608c406f885906f6185434983b70bbe176441e91c0876f3c0c30080f710b20dec30a80df149e0edc11885d70c66470430a86650df2448c16585d704ae34f412d893e876f3ad42eb8eae86f703dc781823101be21641bd83b70d26174c54086670c021be48918b5f216e16bc35c89631a850ede1ce83b71502180437c912316be42dc2d785191dc6258c6a6451996be42dc0fd83691a990ede1db839d0c021304165851d2381145616584c18332257412c43b984020fb21dbc39d0c0225ba1bdcf030462037c42c8ce514fe3aec3008713007209643b8827d12fa3b0207bcf030c2608c406f88591d720dec1c280f71d9a17542608f0c81ef0e14782861302d217640cc86930856310c61f86010d66096c0a587810f0a4364885899d071a0fac1db83b90a2a146407b437b84623bdc75c885913a23c0c2e98601073a0dea238c4711e3e174476b4a8d951a174c2e68efc951b3c7c2e78f009517442c4a446158c2a3c042eb8ed695033be42e98f1494ff3ad42e98ec294f308c47834a719dca173c7774a519e12173c77b4a4f9d9e175c77c49d19d9a175c77b48ab9d9a174478444ff89fe3b4c2eb8efc8d733b6c0fd83691a8511c62ea85cd1da50e2676285d11dc10c065af86f9216e448c180423184be3c0c42c88ab0c0a0e2406f823108e2175c2e889d11e023c7c32f842b1e4220ec35c8ef293a3198c11846b987660e82238c6631dad08c678188591156181423882311e023b5c2e886b91e3d08c623888ab07123af442c85a91e061be48918231097e2742524c1f5167d27467638ee50ba23bbc21584e58c6212860fa8317922a128459f42318df216a418b8d430782067411884e488e322ac75e838901be216478185d71dae1814238822b1d8d11c637c85d70b5234f41e0819d046211c2455c8ab0cc63c6a455c3891d7a3c0c302828e8713037c42c85a911560e224dac191167d22ae78180df0c0a3aec42c88ab0b9a174478a8ecf0cc625ba455c0df1d762164781825f1e22181478a866312de3b3c2eb88ab1df125be5138d468e130ef438449518cae2b7a486c0df1e1d22ae21586010b4e45cc5568d468c2b17542e98ec889ff17442e78ec889cb290477f447194823b52201c425174a301a047c6090b4e45cc37c87bb0e9606741de802d0e12) (ReplayFast.packedGroup 6 0x282419c49c9872e182c56a8d59077a066c56b87ab0b4e1be456f89c91ef52b5e3dc8f7895ab182c1aa85a722e635741de8a0915aa462c7c34aaf8e4e3544305819b077a156c7a287ab0b4e1be456f8f47139345cc3dd8959a2be17344e4838c872f1c9c3058397155e25624c3c66b1f19256630589590cbe198c4c3819b1d7a0b544d683390ad221a4205870f09a63e1a19cce4b067239324d6d16f217226b256ac38f071a1314212849706e60fe2557c0ef0c160e5c32f86630cd61ee47c649879ac20ce46b149598cbe198c7a283391e8d1c9e30582ff1ee90e5e32f86631ef20ce47bd40079e5e001c1cb8f591eda1c9c453c0a11e051c9e7b488a70cce355c79d819b0e4e2f6437848a79ed2355c1de8959130e1e3c720917315a2233c4538f709543028475f4397872e14f40034a83877a2c92528c0a11a75287e71d89871aa10e5e7978397000d246e05585a6872f0e5c48d88e91e7d246e3338f7f078b07ec56f915f02ea09f41e28258872f0e5c7b08667143e3d0c30786f103ea246c6af4a1f9abe199c0cd891b03ea07e472485a7223a45cc56a4a138cce29b24fdcb4308ad23ce1de8ad6872f23cc1cb48a7898a229a479c6671541229e14d8acc872f23a47a040079e5e001c7ba88a71eda23cc5508663072d23ce79d87270971229e0038f2f1eea3d7c298869f098a126424e8673100602cc49688a71efe39145578f3e914f229c5098f531e8627ec4794a13955e1c9a453ccff1c7902ce298849906ae02ca003c0071ed5129e12f8f710f5623d47b7439784be3dc2003cf2f000e3d6c75a8f61072e18d47b243978cc643248698973015a3ce21c1c411001a12d41c188a6800f3cbc0038f731eee284c7a683971ee60ecc1aa8d59033643942538b5f0cc6197c7bd88a11ef1284e7bb8f73153a0e5e7218433040225146ac40079e5e0e5c484800693f745cc5484007872e0d544fd8f7f1ea60ecc0038d5f033618d42538f8b0cc62d7a4fdc9fb1e9e284c1da8d5a942718d47c086630c9e281658b8c0693f706c41eb863507c227ec1de858c93f735747c3819b0e2628121cbc0151f060e5c7228433040218c43358f80872f06c43358d5d07c20ef40cd89fb140a14041cb8a13141710cc7234a0988962d7a4fdc983130f10cc100894493071c4c726463589c618d2482cf351662301c24e8497093213142898a0b1225105e0508f2a822f003420b811691cb47c46e34823a3e23812362c0a109c1042e362842f03fa042c49547f3880a23920e0c4050bae18240e045c98c12263c0fe85908b7f00041c2885901ee2942270c85901ee13fa24ac40502b10e960ed81c2869b3cbc2df8fce825b2b7c3ad873f032204b20e0c9fb104606443ce812d83821fa2000c0010032138424b812d088612541a683a4825b138424b800100320d4c48287f30b9204b24a5c5ff1b492416091898291c31fec14984d89123289c688471d80162f422bfc60518751456617857f2369100e3028f3a8273101439840018272241400040ad856a02b440140238cd63d1a000c023003a1fcc32d800087c330bc67b871c85ff14c433940018002327a056c2cb0a264702011caff004613843358a8307c2144c0568f6d1c823dc479486632382060c1f840ad8fe616bc27083e1004619ac17f80ad21063ef483d81990cc6058c5c284b9025902b6541851309c20f8417f866b004602b474a8e511d1a198c8e085ff0a2902b62708497093a1fcc2d783e1004619ac17f801d163612e447080ad0bfe100c7df907d14523fea201c5ff0cc6100c31840ad9f4640947eb85ff145100063f982cf0a56000427080ad092d03660c281af03ea109431840ad815a03623f8c01d193d17ce3f885f28def2bf43c5894b16a11616331865f1d5913060b28e1d02cd008e0118139827222a217ec65f208908a613b8890804719ac0118aff0c0a1bdc1148e4d1c923914331801d09c22a0c24b8513093a4704165825704b620fc7258a43167238f2114c6f700462bfc30282fd04523aac5a287f30b5e3a8c1ef8ead025a197c25c84c11cd60f1616590b084531bdc011860505fa0f7c33190c9144e452c270801d1506125c289849d0a9a04b429683eb167210941d28501027e0f14694412d84562c6a011c0230dee2d12011c6f705fa2bfc01186050452161450f812c8b0b0f7c115422995fe008c30282fd0dee2d24096c229025a3e2c2c28f46825b197c56f8733051e4032011c2fd0dee2bfc4c38a090c0a04b40114a1f897216bc3f94a0987be1fcc2d784b90455261e17e8aff130e18145a48023943e197456f873300463d0a4c3c2fd0dee2bfc5a48605025b261c13e8259150604b48ac4987941219745af8987223a42dc0cc912f201128263318a0896930f7c3f985af09722c6e270801d1506125c2318b6e943f0f7c7a28c790e6604ba504c987223a066480546f787be0bfa114d019215207e421782291516164437b873f22dd20ee331865f2031134633184d0804710bc0114591885e1f9441985910d890bf658c82fc8fdf090c0c545858cbe161226cc155034204f2268c65f214d0db60fe8aba85fb19ac50f83df16921fbc5998b1b107613642de836d148612cc26882fc8fdf287c1ef84e1003a1fcc54184970b9e144c24e8605141208ac3f74a098fe616bc5418b490a5a12e45044b49943e)))) (q (q (ReplayFast.packedGroup 6 0xb7c4cf418183021f440ea8759160a1b2a325cd591bca390c1da8081086607f4421463f876a2ab486c867e8c2f185c2ce8f568c77256c55646339ab213346b146179e9a13347ab4475885a1bca12ec65d141106ce23c85ed08ad043e0878f8282df01d414c8e49135e3e2a087c1b302de3cf4087847482df06cc0878f3b0c2e3c8c300842b156a38ec50f82011e7e16e444b8f470b8e097428e816e8c2f0a6444b8f46836706cc53085568b37292486a455785f20e1420b4183885625243ee90b70b36060c85744939136203c2ab8a86882f22f400341b38926105c6ac81b31e5626cc7b985b90c75156e32f84fc83673564215860305323dec0d98f790cba23442e587091ee5144616a86b4872f0a641cb44178926105c1a8801121ca14447c38a6f0596156c2e1c51d0b35156e2ad8e38882f105c249455b8a3a2612288c60314e5105e087851100221ac414c801b0856180c1a891f1112e358c72684171bdd144603a849b814203da249c10f1ece043c3dc8f6f0cc20da4008810f1e52180c1a890e514da390223aca611e75105e0fe808100c61d643ab87d10fba20821e8cd57112e358a1e7c4cd0935067e00886d910020f3c46e813f0e5a137423a410f833e0a647c1819f021e00441a890e5070a0f7c00385b9123e17f42498e46821f067c1c283df000e247c2fe85c7117a043c2ad8416821f0da4168819f125a00441ef8351070a001c2dc85c7046a043c20b8f8321ca0b4424989e707a1124e2e38f2f15e21e5c390892a882f16e400883511e463d0c79e8f450cc22d7c578863e833f004431985b9097e144420b8c211c62124c5508f870c2e067a249cf771d723dec2498e42882f144431985b9097e00441a88e310b862a842dc84bf082e3e1a30bc4cd086607f42ce441780220d44266841709de02848728e2a8b873ddc75c8f7b0926439472145119212006c31982350b7212fc34586a31f06199c34584bf1f0e00441a8851121ca0f4671c86750c9508d62dc835108220f4448c83390c2e0f3c2e182348d4724247bb8f7b002a0ce42888e428d1712fc00883511e463d0c7a38f3d099a13bc31fd0e51c7518ce1ef838506d2001a20bc4171d5d170e22386d08afb1b3c45f4511886607f42ce87e7099a20c46f2817f00c602046ac44ef886608042ce44938866257a241c733106610c6219857c8813165c7c543d388662d021cbcf771e7a3dec7218f79222231fc21981fd0eb245cc1c8896d00c90da600d8908867300441aa84110222185c21882ef026611f42d5898885ff07d44da42f98d6212fa10ac65b11a1001e0038f5e836302840d84007800e3daa011c19b0b45001e7978023000d02ee3788a99042a2c042048103019e237a011cae30046181c7a08b3d0a91008e05d86070046200c15a87b700a1008e3348b57124a008a05dc60701763d447be85c31f0a3d041d98925036a3e1c361856505821b5c1e982f91ab902ee2fe860705fe3d0415a880305ba0b5c19c8acf097e12d40088909017616a464184970d06262c1ee850507f10ce64ab81c7026612d434142f983362802168c6070bfe3d0a003c0071ebd081e1aa866b078e477c3594023896e2cec4d48492800f001c0118f6a83632cf475e40239e5e008c33385a722e606c430582d1040e133417c8f4f10d6356a17cc5a722e628244498d5285a3249445085c2840f3d5c04d8f80836306c4008835521ca391a0d8c1b10cce29b479f88e910b906c6333860b0b4e2b7c8b9874f227e457c00882d1067206c42e6892511d20a2c15a86ad05f2081c3e3863f15a61c6c212843905d60e341d6837d081e1dfc3ff43398902182c266859716820eb421283f914a6103c2898491093a46742d48511084106c60d88d6285a3199c15dcadf0e663d020ffc2d51d8506c61de819b0d460e32090cab705f626a43ff40239efa008c797405d8e5a016625584d280af0ecc02e402386721c9c30581b1004635647a683bd00ae315437c8adf141210943dd915f06d23dea02bcf4d1ab2197c7bc83bd0c1602ac3c788350755008e1eb860b0046015c15d82d100b20484434844907fe07fc6a983bd0df22b7c50487bb22be3d5c1b4c5cd0ebd07fe2d39173238607fa090ce3d12422fd45f88d2507662b6c62a8b21180e0b540cd8a0908b6120c86a8ad90242260202cce2b00b23aca15dc60b01de0aec71e83bd12350b4671d8f3700b321a41ff8b2080af008c02a892100ae29b402c405780aa0f5c02b82bb8b1a354c02eca0515b501666a8819b09dd008e011805900ba03bc168405987ae0b442b484490576066c1de8ebd0cbe198c16a89eb00b20da48b98a03071d0da63c7882507560da4345827d03ea19244bd863280b30ef43058f5500b23e3215dc65f0cc635846b182bb12490b46331866b1c9901763058e3b1e6e3544224866307663d1c02cc0ab0b9a2cb2011c3d700aa24841cb80230e1e015e1de819b130201644a289f903ea015c21c879105a2235202cc19b077a0154212805d00b22adc479809d11a90e5e02a89211d7a0f5c1cb870f8cc619ac6b14397877a066c4d680f91301008e02a866300450ce61cb89c9155e1c9c1aa83391d72356416a819b135a1efc721433994da0ce42b488690a56102c3ff870f0f250ce63058d25077a066c19c81bd0f56169c56f87bb1c9a45cc4ac43398c16) (q (ReplayFast.packedGroup 6 0xd5c31a90e5002a10dc11880850fba43644148493155a299c49d84c51ac61a7c3f38b6f03ea06b2249c0850fc20e8c29183571eae101c165893b2282095a204c3e508123d2c2bf81830c6a3dc4331848381aa355a21bc35721ca0b8c09189b88813060c31a818307ca10247ab85ff11ea358c7c6841d8cbe0352204c183015a01f2203c5ff23ad0fde59f8ccb0269083e107891511a227fc59f85af10f2073a1f5c1bb01ed0f960c18a610aae060a1f1c523076d0cae055855e841b183c1064121802212d448488dd22fe1a0c2958907024108362de84b30656290c46e820d0a56253a0c1cf8303063dd20f6c2890279060e03e83e30afe028407b8667030612341718a6f1ee213341f2418385c610940c18123152e29dc08181ec87cb0b8c388825887c701f41e8c0a111d23af21e7c3b512350e860fa829d8eca172c307829d03922762148c29102790e5e30782e302461bc416d8a7703d90cc63788b01153101de0398076844f183c198833d044e1b8a0c1c42b086639020c0cab7230e14bc3ff407d80fa3e0a087c73315161f5c20340d5876a1dd203ec07d1e8102de1d983a080fb0e1405b83df01aa029c215860300fa043c044825f12760f840c081fd0d6e2a242498f34830339340c08e38821f035405b807d021e0e141ef80a70856097c49d88d1052e24541f085cb04b202bc1eb82cb121613144e68e3d1a4a260c1da8b0e81ab01f40c180b7083a03541b7c2ff1a9d035646885cb0546035217fc3b507410a8e1ab856281ab10ac06a86211bcd0356215840501aa2ea20c1c0b700fa043c0c142a18e26198c291851083070f7c12f8f570c0624ec24e841d1e4a152c46889151eaa172c12d883f1e9d060621581fb030629d42ce416f86ca0e441ff842507ed02de05b81811aae0ed4301807d05423ca412f8f71132e45cc43584c511ea125c7b7849d02dd0a8605b81811aae0ed4301807d04be234414b8f710b9609647b482cb0cc6129c17f8aba83ff13145114181816e01f431a818104420a8c30182a103fe07ec0e287970e7e42dc857827d113e264430189870ab63932151c5310d3e02d426282cb139a391a0c0c357002a180c059818103fe0a840fd81c50f2e42dc857827d04aa09644bd888d0d290a866a783b5120907fe16582d503fe0964757866304fa1d220c0c2970302245214ac53106ae47c4088810501a229ea11fc3b50c9d02de0878f4b021e01f431a8f570c060d5c1108f25090638f487280b31d66215c1f280b7155508864688297122a196c0c0c25912f6099c14a82e482df197460340a58cce13a203ec10f00fa3d0c7a98f77014a2a846af860902de3cc40c08f8b0d6609d4333851d0a823e220c0c609076a2b440ee87d71f12457c44e889f1c9209f40ba83e306dd029603e8f7715423d0c08782d10cce3d4c6af83b5070a029479880070bb606047c584cd15a207743e687d30fae3e243a5884b22be227444f8e4904fa005409181750d5207d43668a1483033d4c359827518ea3e22052c299081101f6087807d1e6e354479e80a50856180455687d1229614741f540a580fa3cf4717807d1e76354479e810f1e6e0b4433380a51e6e35441da82990b2e3d1a052c63b06aa10942198e3b002a43940918a9708ae08fc1108315014901f603e83df0c060a8415180f7079e060414b80a1113e0e5a1e7c3df01ee0f3c1ef80f708562ab40509173132e3caa0c0c603079e02840c043cf81423562151c2a100fa0a8c1e783d11ab234946a7842b0c0622744718d6087a30a8c2158aad0fa21d64869914b07a2042c72143d188562ab43e8914b0a3a25221e7c3df0036075c1e783d11ab10f3e2158aad0fa2452c61389490a3a390c4768f7a854710ac03a82a30fa21e344ce8aad098a353c6358acc8547434c8a589490a261b9c1658b0303f6147479542a180fa0f7c0878f4d0936043c03e82a31e4a0a8471e8f4d0856180c44e88e31ea90a8e087807d054238f40fe842b0036075c30b42a180ea3c947a682a114de0b2c2e142a1885619d2119ca0f1e9901f603e854883030ed414b8299113e3dec7bc8c7f22e61d3c1c78129898a0a5c374890b025203840178191122a1f7c15f897b027901f6087807d1e963d9c6ab83b50466060472042338c0610cc1194181821e01f47a58d57076a3d9c0c0838f0f9a43c41568f6f00ea227c450827d079d060609184c5099a06045668f711e5209f415081fb15de109433e4181898a13341518f7080fb180c087838500fa18cc27e86b1037e001c21b8d590302390a21bc6030c7e1acc2e3825b04ea296c36084371ac20604725463f8c9606046a7863f1ac506060fe83b503022ab2325ce391c9a07ec345463f899a13ba0dfc355037d13f63018f4d1c7a199c21981fd0c2e29bc16584fc8c67180c319864b0d46282c31f8d4f1426349231fc64b0c0618fa351c6330c96180c14c86a3086607f431f8d630d1713342ce46339bc2354c71e8081086607f4031861702fe0a643d18f2480fb00541aa812300ea043c1c2807d084a111c35a86750d1609f41e78391155a18ca1e7c7d30fae212c8af90af1e560f3c79a46b58d660a6c42646b18866390c69283b50cce165c6038e4d093e1acc13a8e4a8d47390c6928a3d1c991a2e00a812315ce2b3233acf2503f6185a03ec015024601f422b823f0442) (ReplayFast.packedGroup 6 0xa7633388c721aa448c4a34203852e1a8c14e41298bfe181482640f181e20da480f410b8142350a078c01f03ae03c40c2872f040604a48189023206a3f6429388ed19ce20c4419817f22161cfc085412981e206143978203003e0d4c094904320563f8c217851d03fa23ec0ed8822825304a400f85d706a619941b585ef1fbe1ac40ed8ae886d704a481485491fad080e101829f0142037a0c2c18506d5080e8189023206a198c4e28b83085e2de40c887870c62339c0a481cd83ea07540e641b782d20a7c3624185803e175c32c829f052e080c06b81b70f1503c634a80f1003e175c0c283891fba1aa454a46b1803e175c54a46a9803e076c37a8e00830b061414b86a38eca1a2a34ac1af06d510fe0508ef2835f007c2eb829f030a06bc21f8b4f052e332c345c13504b11a1e0508efa8d0b028480e44898f961222341c6051ed510c625a917f0d0626a429584308d03181c7a044038c0e100a33ec6071fb919d62ff86071ccd17563e587d7076624bc1c7423f8baa172c84b8967211904a6094823e8c97218c7ff463f885a12320a8c1511431167e367868712221c2a2cac3b50b290e86219859f071a408c81a83bd0c620e8481642638866098c53e46379c2602046d5463380361bd46fe405d80ba19ca313c54710e61d122b5cc890ad621922f9c3bd13e1170e2fe80d48b3f10cc556459b8b5612fa2c6caa318a1152e06a8775076634c229bc16910b23c0c11880f70ba211c42ad89af1c6514561ab91f0897b10b45b244938c160512146c01b0c1a0a3223fc06b0ae622e206cc5d7003e0362231c405203d0d6e2028de8821b2de46cc402b893a030405f810d01c200ec1ad802a83ff07fc24c442786ae27921f1d1f11c1d0e262ff8462863f19242fa42c5904a2bea119c9150596096c11942a18cca25ba11fcb1d1fad062e56f878713ea2454165825b031508ce56f87870317052c0c8859a830703e40a3c5d111a104b633284bc82531824301902881a7076c70d409f802e01d40a38129123a0c7c04f80d3041e185c0b4855b03ae04b48008ff31bee40145c485230306400c3b882cb0b85060e398881b16be1014425880d1fb211fc3c18ffc825b175c0eb85150c2e14ec16a818304660704096865f031508ce70a82a11c31062e0c582a120621ee484a418ba06a1ee484c41838c2e08ca069c16900ea051c04f855b0a7604a418f85d7002e3ddc7b381d7041e14547bd82a11e79027e09485d7123a051c03a801716ce329c5b48443084e17f4008859f058a1a14249809f147e034c7ba85f31ffd04a6107818302d201d40a381290ab61d0400b81d703163f9c8008ff317120f8a0c5c0170c4e062c16a81d7047e415c70386190a6e416a11fc2d503ae08cc1c4823f07490e2670a858d1c3108fe3ce873f2216021409790968467075c7068bc10e79062e8f885b111a1060e0a387410b3904a60a380751842062c2ce820f1842062c008801706aa47c431381d7046608fc0c18fe71af62e2480283b515be193c3a881288307005c0eb82d50712415c703905b03060e921c4c01703ae0e24331865f166e42621c4c01703ae187c56f8d171c321d441da81290c9d08fe0eb8edd073a187c6eb42339dd23f646fe903505aa1e641d241479632051a0c1c73f1321051e03a818302d21b140a3818300ea05a40508f0301ee216428e894308e1060e0a38075002e3084004818b041e060c05081d704663b6c7718ee11a7e222c2ff823e8467199c119861f1ba908ce303866703ae187c2d38ddb147634320c1c1831419051e58c820f002e075c03a8147046602840b48f0310b20e24270839d0ba2152a119c075028e028407b88590ba23afa0a3c20f002e01d41aa8c2123e200440c582330142051a29bc3a50f36101a0a3c66703ae3bbc6a085ff1dca374c76c8ef303b613340a38eeb0b961c4429b423380ea308400882328c4f305c60686218316308230fc6071655187624e887c8413005c8f88009022216c449b88c513c60a1c09e82090fde286a30bc6050bfe41ca2f9c8631091170e80091c1200916760c18f5a81cf15cc07342a18a460b5438982a1169a109430f81f50b3e2ddc30e87e88b1b10ac150455b81ee22ac42c438981ee0e2442c4557814221622a5c0f701be352c0478f108a930a5c29bc18f031a07d40c889948a23028478044fd8c4e2d7a274c6632119135e49f8b5f094f198c6d8449b8cbe2182249c5cb10a9118e303900e888f17cc2fa418b8ba2062a10dc6071fbd062e224821b031621a2218c7ff07f1062e00b8079119a062a204c5370b16111c5a343e584fa0fc21f0c5af09710a7e17189f481ff0a7c07f436b803e175c14b86f70cb1023600c860f0886023443d88b1198e221c231836b194d0b162cf868510d903c600f89c701e218dc51984d705890dbe4fd8a9686930d5c8f882e30376033c65140f981f23e0a0d6c4bf117a0b6411540f9870a10241ef81ad014e10ac1f2818300fa18d41f08349124208c404287dd21b220a407c8aad06de34946a784311ac50dbe37484c514cd03e604287e10746148c2158f570e26101c07c89bc86933d440dd829704fa12e416c836f0aca0b041a4436f83760a5c49d827d0972253416c8681069316bc21583851c8e0dbc100834915de06441d683b50bee16320d6c07d081210ac1ef83e50306))) (q (ReplayFast.packedGroup 6 0x3c40db8215053e2dd45af831703ea18a40bc86ed072905e60bc8ffa826b0c5409a82e4836f03c4490835700360a5c48a888d16c506be32e8474825306e4094417da2460c5a0bccff70cc61afa06bc14701ad0396149828702fa05e409e40d781e200040df81af01e207040df81b701ae19ac00089ff122a418412d8d9d01ca17220e0c1bf01ae03c4000829f038210bc0d741c181e20f7c490823116ca1f6c891829719961a2c18b41bf81ae03c400081bf0c0a07047f682970cc608ca0e0c42f09ca1e1c09741bf853e03c449088d1052e332c2d78259026a0b740e483f6835f19ac835418f885e21c206bc0f10002063c0d7904d0bfe198c4688297122a080c56f85af04b23f943c384b901ad06de00085de831f061c1104129844203c60948e99028e03c20c5c65f011d03c614c818b0252185c0db818f01e205a483b9097052e06fc2ad829f200a23440fe85cb047e14ec2c88915211a43643c3825b09ad06fe04285230fba0edc86c89ff12ce13a20dbc147031e04a40c580f10c2e06dc21681bf0382198c31d8dac83831a4c3e486f6837f063c078818b025206dc2168617052e0a7c29b8c47113e11020dbc6170d2641cc5e084330c76367a0c7c2630253063c09480f1036e195414c851d0c0a199c14b8541113e3ab20dbc18f025203c40c582991d2a1ac44d1835f22e628d4696418f8252062c0c781bf0a3a0a5c14c8e89036e39744e986951d0906fe0df85d70a9106fe0a3818b0252216c078801f0cce0d4c0c781690142138414f91f10fe637120c7cb191cf9063613a894c825306342398299031e0634094818b11a213e4636418f85320634094818b0d623fea0c6c299028e04a40eb81bf01e204a40eb818f06a6175c00f81c10a3a0a5c32c818d03ea47c40c88e2715e6094a0c7c147031d075e094818b163206ba094c18b03ae04a415e844f028e2dd215ec147025213340eb8665031603c45ba8597076a1ad2129c7850f3a052c1298b028253051c0eb866501e2062c0948b751632006c101904d092a382c29385b123e1075e0eb818b0d61075e0dc818b02d2063c1d086c4831f04a40db818f05323fc20c7c01f03ae063a0dfc2990bde41aa0d7c29920a104a60c588d10bae04a47f285ef1fd904a62eb866503160f8409481ae836f06dc0c5c147031606fc74c429d8c060f4c4c741bf831603c414e82bd11a213e42e59089037e38546d681db0ad50af615e818b0532061c80242bd853a062c15e818720010af63498433030e305c37b41878c1e23a40c3429d8316098e58c9054835f2b7c3c3829704b2245406bc0d7062d062e0a381af01e20af41318667037219d40c542638532098c333829d037e1b3214ec4cd0c0e193c1da861f0e15098e2198603053a0284169866703fa180c2198a7d04c613f40bf84cb00c601943e083030d9d0af60d780f106360a6415e83251ccd0af605082bd0cea39ac2cb83b51a4d0af6474860f06b238dc572832a830f006c14b82b5122a035c1b482bd030d0c6e14c81af01e20c6c1929017052e227c6c081dd20290c9605088e91e3e352c14b81dd113e3c7218dc0f1035e10cc050831b17121afc266848706ba0ed46c2431b91d20e7430786bf099a16346a6429d939a123c1b641af85320c940d78e890cca0a7400d861f0dea372214ec325035e3a247428b37063506be2eb81af05390c9658c8667064a41ac14b85110a770964165836c8a233fc414f8510864b2c643338325037228dc0c54233846609621e9c3d321a90c9659b832487a71e1c2504369853e0a5c00d8ce301ae07240c3432596320c6c7f6829f13ad0c6e0788169052e028446885cb04aa096c18d88e9146e3fbc4f78fe886373bfc52785ff13dd0a7632c829716a225d412c428d8cb20a5c5a88975063622341284203907a0db20c7cb191fe103c60a380f106d2063c7388203070a029c14c90352062408c216828d053e1ada146d031206a1c4c8118ee919ce14ec192418f84060da4078818f0e2239bc44b81471ced063e14c80f104060da4354828d0742199c0c7902b0db218fa0c7c5d100360a5c0c7818d03ea06444d78fd70c0e0a721d0c2110c1a1bc2146c0f106d2080c3548667053e2dd4146863f20550a365ba83d3135e40a2101c36901e2080c7388299206a198c1d09031051a3f6430f8632874340d41d086b78f923f621d0d03507be157c8b983a11b15080e1b482030d6e1c4614c8e7a8d6f19941aa86b70036396c30f88e48d6f02844748e2c84070a640a3836901e2199c101821b0d6e0f4c7f1801b0dea187c70246b79fbe006c37a861f1c05080e10186670e22086c38d903b1b221adc821471b87a640e40d48d8e8e2323a40508d411dd63bcc3888eee87a7256c1e947118bfe06a210dc5ff04351c3e330866520891c2e0df8d1c8e13197c6d744f98c0607f421989f5059613e237bd00500360a5c37b8a47233d1bde6bd900511d63ff2192ca671696131419286e881af0a5c00d8135057e035a36cc6070c0a3fea368c1fd1266018c03286290f8215bc18886cf8ede047a366c61f1c4d1ade2198a828d6b1afc6d246b181420a7c29b46a9814214da351cd2b1b3217bc6c940f181e22c6474146958ba21526303852780360a5c0c6818f032207d414e436b931e1e1c4fa8317059607d455d41858e5e0612078c14701e1) (q (ReplayFast.packedGroup 6 0x15ec6d1429d8cce1be4891835106ee10b414e8db31a662cbc157c5631a350a760478e9f0ac60aba146d05d053a0e6c2b18e8284732a9c00887b9051a3fd411c82bd06e23fac2d3910b16be43642dc88211cc90af6333865f20050aee2f58e830f2a0a72146c01104720a32157cb5f21b21be4891819701ba26ec050913304fa13ec14fc1f511110a762f589bb1b2d0a361b88aa7047e0044146823f0cce0dc413742938cbe41d2146c28d050e17a4384428d8b7241c474c8aeb20a9034e06989c30eb63732069c90f0736034a143c65f1d3509be5368263944e34ca129c425165908fe55a801e84730d44872418184e20b7c0c0423392ba0942114c65f0cce3de2110c5c100222a6c13888470e3a0e4c3cf40a58c0a02920c7c609031d0236000808c81af198c06b421587be100a0d9c5990365045e2c98116840f00041c142038ff613620c0c181055d075e4ab8492838b0d5487241b1840e097a0d5c009138106060d58228813f027c00d417b88c20c3a00fc01f1c8d03661ef825e803f036400f8f7481b3006c79780d9030205ec0d88f610cce0f9444f41b183623ce459e8a0c8363181c44e418182f606c40c08771113e0b8c13e8aa10cce0fc20d8c17b03020b4444f827d0cce22741f88f42830306c40bd81c5056206020e2c17b0562100c3b8889f059609f43dc89530cce293479b87f31bbd04b607f812c82f703647af817b038a18143338377085e10940ac851d12a6075c2d3913f0b9e46f426284910cf210147a841d79ea61fcc6f541c5954e03647af419f81fe3dc20bdc667033e05ec33380d9038a0ac416882ba838b199c79c860714d9067e1e88f6a82f7100c5368f3a81b3007c7ba80d902f504d61f7800681b311cc06c8385003607140cf800703ae04d479d41d781f207262e287c4833f03e41c2860d000e17140cf80f90b8a18343d341c581b203e41c2801b038a001c2db89250301071607c85cd01b20e1400d860d000e16dc492819f8972067a0c0c403113a3cea0a7c589088a060206cc01f0036071406c86810cce2b7c0a78f4081b33cac7bc8f3d0cbe181c06c41c5803e3dd40d880f8835b12e429e419f814209ba0c1c42d222905e6615851307ea28720a8c0110816103c17585f9027d03665368f3c8177183405d401f81b222d400d80d9003e0f7c0008416803f007c0008f6302a23ce4000801f003605e47934151835a0362090c3570c1617342da812109a6166420586d6824312a41b986d6821f24b409040f1888a461a00fc01f07be0364000801b033e001a00fc01b01b203c407c860d038a1a0c335842d1186007c0a840f180360364335840301e2060c79d40f1880603c4032810e8307060c23a41c5800224d400340f19e463ca430488c301e107060008f5e836f23d47b140d980023d7c33580d8830b0f7c00340d9803603e400080d90bfa1a0430280070b8a109c0db868281b3006c07c80d900020d5c0c280070bb617147a0860d0b6a2b0407c85c50c1a109c00f8483036f200c0da81878aca0b0436b86510e59061623a8627003d060e3318f4682f7006c79740d98002006c06c80f91e4e03e40008f61000205ec7b2817914ae3d8a0bdc6030cc62a9206cc01b0cd603620bcc6070cbe29b206cc00101b23d7a078c60900ca11d479a865d1e6503660dc80d90b8a1a0407881350c16109c00f8adf029f1ccc797413583721a04794810f9ee21ccc0bd40f180ca3cba06cc001000e10b430480651e4a2cc462a8f2c80cb1824216810e8037006c14c80d880370be400d401f8cc6197c7c6401b80ca03c400d8e430002060c71f401b853203c4032813500360a5c0a78f5b003e173c462414f80ca04d414b801b05320d5c00088d11e923d942e88f61113e3d8c32e853b1e72061c8f88f591bc615fc1e5413580ca060a078c299090203660a3801f80ca03e409a8e3f1c8639347248353003e19940bc8e3d01b2390430091f1029e370a06cc0651c92393407c8e3f01b203c20bcc065026a03e40c28e3e826b019407c8b191eb63d940508eb500ca03e47b08665053e080c79c41298ee23d8a078c01f0bae0d4c146406581e219ac03241019cba349c43e8e6280cb051c078812900ca04d40bc89ff122a040412d84c5036e3a8c1978d38836f0404262891504b627fc0db8ea1065e34d20dbc29704b20b2c0bec663053905e60008e85037e0daa09ac0f100ca04a410a8001026a040414f84c51cce05e44d38e5e826b0a7c72e412980ca03c40be81290462051c0dc89a31242000414b8ccb04b225ec09a83170f0a448c3c3910b0df206dc0df812f010a3aaa0dfc6631d1104a6094817d828e03c4032892102fa216c14b8ccb04b225ec09a831722461be447a858482fb248414b8187199609644bd867502f204d40be86f8836f198c74a41798cc639aa032c14700c9035e32f90848123162c211406581ae03c40db80ed02f206e433588d10202196c2628b7500ca0a5c12c82cb012220543e687d12246434c25081c4812327fc83d90830c9e0ecc17c902880cb07f42198933139a1fac16587d104ae1d648698c2704b6018c03289b10c5211ac11c856f0622047c0ed86d10ef20cbc048417981e219ac07880d7036e085414f8b75020213140df8179142e405a080c29704b21a7c08086e8837f035c3f587d1184e1f3489190d90866) (ReplayFast.packedGroup 6 0x470c3b39087078236aa11fd0710282169c8e18b5d001e05041568b530766412c6478e8f04e2226a115c025115207641b8822b205e14742d585a9004a0ddc212827104ae0b2c86a90b115b207d4433903c8457050459441d99fba3ffc7fa80d302b1045628e8cfc81cf1b9c00a851f022a039c29941d787561ed43c741c7915a3612023d1c3221610145428046834f09c412a827d001e2b7c88e873f03222b840af4179899a2c4c0bc415181423bb20a7c25504fa00940b48adf22be051415888fd02e905167eb87331cdd034e20280f2812b10943248ad2806f105404a40258c560092014c6052095009655a8029004a12fc2dc84b5092e12642b88001002200dc069850103b20f6c2c9847d197614e2069c571096a00441be89a1095a14140d58538806f00a401284b5092e131425f85b90932144c01b88b50002051420d801f06e2034c06b8585072a0aec41d40d3944e034c6bf41338cbe3fe2014c025096a125c24c85710b36004446e892d02660bec0a789a900521cb2099c8dd0b3604ca0a7c025125a000446e84b50b36004417d84311211051652584b50002004426e84d522fe0d9c29c8d0506f904ce208816d026500de008835121ca009425f82d90b720004087822a80531ffc2bc40258c561ee40148037004a183c25c81a701422552051c65f20b100961a8801121ca00a401b81c7004a028c01b8029047e183c0a28a9f15be0a744a88da8828b00940518037005208fc30782b120aa3a643fb90871b5618dc1de8c150f5d00960518037005208fc3078025153e2b7c14e8daa804b08fc01b80290146183c0a280110b721c8c1ff8e9902a211140a785c5230e15d432381f51b563c1c709863713fa1d540bf802481471ee40514151802216e40a88722838f183c208890707f6071c19c847e8147004401b81c5006e00a40518011193e08fc0b4822703ae183c208890707f61c8c03585730aa610820ebc0bb01423524513815d8bfe3c5a05dc60f0661028e01b8029047e028c0ae81d704de03bc0088c9f067202ea0ebc60f032e062c51381d701423c3c78d85a31e31075e359825b05660a320aec2b11b2e183c0c586868147004464f80ef0c1e0d442dc85c5123e075c39180bb081e054422291870a2615d432381f50146127417d80e905520ca41368ac88147028c0ae826f81423522120c0a11a9905760cb81710f1e44fc24880a1099a3c6a051c2b10d0d00de3dc80368093199c149403782ba08fc008835121ca00dc024861720e60a4c745820111fe367a024c667006e00a40ae823f06a2004487280491b4a252c69689cf16be06646d085b90786364c35f84cd15e2171c6d34049944e17f41204037806e0d4400890e502ba08fc051849b00920a1c359820115021c22051c15d006e0d4400890e5047e185c0518199144e36b44e78d2e8147185c0518da91a5e16e41e18aeb1b29028e30b8a26806f199c051823f06a2004401490e502ba18142d3910b144e2a9c351888504fa11cc69a803707d508d6050810d81ee352a051c351002243940ae80a3021a0e1411a410d81460d4400890e502ba08fc333810c846b1abc1bb410d8c0a147408680ff20b904365138db51a620ee46dc40a38052057411f810d0c0a199c05080df05c606ec537827d01ba028a086c01107860d4487286050cce1474513810d1a55057611a907102ba08fc11a80290c1a09bc453415d846a0574014823f0c1a3684120c18b114d08d63dc823f02ba08d4014835906a2090424d865f166a462a120c7f70c0a18340b48adf223a1e1c13e824113da1b22120c29d1b5108d6120815d005208fc11a86670c0a289c16886670c0a2b7c306865685a300441a88db9135e4394698426f8de20b8c0fa8c6f03a109063dc823f04de090482c8d950cbe1572120c029047e05744aa86050fee18342d38adf22161e1c8af814b04b6421c16885bf16ca10942e7860d01fe00748de87a5087a139c38f824085a324a4378429d8f0e457c4b1426f8cce00a4137860d014212e46a185cf10b109be2ae823e846b18342e681f78972155a0aec15d0051062e37882e303ea07440ea8a2a81470d4400890e51b46206c3fa85b915d614744c98ea88093197c84a40298c5608fc0c58029200e2a9c7f58fff0f7240440368d7f071206641de85a3202617342e98049098a1b0439b406d8332199c1804029954e062c7f58fff00da08fc2dc8667046a37e40fb85fd071224948098d7f00220d4401490e51cc900a60cb85b90102028c8918af70051028e2e285b900221f343c48ad1168205c41d6842503ea0dfc1fe86470aea0542014c0110e961d4c0168029075a03841bf80a307fe1cea0fbcca51942004437c874b224607146bf8e65032e23fc06e89bb010207dc0a5830705d200b401482a507761d0a11ac1d7046a0e240508a271a7d062e11f818b0f7209bc3b59087212236ac32f857a84df181c11f806d0316199c008826f038a034a137c66715be457c11c8db3073625ac69989571b7508e63338a26831701b411f87b9031642440de865f224636ac4dd86150c96075c847418b8022199c30381c504dd01b611c818b19420dc4553823f0f72401c6528fff1fd640446bf81a900d90a360508f0e83171ee411c8aa7047e0a348438dab20aa42440c59070851b0dc41a886670df2448c146829d20f2))))) (q (q (q (ReplayFast.packedGroup 6 0x19612f80d680670a6c1788065113e09f43b882cb006607d444e88f5064a289c6d580a1091a10946998a971a910c96333806511ea228418ec66321250c6e0cb83b512ee056a18bc1970b29019618b831b00ca29b474c80a51d4d019603280d51a650c6e18b831b144e36f40528daa86370d5c09580d5055d0c5e333895504be13420b5c6f9224605aa187c6671d310c2e333870885e302e414d82f1061623d47b580b91eea028475e877105961fcc8ec81591bd207541ff87f8861702e414d830b1ed602e47ba80a51f090c2e178829b017203546ae42f1817223ba173c6671719050e0fc890f028644ca14dc043004a39d45368043004a39d414d889d10a50a6e44e866b02bd09a632f8e2083f706642a24077848a01da0bdc66b0b09010e173802500860b6206ec5c70af9010e021901e80ef07bc18582f304ad010e06e835502f609a402185630cce2b7c3c3807703b629a44dd8d8e80ef199c56f915f2192309c7028e03099a165c0fd87130d4a1ae44b583ad0c4a1b040c889171bfd010e3058569089221a40398015038a114c021845700ed09a681a8663053640c40fd82688537198c22981f504d323fc6c5417b81ba0d540dc86b3053629bc00a82f1111a0c5a06ec17b205e199c6c480a11e06065c5af80dd2266436418741f1820609a419b417ba05e07c414f851d00620ddc0ac84290cce169c89f8a271b222e7c5d1817b0b2d0a7e333861f112107c6817829f14de0b2c33390b1114207c214fd02f0172173414d8a6f0596228442980a116be435442c90d9053d0b6601282d8862f0f642c782e4862b02e429e4073802a01ca173c8f505cd0c463318f6485cf06c401283570ac60b9a187c27d053d0b9e0af82e71c010c0e32f866320d907ae32f81ea860316dc04141f183e2289c6c742fd8b7a12cc2cf42eb8cbe3892173c61f05b302e47a842d1956e1f54292843a80e3181403840f18a5603c2162c49f145d0aee83b907520de2ebc6cf42b785c6074214ecf03053a101468642a985c606ec53b831c853b0564781410985c60422149c6671fb106ce24f8c0723a20eb41ff83a680e7182c0d9856910d2114c2a7807308110346068869e84f7198c81d42798c0a148c558423f8c1a296210dc1fb006507fe303841c83e3197c82041eb8cc637020ecc2df04b106ce22488690ad206cc1b741d7a1ca3a8a0e3c123003220b422687fc82f307fc34f414583b2169a099c36f08f2115a066c3b3047d02e605c8a1104e209541ab800f02662a6c0a780cc826728441388255062622a42dd8169026607ac0bc4133817200040128133028a407a0bac65f1fc1051609980b904e2095400781a706ae009414d90e5028a057e33182fc828b04cc01280b9115228441388255062605a400785bb101209e417282e706e209f42d585a915be44748af8145032205d4379815f11fa10940f84133817222a4508827104aa0c4c0b4800f0b76202413c82e5034e0b9c1b8825504fa00041ab829b21ca04cc0e3889b1d05071e6bb81d71fd104ce099889b0b0a152a099c21b038e1614099842d14c509e619e82f3164509de0c080ef023509be01480ef14a908ce2ff8dba8437169c8e18b5f21b203543b18d7c83cb2adc66284770c8507662e18aa2834f0d5c00784b704f61b7c2a340d181a204120c0c605204d046e2ff903c822710b421790208173003c05c8271029e2a6c05f85ad04ae0954066c2d70552046a062c00f04e2053c54d80bf0b5216ec12b825505ae046c06680c5022502fe0078271017e053e38e81e50b5616ec0af81cf02ee095205fca9b1462003c13b839302c902e600780b9020e226424d40b983b20f7c05f80b9001e329c01282b1043609c40a740b9817e09c40ec8355001e009405c8fd90c0e226c8728e70817302fc13881d9001e00940e280b91faa08cc73640b983b2003c0e280bf04e205040128169034e060405c82550cfa09f444d8b5f1a5231645934181804a19f40d3800f038a09c444d80251396064413880a1223a060471641a7804a003c44c81071fc23f8c6ba80231fb619f44e58191004a09c4050911d1db2060613e818104a102fe0ec800f0fe202fa0bcc22b05c902fe05f827103b2003c0e281a702f209543b5827d1136240488e4179801e09c405f81d9038a069c137889904f239fc69781791d3909e63b5889a84df041c74d82338c0e226a0d3c0bf001e226408382711fce400c6bd9005076a05e47fe819b0f6a0b120bcc3b504e2003c4e5819119e21dac63f40bf83b202fc07ec00f0fe102fe0bc860702f209c412b82cb034d02e6007810704e20594260833306760b0c15b8a7705ca156405c80bf01fa11920bcc00f03b20d5487281d902f2312c0078107202208cc0ee8d7e846722648094179801e041c138889904de184c0bc8fef1aee127c4d280a11fd22ae44e58181032208ca0bcc60b1132003c08388c716be169c87890d9227e09e455181791b0909e66c18a35203109be1378e5d1fda20ac1f8426f801e041c13782791a4e39a40ee8e6a84f310cc62a85dd0322272c31d8d7c84df360480a81dd202d07ae007833d067609e40f5423f876a35f20ecc00f02d2076445485bb04e2095412b831304560b9419e833b03d707ac591422b84e209542d6800f05520d2a0ecc02511520dc40ec822b047e03cc2dd87f30b4e) (ReplayFast.packedGroup 6 0x16bc2e285cf033e008c0e386071fb62cf438641c78b8a028477580b1167a3f6a011c5af0b8a17342e78115033e02e40e38f570046354a0e3c1150b9a16bc2e285cf033e1c3c0e385cd0b5e184c08c8fe3033236441de89fd0cae45cc3a7882715be0e3c017802d0bca0acc26382ab08b1071e2d785c50b9a173c08a819f004604542e685af0b8a173c0cf81191aea06ce59e89dc833f40748169035206604647ec819f077a362a0cfc0b91e9a40b40cc8afb0cae209a08ac5c50172173c2e68115033e416484c908b1ef20ecc0cc88610232400c0dc90750c0a1be45af87bb0dd5067e08a85cf20ca173c2e685c50ba216bc0cf90a10366165c1da8db68367181c80584b901423c4a0cfc0b9033e19540d98199000d06ce44987cd224613341d980b91356001c13e821e833f199c05c85af1f1a046480c81b9210a05be3028950822b05bc0cf849f022a066451081990232173c2e685af0c2606cc7f884b901422a320d9c49f0b9e0d144478d77167a173c2e280a10ef9045624f80b90b9e173408a8f65068a355208ac0b9003e127c2e785cd0b8a17442d883b3118213342b18def022a02e4003419f8b8a02e40b785cf0b9a17442d8819f0366001c2d78199038e06e40ee8119200907761d98afb015620920e3c199076641dc15d89f30e7106e61d985af163d06ce2e79054833f02e424d819f1eb6416c0cc86050d321eaa0cfc3b30366470c1b1819f036718142d3419f876645cc8e18acb0f7a1d9c37c8b5f22461eec0cf8d170ac634ba0cfc0b9089624c47bd416f82de1714843416f8b9e17140b781191fd22cf442f41158c0a04520b7c5c50b9a16bc0b78db901723e04052907d0cc205aa0b7c5c50b5e07740a1416b95460f3c4fe86072019050e0508d47023212e46be41198c0e02c207dcce10c86091c0f2405989a60164258813f0e5a136a06bd1731566290a02ec925056a0b5c4db860d0b9a0a2c02e843907b902c605880d700e603ec08c866714da254c0a18667056205ac0cb86150eb6373a0b5cd0b14d234d20a1c66714da254c33382391a5a1fcc6854119823203ec0588073000205ac0fc814319d636aa0b5c0011d310466039800101fe0c7207dc07306a600648f880730162035c07d80a10cce04642218ca70366289c30f812d9a1a347c0918a9708ae07c444f411981f6199c0508a2715be1cfc02a8001053a04643f983a505960c9208cc0011a2a03fc0e380e70a3a348401c8d1c81f700046d58001032e08bc70940d780e6254c06b80b1004a0a7a06bc0730162035c0008119025a40bc000800d02d6065c07d913303f23a6207dc0010172421c4aa80fb063905ae00083c31b5104b608c8001004a28a473841198002035c1e4902e81af00040128dfd1b16076c0cb8b9b0eb609f444f8852816301cc06b80b9003e02c416c8ca70886199c0d981190ee20b2c85880b9003e02c43338443056202e400f88f1014207d454b8ebe823302e47c240d78172007c03980d7023224740b5812d0ee20b2c858816e82d702e47b580b902d604b41e28deb058a3e22096c6650172067c09687710596227c13e821b02df02e47c1412d817204b20b5c0b902d600941e28f5282d719840b58665017200944508f5682d702e40128f54823301cc06b81190172247400f41198172007c05081c71d79035e03980b18002028e05c8f7480ef15943964073806601cc03b8a271b2d01de05c80331ebd01ce019807300ee198c33388a120b501de33380a280e700cc47a81b106050126151801e80670a6c0dc803306aa012406b90c90df22d7c8699123216e01dc44e889f04ea1dc451381fb04fa0b2c18990af074a01cc05880090fda0b9419e811905e6128a058c3551b960c046e74073a192434c3b882cb074a0d5447a856300e6347203bc6f900ee05ac14386f5062e1be489190c921a602e40fd8a6d01620d546988d23010625cc69a416b86aa158c03b8a2702d60bac30f80a11a1905ae51386f9224607ec3ba8163075a06440d88565058205ac339872d0af211dc2fd8db282d7289c2d785ab0bee187c68c40778b4e1be40b7816b05e21bd418b81b9017229b408880091a5e34dc24f91d107fe1fe403b804c85e305ac143ca2714da187c685416b86aa158c2d3816f16be42dc5138073050e05ac85742eb8c3e345a143c61f1a39035e024803305360bdc06b82eb113e09f41aa828681af0bdc06b813503f2226c12d8ceb0615035e1aa856301ad0bae44e830e850f158c1aa82870f1e09a4857839905d60bc2143c32b050e182c281831a8657470c8b980b9032e21ac4418b9b090a218a143c2870a1a199c68b42878cce36b209ac667050d035e05c830b032e04d406b9173238621ac441848510c60f3484742f783720cbc14a832b113e1dc417b805086570cbc1a0832b152205ea197c8f5065e09a40d8838a865f23d4195c769036207aa18dc3550602199c6d442eb86020baa0b7d1c322e614c434f8499098a12740b742f18cce3852175c6671c2109a63ce8785102d04d60cb860b15461e1457c826881af1e143c78af9178e0baa024c0b900660f7c1aa829b02d203e43058135009202e407c860b079e3572024c0b911ed00ce14d82f10066012437c91230b4e035c004831b1b450c960738d2c81af035c024c667009223d44508bc081af187c70740498092)) (q (ReplayFast.packedGroup 6 0x2754556805b19d647240b8825b01021e3c52e8e0e835304bc05c868322e6289202dc12f076a02e4341819700b600b43a78a2482870b5c1368256825f04bc0a1419f804a36220b5c231004621620abc06d006a08440e981cb0ba2178436d412f82ae04bc15a82dd033e05ac1018c18833f055c0a38d6e833b00946c5419b804a361a0abc0b9025e17f40ab8dab030f028425c8d4882af17f4097815704660ac40b7801f1b2e31c409785fd1b66061602e8673036a23d40c3416f804a36320b5c5ff025e01b46b84095871a02542f24157825e17fc0a180ef1b750236474808c828718146d1413999c2084c338412f8c0e35fa096c0251ae902fe012867c80e336146be8d771b0635ec29f8d7480db083c00d4043813e3c8a019c07115ba3f9a011c023004a17442e78fb10046010c2e885c5006617347e88fc5099a1ee46b781571f9d010e02185d11e5d010e3158022806717447e08025004700cc011902e806702fc011806d0172173c019801f025a3cdc20180428067173405f8023006601b409785cf02323f5426685d31ae904be08c8fe280db008c2e6806d167a10fa036cb3d0046050c2668033017e04bc09c85af00d9050e3098023038d04e601180bf017204b47a5412f862a1814332828e80db195c3eb88cf036500ce01180bf0b8a04647ed8033167a3baa019c0a12059008e05f85cf0b9a17142d885af0066008c274905302323ff4036906f0c0a169c88584b91e0a04e425e8e110ac63a5a036c5c50066008c2e79053017e01b42d78a7f1b51008e2e68033063a008a05ec66320b5008e2e685cf004602fc019806d20aa06642d483b3148202f40dc876a817b0ecc0cc85af181a276c32b849d0fae1f2c4138a650bce067c83b845d0f0101b62e68033017e02e47bd85c51ee6007c2e78f5b1ab2112c3e1869d07fe21a41738c1316bd00ce03680bf0172173c2e685c50ba216bc01980bd1e8e02e40d640bd817202c43048006806702f403680bf0046173c2e685c50b6216a409780330286046480641438b5e0ecc44f827d073202ac3c740338db2050c1d98199148200cc5c4412f817e02f403685cd0b8a16c42d7812f0286195c2ea4143a0fa199c23986050fe632640eb412f817e02f403685cd0b8a16bc0dc866702d636e205ec06d017e02e401185cf0b9a17142d78f6520c204647f8812f017a4142097c0b91eca199c08c816f1fe101b62e780bf0172050c2e2802300da19940ce81851eba007c7ac8aa90a3a04bc30282cb1aaa457c5af8ad903360f041d5880d0d36179a0c2c5cf0b8a16bc0d481850cca227c13e8605110906a62d784b9114d06762e285cf004602fc0a1806d022a02e400f85cf0b8a16bc0c280bd906a16bc32b87cb0b9a17142d488cb190a096c0ea81d119c218e455b918707fe0d9424e868d0d1e0b1c49182f50179061625c885e80db06140398fe9189601b20c2c0b91e7201ce3038072828702fc05c80230b9e17142e884cd028606141d9889323ca1f3424e91230f76067c0ce8215000d067e898819904b6179c360868c833b050c05f80b9003e045434141858b8a008c05f8143030a2cf42e2828c830b02e40c286071e7d06162668607113e033446c8454828716bc2e280bf099a19942cb83b515b6050a096c0bf0172173c2e285d1030902fe0cf80230b9e17342e285d10b5e184c05080bf025a06740d48ec71dae195478141a989723e3c7c98f9f1f2e0ecc3028596833b16bc27f84b91f2104b62d4812d1f6a3eb43328275113e1dc430390c90d120b2c8be851d0e0504b60968fa51f9619547dc412d8c0e04b47d58fa30cca281c792808f1acd04b61d980a10cd216c42cb82d30cfe3efc212842d21b2281c72c838f1e6a158c247861f011e04b205fc0bf033e173c2e685c50ba206747d58fa11f4a359c30381a8833b02fc0cf80230b9e17342e285d10b5206747d78fb50cca281c7938607107235a20cec0bf033e17342e285d10b5e06747e586650c0e0f3c6b6419d876602fc1ef819f0046173c2e685c50ba216a40ee8a071ae6001c0ce86670c0e29020eec3b3033e008c2e885a9099a1a5c8f283ff093a21a46b7887d140e007a05fc19f0046173c2e685c50ba216a405f8f911f1e3e7c7cb84cd0766281c8f28f230c3a359205fc19f0046045405085cf0b9a17142e885a9167a3b1c76b8ecf1d9213341d980bf23ca34f430e801e822b085c2294023804604540cfc5d11f8104560118115033e17447d3419f8b9a17142e885b10b5e16a4309819f03ca07740f8822d03f23f2c79a83b305da1f0c3e5856321b21e1c6b98e5910ca1ef405081d51f7e2a6423841dd8ba217142e6819f03ca127c10d81dd0b9a17142e88fcb05da1f0c3e5874d0f0e35cc2e685c50ba23f2c64488650a32396210dc5a90ba217340cf81e504360ed415687c321b228d405f8f34843717442e6819f03ca35cc2e885c50b9a07e624f81dd8a7e07720f8cdf10a7e37d20f2c5d10b5e028425c8ed4833f17342e285d1033e3f247e98f9d0766181c2cb419f8b9a17142e8849f033e07767e584cd23ca0ed46b6419f8cc2127c2e685d1076614fc7cf8607180d04562e880230b9e3ec2011c5cf0b9a17142d78613022a067c01181191faa071e59e80a114e1008e08a85cd0b5e17142e7819f004604647f080a109723bc2011c1150b9a) (q (ReplayFast.packedGroup 6 0x11d20f8c00d074907a6006877483cb00343f941df801a2ac20eec00d0919075e0068c0683a700341e541d1801a289a0b1c00d02c5072e006883e838f003462a41c3801a32f20dfc00d06bd06e60068c7e836b00348ec41b3801a165a0d6c00d15b104ee006813a8353003449341a5801a1bf20d1c00d0729068600690f48317003456d4185801a47420c0c00d221105fe0068ade82f7003440d4171801a1be20b3c00d2191059600683e682bb00341f44157801a1bfa0aac00d0e01054e0068622829f00340e1400b801609c40a7414b801a18ea0a1c5351f3100a61bd8217005104d62db823e825f003451c411b8cc6035600680d4822f002c0888271045605941a58167058607a416f889504a1044e1118fb2814f029c7d6842f1f65029e219842d1f790226044835306aa029c72a83511f4623f40898876821f03e47934101801a250207dc00d223903c6006913281cb00345d540b1857a22845c44033801a02c40ea80e501e20d5c1a9814d06f200ca078c00d06ae117c73040e5801a0d5c1aa845f1fe5035e7c889af1f3d02fe00685a6815b00348dc409b801a2d7a043c6f510220d2c28584c30b0e164c29480c305990216006809a800719ac00180851ca9000e05f800100361fec07d85cb034a000c2dd8447015a1934280847b07aa0e0465f88d3010e09ac0728aec815b24f44b086d4810b003404285850172098c00f4085801a02e400f8001017e0d5c07885b7047e040451390c90b4e34ac69c8d352296309c38980d71a52058c3ba8191075a02b40068357017e08fc69a80011a5634b4042842b0462188c1f0831e81af0004695820d01ae34b2080c00101e202e400f81bf0202065c585810f0cc639ea087ca43041a1314087825b0ee6052c13e8781037643644648374821f25342a841018cc634e205fc0bf1caa006c18280bf052e395207dc01b01e2238456340bf91ea003405c801f017e197c37c912303f63a7a078c00d000203ec72a80b90162007c72e810f01e212cc52185bd098a0402087c00d01f6395400080b11cba02e400f810f1cb62c2c693410f801a03ec72a80b9003e02c417e8d271cd6198c51340fb93ee006a078c00d0172007c0588e5b13be398a05fc0f1017e006c0128e5681e302e40228e56817f02fc743801d001a011472b80b9003e02fc7438001026a043c2d78adf01e21e1c8af80fb1cd1043e00680bf1d0e00040228e57026a02e400f8e7906a62b7c3c3915f01e239a48f88dd1148a3a4c30780fb92c634da078c00d008a02c472b40bf801a02fc74d8e79026a169c8b991c31a6e21ac2438882817f05ec73c80bf0172395c234800d1d5a0d7c8b9817b090230946118d37076a18ec4358c072372159c22d84c90a8613aa05fc00d0036395c00f8a271a6d02ee006814d23aa448c33686f8812b0034165825704b2096c13e867b0dc225f202bc00d00ad016e04f82a3003501164bc801a806b003c04f40298052091445d4029952e204c45d400d801a00a42fe805b006a011425c8ed08053003402d802918320206036805f82aa06843fd8844806b00d4036404580be011201ac03502ae1fec0ef405f80b625e40364045801a00a402d85fd183203bc0508fc10cd6050c07882b5100633042b286d70bda03ec4b88328801b0034014805b100614ac09785fd00be27f40228aa30e9e065c012811b04ee39d42b281850dae089481b8a8f1c010116014800d00b6000452a80f1025e09bc74185fd00be27f43a7819700ba043c47a8185036a419c80f90650aca0f5c82e82c10dae08943b08969160d00360148095001a0ac482a809500520034158805b00be02840408efa801b2a7c00680a102b9003605c8029012a016c0b4800d023602fc11380bb00b605a40148227025e17f402f89fd23860d548f888a507fe01141b286cb093a07840d5881104b60afc675813d03ea0b843b640bf805202fc02d400d8052025402d800d017f0234137400d817200a402d8169044e02ec014805b0822003448381170faa1c8c2b98420812b009404a805b005204bc2fe805f13fa2a8c55e4095825e00a402d85fd00be27f45518081004a3bb2040c12f0bfa062a02fc0b90052016c57180ef003d016e303802907120ac4625805f00b602fc7cc405b825e0ed402f805b0712171401483550bfa27947cc901101721a040cb8b0b0ed6236c156405f80b60e2401485fd0c42000c00d405b80b600a41c482b11895016e803805b1f3202e4340812f077a0e2401485fd00be008c012867d1546094c0a9405f80b63e6405c8681004a277c33e405b828e0e22015c979013d00a66058371005600a402d823702e1016e30280b9181600ac014805b02d60004050907080b7181405c8683025e302c1b8802b0052010448185fd12a61bc415b89fd1c1e07d4580817f0102017c08e82da8057016c0b8802b0302302c1b8806d0b8208640d1402b80b6302c1b881710056186c481402b86e2302c02d812f076a05c4036898d042217443028e0f010200ac3e681a90322069401690790e9e209404a41a986e2302c10884ae805701b4007812f0e961d4c878836304e200aa0b8c6051f75016e012818102e2016c4814171825e0ed405c8683032e302c1b885fd06f627f40ea91730e9e2e6c435802f04fa131407087a080b704bc0128181076a02e434181970352) (ReplayFast.packedGroup 6 0x2e040805f001201dc005806f003e013c0f381e103aa05fc3c3814d04b60ad416e81ed04a901be02f80690faa1494040804f03ce075400580090002183c43482d10af2043c02c806f02fe01de0288b3280df12ac0028787029a096c4d4869080d301bc02f404f8012145430781cf00d2013c037c40d00ee200a034c069013a01ba02fc05f01023f0202fc0bd0902017c04f40bd81420ad41718ed081771acc12d812e815f23d47e740a78ee23f3a04cc01111ba45fc2cd84b5125a14ac17d89a90ffe05b41fc4093800a039a048c0b91d79022605c8fba810f015400f408386aa020a03fc63117ca4702038c60f14fd0186030859c80cf183c0424061822a007a029c60f017a29fc253402380461762028c4b700a209d439580c0809b2adc663854f0121012e00b801a807f395425a917f092e131428981a2806f43dc4df40338c86143c5694005822e0824002803300020d2401b8fbb0232009479d8fd7161a3f9201bc295006700cc171810919462a643b681e103ce0c8453b813c806700cc098803704da040c061834e8067001410480530066021c01f8119057a045c37a81110012096c038806100ce012c02681d507fe05fc05f87872386053446b83651e6d01c612d803f02320af408b86f5003e01c4651817f0f0e3f740a681d50ff2030c1ff81ab093a0612038c26d04ce00fc08c82bd05be04f411683ff00e201ee0e88d8280e33f7410c8ffe807f0444004803f1946040c08282df0a5e00cc0438267049e04f411682250d8e03ac06d40338dea09d4019406199460b7c088810502060024133813d045a286c049856d10fe01ea01fc03f00661bd201fc6f504ce09b4067803f03b204f201fc6f5007e1b2c03081ab04ea1fe420984c30b12033c283850902220024363849d04120cd4124824d0bf61fc433b86bb16663e9c7d881a91f8900fe03081ab093a082413a826d04b6001408b800903aa07bc01f822d0486091c294857707fe130c2c085090bf601c40038063991e007a030c0c30de9014e7dd81191fe900fe08881050246207c08b81d5059604440828209003e00fc12d8f992286053a01fc6f501860d2a01bc0050412045c08880251f7610440294005806e00141a5811104aa278c49b82b9027900de002834b001200dc1ab87b0806f0f7c0028811045a155401b8909044e32dc299858b083100de002803384aa03241a540058222099c1368937027a08b401b80eb022201840828123041200cc1338275006e02bc04c83df021201840888105103e093c08e826d0bc60b2c19a8fcf022e0024063881d018604948f885b10b6616b427980050b26114401f80630ca608f4320406388de17c466d86d4807f0f7c2288e55068e3f0435e80d70e4a063c7e6400589e616b42d985b1003e0cd41ff825b027e107c23684770096075401f82430c8217d404480bb000901861ff83df0132144c2f680cb0ac215dc2ba8ca3049e03441ef80990212082401982751f9e096c08b8111001203b4451881d003e05743ee87db0eae448c03089e10095018672a83df00fe13d4053806100c60c3408f81130b4a1ddc3bd89af0cc21eb443783b7050a1c6456240d187be0264065858b0a9e1062065c54f0a65026601b80af0012032c588403784da099c0888037126e04f411683ff001206ac25884b506ae1274104803304b60f7c08b84190132012c0ea8563003e01c68ea8fa6806f06ac1ef8037021209b408b855501d21fe201bc1ab07be01c4068826d04ce04440048131097600dc09f81270342041416f8573027a024c50d823b00f5034613a826d04ce044426189370b3204f420c822c80e30f7c08481ab04ea09b408b811100e2130c068805380a603a611681ee81a306ac0888373082a04fc0928ca3020a093c18480da80e30f7c0d581110012166425d841905dd00ce1ef8111004a034408480e913c624dc115826704ea04f41168033035615542618599083100ce068811907be0424074822b04ea04444f1893704ce04f415e822d07fe00cc2898180806700cc01289e3022224dc133813d0d9602640758009103a0f5408c810904ea286c15e8117003e0934124822d013a207c082824f024a030c22891f10b6216cc2d686410bea11bc39a81d100e100ce4f18111126e099c09e822d07fe096c0848117045e153c019422f87fe04440128109022e10642c585330067041409180c3003e00cc8f8422d82220024116422b822224dc4f1800904aa0d2c15c813d045608b602682450ff108ae08880250212089c08288110a9a0d2c28584c3093a04641ff88a117120612113c8f904a9068640f8ca30aee14cc2a680c30355042608882e30212328c2bb85330a9a153c40887f904da078415440e9804a034408c81171e6e0a4c07440d1804a046408b834911ea034479b817501d307446ba40d180122c4406881ab0197032c24b40d180122c44088849d09560344088893713c61b7447a80090a2614b40d0813f07fe013404c81b1027a0b041338289133203a4164407380023eec03982268413045c104801a844f00047f28b0d1e75088e0838fce843f100400d421b84ea239a10cc49f0309085624f86610309084e1d981b283f70d54193400d801a07ea108c00d04d1060e0068182841f003412e4145801a0512106c00d19e506be00681ae8407003458441f9801a)))) (q (q (ReplayFast.packedGroup 6 0x40f200dc031003601f43ec803100063f7200dc00300620124025829900361974809401b800600c400d8049009605a40b887bb009e01b42f98d80809f0a640b8880b0062404c36180950d4a29d48e0404b91ea00c4808404980623f7401880251f31006e0189006800701cc018801b0172012c0018df31f3225fc7e781ff1add000e1ab804f0006012407988a8809f0a64018808112ce013c8b98df9202606e44bf901081030a6470f90a512fe0204851404f92ce10cc0fe87d1038e434c613892b0dde0832025c01b017201cc0188357200e426c70d8fc500920a6400187c9213d006e03980310096006c80381191f8a0a6484f804f1b65006e07c80970036020c459409793be18d47e8804f1add020e1d98083012e12243c385a1127d025e14c80311afe36fc6a482d502f9020e2988178809700c4025900f162a3fd2025c0730106012c00d8097013a426c17f8db2813b02dc459409786ae0f8a041c1191f763f3405b8fc48103197402b4027852e096416588d10ba225e407c81db004e06d203cc261094a1d1c3d4407380e606c401890130cc601de01880d51afd01ce08c807300f2084403b80be80f301cc0df40778cbe01dc14c863504be0d3449240779f0e3f444fb84d080e745cc8e187690ec601cc4ff8db280e704646b7407187e620640f8406d80623e6c14c901680d7198c7f140658cc6361202fc00f1841012600b8ac2807b198c8094037806201ca019c119025637ca018c8f50062120400580b907be012459e8a79007a000c03283570ac6148c0198425073e131401b404980e2002c032803107be01dc012825f02be137a01ec07100da0194005803107be00f403b802511ea097c02f9044807b019401e8031001601ac0fc878722be012403c89f3073101e6005803d2262012601883df04be01c40058357004a012203bc07100da002c01288f5208101c60058065007a01b4018835700e207440fc81d3000623d42b18d1e80e323d403b406d806200f4032806d03f2000c05f910b0016120405c83df00e229e426f81d101020d5c8728b65084a01e40128d8e80f3005400580b90c1a0dec10b86e308ce01e2036c0810062002c1ef866904be01b2040c0810cd201de032803d00162c2c03b40818016019401e803106ae07440fc81d3055e000a038c065006201c40fc8437000501c6005807100ca00f4585866900ef00c41ef825f03d501c6334800b004a106c0af8065007a00c400581d1086e07e4694406f9a72158c690406580ca000403788f5060501be005803d000207446cb406581b200c202ec1bb04b609f40a681cd01c901260af813504f500f600580b90062000402480f9004a23d47a48f630cbe02fc885803d1bc60d0c0e180910a260b8c05a4049801602e400f82a3001602e4000804900620d5c6f1805d23160c440e980251e910176000800b01720124018848107be2cf453c801f0a46183410b86e306f616a402e8641084a29ac32f81b6809300c400580b907be007c55482dd0c1a085c371837b007a012402e825f0751017612381f2809300f400580b900b20d5c47a848100620f7c59e8a79231608fc0248f551aa63d5c1078f4e8093002c05c80310092035402b8d5a8093198c0f58def076a09e201ec00b01720122019c217133600541df80328063002c05c803100ca00f400f80ef01f100f60058025001600c4032860f00ba19cc28982b5059601bc077866b007e05fc32b8db3010600f40bd83a3017e06b40d281570e0a1c1c6c68bb31b7e02ac0b183b1075e1c5438b8193032a160a037c0650c1e01740bd803f074618d415a82cb0c1e19cc28981551b7e1c4c6dd405d80ca01bc02e863500df23d40328031001601bc03881ea80df002c47a806d804a057a032c00b017201947b5400d82fe1e1c00640659b4623d4005806503a10166012800a80630004018800b01723d6447a904f0cbe07446c9403191ea01b4307803100ba016432f803f0002365a02cc00120da198c01f8d9a80630ad4165860f0ce6144c000803120d247040d8906c80630ad4165860f0ce6144c018866b0002197c01f805900023662018c2b50596183c339851300160004018865f03a2366402cd1c11b3900c615a86ad00620162036c00b0172070201fc03f001501ae21687d70fca205453a89be80bf08041f68a7509dd00fe0b88965013500c62cc88030a4a025c102843b115d00a6307800b0cc602fc055816722fa01fc37d8425070e2adc48986a507fe09fc4038184803b1aac18c86d30d3d002e00e897900150076036800b803a28b400e818d007e002c050805e803b00fc417806b00de2a6c018801d070a043c014801e80df00140358a9b1bb901ae7e781410cc200740058fbb0a3a02940c180a11caa017c0ee800b1f7600742158425002a2a5c48482171f51017e07b816b1da500767d8801d001601ac02f84e1014200fa02fc00b1f7624247d382e300be002c7dd803f0a3a04ec053403f807e3f02035cfb10442031201fc03f00d300047d8403f80d200fc7d34037806e0e4201fc00b1f762ad401f40699ade035432f80ae80bf001460e404f8cc60512005c08100be002c04c80010c1e23d47e7865f017e3e9c7d88aa31add002e002805f0a2a013c0f081e700d22adc035806f0016138c1e380a900ee036c322829080ef1f5429589391081) (q (ReplayFast.packedGroup 6 0x1c0048013004200ac05080228057225c01282e31552363a011c001017205a442c80df004500a623181808043066c00bc0070012005c01080050215008633280b90041009e4f480f8804313340c5801d8142001448640178002001c00480130cca02e400b8d93099a062c050890d00370b8c04940178caa12546894013802604646bb86551af1004e08c812c8013046405c800700aa36146d38667001216c42d981f6801300946c881e500dd001e00380090232004c6c283970481004e0008db080130d540048c3d1ae50026000809f1ae5001e00980070036007400b81fb0002027c266866500123f3c0dc821522e644fc1ff8391185610945ee40098002027c00583550392043c0b390d31aca43943b880091a1e0b2c0f840178002005c6b5401d800235a400bc09f052e005a00dc0130232006c6bb8001003a199408a860f1b321c4c0b38c2722fa0084212807f0fc614840fa86f11a8500868c38ab70a260ffc203821505961dc46cd401d8002365200dc0010232004c00d8d7b0002001c009801b0172176c1aa811500c236b40298029037e1c4c0b3851322e61d5461391870faa2a4c2b18397084a0ffc68b8d4502a603d428d8517026e00ea00dc00106b20d5433284cd003602fc8b98391084a461c55b85630266013200dc1191afd004e00980250026006c0008d8a8037006c05083971a81006e08c8d74802700041aa8a9d1ace30f404f40078026006c0fd801d000e36440128d72800f0f7c0038d6f023206640cd8001033a199405f917302fe1e1c26680f1072207d4212814903aa33840508a971a7d00760008013003600740108d69042635aa010c0010026006c00e8119004235dc6bd80cd03650086000801300360f7c0fd8007003a183c0108d9500a60212010c001022a0664332821302fe36643c383970292350c0ea8521007219c200ec0011b3a36c46b981191b0a199c033401b8002017c04f40138002004c6be8da9072e21d2009c119038a35b40008034802300047ff40038056000600188f5000200c408c90108007000400d8031009e0464000c01111ea3f3c0d8801100063eec0098e5500023ec40d78fd0800706c4008801d0006171430584271f9e00840008fb11f4e3f4432e8026804322f400ec021003a00447d388b51f9e197c00880131caa00047d8800303f204847dd4021803a006c00880011f623e9c7e28fd1116a3f3c32e81710f7617cc6b7401d802200047d8801b0022004c0188f991f8a015c24487870e7e01c46f9800900a23f3c32e866b1fa1006e009801f0c5606c400880b9034e3f3c0008fb11f4e3f4432e80d51add004e15180310002006c6fc8feb002601cc7ee4013804a004a00dc1190027006c00980111e5e0a8c0188f99003a00cc7d3401d802222d47e7865f0022006c01880131e5e00047d88f991ade023c45e8fc4803700441518fbb013200440008fb11be601cc7d3401380361704009833f096a006e15180110006006c7dd85690c1621a4224852b0a4a14c4211847708f206c41518003006222bc52f821d04160c8c09e863d04d625ec2d485c504ae05dc3e7816080370a8c00880310002069c7e78f991f6235bc6f98fa7076a011c0ef81b90a2618bc7e84011828e000e001801b04b2095400885cb0041004601e801b04b20044001803106ae0074308804901ba092c48f8851098a03e40328119006e01144d3804b02e90126018803d0c22006c12a8011009222d413980f900d2046402d804b1ae901a60088049116a3f447d3811b1add012601e8011009201a47dd8fcf1f9a3f447d38d6f0856080a034c0110062046402280691076137a034c0311fe90196008803d1f763f3c32f89a71f9900f600d889f0079016e05c8119006222d4001801b04b2037400880f9161601ac0e8403d807a18d402d8011023202e407c8031107601ea02dc011023202e407c8031009f197c0e88d7e808b00c4807403d80360964001803d0cbe198c7e780dd1fa100f601e8003117a3e9a01ec011004f05146b74017802e1ca200dc635008a0124018801b0232004407c827d0006009c0e880fb0322013c0f483ad013620a40bd884b1b0a00f46c0404f806235d201ec9130e260e1c35386e502a5009e018801b023200f200dc01b004e006c6b7801b0022013c0ff80ae809f012400d8fa680970464008800300620d5c027804b16162204032404f80ee0042025c119002200c458588b6806f00c408c80371fad012645e8002808b18b4001402780623e62010c21f04ca0622008c011003727fc0014011806200047f5811900d1000e00d804500060004831801b0022000c010807500360a640088003004e000c00080490a46412a024c0011df5008614c80b30042144c013c001004e470416a8efa804f00048334021859e234200dc0110232000c0344011800600040188fea8007000c0228020800700840018357002220da001c0210036000c024805b004d01264bc8020804f009c70040218006012c7d380490b82004c025804f00420cfc12d849d1f8a072c31a8fd080930124025806d1f76000c5308fa680db000c00d804f009603e401881bd0cbe448c0b390d300da050c196807d10ca35ba03ecfa5125a3b3a036c0030096081c7d3404f8006012c7e788b51f4d012e08c801a8093012402580251f99012e17c80498006) (ReplayFast.packedGroup 5 0x23400f8667007d0066000800b0032008c18e81d08047004401140198002004400a800b0172007c00c80411eee24746f280251ece101401483ad07823dcc55f842502ca1f6c8a5910b21e2059c2af83650452086c7bd40298002004400a800b017200947b3801f123a3794000800b0172077c0568ce5031a08a2012c011002a002c05c808d003d0046000800b017200940088f74804b009400883b50016065c0148aad02962bd43e687d70a861d2c891915f005e056c0a4817309ee0a9c33782e900f100a60058025002200b41da802b06c2150c04d878102b619bc0cb81e3005e1d3c3a5878f0f9a2f4c0b9838f060e0a9435084ed0ace00a2016c3b500160044012802b06c2065c86c874d216e0e3c4e8802f005a05cc26284ed0ace038413e8031109e1d74071403180021e84608402b832e0ed43e187cb238643643a690b70f0e02fc1c7802f02e6056c0a4866f09da159c15386a105d2133c3d98260804b00441da800b004a10d40cb81d711060d743e185670e9a42dc0178bd302e613c415383070d4200a6267828323622012012c0010022028c0054011876a00440eb8011076a123c8f2401189160ed42438100801300a40158107005202e400880090cc200947e74009805202e401880150056002401980cd076a0a046b24033805202e40188015002200240198fcf053206cc80c4033893e075a014c00100620054008800906b200a46a883b50066235c7a2866103ad00ce0188015001200a46a883b5002222840d98f468063000c018802b0052018a015c029001e3d02012c299002227dc15040098052002479b80b900063e3a004c009004a02e401580331ca900ae4bc8025800200a40154009800200940148009008500ce0148087006302e47cc402b804a010a006c0010282027c0068020805300a400080b0805335fc0008141013e0744010c02b005200846f9402b8056002c7cc402b8c3e199c014c0011f81008e07f80148043001441740158002008400a809f1f61008605c89791f61005608c8001002a02e479c8d771fce005e33381d0802b002c012800120aa199c00a800b0172005c050800502d603dc77e401786aa00542b1860f001602e400f803f11d2042a00ac015002e382401088e90042002c05c80231eb20b8c20282150251008e005866703a207946c940218002008430c866702ce452c0e188a68043002c05c8a0d0c1e199c01f810a802f000482a401580024074005866701723d2400a901b0c1e00fc6c3401580024074333851d002a3b9400280291bf500560008684801300540454007800e0022009c001094d00260008daa800f001c00b819f002e))) (q (ReplayFast.packedGroup 3 0x742009c001000e40ba008c0a1000e002400580b902d603dc777400d8012002c0b780078012004400386670002001c00988a10615001e0008dab001602e4003801f02e2448c0c3860f0c1a08d4005805d1299001e000800b0172003408a808d002a001c07c828b0272075405d400d8016003400b80071b46028424a911b1a19005e000800b01720104050801b0219003648e800b01720054006802714a10036005800d01720072008c009001602e401180111ed6002c00b80188023002c00c80170002002c00c8011002a02e400f891d06b60854050809105c625343b8917904520792011c00b0032004400a80b90c1e) (q (ReplayFast.packedGroup 2 0x5400680090172075c1da8d6e801b002400780b9093e088a002c001000a002e05c8fc0800b02e4417800502b2034c45440098002001c04f8f2e800f04640048059001a004c004800b000e02e400880171ea100460008007205e00243b882e30021004e0048007002623a40a8401780020024005800710a6) (ReplayFast.packedGroup 1 0x1c0018021000218ac0044001801225e4000800901723e9a000c009000a0004005400580120014044866701fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37099 : (runProg 6 (evenMask 217) (s37099,get4 s37099 0) p37099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 53] [15] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h61 h68 h69 h74 h75 h89 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u61 Z3105 61)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s37099 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3719,Z7669,(R u65 Z19 65)⟩,⟨Z1167,Z5379,Z1167,Z1167⟩,⟨Z1925,Z6130,Z1925,Z1925⟩,⟨(R u49 Z2693 49),(R (R Z6996 u54 54) u118 118),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z354,Z4620,(R (R Z7809 u54 54) u118 118),Z354⟩,⟨Z1378,Z5561,Z1378,Z1378⟩,⟨Z2083,Z6422,Z2083,Z2083⟩,⟨Z2988,Z7139,Z2988,Z2988⟩⟩,⟨⟨Z660,Z4853,Z660,Z660⟩,⟨(R u96 Z1561 96),Z5750,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2273 112),(R (R Z6680 u54 54) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u61 Z3131 61),Z7459,(R u61 Z3131 61),(R u61 Z3131 61)⟩⟩,⟨⟨Z972,Z5198,Z972,Z972⟩,⟨Z1762,Z5870,Z1762,Z1762⟩,⟨(R u112 Z2437 112),(R Z6825 u68 68),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3489,Z7555,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z158,Z3793,Z7737,Z158⟩,⟨Z1196,Z5410,Z1196,Z1196⟩,⟨(R Z1975 u118 118),Z6156,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2807,(R (R Z7028 u54 54) u118 118),Z2807,Z2807⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4752,Z7840,(R u9 (R u1 Z424 1) 9)⟩,⟨(R u75 Z1405 75),Z5583,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2150,(R (R Z6473 u54 54) u118 118),Z2150,Z2150⟩,⟨Z3015,Z7159,Z3015,Z3015⟩⟩,⟨⟨(R Z749 u11 11),Z4902,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1606 96),Z5783,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u61 Z2314 61),(R Z6729 u68 68),(R u61 Z2314 61),(R u61 Z2314 61)⟩,⟨(R Z3261 u125 125),Z7486,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z1016,Z5262,Z1016,Z1016⟩,⟨Z1810,(R Z5990 u68 68),Z1810,Z1810⟩,⟨(R u112 Z2485 112),(R Z6857 u68 68),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3531,Z7588,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z285,Z3832,Z7763,Z285⟩,⟨(R u96 Z1236 96),Z5479,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2015,Z6322,Z2015,Z2015⟩,⟨Z2836,Z7087,Z2836,Z2836⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4775,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1452 96),Z5681,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2182 74),Z6564,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3052,Z7408,Z3052,Z3052⟩⟩,⟨⟨Z883,Z5059,Z883,Z883⟩,⟨(R u96 Z1651 96),Z5826,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2350 48),(R Z6783 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3331,(R (R Z7507 u54 54) u118 118),Z3331,Z3331⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5303,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1834,(R Z6024 u68 68),Z1834,Z1834⟩,⟨(R u113 Z2558 113),(R Z6881 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3632,(R (R Z7613 u54 54) u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3869,Z7785,(R (R Z322 u3 3) u5 5)⟩,⟨(R (R Z1330 u10 10) u25 25),Z5526,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u48 Z2041 48),Z6366,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u49 Z2901 49),Z7111,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z565,Z4807,Z565,Z565⟩,⟨Z1506,Z5726,Z1506,Z1506⟩,⟨(R u75 Z2230 75),Z6616,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u61 Z3109 61),Z7430,(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩,⟨⟨(R Z931 u81 81),Z5144,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5853,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2401,(R Z6803 u68 68),Z2401,Z2401⟩,⟨Z3397,Z7535,Z3397,Z3397⟩⟩,⟨⟨Z1124,Z5353,Z1124,Z1124⟩,⟨Z1873,(R (R Z6082 u54 54) u118 118),Z1873,Z1873⟩,⟨Z2647,Z6949,Z2647,Z2647⟩,⟨Z3666,Z7649,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3759,Z7674,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1180,Z5389,Z1180,Z1180⟩,⟨(R Z1950 u54 54),Z6137,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u49 Z2700 49),(R (R Z7004 u54 54) u118 118),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z360,Z4708,Z7819,Z360⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5565,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u9 Z2090 9),(R (R Z6432 u54 54) u118 118),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z2994 u121 121),Z7143,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4859,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1578 32),Z5764,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2280 112),Z6704,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3184 u54 54),Z7470,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R Z984 u81 81),Z5225,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5938,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2473 112),(R Z6840 u68 68),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3498,Z7561,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3820,Z7744,(R (R Z162 u2 2) u3 3)⟩,⟨Z1200,Z5415,Z1200,Z1200⟩,⟨Z1988,Z6162,Z1988,Z1988⟩,⟨(R Z2813 u51 51),Z7034,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R u74 Z498 74),Z4758,Z7849,(R u74 Z498 74)⟩,⟨(R u32 Z1420 32),Z5597,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2164,Z6478,Z2164,Z2164⟩,⟨(R Z3023 u51 51),(R (R Z7165 u54 54) u118 118),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R u75 Z767 75),Z4916,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u32 Z1629 32),Z5787,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2330,(R Z6738 u68 68),Z2330,Z2330⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7493,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1024,Z5266,Z1024,Z1024⟩,⟨Z1815,(R Z5996 u68 68),Z1815,Z1815⟩,⟨(R u113 Z2506 113),(R Z6863 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3569,Z7593,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z293,Z3854,Z7770,Z293⟩,⟨(R u96 Z1244 96),Z5487,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2019,(R (R Z6330 u54 54) u118 118),Z2019,Z2019⟩,⟨Z2840,Z7091,Z2840,Z2840⟩⟩,⟨⟨(R u75 Z546 75),Z4780,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨Z1463,Z5698,Z1463,Z1463⟩,⟨Z2197,Z6578,Z2197,Z2197⟩,⟨Z3075,Z7414,Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5072,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1655 96),Z5830,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z6788 u54 54) u68 68) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3339,Z7522,Z3339,Z3339⟩⟩,⟨⟨Z1077,Z5309,Z1077,Z1077⟩,⟨Z1847,Z6048,Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z6892,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3639,Z7620,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z332,Z3874,Z7791,Z332⟩,⟨(R u89 Z1337 89),Z5536,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2048 48),Z6374,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2946,Z7115,Z2946,Z2946⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4815,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u32 Z1530 32),Z5731,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u75 Z2235 75),(R (R Z6634 u54 54) u118 118),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u61 Z3114 61),Z7446,(R u61 Z3114 61),(R u61 Z3114 61)⟩⟩,⟨⟨Z936,Z5148,Z936,Z936⟩,⟨Z1750,Z5857,Z1750,Z1750⟩,⟨(R u48 Z2408 48),(R Z6809 u68 68),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3436,Z7540,Z3436,Z3436⟩⟩,⟨⟨Z1133,Z5362,Z1133,Z1133⟩,⟨(R (R Z1896 u5 5) u33 33),Z6089,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2664,(R (R Z6954 u54 54) u118 118),Z2664,Z2664⟩,⟨Z3675,Z7654,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3763,(R (R Z7679 u54 54) u118 118),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1187,Z5394,Z1187,Z1187⟩,⟨Z1957,Z6143,Z1957,Z1957⟩,⟨(R (R Z2731 u118 118) u125 125),Z7016,(R (R Z2731 u118 118) u125 125),(R (R Z2731 u118 118) u125 125)⟩⟩,⟨⟨Z379,Z4732,(R (R Z7824 u54 54) u118 118),Z379⟩,⟨(R u75 Z1396 75),Z5574,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R Z2104 u33 33),Z6442,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2998,Z7148,Z2998,Z2998⟩⟩,⟨⟨(R u74 Z702 74),Z4868,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1582 32),Z5774,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2287 112),(R Z6721 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3211,Z7475,Z3211,Z3211⟩⟩,⟨⟨Z989,Z5231,Z989,Z989⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z5960 u68 68),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2477 112),(R Z6846 u68 68),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3506,Z7569,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z247,Z3824,Z7750,Z247⟩,⟨(R u32 Z1215 32),Z5422,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1994,Z6298,Z1994,Z1994⟩,⟨Z2822,(R (R Z7077 u54 54) u118 118),Z2822,Z2822⟩⟩,⟨⟨(R u74 Z502 74),Z4767,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u32 Z1431 32),Z5658,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2169 74),Z6488,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3035,Z7399,Z3035,Z3035⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4932,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1643 96),Z5811,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2339,(R Z6742 u68 68),Z2339,Z2339⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7497,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z1038 u68 68),Z5274,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1820,(R Z6008 u68 68),Z1820,Z1820⟩,⟨(R u113 Z2513 113),(R Z6867 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3579,(R (R Z7600 u54 54) u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3859,Z7774,(R Z297 u69 69)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5505,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2025,Z6340,Z2025,Z2025⟩,⟨Z2872,Z7099,Z2872,Z2872⟩⟩,⟨⟨(R u75 Z556 75),Z4785,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u61 Z1481 61),Z5704,(R u61 Z1481 61),(R u61 Z1481 61)⟩,⟨Z2217,Z6588,Z2217,Z2217⟩,⟨Z3086,(R (R Z7418 u54 54) u118 118),Z3086,Z3086⟩⟩,⟨⟨Z921,Z5103,Z921,Z921⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5834,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2377 112),(R Z6794 u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3359,(R (R Z7526 u54 54) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5332,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1858,Z6062,Z1858,Z1858⟩,⟨(R u113 Z2614 113),Z6898,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3645,(R (R Z7625 u54 54) u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z345,Z3886,(R (R Z7798 u54 54) u118 118),Z345⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5540,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u112 Z2064 112),Z6396,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2958,Z7130,Z2958,Z2958⟩⟩,⟨⟨Z621,Z4822,Z621,Z621⟩,⟨(R u96 Z1546 96),Z5742,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2249 48),Z6648,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u61 Z3119 61),Z7450,(R u61 Z3119 61),(R u61 Z3119 61)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5178,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1754,Z5861,Z1754,Z1754⟩,⟨(R u112 Z2428 112),(R Z6814 u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3454,Z7544,Z3454,Z3454⟩⟩,⟨⟨(R Z1145 u118 118),Z5370,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1905,Z6113,Z1905,Z1905⟩,⟨Z2675,Z6965,Z2675,Z2675⟩,⟨Z3699,Z7658,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3769,Z7685,(R u65 Z127 65)⟩,⟨Z1192,Z5405,Z1192,Z1192⟩,⟨(R Z1971 u118 118),(R (R Z6149 u54 54) u118 118),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2791,Z7020,Z2791,Z2791⟩⟩,⟨⟨Z395,Z4739,Z7830,Z395⟩,⟨(R u89 Z1401 89),Z5579,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6460,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3005,(R (R Z7153 u54 54) u118 118),Z3005,Z3005⟩⟩,⟨⟨(R u74 Z714 74),Z4877,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1602 96),Z5778,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u61 Z2309 61),(R Z6725 u68 68),(R u61 Z2309 61),(R u61 Z2309 61)⟩,⟨Z3236,(R (R Z7480 u54 54) u118 118),Z3236,Z3236⟩⟩,⟨⟨Z993,Z5248,Z993,Z993⟩,⟨Z1799,(R Z5978 u68 68),Z1799,Z1799⟩,⟨(R u112 Z2481 112),(R Z6852 u68 68),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3521,(R (R Z7573 u54 54) u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z267,Z3828,Z7755,Z267⟩,⟨(R u32 Z1221 32),Z5459,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2006,Z6314,Z2006,Z2006⟩,⟨Z2832,Z7082,Z2832,Z2832⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4771,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1445 96),Z5669,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2176,Z6546,Z2176,Z2176⟩,⟨(R Z3047 u121 121),Z7404,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5001,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1647 96),Z5816,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2345 u125 125),(R Z6746 u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3320,Z7503,Z3320,Z3320⟩⟩,⟨⟨Z1042,Z5288,Z1042,Z1042⟩,⟨Z1826,(R Z6014 u68 68),Z1826,Z1826⟩,⟨(R u113 Z2551 113),(R Z6872 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3616,Z7606,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z309,Z3863,Z7779,Z309⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5513,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2029,Z6352,Z2029,Z2029⟩,⟨Z2891,Z7105,Z2891,Z2891⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4799,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u89 Z1498 89),Z5712,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2226,Z6604,Z2226,Z2226⟩,⟨Z3104,Z7424,Z3104,Z3104⟩⟩,⟨⟨Z925,Z5109,Z925,Z925⟩,⟨Z1712,Z5844,Z1712,Z1712⟩,⟨(R u112 Z2387 112),(R Z6799 u68 68),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3385,Z7531,Z3385,Z3385⟩⟩,⟨⟨Z1100,Z5337,Z1100,Z1100⟩,⟨(R Z1868 u68 68),Z6074,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2626,(R (R Z6941 u54 54) u118 118),Z2626,Z2626⟩,⟨Z3660,Z7645,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4416,(R (R Z7803 u54 54) u118 118),(R Z349 u69 69)⟩,⟨(R u74 Z1350 74),Z5548,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2071 112),Z6412,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2967 u50 50),Z7134,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R u9 Z630 9),Z4839,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1556 96),Z5746,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2259 48),Z6664,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u61 Z3125 61),Z7455,(R u61 Z3125 61),(R u61 Z3125 61)⟩⟩,⟨⟨Z968,Z5186,Z968,Z968⟩,⟨Z1758,Z5866,Z1758,Z1758⟩,⟨(R u112 Z2432 112),(R Z6821 u68 68),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3464,Z7549,Z3464,Z3464⟩⟩,⟨⟨Z1160,Z5374,Z1160,Z1160⟩,⟨(R Z1920 u69 69),Z6118,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2679,(R (R Z6977 u54 54) u118 118),Z2679,Z2679⟩,⟨Z3708,Z7664,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3722,Z7670,(R u65 Z23 65)⟩,⟨Z1175,Z5380,Z1175,Z1175⟩,⟨Z1929,Z6132,Z1929,Z1929⟩,⟨(R u49 Z2694 49),Z6997,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z356,Z4632,Z7813,Z356⟩,⟨(R (R Z1383 u11 11) u25 25),Z5562,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨Z2084,Z6424,Z2084,Z2084⟩,⟨Z2991,(R (R Z7140 u54 54) u118 118),Z2991,Z2991⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4854,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1575 32),Z5751,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2274 112),(R (R Z6684 u54 54) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3158,(R (R Z7463 u54 54) u118 118),Z3158,Z3158⟩⟩,⟨⟨Z980,Z5205,Z980,Z980⟩,⟨Z1763,Z5871,Z1763,Z1763⟩,⟨(R u48 Z2457 48),(R Z6826 u68 68),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3491,(R (R Z7557 u54 54) u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z159,Z3794,Z7741,Z159⟩,⟨Z1197,Z5411,Z1197,Z1197⟩,⟨(R Z1976 u118 118),Z6157,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2808 u51 51),(R (R Z7029 u54 54) u118 118),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),Z4754,(R (R Z7843 u54 54) u118 118),(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25)⟩,⟨(R u75 Z1406 75),Z5584,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2153,(R (R Z6474 u54 54) u118 118),Z2153,Z2153⟩,⟨Z3018,Z7161,Z3018,Z3018⟩⟩,⟨⟨(R u75 Z761 75),Z4903,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1607 96),Z5784,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u61 Z2315 61),(R Z6733 u68 68),(R u61 Z2315 61),(R u61 Z2315 61)⟩,⟨Z3262,Z7489,Z3262,Z3262⟩⟩,⟨⟨Z1017,Z5263,Z1017,Z1017⟩,⟨Z1811,(R Z5991 u68 68),Z1811,Z1811⟩,⟨(R u112 Z2487 112),(R (R (R Z6858 u54 54) u68 68) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3564,Z7589,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z286,Z3842,Z7764,Z286⟩,⟨(R u96 Z1238 96),Z5480,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2016,Z6323,Z2016,Z2016⟩,⟨Z2837,Z7088,Z2837,Z2837⟩⟩,⟨⟨(R u75 Z543 75),Z4776,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u96 Z1456 96),Z5685,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2183,Z6572,Z2183,Z2183⟩,⟨Z3054,Z7409,Z3054,Z3054⟩⟩,⟨⟨Z894,Z5061,Z894,Z894⟩,⟨(R u96 Z1652 96),Z5827,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2359 48),(R Z6784 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3333,Z7508,Z3333,Z3333⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5304,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1844,Z6030,Z1844,Z1844⟩,⟨(R Z2574 u118 118),Z6887,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3633,Z7614,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3870,(R (R Z7787 u54 54) u118 118),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1333 u10 10),Z5529,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2044 48),Z6368,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u61 (R u49 Z2904 49) 61),Z7112,(R u61 (R u49 Z2904 49) 61),(R u61 (R u49 Z2904 49) 61)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4808,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u89 Z1509 89),Z5727,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u75 Z2231 75),Z6620,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R u61 Z3111 61),Z7432,(R u61 Z3111 61),(R u61 Z3111 61)⟩⟩,⟨⟨(R Z932 u81 81),Z5145,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5854,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2402 48),(R Z6804 u68 68),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3403,Z7536,Z3403,Z3403⟩⟩,⟨⟨Z1126,Z5358,Z1126,Z1126⟩,⟨Z1874,(R (R Z6083 u54 54) u118 118),Z1874,Z1874⟩,⟨Z2648,Z6950,Z2648,Z2648⟩,⟨Z3668,Z7650,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3760,Z7675,(R u65 Z67 65)⟩,⟨Z1184,Z5391,Z1184,Z1184⟩,⟨Z1951,Z6139,Z1951,Z1951⟩,⟨(R u113 Z2719 113),Z7005,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z372,Z4716,Z7820,Z372⟩,⟨(R u89 Z1390 89),Z5571,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u9 Z2093 9),Z6434,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z2995 u121 121),Z7145,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4860,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1579 32),Z5765,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2281 112),(R Z6713 u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3206 u118 118) u125 125),Z7471,(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨(R Z985 u81 81),Z5227,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z5954 u68 68),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2474 112),(R Z6841 u68 68),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3500,Z7562,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3821,Z7746,(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1203 32),Z5416,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1989,Z6164,Z1989,Z1989⟩,⟨Z2815,Z7068,Z2815,Z2815⟩⟩,⟨⟨(R u74 Z499 74),Z4760,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u32 Z1425 32),Z5624,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2166 74),Z6480,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3025 u51 51),Z7168,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R u75 Z768 75),Z4921,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u32 Z1631 32),Z5788,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2332,(R Z6739 u68 68),Z2332,Z2332⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7494,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1030,Z5267,Z1030,Z1030⟩,⟨Z1817,(R Z6000 u68 68),Z1817,Z1817⟩,⟨(R u113 Z2507 113),(R (R (R Z6864 u54 54) u68 68) u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3572,Z7595,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3855,(R (R Z7771 u54 54) u118 118),(R Z294 u69 69)⟩,⟨(R u96 Z1245 96),Z5494,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2021,(R (R Z6332 u54 54) u118 118),Z2021,Z2021⟩,⟨(R Z2864 u54 54),Z7092,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R u75 Z547 75),Z4781,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨Z1466,Z5699,Z1466,Z1466⟩,⟨Z2200,Z6580,Z2200,Z2200⟩,⟨Z3077,Z7415,Z3077,Z3077⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5078,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1656 96),Z5831,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2364 48),(R Z6789 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3351,Z7523,Z3351,Z3351⟩⟩,⟨⟨Z1083,Z5322,Z1083,Z1083⟩,⟨Z1850,Z6050,Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z6895,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3641,Z7621,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z333,Z3875,Z7792,Z333⟩,⟨(R u89 Z1338 89),Z5537,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2050 48),Z6376,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2947,Z7116,Z2947,Z2947⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4816,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1533 32),Z5738,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2236,(R (R Z6636 u54 54) u118 118),Z2236,Z2236⟩,⟨(R u61 Z3115 61),Z7447,(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩,⟨⟨Z941,Z5164,Z941,Z941⟩,⟨Z1751,Z5858,Z1751,Z1751⟩,⟨(R u48 Z2409 48),(R Z6811 u68 68),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3437,(R (R Z7541 u54 54) u118 118),Z3437,Z3437⟩⟩,⟨⟨Z1138,Z5363,Z1138,Z1138⟩,⟨(R (R Z1897 u5 5) u33 33),Z6092,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2668,Z6955,Z2668,Z2668⟩,⟨Z3677,(R (R Z7655 u54 54) u118 118),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3764,(R (R Z7680 u54 54) u118 118),(R u65 Z71 65)⟩,⟨Z1188,Z5396,Z1188,Z1188⟩,⟨Z1959,Z6144,Z1959,Z1959⟩,⟨Z2787,(R (R Z7017 u54 54) u118 118),Z2787,Z2787⟩⟩,⟨⟨Z382,Z4733,(R (R Z7825 u54 54) u118 118),Z382⟩,⟨(R u89 Z1397 89),Z5575,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2110,Z6444,Z2110,Z2110⟩,⟨Z2999,Z7149,Z2999,Z2999⟩⟩,⟨⟨(R u74 Z703 74),Z4870,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1599 96),Z5775,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2295,(R Z6722 u68 68),Z2295,Z2295⟩,⟨(R u61 Z3222 61),Z7476,(R u61 Z3222 61),(R u61 Z3222 61)⟩⟩,⟨⟨Z990,Z5232,Z990,Z990⟩,⟨Z1796,(R Z5970 u68 68),Z1796,Z1796⟩,⟨(R u112 Z2478 112),(R Z6848 u68 68),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3515,Z7570,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z261,Z3825,Z7751,Z261⟩,⟨(R u32 Z1216 32),Z5425,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1996,Z6300,Z1996,Z1996⟩,⟨Z2823,Z7078,Z2823,Z2823⟩⟩,⟨⟨(R u74 Z503 74),Z4768,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1432 32),Z5659,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2170,Z6534,Z2170,Z2170⟩,⟨Z3044,Z7401,Z3044,Z3044⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4967,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1644 96),Z5812,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2342 u125 125),(R (R (R Z6743 u54 54) u68 68) u118 118),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7498,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z1039 u68 68),Z5277,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1821,(R (R (R Z6009 u54 54) u68 68) u118 118),Z1821,Z1821⟩,⟨(R u113 Z2516 113),(R (R (R Z6869 u54 54) u68 68) u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3613,Z7601,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3860,Z7776,(R Z298 u69 69)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5506,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2026,Z6342,Z2026,Z2026⟩,⟨Z2873,Z7100,Z2873,Z2873⟩⟩,⟨⟨(R u75 Z557 75),Z4787,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u61 Z1482 61),Z5706,(R u61 Z1482 61),(R u61 Z1482 61)⟩,⟨Z2218,Z6592,Z2218,Z2218⟩,⟨Z3092,Z7419,Z3092,Z3092⟩⟩,⟨⟨Z922,Z5104,Z922,Z922⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5835,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2378 112),(R Z6796 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3372,Z7527,Z3372,Z3372⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5334,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1865,Z6064,Z1865,Z1865⟩,⟨(R u113 Z2615 113),Z6936,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3647,Z7630,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z346,Z4172,Z7799,Z346⟩,⟨(R u89 Z1342 89),Z5541,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2065 112),Z6402,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2959,Z7131,Z2959,Z2959⟩⟩,⟨⟨Z622,Z4823,Z622,Z622⟩,⟨(R u96 Z1547 96),Z5743,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2253 48),(R (R Z6656 u54 54) u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u61 Z3120 61),Z7451,(R u61 Z3120 61),(R u61 Z3120 61)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5183,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1755,Z5863,Z1755,Z1755⟩,⟨(R u112 Z2429 112),(R Z6816 u68 68),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3460,Z7546,Z3460,Z3460⟩⟩,⟨⟨(R Z1147 u118 118),Z5371,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1911,Z6114,Z1911,Z1911⟩,⟨Z2676,(R (R Z6966 u54 54) u118 118),Z2676,Z2676⟩,⟨Z3701,Z7660,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3771,Z7733,(R u75 (R u65 Z128 65) 75)⟩,⟨Z1193,Z5407,Z1193,Z1193⟩,⟨Z1972,(R (R Z6150 u54 54) u118 118),Z1972,Z1972⟩,⟨Z2795,(R (R Z7022 u54 54) u118 118),Z2795,Z2795⟩⟩,⟨⟨Z403,Z4743,(R (R Z7833 u54 54) u118 118),Z403⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5580,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6466,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3006,Z7155,Z3006,Z3006⟩⟩,⟨⟨Z721,Z4880,Z721,Z721⟩,⟨(R u96 Z1603 96),Z5779,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u61 Z2311 61),(R (R (R Z6726 u54 54) u68 68) u118 118),(R u61 Z2311 61),(R u61 Z2311 61)⟩,⟨Z3254,(R (R Z7481 u54 54) u118 118),Z3254,Z3254⟩⟩,⟨⟨Z999,Z5255,Z999,Z999⟩,⟨Z1800,(R Z5980 u68 68),Z1800,Z1800⟩,⟨(R u112 Z2482 112),(R Z6853 u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3522,Z7574,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3829,Z7757,(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1229 96),Z5462,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2007,Z6316,Z2007,Z2007⟩,⟨Z2833,Z7083,Z2833,Z2833⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4772,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1446 96),Z5671,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2177 74),Z6548,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z3048 u121 121),Z7405,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5007,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1648 96),Z5823,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2346 u125 125),(R Z6779 u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3322,Z7504,Z3322,Z3322⟩⟩,⟨⟨Z1044,Z5289,Z1044,Z1044⟩,⟨Z1827,(R Z6016 u68 68),Z1827,Z1827⟩,⟨(R u113 Z2552 113),(R (R (R Z6874 u54 54) u68 68) u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3617,(R (R Z7607 u54 54) u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z310,Z3864,Z7780,Z310⟩,⟨Z1307,Z5522,Z1307,Z1307⟩,⟨(R u48 Z2032 48),Z6354,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2892 u118 118),Z7108,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4801,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1500,Z5713,Z1500,Z1500⟩,⟨Z2227,Z6608,Z2227,Z2227⟩,⟨(R u61 Z3106 61),Z7425,(R u61 Z3106 61),(R u61 Z3106 61)⟩⟩,⟨⟨Z927,Z5137,Z927,Z927⟩,⟨Z1723,Z5845,Z1723,Z1723⟩,⟨(R u112 Z2388 112),(R Z6800 u68 68),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3388,Z7532,Z3388,Z3388⟩⟩,⟨⟨Z1101,Z5338,Z1101,Z1101⟩,⟨(R Z1869 u68 68),Z6076,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2628,Z6944,Z2628,Z2628⟩,⟨Z3661,Z7646,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4512,Z7804,(R Z350 u69 69)⟩,⟨(R u74 Z1353 74),Z5550,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2073 112),Z6414,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2968 u50 50),Z7135,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z634,Z4840,Z634,Z634⟩,⟨(R u96 Z1557 96),Z5747,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2260 48),Z6668,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u61 Z3126 61),(R (R Z7456 u54 54) u118 118),(R u61 Z3126 61),(R u61 Z3126 61)⟩⟩,⟨⟨Z969,Z5189,Z969,Z969⟩,⟨Z1759,Z5867,Z1759,Z1759⟩,⟨(R u112 Z2433 112),(R Z6822 u68 68),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3465,Z7550,Z3465,Z3465⟩⟩,⟨⟨Z1161,Z5376,Z1161,Z1161⟩,⟨(R Z1922 u69 69),Z6120,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2680,Z6992,Z2680,Z2680⟩,⟨Z3710,Z7665,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3724,Z7671,(R u65 Z27 65)⟩,⟨Z1177,Z5381,Z1177,Z1177⟩,⟨Z1931,Z6134,Z1931,Z1931⟩,⟨(R u61 (R u49 Z2698 49) 61),Z6999,(R u61 (R u49 Z2698 49) 61),(R u61 (R u49 Z2698 49) 61)⟩⟩,⟨⟨Z357,Z4644,Z7815,Z357⟩,⟨(R (R Z1386 u11 11) u25 25),Z5563,(R (R Z1386 u11 11) u25 25),(R (R Z1386 u11 11) u25 25)⟩,⟨Z2086,Z6428,Z2086,Z2086⟩,⟨Z2992,Z7141,Z2992,Z2992⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4856,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1576 32),Z5752,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2275 112),Z6692,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u61 Z3164 61),Z7468,(R u61 Z3164 61),(R u61 Z3164 61)⟩⟩,⟨⟨Z981,Z5210,Z981,Z981⟩,⟨Z1765,Z5872,Z1765,Z1765⟩,⟨(R u48 Z2471 48),(R Z6827 u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3495,(R (R Z7558 u54 54) u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z160,Z3799,Z7742,Z160⟩,⟨Z1198,Z5413,Z1198,Z1198⟩,⟨Z1977,Z6159,Z1977,Z1977⟩,⟨(R Z2809 u51 51),Z7031,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R u74 Z496 74),Z4756,(R (R Z7844 u54 54) u118 118),(R u74 Z496 74)⟩,⟨(R u32 Z1414 32),Z5585,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2159 u10 10),(R (R Z6475 u54 54) u118 118),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3020 u51 51),(R (R Z7163 u54 54) u118 118),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R u75 Z763 75),Z4905,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1608 96),Z5785,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2326,(R Z6734 u68 68),Z2326,Z2326⟩,⟨Z3264,Z7491,Z3264,Z3264⟩⟩,⟨⟨Z1019,Z5264,Z1019,Z1019⟩,⟨Z1813,(R Z5992 u68 68),Z1813,Z1813⟩,⟨(R u49 Z2499 49),(R Z6859 u68 68),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3566,Z7591,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z289,Z3847,Z7766,Z289⟩,⟨(R u96 Z1241 96),Z5484,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2017,Z6324,Z2017,Z2017⟩,⟨Z2838,Z7089,Z2838,Z2838⟩⟩,⟨⟨(R u75 Z544 75),Z4778,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1457 96),Z5686,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2189,Z6574,Z2189,Z2189⟩,⟨Z3056,Z7411,Z3056,Z3056⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5065,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1653 96),Z5828,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2360 48),(R Z6786 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3335,Z7509,Z3335,Z3335⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5305,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1845,Z6042,Z1845,Z1845⟩,⟨(R u113 Z2602 113),Z6889,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3635,(R (R Z7618 u54 54) u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3871,(R (R Z7788 u54 54) u118 118),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1335 89),Z5531,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2045 48),Z6370,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u49 Z2907 49),(R (R Z7113 u54 54) u118 118),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z590 u11 11),Z4812,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R Z1516 u125 125),Z5728,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨Z2232,Z6624,Z2232,Z2232⟩,⟨(R u61 Z3112 61),Z7444,(R u61 Z3112 61),(R u61 Z3112 61)⟩⟩,⟨⟨(R Z933 u81 81),Z5146,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5855,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2403 48),(R Z6806 u68 68),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3433,Z7537,Z3433,Z3433⟩⟩,⟨⟨Z1127,Z5359,Z1127,Z1127⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6084 u54 54) u118 118),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6952,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3670,Z7652,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3761,Z7676,(R u65 Z68 65)⟩,⟨Z1185,Z5392,Z1185,Z1185⟩,⟨Z1954,Z6140,Z1954,Z1954⟩,⟨(R u113 Z2720 113),Z7009,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z374,Z4720,Z7821,Z374⟩,⟨(R u75 Z1394 75),Z5572,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u9 Z2096 9),Z6436,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R Z2996 u121 121),Z7146,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z671,Z4862,Z671,Z671⟩,⟨(R u32 Z1580 32),Z5766,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2285 112),(R Z6716 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3207 u125 125),Z7472,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R Z986 u81 81),Z5229,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z5956 u68 68),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),(R (R (R Z6843 u54 54) u68 68) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3501,Z7564,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3822,Z7748,(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1209 32),Z5417,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1990,Z6294,Z1990,Z1990⟩,⟨Z2817,Z7072,Z2817,Z2817⟩⟩,⟨⟨(R u74 Z500 74),Z4762,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u32 Z1426 32),Z5643,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2167,Z6484,Z2167,Z2167⟩,⟨Z3031,Z7170,Z3031,Z3031⟩⟩,⟨⟨Z774,Z4925,Z774,Z774⟩,⟨(R u32 Z1636 32),Z5802,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2334,(R Z6740 u68 68),Z2334,Z2334⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7495,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z1036 u68 68),Z5269,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1818,(R Z6002 u68 68),Z1818,Z1818⟩,⟨(R u113 Z2509 113),(R Z6865 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3575,Z7597,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3857,Z7772,(R Z295 u69 69)⟩,⟨(R u96 Z1247 96),Z5501,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2022,Z6336,Z2022,Z2022⟩,⟨Z2865,Z7093,Z2865,Z2865⟩⟩,⟨⟨(R u75 Z548 75),Z4782,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u61 Z1475 61),Z5702,(R u61 Z1475 61),(R u61 Z1475 61)⟩,⟨Z2203,(R (R Z6582 u54 54) u118 118),Z2203,Z2203⟩,⟨Z3078,Z7416,Z3078,Z3078⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5092,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z5832,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2375 112),(R Z6791 u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3352,Z7524,Z3352,Z3352⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5328,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1852,Z6052,Z1852,Z1852⟩,⟨(R u113 Z2612 113),(R (R Z6896 u54 54) u118 118),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3642,(R (R Z7623 u54 54) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z335,Z3881,Z7794,Z335⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5538,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u112 Z2058 112),Z6380,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2952,Z7128,Z2952,Z2952⟩⟩,⟨⟨Z618,Z4817,Z618,Z618⟩,⟨(R u32 Z1534 32),Z5740,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2243 48),Z6638,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u61 Z3117 61),(R (R Z7448 u54 54) u118 118),(R u61 Z3117 61),(R u61 Z3117 61)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5167,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1752,Z5859,Z1752,Z1752⟩,⟨(R u48 Z2410 48),(R Z6812 u68 68),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3439,Z7542,Z3439,Z3439⟩⟩,⟨⟨Z1142,Z5368,Z1142,Z1142⟩,⟨Z1899,Z6110,Z1899,Z1899⟩,⟨Z2670,Z6956,Z2670,Z2670⟩,⟨Z3684,Z7656,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3765,Z7682,(R u75 (R u65 Z125 65) 75)⟩,⟨Z1189,Z5403,Z1189,Z1189⟩,⟨Z1963,Z6146,Z1963,Z1963⟩,⟨Z2789,Z7018,Z2789,Z2789⟩⟩,⟨⟨Z383,Z4734,Z7827,Z383⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5576,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R Z2130 u121 121),Z6454,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3000,Z7150,Z3000,Z3000⟩⟩,⟨⟨(R u74 Z704 74),Z4871,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1600 96),Z5776,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u61 Z2303 61),(R Z6723 u68 68),(R u61 Z2303 61),(R u61 Z2303 61)⟩,⟨(R u61 Z3223 61),Z7477,(R u61 Z3223 61),(R u61 Z3223 61)⟩⟩,⟨⟨Z991,Z5233,Z991,Z991⟩,⟨Z1797,(R Z5974 u68 68),Z1797,Z1797⟩,⟨(R u112 Z2479 112),(R Z6849 u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3517,Z7571,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z262,Z3826,Z7752,Z262⟩,⟨(R u32 Z1218 32),Z5429,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2001,Z6302,Z2001,Z2001⟩,⟨Z2827,Z7079,Z2827,Z2827⟩⟩,⟨⟨(R u74 Z504 74),Z4769,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1440 96),Z5666,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2171 74),Z6536,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3045,Z7402,Z3045,Z3045⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4971,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1645 96),Z5814,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2343,(R Z6744 u68 68),Z2343,Z2343⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7499,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z1040 u68 68),Z5286,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1822,(R (R (R Z6010 u54 54) u68 68) u118 118),Z1822,Z1822⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z6870 u68 68),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,⟨Z3614,Z7603,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z300,Z3861,(R (R Z7777 u54 54) u118 118),Z300⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5507,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2027,Z6344,Z2027,Z2027⟩,⟨Z2876,(R (R Z7102 u54 54) u118 118),Z2876,Z2876⟩⟩,⟨⟨(R u75 Z558 75),Z4789,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u61 Z1486 61),Z5707,(R u61 Z1486 61),(R u61 Z1486 61)⟩,⟨(R u75 Z2219 75),Z6596,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3101,Z7420,Z3101,Z3101⟩⟩,⟨⟨Z923,Z5106,Z923,Z923⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5836,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2385 112),(R Z6797 u68 68),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3378,Z7528,Z3378,Z3378⟩⟩,⟨⟨Z1095,Z5335,Z1095,Z1095⟩,⟨(R Z1866 u68 68),Z6066,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u113 Z2616 113),Z6937,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3649,Z7643,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z347 u69 69),Z4308,Z7800,(R Z347 u69 69)⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5543,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u112 Z2067 112),Z6404,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2962,(R (R Z7132 u54 54) u118 118),Z2962,Z2962⟩⟩,⟨⟨(R u9 Z625 9),Z4824,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1548 96),Z5744,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2254 48),Z6658,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u61 Z3121 61),Z7453,(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5184,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1756,Z5864,Z1756,Z1756⟩,⟨(R u112 Z2430 112),(R Z6819 u68 68),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3462,(R (R Z7547 u54 54) u118 118),Z3462,Z3462⟩⟩,⟨⟨Z1148,Z5372,Z1148,Z1148⟩,⟨Z1918,Z6115,Z1918,Z1918⟩,⟨Z2677,Z6969,Z2677,Z2677⟩,⟨Z3703,(R (R Z7662 u54 54) u118 118),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3773,Z7734,(R u75 (R u65 Z129 65) 75)⟩,⟨Z1194,Z5408,Z1194,Z1194⟩,⟨(R Z1973 u118 118),(R (R Z6152 u54 54) u118 118),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2796,Z7025,Z2796,Z2796⟩⟩,⟨⟨(R Z404 u68 68),Z4746,(R (R Z7834 u54 54) u118 118),(R Z404 u68 68)⟩,⟨(R u75 Z1403 75),Z5581,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2136,Z6470,Z2136,Z2136⟩,⟨Z3009,Z7156,Z3009,Z3009⟩⟩,⟨⟨Z724,Z4882,Z724,Z724⟩,⟨(R u96 Z1604 96),Z5780,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u61 Z2312 61),(R Z6727 u68 68),(R u61 Z2312 61),(R u61 Z2312 61)⟩,⟨(R Z3258 u125 125),Z7483,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z1005,Z5258,Z1005,Z1005⟩,⟨Z1801,(R Z5982 u68 68),Z1801,Z1801⟩,⟨(R u112 Z2483 112),(R Z6854 u68 68),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3524,Z7575,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3830,(R (R Z7759 u54 54) u118 118),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1232 96),Z5464,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2009,Z6320,Z2009,Z2009⟩,⟨Z2834,Z7085,Z2834,Z2834⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4773,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1450 96),Z5679,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2179,(R (R Z6552 u54 54) u118 118),Z2179,Z2179⟩,⟨(R Z3049 u121 121),(R (R Z7406 u54 54) u118 118),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5053,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1649 96),Z5824,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2347 u125 125),(R Z6780 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3326,Z7505,Z3326,Z3326⟩⟩,⟨⟨Z1046,Z5291,Z1046,Z1046⟩,⟨Z1828,(R Z6020 u68 68),Z1828,Z1828⟩,⟨(R u113 Z2556 113),(R (R (R Z6875 u54 54) u68 68) u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3619,Z7608,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z320,Z3866,(R (R Z7782 u54 54) u118 118),Z320⟩,⟨Z1322,Z5523,Z1322,Z1322⟩,⟨(R u48 Z2038 48),Z6362,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u49 Z2895 49),Z7109,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4803,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u89 Z1503 89),Z5714,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u75 Z2228 75),(R (R Z6610 u54 54) u118 118),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u61 Z3107 61),Z7427,(R u61 Z3107 61),(R u61 Z3107 61)⟩⟩,⟨⟨Z929,Z5140,Z929,Z929⟩,⟨(R (R Z1733 u33 33) u50 50),Z5846,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2389 112),(R (R (R Z6801 u54 54) u68 68) u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3394,Z7533,Z3394,Z3394⟩⟩,⟨⟨(R Z1119 u54 54),Z5339,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R Z1870 u68 68),Z6080,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2645,Z6946,Z2645,Z2645⟩,⟨Z3663,(R (R Z7647 u54 54) u118 118),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4572,Z7806,(R Z352 u69 69)⟩,⟨Z1360,Z5557,Z1360,Z1360⟩,⟨(R u112 Z2074 112),Z6416,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2970 u50 50),Z7137,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z647,Z4846,Z647,Z647⟩,⟨(R u96 Z1558 96),Z5748,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2261 48),(R (R Z6676 u54 54) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u61 Z3127 61),Z7457,(R u61 Z3127 61),(R u61 Z3127 61)⟩⟩,⟨⟨Z970,Z5192,Z970,Z970⟩,⟨Z1760,Z5868,Z1760,Z1760⟩,⟨(R u112 Z2434 112),(R Z6823 u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3467,(R (R Z7552 u54 54) u118 118),Z3467,Z3467⟩⟩,⟨⟨Z1164,Z5377,Z1164,Z1164⟩,⟨(R Z1923 u69 69),Z6122,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2681,Z6994,Z2681,Z2681⟩,⟨Z3713,Z7667,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3756,(R (R Z7673 u54 54) u118 118),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z1178,Z5388,Z1178,Z1178⟩,⟨(R Z1948 u54 54),Z6136,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u61 (R u49 Z2699 49) 61),Z7002,(R u61 (R u49 Z2699 49) 61),(R u61 (R u49 Z2699 49) 61)⟩⟩,⟨⟨Z359,Z4676,(R (R Z7818 u54 54) u118 118),Z359⟩,⟨(R u89 Z1388 89),Z5564,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u9 Z2087 9),(R (R Z6430 u54 54) u118 118),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R Z2993 u121 121),Z7142,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R Z667 u73 73),Z4858,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1577 32),Z5762,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2279 112),Z6696,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u61 Z3165 61),(R (R Z7469 u54 54) u118 118),(R u61 Z3165 61),(R u61 Z3165 61)⟩⟩,⟨⟨(R Z983 u81 81),Z5223,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1770,(R (R Z5934 u54 54) u118 118),Z1770,Z1770⟩,⟨(R u112 Z2472 112),(R Z6839 u68 68),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3496,(R (R Z7559 u54 54) u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z161,Z3800,(R (R Z7743 u54 54) u118 118),Z161⟩,⟨Z1199,Z5414,Z1199,Z1199⟩,⟨Z1984,Z6160,Z1984,Z1984⟩,⟨(R Z2810 u51 51),Z7032,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R u74 Z497 74),Z4757,(R (R Z7846 u54 54) u118 118),(R u74 Z497 74)⟩,⟨(R u32 Z1419 32),Z5586,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2162 u10 10),(R (R Z6476 u54 54) u118 118),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3021 u51 51),(R (R Z7164 u54 54) u118 118),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z765,Z4910,Z765,Z765⟩,⟨(R u32 Z1628 32),Z5786,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2328,(R Z6736 u68 68),Z2328,Z2328⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7492,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1022,Z5265,Z1022,Z1022⟩,⟨Z1814,(R Z5994 u68 68),Z1814,Z1814⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z6861 u68 68),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3568,(R (R Z7592 u54 54) u118 118),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z292,Z3852,Z7769,Z292⟩,⟨(R u96 Z1242 96),Z5486,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2018,Z6328,Z2018,Z2018⟩,⟨Z2839,(R (R Z7090 u54 54) u118 118),Z2839,Z2839⟩⟩,⟨⟨(R u75 Z545 75),Z4779,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1458 96),Z5692,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2191,Z6576,Z2191,Z2191⟩,⟨Z3074,Z7413,Z3074,Z3074⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5071,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1654 96),Z5829,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2362 48),(R Z6787 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3337,Z7510,Z3337,Z3337⟩⟩,⟨⟨Z1070,Z5306,Z1070,Z1070⟩,⟨Z1846,Z6046,Z1846,Z1846⟩,⟨(R u113 Z2603 113),Z6891,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3637,Z7619,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z331,Z3872,(R (R Z7789 u54 54) u118 118),Z331⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5534,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u48 Z2047 48),Z6372,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u61 (R u49 Z2910 49) 61),Z7114,(R u61 (R u49 Z2910 49) 61),(R u61 (R u49 Z2910 49) 61)⟩⟩,⟨⟨(R Z591 u10 10),Z4814,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1523 32),Z5730,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u75 Z2233 75),Z6632,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u61 Z3113 61),Z7445,(R u61 Z3113 61),(R u61 Z3113 61)⟩⟩,⟨⟨(R Z934 u81 81),Z5147,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1749,Z5856,Z1749,Z1749⟩,⟨(R u48 Z2406 48),(R Z6808 u68 68),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3434,Z7539,Z3434,Z3434⟩⟩,⟨⟨Z1129,Z5360,Z1129,Z1129⟩,⟨(R (R Z1894 u5 5) u33 33),Z6086,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6953,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3672,Z7653,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3762,(R (R Z7678 u54 54) u118 118),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1186,Z5393,Z1186,Z1186⟩,⟨Z1955,Z6142,Z1955,Z1955⟩,⟨(R u113 Z2726 113),(R (R Z7011 u54 54) u118 118),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z377,Z4724,(R (R Z7823 u54 54) u118 118),Z377⟩,⟨Z1395,Z5573,Z1395,Z1395⟩,⟨(R u9 Z2099 9),Z6440,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R Z2997 u121 121),(R (R Z7147 u54 54) u118 118),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R Z697 u10 10),Z4865,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1581 32),Z5767,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2286 112),(R Z6718 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3208 u118 118) u125 125),(R (R Z7474 u54 54) u118 118),(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨(R Z988 u81 81),Z5230,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z5958 u68 68),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2476 112),(R Z6844 u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3505,Z7568,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3823,(R (R Z7749 u54 54) u118 118),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1210 32),Z5419,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1993,Z6296,Z1993,Z1993⟩,⟨Z2821,Z7073,Z2821,Z2821⟩⟩,⟨⟨(R u74 Z501 74),Z4763,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1430 32),Z5649,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2168,Z6486,Z2168,Z2168⟩,⟨Z3032,Z7398,Z3032,Z3032⟩⟩,⟨⟨Z777,Z4926,Z777,Z777⟩,⟨(R u32 Z1642 32),Z5809,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2336,(R Z6741 u68 68),Z2336,Z2336⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7496 u54 54) u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1037,Z5271,Z1037,Z1037⟩,⟨Z1819,(R Z6006 u68 68),Z1819,Z1819⟩,⟨(R u113 Z2511 113),(R Z6866 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3578,Z7599,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3858,Z7773,(R Z296 u69 69)⟩,⟨(R u89 Z1281 89),Z5502,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2024,Z6338,Z2024,Z2024⟩,⟨(R Z2866 u54 54),Z7097,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u75 Z555 75),Z4783,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u61 Z1476 61),Z5703,(R u61 Z1476 61),(R u61 Z1476 61)⟩,⟨(R Z2212 u11 11),(R (R Z6584 u54 54) u118 118),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3080,Z7417,Z3080,Z3080⟩⟩,⟨⟨Z920,Z5101,Z920,Z920⟩,⟨(R u96 Z1658 96),Z5833,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2376 112),(R Z6793 u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3357,Z7525,Z3357,Z3357⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5330,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1856,Z6054,Z1856,Z1856⟩,⟨(R u113 Z2613 113),Z6897,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3644,(R (R Z7624 u54 54) u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z336,Z3885,Z7797,Z336⟩,⟨(R u89 Z1340 89),Z5539,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2061 112),(R (R Z6384 u54 54) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2956,Z7129,Z2956,Z2956⟩⟩,⟨⟨(R u9 Z619 9),Z4820,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1535 32),Z5741,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2248 48),Z6640,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u61 Z3118 61),Z7449,(R u61 Z3118 61),(R u61 Z3118 61)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5171,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1753,Z5860,Z1753,Z1753⟩,⟨(R u48 Z2411 48),(R (R (R Z6813 u54 54) u68 68) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3452,Z7543,Z3452,Z3452⟩⟩,⟨⟨(R Z1143 u118 118),Z5369,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1900,Z6112,Z1900,Z1900⟩,⟨Z2673,Z6957,Z2673,Z2673⟩,⟨Z3697,Z7657,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3767,Z7683,(R u65 Z126 65)⟩,⟨Z1190,Z5404,Z1190,Z1190⟩,⟨Z1968,Z6148,Z1968,Z1968⟩,⟨Z2790,Z7019,Z2790,Z2790⟩⟩,⟨⟨Z389,Z4737,Z7828,Z389⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5577,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6458,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3002,Z7152,Z3002,Z3002⟩⟩,⟨⟨Z706,Z4875,Z706,Z706⟩,⟨(R u96 Z1601 96),Z5777,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u61 Z2305 61),(R Z6724 u68 68),(R u61 Z2305 61),(R u61 Z2305 61)⟩,⟨(R u61 Z3224 61),(R (R Z7479 u54 54) u118 118),(R u61 Z3224 61),(R u61 Z3224 61)⟩⟩,⟨⟨Z992,Z5234,Z992,Z992⟩,⟨Z1798,(R Z5976 u68 68),Z1798,Z1798⟩,⟨(R u112 Z2480 112),(R (R (R Z6851 u54 54) u68 68) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3519,Z7572,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z263,Z3827,(R (R Z7754 u54 54) u118 118),Z263⟩,⟨(R u32 Z1219 32),Z5453,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2004,Z6310,Z2004,Z2004⟩,⟨Z2829,Z7080,Z2829,Z2829⟩⟩,⟨⟨(R u74 Z505 74),Z4770,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1444 96),Z5668,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2172 74),Z6544,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z3046 u121 121),Z7403,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4992,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1646 96),Z5815,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2344 u125 125),(R Z6745 u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3318,Z7502,Z3318,Z3318⟩⟩,⟨⟨(R Z1041 u68 68),Z5287,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1824,(R (R (R Z6012 u54 54) u68 68) u118 118),Z1824,Z1824⟩,⟨(R u113 Z2550 113),(R Z6871 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3615,Z7605,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z308,Z3862,Z7778,Z308⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5508,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2028,Z6350,Z2028,Z2028⟩,⟨(R Z2890 u118 118),Z7104,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4796,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u89 Z1497 89),Z5711,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u75 Z2224 75),Z6602,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3103,Z7421,Z3103,Z3103⟩⟩,⟨⟨Z924,Z5107,Z924,Z924⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5837,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2386 112),(R Z6798 u68 68),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3384,Z7529,Z3384,Z3384⟩⟩,⟨⟨Z1096,Z5336,Z1096,Z1096⟩,⟨(R Z1867 u68 68),Z6068,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2617 113),Z6939,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3651,Z7644,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z348 u69 69),Z4392,Z7801,(R Z348 u69 69)⟩,⟨(R u74 Z1347 74),Z5547,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2070 112),Z6410,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2965,Z7133,Z2965,Z2965⟩⟩,⟨⟨Z628,Z4825,Z628,Z628⟩,⟨(R u96 Z1549 96),Z5745,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2255 48),Z6660,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u61 Z3124 61),Z7454,(R u61 Z3124 61),(R u61 Z3124 61)⟩⟩,⟨⟨Z967,Z5185,Z967,Z967⟩,⟨Z1757,Z5865,Z1757,Z1757⟩,⟨(R u112 Z2431 112),(R Z6820 u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3463,Z7548,Z3463,Z3463⟩⟩,⟨⟨Z1154,Z5373,Z1154,Z1154⟩,⟨(R Z1919 u69 69),Z6116,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2678,Z6975,Z2678,Z2678⟩,⟨Z3704,Z7663,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3774,(R (R Z7736 u54 54) u118 118),(R u65 Z130 65)⟩,⟨Z1195,Z5409,Z1195,Z1195⟩,⟨(R Z1974 u118 118),Z6154,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2797,(R (R Z7027 u54 54) u118 118),Z2797,Z2797⟩⟩,⟨⟨(R Z405 u68 68),Z4751,(R (R Z7835 u54 54) u118 118),(R Z405 u68 68)⟩,⟨Z1404,Z5582,Z1404,Z1404⟩,⟨Z2144,Z6472,Z2144,Z2144⟩,⟨Z3011,(R (R Z7158 u54 54) u118 118),Z3011,Z3011⟩⟩,⟨⟨(R Z747 u11 11),Z4900,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1605 96),Z5782,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2313,(R Z6728 u68 68),Z2313,Z2313⟩,⟨(R Z3260 u125 125),Z7484,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z1015,Z5260,Z1015,Z1015⟩,⟨Z1808,(R Z5989 u68 68),Z1808,Z1808⟩,⟨(R u112 Z2484 112),(R Z6856 u68 68),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3525,Z7576,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z284,Z3831,(R (R Z7760 u54 54) u118 118),Z284⟩,⟨(R u96 Z1235 96),Z5478,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2014,Z6321,Z2014,Z2014⟩,⟨Z2835,Z7086,Z2835,Z2835⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4774,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1451 96),Z5680,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2180 74),Z6556,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z3051 u121 121),Z7407,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5058,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1650 96),Z5825,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2349 48),(R Z6781 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3328,Z7506,Z3328,Z3328⟩⟩,⟨⟨Z1057,Z5298,Z1057,Z1057⟩,⟨Z1832,(R Z6022 u68 68),Z1832,Z1832⟩,⟨(R u113 Z2557 113),(R (R (R Z6876 u54 54) u68 68) u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3620,Z7610,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3868,Z7783,(R (R Z321 u3 3) u5 5)⟩,⟨Z1325,Z5524,Z1325,Z1325⟩,⟨(R u48 Z2039 48),Z6364,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u61 (R u49 Z2898 49) 61),Z7110,(R u61 (R u49 Z2898 49) 61),(R u61 (R u49 Z2898 49) 61)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4805,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u89 Z1504 89),Z5720,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2229,(R (R Z6612 u54 54) u118 118),Z2229,Z2229⟩,⟨(R u61 Z3108 61),(R (R Z7429 u54 54) u118 118),(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩,⟨⟨(R Z930 u81 81),Z5143,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5849,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2390 112),(R Z6802 u68 68),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3395,(R (R Z7534 u54 54) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z1122,Z5347,Z1122,Z1122⟩,⟨Z1871,(R (R Z6081 u54 54) u118 118),Z1871,Z1871⟩,⟨Z2646,Z6947,Z2646,Z2646⟩,⟨Z3665,Z7648,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z353,Z4584,(R (R Z7808 u54 54) u118 118),Z353⟩,⟨Z1369,Z5560,Z1369,Z1369⟩,⟨(R u112 Z2076 112),Z6420,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2987,Z7138,Z2987,Z2987⟩⟩,⟨⟨Z654,Z4848,Z654,Z654⟩,⟨(R u96 Z1559 96),Z5749,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2269 112),(R (R Z6678 u54 54) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u61 Z3130 61),Z7458,(R u61 Z3130 61),(R u61 Z3130 61)⟩⟩,⟨⟨Z971,Z5196,Z971,Z971⟩,⟨Z1761,Z5869,Z1761,Z1761⟩,⟨(R u112 Z2435 112),(R (R (R Z6824 u54 54) u68 68) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3488,Z7553,Z3488,Z3488⟩⟩,⟨⟨Z1165,Z5378,Z1165,Z1165⟩,⟨Z1924,Z6124,Z1924,Z1924⟩,⟨(R u61 (R u49 Z2692 49) 61),Z6995,(R u61 (R u49 Z2692 49) 61),(R u61 (R u49 Z2692 49) 61)⟩,⟨Z3715,(R (R Z7668 u54 54) u118 118),Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37099 ok37099)
