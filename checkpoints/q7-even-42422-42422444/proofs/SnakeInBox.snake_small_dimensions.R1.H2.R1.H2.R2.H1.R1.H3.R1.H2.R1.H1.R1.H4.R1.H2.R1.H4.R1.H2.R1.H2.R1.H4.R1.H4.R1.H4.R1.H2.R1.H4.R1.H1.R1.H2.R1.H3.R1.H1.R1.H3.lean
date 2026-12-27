import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s25517 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 9150296715071022415900) (lf 1204357) (lf 1204357)) (node (lf 7583703081) (lf 88519813742600) (lf 7583703081) (lf 7583703081)) (node (lf 1098999269854716100) (lf 9224047653772882788364) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3178773) (lf 7748515298953851863062) (lf 3178773) (lf 3178773))) (node (node (lf 43432789811215) (lf 7600815249972386922526) (lf 43432789811215) (lf 43432789811215)) (node (lf 67623924883483) (lf 141297311465494) (lf 67623924883483) (lf 67623924883483)) (node (lf 8191345281055680184474) (lf 909804097925365772) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3342663) (lf 9002920919765170602010) (lf 3342663) (lf 3342663))) (node (node (lf 31337759301653) (lf 9298113868637915480104) (lf 31337759301653) (lf 31337759301653)) (node (lf 2105529) (lf 115459526115398) (lf 2105529) (lf 2105529)) (node (lf 1712289) (lf 909805195021041678) (lf 1712289) (lf 1712289)) (node (lf 3416479) (lf 4698030118) (lf 3416479) (lf 3416479))) (node (node (lf 270353) (lf 9298113876334496874550) (lf 270353) (lf 270353)) (node (lf 44535523139655) (lf 1125974681820905480) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712114361) (lf 107756837699604) (lf 16712114361) (lf 16712114361)) (node (lf 9298113855443775946768) (lf 1126007667169984562) (lf 9298113855443775946768) (lf 9298113855443775946768)))) (node (node (node (lf 1188989886728896521) (lf 7822203199355556839452) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 64324987412501) (lf 1157532865769537548) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973401685) (lf 7231862344203410636812) (lf 5973401685) (lf 5973401685)) (node (lf 3359007) (lf 738675004102967322) (lf 3359007) (lf 3359007))) (node (node (lf 44531361882121) (lf 7527109338470707314718) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094009373) (lf 90162772344865) (lf 4094009373) (lf 4094009373)) (node (lf 16980353243) (lf 78072707710990) (lf 16980353243) (lf 16980353243)) (node (lf 3375445) (lf 882795691481841700) (lf 3375445) (lf 3375445))) (node (node (lf 6107389979) (lf 9150404811357684154414) (lf 6107389979) (lf 6107389979)) (node (lf 116561655931012) (lf 141304022384758) (lf 116561655931012) (lf 116561655931012)) (node (lf 16980517069) (lf 82471291109396) (lf 16980517069) (lf 16980517069)) (node (lf 7379382255796850196496) (lf 134148203790374) (lf 7379382255796850196496) (lf 7379382255796850196496))) (node (node (lf 98967590576260) (lf 8855419042361449857082) (lf 98967590576260) (lf 98967590576260)) (node (lf 122059751022734) (lf 882780301137838088) (lf 122059751022734) (lf 122059751022734)) (node (lf 2072701) (lf 1126015363751493652) (lf 2072701) (lf 2072701)) (node (lf 6420178589958019465240) (lf 1098986069003124804) (lf 6420178589958019465240) (lf 6420178589958019465240)))) (node (node (node (lf 122893) (lf 8043618171436002656284) (lf 122893) (lf 122893)) (node (lf 65424633159703) (lf 1157536164438687758) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564270233) (lf 1125976880844161036) (lf 14564270233) (lf 14564270233)) (node (lf 3195179) (lf 1098962979258679322) (lf 3195179) (lf 3195179))) (node (node (lf 115459056910483) (lf 8855419026968287068190) (lf 115459056910483) (lf 115459056910483)) (node (lf 4228309039) (lf 141303619682342) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 738668407033200654) (lf 8523603999) (lf 8523603999)) (node (lf 3514795) (lf 882795691616272420) (lf 3514795) (lf 3514795))) (node (node (lf 33537051025421) (lf 8855392014166615818286) (lf 33537051025421) (lf 33537051025421)) (node (lf 119310502109321) (lf 6051171642093026263048) (lf 119310502109321) (lf 119310502109321)) (node (lf 1974385) (lf 90163309215764) (lf 1974385) (lf 1974385)) (node (lf 6198817656675055681552) (lf 134148203626538) (lf 6198817656675055681552) (lf 6198817656675055681552))) (node (node (lf 3959808043) (lf 8855392031758801862734) (lf 3959808043) (lf 3959808043)) (node (lf 16174948497) (lf 6051171644292049518604) (lf 16174948497) (lf 16174948497)) (node (lf 140754603163870) (lf 7748371183765775745046) (lf 140754603163870) (lf 140754603163870)) (node (lf 7379508360984463310872) (lf 111058593857606) (lf 7379508360984463310872) (lf 7379508360984463310872)))) (node (node (node (lf 42333143965709) (lf 7896161312436369653788) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639529) (lf 111061479538708) (lf 8120639529) (lf 8120639529)) (node (lf 138003542139091) (lf 76973733199884) (lf 138003542139091) (lf 138003542139091)) (node (lf 3350935) (lf 84669777723418) (lf 3350935) (lf 3350935))) (node (node (lf 1252047979033067543) (lf 8855256902879259574312) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 466993) (lf 141301337702442) (lf 466993) (lf 466993)) (node (lf 729169) (lf 78070023536654) (lf 729169) (lf 729169)) (node (lf 3277175) (lf 945846089083928612) (lf 3277175) (lf 3277175))) (node (node (lf 86441664369572614550798350) (lf 7600896327959819272246) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12249052440094493458444) (lf 693629112224530440) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 138555110105268) (lf 137447141064724) (lf 138555110105268) (lf 138555110105268)) (node (lf 7379508356586416799760) (lf 945866977925742634) (lf 7379508356586416799760) (lf 7379508356586416799760))) (node (node (lf 61026049810471) (lf 9372081032898448162936) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995625029) (lf 76969169551372) (lf 51132995625029) (lf 51132995625029)) (node (lf 3482023) (lf 82468070047766) (lf 3482023) (lf 3482023)) (lf 9298122867041077215256)))) (node (node (node (node (lf 13221568645) (lf 6862945485923151052828) (lf 13221568645) (lf 13221568645)) (node (lf 11879686313) (lf 725157614727577612) (lf 11879686313) (lf 11879686313)) (node (lf 65426781003799) (lf 693631311784656908) (lf 65426781003799) (lf 65426781003799)) (node (lf 3211543) (lf 82470754631702) (lf 3211543) (lf 3211543))) (node (node (lf 5301985295) (lf 8855193846986918133790) (lf 5301985295) (lf 5301985295)) (node (lf 104466222637210) (lf 84665214181402) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241869901) (lf 945832894944395276) (lf 6241869901) (lf 6241869901)) (node (lf 3539273) (lf 1125984577426210842) (lf 3539273) (lf 3539273))) (node (node (lf 119307280507017) (lf 9371909852132142661672) (lf 119307280507017) (lf 119307280507017)) (node (lf 9445588753034933305504) (lf 945866983227408458) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 565285) (lf 909805197973864462) (lf 565285) (lf 565285)) (node (lf 3539325) (lf 134148203626534) (lf 3539325) (lf 3539325))) (node (node (lf 1319057) (lf 9298239977124063477814) (lf 1319057) (lf 1319057)) (node (lf 61028197556295) (lf 909801896485928968) (lf 61028197556295) (lf 61028197556295)) (node (lf 69827377979451) (lf 111055641034772) (lf 69827377979451) (lf 69827377979451)) (node (lf 9298239956233342550032) (lf 7919419442) (lf 9298239956233342550032) (lf 9298239956233342550032)))) (node (node (node (lf 110510650499205) (lf 6862999529118679597084) (lf 110510650499205) (lf 110510650499205)) (node (lf 134702591025317) (lf 1157540562351046668) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973385289) (lf 738667312084975628) (lf 5973385289) (lf 5973385289)) (node (lf 3490079) (lf 7453223280784909303834) (lf 3490079) (lf 3490079))) (node (node (lf 79724190736521) (lf 9150422816960100646942) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685107373) (lf 90170758578212) (lf 12685107373) (lf 12685107373)) (node (lf 14832738461) (lf 675618011981463566) (lf 14832738461) (lf 14832738461)) (node (lf 3490133) (lf 90167335796772) (lf 3490133) (lf 3490133))) (node (node (lf 120409073885339) (lf 8855274920576303972398) (lf 120409073885339) (lf 120409073885339)) (node (lf 179226167279687) (lf 5682227753418909384712) (lf 179226167279687) (lf 179226167279687)) (node (lf 16913400012) (lf 84665214124052) (lf 16913400012) (lf 16913400012)) (node (lf 9297843639466133225488) (lf 1098989367538040870) (lf 9297843639466133225488) (lf 9297843639466133225488))) (node (node (lf 161631833489447) (lf 9372026955618059157562) (lf 161631833489447) (lf 161631833489447)) (node (lf 5436465169) (lf 7748542312855034740744) (lf 5436465169) (lf 5436465169)) (node (lf 14020102025499227422780) (lf 6051225692985136201750) (lf 14020102025499227422780) (lf 14020102025499227422780)) (node (lf 8043492068447412797464) (lf 909834884250943556) (lf 8043492068447412797464) (lf 8043492068447412797464)))) (node (node (node (lf 221199) (lf 9371783744745506291740) (lf 221199) (lf 221199)) (node (lf 104465954168982) (lf 1157562552718147598) (lf 104465954168982) (lf 104465954168982)) (node (lf 67626206978131) (lf 909804095509184524) (lf 67626206978131) (lf 67626206978131)) (node (lf 3506479) (lf 882790193923702810) (lf 3506479) (lf 3506479))) (node (node (lf 46732801187861) (lf 9298239963929923944478) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341871) (lf 10804936746) (lf 8523341871) (lf 8523341871)) (node (lf 14967070879) (lf 7453223274187839537166) (lf 14967070879) (lf 14967070879)) (node (lf 3244399) (lf 882795694837497892) (lf 3244399) (lf 3244399))) (node (node (lf 85837127663781805736280084) (lf 9150548926545760272430) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5302231115) (lf 7453124191697502322696) (lf 5302231115) (lf 5302231115)) (node (lf 1974449) (lf 90167335747604) (lf 1974449) (lf 1974449)) (node (lf 8043492064049366286352) (lf 909834881834975274) (lf 8043492064049366286352) (lf 8043492064049366286352))) (node (node (lf 97318390243469) (lf 9372026966613175435342) (lf 97318390243469) (lf 97318390243469)) (node (lf 185823237144659) (lf 7231763265011608305676) (lf 185823237144659) (lf 185823237144659)) (node (lf 1056895) (lf 9224110709665224228886) (lf 1056895) (lf 1056895)) (node (lf 8855256894083166552088) (lf 137447141720134) (lf 8855256894083166552088) (lf 8855256894083166552088)))) (node (node (node (lf 95118293082253) (lf 8043744272225569259548) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416622761) (lf 738678859641421846) (lf 12416622761) (lf 12416622761)) (node (lf 138003542139035) (lf 7748515293456293724172) (lf 138003542139035) (lf 138003542139035)) (node (lf 3473729) (lf 882790194058133530) (lf 3473729) (lf 3473729))) (node (node (lf 118207768879251) (lf 7600959370658021179432) (lf 118207768879251) (lf 118207768879251)) (node (lf 96718788214909369626001440) (lf 141304022384682) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827033) (lf 78073244762126) (lf 1827033) (lf 1827033)) (node (lf 3449251) (lf 90167873224740) (lf 3449251) (lf 3449251))) (node (node (lf 122606218076311) (lf 9297996782744185028662) (lf 122606218076311) (lf 122606218076311)) (node (lf 13758980293) (lf 9002704737087451774984) (lf 13758980293) (lf 13758980293)) (node (lf 69827109511255) (lf 111055640805396) (lf 69827109511255) (lf 69827109511255)) (node (lf 9371765723749927010320) (lf 1126010965704917034) (lf 9371765723749927010320) (lf 9371765723749927010320))) (node (node (lf 104465417232526) (lf 725162012505718792) (lf 104465417232526) (lf 104465417232526)) (node (lf 64327135043605) (lf 76973732954124) (lf 64327135043605) (lf 64327135043605)) (node (lf 3178761) (lf 1098960780235456534) (lf 3178761) (lf 3178761)) (lf 6198817663272125448220)))) (node (node (node (node (lf 882795696314450053) (lf 7895963154052764991516) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 32439284441139) (lf 725164211797442572) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441748119) (lf 7748326142271943819276) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326231) (lf 909809595483504662) (lf 3326231) (lf 3326231))) (node (node (lf 95668115996815) (lf 6862972508620426952734) (lf 95668115996815) (lf 95668115996815)) (node (lf 137451571470490) (lf 882794047985975322) (lf 137451571470490) (lf 137451571470490)) (node (lf 8389369941) (lf 76973733691404) (lf 8389369941) (lf 8389369941)) (node (lf 3359055) (lf 90164651409444) (lf 3359055) (lf 3359055))) (node (node (lf 1269787) (lf 8043618180232095678508) (lf 1269787) (lf 1269787)) (node (lf 5704884293) (lf 141301337931858) (lf 5704884293) (lf 5704884293)) (node (lf 2040009) (lf 82466190835732) (lf 2040009) (lf 2040009)) (node (lf 3441023) (lf 945863679390810150) (lf 3441023) (lf 3441023))) (node (node (lf 1315079681447624741) (lf 7822320309438543102010) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 61028197523471) (lf 74774709878792) (lf 61028197523471) (lf 61028197523471)) (node (lf 1702429936701104186) (lf 137447141326868) (lf 1702429936701104186) (lf 1702429936701104186)) (node (lf 6715317487938654404632) (lf 1098989367538040882) (lf 6715317487938654404632) (lf 6715317487938654404632)))) (node (node (node (lf 110511187435657) (lf 7379517370382741323804) (lf 110511187435657) (lf 110511187435657)) (node (lf 134153036562613) (lf 78068144414734) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973286937) (lf 76969169698828) (lf 5973286937) (lf 5973286937)) (node (lf 3211559) (lf 738675009203240986) (lf 3211559) (lf 3211559))) (node (node (lf 114908697059465) (lf 7896107270340352737310) (lf 114908697059465) (lf 114908697059465)) (node (lf 16980091061) (lf 10804871206) (lf 16980091061) (lf 16980091061)) (node (lf 6376087631) (lf 7453160223793056235534) (lf 6376087631) (lf 6376087631)) (node (lf 3539291) (lf 882795691481907236) (lf 3539291) (lf 3539291))) (node (node (lf 981871590655615122) (lf 7600959373956556062766) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 40136939708425) (lf 7231754255613330292744) (lf 40136939708425) (lf 40136939708425)) (node (lf 138554572898476) (lf 909811792090447892) (lf 138554572898476) (lf 138554572898476)) (node (lf 6862891436130552741904) (lf 1126015363751493670) (lf 6862891436130552741904) (lf 6862891436130552741904))) (node (node (lf 26940786663433) (lf 8855392028460266979400) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436416017) (lf 945830695921139720) (lf 5436416017) (lf 5436416017)) (node (lf 9445872513900345000124) (lf 7453178242589612261398) (lf 9445872513900345000124) (lf 9445872513900345000124)) (node (lf 7379454317788934766616) (lf 945863681269973060) (lf 7379454317788934766616) (lf 7379454317788934766616)))) (node (node (node (lf 614427) (lf 7896107269240841109532) (lf 614427) (lf 614427)) (node (lf 3825655861) (lf 90168610816020) (lf 3825655861) (lf 3825655861)) (node (lf 67626341195803) (lf 76973733134348) (lf 67626341195803) (lf 67626341195803)) (node (lf 3277107) (lf 84669777657882) (lf 3277107) (lf 3277107))) (node (node (lf 1243039680132513813) (lf 7379481348182792060968) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819325087) (lf 4697964577) (lf 12819325087) (lf 12819325087)) (node (lf 17114587343) (lf 882783596853903374) (lf 17114587343) (lf 17114587343)) (node (lf 3408241) (lf 90167336026148) (lf 3408241) (lf 3408241))) (node (node (lf 990895282853224602) (lf 9298239972726016966702) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 120410416455883) (lf 909801896485748744) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727597867061) (lf 3355754516) (lf 68727597867061) (lf 68727597867061)) (node (lf 7822176171160722800656) (lf 107760058925098) (lf 7822176171160722800656) (lf 7822176171160722800656))) (node (node (lf 12684992677) (lf 9372081013107238862932) (lf 12684992677) (lf 12684992677)) (node (lf 118211795902611) (lf 9002650696090946486284) (lf 118211795902611) (lf 118211795902611)) (node (lf 2105599) (lf 82468070014998) (lf 2105599) (lf 2105599)) (node (lf 7822320290746845429784) (lf 1098989367672602698) (lf 7822320290746845429784) (lf 7822320290746845429784)))) (node (node (node (lf 112711552966797) (lf 9298140883638609985564) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622809) (lf 88520752709654) (lf 16711622809) (lf 16711622809)) (node (lf 138003676356811) (lf 9224254819355742208012) (lf 138003676356811) (lf 138003676356811)) (node (lf 3178821) (lf 882790197279359002) (lf 3178821) (lf 3178821))) (node (node (lf 118208171532435) (lf 9298059825442386935848) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564833) (lf 17247879218) (lf 1564833) (lf 1564833)) (node (lf 1810649) (lf 78072707956750) (lf 1810649) (lf 1810649)) (node (lf 3187075) (lf 4697964582) (lf 3187075) (lf 3187075))) (node (node (lf 7010483411371519295630) (lf 7822347328837284118582) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14027432133) (lf 7453223270889304653832) (lf 14027432133) (lf 14027432133)) (node (lf 1684415537923154006) (lf 7919190036) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 7822320286348798918672) (lf 134148338384938) (lf 7822320286348798918672) (lf 7822320286348798918672))) (node (node (lf 104465417232526) (lf 74769609531400) (lf 104465417232526) (lf 104465417232526)) (node (lf 134704738771155) (lf 675616912469835788) (lf 134704738771155) (lf 134704738771155)) (node (lf 3391755) (lf 82468070113302) (lf 3391755) (lf 3391755)) (lf 6715326497336932417564)))) (node (node (node (node (lf 40134926016521) (lf 6862963500321660567580) (lf 40134926016521) (lf 40134926016521)) (node (lf 1482805) (lf 76968632786956) (lf 1482805) (lf 1482805)) (node (lf 999917878962176150) (lf 9224065668171392303116) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3522841) (lf 82471291830294) (lf 3522841) (lf 3522841))) (node (node (lf 113261375897743) (lf 8043591150937750011934) (lf 113261375897743) (lf 113261375897743)) (node (lf 4094124061) (lf 1157540563290570778) (lf 4094124061) (lf 4094124061)) (node (lf 8389369885) (lf 738668406630416398) (lf 8389369885) (lf 8389369885)) (node (lf 3227987) (lf 1098968476816818212) (lf 3227987) (lf 3227987))) (node (node (lf 50031738724379) (lf 7379517380278345973806) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111478853765) (lf 17247944814) (lf 117111478853765) (lf 117111478853765)) (node (lf 16712081577) (lf 909809593067159572) (lf 16712081577) (lf 16712081577)) (node (lf 5756068777307456864272) (lf 1126007667169984550) (lf 5756068777307456864272) (lf 5756068777307456864272))) (node (node (lf 99517413499013) (lf 8043708259921224646714) (lf 99517413499013) (lf 99517413499013)) (node (lf 122609439694991) (lf 74774173073416) (lf 122609439694991) (lf 122609439694991)) (node (lf 139654890217690) (lf 111058593857556) (lf 139654890217690) (lf 139654890217690)) (node (lf 7895909108658213191704) (lf 1126034055449444402) (lf 7895909108658213191704) (lf 7895909108658213191704)))) (node (node (node (lf 900803498022609028) (lf 9297978754052024352796) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 30239992635415) (lf 882794047180668942) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384921) (lf 945832893064986636) (lf 14564384921) (lf 14564384921)) (node (lf 3424553) (lf 882790193923670042) (lf 3424553) (lf 3424553))) (node (node (lf 7674638256168252833928) (lf 7822347315643144585246) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1564735) (lf 10805100582) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 693632412638461966) (lf 8523604055) (lf 8523604055)) (node (lf 3408225) (lf 90167335862308) (lf 3408225) (lf 3408225))) (node (node (lf 1286173) (lf 7896134300734210031662) (lf 1286173) (lf 1286173)) (node (lf 12101460473106039078920) (lf 630578722004631560) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 69826438094895) (lf 84670314397716) (lf 69826438094895) (lf 69826438094895)) (node (lf 7895909104260166680592) (lf 4698030122) (lf 7895909104260166680592) (lf 7895909104260166680592))) (node (node (lf 11879653541) (lf 9372026963314640552008) (lf 11879653541) (lf 11879653541)) (node (lf 16174948559) (lf 1125974681821560840) (lf 16174948559) (lf 16174948559)) (node (lf 115457138711704186634616894) (lf 738672805616582678) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (node (lf 9297915701458217795608) (lf 1126007667170394180) (lf 9297915701458217795608) (lf 9297915701458217795608)))) (node (node (node (lf 1946296333) (lf 8043699236229295472668) (lf 1946296333) (lf 1946296333)) (node (lf 3825639465) (lf 8657387540) (lf 3825639465) (lf 3825639465)) (node (lf 67626072629275) (lf 909804095509250060) (lf 67626072629275) (lf 67626072629275)) (node (lf 3359031) (lf 882790193923768346) (lf 3359031) (lf 3359031))) (node (node (lf 47832447000599) (lf 7379508369780556333096) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325167) (lf 111061479538730) (lf 17114325167) (lf 17114325167)) (node (lf 778321) (lf 1098956382188912654) (lf 778321) (lf 778321)) (node (lf 3506545) (lf 909817292064899108) (lf 3506545) (lf 3506545))) (node (node (lf 17044242358287) (lf 9371765743541136310324) (lf 17044242358287) (lf 17044242358287)) (node (lf 14631403723) (lf 675614713715015688) (lf 14631403723) (lf 14631403723)) (node (lf 139104933028021) (lf 115454224154644) (lf 139104933028021) (lf 139104933028021)) (node (lf 7379481334988652527632) (lf 7382548522) (lf 7379481334988652527632) (lf 7379481334988652527632))) (node (node (lf 1433647) (lf 9372026973210245202010) (lf 1433647) (lf 1433647)) (node (lf 117661972979858) (lf 693631310173995020) (lf 117661972979858) (lf 117661972979858)) (node (lf 3219847) (lf 82471291240470) (lf 3219847) (lf 3219847)) (lf 9298059816646293913624))) (node (node (node (lf 918828892453732493) (lf 9372080982320913285148) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 67624193450035) (lf 909815645481811990) (lf 67624193450035) (lf 67624193450035)) (node (lf 120410684874907) (lf 1098955282677547020) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211591) (lf 84670314758170) (lf 3211591) (lf 3211591))) (node (node (lf 963870386419859607) (lf 9298086847040151207976) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1548449) (lf 107762944622660) (lf 1548449) (lf 1548449)) (node (lf 1777873) (lf 882783599672721422) (lf 1777873) (lf 1777873)) (node (lf 3277179) (lf 134148203560998) (lf 3277179) (lf 3277179))) (node (node (lf 1318945) (lf 9298086854736732602422) (lf 1318945) (lf 1318945)) (node (lf 13758931085) (lf 74769609572360) (lf 13758931085) (lf 13758931085)) (node (lf 2039929) (lf 111055640870932) (lf 2039929) (lf 2039929)) (node (lf 9298059812248247402512) (lf 945863679390810162) (lf 9298059812248247402512) (lf 9298059812248247402512))) (node (node (lf 3288719377) (lf 88519813414920) (lf 3288719377) (lf 3288719377)) (node (lf 134704738771141) (lf 7453160222693544607756) (lf 134704738771141) (lf 134704738771141)) (node (lf 3440913) (lf 82471291338774) (lf 3440913) (lf 3440913)) (lf 7822131141761518780444))))) (node (node (node (node (node (lf 1196164) (lf 9297870667660967264284) (lf 1196164) (lf 1196164)) (node (lf 7583703057) (lf 1157559253780561928) (lf 7583703057) (lf 7583703057)) (node (lf 1761367) (lf 6051225687487578062860) (lf 1761367) (lf 1761367)) (node (lf 3195157) (lf 9002893895968383074326) (lf 3195157) (lf 3195157))) (node (node (lf 43433863553039) (lf 7822176178857304195102) (lf 43433863553039) (lf 43433863553039)) (node (lf 94905178124558541550600218) (lf 738678859909857306) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675162) (lf 9002920912068589207564) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375433) (lf 909811795043631130) (lf 3375433) (lf 3375433))) (node (node (lf 84628054252200188107210772) (lf 9371900844932887904296) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1450145) (lf 17247879238) (lf 1450145) (lf 1450145)) (node (lf 9445732885817342951584) (lf 1125977980356050958) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3441021) (lf 111055640870950) (lf 3441021) (lf 3441021))) (node (node (lf 1319071) (lf 9371900852629469298742) (lf 1319071) (lf 1319071)) (node (lf 61028331806791) (lf 74770146476040) (lf 61028331806791) (lf 61028331806791)) (node (lf 1153058410180837560) (lf 909834881834975252) (lf 1153058410180837560) (lf 1153058410180837560)) (node (lf 9371900831738748370960) (lf 111055641034802) (lf 9371900831738748370960) (lf 9371900831738748370960)))) (node (node (node (lf 1188989886728962057) (lf 7895990175650529263644) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 64324987297813) (lf 88520081850380) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401673) (lf 738667309400621068) (lf 5973401673) (lf 5973401673)) (node (lf 3408159) (lf 738675004639838234) (lf 3408159) (lf 3408159))) (node (node (lf 82209907429036952849072140) (lf 7822257243650597011486) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107757) (lf 90170758348836) (lf 8389107757) (lf 8389107757)) (node (lf 14832853149) (lf 78073244581902) (lf 14832853149) (lf 14832853149)) (node (lf 3391829) (lf 90164651442212) (lf 3391829) (lf 3391829))) (node (node (lf 87421711769747) (lf 9371765740242601426990) (lf 87421711769747) (lf 87421711769747)) (node (lf 116561924366468) (lf 5239505895649074839560) (lf 116561924366468) (lf 116561924366468)) (node (lf 16980517037) (lf 1125982378402168852) (lf 16980517037) (lf 16980517037)) (node (lf 7600743184681767469072) (lf 7919419430) (lf 7600743184681767469072) (lf 7600743184681767469072))) (node (node (lf 30239724216359) (lf 9150566947541339553850) (lf 30239724216359) (lf 30239724216359)) (node (lf 1712209) (lf 882780301674709000) (lf 1712209) (lf 1712209)) (node (lf 14020102025499227619420) (lf 7919747092) (lf 14020102025499227619420) (lf 14020102025499227619420)) (node (lf 6862900447727854010392) (lf 107760058941508) (lf 6862900447727854010392) (lf 6862900447727854010392)))) (node (node (node (lf 221197) (lf 8855274910680699322396) (lf 221197) (lf 221197)) (node (lf 93696104730989123407757334) (lf 1157540562485264398) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711884953) (lf 76969169731596) (lf 16711884953) (lf 16711884953)) (node (lf 3244331) (lf 84670314496026) (lf 3244331) (lf 3244331))) (node (node (lf 29139004497941) (lf 9150566932148176764958) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228309023) (lf 17247944742) (lf 4228309023) (lf 4228309023)) (node (lf 14967070935) (lf 738668407570071566) (lf 14967070935) (lf 14967070935)) (node (lf 3539297) (lf 7453367401470543560740) (lf 3539297) (lf 3539297))) (node (node (lf 51129237069837) (lf 9298113871936450363438) (lf 51129237069837) (lf 51129237069837)) (node (lf 13490495625) (lf 639585916427550728) (lf 13490495625) (lf 13490495625)) (node (lf 13577380161132323012656) (lf 882795691481792532) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 6862900443329807499280) (lf 7919255594) (lf 6862900443329807499280) (lf 6862900443329807499280))) (node (node (lf 1342104577880981547) (lf 9298140911126400680014) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1728595) (lf 639588115450806284) (lf 1728595) (lf 1728595)) (node (lf 1153061709118423230) (lf 738672809643114518) (lf 1153061709118423230) (lf 1153061709118423230)) (node (lf 7379517368183718068248) (lf 7919747142) (lf 7379517368183718068248) (lf 7379517368183718068248)))) (node (node (node (lf 42334217707533) (lf 8043735265026314502172) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639513) (lf 115459526115348) (lf 8120639513) (lf 8120639513)) (node (lf 121510733439131) (lf 1125976880844259340) (lf 121510733439131) (lf 121510733439131)) (node (lf 3375425) (lf 1098962979258777626) (lf 3375425) (lf 3375425))) (node (node (lf 1252047979033116695) (lf 9297978760649094119464) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1056825) (lf 17247879210) (lf 1056825) (lf 1056825)) (node (lf 663585) (lf 909805195020812302) (lf 663585) (lf 663585)) (node (lf 3309943) (lf 945846089620799524) (lf 3309943) (lf 3309943))) (node (node (lf 86441664369572614550765582) (lf 7896044233139708969014) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 114912724082885) (lf 7231817306008113594376) (lf 114912724082885) (lf 114912724082885)) (node (lf 136355885252788) (lf 3355787284) (lf 136355885252788) (lf 136355885252788)) (node (lf 7379517363785671557136) (lf 111058056986666) (lf 7379517363785671557136) (lf 7379517363785671557136))) (node (node (lf 61026049810447) (lf 725156514947497992) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327135158341) (lf 76970511728652) (lf 64327135158341) (lf 64327135158341)) (node (lf 3514795) (lf 909809593067323414) (lf 3514795) (lf 3514795)) (lf 9298239960631389061144)))) (node (node (node (node (lf 11074117765) (lf 7379454319987958022172) (lf 11074117765) (lf 11074117765)) (node (lf 11879686289) (lf 88520081440780) (lf 11879686289) (lf 11879686289)) (node (lf 65427317907479) (lf 7231817308207136849932) (lf 65427317907479) (lf 65427317907479)) (node (lf 3227927) (lf 1098960780235685910) (lf 3227927) (lf 3227927))) (node (node (lf 43433863667727) (lf 9297915704756752678942) (lf 43433863667727) (lf 43433863667727)) (node (lf 137451705696443) (lf 88521021145114) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369947) (lf 9002956940865608237068) (lf 8389369947) (lf 8389369947)) (node (lf 3195211) (lf 90162772361252) (lf 3195211) (lf 3195211))) (node (node (lf 972878685320454294) (lf 9298239969427482083368) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1613893) (lf 141300801060938) (lf 1613893) (lf 1613893)) (node (lf 195720854929444) (lf 9224281842053018107918) (lf 195720854929444) (lf 195720854929444)) (node (lf 3359103) (lf 137447141163046) (lf 3359103) (lf 3359103))) (node (node (lf 1351717) (lf 9372026953419035902006) (lf 1351717) (lf 1351717)) (node (lf 43435743043599) (lf 945830694041763848) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727731871803) (lf 7382548500) (lf 68727731871803) (lf 68727731871803)) (node (lf 9372026932528314974224) (lf 137447141326898) (lf 9372026932528314974224) (lf 9372026932528314974224)))) (node (node (node (lf 92919001325701) (lf 8043591149838238384156) (lf 92919001325701) (lf 92919001325701)) (node (lf 134702859460773) (lf 88520082243596) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901717) (lf 738667312621846540) (lf 8120901717) (lf 8120901717)) (node (lf 3522847) (lf 7748371185964799000602) (lf 3522847) (lf 3522847))) (node (node (lf 97316511015053) (lf 9297996769550045495326) (lf 97316511015053) (lf 97316511015053)) (node (lf 12685107357) (lf 909817295487451172) (lf 12685107357) (lf 12685107357)) (node (lf 16980353181) (lf 675618012249899022) (lf 16980353181) (lf 16980353181)) (node (lf 3539285) (lf 1098968476816850980) (lf 3539285) (lf 3539285))) (node (node (lf 120407194820755) (lf 9150422825756193669166) (lf 120407194820755) (lf 120407194820755)) (node (lf 179226167328839) (lf 630578717172793352) (lf 179226167328839) (lf 179226167328839)) (node (lf 16913399980) (lf 84665750994964) (lf 16913399980) (lf 16913399980)) (node (lf 5829873768000938803216) (lf 111058593857574) (lf 5829873768000938803216) (lf 5829873768000938803216))) (node (node (lf 161631833538599) (lf 9372080998813587701818) (lf 161631833538599) (lf 161631833538599)) (node (lf 7583965261) (lf 9002920909869565952008) (lf 7583965261) (lf 7583965261)) (node (lf 14020102025498824769596) (lf 693636808537489430) (lf 14020102025498824769596) (lf 14020102025498824769596)) (node (lf 9297870665461944008728) (lf 9002920942854914785348) (lf 9297870665461944008728) (lf 9297870665461944008728)))) (node (node (node (lf 352271) (lf 7527172387765978988572) (lf 352271) (lf 352271)) (node (lf 12349530262) (lf 141297310679060) (lf 12349530262) (lf 12349530262)) (node (lf 67626206978075) (lf 945832893065019404) (lf 67626206978075) (lf 67626206978075)) (node (lf 3162419) (lf 84667093303322) (lf 3162419) (lf 3162419))) (node (node (lf 1243022086335823893) (lf 9372026940224896368670) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8523341855) (lf 17247387690) (lf 8523341855) (lf 8523341855)) (node (lf 14967038159) (lf 7748371179367729233934) (lf 14967038159) (lf 14967038159)) (node (lf 3260783) (lf 9224254832549881741348) (lf 3260783) (lf 3260783))) (node (node (lf 85837127663781805736280076) (lf 9298122879135705120814) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 6107537483) (lf 675614712372822024) (lf 6107537483) (lf 6107537483)) (node (lf 2007157) (lf 90167872618516) (lf 2007157) (lf 2007157)) (node (lf 6420223621556246741008) (lf 945863679390810154) (lf 6420223621556246741008) (lf 6420223621556246741008))) (node (node (lf 11879686309) (lf 9372081009808703979598) (lf 11879686309) (lf 11879686309)) (node (lf 185823505580115) (lf 639588117598289932) (lf 185823505580115) (lf 185823505580115)) (node (lf 1056893) (lf 82466190966806) (lf 1056893) (lf 1056893)) (node (lf 9297978751853001097240) (lf 9002956974950468698186) (lf 9297978751853001097240) (lf 9297978751853001097240)))) (node (node (node (lf 112710479126669) (lf 8855401011470265925660) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416622745) (lf 1157515274254319638) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066955) (lf 882782500161093644) (lf 122610245066955) (lf 122610245066955)) (node (lf 3506497) (lf 7453367395972985421850) (lf 3506497) (lf 3506497))) (node (node (lf 118208171548823) (lf 7822320299542938452008) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564861) (lf 107762944606258) (lf 1564861) (lf 1564861)) (node (lf 1827025) (lf 1125977980355821582) (lf 1827025) (lf 1827025)) (node (lf 3473785) (lf 1125990074984284196) (lf 3473785) (lf 3473785))) (node (node (lf 105014032031887) (lf 9371783759039157452854) (lf 105014032031887) (lf 105014032031887)) (node (lf 112713566560397) (lf 738665108229881864) (lf 112713566560397) (lf 112713566560397)) (node (lf 69827109511223) (lf 115454224187412) (lf 69827109511223) (lf 69827109511223)) (node (lf 8043618164838932889616) (lf 1098993765584617514) (lf 8043618164838932889616) (lf 8043618164838932889616))) (node (node (lf 12752126127) (lf 725164211529007112) (lf 12752126127) (lf 12752126127)) (node (lf 102762974726248130400632852) (lf 1125976880844013580) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3211529) (lf 82471291273238) (lf 3211529) (lf 3211529)) (lf 6346391615862070296604)))) (node (node (node (node (lf 1122313) (lf 8043537106642709839900) (lf 1122313) (lf 1122313)) (node (lf 168228903354419) (lf 738678858970333196) (lf 168228903354419) (lf 168228903354419)) (node (lf 122609976631447) (lf 693631315811188748) (lf 122609976631447) (lf 122609976631447)) (node (lf 3408153) (lf 9002920917566147346454) (lf 3408153) (lf 3408153))) (node (node (lf 113260302041231) (lf 7379481342685233922078) (lf 113260302041231) (lf 113260302041231)) (node (lf 137451705688218) (lf 88521021374490) (lf 137451705688218) (lf 137451705688218)) (node (lf 6241820701) (lf 1098955282812141580) (lf 6241820701) (lf 6241820701)) (node (lf 3539279) (lf 909817289648685092) (lf 3539279) (lf 3539279))) (node (node (lf 2080612379) (lf 9372026947921477763116) (lf 2080612379) (lf 2080612379)) (node (lf 1459212463857270853) (lf 115459526410322) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2039977) (lf 82466727706644) (lf 2039977) (lf 2039977)) (node (lf 3473791) (lf 107759522054182) (lf 3473791) (lf 3473791))) (node (node (lf 99517413531813) (lf 8043681238323460374586) (lf 99517413531813) (lf 99517413531813)) (node (lf 100949364644900102929465358) (lf 1125974681820938248) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1702429936633724986) (lf 945866977925742612) (lf 1702429936633724986) (lf 1702429936633724986)) (node (lf 6862891440528599253016) (lf 111058593857586) (lf 6862891440528599253016) (lf 6862891440528599253016)))) (node (node (node (lf 110512261177481) (lf 7822239228152575868956) (lf 110512261177481) (lf 110512261177481)) (node (lf 1098981675520925860) (lf 88520215838734) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120901657) (lf 882782497342275596) (lf 8120901657) (lf 8120901657)) (node (lf 3260711) (lf 9224110711864247484442) (lf 3260711) (lf 3260711))) (node (node (lf 7674566190327676371080) (lf 8855337962174994251806) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12684992669) (lf 17247322150) (lf 12684992669) (lf 12684992669)) (node (lf 8523604059) (lf 6051225688587089690638) (lf 8523604059) (lf 8523604059)) (node (lf 3178845) (lf 90164651507748) (lf 3178845) (lf 3178845))) (node (node (lf 981886983952629915) (lf 8855337970971087274030) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 44535120453641) (lf 630578719320277000) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574799) (lf 945840589646282772) (lf 69826572574799) (lf 69826572574799)) (node (lf 7379400270195359711248) (lf 1126034055449444390) (lf 7379400270195359711248) (lf 7379400270195359711248))) (node (node (lf 31338833174537) (lf 9298113886230101524552) (lf 31338833174537) (lf 31338833174537)) (node (lf 7583965201) (lf 9002956938666584981512) (lf 7583965201) (lf 7583965201)) (node (lf 2089087) (lf 693636813906198550) (lf 2089087) (lf 2089087)) (node (lf 7822176175558769311768) (lf 9002956971651933814852) (lf 7822176175558769311768) (lf 7822176175558769311768)))) (node (node (node (lf 614443) (lf 8855337961075482624028) (lf 614443) (lf 614443)) (node (lf 3825655849) (lf 141298250317844) (lf 3825655849) (lf 3825655849)) (node (lf 67626072694859) (lf 1125976880844193804) (lf 67626072694859) (lf 67626072694859)) (node (lf 3309875) (lf 1098962979258712090) (lf 3309875) (lf 3309875))) (node (node (lf 1237015) (lf 7822203205952626606120) (lf 1237015) (lf 1237015)) (node (lf 17114325179) (lf 10805100586) (lf 17114325179) (lf 17114325179)) (node (lf 17114587295) (lf 78070023503886) (lf 17114587295) (lf 17114587295)) (node (lf 3441009) (lf 90167872897060) (lf 3441009) (lf 3441009))) (node (node (lf 8117414157133615939724) (lf 9372026949020989390894) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 119860593524939) (lf 1125974681820758024) (lf 119860593524939) (lf 119860593524939)) (node (lf 66528305913909) (lf 107756703236116) (lf 66528305913909) (lf 66528305913909)) (node (lf 7895963147455695224848) (lf 1126007667169984554) (lf 7895963147455695224848) (lf 7895963147455695224848))) (node (node (lf 11611185293) (lf 9298239994716249522262) (lf 11611185293) (lf 11611185293)) (node (lf 120410819158163) (lf 639588120819515404) (lf 120410819158163) (lf 120410819158163)) (node (lf 2105597) (lf 909809593067290646) (lf 2105597) (lf 2105597)) (node (lf 7896107267041817853976) (lf 1126010965705277514) (lf 7896107267041817853976) (lf 7896107267041817853976)))) (node (node (node (lf 774704907479523460) (lf 9371927859933582409756) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1531963) (lf 141297310842902) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 909804095509413900) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195205) (lf 9224254827052323602458) (lf 3195205) (lf 3195205))) (node (node (lf 819742003801809042) (lf 7822347321140702724136) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 2105535) (lf 141303619682354) (lf 2105535) (lf 2105535)) (node (lf 1810641) (lf 882783596988366862) (lf 1810641) (lf 1810641)) (node (lf 3195259) (lf 111055640805414) (lf 3195259) (lf 3195259))) (node (node (lf 8191210140627843104918) (lf 7896134305132256542774) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114912724033677) (lf 738665113061720072) (lf 114912724033677) (lf 114912724033677)) (node (lf 1684415537923153974) (lf 137447141097492) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 7896107262643771342864) (lf 137447141720106) (lf 7896107262643771342864) (lf 7896107262643771342864))) (node (node (lf 12752117902) (lf 88519813185544) (lf 12752117902) (lf 12752117902)) (node (lf 121510330785989) (lf 675616912738271244) (lf 121510330785989) (lf 121510330785989)) (node (lf 3244301) (lf 909809593067388950) (lf 3244301) (lf 3244301)) (lf 6862900449926877265948)))) (node (node (node (node (lf 40134926082057) (lf 8043555121041219354652) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538661834773) (lf 88520081621004) (lf 33538661834773) (lf 33538661834773)) (node (lf 118761685926038) (lf 738667307253137420) (lf 118761685926038) (lf 118761685926038)) (node (lf 3375389) (lf 1098960780370280470) (lf 3375389) (lf 3375389))) (node (node (lf 1187857) (lf 6863008537417445982238) (lf 1187857) (lf 1187857)) (node (lf 8389107771) (lf 141297579835418) (lf 8389107771) (lf 8389107771)) (node (lf 105181121517887267174711324) (lf 78067875872782) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3277139) (lf 90167872634916) (lf 3277139) (lf 3277139))) (node (node (lf 3959676955) (lf 7600878309163263246382) (lf 3959676955) (lf 3959676955)) (node (lf 117111747289221) (lf 141304022384750) (lf 117111747289221) (lf 117111747289221)) (node (lf 16174882985) (lf 945838390622994452) (lf 16174882985) (lf 16174882985)) (node (lf 5829855753602429288464) (lf 111055641034790) (lf 5829855753602429288464) (lf 5829855753602429288464))) (node (node (lf 98967590600869) (lf 9298086856935755857978) (lf 98967590600869) (lf 98967590600869)) (node (lf 122059751022794) (lf 882780298453483528) (lf 122059751022794) (lf 122059751022794)) (node (lf 139654890217658) (lf 1126010965704917012) (lf 139654890217658) (lf 139654890217658)) (node (lf 8043483061248158040088) (lf 909834881834991684) (lf 8043483061248158040088) (lf 8043483061248158040088)))) (node (node (node (lf 900812294115631236) (lf 9371765730346996776988) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 65424633258023) (lf 1157532865903755278) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368585) (lf 76973196230668) (lf 14564368585) (lf 14564368585)) (node (lf 3457321) (lf 84667093270554) (lf 3457321) (lf 3457321))) (node (node (lf 10403111059) (lf 9371873817837565493278) (lf 10403111059) (lf 10403111059)) (node (lf 4228341807) (lf 17247551526) (lf 4228341807) (lf 4228341807)) (node (lf 6376054815) (lf 7453178238191565750286) (lf 6376054815) (lf 6376054815)) (node (lf 3440993) (lf 1098968476816916516) (lf 3440993) (lf 3440993))) (node (node (lf 15944730714125) (lf 9150512897748741242926) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027399365) (lf 9002641686692668473352) (lf 14027399365) (lf 14027399365)) (node (lf 1648386740367253550) (lf 1125984577425457172) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 8043483056850111528976) (lf 111055640870954) (lf 8043483056850111528976) (lf 8043483056850111528976))) (node (node (lf 12416524453) (lf 9372081006510169096264) (lf 12416524453) (lf 12416524453)) (node (lf 14027432137) (lf 639588114242846732) (lf 14027432137) (lf 14027432137)) (node (lf 115457138711704186097745982) (lf 7231862349700968775702) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (node (lf 7600842268271616311320) (lf 945866977925742662) (lf 7600842268271616311320) (lf 7600842268271616311320)))) (node (node (node (lf 5167521805) (lf 7822347314543632957468) (lf 5167521805) (lf 5167521805)) (node (lf 3825639449) (lf 107762944606228) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608357357895706) (lf 945832893065084940) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3424567) (lf 84667093368858) (lf 3424567) (lf 3424567))) (node (node (lf 47832447049751) (lf 7379517376979811090472) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325151) (lf 141300800765994) (lf 17114325151) (lf 17114325151)) (node (lf 778273) (lf 78073244729358) (lf 778273) (lf 778273)) (node (lf 3539313) (lf 9002920925262728740900) (lf 3539313) (lf 3539313))) (node (node (lf 52228882915351) (lf 8043618184630142189620) (lf 52228882915351) (lf 52228882915351)) (node (lf 14631420107) (lf 7231799291609604079624) (lf 14631420107) (lf 14631420107)) (node (lf 136905641074869) (lf 7382286356) (lf 136905641074869) (lf 136905641074869)) (node (lf 7822203192758487072784) (lf 134148203790378) (lf 7822203192758487072784) (lf 7822203192758487072784))) (node (node (lf 26941189349415) (lf 9372081016405773746266) (lf 26941189349415) (lf 26941189349415)) (node (lf 119860996235410) (lf 738667307118788620) (lf 119860996235410) (lf 119860996235410)) (node (lf 3350935) (lf 1125982378402299926) (lf 3350935) (lf 3350935)) (lf 7896134288639582126104))) (node (node (node (lf 918828892453707908) (lf 6420223629252828135454) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 32439015923739) (lf 141297311399958) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003407855771) (lf 76973733363724) (lf 138003407855771) (lf 138003407855771)) (node (lf 3227975) (lf 1125984577425817626) (lf 3227975) (lf 3227975))) (node (node (lf 963870386419851410) (lf 9371873823335123632168) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2105533) (lf 909834887673495620) (lf 2105533) (lf 2105533)) (node (lf 2105561) (lf 9002893891570336563214) (lf 2105561) (lf 2105561)) (node (lf 3342715) (lf 7919190054) (lf 3342715) (lf 3342715))) (node (node (lf 270367) (lf 9371873831031705026614) (lf 270367) (lf 270367)) (node (lf 14832738445) (lf 74770146443272) (lf 14832738445) (lf 14832738445)) (node (lf 113643749955258445950812216) (lf 7382384660) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 7822347307946563190800) (lf 107759522054194) (lf 7822347307946563190800) (lf 7822347307946563190800))) (node (node (lf 7583703087) (lf 909801896485855240) (lf 7583703087) (lf 7583703087)) (node (lf 134705007206597) (lf 7748308127873434304524) (lf 134705007206597) (lf 134705007206597)) (node (lf 3457297) (lf 1125982378402398230) (lf 3457297) (lf 3457297)) (lf 7895918118056491204636))))) (node (node (node (node (node (lf 9463472261) (lf 9371657643955939688476) (lf 9463472261) (lf 9463472261)) (node (lf 11879702701) (lf 88519813808136) (lf 11879702701) (lf 11879702701)) (node (lf 65426781003847) (lf 693631310979350540) (lf 65426781003847) (lf 65426781003847)) (node (lf 3293461) (lf 882787998256103446) (lf 3293461) (lf 3293461))) (node (node (lf 3154370575) (lf 7895963155152276619294) (lf 3154370575) (lf 3154370575)) (node (lf 138001394393243) (lf 88521021112346) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029609626) (lf 909804098462236684) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3457353) (lf 945840592062660634) (lf 3457353) (lf 3457353))) (node (node (lf 84628054252200188107210760) (lf 8855401018067335692328) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 2105521) (lf 17247944774) (lf 2105521) (lf 2105521)) (node (lf 958533) (lf 7748542316153569624078) (lf 958533) (lf 958533)) (node (lf 3473789) (lf 115454224252966) (lf 3473789) (lf 3473789))) (node (node (lf 1319069) (lf 9371909859828724056118) (lf 1319069) (lf 1319069)) (node (lf 44535523106831) (lf 882780298319052808) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056315) (lf 107760058925076) (lf 2056315) (lf 2056315)) (node (lf 8043744265628499492880) (lf 7382548530) (lf 8043744265628499492880) (lf 8043744265628499492880)))) (node (node (node (lf 84122371432581) (lf 8855220867485170778140) (lf 84122371432581) (lf 84122371432581)) (node (lf 93091568025198314593337364) (lf 909815644810723340) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120901719) (lf 7453223273088327909388) (lf 8120901719) (lf 8120901719)) (node (lf 3440927) (lf 7231862351899992031258) (lf 3440927) (lf 3440927))) (node (node (lf 82209907429036952849072136) (lf 8043618172535514284062) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107741) (lf 90168610865188) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 1125977980355641358) (lf 14832804045) (lf 14832804045)) (node (lf 3424597) (lf 909817289648717860) (lf 3424597) (lf 3424597))) (node (node (lf 102814874558611) (lf 7600896323561772761134) (lf 102814874558611) (lf 102814874558611)) (node (lf 47834058006599) (lf 630578715964833800) (lf 47834058006599) (lf 47834058006599)) (node (lf 16174915757) (lf 738675003700232212) (lf 16174915757) (lf 16174915757)) (node (lf 7822104113566684741648) (lf 137447141326886) (lf 7822104113566684741648) (lf 7822104113566684741648))) (node (node (lf 1324087980348211239) (lf 9298140900131284402234) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5436465225) (lf 909801896486158344) (lf 5436465225) (lf 5436465225)) (node (lf 14020102025499227619388) (lf 137447141654548) (lf 14020102025499227619388) (lf 14020102025499227619388)) (node (lf 7379409281792660979736) (lf 1126007667170000964) (lf 7379409281792660979736) (lf 7379409281792660979736)))) (node (node (node (lf 352269) (lf 9150422815860589019164) (lf 352269) (lf 352269)) (node (lf 104465954168982) (lf 141296774529038) (lf 104465954168982) (lf 104465954168982)) (node (lf 9150562459341049888920) (lf 882782497342308364) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3326251) (lf 1125984577425555482) (lf 3326251) (lf 3326251))) (node (node (lf 46731190542357) (lf 9298140884738121613342) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341879) (lf 141304022384678) (lf 8523341879) (lf 8523341879)) (node (lf 14967070927) (lf 7231862345302922264590) (lf 14967070927) (lf 14967070927)) (node (lf 3424613) (lf 7748515306650433257508) (lf 3424613) (lf 3424613))) (node (node (lf 51131384569883) (lf 9371900848231422787630) (lf 51131384569883) (lf 51131384569883)) (node (lf 972891882211803272) (lf 639585916695986184) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1657395039200477232) (lf 90164651393044) (lf 1657395039200477232) (lf 1657395039200477232)) (node (lf 7379409277394614468624) (lf 137447141163050) (lf 7379409277394614468624) (lf 7379409277394614468624))) (node (node (lf 1417261) (lf 9371927887421373104206) (lf 1417261) (lf 1417261)) (node (lf 1522266157846528083) (lf 639588115719241740) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140754602934462) (lf 9002749780780306956310) (lf 140754602934462) (lf 140754602934462)) (node (lf 7600878297068635340824) (lf 134148338384966) (lf 7600878297068635340824) (lf 7600878297068635340824)))) (node (node (node (lf 9887797121271134814221) (lf 8855392004271011168284) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 12416639157) (lf 141303619682324) (lf 12416639157) (lf 12416639157)) (node (lf 138003542139083) (lf 882782497476739084) (lf 138003542139083) (lf 138003542139083)) (node (lf 3408193) (lf 84670314594330) (lf 3408193) (lf 3408193))) (node (node (lf 87421443301523) (lf 9371765736944066543656) (lf 87421443301523) (lf 87421443301523)) (node (lf 401441) (lf 7919190049) (lf 401441) (lf 401441)) (node (lf 106390194915959185433296928) (lf 945833992576647182) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408249) (lf 9224317882944665042980) (lf 3408249) (lf 3408249))) (node (node (lf 87421577519247) (lf 8043618185729653817398) (lf 87421577519247) (lf 87421577519247)) (node (lf 14027432139) (lf 7453178234893030866952) (lf 14027432139) (lf 14027432139)) (node (lf 138554908508340) (lf 107756703268884) (lf 138554908508340) (lf 138554908508340)) (node (lf 7822239221555506102288) (lf 1098989367538040874) (lf 7822239221555506102288) (lf 7822239221555506102288))) (node (node (lf 61026049777679) (lf 1157502079175065608) (lf 61026049777679) (lf 61026049777679)) (node (lf 46734814781461) (lf 909804095509004300) (lf 46734814781461) (lf 46734814781461)) (node (lf 3547567) (lf 945838390623158294) (lf 3547567) (lf 3547567)) (lf 9372026936926361485336)))) (node (node (node (node (lf 13221601413) (lf 7600815248872875294748) (lf 13221601413) (lf 13221601413)) (node (lf 16174686353) (lf 725162012774154252) (lf 16174686353) (lf 16174686353)) (node (lf 65426780905495) (lf 693631313126834188) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277079) (lf 82471291502614) (lf 3277079) (lf 3277079))) (node (node (lf 113810124972175) (lf 6862963501421172195358) (lf 113810124972175) (lf 113810124972175)) (node (lf 1126004373065261210) (lf 141297579278362) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241869853) (lf 945832895481266188) (lf 6241869853) (lf 6241869853)) (node (lf 3244363) (lf 90163309232164) (lf 3244363) (lf 3244363))) (node (node (lf 7969822190145161576584) (lf 9372026945722454507560) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 5167980613) (lf 141300801126474) (lf 5167980613) (lf 5167980613)) (node (lf 2040049) (lf 738672804676943892) (lf 2040049) (lf 2040049)) (node (lf 3383707) (lf 107756837699622) (lf 3383707) (lf 3383707))) (node (node (lf 29140078370853) (lf 9372062982216054931510) (lf 29140078370853) (lf 29140078370853)) (node (lf 61028197556239) (lf 74774173007880) (lf 61028197556239) (lf 61028197556239)) (node (lf 69827243499579) (lf 134148203790356) (lf 69827243499579) (lf 69827243499579)) (node (lf 9372080975723843518480) (lf 945866977925742642) (lf 9372080975723843518480) (lf 9372080975723843518480)))) (node (node (node (lf 110511187370117) (lf 9371756723147742019612) (lf 110511187370117) (lf 110511187370117)) (node (lf 103366442524836) (lf 1125988426924900364) (lf 103366442524836) (lf 103366442524836)) (node (lf 5973385241) (lf 9224110704167666089996) (lf 5973385241) (lf 5973385241)) (node (lf 3309861) (lf 738675008666370074) (lf 3309861) (lf 3309861))) (node (node (lf 114908697059469) (lf 9371783745845017919518) (lf 114908697059469) (lf 114908697059469)) (node (lf 12685058221) (lf 945846092506480676) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 7231799294908138962958) (lf 1826911) (lf 1826911)) (node (lf 3359063) (lf 90167872667684) (lf 3359063) (lf 3359063))) (node (node (lf 120409073901723) (lf 9297996778346138517550) (lf 120409073901723) (lf 120409073901723)) (node (lf 1646665) (lf 630578717441228808) (lf 1646665) (lf 1646665)) (node (lf 16107798700) (lf 882790193923571732) (lf 16107798700) (lf 16107798700)) (node (lf 6198808649475800924176) (lf 115456103563302) (lf 6198808649475800924176) (lf 6198808649475800924176))) (node (node (lf 1384489) (lf 8855365006862502707272) (lf 1384489) (lf 1384489)) (node (lf 5436448785) (lf 909801899438981128) (lf 5436448785) (lf 5436448785)) (node (lf 16980599029) (lf 693636808805924886) (lf 16980599029) (lf 16980599029)) (node (lf 6420223625954293252120) (lf 909834884787814468) (lf 6420223625954293252120) (lf 6420223625954293252120)))) (node (node (node (lf 614415) (lf 7600959364060951412764) (lf 614415) (lf 614415)) (node (lf 104465954168982) (lf 141297579147284) (lf 104465954168982) (lf 104465954168982)) (node (lf 52232909905995) (lf 76973196263436) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195187) (lf 909811792090578970) (lf 3195187) (lf 3195187))) (node (node (lf 1243039678521868309) (lf 9372080983420424912926) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12819325111) (lf 107756703268897) (lf 12819325111) (lf 12819325111)) (node (lf 17114587351) (lf 9002749776382260445198) (lf 17114587351) (lf 17114587351)) (node (lf 3285391) (lf 909817289648947236) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736230924) (lf 9371909855430677545006) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 6107553867) (lf 738665108095533064) (lf 6107553867) (lf 6107553867)) (node (lf 8389599349) (lf 1125990074983677972) (lf 8389599349) (lf 8389599349)) (node (lf 7379454313390888255504) (lf 107759522054186) (lf 7379454313390888255504) (lf 7379454313390888255504))) (node (node (lf 11879686285) (lf 9298239993616737894484) (lf 11879686285) (lf 11879686285)) (node (lf 185823505596499) (lf 7453124193896525578252) (lf 185823505596499) (lf 185823505596499)) (node (lf 1056889) (lf 82466727837718) (lf 1056889) (lf 1056889)) (node (lf 9371765728147973521432) (lf 945866980341727306) (lf 9371765728147973521432) (lf 9371765728147973521432)))) (node (node (node (lf 112711552868493) (lf 8855419025868775440412) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711622837) (lf 141297310810134) (lf 16711622837) (lf 16711622837)) (node (lf 138003676356819) (lf 9002893890470824935436) (lf 138003676356819) (lf 138003676356819)) (node (lf 3522881) (lf 7748515301152875118618) (lf 3522881) (lf 3522881))) (node (node (lf 118209782161559) (lf 7896107275837910876200) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564857) (lf 111061479538738) (lf 1564857) (lf 1564857)) (node (lf 2105567) (lf 882783596854001678) (lf 2105567) (lf 2105567)) (node (lf 3506553) (lf 3355787302) (lf 3506553) (lf 3506553))) (node (node (lf 122606218076303) (lf 7896107283534492270646) (lf 122606218076303) (lf 122606218076303)) (node (lf 14832738507) (lf 738665108498317320) (lf 14832738507) (lf 14832738507)) (node (lf 66528440148023) (lf 7382319124) (lf 66528440148023) (lf 66528440148023)) (node (lf 7527172381168909221904) (lf 115456640434218) (lf 7527172381168909221904) (lf 7527172381168909221904))) (node (node (lf 11812593806) (lf 738678858701897736) (lf 11812593806) (lf 11812593806)) (node (lf 102762974726248130400518164) (lf 5682272791614206427148) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3293449) (lf 1125982378402332694) (lf 3293449) (lf 3293449)) (lf 6420178592157042720796)))) (node (node (node (node (lf 22541666230281) (lf 9297915703657241051164) (lf 22541666230281) (lf 22541666230281)) (node (lf 168229171789875) (lf 1157515273583230988) (lf 168229171789875) (lf 168229171789875)) (node (lf 122060287959250) (lf 9002704739286475030540) (lf 122060287959250) (lf 122060287959250)) (node (lf 3424537) (lf 909809596020375574) (lf 3424537) (lf 3424537))) (node (node (lf 113261375783055) (lf 7822203200455068467230) (lf 113261375783055) (lf 113261375783055)) (node (lf 4094124085) (lf 141297579507738) (lf 4094124085) (lf 4094124085)) (node (lf 8389369933) (lf 9224470992137856385036) (lf 8389369933) (lf 8389369933)) (node (lf 3162451) (lf 945846087204519972) (lf 3162451) (lf 3162451))) (node (node (lf 32437673631771) (lf 9372080991117006307372) (lf 32437673631771) (lf 32437673631771)) (node (lf 117111747322053) (lf 134151224066158) (lf 117111747322053) (lf 117111747322053)) (node (lf 1646761) (lf 882787994900283412) (lf 1646761) (lf 1646761)) (node (lf 3506559) (lf 1098986069003108390) (lf 3506559) (lf 3506559))) (node (node (lf 95119098552453) (lf 9371846811632964010042) (lf 95119098552453) (lf 95119098552453)) (node (lf 100949364644900102929432590) (lf 882780298319118344) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139105067032763) (lf 111058056986644) (lf 139105067032763) (lf 139105067032763)) (node (lf 7379400274593406222360) (lf 134148204118066) (lf 7379400274593406222360) (lf 7379400274593406222360)))) (node (node (node (lf 110512261243017) (lf 7896026204447548293148) (lf 110512261243017) (lf 110512261243017)) (node (lf 1499191) (lf 141296773971982) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 76970511876108) (lf 14564384981) (lf 14564384981)) (node (lf 3309863) (lf 84665214222362) (lf 3309863) (lf 3309863))) (node (node (lf 7674638256168252850316) (lf 9298059819944828796958) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091053) (lf 17247387686) (lf 16980091053) (lf 16980091053)) (node (lf 6376087583) (lf 693632410490978318) (lf 6376087583) (lf 6376087583)) (node (lf 3318163) (lf 909817289648783396) (lf 3318163) (lf 3318163))) (node (node (lf 981886983818403986) (lf 9298059828740921819182) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 48933166964745) (lf 7453115184498247565320) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826572574767) (lf 84669777526804) (lf 69826572574767) (lf 69826572574767)) (node (lf 7600761199080276983824) (lf 137447141720102) (lf 7600761199080276983824) (lf 7600761199080276983824))) (node (node (lf 10920724719606218145800) (lf 8855401035659521736776) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027448525) (lf 1125974681821495304) (lf 14027448525) (lf 14027448525)) (node (lf 69827243729007) (lf 738672804811276310) (lf 69827243729007) (lf 69827243729007)) (node (lf 7895963151853741735960) (lf 945863681806843972) (lf 7895963151853741735960) (lf 7895963151853741735960)))) (node (node (node (lf 9814001136677396004876) (lf 9298059818845317169180) (lf 9814001136677396004876) (lf 9814001136677396004876)) (node (lf 3825655833) (lf 2818842644) (lf 3825655833) (lf 3825655833)) (node (lf 50033349713947) (lf 882782497342373900) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326259) (lf 84670314528794) (lf 3326259) (lf 3326259))) (node (node (lf 30238650343447) (lf 9297942731852075089960) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292319) (lf 17247551530) (lf 12819292319) (lf 12819292319)) (node (lf 778333) (lf 909805195020779534) (lf 778333) (lf 778333)) (node (lf 3457393) (lf 1125990074983956516) (lf 3457393) (lf 3457393))) (node (node (lf 990895282853224588) (lf 9372062977818008420398) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 119860593524939) (lf 5682272789415183171592) (lf 119860593524939) (lf 119860593524939)) (node (lf 7852433461) (lf 4697931796) (lf 7852433461) (lf 7852433461)) (node (lf 8855193839290336739344) (lf 111055641034794) (lf 8855193839290336739344) (lf 8855193839290336739344))) (node (node (lf 12684992653) (lf 9372026971011221946454) (lf 12684992653) (lf 12684992653)) (node (lf 120410953375891) (lf 9224011624975863758860) (lf 120410953375891) (lf 120410953375891)) (node (lf 2105593) (lf 945838390623125526) (lf 2105593) (lf 2105593)) (node (lf 8043681219631762702360) (lf 1126034055449460852) (lf 8043681219631762702360) (lf 8043681219631762702360)))) (node (node (node (lf 918820095555379332) (lf 9298239962830412316700) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 67624059232307) (lf 141297310908438) (lf 67624059232307) (lf 67624059232307)) (node (lf 138003676356763) (lf 945832893065248780) (lf 138003676356763) (lf 138003676356763)) (node (lf 3293509) (lf 909811792090808346) (lf 3293509) (lf 3293509))) (node (node (lf 963857191877664914) (lf 7896134297435675148328) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1548473) (lf 17247944754) (lf 1548473) (lf 1548473)) (node (lf 2105565) (lf 7453367389375915655182) (lf 2105565) (lf 2105565)) (node (lf 3219847) (lf 115454224187430) (lf 3219847) (lf 3219847))) (node (node (lf 8191210140627843104910) (lf 8855364996966898057270) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14027432077) (lf 738665113598590984) (lf 14027432077) (lf 14027432077)) (node (lf 1684412239320891446) (lf 107756703334420) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 8043681215233716191248) (lf 107756837699634) (lf 8043681215233716191248) (lf 8043681215233716191248))) (node (node (lf 1450033) (lf 882794046778015752) (lf 1450033) (lf 1450033)) (node (lf 134705007206611) (lf 7231799293808627335180) (lf 134705007206611) (lf 134705007206611)) (node (lf 3375377) (lf 82470754467862) (lf 3375377) (lf 3375377)) (lf 7526983236581629083676)))) (node (node (node (node (lf 1188972293469110281) (lf 9297933718055750565916) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 29140480991253) (lf 88520081686540) (lf 29140480991253) (lf 29140480991253)) (node (lf 122060287959190) (lf 738667307521572876) (lf 122060287959190) (lf 122060287959190)) (node (lf 3391773) (lf 1125982378402955286) (lf 3391773) (lf 3391773))) (node (node (lf 26939175854093) (lf 7379517371482252951582) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094074909) (lf 141297579900954) (lf 4094074909) (lf 4094074909)) (node (lf 14832853205) (lf 78068144308238) (lf 14832853205) (lf 14832853205)) (node (lf 3293523) (lf 1125990074983694372) (lf 3293523) (lf 3293523))) (node (node (lf 6107160603) (lf 7822239238048180518958) (lf 6107160603) (lf 6107160603)) (node (lf 116561924391109) (lf 134151224082548) (lf 116561924391109) (lf 116561924391109)) (node (lf 16711753897) (lf 82470754238484) (lf 16711753897) (lf 16711753897)) (node (lf 6420151563962208682000) (lf 115454224416806) (lf 6420151563962208682000) (lf 6420151563962208682000))) (node (node (lf 94569275629700) (lf 9371873833230728282170) (lf 94569275629700) (lf 94569275629700)) (node (lf 999913480378728590) (lf 7453367386077380771848) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 138555311210682) (lf 115456103563284) (lf 138555311210682) (lf 138555311210682)) (node (lf 8855139800492854706200) (lf 945863679390826564) (lf 8855139800492854706200) (lf 8855139800492854706200)))) (node (node (node (lf 900812294652502148) (lf 7527109337371195686940) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 65424633258007) (lf 141296774201358) (lf 65424633258007) (lf 65424633258007)) (node (lf 16711885013) (lf 1098955282677284876) (lf 16711885013) (lf 16711885013)) (node (lf 3506473) (lf 909811792090546202) (lf 3506473) (lf 3506473))) (node (node (lf 14161207443) (lf 7896161313535881281566) (lf 14161207443) (lf 14161207443)) (node (lf 4228341791) (lf 141300800765990) (lf 4228341791) (lf 4228341791)) (node (lf 8523604047) (lf 693632415322816526) (lf 8523604047) (lf 8523604047)) (node (lf 3473761) (lf 90167872733220) (lf 3473761) (lf 3473761))) (node (node (lf 33537051025429) (lf 9298086850338686091310) (lf 33537051025429) (lf 33537051025429)) (node (lf 114912455598217) (lf 630578722541502472) (lf 114912455598217) (lf 114912455598217)) (node (lf 1648379043718479918) (lf 90162503909396) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 8855139796094808195088) (lf 115454224252970) (lf 8855139796094808195088) (lf 8855139796094808195088))) (node (node (lf 11342749833) (lf 9372081008709192351820) (lf 11342749833) (lf 11342749833)) (node (lf 14027432081) (lf 5534662810227242549260) (lf 14027432081) (lf 14027432081)) (node (lf 115457138711701987074490430) (lf 738672806958759958) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (node (lf 8855220865286147522584) (lf 111058056986694) (lf 8855220865286147522584) (lf 8855220865286147522584)))) (node (node (node (lf 5167620109) (lf 7896134290838605381660) (lf 5167620109) (lf 5167620109)) (node (lf 8120639541) (lf 107760797122580) (lf 8120639541) (lf 8120639541)) (node (lf 104576584816600607743361050) (lf 76973196328972) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3522871) (lf 909811792090644506) (lf 3522871) (lf 3522871))) (node (node (lf 1252030385236410391) (lf 7822239234749645635624) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 516145) (lf 115454224187425) (lf 516145) (lf 516145)) (node (lf 761937) (lf 78068681359374) (lf 761937) (lf 761937)) (node (lf 3211639) (lf 909817292601770020) (lf 3211639) (lf 3211639))) (node (node (lf 52228882915343) (lf 9372026952319524274228) (lf 52228882915343) (lf 52228882915343)) (node (lf 1679437) (lf 6051225685288554807304) (lf 1679437) (lf 1679437)) (node (lf 139104664330421) (lf 134148203528212) (lf 139104664330421) (lf 139104664330421)) (node (lf 8855220860888101011472) (lf 7919419434) (lf 8855220860888101011472) (lf 8855220860888101011472))) (node (node (lf 61026184060967) (lf 9372063014101892137072) (lf 61026184060967) (lf 61026184060967)) (node (lf 119861130453138) (lf 76968364245004) (lf 119861130453138) (lf 119861130453138)) (node (lf 3416479) (lf 82466727870486) (lf 3416479) (lf 3416479)) (lf 8855364980474223640600))) (node (node (node (lf 1171471) (lf 6715371534432717832222) (lf 1171471) (lf 1171471)) (node (lf 67623924949035) (lf 1157559254720086038) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407790235) (lf 1125976880844423180) (lf 138003407790235) (lf 138003407790235)) (node (lf 3260743) (lf 7748542322750639390746) (lf 3260743) (lf 3260743))) (node (node (lf 1253401) (lf 7896161319033439420456) (lf 1253401) (lf 1253401)) (node (lf 1515697) (lf 945863684692525124) (lf 1515697) (lf 1515697)) (node (lf 1777825) (lf 882783600209592334) (lf 1777825) (lf 1777825)) (node (lf 3375485) (lf 137447141097510) (lf 3375485) (lf 3375485))) (node (node (lf 270365) (lf 7896161326730020814902) (lf 270365) (lf 270365)) (node (lf 8117504253868195217548) (lf 909801896485896200) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13872528070710125068344) (lf 7919255572) (lf 13872528070710125068344) (lf 13872528070710125068344)) (node (lf 9298086833846011674640) (lf 1098986069003108402) (lf 9298086833846011674640) (lf 9298086833846011674640))) (node (node (lf 3288702993) (lf 945844441561317384) (lf 3288702993) (lf 3288702993)) (node (lf 990910679573217476) (lf 9002686724887965515788) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3490065) (lf 882787995034877974) (lf 3490065) (lf 3490065)) (lf 8043492070646436053020))))) (node (node (node (node (node (lf 11074084997) (lf 6715371533333206204444) (lf 11074084997) (lf 11074084997)) (node (lf 11879702673) (lf 1125988426656464904) (lf 11879702673) (lf 11879702673)) (node (lf 47834326425623) (lf 693631311247785996) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162391) (lf 909809593067552790) (lf 3162391) (lf 3162391))) (node (node (lf 5301854223) (lf 8043537107742221467678) (lf 5301854223) (lf 5301854223)) (node (lf 138001528610971) (lf 141297579245594) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241869909) (lf 9224281840953506480140) (lf 6241869909) (lf 6241869909)) (node (lf 3490121) (lf 84670315085850) (lf 3490121) (lf 3490121))) (node (node (lf 84628054252200188107194376) (lf 9298122875837170237480) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105505) (lf 141304022384710) (lf 2105505) (lf 2105505)) (node (lf 958501) (lf 9002920913168100835342) (lf 958501) (lf 958501)) (node (lf 3506557) (lf 7382384678) (lf 3506557) (lf 3506557))) (node (node (lf 1319065) (lf 9150666024534118629430) (lf 1319065) (lf 1319065)) (node (lf 52232104534087) (lf 74771488653320) (lf 52232104534087) (lf 52232104534087)) (node (lf 69827377979483) (lf 1126007667169984532) (lf 69827377979483) (lf 69827377979483)) (node (lf 9298122862643030704144) (lf 134148203790386) (lf 9298122862643030704144) (lf 9298122862643030704144)))) (node (node (node (lf 92918464454789) (lf 9297942725255005323292) (lf 92918464454789) (lf 92918464454789)) (node (lf 93091568025198314593222676) (lf 945844441829752844) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973401625) (lf 7748371178268217606156) (lf 5973401625) (lf 5973401625)) (node (lf 3473695) (lf 738675005982015514) (lf 3473695) (lf 3473695))) (node (node (lf 82209907429036952849055752) (lf 8855274911780210950174) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685107381) (lf 882795697723179044) (lf 12685107381) (lf 12685107381)) (node (lf 14832803997) (lf 5682272792713718054926) (lf 14832803997) (lf 14832803997)) (node (lf 3473749) (lf 945846087204552740) (lf 3473749) (lf 3473749))) (node (node (lf 120407060603027) (lf 8043618181331607306286) (lf 120407060603027) (lf 120407060603027)) (node (lf 179225630408775) (lf 5534653800828964536328) (lf 179225630408775) (lf 179225630408775)) (node (lf 16980222125) (lf 84664945688596) (lf 16980222125) (lf 16980222125)) (node (lf 7895891089861657165840) (lf 945866977925742630) (lf 7895891089861657165840) (lf 7895891089861657165840))) (node (node (lf 161631296618535) (lf 9371927876426256826426) (lf 161631296618535) (lf 161631296618535)) (node (lf 7583965263) (lf 1125974681821167624) (lf 7583965263) (lf 7583965263)) (node (lf 114852675792889672658288700) (lf 1126034055449444372) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (node (lf 7600770210677578252312) (lf 7748542345840383574084) (lf 7600770210677578252312) (lf 7600770210677578252312)))) (node (node (node (lf 614413) (lf 9297996768450533867548) (lf 614413) (lf 614413)) (node (lf 12752191671) (lf 141296774594574) (lf 12752191671) (lf 12752191671)) (node (lf 1794139) (lf 76970511908876) (lf 1794139) (lf 1794139)) (node (lf 3457325) (lf 84665751126042) (lf 3457325) (lf 3457325))) (node (node (lf 46732801155093) (lf 9371927861033094037534) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243487) (lf 3355787297) (lf 4228243487) (lf 4228243487)) (node (lf 17114587355) (lf 738668408912248846) (lf 17114587355) (lf 17114587355)) (node (lf 3211631) (lf 882795694300626980) (lf 3211631) (lf 3211631))) (node (node (lf 51129237020685) (lf 8855401021365870575662) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663051) (lf 7231763262812585050120) (lf 1663051) (lf 1663051)) (node (lf 1974481) (lf 909817289648668692) (lf 1974481) (lf 1974481)) (node (lf 7822131135164449013776) (lf 107756837699626) (lf 7822131135164449013776) (lf 7822131135164449013776))) (node (node (lf 11068316686594672508940) (lf 9298239990318203011150) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1522266157846528083) (lf 639588116256112652) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2105473) (lf 738672810179985430) (lf 2105473) (lf 2105473)) (node (lf 7896026202248525037592) (lf 1126034055449444422) (lf 7896026202248525037592) (lf 7896026202248525037592)))) (node (node (node (lf 86321394720901) (lf 9371900838335818137628) (lf 86321394720901) (lf 86321394720901)) (node (lf 12416639129) (lf 137449758998548) (lf 12416639129) (lf 12416639129)) (node (lf 121510733373595) (lf 7453367388276404027404) (lf 121510733373595) (lf 121510733373595)) (node (lf 3440961) (lf 1125984577425653786) (lf 3440961) (lf 3440961))) (node (node (lf 100615582834835) (lf 8043618178033072422952) (lf 100615582834835) (lf 100615582834835)) (node (lf 1056817) (lf 17247944746) (lf 1056817) (lf 1056817)) (node (lf 1827037) (lf 1098956382188945422) (lf 1827037) (lf 1827037)) (node (lf 3424633) (lf 1098968476817408036) (lf 3424633) (lf 3424633))) (node (node (lf 105014032031895) (lf 8855274924974350483510) (lf 105014032031895) (lf 105014032031895)) (node (lf 121509793849541) (lf 7748326140072920563720) (lf 121509793849541) (lf 121509793849541)) (node (lf 1135043461982617780) (lf 4697964564) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 9297978747454954586128) (lf 111058593857578) (lf 9297978747454954586128) (lf 9297978747454954586128))) (node (node (lf 91277957943850287122169870) (lf 141296371138568) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135158293) (lf 1098955282677137420) (lf 64327135158293) (lf 64327135158293)) (node (lf 3383707) (lf 82470754402326) (lf 3383707) (lf 3383707)) (lf 9372080980121890029592)))) (node (node (node (node (lf 13221798021) (lf 7822176177757792567324) (lf 13221798021) (lf 13221798021)) (node (lf 8855234388183685070992) (lf 1157507577001721868) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511432038939215052822) (lf 7453178237092054122508) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293463) (lf 1125982378402562070) (lf 3293463) (lf 3293463))) (node (node (lf 113811198828687) (lf 8043555122140730982430) (lf 113811198828687) (lf 113811198828687)) (node (lf 1126004373065261210) (lf 141297579343898) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241820749) (lf 9224317869750525509644) (lf 6241820749) (lf 6241820749)) (node (lf 3391821) (lf 882795691481808932) (lf 3391821) (lf 3391821))) (node (node (lf 972878685320454280) (lf 9372080988917983051816) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 5704851525) (lf 1157562556744679498) (lf 5704851525) (lf 5704851525)) (node (lf 1974441) (lf 82465922400276) (lf 1974441) (lf 1974441)) (node (lf 3408255) (lf 909834881834975270) (lf 3408255) (lf 3408255))) (node (node (lf 3557105701) (lf 9372080996614564446262) (lf 3557105701) (lf 3557105701)) (node (lf 61029271330887) (lf 1098953083654062088) (lf 61029271330887) (lf 61029271330887)) (node (lf 1702429936701104218) (lf 7919419412) (lf 1702429936701104218) (lf 1702429936701104218)) (node (lf 5829873772398985314328) (lf 111058056986674) (lf 5829873772398985314328) (lf 5829873772398985314328)))) (node (node (node (lf 92919001391241) (lf 6863008536317934354460) (lf 92919001391241) (lf 92919001391241)) (node (lf 1098981675520925860) (lf 141296773939214) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120901705) (lf 76968632827916) (lf 8120901705) (lf 8120901705)) (node (lf 3162407) (lf 9002749782979330211866) (lf 3162407) (lf 3162407))) (node (node (lf 97316511015049) (lf 7600959365160463040542) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685058205) (lf 2818883617) (lf 12685058205) (lf 12685058205)) (node (lf 6376087639) (lf 675618014128947214) (lf 6376087639) (lf 6376087639)) (node (lf 3359067) (lf 1125990074983727140) (lf 3359067) (lf 3359067))) (node (node (lf 837756402579759250) (lf 9371783754641110941742) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 48933166964805) (lf 630578717978099720) (lf 48933166964805) (lf 48933166964805)) (node (lf 16913105068) (lf 84667093172244) (lf 16913105068) (lf 16913105068)) (node (lf 6420169578360718196752) (lf 1098993765584617510) (lf 6420169578360718196752) (lf 6420169578360718196752))) (node (node (lf 22542605918217) (lf 9298086864632337252424) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965257) (lf 9224281838754483224584) (lf 7583965257) (lf 7583965257)) (node (lf 16980549821) (lf 7231817313704694988822) (lf 16980549821) (lf 16980549821)) (node (lf 6715371531134182948888) (lf 9224281871739832057924) (lf 6715371531134182948888) (lf 6715371531134182948888)))) (node (node (node (lf 352283) (lf 7822320292945868685340) (lf 352283) (lf 352283)) (node (lf 12752183446) (lf 90170758299668) (lf 12752183446) (lf 12752183446)) (node (lf 52232909840411) (lf 1098955282677317644) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227955) (lf 945840589646413850) (lf 3227955) (lf 3227955))) (node (node (lf 1243039680132481045) (lf 6715398561528040243240) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12819325103) (lf 107762944606250) (lf 12819325103) (lf 12819325103)) (node (lf 14967038111) (lf 78068144455694) (lf 14967038111) (lf 14967038111)) (node (lf 3375473) (lf 945846087204782116) (lf 3375473) (lf 3375473))) (node (node (lf 121506572230797) (lf 9371927869829187059758) (lf 121506572230797) (lf 121506572230797)) (node (lf 1486237360290627659) (lf 74769609424904) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 68727597867093) (lf 2818883604) (lf 68727597867093) (lf 68727597867093)) (node (lf 7600815242275805528080) (lf 1098986069003108394) (lf 7600815242275805528080) (lf 7600815242275805528080))) (node (node (lf 103915460010125) (lf 9372026969911710318676) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410953392339) (lf 7748272099076415275020) (lf 120410953392339) (lf 120410953392339)) (node (lf 1056881) (lf 882787994900414486) (lf 1056881) (lf 1056881)) (node (lf 8043618169236979400728) (lf 1126010965705211978) (lf 8043618169236979400728) (lf 8043618169236979400728)))) (node (node (node (lf 112710479093893) (lf 9150566931048665137180) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416524441) (lf 82466190925846) (lf 12416524441) (lf 12416524441)) (node (lf 122610245066907) (lf 882782500697964556) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 882790196742488090) (lf 3547567) (lf 3547567))) (node (node (lf 100615985488019) (lf 8855337967672552390696) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564849) (lf 115459526115378) (lf 1564849) (lf 1564849)) (node (lf 1826977) (lf 909805195020877838) (lf 1826977) (lf 1826977)) (node (lf 3539321) (lf 107756703268902) (lf 3539321) (lf 3539321))) (node (node (lf 122608365592719) (lf 9371846809433940754486) (lf 122608365592719) (lf 122608365592719)) (node (lf 13758980237) (lf 738665109035188232) (lf 13758980237) (lf 13758980237)) (node (lf 69826975031351) (lf 134148203560980) (lf 69826975031351) (lf 69826975031351)) (node (lf 7600959357463881646096) (lf 1126015363751493674) (lf 7600959357463881646096) (lf 7600959357463881646096))) (node (node (lf 104465417232526) (lf 1157515273314795528) (lf 104465417232526) (lf 104465417232526)) (node (lf 119311307530437) (lf 6051207673089068548108) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326217) (lf 882787994900512790) (lf 3326217) (lf 3326217)) (lf 6641539521041959993372)))) (node (node (node (node (lf 40133852274697) (lf 9371702679952213475356) (lf 40133852274697) (lf 40133852274697)) (node (lf 168229171806259) (lf 88520081588236) (lf 168229171806259) (lf 168229171806259)) (node (lf 999917878962176150) (lf 693631316348059660) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3490073) (lf 9224281846451064619030) (lf 3490073) (lf 3490073))) (node (node (lf 927837191354318991) (lf 6862999530218191224862) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094124077) (lf 909815645750247450) (lf 4094124077) (lf 4094124077)) (node (lf 6241755165) (lf 1125976880844816396) (lf 6241755165) (lf 6241755165)) (node (lf 3195219) (lf 90167335764004) (lf 3195219) (lf 3195219))) (node (node (lf 50029859676187) (lf 6863008546213539004462) (lf 50029859676187) (lf 50029859676187)) (node (lf 112713432342661) (lf 141303619682414) (lf 112713432342661) (lf 112713432342661)) (node (lf 16712081609) (lf 82468069883924) (lf 16712081609) (lf 16712081609)) (node (lf 3539327) (lf 107760058925094) (lf 3539327) (lf 3539327))) (node (node (lf 99517145063557) (lf 8043699252721969889338) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912858300559) (lf 909801896485994504) (lf 114912858300559) (lf 114912858300559)) (node (lf 140204578660539) (lf 1098989367538040852) (lf 140204578660539) (lf 140204578660539)) (node (lf 7822122132363240767512) (lf 134148338384946) (lf 7822122132363240767512) (lf 7822122132363240767512)))) (node (node (node (lf 756688309946753156) (lf 8855256896282189807644) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 31339772698647) (lf 141296774037518) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384969) (lf 909804095509151756) (lf 14564384969) (lf 14564384969)) (node (lf 3326247) (lf 84665751093274) (lf 3326247) (lf 3326247))) (node (node (lf 7674638256168252850312) (lf 8043699237328807100446) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16980091037) (lf 107762944606246) (lf 16980091037) (lf 16980091037)) (node (lf 6376054863) (lf 693632410759413774) (lf 6376054863) (lf 6376054863)) (node (lf 3375457) (lf 945846087204618276) (lf 3375457) (lf 3375457))) (node (node (lf 981886983952621714) (lf 7822347324439237607470) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12101460473106039095304) (lf 7748263089678137262088) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 62129856700463) (lf 1098962979258581012) (lf 62129856700463) (lf 62129856700463)) (node (lf 7822122127965194256400) (lf 107756703334442) (lf 7822122127965194256400) (lf 7822122127965194256400))) (node (node (lf 10920724719606218129416) (lf 9298239987019668127816) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027448521) (lf 1098953083788886024) (lf 14027448521) (lf 14027448521)) (node (lf 69827243728991) (lf 738672805079711766) (lf 69827243728991) (lf 69827243728991)) (node (lf 8855193843688383250456) (lf 9224317900536851087428) (lf 8855193843688383250456) (lf 8855193843688383250456)))) (node (node (node (lf 1155085) (lf 9371846795140289593372) (lf 1155085) (lf 1155085)) (node (lf 8120639543) (lf 10804871188) (lf 8120639543) (lf 8120639543)) (node (lf 67626072694811) (lf 76970511974412) (lf 67626072694811) (lf 67626072694811)) (node (lf 3391797) (lf 1125984577425588250) (lf 3391797) (lf 3391797))) (node (node (lf 47830836387863) (lf 9371729708147047514152) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325175) (lf 111055640805409) (lf 17114325175) (lf 17114325175)) (node (lf 778329) (lf 945833992576614414) (lf 778329) (lf 778329)) (node (lf 3482023) (lf 7748542328248197529636) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 9372080992216517935150) (lf 1302559) (lf 1302559)) (node (lf 13826097355) (lf 675614713446580232) (lf 13826097355) (lf 13826097355)) (node (lf 139104933028053) (lf 111055640772628) (lf 139104933028053) (lf 139104933028053)) (node (lf 9297915697060171284496) (lf 115454224416810) (lf 9297915697060171284496) (lf 9297915697060171284496))) (node (node (lf 846773498580074636) (lf 9372081014206750490710) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119861130461395) (lf 675616911396077580) (lf 119861130461395) (lf 119861130461395)) (node (lf 2105585) (lf 1098960780235423766) (lf 2105585) (lf 2105585)) (lf 8855337958876459368472))) (node (node (node (lf 918828891648401540) (lf 9372026939125384740892) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 67624059232283) (lf 882794047717539862) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003407855819) (lf 76973196492812) (lf 138003407855819) (lf 138003407855819)) (node (lf 3162439) (lf 84669777887258) (lf 3162439) (lf 3162439))) (node (node (lf 963870386017198226) (lf 8855364989270316662824) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1548465) (lf 141304022384690) (lf 1548465) (lf 1548465)) (node (lf 1810593) (lf 7748515294555805351950) (lf 1810593) (lf 1810593)) (node (lf 3244411) (lf 7382319142) (lf 3244411) (lf 3244411))) (node (node (lf 8191210140627843072142) (lf 9150512902146787754038) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 121509793800333) (lf 9224110701968642834440) (lf 121509793800333) (lf 121509793800333)) (node (lf 1684415537855774774) (lf 4698030100) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 8855337954478412857360) (lf 909834881834975282) (lf 8855337954478412857360) (lf 8855337954478412857360))) (node (node (lf 3288719401) (lf 1157532865501102088) (lf 3288719401) (lf 3288719401)) (node (lf 134704470319301) (lf 675616914617319436) (lf 134704470319301) (lf 134704470319301)) (node (lf 3408145) (lf 1098960780235522070) (lf 3408145) (lf 3408145)) (lf 7600770212876601507868)))) (node (node (node (node (lf 1188989885655154697) (lf 7600842270470639566876) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 64324987412517) (lf 882794047046451212) (lf 64324987412517) (lf 64324987412517)) (node (lf 122060220809366) (lf 738667308058443788) (lf 122060220809366) (lf 122060220809366)) (node (lf 3490077) (lf 738675003834531866) (lf 3490077) (lf 3490077))) (node (node (lf 26939175854089) (lf 7822239229252087496734) (lf 26939175854089) (lf 26939175854089)) (node (lf 8389107765) (lf 1157562553523453978) (lf 8389107765) (lf 8389107765)) (node (lf 14832853197) (lf 78068681179150) (lf 14832853197) (lf 14832853197)) (node (lf 3342675) (lf 90163309264932) (lf 3342675) (lf 3342675))) (node (node (lf 50031738740763) (lf 7896026214343152943150) (lf 50031738740763) (lf 50031738740763)) (node (lf 112163609419908) (lf 1126034058066739316) (lf 112163609419908) (lf 112163609419908)) (node (lf 136355549610152) (lf 1098960780235292692) (lf 136355549610152) (lf 136355549610152)) (node (lf 6715299469142098378768) (lf 7382548518) (lf 6715299469142098378768) (lf 6715299469142098378768))) (node (node (lf 98967322140804) (lf 8043735281518988918842) (lf 98967322140804) (lf 98967322140804)) (node (lf 999913480378728590) (lf 7748515291257270468616) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139654822838458) (lf 1098993765584617492) (lf 139654822838458) (lf 139654822838458)) (node (lf 6198817661073102192664) (lf 107759522070596) (lf 6198817661073102192664) (lf 6198817661073102192664)))) (node (node (node (lf 900812294652559497) (lf 7822257242551085383708) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 34638307581975) (lf 909815644944941070) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368537) (lf 76973733101580) (lf 14564368537) (lf 14564368537)) (node (lf 3522857) (lf 945840589646381082) (lf 3522857) (lf 3522857))) (node (node (lf 14161240211) (lf 8855392005370522796062) (lf 14161240211) (lf 14161240211)) (node (lf 8523341883) (lf 17247879206) (lf 8523341883) (lf 8523341883)) (node (lf 6375989279) (lf 738668406764765198) (lf 6375989279) (lf 6375989279)) (node (lf 3490145) (lf 1125990074983792676) (lf 3490145) (lf 3490145))) (node (node (lf 51129237069845) (lf 9371873826633658515502) (lf 51129237069845) (lf 51129237069845)) (node (lf 14564270277) (lf 9224002615577585745928) (lf 14564270277) (lf 14564270277)) (node (lf 1648386740299874350) (lf 90162772344852) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 9297861653864642740240) (lf 7382384682) (lf 9297861653864642740240) (lf 9297861653864642740240))) (node (node (lf 828759099802157192) (lf 7896161339924160348238) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14027399313) (lf 5682236762817187397644) (lf 14027399313) (lf 14027399313)) (node (lf 140204578693311) (lf 7453223278585886048278) (lf 140204578693311) (lf 140204578693311)) (node (lf 9297942723055982067736) (lf 1098989367538040902) (lf 9297942723055982067736) (lf 9297942723055982067736)))) (node (node (node (lf 24740957921293) (lf 8855364982673246896156) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825541145) (lf 10805100564) (lf 3825541145) (lf 3825541145)) (node (lf 121510733439179) (lf 1098955282677383180) (lf 121510733439179) (lf 121510733439179)) (node (lf 3506491) (lf 945840589646479386) (lf 3506491) (lf 3506491))) (node (node (lf 1252047977422454807) (lf 7896026211044618059816) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 516129) (lf 115459526115370) (lf 516129) (lf 516129)) (node (lf 1056861) (lf 882783596853936142) (lf 1056861) (lf 1056861)) (node (lf 3252619) (lf 9224281854147646013476) (lf 3252619) (lf 3252619))) (node (node (lf 52231030431771) (lf 9372080995515052818484) (lf 52231030431771) (lf 52231030431771)) (node (lf 100344237589254090412032012) (lf 693629111956094984) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 138555110105300) (lf 7919157268) (lf 138555110105300) (lf 138555110105300)) (node (lf 9297942718657935556624) (lf 137447141326890) (lf 9297942718657935556624) (lf 9297942718657935556624))) (node (node (lf 25841409253391) (lf 9372081028500401651824) (lf 25841409253391) (lf 25841409253391)) (node (lf 1744981) (lf 76968632680460) (lf 1744981) (lf 1744981)) (node (lf 3449251) (lf 882787994900447254) (lf 3449251) (lf 3449251)) (lf 8855401009271242670104))) (node (node (node (lf 25840603766799) (lf 7379454321087469649950) (lf 25840603766799) (lf 25840603766799)) (node (lf 67623924949019) (lf 88520753332246) (lf 67623924949019) (lf 67623924949019)) (node (lf 9224371956933029675210) (lf 7748542315054057996300) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293511) (lf 909811794506760218) (lf 3293511) (lf 3293511))) (node (node (lf 13745439023113) (lf 8855392010868080934952) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515681) (lf 141300800766022) (lf 1515681) (lf 1515681)) (node (lf 2105553) (lf 9224254820455253835790) (lf 2105553) (lf 2105553)) (node (lf 3391869) (lf 107756703334438) (lf 3391869) (lf 3391869))) (node (node (lf 270361) (lf 8855392018564662329398) (lf 270361) (lf 270361)) (node (lf 1695823) (lf 74774709846024) (lf 1695823) (lf 1695823)) (node (lf 16712114393) (lf 137447141163028) (lf 16712114393) (lf 16712114393)) (node (lf 8855391997673941401616) (lf 107760058925106) (lf 8855391997673941401616) (lf 8855391997673941401616))) (node (node (lf 3288670225) (lf 1157540562082611208) (lf 3288670225) (lf 3288670225)) (node (lf 1098999269854716114) (lf 675616917838544908) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3522833) (lf 7453367393773962166294) (lf 3522833) (lf 3522833)) (lf 8855148809891132719132))))))
set_option maxRecDepth 524288 in
private def p25517 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17442eb89df05f62b048468003017613d4183815110ee0a9424c908b0fca20b42a580bd02fe015c2e384ed0c3a1bfc0a585a7022e161424189d8905b174c2e885d713be17544ee84fb09ea0c1c18082fb017a02ec11883ff02a225744e7882d0aa22992560d08d0ba2175c84587e506020bec7ec8003158208c42eb85d50ba6174427d84ed06020bcc122855f045e03644ea83d1082d2b062eb85d50ba617444ae85610ba617442eb89df0baa27742a88ac0a1230c0417d8232a11b13fc27d83050602002c002800d037e0d148374fd99fb20bcc18281ea9fb329b42e885d71fb2254a354c6150dd217e22f1c5e30d51422e844908d0bae17442ea89dd01ca422c07480e70176232c43b89d5045e15b454e8115200226a232ec5e50cb942368468002a11f078c55f46598e1a1962846c4fb060e0c04002810ea11713d418382fb211202ec0a85089860e0c0427d810aa10f1bb4842c6c10c2d41ae0fd854495772aec56a81e116050536152814c853f154414f4af3835a147a560caf315820c041798a7d048a41aa35bd0810d6d17ee30a86e90d7517862f085fa8d63179435850838d9e42063868620a0bf417c352507f820e40340a6507d8aee41ee32686dd8dea1b7283cc3c91fee084a83bc6330ca2084a83ac1bd033d41ce2ea85d30ba227842b689d6a0e313942be903f0d753f9e57a8fe7158541be2eb85d50a3d41b61a1831ea0d708e411750698bca17fa833c2e90cce177c373857ca0cb171c831c6e50af9418627f8307060a00cc05c5055848e08ec117500d8c3a1c043094fe18bc21b524c6c5d70ba614aa4c2c57d06721bac342c6d70d0920b606380c5105925be00580028c7f179431f49598baa174c18082fb0ace0c8c007822c8327064c11949238ce219da472c57d0a9610023b4c2030766029a117c5d10baa26342eb85d309f613d4294822f0ed210ac217898312de0c541fe47cd84060ecc2a2429f853e16aa3b4c22f0bae174c294852b0ba213d418382fb0ed21f3441d807102a91f362e885d5131a175c4c585d3131e171c27d83070602126415285ab0cea1bfc170826104c6177447287cd0da2043c2a28035075e25ba3b4c5d10baa26342e9898f09f613d42a5854f201919d615284990afa16ac37284dd8e021bfa117c5d70ba614a429585d10baa26344c5898f0b8e13d418382fb045e239413082010cea248c2be86e50dce17742ef86ff0da6151426e83b30b561da4152806d20a9248e2e885d5131a13ec1838301084a10ac2178433130a260c4b787cd07a23f8233ac5d30ba217544c6854d131d08be2eb85d30a56175418082fb045e15840c9822c8a2b1ad433a422f8ba214542eb85d30a560c04491822f12b1248e2e885d5131a25bc21785d713160ebc2e9898f0b8e0c14179855104ba15f43738ac1162e177c369854503ba07ac491505f8dd21c0a82ec5e50c31416e1168560a0b308042a2505789ea0c1c17d8154a0ab055441d5053960e0e2458d505182ca04c2010c0210c5f18bc2f4c6f10bd1407e2e985d10b3211ec7fd46378c6e407c194504f817e000a40ec453079520662e884d10a0508261048193037d0a8e151829b052e2072151c8190546211a826c2f309da05d2092c1250005412e0c28150a07b139481e83eca0930abc0c2812702a1411e1ec84808f43020c04087a0a08b10ec1ff439d876e1314527839d0a060d44821c43b0645288650f8a210611294e18a84a506f9293e24e849f064524c65298a4f06111eee3d3807f0f7522be33282e88f8b036c3e2439d876e0e72449c8af0106020444948af915e01fc49850418bca1b0a81fc5df0dcd233e47282c9119d054e0c284a900e2054a81ec6b90d471c0435146bf8bc61afc272470b8e1a1c2a304c6f50c11195e3808656a077089c17486570e02199250ac27f1e6d284e50a8a13061140e610482ad0326075a81bc187021a13ec184422f83260ab4117503595962b241844ab195622acc1845033879a40468088608821b061c086417183060b440b84631a02218c2809c40720260ca22dec5c9097216f2818c5c90b7940be380861ca05b0ba436a86d70cd140ae34c86f78dbe1bda356c70d0d5940a636786918e1a1a42813c6330c1b1b3430645358bae174c2e889cb0a6a271a812c1e103ca28d233fc4f509da0c1c179812b090602f40b946458d6a19fa2edc5db0c89408e2ed8636a04318dc195901f8bb61a022ecc5d90355407611d8fed201d406e33f86b50c69406633c832aa02f101480ac32b20270f3433cc67920231bd434b468d8dbe1a32807c23b042d40361ff8982a01700341b58322a01319c434a46018de218024bac5390a6a25d2803c23b080a3fe2802c2151fee0f2a801c6b50d39400617d82f305111a6e366869a930f0d4429449778bae17542e8898d130e14cc4bb4fff835a06a27fec3690a513fee2e985d105f60bcc144859a9ff30f3410b8ff78d3a1ad43294ff583ca06aa582cb1907122c127f9c00d00053fc60d485d98c62176432682169fdf04ec0684fed83563fae7ee864c9fd3084c32685d90c6206a27f3c23915013f962eb85d30a51194636686509fc702a404a49558ade2552345cfdf0d1519c637886709fc3000c016810e9fbf1bd433c46438dbe190a320c6411fbb1bd43184fdb87120caa7ecca7b03c229ca7ebc1e10355) (q (ReplayFast.packedGroup 6 0xc1c07780b90f1602342e989df013a03b42a78551139e257452989b920de005c4f2805f0326244a076c5d10baa175c4ee830505e60bec180803501a6023c81b87e504c610cc2e989df0b8e19d204ec4ff01de023427a837d0ba217542eb89dd060a0bcc17d8301006a034c04790370fca098c219830701721e2c2e989df054a12640be85c709f613b42a586670b561bfc2ee86b90dca15ec20c89d50812102c51489ff01421392047c5d30ba2175c4ef85d513ba171c47287e50866098c047854b0ce9023e2e985d10bae277c24c82a50026023c4e780ed11ca1f942ea89dd0866098c04e80c312ba0c0417d8230813b05f404e40ed806a034c2eb85d109f613b4183830105e604440b988cb022e10944ec408f811a00d406985d30ba2175c4ef82a5093217544ee85c709f613d4276830706020bcc2a7842b011e04440b988cb022e276424284810b0a0f0c2d387030bbe1a941f580c505b9023e2e885d50bae27742e989df006a034c152849909f60c1c18080f0811b00d406985d30ba2175c4ef82a5093217544ee84fb060e0c040768111011e004c04689cf01e30b74215817d04c6031404ec107201a0522046c08f01da175c2e8808d13b211e401a84fb09ea02741fe809f8012000a04ec47d01a6175c2e884fb060e0c04179867f0216232c54e87e4811f03b42eb85d1011a276423e803501a60c1418082fb05e640dc3f2808f0cfe2a74465408f8bae174404e808f139d02762e885d50bae277418282f305f60c0401a80d3206e1f9413184330ba6277c2e3854f1fb2027a047c0030ba2175c18282f305f60c0401a80d3206e1f9427f830701de02e43c580ed011a276423c808f137241bc00b89e500be244c7f28195013a27bc28489f6811f13ec27a831907f902362eb85d101e212bc4ea803501a613ec27684b113920bcc18384b5119605dc20b83c30ba6277c24c80ed02220d1c26c807d011a1e2c047895303f2095c2f386af08ba161422380bf027204d417d828a84af00d406985d30ba2175c4ef82a5093205f4182830105f60bcc2fa861b014a052400980ff206e1f92078c5d30ba2175c4ef80f11352162c12b40f181e20bec179828a848b0c04179824484af03b408883470ba617442eb89df054a12642ea89dd0b8e0c0417d845b0d5e179c37e85a70a961544118895c81e3111c2e985d10b3103b601a80d30bae174c2e884ed060e0bcc0b988cb01da276408b80f10b322a7a078c5d30ba2175c4ef82fb05e616142c580f081db00d406985d10bae13ec183830105ba17442eb80ed04ae273c0628a4c81db17442eb82f309da00d4069830702e6232c17d815b022a26a433289cf11ca1f9406280ed0b0a0a3a472c03501a64222332c5d10bae00d4069830709f60c04212c25705bb042c3f242578ba2175c17984ed006a034c1838173119613ec06b89d5079e1062076c5d30ba2175c4ef82a5093205f407785d513ba171c27f8307060a153c21585a70dfe177430986b909ca3f941a889c907520e943c589b9017241840188013121a1f94130810681cb0f3c1fe409d8bae17440048317063626e44e7809d01c9039e2eb85d30a6100d601a85dd0dfe174c2e885d713be0a9424c85d513ba171c18082fb053e16ac4ae854b046103962e885d709fe0c1418380ef01721e2c27d8301021e279c00b87e4813f17442eb86ff0ba6277c15284990baa27742e3854f0b5502762eb85d109f60c1c18080c5021e1f9201ac5d10bae05f407785d513ba171c27f84fb09ea0c1c18286130dca00d43f2843304c604140818013018a02e44e7878b002e26e447283151fc900d627d83070602042c07785d10baa175c27f8307060a00d43c580b9005e00c428f40358ba217542eb89dd013e275404e8261006a243204ec5d10bae02744ae809f13aa17442eb85c70dca17544ee842509f60c1c18082fb021e039400382330a9615f2072c3010ba217542eb89dd084a171c17d800301ce08c42a5857a806b0c1c18084fb021e17442ea85d713ba109435c85d313be12640be85c7006a00ac4dc83b109ca12ec46580e50005027e2e885d70cca174c4ef82a502fa17544ee85c701d603a407688cb045e095c16182e90ba2175c2ea84fb060e0c04087809f05ba1e2c017851e85bb175c2e881ff121a00ac001409f8bae174401880350f1607fc486409d8cca188c30985d30ba2175c4ef82a502fa03bc2ea89dd0b8e13fc183830504ba2b043f2900109ae109421789d51372422407580ed119608bc16182e902c601f405a878b013e175c2e884fb06020b740ff809d121a058c01a88cb01d6043204fc5d10bae17544ee9001085e26e421289d509ae184c56087e504ba199431185d313be0a940be80ef0b8e283c07580ed119608bc16182e902c607fc04f890d006a2792800c5d10bae17544ee825d0ba6277c2a8906481cf17442ea85d713ba03a407389d50ada08ba560c25d02fa10cc0618102953b0354124822e8c771b5c31d482d82fe41fa333c5d50ba60fdc2af461d8176000a30ac6e90c290a3633382e8824713d418382fb02460542078c28d135103be2eb85d10baa27748468ac1000602ec30e88cb01de03c411789d50ada2a7457a8ffb20022c8413f89a88c3b17442eb8ac1211a000c84587e5105a152c2ea89dd04c610cc2e3861d1fb31774831461d8ba6) (ReplayFast.packedGroup 6 0xf460298b0b03c22af21d5c00d063d0e7e2e985d1133226742c3899a804f1744013894f0b1624ba1afc4ff09da0e7a01ac5390a6e00d218cca9b05022c6a18bc38914790b768128a2e85b705f4062825f020d09862e7905884af131c2e24245899a1052119c92112aa2522111c641038508261dd849f0a0507c62e7854282ab06140aa4151854a16a20a6c4d305b61712092c00920d9048e21b84cb076e140a035c4e50d6e058a034c6b10c5500be27285fb020500ae21c810a804f05340f8802b00fa174c2e88035060e13d417d8027002602a4001878d00d2060410183b3014a21e42fa8151024a048c093870d022226ac46689db0c420af425a8160804f009c18082fb0ba2174c27d802f09ea10044e885d513c201ac2e885d3060e0c0427d810f0fce009c01784f5080227440f882fb1406299406280ff10f229f430e815083e300bc002800b03e105362e985d120ae21e4034c02f004e174c2e884fb09ea0c0417d840113a205340648068829b174c2e8802709f600bc27a840113a217544f0830105f601ac532402f805e009c2e985d10baa278418384ff09f613d4182830105f60024006800f02aa02e4119810f10f21e344af87e7018629944f38553002e274418c89ba805f00bc00140ef8c6e06a2017c02f004e174c2e885d513c20c1c27d830105f608245328343021e1f9c0a680ee805f174c2e8830709f60c041048343021e1f9c0a689d1018a00bc43c414d804e13ec27a83ff07a202f40a64209804e174c2e8830709f613d4180832107fe0f4405e814d02161f9a0f8c0270ba6174418384fb09ea0c0417d8233021e07c4200895f0fce299406389d0832b09840db40ef93a201ae2a980698462257a015c5d10ba613fc1828307005602dc077403386d601d2018c5ff0cde1a22017c0270ba6174418384fb09ea0c0417d810f02a21f9c00180bf208a08c44e880c712bd00ae2e885d301de00ac1a1802f0026009c2e985d10baa278418384ff060a02d4019803100ae243c3f3826102fe10cc035819513a2088c48a806910f203141048107053a185c4af86c1212218f40c581b68447174c2eb81c50a61065601384fb09ea1002035c5d30ba217544f0843300ae009c27d84f500da01ac48a887905420654104c0c5092620b2017c0350ba617441008203121e00cc3c6402b8ba2174c01587e70baa175c28f802f01df1e3427f84ed060a0bcc077402b8056034c2e985d10baa27844dd842f006a0ebc00985d70b8e05fc13181050c2e1864360866f0dda1a242be83390616147c0de81f1804e174c2e885d513c213ec27a830105f608cc200895f0aa627420bbc479082900ae2e885d321121f9c4dd80130bae175428f81bd0056174c2e885d513c2098c01380350b8e13ec27a830105f608cc4af81f104ae299418580c7032900ae2e885d321121f9c27682f3060e05dc466802b14d507c62e985d109da0bcc1838177119a088c525802b8ba6174427d84ed0055065620089d081df0e840f885d30ba2272c01a89570a6e174c2e889cb12ae020c52240e78db200b636085fc8053080c1d980a2804f152c2e985d10baa27842e3830709f613d4276830105f60bcc0738013005a055443c817d004e1f9c13184330afa1bb43608617020a034c20e80ee804f174c27a830701ce00a41a180270baa13ec1808194805b039c0148343004e174c2e885d5060e13ec27a8301005a1f9c0cac10b032a157a016c05701ce004c2a585d30ba217544f080350b8e05fc13184330afa1b9c37485f9005a1da43c6402d8ba617442ea89e10866098c073801302fe152c2e3857d0dda1b0430b810501a60c1c27d84ed05e602a40bb88cd0057035c20e89d680530bec18080e70bae175428f81bd0ba6416a013c0e70a96174c2e885d513c200d42eb85c7005226ec28f842f0056009c3f3878d04c60822014c5d30ba2152c2ea89e1006a171c01680290fce1e341318433041315f437386e90da61f32073c4ff09f608240738344832b0ff40c9c0bd0005039e2e985d10baa2784183830109f6043c3f3843304c6152c2e3857d0dda1b0430b817f048a034c08282090dce1ba435d86e50e021a3c27f84f5060a0bec185866705ba064c18a89bd032a055405c88790f1a2b0400a895f121e40e40734195806a0eac2e985d10b8e0c1c27a84ed05f6015c30e815110f2125c272835f068e12044ed844d089e2a620c9c5d30ba2082416e85c70a960c1c18084fb021e1f9c2ea89e1048a034c0c984f505f6274419180c510f2054405d819485bb0c5c18c8958848b08242e985d1060e0c0427d810f0fce13fc1a28667048905362e985d1029908262e985d50602175c28f85610412263212bc3af085e2612077c24901dd09162e985d109f613b420b814d848a03be077898e81e312640a680f10b5506562ea85d306020bec001831b001e08b42b340ef8ba6174483980ef13ad064e0bf82630866040c843857c8293126415285ab029203c638386c10c3d03be06c8a8080bf017c4398849023e201202fc05f115a045c4d340ed8a12284a047c08f01da09fc1408aca81db2ba413d8af6813b1794315408f951a2a7c13e8a8e811b40b42a2405f8232045446340358bae174427a830705f603bc01a815510ed00d67f285d10baa175c4ee830505e60bec180803501a6023c81b87e509fe))) (q (ReplayFast.packedGroup 6 0x167a078c17d01e117462e58674829b17440a6414982fa05222ebc7a10f750b6e21682da82a3172c0a8429f8b9a0a7a2eac5cf20d515f62e6857c829705f40a545b98b9216e22ddc5c90b7516962e585a4814f060405340a38302028a2a2c5cf0a89041e0bf8106820705fc081410582fe04122d3c5cb0b4d16ae2e585aa8b47172c2d145d38d821a1a2e3c6c10c51171633086548b87198430845c18cc217ba2d8c6b50c1d16a635a86048b171ad42f645838dae191a285c6e90a1515ee37486a48adb1ba432d40558e0201522b5c7010d1d15a636f85f28a9f1bd42f5449b8de2126a285c6c50a15139636184e48a871af427244ff8d76139227dc6b909c9126e359849a85d319ac17444f58cd20ba202ac5f100a905860bd8160814b0604052416382f6058a276c3af04c1095e2e8825680670034019402b830e00aa26cc00f064100a60c0802889a7173c3e640b9831202e2059c189016502de0c480b6816b062405a4173830605ca087c187021d042e0c3810a895f17442e2445d8baa160a0bac18302e910962e885c2881717442e043d18ba616c21cfc4a32091054e1598152871b1ba431c431985d21394820866c860f198c174430585d219bc336430182ca024a17dc0a900ed07ce2028453202907b60f682ef03e50bce1968328851f0ecc27286bd0dae1b543e6424d83b2113a119cfdf0c9907a622b83ca811f10341954027804e407c1194027804e0e3427684ff00fa0e8418282f303d208cc2e985d106020bec145808f078a093449f893d124a16245908247073d023e17d82f30516009c1c684ed09fe01f41d0830503d2023c4928027051e2c1c1c88b1a851f102c17d82f3051e0c1c03e904d07a20c6414083911529102e56a839115c50f461c6830505e601f40f4808711210f1623c835a873f246c2ea85d1127e15ac49d438b865615d433e835f8d9a1b8218bc6cd0df1093618b824d160508ce119802700962b9a119c4fb09da1054013807d060a0bcc0f4838d0466012c1af4233846608d427684ff004e01f41d085d70baa174c2e88939128e25344a589490a662afc5818b1103560e2c31a8b0b0d6a0d6c34e8447078a0f7c2a7855f162d0e361c681df03ca2b8a1c6d08f15650d7e570840515a90c5e1c6839115fd09361c58b0a83cf079c195422f8dbe1b220f7c5b50b25079e33d85b50dbe1b2429f41db83ce18a43608648804f009c0ed8a350ba2174c7fd859908fa09320edc02703b617442e9859b0b32111c18b830505e607ac2eb84ff09da0c0417d8247051211f41cd844f03de08bc4ba84d312362c14586431784e60c041798abf16323fec80f8b11048e2bc411d8ff90806102401a8a7a83df13d45368fe7047a2ad20edc5d10ba6009c2cc84470b3609cc182830105e607a45178a471ff6407c23e8a4314820d7c1238a37148a08ec7fc81e1062e15a44bb4027804e2b8c5748ae70b6a13620bbc59320560f3201ac0bb02ca03ea013c1ef03b60bec179828b060a07ac205839f0602091c01a802715ea09f41e88542804f13ec27685b5046605dc013403585e60c04123830503d60bec14581db03de0d1c21281e10b6a28bc55a8fe5045e09f411e803514da0d4420cc0bb02ca04da205ca49095e13ec276830105e6091c5908233082a11e4205439f948a2c6c18082f3048e117458c84fb09da107420c41db860a0bcc0f582fb051e07bc1a3808f073e00d41e881db009e2a1a1e8c5d70ba61744497892d0b0e261c49341db85e60c0412385d70ba610940f08af10476261c1e8403585e60c0412385d10a8610940ed8abf0b6a00d44ce45438bae17542e88925125e24ac49489170ad614cc58c41db85e60c0412385d70b8e10940f081db15e208ec117896712c216dc1d3854320520e4a1cfcac5095e0e7a29ac6b50d3a0f3227acfe70476090453a439f9642407457b41ef873e07bc1268a3489b32b9c18282f306020bec558905520690936573830505e607ac18082fb15622b8c56d84ff09f613b456a839b0712113c539841d049a0904206897288bb059422e809083df0e7c0f78a4116162af40f0830505e607ac58684d389fe13ec276830105e60e6c227841d049a08ca257cb1b03c22b1224bc5b50a7d117605d84f505f6000c097806702a908ce2ea85d10465106622e8b0283df0e7c0f785d50ba213fc27d84ed060a0c0417981eb08320e6c227841d049a125c25782338466134c2b58569123d134e2e885d5046608bc2b6894c895f0c04179844f049a2c147f3891a892f0c04179830503d6113c12684ed09f610742128abb0ba20bec179828b08ba078401a85b5156a09f44ce445d957e2bc453d823b04fa10344b1444f82ca0262226c6f50d8d109658c81e1158510662ea85d109fe13b458d8ac5164207841cd8b0720a624ec49f856b0ad20b7681081aa83df0c141798a4906be291452381ef0b6a0b7418bc5d1062e24fa205c4fb09da02fc1ee813702ca10721e8c5d3045e25942c38968873f13d427682fb05e60a3c24283d108162ba456d8a8d08b22b8c56d85d30ba213fc2768ad507360e241cf89c50b12270a205c4f509da121417d82f3051e014c5878b0b060a0bcc0f58b0d0b6a009a1e8c4f509da121417d82f3051e0f445748adb151a116457180350832102c4cc441989fe13b41cd440b806a174429a85891389) (q (ReplayFast.packedGroup 6 0x1f5657d87d38a122aaa3d2cacf0a122a8a3cac21d04291d863b08ad9009e2a5a3b0c05100a62a2a0d2c053008a2892072ca1b008e2b62064c33113e5008e0c48183030a061c00087610046002c06487330e421d140d280c50ee21e5407281310eea045c3e08a908f2b06240c18745030e1c8407a877301ae29a42848a768c5f13041658160834b008c005876114b60be417f830305e20692064c02300161d8417f82f906060bc40648a5b034b142449840c98046002c3b0800109fa13bc0c18185030e06943ca87a502261f543178a91019229dc567805315f611e457e8af9082e101c3e947d5830e060c0d287a5030a1e543b080230226002c0008509150604c446c87d107ca1f5455648d98306061409884fd09ee0ff43eac47915561f0e0298aa28f83142454147b18a1229a2064c187030a1e5417f818305f203d407287d1019208b43e0462f830e060c3d281850f2a04c43ea8117152106960d28023000a23aa0d2c0230016001428482ff030a0c0c4f680150f6227b400a82ff0606030c46c82ff05f208b2076c37f0125039627e84f701c9008e0118189030e00fc4f18a1701da069417f82f1048d06960c4818711b61f0c00a876281db00040c1818701d9008e50b80010306061c505802301db08d40798a0d04722872011c1ad0312060c0c3892f0e421e9401181d900fe024450440238ec2287c17f82f906060bc401189e3000e03b2011c0230c5e0692497c1ad0ec2287c00082ff03060be418182f1030e1424509800713c603fc50680f5080603bc511476185fe06240c28303030e003c004800d13c61d843998795002a1ec60df880a8ec3002400689e30f6206b43b047b180120034505800f05fe0be418187b1018608b446cc1bf11b11ec6006800f125d1d86006800f0f621d84497ca0b05e20c0c17f82f91426061c1168a1d043a1f023b0ca0b05fe062417c80c3002a08b43b047b194160bfc17c81870f6123ae17f818505f20c0c178818711d6003c0068a13037e282c4f18a17035e202c3d8c7b1018608b446c48eb800213f417f8183030a0be427b830305e2061c5108ab713ea002c55381bf14b606bc405887f0f62044c07f80c5152229dc475813101ca03d202ec189030a016c02e8732925b002c0e981a08f430cc43d0492b82ca106405d86a9825e128c0aa4037807a00dc21b83bf052513fe10183b303e1107e35480a48837107c274841a891f01fc163816287570eb424784fe82e305c41688175082613241ee41d186d60eaa0e7c1d103960a420e4c1c9039e0a42494c5ad0b35249e20383c8924b002c1b781d300ed066e135819a923f247c1ab492189860a4c21b843509b1247e007832306b21b5421d84c5093a0edc149491b9b9a02ec71b420989860822254c4a902a9245e2538154922b0674156819e9227114c1e648e581fe008a104c437041123362039014918f0a2c09748ad81c60cac448c5c30d01223e21a84cb052505ce16884c9025a05ca17dc0a9000a0bec03a888d8566412a439c36906ad21262218271021d083610680b8908f110c085461f88ee0d62281c3790755118624f84a507b5081603d8075041602da013c02704090e76013861e8613009c2304285804e0a12104c0270411048e013812285d7009c1ce4293804e140a148c027061103a614882eb052500ae074802a905b111c3f8c37f06b51e2e3c588c48c1f045c42341c38c1e070a3f5c39302c2027434946e18dc207c22edc5db03851e663fd80d50f311e463f880d70f211f9605f847b02611f363f5888f023222323ddc0a900711e86206824101dd1e3644288f501021d4a3c5c9a5022a21c217dc00505f51da60ab81d901311c4e2da81768e1b11e41ac470786d60d5a380c09d09c91bfe2da85708df308ec16e468f835a1a3a37ac35d06391bc626e84fa8dd3134c07380288dcf04bc03380908b83170434046e19fc21c4a36fc36f06ad150e0c0854309fe178430a80a505c2041a36bc49d09091b56007831e8da728e451d85028d9b02f41ec46c988f602fc1ed46c78132024c362c207017108ce11982128d87038407e803c8d8303ec07986bd8872043a35dc08301491ae61ef83d88d6f11ec05f83dc8d6b08f410b460f838a183a102c2ad040a0c22359c2190d5d1ac65148a2706111abe11d82128d4b0f8c6ae469d887e042a347c219033d1a261af86328d0f03cc21c84148d0b40fc2be467f881209040714675880a0ca2337c1bb0cdb08a40cf466b87ee11b2334c005000519061a1864085af16742cd82d704ad0bb61ed83d70002100c127c2f30641092e12782ed0495199e13d900e8ccb0fdc190466387ee0c8a330c3390d0a150a32dc32d063d11b632d83da88c3118423685028cbf0fdc1ec865b80020c8a32acfdf1fb51926196831c8c8f16cc2bb464180120c8231ec631035518e612081aa8c57182407146298b8e0ba22eec35f0bb918862e3865e8c3f0034190831f086a1294281461b87921866196861787be0c82308c0a90075183e0d6819c8c0b0c7c191832d07be17fe19485fd8cf20f222fac16501210a1614285f48bf7084c06383c88bf30ef405b45f5850e0c221bbc377064517ce20284091b7917c60fd828c8bdf0f9c11090788bdb06b401e45eb801e0c8a2f3c00f0341179611983288bbf07c47f085428bbb15dc1e685b3088e) (ReplayFast.packedGroup 6 0x15f43758fe109a6229c290852300f222843e680631459029e099879301421e8c13184330a9a152c2e840a18a9a18840998183030a029c0a08793044a045c370805f0142223428c88a3018a299a28cc1830ab6225c0618a668143060c0c281330c42050411281170dc2017c25985c903121d0c24687930a9605e42ab85591146225c21680c504b60282112c13302821e4c310854b0312060c0bc81850e621fcc37084b500be172411285570ab220fc4148487085a096c06380a194ce116422b8a6107d6057c35586a31416417427d80a1020d08960c281890e621e4c0c3860f111a122c2d187051fc2134c42185190a2e21bc40441418c42152c0998189030606140c38119023e1cac3c786e100be16340a08803053616943828fe109a61ffc28c851710de1fa20a0c183030e06143c785570ab21fe43f780c714cd029e2a68621026613bc0c48183030a0bc405387a90282050c2e7842500be0afc3ba873b0406134c11286db0da213743b0829b052a147443847758b9e04cc3d4854b0312060c0bc811505321d2410184d30db61b4418284dd04b622642ac878b115616aa3b0c54b02f206142d2830510e2096c28ec559105508960c1818502661884370805f0ffa0af43d4854b02f209dc447827f0aae1564431882b04b6031c457865704490506053854d0c4205020a1c183030a21b408a88c08283060c0c2813309de0bc4212805f0f5206240c385190a2e00fc0a08761002a006c3ba4141830606144098115110d029e2a686210266060c0c286e100be029c46189a0814f060c45281850266153431086e100be13042e488a903121dac0c387cf108205e410183b309a61b6436d802d0282239c28e8993002e10c405381430d7d050600a825f014e050418248c383121dac0c387cf0a32145c473886f807e00543b0ca07140a16d450046e189de0bc4212454d85f213dc37083d10ec221bc3c5854d11860ba609982e91345231627a863b036d230e17f84fd08b91e2e0998183030a1e2a437c76105f213dc37083d1026613f417f8183030a21bc08c811f1006153422e880090df1d8417c84f70dc20f4409984fd05fe183c2a6845d0f451d863708b1f026613bc0c1818505e2109458a805f0b6a2c72370c4ef05e212bc2cf42e98306061443741338306061409982e9151517f610181f08bbf080c1d985de863316d42bb42e9808a060c0c2813314221d840afc36f06b105760de819c82b710140acc5fd065504fe20286f882071b842dd402982b60ecc101831905d204fc0a1802d210a00a40ac810282b7080c0af815d02b60ba40169085118522a60c188a5030a0b2c02f84ef05e212ba422c54b0af91e8e0c181851152045c422460f830606143074793830606140c38793022e1e8a461c0290276040a437c86f022a230a455c115093223123d4c183030a061c3d481150f35223e0c181850b1a16243c5488d830606142c3860f8c1e22aa251c4a31119212e0bf817b080e037a038c07109511ece10580b88f4b0fe41fd82928ea30da41ac46b1855a08b232dc359076a0d6a310c5ad0b390f1e00090508777127c26c83bb12410dde006837686070dac1aa4283876a11841ee888f07b506fe1f7832081cb0f941e540c990e613141ac405d857a0a0c31081608047111c27b84ef0d620f0c011848101ca06140c4805d001a0de403a405d8312060c0c2805d00e60004005812f04e603240298aed15562bec0df8a6081932b3c5518ac9037e295a02ec1d30f49008e35883c309fa13dc22388c706fe0d44011805d07be03241e586971fbe0ff432d83268193111c35888c7004601741ef837f00020c0c42583c680bb231c02e8189030a00cc011837f0d62111c0648001124a0c0e0c181870ea203d2064c8c706a20c8c02ec023118e0d4435884470192017402b892f088e1ac446383510046032402e830306fe00040c18187202a100c20380f50f610c0e0228ace80bb0dfc17f8189030a0be418182f1202a100c203805d00ea284c2848a1e80bb13f40c18501030e000407a8a0d14ee00141a289e9066201721e3c32b0cf20f1a064c023118e0d441bf86b1088e1ecc064892f202a1014515492f80860114497861d151524be01188c706fe1ac42238925a02a101c47540c98f6613f42808007068a0174492804501922b3a492ca1f0662278a3d9c189030a002c03a4751880640520dfc21d07ca4012011c8c706a21ac44928ab9078613f417f8189030a140427b8303030e015c019807515f2002c00281bf1552297c1fe89f9068a06bc1f280230ea2005c3d9492595a60114511405d80ba008a475ca0d008a29c2463c6df0312060c04988c70082012c50d48c794120114519484b880a101c53f46d389fa13bc28084f70da6012c56745ef880e08e42f7476d8312060c049405d8312061402e876d00b2212a358c8c711d6013c022892505fe0be418182f10d6211e4508492589fa06240c2850100660dbc03a8005068a008c4928a9108f22bf2492c92508f22c0419889fc924b2a4c19889ea91d7231c56f84791516010c50d8189030a00cc5678509124a2a8a46cc8d900a6013451948d995b2012c51f47d580ea002c00687a58f4a014c3ea48c78306061417c82f10ec2236402988c715bd23660c1818505f20bc458488c7817e1f9446341a58662008a072c1a501c9)))) (q (q (ReplayFast.packedGroup 6 0x22a671880bb1b8d229e1af8318914b353c0258c9a9147372c05d8e349143378c05d8e4c913308640fe489788120d2c35a488f80a60134667488d9c4202ec6db48879b9202ec71948719ca202ec6f3486fa062058c04e871690db37ec05d8e668a47148c68e486383521a3c1094859848206a2423c599095f0b4c25748459c9e02ec6f2484380a60134672483d9b6608e472145a18b4220f2420c1e11c4120fe13d827f1d5d20f610c8564905b3b8c05f8e309057088410943ab86ea0eaa414c3e91ad5206e0288813809e3cea404c051009e3d92401c47d02bd0dee1bd80748217042c01d480188fa0d623fec04317991fd60228c588fe709fc7af47ef83c217623f4c23d06311f3e6f980bb1cb91f366f780bb1cb11eee6ee80bb1c8d1ea67c680bf1cb91e8e3d180bf017a36a23d1ce2b017637023cdcdbb017638923c9cdbf017638a23c5c0bf017638023bacd11017634a2307c60f1a1d1dae6ef80bd1e951d8673680bd1b5d1d262c182168e8705f40bf80ca8e77364c05f8d308e6334c405d8d188df701140278c088ddb03f4375c32d00791b8660486a3817e316a325c3d10cf2249a315c6010c9517461f285d08c27111c1ac460f8176349a2fed05d0e1117e61f389268bbf06d431f86da8ba30f8c6b745cd887610fc0bc45ab88fa0d6a2d2cf531ce609ec7c045838c5619322b5cd13017634aa2aecd0d017634922acc0bb1a6d155e340869f04ed146628c8e228a9b08ec077454181fa033a291c0bb1a69147673080bb1be9146605d8db8892b370c05d8e2c891b0cc4193448b8d2e3fe4304811b01c5122611e907c8907088406744598b8a1bea22ac1b1060d114627384f30735112e5b1804f170910ce203832a884b0cb42a08af287db101c80c892687a3101c19443c1880a0caa1d6c43507f90eae1bd829280f701cc2fc807a873f06140c4807285970abc15682cb05ee0abc15680b700e50d861ab84c509050d2e7fb83c885d30e7c03d42cb80f60ef403942bf859a0a42159c33106510a8e65d8cbd071232e2150c62f013a1bba0eac1d5039a0a4214dc45504f6401214cc49d094a0d6214bc21f0d5d0a3e20883d884ef0cac41683cc84df11dc30f826385060d6a112c34b0795083633c832683fb09fc22b900483f711dc0af4063885a018a0f8c5cf051d071e0c085de81e30a94078413d876a04f2073c20301cd02360fd808c81930da406441bf800a18720bcc0050f7505262e5814882a30cfc0df414589320542038c2b300e1050e1e0820c828309c4423410b800600e405d826f021504f61db831e82670fdc1ec811f80020c8208cc39103ca0b72073c3b30146039c2fe4115881a0ca2053c4a107a1028600581d30339023629b81f080f30d8c18f83b706ad018e0628061820e0fb4351861280bf12642d54029826606240c18179030a061c2a6854b0c42028403182e90b9a029c03088a50f9e1dac370843300be130401482a1053a051409e82a51222256c4d2855d0a4e267c4cb8311075615ec1f6402980c6060c03088a5030a04cc2a686210dc2017c16580a105d2061c3e78263086606243b585cd0a9605e4014891103fa419a014c06300c205e40998183114a06243b580a7030e1f3c05082e90b9a098c0c2854d0c421b8402f82cb086600a44d084c10a96148c292878b132e12642d583ad0de1018605380a100c60ba42a6854b02661ea4219826300c217443c540618266018c0bc80a105d2029c14c87a904c606240c181150e9206142a686210dc2017c15f808d028617342908523116e1f3403c806103fa28b427a82810b06071a046c5cd04060ecc04640a78142018c17485cd0a9a18842a581330312060c0bc8185030e210439d879b0ffa10cc13186e100be1304053829705360a5440d88711056149c2ae885910c61a141d540a78232060c0c280630ffa04cc2a686210dc2017c2608841057a028417481870f36098c21981890e7617342a58179023e07f410180a71036050c3c585250b4a216426e83ad092a13ea08fc5cd02f2419a08cc183030a04cc2a6862100c61b8402f88410ffa0af405082e9030e1e6c13184330b9a152c0bc8277111e419c053c18503121cec420813303fa080c40d85230285018e2a68621026613bc0c1818505e2018c053858d0281029e09980630232060c0c38185023e1e3c050880104c610cc2e681890e561534310854b09de05e417880a70fea0eb4244857d0dda1afc2598141884a017a053c183030e06143c7880104c610cc2a5857d030a06240c1872b0dca1bac26e8fe1044a200c29084d30ffd018e050854d0a9604cc0c481850f261e8c219826300c61cc40538141107a15f437286eb09ba3f8426988430a42183c112c48b0b4505060c181850fe612d40c487310f26098c21985cd02f20eb42449070814f060c0c280630fe612d40c4873102661e4c05087a304c610cc2e6854d0a9605e422580a7107a0eb483840a78266112c0c1818500c61fcc25a81890e621e4c05087a3086617342a6854b02f2029c37286ed09ba1afc1d988430a42149430782a30b55029e099879301421e8c1318433108a1532031c1330f2602843d18263086617340c4818302f2045c2468743014e183c031845908a205044508521051e229a0a0c3ad00c213ec2b5836080c7060c0c487430a9a18842a58133030a) (q (ReplayFast.packedGroup 6 0x30c1e185090a0a034c0008e9d1e662e040de841b1e6a092c336803d047a1a744be4425818614246a6834b000227dc31a865310c635821a5c0c30a123b547af8f25047227140228c7c81871acc29183e501860d2c3f787bb115e10141e486971fbe3f7422686dd0a3a10142da86ff0af2246c0f08675034e109429d47ef9cb602ec6f841c383c2070a29fc17d0a7d084610c8211130d14fe0bf80cc869714fc438827d0a460f943598509069602ec3f78e1f13f30004721840507921a5c34f8fdf0b8a0acc10a8219033e06f45af47ef84fa00041118e3103860784743434b8a46030c438827d0a7e0f9435987ef0696190e0008dd9080a0f2434b869f1fbe1714159821513fe2d5a1a5c27d0002070c0f08e19044710141a5900e8387088c10c82150c9a193c7ee86430386069a111c19f034206b40e28223034d1fbe28488a9080a0f2434f85c5201e266a29fc87101861acc29f805312a914fe35980c30a4621c413e87ef017639e429f8e3a8fdf09f47068dd10a7f403c3268653089a400c072844706b60dfc3f785b503c214fa450ce27017636f2438c0c30a461acc00089f910e21424450888d08a6039434b869f1fbe171450080bb1caa38d420282b30d5e27fc5b04a01800237ac6e5840505661abc5ac89ff843241d2438c9f90186148c1f286b30bda02ec72a8e35080a08ec1e486970dba0c6443845ed80020f0c1858deb0836372c125840504760f244be869705320ff47ef8fdd087e10ec15981a90bda2d624fcc0c30d66212a4aace07017639d2492ccaf017632e2425ce4b017637823f7ce09017639da380c1bd172d16de0298f828b130f94493869f0b8a1a5c7ee86091fbe101c0008239065206ac0d480e10426038c1f6832d0662076404481ad01fa086410e815706fe00f40cf80991681126e0298ecc861b05ec0bf80dc8187148c1f280c30a120c3424d804b008a014c2db83ed0c960dfc19885890d872dec4f28c308b6f249c34b8fdf1fba101c19483ed06620dfc2c4858d8b1a07640f08b9918ba3f8c678458d8c72069c4aa8c608b13307c36f8eb48937030c776830d0a460f9449386971fbe3f74304869f080e1424061800106520fb4196833106fe126c5c18f43037a0904361449b9d7a249433f86390ed2330a186c0c30a460f947c4840907921a5c36e8f0104820c647c240c38a460f9435980010a1227e4203892713ee0fb432586970d2a194c37183a5061a0cbc19886091096030c13c827d042e085411c82190fdd09e64ff8efa818708f444b85770426038407182790b9216dc2c685890186021c0b0849b0e0127fe1bf86530c6a000411c81a90356084c07181ad03b2022410c8157033e026466049f98a460f944fc8ef104fa225c79149f98a460f9435981011eba255c7e149f59f7e057c63c47ef9d3641d45bf45238d6627e44fa88ab0c1e15ac11d87ef0a4527d64fa840713ee1b8c4ff8d7d1aa2090418c8d7a93ff27d44fb865313f209f435a82170472357a4fec5c90b9616424fcc9f50d6627e43ba48638472218a4fccd63080e27dc3718d710fd235b24fbc64520060f441878926924b170c811892493eb1acc6b38d77113235544ab8d8a913334bc05d8d168ccf10141a586668d67013c44c89f50a123abc6b983e51ee63d14000840507921a5c34f8fdf0b8a0acc5c981bd033e1acc77e49f59ebe2266027889893e71b7c6214899913200042848e9f0086206c1748c428e2710143894899809e142444c8d4f07ca07f410c8043185e24b47454899809e142444c845704fe401c4f983e503fa08640218ead125a31424f9c89908ae09fc8038d7093c304441e189e0913327a402183e50a12013c79c8ea31132311a4f7c0511d9927ae0228c0c93d3013c6b349e7809e36da4f2c1bd0141278e2d685288b1f16d42c749e181a603024eec5050a123aea174c15f06de074c174892c93b740441e449d988a60392490c0511241116622c859293af16b449849d5809e3bd24e5c04f1d4d27261b7852e938b24b40508629843206b47f4421b9c2a02ec7414101847210241e486970d3e18247ee86dd0b8a19fc0708639035215dc35786b502f60af4080808503ee1724317821b0c51270e6f589bd817639524ddc4090b62400c33f811d079926e636f89ab808630724d4c84709a21662498c5650ac20a6449845678b5e159a4d3ccc1009a3a924d2c5091d15268e0278e8a93430144749499f80a23a924cec509133736d405d8e1e9183230469146138c260392423c5ad108e18824ccc5ad0ac9265e11d8ff4932701045f9498f8356070410b498d808a2f524c3cfff033d22de20483c9047222da4c2c0ff01c125de0298047185d25d60298efa83d309fc0f48ff7201d259e4b380bb12e7014c72a496780a637aa49dc93b0176251a4b1c2730c41258671e80bb1ba5257e72180bb1bb125762828ccc92b701145e649598a0a3daa44cc8991259255e11c87ee92ab06b4050495380a635b24a7c0531a9d1fbe13e87ee929b141474049498a0a37a24a3c0531c6924ee0298dca927308840fe4931887a0ff2497c5c50d5d20f611e883c924b18e4042867e9243014c3dd49119b4202fc69d48e79b3a02fc69a48c39ad602fc69445598ab2347a460c0bb1a7522de34b869f1fba17140d4868f0d5d22be73280bb1bf122ae69c80bb1a41) (ReplayFast.packedGroup 6 0x3f0c4ab81e1008a17640d582730c6a400c1a386e501ca111c4fa86211f911b9628e8be28d87046c7ae81011acd1ace0208c1c8c1f01bc254410187ca040227ac60f0c76142427a463b847227dc31a8653131d13d62038239023600dc2ab85c32046171407080e3061a06ac0d48213042e097c0ab82c703ee09cc14a8aa51c4213d409b863b088e06dc19890128ccf0cc40d780ee80c7124c03141f1830207c20e3c5cf038d195e00086e68c8f1e2c3b043bb877617aa078c5cb01e102361d3808c8c230014308460f8236142471385ed0c1e0dbc321c045184518f60d981b1207518a6663804b1d45183e4008ed512ae3b422f6c5091d4515ae2848e908abb0684314819c89170aa4144432f8b5a166208ec04f1de5046e08d811d009e122c77d411b865e046c2acc04f1de1147611c89c4889b001c001411d880e08e42268121023a1d2208dc4091376194c35a811b024240ca197c04f1eb9046e08d867e84f306f4003819e80d3013c7aa403780d209e401b832f0ad61f3c3f783e5115e10141e486971fbe3f6c28e432f865e0f942ae85090ab209e4034800112ce10141e486971fbe17b429d893a8bdb3f6c24a455d8ab200dc13c80690e62086c1f28961080a0f2434f85c5000214ec357821d0f2515660348279006e116e4aa80531095030e2d6852e806f00dc13c8069115e1fbc202856b07ca0f2434b8fdf0a121464061832b06fe16ac17486fb0f7500de2f6850508b60cbc1f280c304f201a400083c3061615644af840507921a5c34a8fdf0c020acc2ae80bb150a39044fc8b5f0b5a275c13981bd0b36167410c84c708ca033c07e803705ae053407c455d8ab217b4282845b065e0f940618069078603046eb864308fa258a2acc5ed0ab2116c19783e504f201a4000853b0c1e09cc0e1855c8c1f116c13c806900020cbc1f285ed0a760ba4282855901860f0c30780bb008a305a307c0c11c3611f431045ed80d209e4061845b05d214142ac83c3009624942f680bb13d517b60608e0b08fa16ac1cc88468ab3156422d832f07ca09e403480010bda14ec45145ed80d209e4197855907ca26f42f6455d9d0e02ec70c455984f201a4425445b88b609e4034899c88b70cbc1f2827900d2116c2ac8509115208ec20282230792070431e455984f201a4284888c88b709e4034850911410cbe13c80690c1e09e403488990a1215740618001115614ec11d840507be0f8c197855885d300041744279809e09e422d862f80a23cea2c4c0511b7d116e13c8f3904f2358c1f2845b080a3d0a22dc15900860dfc4f944258a0e3d0213cc04f0b12116c212827907ca0004317853b00a23bca317c0511ecd1626027845b0b0701447aa445b809e1414061845b084a09e41f2800107860c2c2c184050a760f2477c86970d2a16b47ef860112620acc10c8b791fde06f40508c2e8b07030c2128f710b5a010c62881d3139112ce2d6852a88b7013c28280c304f20f941e1830b1eba3d6c22d85ad0ca624c42d49003043203947f7844702be311a22dc3c31de208ec357882b0432275c7ad442b888e0392212c27907ca142421289ef133e10ac33380511db910ae28489a1084b013c212850904f20f94215837f137110ae0ac84051d59109628483e1809e3a8a13cc279009e353a1a5c37f02b109e64f48279080a142406180010476013c69f853b07be0f8c6b7832f8b5a1092108c67d0d02194481186af0422403a13cc5091abe352c0008d711b4609ec0e142278cf20ca2034c06907ca0d2c11389270d2e3f7c13c864b066214241f686dd1fba0cbc7818e8d008e1b0a197c407065e3f6c0298f3e865f3e4c31c82410aee14e47c74279869601a41f280d301860f0c1f6837f0b560302034c22700d209e2150c0531ac501a61138d5101860d1c1a5822713c235f42038585048227dc31a86e30c7215dc15083ed119a22b41f084b308b60214034862e854314e46bd42799ac6014c6bc42278696101c4f080d301860f0c282822707ca03041f6864b124e0dfc19786970d3e400c2c485090b56182436e85c505423cac0298278854308f42bb85750426038c12e8087054215f2113c34b080e14142c1850913ee357c32986e3047a1ad42ba821304ba0a5411386570dca15f4217842b0c95160e1a58001047214244fb86350ca606ac4318217038234fa1a5c34b0b063e0c291c0531e710d2e061852307ca14141a58f231e42102411e88970b5a0f2413986970b361b74323434b8a12148c1f2858313c200040808fc100a60d2a291c0c30002363c204823d0a1214142918d448b0727842c180c30a0a3e1c72d869d88fa19b62d689a906b5160e28480c301a60f0c2c183e5018211f41ad85050cda102411e8897079209cc34b86dd0aee16cc2cf466d9f8a16362d689a88b07030c0008d451b1e102411e85050a4736342d684251aaa0f7c45b448b880e08f42268121023a160c35a444d880e122c1e644258aca157c10c8579042641ec2ba434b9eba22dc75140c38d66030c1a5844d01860d2c3598509110e109446083e510da0004291853b880a088c1e486970d3e3f742e282110d5d148e74480bb1c3911366ed80bb1c89109673d80bb1c1d0d2e061834b1afe0f947c585091d7e27dc1f6864b0c6a0dfc1988f451e16012c022858c86970d2c21283e50c960cc41968589080e))) (q (q (ReplayFast.packedGroup 6 0xf7c49844a9826e04c415584a8906b057c36f84c506de003446c813d064610ec527829290330dfc2d547d58cee0ca23e3c4c508ce0e5c1494785811e103433e835f0fd1177e12981a3048500be0bf8493018a00ba260c4ed0032177a218c4c1011614e4437408d811a022c1638784872b0e9c29b808d20520e52082c2c3097e058a00bc01704aa10c408247c1843a0884717467f980e19fc60c446d87e611b22a1c05100862f9221bc1af083f08ec39842e7886e0a4a171c54305c60b9c083c41f020d017e152805e8d7f12f41d286be8de305f424c86f1028915f619f832084bb09742be444382f60ea40408271897e01aa086c271088604323dac3c70c3909261de82488f3f1e7c3e087b501b61eba3e0c0d501ae237a3cfc8850f3e036443e45f18b9e17c23d9c2a7059e0a42175c8730ea20bac46c47b180f21eb61f782928f4b0bac1ac479984821034070448989121ad23c2d08302c517462e88eba8edb06bc5a547699ba237642028dd48e6308747f446e78a0e3dc2372c37906451a1619f82928ba31414758446588ca0d622a8c5091e6d0f8e1f18f4b07ce3592154c5d11e9d0a7e6cb821d1f210a26217825d053e154434241d785520a2417781d68dab142477f46d38cfe318c13d8c188cff0a0413e8c0885fb1424622418585ee0bf411840f581ea03ec21f81848c37059407a45fb80a6011461b45db8356409c071455b8c9a1a5c2fd44ab880a000432686531fbe400c30d434ba0161c1c1ef834a856f12ac15b904a8a4b0fdc011431b86e60c6a280c5051e9113f675384f78a123d2a277c5091c911176198864a8047008c1ec443da042069a20bc2a70521008e01186e48777008c39842638046098a15fc023057d0eae01186e6873f008c1d5426f804609ba0eac02303a90e7601187a48393008c0e441cf8046073a104c02304110e6e01183ba8507008c14143518046247a013c023004d0c6e011839c8613008c184428580460a12091c02302450bae01182ea85ff008c40c429380460a4a148c02305210be631c863107910bc633f87690c71092603687b2834b003c0ce819f0daa0c84292851f087a156c136845c8313059401a818781ea0616133810e805317142ab4023804600a43a8839a83071e6441a4073888e1d42019c001063500a60c182f909de0e6c039891b09fa105c088802900660bfc0c284f705e2061c01b87b1110e298c1fe824911522c4c11e88350f8e03144be418383060614457807380e606243d68a10831301cc014895f0f8101ce1cd81a506de013c0218a1a80530d44223802904e600cc0c48183030a223445b8a910262246c0008afd159e1b4c0228091143e2be40ec8073080e07142ed855686a30e6c1cf835115fa13dc28081a500ae0df448d889886a313dc28081a50eda015c1be83c305f213f42778af9082e231c0198407031206141a8886900b21e123b6c88d073f287c1b781a5834a1db451c88b1073e20040248a908edb06941cf88b100661db41ac861f15f20dfc22388cd15f90e7e0d28afb073e011c50f439f831206143ea41a5834a22c41cd8801073e1eb60228a8a873f010c0d2c8b1073606944008a11009e286a0d2c95f073e1eb428481a482bb001c0ae489980862a42443cb0112362a4a0d2c9ed034a2aa23d8c89915d519261e5832707be1922019c2f9006623aa30dc61b0ce900ce17c888714f206240c2803314ee257c3d8488785f2221a4afc00b073d246e05f8479123524ee23b8750927311e43a84931865a1362492c021035118de31b81aa913300dc57747ad8312061400280748e9723443a580170f591f0e46a88f90116222a17cc0230052060c0c282f905e2226414441a589fa14040d2439f831206141cf87c300e906961a281a491630be4178828b1161246e0c18185026123661b4831e86370c6c1ed42f388060bca460c1af034d22de0278ace9163008c01448af804604c2455c8ab12da035c44e48ab81b2035445848a9880e10345894899817604c21cdc4ef0a020e6c3b688d8912f0d0c281488d95f6014c56747d380361c923e1c1d30f860dbc3e9488780a629c23e1c50109ee0c2c1a3837d03a614243e144dba006249a19bc89106510b96140827d1c450b7e19283368207138c17282df09b614cc08146ef8c7e1bba438c2cd1255049e09380028d0b1a14381486d88120f22425c5091541185e30b89268c33249c1e88619159920a60238a188b3f11dc2cf47ef855e05523ddc3f507b51c5e1638160857f099415f46cb83c2069a352c3e712710c5e24b85b5062d1536202854c833f003c0cf4593893e121218bc593062e1b2a1f4c3e91e223c541f38d5287d30fa43528d5887d30fa41f28f2e8cbb197438b4793842619347ef81148f1703fc0674761827204ba3a4c3f707b1098e13183588dcb1b9419042d581ee0b5412347318cb620641ad46ff8a123bba373c20906ce048c1ad46e5864608241ed46c384fe3bf231dc36b063d18967a681e51ddd0f8e1f1882889eb09f4802411b8432275a080c4f5020218ec203818b0472046c2ab85c32046171418680e101c606a40d58213042e096c15e81f7010a1b0c1f685ff097e0cc40b081b7071a1892361c3e507c608e41098217052a06a40c58863000e2d3c52c863c8203141436184f502361b9c08080450dc91b9e36184f50472) (ReplayFast.packedGroup 6 0x5fc25b80d700d5041e100825f002a224c1d9810689ff1ccc429884d10a2215442783b3096e22621d8c7d9018a26ca0e3c60f07621d3447888ed11de23a424c81c6876319642f883b10b96017c37887051fc213fc48284b711ed19663a9874f0fa61d5a307c80d10161cb44078811102a12dc1d2818109f517c6480890711f2242c24981c68bbf1cf4062877e8b73051406289cc838f12dc0e344c18e4e1c6439187210fa61ca2207c40f11ba15bc481440f89720314395856f0f5d0e16418856f10ad04a6094815282c7108443786fd0e16420432c86ad0b7213042f8817b01b6058c27d840f0bbe0e1449f45f18b962014465860f117513062e5897b1076183c4c54203840613022e3c86f01e21c1442e88230e721fec42885e1011607dc1d880a28adb0ab413682910572171c38a82530e1e16e4433894513a2273c15285df0ada05f42f8470f8e1e1c4426e856d0bbe20840a289428e2b260c44f891d086225c22e3c0d3028103562e388fd11ba220c06d80d48b8f1cac2dc870f0e2a13742e3886f120e238c44587c311f2036c082472b9212243c47d890d102e10842e5860f874e1bc206ac9031106234c21888f280c7097c0318743117a03544be42a399ea00dc682407f812e0a8c0c185d70c1e01fc062872b0e5d0a8e04b80d90e6a22a4151813b179a1f160298bc48f4f036439ac7350fb61f143d34735905203144df407f8bae183c06287f70e6a01fc40f472f8fda020439748a98bae0314307472b8bae183c0458083018a1caa44cc42109f5225621486f090df12442d144fb8b96124427d47b3893e1204275837c8f230ab40e9822c89f713ec26e85a28e8f060421187468f1f139c24f88468ef7036c04642d985b2009a260c253034613023adc5ad0b360cbc24f84c9025a120238dc49f09860a4a2dfc0990126081c3d94417865e18842df84168c1f183c38d88b900fe24da38dc08101062252307c77b0c1e1d6a2ebc5d70e461c6c045871c830732c40298caa81b3060c3c880db01b21e3a430cd1100a63462425c4d9045920ce027804317e520a606287428fa712dc1d285cb0de11f462d6852b0a1b14342af445988b21ad23c1c369208623623b8c00b05d2000a3b2c473060506960de834303491aee11d81a88cbb103412081188b7b345c35d8d20848715bc162825501b216f432e82428b7b15bc2de4747876213ea3a1c0d701b2227a37ac83310c215bc43346bb880a346a339ce6b00a63922218c2c708610b260fb80150d750a362e482c9051912e625b84b911f50b0646782c50582235a30cc6190fa61dc230cc019002a1f42307c7830e8e1c943b282c901aa10c2305ccc5035e2d1a1f1c1e103ca32aa154c3e305523daa2dec2c50b790c6e157860e84130824261831a8c0f0d8c14946038a0e2e3a2e0c7070c76402c1db886e8ad30e441f645538a0a2e3a251c3f707b50e2e064839d072e21ca03ac075094601da17dc50917090186216806085f3102417c418d876e0efc04940cb872e0d5a019c3f7063a00cc190406595a20194566818d13e2032c20185c0819705fc0c689f1030201945668331003e17a433b848d06fe0e2c54482fb02fe06344f8818100ca2b34198801f0a9e19cc0658add078a0f6456b83df06920c4a1c5c17f031a27c40c08065159a0cc400f85e90cee010c0288a1915ae1b7c1bf848c85f705fc0c689f1030201945668331003e17a433b80cb15ba02f4537811515c906360658add05f60dfc1c58001017e06345448a1900a21b7c56b438b85f60dfc0658add0aa62a241c583c515ad0e2e023838a8aa7010c1c5c66914310bee0328acd05f6001c425431588f2057a17dc003155e032c56e817b017a29bc5638239071622b2032c0650c8201940658add07e600240c68003143202fc2818a89062a012417d8a30831b032c56e8043000602fc544406580ca27c20aac7b508320aac0aa406581962b740bf817d030201941ef8a55019a180c2a7801f065a140c50c8043008e2a2449c8ad680cb032c56e806514de02f40c6856915ae154c19683690639154e0bf81810aa515a62b48323001a20a22b4c04706f22862032c17f02f60194196838b066e037a1c5c40d15c901960658add02fe05ec26c8321063a2a84000800d06ba295450c806501be063620183d880cb05fc0be81810c16181c2b485e90c02019400e818d0e85032e0bf80cb14de22bc0bd8ad101be183433e86070c0217a4305856907162b340be818107a20cb430c8009001e003452a89f1154228643a18899003a063437a80648c3305fc0658a6f115e05ec56880df0c121a5c306867d0716186230bc3d1065a185a065c38b159a2abc56388b102fe05f40c08009001e29544f88aa1035e087400e88a9019522c656888af07162b3400180bb0c0a2a240288ad706d6010c50c48af95a2101457248a98a9e180a44cc3df02fe05ec4ed80de8fab129414946ef835e1cc22e0c17f03020cc42a9c01f0bd21f521c5cad114aa0f941c586010d2a2b94272c40507910e2e1f2853e846710141c5832b02b2154c119442f8b82123212ecaa5154213920cac42f04ba1bbc0ca44f588a613d2446c1b90339169e2d3905f07d50afe15382be910f13141da829290fb0d0c01e486f873a0c5423883588c57084c315878a8bcf003c2f3819d043206b43c588e510d3)) (q (ReplayFast.packedGroup 6 0xb1c04084290b9209c20b8c0d30932051437e87030e0a42042bd8fe102e2098407883eb09ae10a43bb8933091e22ca078c9c1117e25fc078877e82e30b44245416381a6152c0b180eb05a205c4148807d03ea00b442f887510ee214c39e88650f3a12f4214801909220b8a016c5450d9e1b64368870b005a13740bd886f02e6020a0bdc7370c3202920b9c87910720b1425e85330b75058e2a58097021a0524041873f10ea071c41341498b4621bc26a886510b6208404687f8821b1bf438290811fc2098442f88370ffe1cf4078c081020900c62d6855f133209b43e882ad0a5215fc3c7802f004e01b416b85110a26152c2c2803102c60e8c275836506ea211c0b98597025203c40a486f510de1c147f0810d050a07d42a28877106e15bc435410d8902411c00080bd0076043406c8860829316b4294855f0afe1e3c017899904da1f44156802700da058c1b28173012e13ac42380310b96144428980170a9616140be82a5028a05243848111208e0004358803b039e07c415c88a5036606c418240f18b5a14a42af857f0f1e00bc4cc826d0fa20ab40368173012e152c0788041194503c60788c91187e31ec5e981e50722207a0b1c5ad0abe266413687d1055a14a42bf878f005e009c036803105ae144428980170a96161414984ad016a06042638471025205ec320803f06fa015c0ea81cd0572072c2b681630b8d072e07885cb0dea21bc24885c70e0a13741c28fe109da1d1c39e417b8fa216b4294818102521e3c2af857f052611c423a8309005e266413682ad004e01b405a803105ae144428980170a961e4442487b301f213640bd41818b5a14a42af857f0f1e00bc4cc826d0fa20ab4013806d052602d401882d70a22144c00b854b082e07340e5818106fa0c8432080010636212407d817b82f603642a1814883e32d440298b4e83030cbc2d685290abe15fc3c783ba82f7343c3b68d0c82df05f42e586f11132108c4d840b5829a1324197406d877a082c03680b505260a440b78098806326642d6855f04da1f4401382d70a2214a42bf878f005e144c00b808302f60a4c256803082f716b4294855f0afe1e3c01789990fa2144c00b851104da0b5c0138083074613ac1b2884702e6165c04b80e713a625444c488c913be036c2b7843081cf08040c085450db2174c0bd4083935e25e449e877d0406271a018c5ad0abe1444294857f0f1e00bc289801701ce26dc3c489d3139a254421483a5003207fc04182df00620292073c5ad1332157c13682d70a2214a42bf878f005e144c00b8201074e035436c85d30302039c7fe8173012605ee0bd81c78a6e020c65041818ef21e1c3b3875f064a068c29b8f1e81cf080406a86d90ba61b3c34883a701ce05ee4a1894b126a108400c82de81cf0e9c29b80830726039c1a383e282071674263859a81ab0e9c2a2402f876a221c17f832e802f16b42af857f0a5226643e882ad04da152c2c280d50a220b5c3c7817b0b360cbc01381290e36130c1d183bd083a034c08180eb05a20a440fa80170302240448788f111c620543dc85c90852095447c84bd005d0606437805f101d005e38187050c2a3f842a288ef0f6e1d5400b88e082f716140a682d9099a0914149841d0d920e8c1de80d302a6040e08184d502f61b4426e85a311f212fc445417b82f612fc3a784d311ed05ee44485d510f5040e081880d11d21d3c47b88f311f2126421481f0820705ec081890b11aa0234445417b9106234c04688fe8207040c43784fb0dfa10a4840887f11a2123c3a640d58b5a157c28884430b5a26642af826d05ae14a43e8854b0b0a05cc0e383a3077a035416c810302f623d444288ed11fa241c25f83b282f705ec25b84bb110105ee0bd889911f2242c47888d50f860c941ca417b91ba220c46988f30ef623fa081c17b03021d0206ac1c707460b6c0b985ad1332157c13682d70a521f442a585850b36009c09482c1020612e406a839f0b96103c2b7880711b6225446e440f8e56240a081c8f5121223b447e8907120a040c25e83b3885213ea0e3c173038e16b4294878f1332157c13687d10f220df21cfc90f0ade238a0e3c5ad1332157c13682d70a521f443208249038d0b6e0b985ad0a521e3c4cc855f04da0b5c3e8832f0c42211c16984eb082e0754105837d0c82071e424879f038d05ce2d68529029a166c197875b0d9a05ca16bc2d7059a091a0e3c4430b5a14a43e8855f133209b42c280f9038e166c1978129073e009c16d809703050b6e03e83b305b5009e16780268767152c1d943e380ae0df21cfc7d10b5a14a40e3859b065e04a407c84430abe2664136854b0b0a1b243c88093030621840f685d70f1a01fc213840f0c1d071e07c803f088616b42af857f0a521f444cc826d0a96161416c80970b7a1b241eb8153098e0e7c0c185d70f1a109c30781c702761d2c02683e31ba516f64cc85ad0abe09b43e882d9012e03e422185290a96161416d80710766060a221c5ad0abe15fc294836506da0a4c238835a8767175c3c684270b7a183c0e380c503ca234a16dcca90ed21e3209dcb55164e04ec5a540d790be035c4e3410782fe12dc27d887512a2124c062808305c5035e16d85fd028901ae24980c500d61ddc4da89b7135a24cc45985cb058e035c221406b8b9e041c3ac876f0e8a0e9c163808b0ee6) (ReplayFast.packedGroup 6 0x140c1bc81d30142146c29640218042069a041cfdf01060ca202cc5071011007634b84070c1200740ab80e301be03fc02c80a5008a358c11c8d4e814b2f7411c8be080b300dc34b84070c1200740ab80e301be029407f80591aa502962038fdf0652028e1968502812f0634363401d803a1a5c7ef8407006e025c1948083047209047bf40978d2e101c30480371aa603fc07080971dfd027602a8e38812f00dc046c23d1e2d02060298eee80b308e46ba4055809e3bba00ec6971fbe10cc20386970c12153c1bf8055008e014c028804d07020e1c00e8d4f01fe038406f82c302c2188c3139081205e178402c832d11ca007c0ff80a280b303fc34a860100020c8418f83df019a1e2c29f8251053a052c26f830700b2024c667405983ea004c040401d8d2e3f7c0008329065a020c1908239046e08fc1ef8d630d2a180434b8fdd0c12153c07f80cd0f1614fc06f829d02c2188c840902f0296137c18381b1034e07e400e405580aa0dfc20386950c021a5c3048fdf00020164194832d06660c841ef8083047e025c04680ff019a037c25f81130fd5025e7ee8609010e022406f801b034d023634b84071fbe0ca40418239065a004c05a40839fba1824070801b035101662038d5b0d2e18242a780ff01c2037c25f808700b20e4c19983a9003d016616186950c021a5c7ef80010d2602740b08113019a0f7c127405586fe1a5c7ef84070d2a180400980011fb60e441c7838307a20cb419083df0106015402c878b043a2364781405980020c7c6ab80a51935015634b8fdd035e1b2c0d381d903ba026464e86950c021a5c304854f01fe033406f801d0226016405180550bed020e00086971fbe0f44196832107be101c7ed86950c023f743048083011a025c07f80cd0f1614fc07080df04a20a7411f811302c2188c840902f00aa052c36584df08a9025e00080971a8e18ec5ed40978026025c05ac001063e327c6bc80a58132024c31d83630d89023600086971fbe0f44196832107be0cd420380450086023469f8d63012f1a7c2e286971fba0004431408d808a1a5c34a86010c12153c07f80cd0f16038406f8059028e086411f801d02c206b404e819f04b9020e000832107be1a5430086970a9e023464d8083197e03fc066878b00b21a3c00e408d80020c7c34a86010d2e153c00980990126081c1de8249017218ec6ab85e71d25020e0008cd50c762f0a040c3bd0a0602e203fccf903c2337a038c5071f7d01b62838f2880d7014c75140638a8e0a4a02fc3e508b900fe17b904a807706b439840319b5608ec6d9402d9c961014727402780963cea00cc5071fa1005600a85ad0a19005e00d88aa802b26643e882ad0b5a157c136854b0b0a14a42bf878f005e144c00b851105ae00542ce859b0206053416c8257052601b415c83a3004e091420e83c30d92034c0a9810d01e205f401d80c50062175c016805f028a0b84129870500321c7a016c0830f561f8c01687be8077124c01d8083007e0fac35086a721023f8413088c9131204140408788807f135c21488b5136e023449a403b892605f402f82a5028a094c2d386fd09ae10a48408763113a123c48c40278b5a26642af826d05ae14a43c7857f002a040c149859d0746166c12b82b90fa20ab401782d900da05342888513002e16140138031855a09b41168849033200ea013c0970a9600fc013817f04be00c402f808302e605ec062806b01ce006c3c4810713a5017e2e582a5028a1c143848fe1060a09840fb81ff0eb900c606c810c804f175c0138030807f0c6c0938152804f009c0ff80190e0a21bc02f87968063020c3d587e30f961f843df80db005b12fc046402789821c9c2108724802b16b44cc855f04da1f4400a82d302e100662f08fe1014a098400c87d6802b03544cc85ad0abe09b43e880310f2214a403882ad0afe1e3c017802700da0b5c2888513002e152c2c2832f028200fc00a83a309c20a4c05a847508e2025c07c837d061601fc01685d70982060c1d487a6805b03e4271802d01ae1bd4031813a81af138c06284ff075e0e9406b402d8c32006c06284fe802b01c41368027055a1614094820104c200b436d86d100fa18fc26e812d0bae097c116818b036e186400d801510de1de2094c12903fe07dc2ef871c82830504424803b0002025407d812d89920b440968174825304a40a481631049052612981a3029221ac42f88770f3a14e4121414982921c0c1c681b50c3203143ef87e30fba12dc0b741298f9225fc062883681ab26642d6855f04da1f442bf80d5065e130c20a83d5025105c60e786b082c7250406287bc829316e402f87e2805b173c016826102fa1b6436884dd00be020c0b983b102f6031424986bf0fcd04a6156822d0332000a078c173028a1bf438290811fc20984078410d821a052442a873f10ea209c101883881ab1334257403180620354075c32f099a211a06ac0310b5a157c4cc826d0fa20ab4294857f0f1e00bc013806d05ae144428980170a96161438d84c30b2e04a41d18415083a0f0c36483d501a6058c0b8808302e6124c06a80eb02f60fac35586a720d23f84130878912a20b243f1417b885a10a43ec40d5812e03520b9c9b3139a26043c08203128503560be854b092605cc10080d50db2178c1f58429126a071c3bc4173919226dc3c4895113be))))) (q (q (q (ReplayFast.packedGroup 6 0x1034041864d10c618d42d8828480b70a74011800f0575008e72e8e831c7a08ec5b28e751cd60cc40118db1081a045433e860d0509008e735894d1cfa02f472e8e831c7a08ec5b28e751cd60cc414e802307b20f7c03181ad0d76249431a86330a2a1944189821300b608644968c0e80c739740118e7d017a0f641f883dd053a3a0c71e823b0572018c1a283b7077e13ac36b82bb001603d4607814d008232ec04a81d90bb209cc49440639cfa008c05e83d907ea0fc41ee851f01ea132403142bb832639f215cc58110920b5407a42b5881a04544488984853b38a472e8e83005639ac14e80231cea39f43a481331a6202f4196821d1b620ab611e87928057142471440239cea38f420180231d0200ac72e8e831cfe34c4415864d1fbe3f7436e82b88057397411d8e82804739d473e8e83005639ac1fb86411a622d941568e29001e0e6c15a8022854b0a94698402b9d0639fc73a84030a1238a472e823b05762d940038279037a19bc10c82130c9a000c7ef802b0dd60ca215dc3310c6e078472642b98aee0cac29c81aa856b0bb405e867d1b62183407f8798855b34c45b282a5835e107c72e417382e618d214ec5071d010a164c28d3083130d040c44039887e10ec01c4281876a1f52138c3cf075909b613e8ff084c308ec11c8e1484bf14247be425d808e35a212cc0531a21095e26182e684ab33f40258f5084a71424679425180a63cda127c2ef051504de3548136849b08e411f424989a2102a122c5091bbd090e65580491b5908fe81081a8846f14247bb422d80a61092105c14105d5081e2048fdf0c123f74195837f05e1080e16781ea84030fe480541ff877221ca091c3f70cbe048c18e40a79ffa1d44053852c83f30cec18e40e7872e039a053c2b5014d07d68078feb0d7507c600682ea83cb139c27483fe83c7117c2364187830e03ea0efc4a50f59077618483d683ab0fbc06f41c7838e3ce43f98e4a838f07540e382811f15075672d827d1cf507361fb83d6839708e431541c784fe09ec7af41c1817e05da0dbc4a10abd06d614981a787e60dda0d1c6e3033f16c44c24189867a0a4a0a5c1e10295060e169848a830319ac1d5803282ff00342e0417d86ce181a0bdc3f7002905be140816e82ef11e413141758796402418941738b1623920b8c3cd202226120b7c45702ed037e23580de82c70db41b2829282c316940a9c153050209f472c4153942a39220a5c2410c721a242bb41498096013c6594147911a0a420a2c22b052105061b487830ea20c8c527838b07fd04b60278c44824f01245e141218996024a089c1ab06fe0932071c1e118d5035e2018034819b03f407940c7817e09ba059c4050aad023e20380e2811309ac0874087877a02ca042c0850bb602244564085810a1a04043832a810b408c04281aa80f3196c089835880bb023c02e80cd000201e406381d106d61c1c08c87a4818f0174063812701ae0cb40968405095619d4021867d1836307c34d900f02420f3209dc4050bfd049e00088d88233402c0e88707053210ec073c3990525035e0218c22818f01744e5805d011e031c066c04f1d41031e0008079018e0c8c190836707560f5c2358684818f000406480cc80bb023c000805d0f46046405f8e2d105a387c7118e271c4a349412080c70c6a18cc3228651022a084c19686650f810176047800100ba389c7128e2d1c62387c20285570b86408c0638d410a3209043cc8859130a03f40d6887d16b9031e11d88410355017605d808f000201747698e9b1d92371c6a58ebd080e08e42ab85c3204603844c281a901fa031c5ba405d8176023c00085f300ba3ac47598db91a823a3412085570b86408c3cc8985035203f45b780c7835a21f202ec0bb0be601747688e911a8a36f411d8ea303c206ac06b8fdd0ab5017605d85f3011e049c747899b1d2e34f411e855709560d2c2e182170426306c07380e1052a156c06386dd02b215a402287e9071e0172093c0bb0be608ec2ab90230356049c24a81e11b6d049e2e2900f0476084c14a90230d76096415d81f70b860c340e08d3f154a261446241198f463b3c7158ee1105a049c74a408f806e04643d1882d011e3b3c7708e951c56049e20682411d6e3a9c4ab81e11dca206416e408f806e20b43d180bf1c4e38b470f808f0c6a210431c408f817e00dc3d18e2d105a387c32e8cb3081a000432285b1011e0454159879906fe0cb45ae80fd06b600f401c83d507a6117c23585130162111414941198232049a096c0431855049e0278eac8233046401b89ca823304640278e9e823302f44f38129047a0464748840d009232fc09386530dc6085c18c857704e604ec74e4127881a19142d88043022a0acc0708c1b065a049c5b54119847a013c751840d0232330411e840d025a194c371900f0aee09cc41f813b8b66167a096c40d0c8a16c4021811505661e6460e832d024e2db2094c04f1d51049e07e817882270db4149410d8fd21b8c36e85b1020f156c0704105809e27aa07ccd9f017e34da078ce05017639c2073c409047a038a046c239011901fe073807f19a1039e31281df03c63c4a06fc45f0525036e1ef801505510366369867f188609fc62940d781c2409c0d540cd87e61ec2018c0cd0061035605d8188819b034c41e40c58176186a05cc49f110d02d60d7863c814b) (q (ReplayFast.packedGroup 6 0x200c715403f809e00fa0bec03f002e00a408cc045184d00fe00b8ea70053142401f847d0b56200401480170ea20c1a01fc119007e0a0c23b826f0c3e0d6c32d839903be05f428480bd000207740a881fb808a302a0efc1fb050505f6141811904de11dc1ad83990cb6187c01f8509000239240ef857d02f90a0e01f80170232142473682831d0a0aec1688b668507005c14185ab100211f40148f3d0a123de41b582c3808a316a141c119007e0a0c23b826f0c3e0d6c32d83990a1239640ef82c2850700fc00b8e5e823304640fd8017007e0464401850903e239b208cc0170a1204642d5880108fa00a4141836919ed0a0e00b85090232012c14143078cda0c1a141c47d0b56200401483691e95046601f8119025a012c08cc03f196e00fc0208c06805302fc1414017802e200c014406f8c3a01bc3da40cb8a123d1a014c017023200a4184831b0196389218dc1190052349408c80291c4e005c01b866916ba0cc41f2813b1c610c2601481190292388216bc3e51a4900a600b88350232005c16b85090dbe057c18d8e70802f0c24400836900520ccc00b830908fa16ac1bf8375008a30a40f0813f18550cf60228c02861304640148c03008a005e184833300520f0c1b185ab100211f41bf83991d3e0cf41b3817d02aa36dc203823907da155c12688ad07be170c0ab8641067e0384125841b002e2db219ec02906120d8c74f880108fa3a8401b8101067a36da1bbc40301890d8e01481191c410c26014830906c600a4022830886eb3ac433689dc86670ccc014864286c7012c5e0434b806e1e6a19ac95d19890cce0148ea286131acc660402980520c14014833302320f0c18482d1008a2f646048b29086e305a184c11900520ccc1e18309013e34a47238b61035e1cc411d8e5480530ccc19a834b0b560dfc23e88010a1200a41b180bb008a31ac62a8bf503c20d021b1c37f0952055c0b2804518aa0d8c5fa40299aca3cdc10e8375095202ec6ef8239080e00a4109437582ae05946ef83638472101c456434b850214240228f46867b0594254433582320cf4022811909dd0b5e08c82d686670ccc4008369066a0bf4025850917910d0611c840705b90cce19a811906650cf62848c0a866b0cd44008369008a01041904335808a04640208cb686672efc192c04b180d0c161b4880085ff0c1402582fe860b337c0208c44858b012c6764189808a3152096c045177d0466096811901960622096c04f031200fc1628ea11a7e00dc09682ef8dbe057c1bf8447091a19e407242c5807e3a8a13bd0030c8a101413b420587ca34fa0c4c03f009e26aa096c66916d9046601f8049009e330201fc12d03f600fa01cc0a9007100fe096803f02321424065804f1e9504f61bf81d908790466096803f0196013c162812d023204f40c485091ea106260598305047617140d78213043a2d3a09ec669006e35947a8821d016f24bc059403f825a0444177800d06d61c1c09e835908ca01d40c48205007e02da0c4c36b06b211c42328188823304b4192800d0e0e04f408c812d03e20c96284804f1e6d0bbe02782ee8643142466f418186d21d44439844706fe1922096c12d00860c840278c4b08ee06042838c4e8643013c021812d058a314418fc75110e60c6e223837f202d0c260008140825b010c284812c860f141c7d943058d76408c05942ff808a2f2217bc3df0c810bc62838f4e85df14240248cde85cf14242838cfa85c7011463642e18086013c0248bc481970dac0658118831306240e842d180120502162c50905a20b140218c650a0e31e41c5801485a30b1416842df86d20492168c04300922f2a162c8350a1207360278f46830306040e642c3823e0eac1eb42818a1231920eec281083a0772160c5090a0e3e82152c2df16cd0a1634d85dc83e702f47f941b7801a1b92016c023036e00b44b982d100a6394472781f31cad00b61618023036e0a1415280531ca2393c0168fdb0cfa1a6c2838e53057300541ef84e4854b0b1472541b7804625cc01189470046014c01182a505820a141688e511c8e395c69483890f0a08ec6d68731017a06bc15c83f70066128c3a4833b0a2206dc12b42c192e60a14160850702f63902160c2850a0e05ec16082b885bf19a460842db808e014c60342d98a2e1ac429842d78a1239a216acfdf09190b460298e4a8593087410942c580a6008a161c97300450ae62838b69112e0ae2019c3f7006604cc18e84c30b250b060d78d37083e398a15dc4371a6507ce1c481f28573011c60a42a5854a19ca0a5c5b502950a96011850905090a762848e38850b014c7104211880e068e00683790c090536453867c81df068c18c4095880a0aca031c407047203ba015c407047241e2011c02300c6069401540239d0638f472e823b004638a4031802b0c820f7c73a84051a62087483c406380463a0c71e802b00c6397473a8083801e0844007853b10d219d2031ce3d16ca3a0c1528e2880b710241208985204e2162015ce83004638f47358063005639d40038e5d00b614ea015c02b1cd5018e7358e8316ca39d40118405066217fc02dc3e51a61008e71e8e831cea016c6d88e5d053a008c11e800704f206f410c82ad04260cb4326803d0c1203f43cc405b9cfa0a7401180070325008e71e829d0046003c5b28e5d1d0639d411d805b1b62) (ReplayFast.packedGroup 6 0x1a605f83aa80b70064116806900b63d0a034c0530031016e013806900b6148c00c406980322484002405b840e1a5c15c402f800a00dc00c80531e8d006600c802f000a005c02d80b1005a02fc1684019805e005c00c8069005e001400b838500e212ac1c38297053d01a6017801702f9016e1d9802f80b6001400b802f1f9a02fc057802c805f04f402d802f000a005c11d8069016200b439d80bf0e6206bc5d440b187620ea2034c02f027a01a402d80050002009c00b8641068602c41fb83f9005a3d840858045015231fa09ec005005e016c034816d002e02bc09e416d804e005c11d816d0162013c5c486ef1ad105b600b813d805a02fc18d40b1875202f4027823b1ad2378c10e8731055a06b402182a280d3016c00280171f7602fc034802c815f013c7b3405b802e0014017805b015e02c409e80171ece2eb40d78045009e3214016821b017608e439881dc827b02c400b8005005e016c05783c30a960e1c10e8d6905ea06bc1dc40b1802e0014017805b015e19041a183df07f202c40008027002e3d9c0228c85009e02a4085802c81630e1c11d84e5043a1a5c6b48d951fba3f5a057c0371e923ea40f08fad080a08ec0d585d90c6609cc142405b80b63f045d2823b035e1cc46c4405b9eaa016c3208fbd1f820f7c0f0804f05f2255202dc0371f3500be0028017005e206c3d4402f800a005c01780af02221f3c6bc8b97035e016c7c940af802e00b400b8812805f04f40028001004e04943208343094a0fe411b810b016202bc1ce847502da00bc3108099050e07aa11bc005002e00b40098037009e010c1c5413d802e001401b8f76800b0d3400286c908f6009c00b8245027a027c25182fb00a605f411b8363035e1cc411c833285f73fcc1cd42378a0e365a09ec245069a0014013801700a61adc364840308f60bec11b81df06ea14245ce81af0e6204f411c8dfe85f719a4284824d808a319a122c34d000a1adc20186c908f6009c00b8395048a027c25183af084a180c0d7813d050608e41268731071235b2141c5071bd109161ca834d000a1adc364840308f6009c2a8828305f606bc09e82450472199c3988d64827b059430e87b50736019c048813d01250a0e33480170506011c17e439b8f6a129c0aa4395869a00141e180cb0a0e0e6a17ac2f51751056e283815a86433d5c6f08b87035e022611c81a90c6a18cc80186511eba0a5c1ca886c800b001400b80890642014c7f983a68643022400280171ec2011c7f98c4a821f08e439840898642001400b8089021e014c04f83c70a0e06bc1dc8731047601141d143b99b2e00546ca83df0d960ee46cc43c780a60bd65d68045080a068c59a410f821e06bc029801705e90efe0228c8285eb362420f8fc0821f005c04f8053174902261908027069a001404f8017077e141c1e9815b035e02246b7873104763dc2044c089021e1cc411c823b1bd5043e6888d6d080e0e241264089813e05947f9861d07aa1cc411a803501e6212421c810f01120bd42b085631256245c2ca83c687ab011c5ef415b87260f7c5c6838902b62e421e9cd69171206bc398823b1ecd0efe1908005013e359c5c381af0e6208ec7ae4321800a005c19083bf079f014c7c643bf8a0e014c04f8017172e3e440d780151f1e0f7c7c18f930d960ee631884e4864300147f9832106f7011c6214005800a14241bd83bf077206bc1e587310476014c7a843cb80a635921dfc0050a1209441bd43b980a62e121bdc017173a360c0d78f770e6208ec7d642dd831e06a201cc38903c20b72002c37b004e0d34023850900a6311400280a90a0e00e47a743b781b641e21bdc017069a0a0c01380450a12319c00280a90a0e3eac01cc01500720ff40a7837a8767005c1c243b1809e0ebe283817b1ec90eae028802c8753013c7b043a7808a31fa184c04f06110e0e1c483830d950d3600b802d00a20d3400b802d009e010c7f98c4887473fcc642434d802e00b4028834c85e31424178439587be0e3a1a6c017005a013c00b82828643005c79d430980863122151c32d0c223122013c321002e0c240168027017e0a8c4218d0485470c8400b8309005a009c05f8395073e0a8c1a683a28547014c151439f80a633ba1cac027006e0c8466e8cdf069a338215dc0bf09ed07761088d18804f0e7c19082bb004e005c184802d069a0e540298d0508f6128c0ee43958a0e33941ca8ce6869b005c1a680531a12101402281a317990d3600b8ce319d208ec202823f035e063c5a282f785ee41e211fc1a9047e18d41a68534873f0e7c19080170747014c680439f99c20c860258017004e0c8402680171ecd0c860268321132e3d8a1cdcf571eb60e561fb86c8864318cc32886af043a35a215dc017072a0c8402982ba86430c841cac04b002e14240268f48872700545c7438f802a3d6a1c6c5091ac90e2e7a48c49112e2e22013c38b004d097e283825e871701340298cdc804f005c6778017004d0e1e25586ae870b141c2848faa8707406c246438181ea0f621bec5071c050dd62848d8286c7141c5d543338a0e384a18dc5091f4d0c26024801700a2013c67143078a0e3d92168c5071f950aee2848cf4850714247a441df8a123e6a0eec5071a0d05f62838f908053014402487fc802f00a402e826f002d00fe19f81d0802f00a400b817d007e))) (q (q (ReplayFast.packedGroup 6 0x8542c885710cea11241444129900211f4254407d80d2007c3348202803f007c7548053003e01f476c40ab825238b203ec01f1dc22dcc055837f00d23b1c754848d0cfa011434d8c2900fa3522055c01f1d52011436f8c28803f01a400f8ea11d4e2db40558db7040a1172055c069003e3a845b68ea701560cc41c4848d0cee19c42828eab0cfa1a6c33d868d05ae3abc00a83df044a0c4a16bc453103a0c441a740ab80d2007c5b68ea71d4a02ac7108043183a3a841778d3e8157007c7528b6d1d4e01a47508e9f1d16005c75780ab091a19f41af8ead0476087a055c06906fe0e44660861d0156004200fc053003e01a41f1828505ae013c5ae42d785ae10141dc42d786620ca433e804f0d360b5c1e4401f80d2007c7618ed7081e2dc419883ea881f101476e43eb865219f434d83c907ca351a00fc069003e0fac2078eb71d2a370400b89571dc9103e20781a7082e04040228c1a882f01145f7440f8dbe057c1bf8447119a405c6e3440b84fa0b421f5c3eb002e3a3a1f5cdbb1d623b2c4ab8e8e8407011461041a382ca1a1c01a401f803e080c034837f0346079a101c6df03cf012c0228bc08347068c0f3848d0cfa012c34d8ccb00fa32620f3c04b1681068e0258cc4803f01a41ca80ab072a0fac00f8eb71dca3a5413e81e1203a3b8a00fc37f072a0fac0f3801f16de2d345b581a307ca07842ec815901af08d406b401f8c3a0cc424686770cf619f43408fdf0bd208bc328869b2046007c6a0807d8856057a00fc05702ca01f402d81d90a7a1ba400f80fd018a03cc20182351fae156c69e405b82ca024432b809b04e6007c02d821683cf0dfc7478ecb03c2079a055c61d02ca026418080670156080c09743eb900211f403741e787ce079c76443e79d8a101476441a384e609f420c847d16ed04961de80b9060101a60348ea9024a08fa034c06903463a7a077c40d01dd0f1e0298eb48347014c03481251d6901a609283c71d4a068c03483c7024a3a940238ff318390f1e02981a3024a0f1c82783248347068c1f38ea6834704940d18ea51d16102c1f58db688170e2420382390866022469f43eb824a3a940288e21024a1874752800d07090f9e09283d780a63b5a0d1c053024a068c1e3861d06410f1e006838683ff012c66441a39b7e101c0d1838681bf24ec053c12306d21d4405381ff01be07541d9c33f06390c5e073835a843f101418c4125824a087c0918ee9063e3b8210fc125062e048c74d831f1d290496092821f1d2e3ae47738d49002e3bac13e8221042a193432983691fbe400c0c0804f1dc21c34716421f824a0c5c746821f06d20ecc74e880107d50ece1b4827d042a19343298fdf200606040278e950e1a387a18bc125002e0c5c41a83d6862f049418b883506790c5e09283b304fa0da40f0870d10e61d441db837f088e0c5c1e343d3809e388a1d9c835034f011460f41259d16049409183b2824b3aac74f801706d204947578d3f034e3a9c1db85ef0d4a0f9c6db8e2110e61d4406480a706fe119c0ff815907420f4c14941a786d21c34710804300923074660803f819200fc0d3816287e708e41e8840701110fae0278e1e87c7013c715433d809e0cf21ecc3990ec90f5e0228c2c87ab10340a543d382ca0cfc20180f506390f1e75680451fe630aa1e0c39107810ee60278e30876f0004105412386d2056c09143b39d4e0c7c7564123824621ca1d8c6c50601058e073816306ad0ebe006804718810e8e023805317bd0e6e023805316590e56008861c871719a41c3c04518490e160238c1c86fb0874357429f853e3dda1bac5050a123b6a1b3c34707550d8e11a8034869b0bd47b38053008e31421a5c047189d0c260ee830900450cd64bb82f7986e011477942418482319c0228f488483014c17b40ef848203ba199c5091d3108fe0298ed8843f087c10e823e864b014c190c04f00450c6e02987f485fb014c7bb42fb82163cda17ccf4905ef011c62242f580a6011464242e780a63b7216dc5050a123aaa168c5b509110aee0208324857301040258c2e81d71adc23d80ea85471414709429f8a0a3e4214bc04b0dfd0a160278e2484e3013c71942459ea6013c739423f84423a6210fcd3d043e357211bc23b0ab908b6116850906f908b66e285051b75086e12f85d0840f0b9c19a41eb808e01343e240a786d2029a0f1c34b0f45077602882da82fb1274138416d86d214ba0adc36703c500160c58004827b0044001410b8a0a3d02066c0bf0199041e2848cd0819b118c3dd40b181ea0052044c67d1fbe1834083407187be150202dc235019900be62a86691729009e23d839b0d9100665998ff31735001602d8019000a009c00b8071005e014401680bf0176014c02888c31bca08e439881ad035e2e2c1a18611008e312a017c071005e016c00c800500a6022411c8407047e06bc0c782f702b502260288775043a0e1c4e140718032014c00b8005003201c402882bb005901c6017805b0032001400b803700a200b405d80530786377c6b28239080e08741db402f800a005c038802d017e00640588005005e005c038802d017602fc02d8019004e014c6f08089064206b41a180470c22311a017c005002e01c401680bf003200bc058c0531ead02be1fb864080e3014400c405b802e001400c805b00a200b405f80531e79) (ReplayFast.packedGroup 6 0xe4620385572046171443142438486012c1c843ab8756012c0228bbc8757264c655419d839206721d3cf571e8e04046f042ef85de07aa1a7ce4b0c3a3782144c4e905110c9e7b080831ecd051e0e7814685cf0e24193868b069d07ae0f582e719c50b8631a865310c50546006815085770aec170412f817604ba092c4f902490bbe02582ee804b02ec01242bb80920aea1ccc23b1fda1aba1cbd0030c2d0e5611d823285c30b8465b4391809e329a1c5c40d0bca1ad216dc04b05b50e1e19f814c870b014c673434b86963d921bac50700a23e421a2c0511b2d0d065d783311f5d0cf60228c5684a701145e581f104a50cde01b8d80862f0dac38642ef80a6256a173c04118910b96006852485b7010462541ef80a60e120dac44703dd04be0b2812e82a305440da401180223b6216bc3a31ad10b3e01c8ea2820700542d6810307390aae029837a851f00e475940cb80a6032a144c471062d0a1662582718086393a124c165025108fe0088eea845f014c6434225880a101c5ff420d86622e3a102c0391d9d080e0c48f3683ff142401c414988a205220acc03902b107de029804517c9079e7ab80531f75069e0228c728347014c1d3419580a601145fc418780a631620b8c40702e105be7ef809482b30044768414f866e26120a6c3f90639052e27583990d8d048627384f1082a061a033c053070d004601c80111d463a4400b849a802300e40a68067002200e475180bf0295004601c8ea30022013c713401180ce00e40908ea3209e004424d831500cd048601c80670242389c05389ee824302fc09040678072019c0a6c3e11c4d0526262847e80cf019c09fc03900d5019e03380390c51019e01c813f1d9a044401c8ed51d463a440a481e102963b3c7608eb3020236f476a8ea304fa019c23985d9046a068a0a5c6690c8504fe0888039027e3b540a4ceb31d463a444ab88a0827f00e4090413d8762113a090cea31fe6190a08cc40d0fd103b6076816281931d44064836908be058c1f783b2821b05347ed40ab83ee065203ec3df065a083440e4073847a0432034c87306fe01cc466405d80a23b5a01cc01f007201a405f8e2100ba267a034c04f017e01740164039803e01a408c8069003e00e475880371d6d00e6034801f00fa00e401b805d07ad00e60348ec5003e01f401c83e71d9202ac11e82851a8602242198fdb06fe16ac76140ab80d2007c03e804f0f3500e600f8069007202fc05581211d5e02f46db8e9f017e388413f805b1d59048605f81211c46014402e8eb4824302f405f827105ca048402e858900b60b9a090c1e300b638c201cc01f00d200e408ccec7006e3b8201cc069003e00e403ecea1006e3a9a01cc039006e3b9475b80371dc609f402d804f0f45016e20682d080733b147588ecb07ce3b2413e82d10b6a05bc3cd401f80723aa400f823f009e01147168315185100e601c8069003e016c1378ea51d420b6c07583aa80b7007c01c805b1d5e3a7c6db807d1d4a0e243c28eac80fb36dc756840d05a209fc0488e2080b700e403e89a7007201f40348ea51d5a014401681190c3a3a7c7578ea100b62db208cc6690709016e1c48331091a011c33b867b0cfa30742f4822f0ca2125c0ec805a80fb00e403e8cc1009201f400f80391c4211e4660804102be307203ec0391d5e3a7c00f80251c4203a413f8118804b009403e4119803e00e475780691d423ab42da89b904920e5c0218c1d0cd22db41988505132a3aac1a280ed87e20a3a01cc053007101be0f086f880cf187403380108073007c01c806f01da36fc08c832501d60dd208cceb51dbe255c74940ed803e01bc07683d304de09c4172826f04e20ee42da8119088e098a08cc459009e36a2076c1c1003d024623c83db07ba10d420e84cb078901be048838b00dd0246037866903ce01bc334801f067a01f623c816509521c32037c06f03fe01bc00f80691d263ad40f0804f005a059403e80911dbe1adc36487e50822053c0758400812309f480e8edc80fb013c1ca802c80cf059420c87b50556019c14582cf012101be00f806900de01f418a81488127078480e407d83ce01be137813d004a0f4c13882e5009e387c0f0901d1c61009623c80248073007c0348ec3009e0114712831518410096037870c803f007c0128ea9008a19a46144025803e009403e8ea6804b009403480391d423a7c6db840702423a940808e8a8073009400f806900a600e40498eb51b723a3420380171d7e052c75e409380960114049840702323a4c6648c2503c208e42ed80a90682055c0764119820219a460d40938cd22fba01ccdbb1d623a3c203823912ae00e476580171d8500960128ea7003e01f63348118804b0094034809300f9048675083890a0a056480a8eab07be114c00a8eae80fb3a8469f83e51d5a101403e409380a6009203ec3c90caa1a5a012c01f00fa009471086691355009603e8069003e3a947508d3f07ca000c3348ead080a0f2434b8fdf0dba0f046608165004a04a411a821f1d5d01f603e80928213100c2ff4093803e19a419e402581e603ec08480250242105203ec07d003e069c75a8edd009601146648c2502ca02a4049809106fe076409f8e92834f19a40d38669009601145e08bdb185605941f2840502520f2461686970d321a7c13e85b51fbe1b7437b85c50e26)) (q (ReplayFast.packedGroup 6 0xeec197402781b6017c04380950162061c1988053064a0bbc5f286b7004e100c0768bf88163031c23b804f0a0a0d6c2c68c14812b310c04a8505189e03ac184409588ee09bc1ad8001017a0dfc5f9848d0c8a0b82043c04501b6017c04385051e8203ac14840878662021c02381eb061235a401386b7012a378a043c0c70786010c04380bd0161036e06d80f7022a011410f40f781b603dc086818700a6321c13e8c8103c24074642410d81ee036c02f8c4918a6310c0268bc5189a0e2424681dd0cfa0d7c0868bf302323142086c0bf02ca0e042018c510476043207bc04501b6017c07b80471e7503de184850504ba02fc185804703d63da47b280cd1ec60d3411d80ef1bc602ac0aa81650c9a1bcc22383810426163c0be85a081db08e40a740db81b6017c07680f70df60f0c351817681ef070406c804f182e08ec2ec81e1182503b602280db81b6310c5ef8b2d18a6017c62881c1189a0364077900f17e6193c05e86f7036a098a06dc05f01b6070412740db80be036c0e0829081b70f0c04380bf017a010c058c331118636b411c814f081a3952043c3310082010c2828087016208ec15a80db04c60704235845f057603b46d640db99ce394c0128de88163070472a40958472100c0a74087838234a202fc08700be00dc04a822500be00dc04380db0129021e02f8037010e0b0c0008045191e09f40e18c88810f00dc6258d6b1e7a2e2c1988f6d04760ad4021884480bf021c05882250162021c02f80f702cd04561cd8b3481ef0c2c0a583e503d201142828b3b167a101411d811b20f102c6043805f0162036e0d18505008a322c00a83df04460452058c05f010e036c19880f705160f94282845d016103de19881f707ca14141f980b18bfe100c0228053064a0bbc5fc8c8302ca02c206dc0db027a0a2a06dc33101b60f9409d82230331036e080804517ae012c0278bbb04922f62043c05f010e02566258b8b03da0c2c06d822304e1021e02f8095010e2cb410f8b2d02022d641278b2d025201040b28b44810f0cc40438bdf07ca04e2043c08704ba0cc41f28134810f0cc404383e5027603dc111c3310b5620041bf835d091a248c189408786620c2c06d813b1ae1017e043805f04460b0a085c10b06ad088e02f8087044608960228b3684470114647827d00962f3c646804f18220cc411d900f071619340558bfa80bf017c04383ab051507a60228b2e827b0f941988045061d035609e83bd0601017e02f808701aa07a4022820d809e2ca20f4c3e5066204ec0ccc045009e305a06ac045009e2f6202fc08700be03540b3c0450227014c59a40d5866207dc1f285ff008a08bc09d827d0096035202fc08700be044c0a583e5008a2cfc13e82231679052e0228b2482270cc408983e50276011464b827d009617fc09d80d5880608945e9816501aa031401a80f504ce110412382cd1321044e0808505008a09945eb8be702262fa2043c05f010e312c1388f3d189607b44ac8b8b066235ac7b6823b056a379410681138616044c0b28299075a03d2089c23b02ca052c055864d201e09cc20c892b08ce159c2bf816281573f7c7ee81130919021e043809582ce358a043c095010e0f940558c53180e07a462840ab8332021a04ac09507ca02ac5968331027304ec62840ab812a0f940558139043f011c5c44139866204d609d80471ecd02ae020809507ca017c0c581350272154c2a58b9104ee101411d86350dc641e42ba81ab01561aea09cc13b172104d6080809507ca0cc428285ff0276100c7b88ce91bd60594062803501ea212413382470ace21c204acbdf012a35ca085c3650279025612e8d7104ee08ec371821f1ad9017e10c805f021602540228115809e304204ac3090df602541f2804501b20854802864d009e111c7ef8b290fe21232085c05f026a0b0c10c8045166e323c198850504fa012c6458215179e08ac114864d02163f7c5fd8115191904d602f8139063607dc1f2804505de014c09a827d190d04e602f8139057e0eae1f28045165e0cc4187c13b18c10afe02f8139051701145f041398432040404a83e5008a0afc09a827304fa3004282892b0456325209ac219042a401432984470b52034409c813502620a9c0b5828a857f0afc0258bd4857f0f9413e804b04462f4a04ac045164a2fac13e82150c9a3f7c04a8be884cb012c5dd405f8432017c14282650563310c148c0431c8d099604383e50332314c0fe8c0683330664127c04316c106661f28331027603de0218e54810f2f7c0218d2880bf021c07b8219077e08ac114810b00be0664107cc4b03db011c7b041998332084c11c8196833319347ef819700560c3c1e8419797e6011c6f140f781ee358c79e816797060f94198813b1e8503de043821901ee08ac114810b02ce2e2c6f28f6d06620ab20b3c101016e37aa07bc21906160aa44ac802b0006066407b410b9256093c0b3408785de000c0cb8199021608ac114808702ce07b402fcd631e7a2e0c02f8ddc83db07b4106c2db19c907b608083aa82cf0a440b38137057e1b02043c5490a5a021c0f6820e8217042c4ac830b0552086401580f792920ac4118826b04ca03dc2018505041a17fa158c2b1055e0a9c297813506ba111c282820d02e90efe282834a877337dc1ea8f96849b014c12643b380a60efa1d8c2391fe1) (ReplayFast.packedGroup 6 0x1440978e48827b04dc17d807b8262002c0298137125a02840e9818504d208c4157813d037a01ea09ec92d014209a411882a7055e0a7c28e813d009e008c09782a2827b37fc0978320827302f44b74137814a04c60988065026b3d0401381a50a0a3cda098c05300ca009c7c881a50a0a3dda096c04b0259044e72a804318a10426005819c81ff31440208ce881df0cc409d40e58096263206dc053034d03660328027000e011462d8003006e069462a4065804e069407280db00ca009c07780ff01b211dc30f815d0a4e16740c1859881b301940138007032609e410c81091066010c62880d918a610341688c4c8213395c72a8dad0062084c3268e510dba046207fc00701ba000c01b828481df019406d80b18162311a072c0db0611037609a8c4481b7009c0d280db004e01940038003209e18741d380dd1e960e446ef40dd800e00dc7b68de5037a09e417082190b620ab4376879881b7009c00380f700ca009c06e8c451892312c2828037189e036c0268bc481bb0bbc0328027000e03740de8279122a08c4135803d065a187400180e51e8e35947a583f31bbd039628280371ed5037606d82f9006e07b206dc007037a057413c866f122a073c0b58137050e16fc0a484510fde04c2032c065034a009a032c065004e09e410c804518d607841cc8c6e81070114632406f821200d2032c045010601940138007009e036c07b80c708ee09bc609835b017a305c1bf8bed081a01ba06dc2790432013c003800301b600dc11c8c8920ee3f5a06dc003006e304430e8bfa81070114013804f089a303401b80bf18e901960228065004e001c041804f209e3062041c027000e09f40e1804f209e304a032c027000e01140328c7104fa070c6354065808a009c003806500be323a032c027000e09f40e18c8900bf00dc001402780ca017c032802701b603745c2808312760e6c5c4408397162e1c0418b9081bb036c032802701ca037449d816681bb011459840db80ca009c06e80db0736044c5c44073881201ca072c065004e03740228b33166e020c59e40dd966201145c24087808a2f1a032c06501ba039400780871276050409c4087810e03bc1bd8f3a81df021c18d40e581ca021e03280dd004e03bc04380ff1276003c09cc3690f060c8c1ff81e509e6293c1d08352825b013c09640ff804e019406e80ef01fe021a08dc00f028103fe007893b0281021e013806501ba03bc007811b06120b5c043861d0d920d2c07f8196823707dc184800f0c3a014c022811b19062fe436480ff844208e41ef862a81df090417f80ef1e8e311407f81358086392207fcd651e9e088406382a91e9600ac07f8dde81df03bc07ac04f03f503be06385ab06fe0b8c0228c6518d20e5463740dd804e037407780ed81da3cda077c0dd004e03bc022811318a903be18d80dd80ca009c06d80f501de044c06e410d98a6010467540dd9e9e3d1c7a98c451aca01040218e490c3a0372077c00f1e9e3d1c7a98c451aca0bfc02080431c9203fc06ecddf01ba03bc7a840ff9e9e3594110802505523d2c07f86530b52400c24183c901fa0dda07fc6af1ea103d606d802706120be4007904f010d037611c882b01fe19343048fdd130a03740d581a909760b1c0d881db0e2d036e06d800f00a6011408640db804e011407a40878612036c30e83a3008e311c625808717e504a611c81708237003c0298045064a31cc5f28c7f0c3a2fe408ac239080e02241cb82e081db0454621406581da003c032811b1886012c5e381290786048c2928c5900a21b82094c00f0282061a08dc0ed00ca011408ac04702263cea076c06501cb009c1014065804e0194076817b022a03946238c4b0106314208ac17b001e00541ef804f00a60114089802318e631fc30e8bf909b60b82076c01507be03b46228c65009e0bfc1268c0b0532031c23e85ab18d205541bf83ed17e903b600a83df008a3d1c023804305fe3d2472480ed0532275c23e8f4b043205540158dde80cb009c0328115188e31140078113061218745f982e10c8a400c30b904f1895045607a800f00a604360898c8704fa070c086411386d20d42086c053190103d6638827d01c731bc071901c81cb003c02380e5024603d42924101801e1492032c18b0a96009c2858045008e010c03280ed0246003c07bc00301eb02fc18440ed9e920704724406580ca0396007820b01b73d841848f551ad218746f180878472101c0cf82e080cb01947a38f531e963d247a88405047602cc13b90230b8a1b8c35d81ab201e15dc0d881b304ea0a3202fc1e91705009e043805f004e311c0238f550a0a0e3c7ad804119c20a64144884708fa02c60218e4a810f009c19e805f004e011404380b118ea00dc0808bf7009e30342d5880102520ed40b48165074102c6063804f1819021e0298c7280bf009c02f808718ae31f413e8c7703c2407463d4087808a017e0138c4700be009c04340959eae359c7af89d91ea9021e0238f5480bf009c02f80430382392a02fcf390082010c2828d6706163d5c6708f5f074e392c7ae8f5b006e059411d8f590b6a017c34b869f0dba171418c85730d5e100c2bc821901ea158a02fcf57006e039402f84470951017e3098f56804f017c06d8027010e2cb408980c70419021e022802700be036c10f84770a0a2e3c1c983f507e2)))) (q (q (ReplayFast.packedGroup 6 0x15c19a411d823a17ea0a4c9e30a8e040a08ecff31e3600342818379036e0cb433183df1e4e192c08e8960821b012c03240f38a12002e74985051e523bcc0868335064a002c079904f1e4d03ce04a816b1e060294787803701e619a45be40f39aae0f9401b801308ba374c49681d3043203cc11a9079080a3caa0a3c053013504f62f68f4680cb04f40a38cd100ca335c669831f19b5051e669806519ae336c2028c9b07ca0f240a3869702de2d0a0a3c06519ae00dc284844d02b10516206823d029d041e1c28d0719ce041c022883517a1041e103802119b101960838159027a05143b88064828b02fc0bb813c820f04f42838cd90246041a09ec88f19a904de0108135800a0562097c27b04fe3da2082c27b0d8503ee1ef801507d102c608280b081e703cc07d812f0d7904b609682ba8263141479041299dea00dc7774127808a38d201ac3690069005e010801681533cb401b8f1280eb02a403a4125818e0c147884115804208e40ac82dd042504364478ef300963352084c0bf05c903b6010803881d7089c489409b8042001401c858501350396284815881b3039408640d19fa610dc00f8f68819b3bb4056c04f1c6d02ae0228053187220d479340a180423b040028fa48137008475180051ebd021e025804d1de501de1b0835880cb019465a804118090196021812680bf008411f401f803e00be28480238042056200fc01f058a012c00f8023106a021a011c39f003f008c00f802f000a017c1db8f751f02013c3e68f7b07aa3dfa02fc2fd0b6e013c02f801f004200b405d807680bf008c1e7402f803e008c0108eb1076e017a00fc023003e01947bc8f7505fa3dfc13b86351ef61b2c02281af005d019603285b7106a0cf2032c06501363fcc022831f18c1026e022883518b501de029831b042237ca032cff30635007e010801f1d6500ce32290030301008e01980bf026202fc0008023017e0c92019c02100ca00cc7bf8f751d6200147c082fd1ef60f546f78025026100ce09184a30e92130c1fb802102b2001403b848500661184048c4a10abe15942c082d880ef0fdc066807700f70cfc2bf814d0abe158c2d78521109609a428f407982c6117c03c407789860a4c20e812503f10196010821b00ca01bc28383690e1a013c731406f80420a3a032c05f000a0c6c0f985071f323e541dc8f8680bf00841e3403587de0c72011c0ad0df50086010877100ca008a013c32f05a61882011c035004e001c01180d900be3cf2011c027000e008401182b1004e008400380230df500d601a80d901d900d60138007004201ec091802302623cda011c61d017e0242010c023006a35e46c48065014a02846c181ad037a2d4419880211b2615346cc4021804600d46c48d7900ca02946c180a1037a2d4419881ad03a6002c6b483c31b2a0784365804f004218d439d809b0c8a145403b82b306ba100c35c8312806b01ec01a81d3014201bc28784b280df01bc011803503a6057405081ad014a02ac1e5895301ae014c6b58b4f08a6052c198831105cd01be011806f006a147406840d780a6359a068c13904b102ae6c88d871ae636941c18b5280df008c150403580ca04da011c135001600d40e980231f0608dc7e04023826a02840e980a5006a002c068823701ae06f407580ab1f5a3f345d6804b009e15741f283311a12008c11a806e81d704d400581d301a208dc01a851d1c29035e09a800b03a6034411b803500f63d9c192813901d6034409a803501ae14746f140d7826a02840de80d1035a029401a800b01ae09f428e81c31c21035e1a08baf1f9e385c0b986ca81a304d405080a5006a3ddc06880d71f1a10141f285ff06621c0206bc0a51eee02840d681bd172e1e8409c8df281a300d47c940ab806a04d40058f611ece0c9c29d83e51e9100d609a807b006a16b405081d30a1e14aa04ac00b0cde072408481a10372051201ac095006a014c0268ce0812b00d406b8135001601ec33780ab006a04f408a892d0456051c10c80531eae3d1c22983e5006e0254802869504e6071c300816b0ec2034208ac13900a614746f040d780a63d7a01ac13513ca02ac09a80d7029200d402980a5022a013467541159086013466f83e5029500d609a80ab01ae05240058053022a0cc409483e507e617fc201814b1bda074c2ae823500a200d472b414b8662114c40e81750d2e0d2416a41298016074c11b8f6c822b035c09a80ab00a6002c0948f6f1ea604540288ded0c3a395a094c0d7026a02ac0a48053001604f47a5845300a23924094861d1bbd05260058053171602945c283e50a762e4206bc0ab026a04e4029800b0a3a074c11b8dea8157148c09a89e50292052c0298f4517063cf402883e5009a1174723881d19ba377434b8fdf0156035c159414b829204d4029814b027237720a5cb83066202840d68f3f11ca0e24217414984a204f6052813580ca04d403282aa826f011c0c38c42826b0c6c79d4115801e0452097c1bb033501ee03d812f0ee20192097c07b0ee204d4097807b0ee20194282804518bd04c60278e58825f01ec3b8802700ca06940c440ada0160fbc18b815b06d6039c18181d5015a01d203dc07b025e3d9409b8500825f04c4005807b026e24b4050813d0a3a09a411882af054e04bc0de82ca825f05242828de900a204bc72941499bbe) (q (ReplayFast.packedGroup 6 0x1d40af40bd839a39a205dc05d01763bfc00f8f36817702fc0c5801301920dd4016405d80ba01f6782801f1e79017602e8f11076e0314036405d843a017403e80bb1f4e014c7a540bb80aa08e439881af035a08741098653017616a40388bb08177015411c8731035e06b410e821320ee194c7eb85a9171601c600083430c8201c401e407d876e001402a82391f6e084c32686dd1f6a04647d8405d83ce0edc7ce405580aa017403e8647009e1daa03ec1030042017402a807d017a14244e581e280bb01f405e83b700aa01f405d80bd01f6040c010805d0059040e02a807d017602f44ea8e3e81f701f405d818b005a014402a807d017602f40c583a9005903c60278e3880ab00dc07d80f100aa03c4081812500d9040652e903c81e303ec07881230c5e03c4080812301da001407d8037024a3d246b48f69025e087422b8043200a31241ef81b6824b014407d4123802e040407d80f1006e01f405d80bd02460edc79b8f5302c2115c803412380fa03c401b81231ea103ee078803700fa02ec05e8125004203ec724412581e2228a081c12300f903c6081810101e200dc03e80bb017a013c1db8e38820701f405d832481e3013c078802100fa02ec05e80fa81e3007c010803700fa02ec0278d2d1c4a001410e8161042a194c192827701e1040601b8101009e040a091c0bd076d040e03e80bb017a040a080c03700fa02ec05e8101020739a41db845a820300dc7a3807d017a0edc2c1407d80fa048c0108dcf0246008401b81030246008408080510015048e03e8101024637fc0298dde8247142403e81010b12078a08bc195032d01f603e812500fa02ae0298de080fb02ac080811700fa384470b806d1bc6078413e82610bb101f60918039015604040298de71bda0e242838de9002637940cb81b700fa140a055c0ab024e058c01c40ab815604040528308824f02ac00980c0824b04047034117822e3732091c0a50042040419a4117803e3772080c101019300041db80c905d5040608b8e05022e040468a8def1b9e00846dd821d0c8e1abc32982771bf9045e08080370a12078c01081039b5602fc6ea41018202040c6e88109804214246de41039bfa0406080804f1bbd0406284803905d220ca07dc3b7005902be0798f0d1e0215ac0798f0d0ee224b40368ef11aaa08641f2829b1c7602bc27a8f2481e720d4048c09100d903a6009815c812b0c542ac8e3a811b00c402180f28063049c6024015826e00c400a847d018e025440180e9023a141405585ab06fe3c5c0468dcf10020db40aa82fe811b023411940e9826e1a7400a4031826e02ac77f803108fa16ac282858d1e1100c609b8031029630c2018c137100600c403640d1823a141477f40c7826e0054063847d0b560494282858d1e5d025609b80ae804f3c1401b8efe802b01b419a80d1029a00540138053012a2692062c0531de900560a680ab08f603ec234801502fa0ff421f8053111e1734062816681a301b40558080815f02ac7868585012202bc03640ab860a034403680ab0121034618280d10156051c0028ecc8157034409a830500da03a4080811d002a0f7c05580d504e625d420284e50d2e1a7c7ef85c502063f6c7834103842a08744a740d582060dc40a440ab81aa02ac77a41018a0e03a6068815881ab0344009816302b1034601083050173029419a40af9e4a16ac23e858d026102460298ef08053011c61a40138246004c0148021001600c60298eec8053004c0918029103600b2014c0130246042403d401387ee1904091803108060fdc00980210202136405e80bf065a002c02880291c75004e04881230062004c2c280af001a413c1728373041203a401680bd02a209fc26684cf04960144036826112ca226c4b581170b0e20bc15b8968815f048c05780b9066a0b5c0cb823901a23a943778b8881a308e40f786ef073502e604881230062004c2c280b8815f024409180310026161405780b9817a104c20884a308c202e424280d505dd02be091801304fa0564022833500a62fe459a8097835e0ec2048c03107ee0c7433585eb0676024412b407b866a0c6c1bd805e8063048c018405f803e3cea018c749017e0fdc0db83088027004c018812300d900c6009817b075e004c0bd8525017e014472240299c6e36ac0188d27029e2d7a009c021026a004c7c5802100263b546c883f70c822e9c21b8fc880270fdc00981230052048c009802107ee19040288047005a042459f40298c822eba009c05f0042048c009800d209e00b402880d11b35004e1fb80af0d02004c32f82f30639004e1fb801300f602bc34082ed0246008405c849f06e21c6c149813308de13240168097005102be2e280af02e205cc02f9023035e1aec64b804702463f4a0b9c02116a62ee41be8b7682e3007c6298123008e3da20b7c045187105ae0228c3282d3007c78041679de23bbc5bc8dcb08ba3bd20b1c00502bb141c08e414d8a0a047677c804f02ba3a6477c8e41023a375c0a685091e2a06dc28183df065a3c843258f2f062e056a08ece4101763be40b18f151fe604720b1c33302bb057403681630ee230f20b1c0451df105760298ef882b7014c036414d9df204760228c3c806b0cfc01a40f3809e30ba036c00b1d2601b40798f0f023a3bca005c2f7014a3c3c0c5800b1e3503ce0798f1a8297) (ReplayFast.packedGroup 6 0x44004802100a601d2008c0091de200847518507013a3d6a004c02700120104008804916f1010619a80098022009c004801301da14245c28049048100260768507171e0bc4004889701ed009e008815b004e008401c8507008a014c03e8baa804f008401c8013005e14240298026802300bc008804100a6004c045823901da06bc398838c8117004c77783311a9e051477d4041802200bc0208021023a022c28280b91ddd022e02980108083010408e8507027d01060768239035e141c3988053011a0bc2008c02f001601b411c8041002206bc28387311b2d0106017801300721424013cf490116009c7d4402f814600bc0058dbf0a0e142405f8e12805f027c017815900421dc4032804117e100be284802f013e02d404f80a8805f027c0178ddf015324e4121402f805e372a04fc0ab013e0c2c0a680210459027e04f80df1b9d027e04f8021007202a40558507008a380c01f8bfc8157004c0648ddf009e02aa064c09f0192033e01081fe8193027c284803903821dc46d5804317e1027e6e8809f1c16004c0848dfc813f027c0518e0701921dc45fb40c9808a3782060c007000502a628480a8817f004c6ff40bb80da015602a8014816b012c65640ab838236ba051c0a3068e016408b40a380a60b3c05180a99bbe004c14140a383fe02aa04fc5071b79027628480131e8d018e0318158813714240748eee813300846d385071a99023e00f8efe81173b0c0028fae811305a479c4085809231c203ec049190501d676685070a123efc0098f9a80e70124702843716b501c61b4838680c7141c08340018002048200cc00100310186000809e80bf00041524059800225ba02ac00104dd01260008668804700047f940038002000a00ec507023a004c41a8c38802b00740118f2501be0054798402380463c6201ec6df021500ee010860a806f04dc652402b83ee0b5a014c0f501b9009e4ab801e801700840054023803a142474e87710046310200ec01d00d9008e0228efc802b0c7c79a4001802a000200ec0531df9000600080271dfa01540248029080e009c011800107860edc0368913003a25dc44b8b788053008c000804907860edc079802900d9009e00080490786008c1db815a802b01241e1805501a600540604023800201241e181290046015420380a9004e00dc0158f1908163c5a015c00100920f0c09480370037013c00d40238002012401b8f0c8037005471c4001804600ac0008337009100060138055047200840248037007606ac0d480010ca6084c0c78d42800306b40ec80550092101c0138239006e000432285b1065210cc04780e1065a0dfc0ab808b01fa006c04c803d168d00ee02a8049080e009c11c80370c6a18cc32285b1200619441948433061a023c49383cd042610a41d284b5090e1554080402b804200ec01c8027009201541f98239080e022419583a50786034c0608059085202140888037059200ac3268653067218247ee90030d06023c0d583cd210212d438b403b804e01540248023006e02847d180731f3d00ae013805504721bba011c027009200ac02a803b07e608e41e18023059208743988653035a06bc2d48071076e2e940298b86807700ac0248055004e08e401080370076101c02c80630652404c33e84870c1a1944186808f01c2084c10b82bd04b615540c7829500c2294405a403b80920f0c1db80d71b1100ae02483c3065a0edc02a811f07be01640138239004200ac6c48ecd0592087432981cb0b522e9401d80708057047c1ef80590056035a02cc02700aa012449386970d3e3f742e281148057014c08f83df00aa0084024802700b2017c015821d03dd017e04d811f07be0084751802700aa08e402482c90ca6400c023881d18f9016604d83df00420164751802700aa08e402482c9043a194c02681cb0b52400c067881d01fa2e9c0bc8d0280b30f7c024802700aa00ac10e80ec804f01241e18055004e0164010801f1d3e00147a28f39080e0edc02f807b014603aa02cceed00b201760228c3080b3012402a8eed004e05a402e8b7b003a013c029804b1c6e354403680650bf2016408e405d9dda009c02288971861009e024803707863cdc00f8026809301f4024801f00de02746b1404980fa00840ac80bb00ba1424283804900ea02fc0098344817f01d42848049017601446c140758a12012403e800500ea01740538d648177017405f85070a12012405d407580fa008402e80bf00ea03240278d248193013c03e800500ea0154488895711cd01d603a802300f9031e5db8013174503165c78013170902ee07c80131a5902360098d6e80fb017403e80bf0176023205ec043185d02ee05f80bb1346387a05dc0bb017e38d43b88324817701443b8806c813b142405d407d80ba02fc03e80751a4d01f60278d4f00eb1424024405d80fa027402a80d30182031c02e8da11b3a255c6b5405d80ba01d4102409d80ea356474a805d8a12017203ac02100ea04a40108053008a01b41748c3880eb0edc05285fb1de9016680583fb06d608040e883d901ce0e741aa812b0319012602e80bb009202fc0c58059019200b202cc01301920162024c049017e0272024c21d017e015411c80bd0e6206bc0028055047202fc109864d0dba01247398e71023239ba024c001009e010c024805119be31142258f4906de))) (q (q (ReplayFast.packedGroup 6 0x212008c00300160014003800d0476087483b8fd7086e2ed2007c00b000609b4003400d826e001a005c007003e000a003c00d000b000c0ac800b00060564010810d0012001408d8158800b000c0ac8021000a001c3b8815a800f000c010816a800b0564002800b000500160ac8771000a000c010801c800b000400480030ee200840b780210ee2030400183e5008a2cac0778c3e8007000c0028159000e0084008800f1a9e2de41f28001066204ec77d40118012001475380211de9003e002800f1dde0084750400f8012001400880131d16019400780a502820cd2009c001000a03b2008c00502b2008405282b8800b004400285508023001400880130a120902009c00500020e340028013001a087428480b71ea100160308011000a01ec006802b002a2e2421b834c802b0044002807b001a011c03140058022004c000831f01fe0034000801305be00cc18f862d1ae22e440d78005038a064410e8f42800b0024000800d00260014019863505be0c7c0088507172223040ec80690ea20da40b6852d0942050c03b85f5005e37a2009c18b0026002400b801519ca0044625850700863dac0178e4e802f0024008820e802b002416d8011801a008c2848049170a06bc7a88d65083e3cda006c011001a14242838eef023a0054032808703e20ae200ac02f00460cd2008c0090022003477a40118316004400a80cd002e00b441a8030802f013c05e81b707be353c10e81fc802b0a7402786fe80230054008800d0dfd004600b806d031600440ae401783160d9a008c17f00210036000805300da003400b80250a12009c00d8014804f09f46a987950ca609dc78b4025802e1424047401780a601b400b883500b9005e0008053001a01b441a8017003b01145ee4017906a062c283811d0022005413e87950066194a008c369100203540eb80c2801b01b400680570012142400e8f10801b00240b74001801a0004008400d800200940228026800300040148035001a005c01e8d6700a201841a78b87035e043c79c40178002005c0354035802e00d4751803d80a6000201ac0cb00030004014c0171d2214240798f0c8003005c0008ecd0046077a012cc35004a0004639402580a6311a00bc017004a036c0048021015e3c72012c0211de1005e0108ef100421dc40228c3480030094010802702b200a400b801f000209f40e380170a12141c0508fc7005f21cc3a880710f8d0006004801f005e06bc1d88507008a013c0148509006a31e46068bf718ca059401e80710002039a01ac509003e20d47cf81e1203a3e8a017c0451666142441a8b9a805300840ac804b04a5009e01280211d462e1c7ae8d67086e0222012c061004e0094786402780c2008409e8021009201840ac80450501009600180070ad500662028645200619d419584e5079a10a41d284b1090e1982009c00909f9002e029800a801300940098021011200240138ef080270094009813d004a00a400c85090c8500a600c80250026020a00cc0250112004c02b80e51d823c347d18049003210dc6c0402580520094037802f00a601b40e080ac805f00940378eec804b004c0128029003e1542012c013005e1b52009c061004a00d40c5801300b6012c0268307106a0da4386812c804b004c01a802500820572012c035061600240118025007e01d41a68053008a00ac21b8b34807f03a401a4025802600943a8403581be00d40488021007e0b3a01ac0ed006900fe0118066806b02e409f806c804b00d403c8025007e0a3a020c01f084900fe06f825e806b01e401280210006003c0684025804a00a401a82c102b10096014802500b202c201cc199022500a601480cf005200e40ff803f00160104032877105710106005800900b2009461780431c6900fe004813912ed00e6004802f004e00e2017c509005300bc01c803f0052026c0048507023a004c029806d004a03c2014c029005e00e402a804100eb01d428380c480eb004c37384370a0e0232031cbdf165a10dc6284055801200fc017803900aa004c011804f0a0e011460a8025076501560178039000a002401f8055009e014c73980251f5d0156017803f005200e413e850700aa2e8404980c680ab013c13e8009035e014c0fa8e71004a3eb201fc02f007200fc002805500c6016c03f8cff04fa407467e406399be016e009806280ab00bc01c8029007e012c02085070026012c002804d014e3d92020cb851aca10dc7a8403f807e037c0208064807f00bc01c806d01d20202014c02f007200a407480291dde01140248c32805300a40178039000a018403f803f02c2176411d8254807f00a40308009037e0bfa014c049001201841208025005100be010802f1dde003c0c98008805f0084004802780960114027805300ca002c02c8025180900260048027005e00fc024802102b20dbc3868835002e0154284824480ab008401f815906de1c3441a850902a6025c225403f8042056400b80a7038214240144027807e3bdc013803f001200bc02a85851df61e1402d837f020a0f1471a403f807e00bc0138009008a01d203cc46b00f101d61a38c3b017609f402d8c3e807f00243b88009007e01940ac8835052d01060258eee807f009c01c8009007e026c284804f038238e201fc03f0011009e0048095002330d40228ef0801300240ad80108013) (ReplayFast.packedGroup 3 0x8c7d6401580060024002800b000e004c008804f0dbe057c41a800106fe111c7da8ba31b0a39c44669015035e01cc20183630e61004e00280030022141c0228013002a0bd4649802f007100560058003000a001c006827d008a08ec80e800f03c206bc59c401380060014003800b002200340228b3118de06bc11d800e8023002c0038003001a09f402280610092038a006c0050a12000c003800d0022012c01b80991b0e000c0068011009e014c6cd802f1a7500460028003001a013c02985070a12005400980111d123f4c7ea802f1f7100560018005001a142402580531a1603640f88cfe8027000c006804500c2)) (q (ReplayFast.packedGroup 2 0x2c8c41a8b488003000c0058005000e0024008800d0a0e013c02280130476003c0d7801500022ecc5cf802f00bd00060058003000e003413e8013002a000480785c501650056002800300160024003800d04fa004c807864f0dee27f4329823b001e06bc0088053175227ec00c80008027000c0098053002a) (ReplayFast.packedGroup 1 0x142848003000e002c006804b008a014c0008009001e08ec67e8bd3106a3422004c003000a001c00080110096011402981af0076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25517 : (runProg 6 (evenMask 217) (s25517,get4 s25517 0) p25517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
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
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h67 h74 h85 h89 h115 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u119 := (R u116 (R u115 (R u113 Z2602 113) 115) 116)
  have u123 := (R u116 (R u115 (R u113 Z2603 113) 115) 116)
  have u99 := (R u116 (R u115 (R u113 Z2604 113) 115) 116)
  have u83 := (R u116 (R u115 (R u113 Z2605 113) 115) 116)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s25517 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z5070,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1219 32),(R Z6014 u119 119),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2188 u74 74),Z6931,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3412,Z7355,Z3412,Z3412⟩⟩,⟨⟨Z309,Z5200,Z309,Z309⟩,⟨Z1486,(R Z6288 u123 123),Z1486,Z1486⟩,⟨Z2343,(R Z7012 u119 119),Z2343,Z2343⟩,⟨Z3651,Z7465,Z3651,Z3651⟩⟩,⟨⟨Z568,Z5401,Z568,Z568⟩,⟨(R u96 Z1654 96),(R Z6574 u99 99),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2485 112),(R Z7137 u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3875,(R (R (R Z7579 u83 83) u89 89) u99 99),Z3875,Z3875⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5691,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1978,(R Z6817 u83 83),Z1978,Z1978⟩,⟨(R u116 Z3093 116),(R (R Z7248 u74 74) u99 99),(R u116 Z3093 116),(R u116 Z3093 116)⟩,⟨Z4887,(R Z7696 u89 89),Z4887,Z4887⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5108,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1317,Z6064,Z1317,Z1317⟩,⟨(R u48 Z2243 48),Z6949,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3460,(R Z7399 u85 85),Z3460,Z3460⟩⟩,⟨⟨Z366,Z5259,Z366,Z366⟩,⟨(R u32 Z1533 32),(R Z6353 u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2377 112),(R (R Z7049 u74 74) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3707,(R Z7502 u85 85),Z3707,Z3707⟩⟩,⟨⟨(R u5 Z638 5),Z5529,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z6712 u123 123),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u118 Z2774 118),(R (R Z7186 u74 74) u123 123),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z4741,(R (R Z7602 u83 83) u99 99),Z4741,Z4741⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5743,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R Z2028 u99 99) u119 119),(R Z6844 u119 119),(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨Z3158,(R Z7277 u74 74),Z3158,Z3158⟩,⟨Z4923,(R Z7738 u99 99),Z4923,Z4923⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z5143,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1380,Z6140,Z1380,Z1380⟩,⟨(R u112 Z2286 112),(R Z6970 u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3519,(R Z7420 u83 83),Z3519,Z3519⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5303,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1577 32),(R Z6440 u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2411 48),(R Z7083 u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3763,(R Z7522 u99 99),Z3763,Z3763⟩⟩,⟨⟨Z679,Z5568,Z679,Z679⟩,⟨Z1859,Z6734,Z1859,Z1859⟩,⟨Z2840,(R (R Z7204 u74 74) u89 89),Z2840,Z2840⟩,⟨Z4768,(R (R Z7640 u85 85) u89 89),Z4768,Z4768⟩⟩,⟨⟨(R u5 Z1056 5),Z5819,(R u5 Z1056 5),(R u5 Z1056 5)⟩,⟨(R u112 Z2076 112),Z6887,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3258 u119 119) u123 123),Z7313,(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩,⟨Z4981,(R (R Z7774 u99 99) u123 123),Z4981,Z4981⟩⟩⟩,⟨⟨⟨Z262,Z5172,Z262,Z262⟩,⟨(R u32 Z1431 32),(R Z6202 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2327,(R (R Z6990 u89 89) u123 123),Z2327,Z2327⟩,⟨Z3613,(R (R Z7440 u89 89) u119 119),Z3613,Z3613⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5359,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1636 32),(R Z6468 u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2465 48),(R (R Z7109 u85 85) u99 99),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3855,(R Z7548 u119 119),Z3855,Z3855⟩⟩,⟨⟨Z748,Z5655,Z748,Z748⟩,⟨(R Z1948 u54 54),(R Z6781 u85 85),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7226 u74 74) u83 83),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,⟨Z4828,(R Z7660 u85 85),Z4828,Z4828⟩⟩,⟨⟨Z1161,Z5872,Z1161,Z1161⟩,⟨Z2141,(R (R Z6906 u74 74) u89 89),Z2141,Z2141⟩,⟨Z3335,(R (R Z7334 u85 85) u99 99),Z3335,Z3335⟩,Z5045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5077,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1238 96),Z6030,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2205,(R Z6935 u89 89),Z2205,Z2205⟩,⟨Z3424,(R (R Z7366 u99 99) u119 119),Z3424,Z3424⟩⟩,⟨⟨(R u5 Z316 5),Z5204,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6301 u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2350 48),(R Z7018 u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3660,(R Z7488 u123 123),Z3660,Z3660⟩⟩,⟨⟨Z600,Z5407,Z600,Z600⟩,⟨(R u96 Z1658 96),Z6602,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z7150 u123 123),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3879,(R (R Z7585 u83 83) u89 89),Z3879,Z3879⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5703,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1989,(R Z6821 u85 85),Z1989,Z1989⟩,⟨Z3109,(R (R Z7257 u74 74) u99 99),Z3109,Z3109⟩,⟨Z4899,(R (R (R Z7703 u89 89) u99 99) u123 123),Z4899,Z4899⟩⟩⟩,⟨⟨⟨Z180,Z5116,Z180,Z180⟩,⟨Z1348,Z6076,Z1348,Z1348⟩,⟨(R u48 Z2253 48),(R Z6955 u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3465,Z7403,Z3465,Z3465⟩⟩,⟨⟨Z380,Z5265,Z380,Z380⟩,⟨(R u96 Z1547 96),(R Z6366 u99 99),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2389 112),(R Z7055 u83 83),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3713,(R (R Z7508 u85 85) u119 119),Z3713,Z3713⟩⟩,⟨⟨Z654,Z5538,Z654,Z654⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6716,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R (R Z7190 u74 74) u85 85),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,⟨Z4749,(R Z7609 u83 83),Z4749,Z4749⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5749,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2039 48),Z6856,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3182 u54 54),Z7293,(R Z3182 u54 54),(R Z3182 u54 54)⟩,⟨Z4932,(R Z7744 u119 119),Z4932,Z4932⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z5147,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R (R Z1409 u89 89) u123 123),Z6168,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨Z2301,(R Z6974 u85 85),Z2301,Z2301⟩,⟨Z3542,(R Z7424 u85 85),Z3542,Z3542⟩⟩,⟨⟨Z478,Z5308,Z478,Z478⟩,⟨(R u32 Z1581 32),(R (R Z6450 u85 85) u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2431 112),Z7087,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3821,(R Z7529 u123 123),Z3821,Z3821⟩⟩,⟨⟨Z694,Z5574,Z694,Z694⟩,⟨(R u5 Z1875 5),Z6740,(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨(R u118 (R u116 Z2879 116) 118),(R (R Z7211 u74 74) u119 119),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩,⟨Z4779,(R Z7644 u85 85),Z4779,Z4779⟩⟩,⟨⟨Z1133,Z5834,Z1133,Z1133⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6891,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7319,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,⟨Z4998,(R (R Z7796 u99 99) u123 123),Z4998,Z4998⟩⟩⟩,⟨⟨⟨Z287,Z5178,Z287,Z287⟩,⟨(R u96 Z1450 96),Z6238,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2331,Z6994,Z2331,Z2331⟩,⟨Z3617,(R Z7444 u99 99),Z3617,Z3617⟩⟩,⟨⟨Z542,Z5374,Z542,Z542⟩,⟨(R u32 Z1642 32),(R Z6492 u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2473 112),(R (R Z7116 u85 85) u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3861,(R (R Z7562 u119 119) u123 123),Z3861,Z3861⟩⟩,⟨⟨Z763,Z5661,Z763,Z763⟩,⟨(R u118 Z1956 118),Z6790,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z3005,(R (R Z7230 u74 74) u85 85),Z3005,Z3005⟩,⟨Z4848,(R Z7666 u85 85),Z4848,Z4848⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5966,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2156,(R (R Z6915 u74 74) u123 123),Z2156,Z2156⟩,⟨Z3351,(R Z7340 u85 85),Z3351,Z3351⟩,Z5057⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5082,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1255,Z6042,Z1255,Z1255⟩,⟨Z2219,Z6939,Z2219,Z2219⟩,⟨Z3430,(R Z7373 u119 119),Z3430,Z3430⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5224,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R Z1517 u85 85) u89 89),Z6310,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2360 48),(R (R Z7032 u119 119) u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3680,(R (R Z7492 u83 83) u99 99),Z3680,Z3680⟩⟩,⟨⟨Z618,Z5459,Z618,Z618⟩,⟨(R u50 Z1729 50),(R Z6640 u119 119),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u116 (R u115 Z2662 115) 116),(R (R Z7176 u74 74) u85 85),(R u116 (R u115 Z2662 115) 116),(R u116 (R u115 Z2662 115) 116)⟩,⟨Z3883,(R Z7590 u83 83),Z3883,Z3883⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5710,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1996,(R (R Z6827 u85 85) u123 123),Z1996,Z1996⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7264 u74 74) u99 99),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,⟨Z4909,(R Z7709 u89 89),Z4909,Z4909⟩⟩⟩,⟨⟨⟨Z185,Z5128,Z185,Z185⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6121 u85 85),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2260 48),(R (R Z6960 u83 83) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3500,(R Z7409 u123 123),Z3500,Z3500⟩⟩,⟨⟨Z386,Z5271,Z386,Z386⟩,⟨(R u96 Z1558 96),(R (R Z6402 u83 83) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2403 48),Z7060,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3741,(R Z7512 u89 89),Z3741,Z3741⟩⟩,⟨⟨(R Z666 u69 69),Z5543,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1822,Z6721,Z1822,Z1822⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z7194 u74 74),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,⟨Z4757,(R Z7617 u83 83),Z4757,Z4757⟩⟩,⟨⟨Z995,Z5770,Z995,Z995⟩,⟨(R u48 Z2048 48),(R Z6865 u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3207,Z7299,Z3207,Z3207⟩,⟨Z4942,(R Z7750 u119 119),Z4942,Z4942⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z5151,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u32 Z1414 32),(R Z6179 u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2311,(R (R Z6980 u85 85) u123 123),Z2311,Z2311⟩,⟨Z3559,(R (R Z7430 u85 85) u119 119),Z3559,Z3559⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5330,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1601 96),(R (R Z6457 u85 85) u99 99),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2435 112),(R Z7097 u83 83),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3827,(R (R Z7535 u99 99) u119 119),Z3827,Z3827⟩⟩,⟨⟨(R Z720 u74 74),Z5582,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1899,(R Z6756 u74 74),Z1899,Z1899⟩,⟨Z2959,(R (R (R Z7216 u74 74) u83 83) u89 89),Z2959,Z2959⟩,⟨Z4792,(R (R Z7650 u85 85) u123 123),Z4792,Z4792⟩⟩,⟨⟨(R u118 Z1139 118),Z5852,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2113,Z6898,Z2113,Z2113⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7323 u83 83) u99 99),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,⟨Z5014,(R Z7815 u123 123),Z5014,Z5014⟩⟩⟩,⟨⟨⟨Z293,Z5185,Z293,Z293⟩,⟨(R u96 Z1458 96),(R Z6246 u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2335,Z7000,Z2335,Z2335⟩,⟨Z3632,(R Z7451 u123 123),Z3632,Z3632⟩⟩,⟨⟨Z551,Z5380,Z551,Z551⟩,⟨(R u96 Z1646 96),(R (R Z6520 u89 89) u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2477 112),(R (R Z7124 u89 89) u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3866,(R (R (R Z7569 u83 83) u85 85) u99 99),Z3866,Z3866⟩⟩,⟨⟨Z771,Z5680,Z771,Z771⟩,⟨(R u118 Z1962 118),Z6798,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z7236 u74 74) u85 85) u123 123),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z4861,(R (R Z7685 u85 85) u123 123),Z4861,Z4861⟩⟩,⟨⟨(R (R Z1199 u83 83) u119 119),(R Z5981 u85 85),(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨Z2165,(R Z6919 u83 83),Z2165,Z2165⟩,⟨Z3363,(R (R Z7344 u89 89) u99 99),Z3363,Z3363⟩,Z5061⟩⟩⟩,⟨⟨⟨⟨Z160,Z5091,Z160,Z160⟩,⟨Z1307,(R Z6053 u85 85),Z1307,Z1307⟩,⟨(R Z2238 u123 123),Z6945,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3439,(R (R Z7393 u119 119) u123 123),Z3439,Z3439⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5242,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1522 32),Z6324,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2364 48),(R Z7039 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3701,(R Z7498 u83 83),Z3701,Z3701⟩⟩,⟨⟨Z628,Z5522,Z628,Z628⟩,⟨Z1753,(R (R Z6696 u119 119) u123 123),Z1753,Z1753⟩,⟨(R u116 Z2672 116),(R Z7180 u74 74),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z4733,(R Z7596 u83 83),Z4733,Z4733⟩⟩,⟨⟨Z926,Z5727,Z926,Z926⟩,⟨Z2018,(R (R Z6835 u89 89) u119 119),Z2018,Z2018⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7270 u74 74) u123 123),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,⟨Z4915,(R Z7731 u89 89),Z4915,Z4915⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5136,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1374,Z6130,Z1374,Z1374⟩,⟨(R u112 Z2275 112),(R Z6964 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3510,(R Z7413 u83 83),Z3510,Z3510⟩⟩,⟨⟨Z405,Z5285,Z405,Z405⟩,⟨Z1572,(R (R Z6414 u83 83) u99 99),Z1572,Z1572⟩,⟨(R u48 Z2407 48),(R Z7073 u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3759,(R (R Z7518 u89 89) u119 119),Z3759,Z3759⟩⟩,⟨⟨Z671,Z5560,Z671,Z671⟩,⟨(R Z1844 u52 52),(R Z6727 u119 119),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2807,(R (R Z7200 u74 74) u123 123),Z2807,Z2807⟩,⟨Z4762,(R (R (R Z7634 u85 85) u89 89) u99 99),Z4762,Z4762⟩⟩,⟨⟨(R u116 Z1028 116),Z5785,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u112 Z2064 112),(R Z6883 u123 123),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3234,(R Z7309 u89 89),Z3234,Z3234⟩,⟨Z4950,(R Z7768 u123 123),Z4950,Z4950⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z5160,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u32 Z1424 32),(R (R Z6187 u74 74) u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2315,(R Z6984 u89 89),Z2315,Z2315⟩,⟨Z3572,(R Z7434 u89 89),Z3572,Z3572⟩⟩,⟨⟨Z522,Z5342,Z522,Z522⟩,⟨(R u96 Z1607 96),(R Z6462 u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2458 48),(R Z7104 u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3831,(R Z7542 u119 119),Z3831,Z3831⟩⟩,⟨⟨Z735,Z5597,Z735,Z735⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z6767 u85 85),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2985,(R (R Z7220 u74 74) u83 83),Z2985,Z2985⟩,⟨Z4816,(R (R (R Z7656 u85 85) u99 99) u119 119),Z4816,Z4816⟩⟩,⟨⟨Z1148,Z5865,Z1148,Z1148⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6902 u74 74),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3320,(R (R Z7330 u83 83) u123 123),Z3320,Z3320⟩,Z5019⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5192,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1479,Z6262,Z1479,Z1479⟩,⟨Z2339,(R Z7006 u99 99),Z2339,Z2339⟩,⟨Z3644,(R (R Z7459 u99 99) u123 123),Z3644,Z3644⟩⟩,⟨⟨(R Z563 u67 67),Z5395,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1650 96),(R Z6534 u99 99),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2481 112),(R Z7133 u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3870,(R (R Z7575 u83 83) u85 85),Z3870,Z3870⟩⟩,⟨⟨Z777,Z5685,Z777,Z777⟩,⟨(R u118 Z1969 118),(R (R Z6806 u83 83) u85 85),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z3052,(R (R Z7240 u74 74) u89 89),Z3052,Z3052⟩,⟨Z4866,(R Z7690 u89 89),Z4866,Z4866⟩⟩,⟨⟨(R u32 Z1209 32),(R Z5994 u99 99),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2176,Z6924,Z2176,Z2176⟩,⟨Z3394,(R (R Z7351 u89 89) u123 123),Z3394,Z3394⟩,Z5066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z5071,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R u32 Z1221 32),Z6020,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2189,Z6932,Z2189,Z2189⟩,⟨Z3413,Z7359,Z3413,Z3413⟩⟩,⟨⟨Z310,Z5201,Z310,Z310⟩,⟨Z1490,Z6294,Z1490,Z1490⟩,⟨Z2344,Z7013,Z2344,Z2344⟩,⟨Z3652,(R Z7466 u123 123),Z3652,Z3652⟩⟩,⟨⟨Z588,Z5402,Z588,Z588⟩,⟨(R u96 Z1655 96),(R (R Z6588 u99 99) u119 119),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2487 112),(R Z7144 u99 99),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3876,(R (R Z7580 u83 83) u89 89),Z3876,Z3876⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5692,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1983,(R (R Z6818 u85 85) u89 89),Z1983,Z1983⟩,⟨(R Z3101 u123 123),(R Z7249 u74 74),(R Z3101 u123 123),(R Z3101 u123 123)⟩,⟨Z4888,(R (R Z7697 u89 89) u99 99),Z4888,Z4888⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5109,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1327,(R Z6066 u99 99),Z1327,Z1327⟩,⟨(R u48 Z2247 48),(R Z6950 u99 99),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3462,(R Z7400 u89 89),Z3462,Z3462⟩⟩,⟨⟨Z377,Z5261,Z377,Z377⟩,⟨(R u32 Z1534 32),(R Z6354 u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2378 112),(R (R Z7051 u74 74) u123 123),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3708,(R (R Z7503 u85 85) u99 99),Z3708,Z3708⟩⟩,⟨⟨Z645,Z5531,Z645,Z645⟩,⟨(R (R Z1763 u97 97) u114 114),Z6713,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u118 Z2775 118),(R Z7187 u74 74),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z4743,(R (R (R Z7603 u83 83) u99 99) u123 123),Z4743,Z4743⟩⟩,⟨⟨Z941,Z5744,Z941,Z941⟩,⟨Z2030,(R Z6846 u123 123),Z2030,Z2030⟩,⟨(R Z3179 u54 54),(R (R (R Z7288 u74 74) u119 119) u123 123),(R Z3179 u54 54),(R Z3179 u54 54)⟩,⟨Z4926,(R (R Z7739 u99 99) u123 123),Z4926,Z4926⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z5144,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1385,Z6144,Z1385,Z1385⟩,⟨(R u112 Z2287 112),(R (R Z6971 u85 85) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3521,(R (R Z7421 u83 83) u123 123),Z3521,Z3521⟩⟩,⟨⟨Z471,Z5304,Z471,Z471⟩,⟨(R u32 Z1578 32),(R (R Z6444 u83 83) u123 123),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2428 112),(R Z7084 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3764,Z7523,Z3764,Z3764⟩⟩,⟨⟨Z680,Z5570,Z680,Z680⟩,⟨(R u116 Z1860 116),(R Z6735 u83 83),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2865 u52 52),(R Z7205 u74 74),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z4773,(R (R (R Z7641 u85 85) u89 89) u123 123),Z4773,Z4773⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5830,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2083,(R Z6888 u83 83),Z2083,Z2083⟩,⟨(R Z3260 u123 123),(R Z7316 u119 119),(R Z3260 u123 123),(R Z3260 u123 123)⟩,⟨Z4992,(R (R (R Z7792 u99 99) u119 119) u123 123),Z4992,Z4992⟩⟩⟩,⟨⟨⟨Z263,Z5173,Z263,Z263⟩,⟨(R u32 Z1432 32),(R Z6206 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2328,(R Z6991 u89 89),Z2328,Z2328⟩,⟨Z3614,(R Z7441 u89 89),Z3614,Z3614⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5361,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1638 32),(R (R Z6480 u85 85) u119 119),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2469 48),(R Z7110 u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3856,(R Z7550 u123 123),Z3856,Z3856⟩⟩,⟨⟨Z749,Z5657,Z749,Z749⟩,⟨Z1951,Z6783,Z1951,Z1951⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R (R Z7227 u74 74) u85 85) u89 89),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,⟨Z4839,(R (R Z7663 u85 85) u119 119),Z4839,Z4839⟩⟩,⟨⟨Z1164,Z5954,Z1164,Z1164⟩,⟨Z2144,(R (R Z6908 u74 74) u99 99),Z2144,Z2144⟩,⟨Z3337,(R Z7335 u85 85),Z3337,Z3337⟩,Z5052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5078,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1241 96),(R Z6034 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2208,Z6936,Z2208,Z2208⟩,⟨Z3425,(R Z7367 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z320,Z5206,Z320,Z320⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6302 u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2351 48),Z7019,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3663,(R (R Z7489 u83 83) u85 85),Z3663,Z3663⟩⟩,⟨⟨(R Z614 u74 74),Z5413,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1712,(R Z6616 u119 119),Z1712,Z1712⟩,⟨(R (R (R u50 Z2548 50) u52 52) u54 54),Z7151,(R (R (R u50 Z2548 50) u52 52) u54 54),(R (R (R u50 Z2548 50) u52 52) u54 54)⟩,⟨Z3880,(R (R Z7587 u83 83) u89 89),Z3880,Z3880⟩⟩,⟨⟨Z883,Z5704,Z883,Z883⟩,⟨Z1990,(R Z6822 u85 85),Z1990,Z1990⟩,⟨Z3115,(R (R (R Z7261 u74 74) u99 99) u119 119),Z3115,Z3115⟩,⟨Z4900,(R (R Z7704 u89 89) u99 99),Z4900,Z4900⟩⟩⟩,⟨⟨⟨Z181,Z5122,Z181,Z181⟩,⟨Z1351,(R Z6094 u123 123),Z1351,Z1351⟩,⟨(R u48 Z2254 48),(R Z6957 u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3467,Z7404,Z3467,Z3467⟩⟩,⟨⟨Z382,Z5266,Z382,Z382⟩,⟨(R u96 Z1548 96),Z6370,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2390 112),(R Z7056 u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3715,(R Z7509 u85 85),Z3715,Z3715⟩⟩,⟨⟨Z657,Z5539,Z657,Z657⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6718 u83 83),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R (R Z7191 u74 74) u89 89),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,⟨Z4751,(R (R Z7610 u83 83) u123 123),Z4751,Z4751⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5752,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2044 48),Z6860,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3184 u54 54),(R Z7294 u83 83),(R Z3184 u54 54),(R Z3184 u54 54)⟩,⟨Z4935,Z7745,Z4935,Z4935⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z5148,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),(R Z6172 u74 74),(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123)⟩,⟨Z2305,(R Z6975 u85 85),Z2305,Z2305⟩,⟨Z3553,(R (R Z7425 u85 85) u99 99),Z3553,Z3553⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5309,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1582 32),(R (R Z6452 u85 85) u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2432 112),Z7088,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3822,Z7530,Z3822,Z3822⟩⟩,⟨⟨Z695,Z5575,Z695,Z695⟩,⟨(R u5 Z1880 5),(R Z6748 u74 74),(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨Z2946,(R (R Z7213 u74 74) u123 123),Z2946,Z2946⟩,⟨Z4785,(R Z7645 u85 85),Z4785,Z4785⟩⟩,⟨⟨(R u118 Z1134 118),Z5837,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6892 u99 99),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7320 u83 83) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,⟨Z5000,Z7800,Z5000,Z5000⟩⟩⟩,⟨⟨⟨Z288,Z5179,Z288,Z288⟩,⟨(R u96 Z1451 96),Z6240,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2332,(R Z6997 u119 119),Z2332,Z2332⟩,⟨Z3618,Z7445,Z3618,Z3618⟩⟩,⟨⟨Z545,Z5375,Z545,Z545⟩,⟨(R u96 Z1643 96),(R Z6494 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2474 112),(R Z7117 u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3862,(R Z7563 u119 119),Z3862,Z3862⟩⟩,⟨⟨Z764,Z5662,Z764,Z764⟩,⟨Z1957,(R Z6793 u83 83),Z1957,Z1957⟩,⟨Z3006,(R (R Z7231 u74 74) u85 85),Z3006,Z3006⟩,⟨Z4854,(R Z7670 u85 85),Z4854,Z4854⟩⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z5970,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z2159,(R Z6916 u74 74),Z2159,Z2159⟩,⟨Z3352,(R (R Z7341 u85 85) u123 123),Z3352,Z3352⟩,Z5058⟩⟩⟩,⟨⟨⟨⟨Z141,Z5083,Z141,Z141⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6046,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2228,(R Z6942 u119 119),Z2228,Z2228⟩,⟨Z3433,Z7374,Z3433,Z3433⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5225,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6314 u99 99),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2361 48),(R Z7034 u123 123),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3688,(R Z7493 u83 83),Z3688,Z3688⟩⟩,⟨⟨(R u5 Z620 5),Z5505,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6646 u123 123),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u116 (R u115 Z2663 115) 116),(R (R Z7177 u74 74) u89 89),(R u116 (R u115 Z2663 115) 116),(R u116 (R u115 Z2663 115) 116)⟩,⟨Z3884,(R (R Z7593 u83 83) u119 119),Z3884,Z3884⟩⟩,⟨⟨Z920,Z5712,Z920,Z920⟩,⟨Z2001,(R Z6828 u85 85),Z2001,Z2001⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7265 u74 74),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,⟨Z4910,(R (R Z7710 u89 89) u123 123),Z4910,Z4910⟩⟩⟩,⟨⟨⟨Z186,Z5131,Z186,Z186⟩,⟨(R Z1359 u74 74),(R Z6122 u85 85),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2261 48),(R Z6961 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3503,Z7410,Z3503,Z3503⟩⟩,⟨⟨Z401,Z5273,Z401,Z401⟩,⟨(R u96 Z1559 96),(R (R Z6404 u83 83) u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2404 48),Z7068,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3742,(R (R Z7513 u89 89) u99 99),Z3742,Z3742⟩⟩,⟨⟨(R Z668 u69 69),Z5547,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1825,(R Z6722 u99 99),Z1825,Z1825⟩,⟨Z2795,(R Z7195 u74 74),Z2795,Z2795⟩,⟨Z4758,(R Z7631 u83 83),Z4758,Z4758⟩⟩,⟨⟨Z997,Z5772,Z997,Z997⟩,⟨(R u48 Z2050 48),Z6866,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3211,(R Z7305 u123 123),Z3211,Z3211⟩,⟨Z4945,Z7751,Z4945,Z4945⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z5153,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨(R u32 Z1418 32),(R Z6180 u74 74),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2312,(R Z6981 u85 85),Z2312,Z2312⟩,⟨Z3560,(R Z7431 u85 85),Z3560,Z3560⟩⟩,⟨⟨Z512,Z5333,Z512,Z512⟩,⟨(R u96 Z1602 96),(R (R Z6458 u85 85) u99 99),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2437 112),(R (R Z7098 u83 83) u99 99),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3828,(R (R Z7537 u99 99) u123 123),Z3828,Z3828⟩⟩,⟨⟨Z721,Z5583,Z721,Z721⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6763 u74 74),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2962,(R (R Z7217 u74 74) u83 83),Z2962,Z2962⟩,⟨Z4793,(R Z7651 u85 85),Z4793,Z4793⟩⟩,⟨⟨(R u118 Z1140 118),Z5858,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2116,(R Z6899 u123 123),Z2116,Z2116⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7324 u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,⟨Z5015,(R Z7817 u123 123),Z5015,Z5015⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5186,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1466,(R Z6248 u85 85),Z1466,Z1466⟩,⟨Z2336,(R Z7001 u99 99),Z2336,Z2336⟩,⟨Z3633,Z7452,Z3633,Z3633⟩⟩,⟨⟨(R Z559 u67 67),Z5390,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1647 96),(R Z6524 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2478 112),(R Z7128 u99 99),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3867,(R (R Z7570 u83 83) u85 85),Z3867,Z3867⟩⟩,⟨⟨Z773,Z5681,Z773,Z773⟩,⟨Z1963,(R Z6802 u119 119),Z1963,Z1963⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7237 u74 74) u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z4862,(R (R Z7687 u85 85) u123 123),Z4862,Z4862⟩⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R Z5982 u85 85),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z2167,(R Z6920 u85 85),Z2167,Z2167⟩,⟨Z3375,(R Z7345 u89 89),Z3375,Z3375⟩,Z5062⟩⟩⟩,⟨⟨⟨⟨Z161,Z5097,Z161,Z161⟩,⟨Z1313,(R Z6054 u85 85),Z1313,Z1313⟩,⟨(R (R Z2239 u99 99) u123 123),(R Z6946 u83 83),(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨Z3451,(R Z7395 u123 123),Z3451,Z3451⟩⟩,⟨⟨Z353,Z5247,Z353,Z353⟩,⟨(R u32 Z1523 32),(R Z6336 u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2373,(R (R Z7040 u74 74) u83 83),Z2373,Z2373⟩,⟨Z3703,(R (R Z7499 u83 83) u123 123),Z3703,Z3703⟩⟩,⟨⟨(R u5 Z632 5),Z5524,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨Z1756,(R Z6700 u119 119),Z1756,Z1756⟩,⟨(R u116 Z2673 116),(R Z7181 u74 74),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z4734,(R (R Z7597 u83 83) u99 99),Z4734,Z4734⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5730,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z6839 u99 99),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7271 u74 74),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,⟨Z4916,(R Z7733 u99 99),Z4916,Z4916⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5137,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1375,Z6132,Z1375,Z1375⟩,⟨(R u112 Z2279 112),(R (R Z6967 u83 83) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3512,(R (R Z7414 u83 83) u99 99),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z443 65),Z5291,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1574 32),(R (R Z6416 u83 83) u99 99),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2408 48),Z7074,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3760,(R Z7519 u89 89),Z3760,Z3760⟩⟩,⟨⟨Z676,Z5563,Z676,Z676⟩,⟨(R u116 Z1856 116),Z6728,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7201 u74 74),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z4763,(R (R Z7635 u85 85) u89 89),Z4763,Z4763⟩⟩,⟨⟨(R u116 Z1030 116),Z5788,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u112 Z2067 112),(R Z6884 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3235,Z7310,Z3235,Z3235⟩,⟨Z4971,(R Z7769 u99 99),Z4971,Z4971⟩⟩⟩,⟨⟨⟨(R u5 Z251 5),Z5165,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨(R u32 Z1425 32),(R Z6194 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2319,(R Z6985 u89 89),Z2319,Z2319⟩,⟨Z3575,(R (R Z7435 u89 89) u99 99),Z3575,Z3575⟩⟩,⟨⟨Z531,Z5353,Z531,Z531⟩,⟨(R u96 Z1608 96),(R Z6464 u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2460 48),(R (R Z7105 u83 83) u123 123),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3832,Z7543,Z3832,Z3832⟩⟩,⟨⟨Z737,Z5603,Z737,Z737⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6769,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2988,(R (R (R Z7223 u74 74) u83 83) u119 119),Z2988,Z2988⟩,⟨Z4819,(R (R Z7657 u85 85) u99 99),Z4819,Z4819⟩⟩,⟨⟨Z1149,Z5868,Z1149,Z1149⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6903 u74 74),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3328,(R Z7331 u83 83),Z3328,Z3328⟩,Z5030⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5194,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1483,(R Z6280 u119 119),Z1483,Z1483⟩,⟨Z2340,(R (R Z7007 u99 99) u123 123),Z2340,Z2340⟩,⟨Z3645,(R Z7460 u99 99),Z3645,Z3645⟩⟩,⟨⟨(R Z564 u67 67),Z5396,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1651 96),Z6538,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2482 112),Z7134,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3872,(R (R (R Z7576 u83 83) u85 85) u123 123),Z3872,Z3872⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5686,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u118 Z1970 118),(R (R Z6807 u83 83) u89 89),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z3075,(R (R (R Z7244 u74 74) u89 89) u119 119),Z3075,Z3075⟩,⟨Z4876,(R (R Z7693 u89 89) u119 119),Z4876,Z4876⟩⟩,⟨⟨(R u32 Z1210 32),Z5997,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2179,Z6925,Z2179,Z2179⟩,⟨Z3395,(R Z7352 u89 89),Z3395,Z3395⟩,Z5067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z5072,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1229 96),(R Z6022 u123 123),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2203,(R Z6933 u83 83),Z2203,Z2203⟩,⟨Z3418,(R Z7360 u123 123),Z3418,Z3418⟩⟩,⟨⟨(R u5 Z314 5),Z5202,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨Z1502,(R Z6298 u83 83),Z1502,Z1502⟩,⟨Z2345,(R Z7014 u123 123),Z2345,Z2345⟩,⟨Z3656,(R Z7472 u123 123),Z3656,Z3656⟩⟩,⟨⟨Z590,Z5404,Z590,Z590⟩,⟨(R u96 Z1656 96),(R (R Z6596 u99 99) u123 123),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u50 (R u49 Z2530 49) 50),Z7145,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3877,(R (R Z7581 u83 83) u89 89),Z3877,Z3877⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5697,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1984,(R Z6819 u85 85),Z1984,Z1984⟩,⟨Z3105,(R (R Z7255 u74 74) u123 123),Z3105,Z3105⟩,⟨Z4889,(R (R (R Z7701 u89 89) u99 99) u119 119),Z4889,Z4889⟩⟩⟩,⟨⟨⟨Z178,Z5111,Z178,Z178⟩,⟨Z1330,Z6070,Z1330,Z1330⟩,⟨(R u48 Z2248 48),Z6951,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3463,Z7401,Z3463,Z3463⟩⟩,⟨⟨Z378,Z5263,Z378,Z378⟩,⟨(R u32 Z1535 32),(R Z6355 u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2385 112),(R Z7052 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3710,(R Z7504 u85 85),Z3710,Z3710⟩⟩,⟨⟨Z650,Z5534,Z650,Z650⟩,⟨Z1770,(R Z6714 u74 74),Z1770,Z1770⟩,⟨(R u118 Z2776 118),(R Z7188 u74 74),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z4744,(R (R Z7604 u83 83) u99 99),Z4744,Z4744⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5745,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u48 Z2035 48),(R Z6848 u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3180 u54 54),(R (R Z7289 u74 74) u119 119),(R Z3180 u54 54),(R Z3180 u54 54)⟩,⟨Z4927,(R Z7740 u99 99),Z4927,Z4927⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z5145,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z6156 u119 119),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2292,(R Z6972 u85 85),Z2292,Z2292⟩,⟨Z3525,(R Z7422 u83 83),Z3525,Z3525⟩⟩,⟨⟨Z472,Z5305,Z472,Z472⟩,⟨(R u32 Z1579 32),(R Z6448 u83 83),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2429 112),Z7085,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3778,Z7524,Z3778,Z3778⟩⟩,⟨⟨Z681,Z5571,Z681,Z681⟩,⟨(R Z1866 u99 99),(R Z6736 u85 85),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R (R Z2866 u52 52) u54 54),(R (R Z7206 u74 74) u99 99),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,⟨Z4774,(R (R Z7642 u85 85) u89 89),Z4774,Z4774⟩⟩,⟨⟨Z1095,Z5831,Z1095,Z1095⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6889 u85 85),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R (R Z3262 u119 119) u123 123),Z7317,(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩,⟨Z4994,(R (R Z7794 u99 99) u123 123),Z4994,Z4994⟩⟩⟩,⟨⟨⟨(R Z273 u2 2),Z5174,(R Z273 u2 2),(R Z273 u2 2)⟩,⟨(R u96 Z1440 96),(R Z6224 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2329,(R Z6992 u99 99),Z2329,Z2329⟩,⟨Z3615,(R (R Z7442 u89 89) u123 123),Z3615,Z3615⟩⟩,⟨⟨Z539,Z5362,Z539,Z539⟩,⟨(R u32 Z1639 32),(R (R Z6485 u85 85) u123 123),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2471 48),(R Z7111 u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3859,Z7551,Z3859,Z3859⟩⟩,⟨⟨Z761,Z5658,Z761,Z761⟩,⟨(R u118 Z1953 118),Z6785,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7228 u74 74) u85 85),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,⟨Z4842,(R Z7664 u85 85),Z4842,Z4842⟩⟩,⟨⟨Z1167,Z5956,Z1167,Z1167⟩,⟨Z2145,(R Z6909 u74 74),Z2145,Z2145⟩,⟨Z3339,(R Z7336 u85 85),Z3339,Z3339⟩,Z5053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5080,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1247 96),Z6038,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2209,(R Z6937 u99 99),Z2209,Z2209⟩,⟨Z3427,(R (R Z7368 u99 99) u123 123),Z3427,Z3427⟩⟩,⟨⟨Z335,Z5211,Z335,Z335⟩,⟨(R Z1515 u89 89),(R Z6304 u85 85),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2352 48),(R Z7020 u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3665,(R (R Z7490 u83 83) u89 89),Z3665,Z3665⟩⟩,⟨⟨Z616,Z5414,Z616,Z616⟩,⟨(R u50 Z1724 50),(R Z6624 u123 123),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u116 (R u115 Z2659 115) 116),(R Z7174 u74 74),(R u116 (R u115 Z2659 115) 116),(R u116 (R u115 Z2659 115) 116)⟩,⟨Z3881,(R (R Z7588 u83 83) u99 99),Z3881,Z3881⟩⟩,⟨⟨Z894,Z5706,Z894,Z894⟩,⟨Z1993,(R (R Z6825 u85 85) u119 119),Z1993,Z1993⟩,⟨Z3121,(R (R Z7262 u74 74) u99 99),Z3121,Z3121⟩,⟨Z4903,(R Z7705 u89 89),Z4903,Z4903⟩⟩⟩,⟨⟨⟨Z182,Z5126,Z182,Z182⟩,⟨(R (R Z1354 u74 74) u89 89),Z6098,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2255 48),Z6958,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3495,(R Z7407 u119 119),Z3495,Z3495⟩⟩,⟨⟨Z383,Z5267,Z383,Z383⟩,⟨(R u96 Z1556 96),Z6374,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2401,Z7058,Z2401,Z2401⟩,⟨Z3716,(R (R Z7510 u85 85) u123 123),Z3716,Z3716⟩⟩,⟨⟨Z660,Z5540,Z660,Z660⟩,⟨Z1818,(R Z6719 u85 85),Z1818,Z1818⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z7192 u74 74),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,⟨Z4752,(R (R Z7614 u83 83) u119 119),Z4752,Z4752⟩⟩,⟨⟨Z989,Z5764,Z989,Z989⟩,⟨(R u48 Z2045 48),(R Z6861 u123 123),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 Z3189 118),(R Z7295 u85 85),(R u118 Z3189 118),(R u118 Z3189 118)⟩,⟨Z4938,(R Z7746 u123 123),Z4938,Z4938⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z5149,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R (R Z1411 u83 83) u123 123),(R Z6176 u74 74),(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨Z2306,(R (R Z6978 u85 85) u119 119),Z2306,Z2306⟩,⟨Z3555,(R Z7426 u85 85),Z3555,Z3555⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5312,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1599 96),(R Z6453 u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2433 112),Z7092,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3823,(R Z7531 u99 99),Z3823,Z3823⟩⟩,⟨⟨Z697,Z5576,Z697,Z697⟩,⟨(R u5 Z1886 5),(R Z6750 u74 74),(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨(R u50 Z2957 50),(R Z7214 u74 74),(R u50 Z2957 50),(R u50 Z2957 50)⟩,⟨Z4789,(R (R Z7648 u85 85) u119 119),Z4789,Z4789⟩⟩,⟨⟨(R u118 Z1137 118),Z5848,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6893,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7321 u83 83) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,⟨Z5001,(R Z7801 u123 123),Z5001,Z5001⟩⟩⟩,⟨⟨⟨Z289,Z5183,Z289,Z289⟩,⟨(R u96 Z1452 96),(R Z6244 u83 83),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2333,Z6998,Z2333,Z2333⟩,⟨Z3619,Z7446,Z3619,Z3619⟩⟩,⟨⟨Z548,Z5376,Z548,Z548⟩,⟨(R u96 Z1644 96),(R Z6502 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2475 112),(R Z7118 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3863,(R (R (R Z7567 u83 83) u85 85) u89 89),Z3863,Z3863⟩⟩,⟨⟨Z765,Z5666,Z765,Z765⟩,⟨(R u118 Z1958 118),(R Z6794 u85 85),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z3009,(R (R (R Z7234 u74 74) u85 85) u119 119),Z3009,Z3009⟩,⟨Z4859,(R (R Z7671 u85 85) u123 123),Z4859,Z4859⟩⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z5974,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z2162,Z6917,Z2162,Z2162⟩,⟨Z3357,(R Z7342 u85 85),Z3357,Z3357⟩,Z5059⟩⟩⟩,⟨⟨⟨⟨Z158,Z5086,Z158,Z158⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6048,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2236 u99 99) u123 123),Z6943,(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨Z3434,(R Z7375 u123 123),Z3434,Z3434⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5228,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1520 32),(R Z6316 u99 99),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2362 48),Z7035,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3697,(R Z7494 u83 83),Z3697,Z3697⟩⟩,⟨⟨Z621,Z5508,Z621,Z621⟩,⟨Z1749,(R Z6690 u119 119),Z1749,Z1749⟩,⟨(R u116 (R u115 Z2664 115) 116),(R Z7178 u74 74),(R u116 (R u115 Z2664 115) 116),(R u116 (R u115 Z2664 115) 116)⟩,⟨Z3885,(R Z7594 u83 83),Z3885,Z3885⟩⟩,⟨⟨Z921,Z5716,Z921,Z921⟩,⟨Z2002,(R Z6829 u89 89),Z2002,Z2002⟩,⟨Z3141,(R (R Z7268 u74 74) u119 119),Z3141,Z3141⟩,⟨Z4911,(R (R Z7727 u89 89) u119 119),Z4911,Z4911⟩⟩⟩,⟨⟨⟨Z187,Z5132,Z187,Z187⟩,⟨Z1360,(R Z6124 u85 85),Z1360,Z1360⟩,⟨(R u112 Z2269 112),(R (R Z6962 u83 83) u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3505,(R (R Z7411 u83 83) u85 85),Z3505,Z3505⟩⟩,⟨⟨Z403,Z5275,Z403,Z403⟩,⟨(R u96 Z1560 96),(R (R Z6408 u83 83) u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2405 48),(R Z7069 u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3756,(R Z7514 u89 89),Z3756,Z3756⟩⟩,⟨⟨(R Z669 u69 69),Z5549,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1827,Z6723,Z1827,Z1827⟩,⟨Z2796,(R (R Z7198 u74 74) u119 119),Z2796,Z2796⟩,⟨Z4760,(R (R Z7632 u83 83) u123 123),Z4760,Z4760⟩⟩,⟨⟨(R Z1014 u52 52),Z5775,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u112 Z2058 112),(R Z6880 u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3222,(R Z7307 u83 83),Z3222,Z3222⟩,⟨Z4946,(R Z7752 u123 123),Z4946,Z4946⟩⟩⟩,⟨⟨⟨(R u5 Z218 5),Z5155,(R u5 Z218 5),(R u5 Z218 5)⟩,⟨(R u32 Z1419 32),(R (R Z6185 u74 74) u85 85),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2313,(R Z6982 u89 89),Z2313,Z2313⟩,⟨Z3561,(R (R Z7432 u85 85) u123 123),Z3561,Z3561⟩⟩,⟨⟨Z518,Z5338,Z518,Z518⟩,⟨(R u96 Z1604 96),(R (R Z6460 u85 85) u99 99),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2456 48),(R Z7099 u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3829,(R Z7538 u99 99),Z3829,Z3829⟩⟩,⟨⟨(R Z723 u74 74),Z5585,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6764,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u50 Z2966 50),(R (R (R Z7218 u74 74) u83 83) u99 99),(R u50 Z2966 50),(R u50 Z2966 50)⟩,⟨Z4795,(R (R Z7652 u85 85) u99 99),Z4795,Z4795⟩⟩,⟨⟨(R u118 Z1141 118),Z5859,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2122,Z6900,Z2122,Z2122⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7325 u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,⟨Z5016,(R Z7852 u123 123),Z5016,Z5016⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5188,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1473,(R Z6252 u89 89),Z1473,Z1473⟩,⟨Z2337,(R Z7002 u99 99),Z2337,Z2337⟩,⟨Z3639,(R Z7453 u99 99),Z3639,Z3639⟩⟩,⟨⟨(R Z560 u67 67),Z5391,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1648 96),(R (R Z6528 u89 89) u123 123),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2479 112),Z7129,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3868,(R (R Z7571 u83 83) u85 85),Z3868,Z3868⟩⟩,⟨⟨Z774,Z5683,Z774,Z774⟩,⟨(R u118 Z1966 118),(R Z6804 u123 123),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7238 u74 74) u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z4863,(R (R Z7688 u89 89) u99 99),Z4863,Z4863⟩⟩,⟨⟨Z1201,Z5990,Z1201,Z1201⟩,⟨Z2168,Z6922,Z2168,Z2168⟩,⟨Z3392,(R (R Z7349 u89 89) u119 119),Z3392,Z3392⟩,Z5064⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5100,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1315,(R Z6058 u89 89),Z1315,Z1315⟩,⟨(R (R Z2240 u99 99) u123 123),(R Z6947 u85 85),(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨Z3452,(R Z7397 u123 123),Z3452,Z3452⟩⟩,⟨⟨Z356,Z5248,Z356,Z356⟩,⟨(R u32 Z1531 32),(R Z6344 u123 123),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2375 112),(R (R Z7041 u74 74) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3704,(R Z7500 u83 83),Z3704,Z3704⟩⟩,⟨⟨(R u5 Z633 5),Z5525,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6702 u123 123),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u116 Z2674 116),(R (R Z7184 u74 74) u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z4737,(R (R Z7598 u83 83) u99 99),Z4737,Z4737⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5731,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R Z2025 u99 99),Z6840,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7274 u74 74) u119 119),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,⟨Z4917,(R Z7734 u99 99),Z4917,Z4917⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5139,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1376,(R Z6136 u99 99),Z1376,Z1376⟩,⟨(R u112 Z2280 112),(R Z6968 u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3514,(R Z7415 u83 83),Z3514,Z3514⟩⟩,⟨⟨(R u65 Z447 65),Z5292,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1575 32),(R Z6420 u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2409 48),(R Z7078 u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3761,(R (R Z7520 u89 89) u123 123),Z3761,Z3761⟩⟩,⟨⟨Z677,Z5564,Z677,Z677⟩,⟨Z1857,(R Z6729 u123 123),Z1857,Z1857⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7202 u74 74) u83 83),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z4764,(R (R Z7636 u85 85) u89 89),Z4764,Z4764⟩⟩,⟨⟨(R u116 Z1031 116),Z5816,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u112 Z2071 112),Z6885,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3236,(R Z7311 u99 99),Z3236,Z3236⟩,⟨Z4975,(R (R Z7772 u99 99) u119 119),Z4975,Z4975⟩⟩⟩,⟨⟨⟨(R u5 Z256 5),Z5166,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨(R u32 Z1426 32),(R Z6195 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2320,(R (R Z6988 u89 89) u119 119),Z2320,Z2320⟩,⟨Z3579,(R Z7436 u89 89),Z3579,Z3579⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5356,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1629 32),(R Z6465 u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2462 48),(R (R Z7107 u85 85) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3852,(R Z7544 u123 123),Z3852,Z3852⟩⟩,⟨⟨Z739,Z5649,Z739,Z739⟩,⟨Z1924,Z6779,Z1924,Z1924⟩,⟨Z2991,(R (R Z7224 u74 74) u83 83),Z2991,Z2991⟩,⟨Z4822,(R (R (R Z7658 u85 85) u99 99) u123 123),Z4822,Z4822⟩⟩,⟨⟨Z1155,Z5870,Z1155,Z1155⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z6904 u74 74) u83 83),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3331,(R (R Z7332 u85 85) u89 89),Z3331,Z3331⟩,Z5032⟩⟩,⟨⟨⟨Z300,Z5196,Z300,Z300⟩,⟨Z1484,Z6284,Z1484,Z1484⟩,⟨Z2341,(R Z7008 u99 99),Z2341,Z2341⟩,⟨Z3647,Z7461,Z3647,Z3647⟩⟩,⟨⟨Z565,Z5397,Z565,Z565⟩,⟨(R u96 Z1652 96),Z6542,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2483 112),(R Z7135 u123 123),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3873,(R (R Z7577 u83 83) u85 85),Z3873,Z3873⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5687,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1972,(R Z6810 u83 83),Z1972,Z1972⟩,⟨(R Z3078 u52 52),(R (R (R Z7246 u74 74) u89 89) u123 123),(R Z3078 u52 52),(R Z3078 u52 52)⟩,⟨Z4881,(R Z7694 u89 89),Z4881,Z4881⟩⟩,⟨⟨(R u32 Z1215 32),Z6002,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2184 u74 74),Z6929,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3397,(R Z7353 u99 99),Z3397,Z3397⟩,Z5068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z64 65),Z5076,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1235 96),Z6026,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2204,(R Z6934 u85 85),Z2204,Z2204⟩,⟨Z3422,(R Z7362 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u5 Z315 5),Z5203,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨Z1508,(R Z6300 u83 83),Z1508,Z1508⟩,⟨(R u48 Z2349 48),Z7015,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3658,(R (R Z7484 u119 119) u123 123),Z3658,Z3658⟩⟩,⟨⟨Z591,Z5406,Z591,Z591⟩,⟨(R u96 Z1657 96),(R Z6600 u99 99),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7149,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3878,(R (R (R Z7584 u83 83) u89 89) u119 119),Z3878,Z3878⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5702,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1988,(R (R Z6820 u85 85) u99 99),Z1988,Z1988⟩,⟨Z3108,(R Z7256 u74 74),Z3108,Z3108⟩,⟨Z4892,(R (R Z7702 u89 89) u99 99),Z4892,Z4892⟩⟩⟩,⟨⟨⟨Z179,Z5113,Z179,Z179⟩,⟨Z1333,Z6074,Z1333,Z1333⟩,⟨(R u48 Z2249 48),Z6952,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3464,(R Z7402 u99 99),Z3464,Z3464⟩⟩,⟨⟨Z379,Z5264,Z379,Z379⟩,⟨(R u96 Z1546 96),Z6362,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2387 112),Z7053,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3712,(R Z7505 u85 85),Z3712,Z3712⟩⟩,⟨⟨Z651,Z5537,Z651,Z651⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6715,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u118 Z2780 118),(R (R Z7189 u74 74) u83 83),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z4745,(R Z7605 u83 83),Z4745,Z4745⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5746,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2038 48),(R Z6855 u99 99),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3181,(R Z7291 u74 74),Z3181,Z3181⟩,⟨Z4929,Z7741,Z4929,Z4929⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z5146,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),(R Z6164 u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,⟨Z2295,(R (R Z6973 u85 85) u99 99),Z2295,Z2295⟩,⟨Z3531,(R (R Z7423 u85 85) u89 89),Z3531,Z3531⟩⟩,⟨⟨Z475,Z5306,Z475,Z475⟩,⟨(R u32 Z1580 32),(R (R Z6449 u85 85) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2430 112),(R Z7086 u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3820,(R Z7527 u119 119),Z3820,Z3820⟩⟩,⟨⟨Z689,Z5573,Z689,Z689⟩,⟨Z1871,Z6738,Z1871,Z1871⟩,⟨(R u118 (R u116 Z2878 116) 118),(R Z7207 u74 74),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩,⟨Z4777,(R (R Z7643 u85 85) u99 99),Z4777,Z4777⟩⟩,⟨⟨(R Z1119 u54 54),Z5833,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6890 u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3264,(R Z7318 u123 123),Z3264,Z3264⟩,⟨Z4996,(R Z7795 u99 99),Z4996,Z4996⟩⟩⟩,⟨⟨⟨Z284,Z5177,Z284,Z284⟩,⟨(R u96 Z1445 96),(R Z6230 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2330,Z6993,Z2330,Z2330⟩,⟨Z3616,(R Z7443 u89 89),Z3616,Z3616⟩⟩,⟨⟨Z541,Z5368,Z541,Z541⟩,⟨(R u32 Z1640 32),(R (R Z6488 u85 85) u123 123),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2472 112),(R Z7115 u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3860,(R Z7561 u119 119),Z3860,Z3860⟩⟩,⟨⟨Z762,Z5659,Z762,Z762⟩,⟨Z1955,Z6786,Z1955,Z1955⟩,⟨(R Z2998 u114 114),(R (R (R Z7229 u74 74) u85 85) u99 99),(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z4847,(R (R Z7665 u85 85) u123 123),Z4847,Z4847⟩⟩,⟨⟨Z1172,(R Z5964 u74 74),Z1172,Z1172⟩,⟨Z2146,(R Z6914 u74 74),Z2146,Z2146⟩,⟨Z3341,(R (R Z7339 u85 85) u119 119),Z3341,Z3341⟩,Z5056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5081,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1250,Z6040,Z1250,Z1250⟩,⟨Z2214,Z6938,Z2214,Z2214⟩,⟨Z3428,(R Z7369 u99 99),Z3428,Z3428⟩⟩,⟨⟨Z346,Z5217,Z346,Z346⟩,⟨(R Z1516 u85 85),(R Z6308 u89 89),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2359 48),Z7021,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3672,(R Z7491 u83 83),Z3672,Z3672⟩⟩,⟨⟨(R Z617 u74 74),Z5417,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u50 Z1726 50),Z6628,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u116 (R u115 Z2661 115) 116),(R (R Z7175 u74 74) u83 83),(R u116 (R u115 Z2661 115) 116),(R u116 (R u115 Z2661 115) 116)⟩,⟨Z3882,(R Z7589 u83 83),Z3882,Z3882⟩⟩,⟨⟨(R u50 Z898 50),Z5707,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1994,(R Z6826 u85 85),Z1994,Z1994⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R (R Z7263 u74 74) u99 99) u123 123),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,⟨Z4904,(R (R Z7708 u89 89) u119 119),Z4904,Z4904⟩⟩⟩,⟨⟨⟨Z184,Z5127,Z184,Z184⟩,⟨(R Z1355 u89 89),(R Z6120 u83 83),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2259 48),(R (R Z6959 u83 83) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3498,Z7408,Z3498,Z3498⟩⟩,⟨⟨Z385,Z5269,Z385,Z385⟩,⟨(R u96 Z1557 96),(R (R Z6401 u83 83) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2402 48),(R Z7059 u99 99),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3733,(R Z7511 u85 85),Z3733,Z3733⟩⟩,⟨⟨(R Z665 u69 69),Z5541,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1820,(R Z6720 u89 89),Z1820,Z1820⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R (R Z7193 u74 74) u99 99),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,⟨Z4754,(R Z7615 u83 83),Z4754,Z4754⟩⟩,⟨⟨Z992,Z5766,Z992,Z992⟩,⟨(R u48 Z2047 48),Z6862,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u118 Z3202 118),Z7297,(R u118 Z3202 118),(R u118 Z3202 118)⟩,⟨Z4940,Z7747,Z4940,Z4940⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z5150,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),(R Z6178 u74 74),(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R (R Z1412 u83 83) u89 89) u123 123)⟩,⟨Z2310,(R Z6979 u85 85),Z2310,Z2310⟩,⟨Z3557,(R Z7427 u85 85),Z3557,Z3557⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5328,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1600 96),(R Z6454 u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2434 112),(R (R Z7095 u83 83) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3826,(R Z7532 u99 99),Z3826,Z3826⟩⟩,⟨⟨Z706,Z5580,Z706,Z706⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z6752 u74 74) u85 85),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2958,(R (R (R Z7215 u74 74) u83 83) u85 85),Z2958,Z2958⟩,⟨Z4791,(R Z7649 u85 85),Z4791,Z4791⟩⟩,⟨⟨Z1138,Z5849,Z1138,Z1138⟩,⟨Z2110,Z6894,Z2110,Z2110⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7322 u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,⟨Z5007,(R Z7814 u119 119),Z5007,Z5007⟩⟩⟩,⟨⟨⟨Z291,Z5184,Z291,Z291⟩,⟨(R u96 Z1456 96),(R Z6245 u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2334,(R Z6999 u123 123),Z2334,Z2334⟩,⟨Z3620,(R Z7449 u119 119),Z3620,Z3620⟩⟩,⟨⟨Z550,Z5378,Z550,Z550⟩,⟨(R u96 Z1645 96),(R Z6506 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2476 112),(R Z7120 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3864,(R (R Z7568 u83 83) u85 85),Z3864,Z3864⟩⟩,⟨⟨Z770,Z5671,Z770,Z770⟩,⟨(R u118 Z1960 118),(R Z6795 u89 89),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z3018,(R (R Z7235 u74 74) u85 85),Z3018,Z3018⟩,⟨Z4860,(R Z7672 u85 85),Z4860,Z4860⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5976,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2164,Z6918,Z2164,Z2164⟩,⟨Z3359,(R Z7343 u89 89),Z3359,Z3359⟩,Z5060⟩⟩⟩,⟨⟨⟨⟨Z159,Z5087,Z159,Z159⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6050 u83 83),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2237 u99 99),(R Z6944 u123 123),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3437,Z7376,Z3437,Z3437⟩⟩,⟨⟨(R Z350 u69 69),Z5236,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1521 32),Z6318,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2363 48),(R Z7036 u123 123),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3699,(R (R Z7497 u83 83) u119 119),Z3699,Z3699⟩⟩,⟨⟨Z622,Z5521,Z622,Z622⟩,⟨Z1751,(R Z6692 u119 119),Z1751,Z1751⟩,⟨(R u116 Z2671 116),(R (R Z7179 u74 74) u99 99),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3886,(R (R Z7595 u83 83) u123 123),Z3886,Z3886⟩⟩,⟨⟨Z923,Z5720,Z923,Z923⟩,⟨Z2007,(R Z6831 u89 89),Z2007,Z2007⟩,⟨Z3147,(R Z7269 u74 74),Z3147,Z3147⟩,⟨Z4914,(R (R Z7730 u89 89) u123 123),Z4914,Z4914⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5134,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1368,(R Z6128 u89 89),Z1368,Z1368⟩,⟨(R u112 Z2273 112),(R Z6963 u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3506,(R (R Z7412 u83 83) u89 89),Z3506,Z3506⟩⟩,⟨⟨Z404,Z5280,Z404,Z404⟩,⟨(R u96 Z1561 96),(R Z6410 u83 83),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2406 48),(R Z7070 u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3758,(R Z7515 u89 89),Z3758,Z3758⟩⟩,⟨⟨(R Z670 u69 69),Z5559,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1843 u52 52),Z6724,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2797,(R Z7199 u74 74),Z2797,Z2797⟩,⟨Z4761,(R (R Z7633 u85 85) u89 89),Z4761,Z4761⟩⟩,⟨⟨(R Z1015 u52 52),Z5784,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u112 Z2061 112),(R Z6881 u123 123),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3223,(R Z7308 u85 85),Z3223,Z3223⟩,⟨Z4948,Z7753,Z4948,Z4948⟩⟩⟩,⟨⟨⟨Z247,Z5156,Z247,Z247⟩,⟨(R u32 Z1420 32),(R (R Z6186 u74 74) u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2314,(R (R Z6983 u89 89) u99 99),Z2314,Z2314⟩,⟨Z3564,(R Z7433 u85 85),Z3564,Z3564⟩⟩,⟨⟨Z519,Z5339,Z519,Z519⟩,⟨(R u96 Z1605 96),(R Z6461 u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2457 48),(R Z7100 u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3830,Z7539,Z3830,Z3830⟩⟩,⟨⟨Z724,Z5586,Z724,Z724⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z6766 u83 83),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2984,(R (R Z7219 u74 74) u83 83),Z2984,Z2984⟩,⟨Z4797,(R (R Z7653 u85 85) u99 99),Z4797,Z4797⟩⟩,⟨⟨(R Z1142 u85 85),Z5862,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6901 u74 74),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7329 u83 83),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5017⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5189,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1476,Z6254,Z1476,Z1476⟩,⟨Z2338,(R (R Z7005 u99 99) u119 119),Z2338,Z2338⟩,⟨Z3642,(R (R Z7457 u99 99) u119 119),Z3642,Z3642⟩⟩,⟨⟨(R Z562 u67 67),Z5393,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1649 96),(R Z6532 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2480 112),Z7130,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3869,(R (R (R Z7574 u83 83) u85 85) u119 119),Z3869,Z3869⟩⟩,⟨⟨Z775,Z5684,Z775,Z775⟩,⟨Z1968,Z6805,Z1968,Z1968⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7239 u74 74) u89 89) u99 99),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z4864,(R Z7689 u89 89),Z4864,Z4864⟩⟩,⟨⟨(R u32 Z1206 32),Z5992,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2170,(R Z6923 u99 99),Z2170,Z2170⟩,⟨Z3393,(R Z7350 u89 89),Z3393,Z3393⟩,Z5065⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5107,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1316,Z6062,Z1316,Z1316⟩,⟨(R (R Z2241 u99 99) u123 123),(R Z6948 u89 89),(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨Z3456,(R Z7398 u83 83),Z3456,Z3456⟩⟩,⟨⟨Z359,Z5251,Z359,Z359⟩,⟨(R u32 Z1532 32),Z6348,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2376 112),(R (R Z7042 u74 74) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3706,(R (R Z7501 u85 85) u89 89),Z3706,Z3706⟩⟩,⟨⟨Z634,Z5526,Z634,Z634⟩,⟨(R (R Z1761 u97 97) u114 114),Z6706,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z7185 u74 74),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z4739,(R (R (R Z7601 u83 83) u99 99) u119 119),Z4739,Z4739⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5733,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R Z2027 u119 119),Z6841,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7275 u74 74),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,⟨Z4921,(R (R Z7737 u99 99) u119 119),Z4921,Z4921⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5141,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1377,Z6138,Z1377,Z1377⟩,⟨(R u112 Z2281 112),(R (R Z6969 u83 83) u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3515,(R Z7416 u83 83),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z450 65),Z5294,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1576 32),(R (R Z6436 u83 83) u119 119),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2410 48),(R Z7082 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3762,(R Z7521 u89 89),Z3762,Z3762⟩⟩,⟨⟨Z678,Z5565,Z678,Z678⟩,⟨(R u116 Z1858 116),Z6730,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7203 u74 74) u85 85),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z4766,(R (R (R Z7639 u85 85) u89 89) u119 119),Z4766,Z4766⟩⟩,⟨⟨(R Z1036 u83 83),Z5817,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R u112 Z2074 112),Z6886,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3253,Z7312,Z3253,Z3253⟩,⟨Z4977,(R Z7773 u99 99),Z4977,Z4977⟩⟩⟩,⟨⟨⟨Z261,Z5168,Z261,Z261⟩,⟨(R u32 Z1430 32),(R (R Z6198 u74 74) u99 99),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2326,(R Z6989 u89 89),Z2326,Z2326⟩,⟨Z3595,(R Z7437 u89 89),Z3595,Z3595⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5357,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1630 32),(R Z6466 u85 85),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2463 48),(R Z7108 u85 85),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3854,Z7545,Z3854,Z3854⟩⟩,⟨⟨Z740,Z5652,Z740,Z740⟩,⟨Z1946,(R Z6780 u83 83),Z1946,Z1946⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R (R Z7225 u74 74) u83 83) u123 123),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,⟨Z4824,(R (R Z7659 u85 85) u99 99),Z4824,Z4824⟩⟩,⟨⟨Z1160,Z5871,Z1160,Z1160⟩,⟨Z2136,(R (R Z6905 u74 74) u85 85),Z2136,Z2136⟩,⟨Z3333,(R Z7333 u85 85),Z3333,Z3333⟩,Z5043⟩⟩,⟨⟨⟨Z308,Z5198,Z308,Z308⟩,⟨Z1485,(R Z6286 u123 123),Z1485,Z1485⟩,⟨Z2342,Z7009,Z2342,Z2342⟩,⟨Z3649,(R Z7464 u119 119),Z3649,Z3649⟩⟩,⟨⟨Z567,Z5399,Z567,Z567⟩,⟨(R u96 Z1653 96),(R Z6572 u99 99),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2484 112),Z7136,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3874,(R (R Z7578 u83 83) u89 89),Z3874,Z3874⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5689,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1977,(R (R Z6816 u83 83) u123 123),Z1977,Z1977⟩,⟨(R u116 Z3092 116),(R (R Z7247 u74 74) u89 89),(R u116 Z3092 116),(R u116 Z3092 116)⟩,⟨Z4885,(R (R Z7695 u89 89) u123 123),Z4885,Z4885⟩⟩,⟨⟨(R u32 Z1218 32),Z6004,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2185 u74 74),(R Z6930 u123 123),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3399,Z7354,Z3399,Z3399⟩,Z5069⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25517 ok25517)
