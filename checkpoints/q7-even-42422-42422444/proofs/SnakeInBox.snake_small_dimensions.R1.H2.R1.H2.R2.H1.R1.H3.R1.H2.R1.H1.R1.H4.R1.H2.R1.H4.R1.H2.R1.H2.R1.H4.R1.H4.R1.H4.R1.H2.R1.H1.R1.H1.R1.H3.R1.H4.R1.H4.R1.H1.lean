import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s31787 : Store4 := (node (node (node (node (node (node (lf 319503) (lf 8043735266125826129950) (lf 319503) (lf 319503)) (node (lf 3825541145) (lf 88520081948684) (lf 3825541145) (lf 3825541145)) (node (lf 52232909905947) (lf 78068681179150) (lf 52232909905947) (lf 52232909905947)) (node (lf 14020102025499227619388) (lf 7231889378995314442276) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1761463) (lf 7822230230848925761582) (lf 1761463) (lf 1761463)) (node (lf 12819292335) (lf 17247387674) (lf 12819292335) (lf 12819292335)) (node (lf 2105565) (lf 9076680867865308987406) (lf 2105565) (lf 2105565)) (node (lf 3522871) (lf 8560172046994641551398) (lf 3522871) (lf 3522871))) (node (node (lf 3691323431) (lf 9372026952319524274228) (lf 3691323431) (lf 3691323431)) (node (lf 14564270277) (lf 1157560355573907498) (lf 14564270277) (lf 14564270277)) (node (lf 16980222125) (lf 1107978974740693012) (lf 16980222125) (lf 16980222125)) (node (lf 8043483056850111528976) (lf 1071967769371164722) (lf 8043483056850111528976) (lf 8043483056850111528976))) (node (node (lf 105015105904807) (lf 9372026963314640552008) (lf 105015105904807) (lf 105015105904807)) (node (lf 5436416017) (lf 1108019659557224564) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511255) (lf 1071947978161569818) (lf 69827109511255) (lf 69827109511255)) (lf 9150368772665060474908))) (node (node (node (lf 42334217805837) (lf 7822230227550390878248) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638576050203) (lf 882794047180668942) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869909) (lf 78070828711950) (lf 6241869909) (lf 6241869909)) (node (lf 140204578889967) (lf 1125990074983792676) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 49481915809819) (lf 9150422825756193669166) (lf 49481915809819) (lf 49481915809819)) (node (lf 2105535) (lf 141303753916442) (lf 2105535) (lf 2105535)) (node (lf 2007269) (lf 1125977980356149262) (lf 2007269) (lf 2007269)) (node (lf 3457357) (lf 1125991174495682598) (lf 3457357) (lf 3457357))) (node (node (lf 11879653543) (lf 9371909859828724056118) (lf 11879653543) (lf 11879653543)) (node (lf 12249052440094493409292) (lf 137449758998578) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 132507191861423) (lf 1098986069003108372) (lf 132507191861423) (lf 132507191861423)) (node (lf 9371864802941729341456) (lf 9224263857341322543172) (lf 9371864802941729341456) (lf 9371864802941729341456))) (node (node (lf 3288702993) (lf 9371909873022863589454) (lf 3288702993) (lf 3288702993)) (node (lf 48933972369477) (lf 1125976880844013580) (lf 48933972369477) (lf 48933972369477)) (node (lf 135805995245751) (lf 5503336474) (lf 135805995245751) (lf 135805995245751)) (lf 7822257242551085383708))) (node (node (node (lf 43432789811215) (lf 9150512894450206359592) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094124085) (lf 141298384551956) (lf 4094124085) (lf 4094124085)) (node (lf 14832803997) (lf 6272640660667535507470) (lf 14832803997) (lf 14832803997)) (node (lf 3482023) (lf 909817290185850916) (lf 3482023) (lf 3482023))) (node (node (lf 34636696870927) (lf 8855392014166615818286) (lf 34636696870927) (lf 34636696870927)) (node (lf 5637734469) (lf 1157559255659610148) (lf 5637734469) (lf 5637734469)) (node (lf 136905372803273) (lf 135247849275412) (lf 136905372803273) (lf 136905372803273)) (node (lf 3441009) (lf 8560181056392919564330) (lf 3441009) (lf 3441009))) (node (node (lf 102816082665643) (lf 8855364999165921312826) (lf 102816082665643) (lf 102816082665643)) (node (lf 61028331806795) (lf 1044943976006484038) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194345) (lf 127550328815636) (lf 16175194345) (lf 16175194345)) (node (lf 8043618169236979400728) (lf 9224471022924181962820) (lf 8043618169236979400728) (lf 8043618169236979400728))) (node (node (lf 3892756531) (lf 9372081013107238862932) (lf 3892756531) (lf 3892756531)) (node (lf 1098999269854716100) (lf 747674509460684812) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 113643749955258445145505848) (lf 1044943972181000218) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 9372026939125384740892))) (node (node (node (lf 14026940559) (lf 7600842279266732589100) (lf 14026940559) (lf 14026940559)) (node (lf 16980091061) (lf 141303216979988) (lf 16980091061) (lf 16980091061)) (node (lf 17114587343) (lf 9076563774274997141518) (lf 17114587343) (lf 17114587343)) (node (lf 3375389) (lf 7305676356389798494246) (lf 3375389) (lf 3375389))) (node (node (lf 1319065) (lf 9371765743541136310324) (lf 1319065) (lf 1319065)) (node (lf 14362935495) (lf 1157555957258895398) (lf 14362935495) (lf 14362935495)) (node (lf 16846250187) (lf 882796790993436692) (lf 16846250187) (lf 16846250187)) (node (lf 3473789) (lf 909834881834975282) (lf 3473789) (lf 3473789))) (node (node (lf 12684992683) (lf 9372080998813587701818) (lf 12684992683) (lf 12684992683)) (node (lf 113813078204559) (lf 1157562556744679498) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905641320629) (lf 882795691481792538) (lf 136905641320629) (lf 136905641320629)) (node (lf 7895918118056491204636) (lf 9224444002425929318470) (lf 7895918118056491204636) (lf 7895918118056491204636))) (node (node (lf 1098981675520925860) (lf 10805583898) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973385241) (lf 7305793435686459179020) (lf 5973385241) (lf 5973385241)) (node (lf 69277487677498) (lf 1126027458379579418) (lf 69277487677498) (lf 69277487677498)) (lf 8043600158137004769310)))) (node (node (node (node (lf 13490135185) (lf 9298140884738121613342) (lf 13490135185) (lf 13490135185)) (node (lf 12416639145) (lf 1098966829160628236) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694859) (lf 78070828662798) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599029) (lf 8781415881189735350308) (lf 16980599029) (lf 16980599029))) (node (node (lf 10330573028833030774804) (lf 7379517380278345973806) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 516157) (lf 141300532297754) (lf 516157) (lf 516157)) (node (lf 1777825) (lf 8560181040999756775438) (lf 1777825) (lf 1777825)) (node (lf 3408193) (lf 9224254833649393369126) (lf 3408193) (lf 3408193))) (node (node (lf 100067236446375) (lf 9297996782744185028662) (lf 100067236446375) (lf 100067236446375)) (node (lf 50033081294923) (lf 141300398063666) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135039063197843628) (lf 111055640870932) (lf 1135039063197843628) (lf 1135039063197843628)) (node (lf 8043555114444149587984) (lf 127550328815666) (lf 8043555114444149587984) (lf 8043555114444149587984))) (node (node (lf 105015105872015) (lf 8043708269816829296716) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948559) (lf 1157562559697469558) (lf 16174948559) (lf 16174948559)) (node (lf 69277286588502) (lf 93461844148250) (lf 69277286588502) (lf 69277286588502)) (lf 8043591149838238384156))) (node (node (node (lf 112710479126669) (lf 8043618178033072422952) (lf 112710479126669) (lf 112710479126669)) (node (lf 67623924949035) (lf 1157536164438687758) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241820749) (lf 6125057700878335901710) (lf 6241820749) (lf 6241820749)) (node (lf 9445881518900173848766) (lf 8560172045895129923620) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 51129237069845) (lf 8855337970971087274030) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105533) (lf 1157518573728776228) (lf 2105533) (lf 2105533)) (node (lf 16443547813) (lf 9224470993237368012814) (lf 16443547813) (lf 16443547813)) (node (lf 3391829) (lf 93463991697450) (lf 3391829) (lf 3391829))) (node (node (lf 11879653541) (lf 9372026953419035902006) (lf 11879653541) (lf 11879653541)) (node (lf 121509793849541) (lf 1157536168062566468) (lf 121509793849541) (lf 121509793849541)) (node (lf 1144046262788374734) (lf 108857154650132) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 9372080975723843518480) (lf 9002920942854914785348) (lf 9372080975723843518480) (lf 9372080975723843518480))) (node (node (lf 7583703057) (lf 9298239990318203011150) (lf 7583703057) (lf 7583703057)) (node (lf 64327135158293) (lf 891789696731136012) (lf 64327135158293) (lf 64327135158293)) (node (lf 1117028513516011702) (lf 135247849472026) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 9297996768450533867548))) (node (node (node (lf 113811198828687) (lf 9298113868637915480104) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094074925) (lf 17247387668) (lf 4094074925) (lf 4094074925)) (node (lf 6376087631) (lf 7453232281387094294542) (lf 6376087631) (lf 6376087631)) (node (lf 3375377) (lf 9076707901557701165092) (lf 3375377) (lf 3375377))) (node (node (lf 10551960982613844549658) (lf 8855401021365870575662) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 116561924391109) (lf 765703206922960934) (lf 116561924391109) (lf 116561924391109)) (node (lf 1117024664621449416) (lf 90163309215764) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3539313) (lf 909820588720734250) (lf 3539313) (lf 3539313))) (node (node (lf 128654538801323) (lf 8043744288718243676218) (lf 128654538801323) (lf 128654538801323)) (node (lf 52232104534031) (lf 1157559257941311558) (lf 52232104534031) (lf 52232104534031)) (node (lf 16846332147) (lf 137447141425172) (lf 16846332147) (lf 16846332147)) (node (lf 9372026936926361485336) (lf 9002920943954426413126) (lf 9372026936926361485336) (lf 9372026936926361485336))) (node (node (lf 29140480991253) (lf 9372026971011221946454) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426781003847) (lf 7305676342096147333132) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812360920) (lf 1126008766681628698) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 6715389548831227346974))) (node (node (node (lf 46732801155093) (lf 6863008545114027376684) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341815) (lf 135250735710228) (lf 4228341815) (lf 4228341815)) (node (lf 778321) (lf 909805195020877838) (lf 778321) (lf 778321)) (node (lf 3359007) (lf 9224137740059081523238) (lf 3359007) (lf 3359007))) (node (node (lf 2953117733) (lf 9371864822732938641460) (lf 2953117733) (lf 2953117733)) (node (lf 12101532535098593321030) (lf 1157562554328760358) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16175161517) (lf 1071947978161569812) (lf 16175161517) (lf 16175161517)) (node (lf 3383707) (lf 1098986069003108402) (lf 3383707) (lf 3383707))) (node (node (lf 12684992653) (lf 9371873840927309676616) (lf 12684992653) (lf 12684992653)) (node (lf 122609439662223) (lf 141303619682386) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104933028053) (lf 1044925280483049498) (lf 139104933028053) (lf 139104933028053)) (node (lf 9297870667660967264284) (lf 1126010965704982602) (lf 9297870667660967264284) (lf 9297870667660967264284))) (node (node (lf 65424633258023) (lf 141303753916449) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384981) (lf 891789697536802828) (lf 14564384981) (lf 14564384981)) (node (lf 140204578660539) (lf 6272640672762163413028) (lf 140204578660539) (lf 140204578660539)) (lf 7822257243650597011486)))) (node (node (node (node (lf 13423018128) (lf 7379481348182792060968) (lf 13423018128) (lf 13423018128)) (node (lf 16711622837) (lf 1157562552583929868) (lf 16711622837) (lf 16711622837)) (node (lf 138003542139083) (lf 1125977980355641358) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980353213) (lf 882795691481907236) (lf 16980353213) (lf 16980353213))) (node (node (lf 1777817) (lf 8855256906177794457646) (lf 1777817) (lf 1777817)) (node (lf 499761) (lf 17247649818) (lf 499761) (lf 499761)) (node (lf 1925349) (lf 8560199055398266290190) (lf 1925349) (lf 1925349)) (node (lf 3522881) (lf 9002902911963730853926) (lf 3522881) (lf 3522881))) (node (node (lf 1384489) (lf 7896134305132256542774) (lf 1384489) (lf 1384489)) (node (lf 120410416455883) (lf 141300800766002) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574799) (lf 134148203626516) (lf 69826572574799) (lf 69826572574799)) (node (lf 6863008529720864587792) (lf 137447141425202) (lf 6863008529720864587792) (lf 6863008529720864587792))) (node (node (lf 8781505959783715651750) (lf 9372026965513663807564) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432081) (lf 639588116256112652) (lf 14027432081) (lf 14027432081)) (node (lf 140204444672243) (lf 93463991631898) (lf 140204444672243) (lf 140204444672243)) (lf 8043600157037493141532))) (node (node (node (lf 112160656195725) (lf 9371783751342576058408) (lf 112160656195725) (lf 112160656195725)) (node (lf 138001394393259) (lf 1098966829294845966) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241755165) (lf 7305649321597894688782) (lf 6241755165) (lf 6241755165)) (node (lf 1056889) (lf 9224254832549881741348) (lf 1056889) (lf 1056889))) (node (node (lf 85837127663781805736280076) (lf 9371864819434403758126) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1450145) (lf 1157532867380150308) (lf 1450145) (lf 1450145)) (node (lf 66528037642281) (lf 3355656212) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408225) (lf 882798990956462122) (lf 3408225) (lf 3408225))) (node (node (lf 8560118009301034123428) (lf 8043681238323460374586) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121509793849485) (lf 1157555959272161348) (lf 121509793849485) (lf 121509793849485)) (node (lf 1144045712696787118) (lf 1107994367903711252) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 8043483061248158040088) (lf 1071964470836346948) (lf 8043483061248158040088) (lf 8043483061248158040088))) (node (node (lf 16174686383) (lf 9150548947436481200212) (lf 16174686383) (lf 16174686383)) (node (lf 102762974726248130400518164) (lf 6125057699778824273932) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528440393833) (lf 107757643005978) (lf 66528440393833) (lf 66528440393833)) (lf 8043708243428550230044))) (node (node (node (lf 927837191354318991) (lf 9298140890235679752232) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8389107757) (lf 108860308766740) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 9076545759876487626766) (lf 6376054815) (lf 6376054815)) (node (lf 3490065) (lf 1098968476817178660) (lf 3490065) (lf 3490065))) (node (node (lf 999903581619609742) (lf 9150566940944269787182) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1630279) (lf 891803990382395425) (lf 1630279) (lf 1630279)) (node (lf 1117024664621220008) (lf 90165456699412) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3449251) (lf 9224281857446180896810) (lf 3449251) (lf 3449251))) (node (node (lf 26941055131661) (lf 9150566947541339553850) (lf 26941055131661) (lf 26941055131661)) (node (lf 61029271330831) (lf 111061479604298) (lf 61029271330831) (lf 61029271330831)) (node (lf 68727597867093) (lf 1108016358136594452) (lf 68727597867093) (lf 68727597867093)) (node (lf 6420178592157042720796) (lf 1071965570347974726) (lf 6420178592157042720796) (lf 6420178592157042720796))) (node (node (lf 64324987297813) (lf 9372026973210245202010) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068487) (lf 9076563773175485513740) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056315) (lf 1107996566926999578) (lf 2056315) (lf 2056315)) (lf 6862972508620426952734))) (node (node (node (lf 1302681) (lf 9371783753541599313964) (lf 1302681) (lf 1302681)) (node (lf 4228309023) (lf 141304022384660) (lf 4228309023) (lf 4228309023)) (node (lf 1056857) (lf 1098956382189010958) (lf 1056857) (lf 1056857)) (node (lf 3522857) (lf 91264968441894) (lf 3522857) (lf 3522857))) (node (node (lf 125905692598437) (lf 9371873829932193398836) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595147973) (lf 1157533967294447658) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980517093) (lf 93461844148244) (lf 16980517093) (lf 16980517093)) (node (lf 6862873421732043227152) (lf 108857154650162) (lf 6862873421732043227152) (lf 6862873421732043227152))) (node (node (lf 25841409253391) (lf 8855401035659521736776) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125297806) (lf 141304022384722) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104664330421) (lf 1125990074983677978) (lf 139104664330421) (lf 139104664330421)) (node (lf 6641602571436743295004) (lf 9076897093423981297774) (lf 6641602571436743295004) (lf 6641602571436743295004))) (node (node (lf 12819292327) (lf 765700456734605324) (lf 12819292327) (lf 12819292327)) (node (lf 14564368585) (lf 9224281840953506480140) (lf 14564368585) (lf 14564368585)) (node (lf 9372081034555501002938) (lf 7453232293481722200100) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 9150422816960100646942)))) (node (node (node (node (lf 1155085) (lf 8855220874082240544808) (lf 1155085) (lf 1155085)) (node (lf 33539064487979) (lf 1157516373229092878) (lf 33539064487979) (lf 33539064487979)) (node (lf 137453853442267) (lf 78068681228302) (lf 137453853442267) (lf 137453853442267)) (node (lf 69826975227999) (lf 1044925280483164196) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 50031738724379) (lf 7600896323561772761134) (lf 50031738724379) (lf 50031738724379)) (node (lf 96718788214909369626001440) (lf 141303216979994) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1908965) (lf 1044913185855520782) (lf 1908965) (lf 1908965)) (node (lf 3457353) (lf 9076707902657212792870) (lf 3457353) (lf 3457353))) (node (node (lf 97318121824421) (lf 8855392018564662329398) (lf 97318121824421) (lf 97318121824421)) (node (lf 128657491869899) (lf 141303216980018) (lf 128657491869899) (lf 128657491869899)) (node (lf 61580100878382) (lf 909834881834975252) (lf 61580100878382) (lf 61580100878382)) (node (lf 7822257235954015617040) (lf 8560181070686570725444) (lf 7822257235954015617040) (lf 7822257235954015617040))) (node (node (lf 8781505959233624260750) (lf 8043744299713359953998) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5772050515) (lf 738667307118788620) (lf 5772050515) (lf 5772050515)) (node (lf 140204444672183) (lf 1125993373518610458) (lf 140204444672183) (lf 140204444672183)) (lf 9371765730346996776988))) (node (node (node (lf 1171471) (lf 9371846801737359360040) (lf 1171471) (lf 1171471)) (node (lf 137451705696443) (lf 10804740116) (lf 137451705696443) (lf 137451705696443)) (node (lf 16980353243) (lf 8781388847497343172622) (lf 16980353243) (lf 16980353243)) (node (lf 2105593) (lf 8781541981979301953572) (lf 2105593) (lf 2105593))) (node (node (lf 120958896832669) (lf 8855364992568851546158) (lf 120958896832669) (lf 120958896832669)) (node (lf 1613893) (lf 141298250694692) (lf 1613893) (lf 1613893)) (node (lf 65978214719528) (lf 5503139860) (lf 65978214719528) (lf 65978214719528)) (node (lf 3514795) (lf 9076680883258471776298) (lf 3514795) (lf 3514795))) (node (node (lf 31888924573739) (lf 9371846811632964010042) (lf 31888924573739) (lf 31888924573739)) (node (lf 13758931085) (lf 1157562556342026308) (lf 13758931085) (lf 13758931085)) (node (lf 13577380161132323209296) (lf 1071967769371164692) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 6862972505321892069400) (lf 9003056050843736145988) (lf 6862972505321892069400) (lf 6862972505321892069400))) (node (node (lf 16174686377) (lf 9298239993616737894484) (lf 16174686377) (lf 16174686377)) (node (lf 120960776315076) (lf 6272640659568023879692) (lf 120960776315076) (lf 120960776315076)) (node (lf 66528306077753) (lf 1107993268392067098) (lf 66528306077753) (lf 66528306077753)) (lf 8855419025868775440412))) (node (node (node (lf 82209907429036952849072140) (lf 9372026945722454507560) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107357) (lf 10805198868) (lf 12685107357) (lf 12685107357)) (node (lf 14967070927) (lf 7305676343195658960910) (lf 14967070927) (lf 14967070927)) (node (lf 3424537) (lf 9003083054849314373668) (lf 3424537) (lf 3424537))) (node (node (lf 270361) (lf 9298239972726016966702) (lf 270361) (lf 270361)) (node (lf 47284235075655) (lf 1157536166049300518) (lf 47284235075655) (lf 47284235075655)) (node (lf 1925291) (lf 1107975676205760532) (lf 1925291) (lf 1925291)) (node (lf 3375485) (lf 1125993373518938154) (lf 3375485) (lf 3375485))) (node (node (lf 11879686315) (lf 9298239979323086733370) (lf 11879686315) (lf 11879686315)) (node (lf 114912858300559) (lf 1098989370558283850) (lf 114912858300559) (lf 114912858300559)) (node (lf 68177774944340) (lf 1126035154961088532) (lf 68177774944340) (lf 68177774944340)) (node (lf 7379409283991684235292) (lf 8781695123058330501190) (lf 7379409283991684235292) (lf 7379409283991684235292))) (node (node (lf 1098981675520925860) (lf 9372063014101892137072) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401685) (lf 76971317280780) (lf 5973401685) (lf 5973401685)) (node (lf 69827243499579) (lf 135247849734170) (lf 69827243499579) (lf 69827243499579)) (lf 6862999530218191224862))) (node (node (node (lf 14429708441) (lf 9371927868729675431980) (lf 14429708441) (lf 14429708441)) (node (lf 8523341855) (lf 141298384551962) (lf 8523341855) (lf 8523341855)) (node (lf 2105567) (lf 882783597793673230) (lf 2105567) (lf 2105567)) (node (lf 3522861) (lf 1125991174495420454) (lf 3522861) (lf 3522861))) (node (node (lf 125356406538405) (lf 9150566944242804670516) (lf 125356406538405) (lf 125356406538405)) (node (lf 14564270279) (lf 1157552658992398378) (lf 14564270279) (lf 14564270279)) (node (lf 16174915757) (lf 93463991631892) (lf 16174915757) (lf 16174915757)) (node (lf 6715317483540607893520) (lf 1107994367903711282) (lf 6715317483540607893520) (lf 6715317483540607893520))) (node (node (lf 61026049777679) (lf 9150566955237920948296) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465169) (lf 1157562558757945448) (lf 5436465169) (lf 5436465169)) (node (lf 9150688575524852891828) (lf 891803990382395418) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 9297933718055750565916)) (node (node (lf 3825655833) (lf 1157532865769537548) (lf 3825655833) (lf 3825655833)) (node (lf 16711884953) (lf 78067070566414) (lf 16711884953) (lf 16711884953)) (node (lf 2072701) (lf 9002758795676143108132) (lf 2072701) (lf 2072701)) (lf 8043699237328807100446))))) (node (node (node (node (node (lf 581647) (lf 8043744273325080887326) (lf 581647) (lf 581647)) (node (lf 8120639529) (lf 141296640081932) (lf 8120639529) (lf 8120639529)) (node (lf 67626341195851) (lf 882783596853755918) (lf 67626341195851) (lf 67626341195851)) (node (lf 114852675792889672658288700) (lf 7305676355290286866468) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429905055) (lf 9150395804158429397038) (lf 14429905055) (lf 14429905055)) (node (lf 17114325175) (lf 107762944606234) (lf 17114325175) (lf 17114325175)) (node (lf 1810593) (lf 9224254820455253835790) (lf 1810593) (lf 1810593)) (node (lf 3359035) (lf 8781532975879558823974) (lf 3359035) (lf 3359035))) (node (node (lf 3691372583) (lf 9372062981116543303732) (lf 3691372583) (lf 3691372583)) (node (lf 15638012101) (lf 1125993376136511530) (lf 15638012101) (lf 15638012101)) (node (lf 1135039063198040268) (lf 1125993373518610452) (lf 1135039063198040268) (lf 1135039063198040268)) (node (lf 6715326490739862650896) (lf 1098989367538040882) (lf 6715326490739862650896) (lf 6715326490739862650896))) (node (node (lf 96218744414351) (lf 9298276015816687157320) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965201) (lf 1157560360539963508) (lf 7583965201) (lf 7583965201)) (node (lf 69827109511223) (lf 1098969576328445978) (lf 69827109511223) (lf 69827109511223)) (lf 9371729701549977747484))) (node (node (node (lf 24191134990349) (lf 9150404808059149271080) (lf 24191134990349) (lf 24191134990349)) (node (lf 67624193450027) (lf 882783600947789838) (lf 67624193450027) (lf 67624193450027)) (node (lf 6241869901) (lf 1044913185855062030) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099734106334) (lf 7305793448880598712356) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1286173) (lf 9297996778346138517550) (lf 1286173) (lf 1286173)) (node (lf 1548473) (lf 137449758998554) (lf 1548473) (lf 1548473)) (node (lf 1876165) (lf 9003056021156922195982) (lf 1876165) (lf 1876165)) (node (lf 3490125) (lf 882798990016790570) (lf 3490125) (lf 3490125))) (node (node (lf 12416524455) (lf 9150566945342316298294) (lf 12416524455) (lf 12416524455)) (node (lf 114912724082885) (lf 141304022384690) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773485263) (lf 1107993268392067092) (lf 140203773485263) (lf 140203773485263)) (node (lf 8043708236831480463376) (lf 909834882371895364) (lf 8043708236831480463376) (lf 8043708236831480463376))) (node (node (lf 7583703085) (lf 9298140911126400680014) (lf 7583703085) (lf 7583703085)) (node (lf 51132995625029) (lf 738667307118837772) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204310192311) (lf 127550328553498) (lf 140204310192311) (lf 140204310192311)) (lf 8043618171436002656284))) (node (node (node (lf 43433863553039) (lf 9371873823335123632168) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094124077) (lf 93469293232148) (lf 4094124077) (lf 4094124077)) (node (lf 14832738461) (lf 747675606824828942) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 8560199067492894195748) (lf 3514795) (lf 3514795))) (node (node (lf 52228882915343) (lf 9150539919346505515054) (lf 52228882915343) (lf 52228882915343)) (node (lf 5637767237) (lf 1157560355171254308) (lf 5637767237) (lf 5637767237)) (node (lf 136905372803241) (lf 137447140966420) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457393) (lf 9002902914162754109482) (lf 3457393) (lf 3457393))) (node (node (lf 129205167038635) (lf 9298086856935755857978) (lf 129205167038635) (lf 129205167038635)) (node (lf 61028197556295) (lf 1157552660871446598) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175145169) (lf 130849266352148) (lf 16175145169) (lf 16175145169)) (node (lf 9297996766251510611992) (lf 9224480030123436720196) (lf 9297996766251510611992) (lf 9297996766251510611992))) (node (node (lf 1482805) (lf 9298140915524447191126) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 8560036924712169029644) (lf 1761367) (lf 1761367)) (node (lf 113643749955257345633878072) (lf 1071965570347876378) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 9372080982320913285148))) (node (node (node (lf 7674638256168252850316) (lf 8855220876281263800364) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12684992669) (lf 134151224066068) (lf 12684992669) (lf 12684992669)) (node (lf 14966972575) (lf 9224137726864941989902) (lf 14966972575) (lf 14966972575)) (node (lf 3391773) (lf 7453250308979743342630) (lf 3391773) (lf 3391773))) (node (node (lf 1319057) (lf 7600896326860307644468) (lf 1319057) (lf 1319057)) (node (lf 14362984647) (lf 1157559255793827878) (lf 14362984647) (lf 14362984647)) (node (lf 16846250155) (lf 891803990382395412) (lf 16846250155) (lf 16846250155)) (node (lf 3506557) (lf 107757643006002) (lf 3506557) (lf 3506557))) (node (node (lf 11611234445) (lf 9371864833728054919240) (lf 11611234445) (lf 11611234445)) (node (lf 131406606491851) (lf 141302814277714) (lf 131406606491851) (lf 131406606491851)) (node (lf 139104664576213) (lf 891802890870751258) (lf 139104664576213) (lf 139104664576213)) (node (lf 8043492070646436053020) (lf 1044946171204354122) (lf 8043492070646436053020) (lf 8043492070646436053020))) (node (node (lf 1499191) (lf 141302814277665) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 9076680866765797359628) (lf 8120901705) (lf 8120901705)) (node (lf 140204713140467) (lf 1108019656671526938) (lf 140204713140467) (lf 140204713140467)) (lf 7379535385880762466334)))) (node (node (node (node (lf 13490266257) (lf 9371927861033094037534) (lf 13490266257) (lf 13490266257)) (node (lf 12416639129) (lf 1157559254048997388) (lf 12416639129) (lf 12416639129)) (node (lf 50033349713947) (lf 1071934784021889038) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599005) (lf 9002776810074652622884) (lf 16980599005) (lf 16980599005))) (node (node (lf 1261056277933719577) (lf 7600878309163263246382) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 516153) (lf 111061479538714) (lf 516153) (lf 516153)) (node (lf 2105553) (lf 9002902898769591320590) (lf 2105553) (lf 2105553)) (node (lf 3440961) (lf 7453376409769309945894) (lf 3440961) (lf 3440961))) (node (node (lf 11678318759) (lf 9371783759039157452854) (lf 11678318759) (lf 11678318759)) (node (lf 5235114059) (lf 108862456250418) (lf 5235114059) (lf 5235114059)) (node (lf 1135035764260307116) (lf 5503336468) (lf 1135035764260307116) (lf 1135035764260307116)) (node (lf 7600842263873569800208) (lf 130849266352178) (lf 7600842263873569800208) (lf 7600842263873569800208))) (node (node (lf 131404458746023) (lf 9371873843126332932172) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027448465) (lf 639588114645499916) (lf 14027448465) (lf 14027448465)) (node (lf 69277286588470) (lf 882798990016725018) (lf 69277286588470) (lf 69277286588470)) (lf 9371756723147742019612))) (node (node (node (lf 112711552868493) (lf 8855274917277769089064) (lf 112711552868493) (lf 112711552868493)) (node (lf 67623924949019) (lf 141296774299662) (lf 67623924949019) (lf 67623924949019)) (node (lf 8389369941) (lf 6272631653468280750094) (lf 8389369941) (lf 8389369941)) (node (lf 2105473) (lf 8781532974780047196196) (lf 2105473) (lf 2105473))) (node (node (lf 33537051025421) (lf 9150485876150976970798) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515697) (lf 90170758414372) (lf 1515697) (lf 1515697)) (node (lf 15369543845) (lf 90162369609748) (lf 15369543845) (lf 15369543845)) (node (lf 3424597) (lf 1125993373518676010) (lf 3424597) (lf 3424597))) (node (node (lf 12416524453) (lf 9298276005921082507318) (lf 12416524453) (lf 12416524453)) (node (lf 13758980293) (lf 107762944720964) (lf 13758980293) (lf 13758980293)) (node (lf 1144046262788374702) (lf 1044943972181000212) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 5829873772398985314328) (lf 9076707919149887209540) (lf 5829873772398985314328) (lf 5829873772398985314328))) (node (node (lf 11879702701) (lf 9372026966613175435342) (lf 11879702701) (lf 11879702701)) (node (lf 64327672045637) (lf 909804095509053452) (lf 64327672045637) (lf 64327672045637)) (node (lf 1144050661371592886) (lf 137447141163034) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 9371783744745506291740))) (node (node (node (lf 95668115996815) (lf 8855401018067335692328) (lf 95668115996815) (lf 95668115996815)) (node (lf 4094074909) (lf 107762944606228) (lf 4094074909) (lf 4094074909)) (node (lf 8523604059) (lf 747675608972312590) (lf 8523604059) (lf 8523604059)) (node (lf 3408145) (lf 9224281854147646013476) (lf 3408145) (lf 3408145))) (node (node (lf 86441664369572614550798350) (lf 9150548926545760272430) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 125358017413317) (lf 1157518573862993958) (lf 125358017413317) (lf 125358017413317)) (node (lf 1117024664621449384) (lf 882795691481792532) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3375481) (lf 8560199070791429079082) (lf 3375481) (lf 3375481))) (node (node (lf 128655344107691) (lf 9298122885732774887482) (lf 128655344107691) (lf 128655344107691)) (node (lf 61028197556239) (lf 1157560357452955718) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846348531) (lf 1099005860212703252) (lf 16846348531) (lf 16846348531)) (node (lf 9372080980121890029592) (lf 9076707920249398837318) (lf 9372080980121890029592) (lf 9372080980121890029592))) (node (node (lf 64324987412517) (lf 9372062999808240975958) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415303) (lf 765688907970199564) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812229816) (lf 111056177938458) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 6862963501421172195358))) (node (node (node (lf 46732801187861) (lf 9150404810258172526636) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341807) (lf 135248588226580) (lf 4228341807) (lf 4228341807)) (node (lf 761945) (lf 78070828908558) (lf 761945) (lf 761945)) (node (lf 3408159) (lf 882796790993535014) (lf 3408159) (lf 3408159))) (node (node (lf 3489988645) (lf 7822347327737772490804) (lf 3489988645) (lf 3489988645)) (node (lf 12101532535098593321028) (lf 93469293297706) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16980467917) (lf 1098969576328445972) (lf 16980467917) (lf 16980467917)) (node (lf 3473791) (lf 1107993268392067122) (lf 3473791) (lf 3473791))) (node (node (lf 6936768500368374268044) (lf 8855392028460266979400) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532684431) (lf 135250735710290) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104933028021) (lf 1071946878649925658) (lf 139104933028021) (lf 139104933028021)) (node (lf 9371657643955939688476) (lf 9076843030437243453514) (lf 9371657643955939688476) (lf 9371657643955939688476))) (node (node (lf 11437512784544570728486) (lf 137449759055994) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14564384969) (lf 9002902897670079692812) (lf 14564384969) (lf 14564384969)) (node (lf 138005018534075) (lf 747687701452734500) (lf 138005018534075) (lf 138005018534075)) (lf 7896044219945569435678)))) (node (node (node (node (lf 13423149200) (lf 7600842277067709333544) (lf 13423149200) (lf 13423149200)) (node (lf 16711622825) (lf 88520215707662) (lf 16711622825) (lf 16711622825)) (node (lf 138003676356811) (lf 738668406630465550) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445872513900345000124) (lf 891802890870865956) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14564139161) (lf 9150404811357684154414) (lf 14564139161) (lf 14564139161)) (node (lf 466993) (lf 127554154201114) (lf 466993) (lf 466993)) (node (lf 1990885) (lf 9002920913168100835342) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 909818389697478694) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241189) (lf 8855364996966898057270) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173398221003) (lf 10805198898) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 69826572574767) (lf 135247849472020) (lf 69826572574767) (lf 69826572574767)) (node (lf 7527091316375616405520) (lf 1099005860212703282) (lf 7527091316375616405520) (lf 7527091316375616405520))) (node (node (lf 8781442908838841073806) (lf 9372062994310682837068) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948553) (lf 7231763265011608305676) (lf 16174948553) (lf 16174948553)) (node (lf 136905775538391) (lf 1044928579017981978) (lf 136905775538391) (lf 136905775538391)) (lf 8855256896282189807644))) (node (node (node (lf 112161729937549) (lf 7600959370658021179432) (lf 112161729937549) (lf 112161729937549)) (node (lf 138001528610987) (lf 1157559254183215118) (lf 138001528610987) (lf 138001528610987)) (node (lf 8389369885) (lf 7453223274187839537166) (lf 8389369885) (lf 8389369885)) (node (lf 1056881) (lf 7453376408669798318116) (lf 1056881) (lf 1056881))) (node (node (lf 85837127663781805736230924) (lf 7822347324439237607470) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105521) (lf 1157533966891794468) (lf 2105521) (lf 2105521)) (node (lf 62129453998121) (lf 107756703137812) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440993) (lf 8560172049193664806954) (lf 3440993) (lf 3440993))) (node (node (lf 1400875) (lf 8855337977568157040698) (lf 1400875) (lf 1400875)) (node (lf 13758980237) (lf 1098986072023400516) (lf 13758980237) (lf 13758980237)) (node (lf 1974385) (lf 1126008766681628692) (lf 1974385) (lf 1974385)) (node (lf 6862900447727854010392) (lf 1098986069003223108) (lf 6862900447727854010392) (lf 6862900447727854010392))) (node (node (lf 11879686313) (lf 8855419056655101018196) (lf 11879686313) (lf 11879686313)) (node (lf 134704738771141) (lf 7231862344203410636812) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440393817) (lf 1044942872669356058) (lf 66528440393817) (lf 66528440393817)) (lf 9371873816738053865500))) (node (node (node (lf 113261375897743) (lf 9371927866530652176424) (lf 113261375897743) (lf 113261375897743)) (node (lf 8389107741) (lf 141300532297748) (lf 8389107741) (lf 8389107741)) (node (lf 6375989279) (lf 9224119712466432475150) (lf 6375989279) (lf 6375989279)) (node (lf 3522833) (lf 1107975676206137380) (lf 3522833) (lf 3522833))) (node (node (lf 1318945) (lf 9298140893534214635566) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 891803994342080550) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958123) (lf 1044925280483049492) (lf 1958123) (lf 1958123)) (node (lf 3473785) (lf 1044928579018309674) (lf 3473785) (lf 3473785))) (node (node (lf 24741897609229) (lf 9298140900131284402234) (lf 24741897609229) (lf 24741897609229)) (node (lf 100948774286038799349235726) (lf 141300800831562) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727597867061) (lf 1126030756914511892) (lf 68727597867061) (lf 68727597867061)) (node (lf 6641539521041959993372) (lf 1098987168514850886) (lf 6641539521041959993372) (lf 6641539521041959993372))) (node (node (lf 93091568025198314593337364) (lf 9298276025712291807322) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967038151) (lf 882782497342373900) (lf 14967038151) (lf 14967038151)) (node (lf 69827377979483) (lf 127550328815642) (lf 69827377979483) (lf 69827377979483)) (lf 7600842271570151194654))) (node (node (node (lf 1499289) (lf 8043708252224643252268) (lf 1499289) (lf 1499289)) (node (lf 8523341879) (lf 90170758299674) (lf 8523341879) (lf 8523341879)) (node (lf 1056849) (lf 1125977980355887118) (lf 1056849) (lf 1056849)) (node (lf 3391789) (lf 1071947978161668134) (lf 3391789) (lf 3391789))) (node (node (lf 125906229502117) (lf 8043735278220454035508) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512069) (lf 1157536166317735978) (lf 13490512069) (lf 13490512069)) (node (lf 16175112365) (lf 882798990016725012) (lf 16175112365) (lf 16175112365)) (node (lf 5829873768000938803216) (lf 1044943972181000242) (lf 5829873768000938803216) (lf 5829873768000938803216))) (node (node (lf 61026049810471) (lf 9150548940839411433544) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125265038) (lf 1157555961688080488) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298276040563618513108) (lf 765703198936973338) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 6715389547731715719196)) (node (node (lf 135802505322663) (lf 88520081686540) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885013) (lf 1071933684510769164) (lf 16711885013) (lf 16711885013)) (node (lf 9372081034554964132026) (lf 747687703600218148) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 9297996769550045495326)))) (node (node (node (node (lf 24740957921293) (lf 9150368779262130241576) (lf 24740957921293) (lf 24740957921293)) (node (lf 67624059232299) (lf 1157518572252381198) (lf 67624059232299) (lf 67624059232299)) (node (lf 1126021967399051466) (lf 882783596853805070) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 115457138711704186634616894) (lf 1071946878650040356) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 50031738740763) (lf 7822257252446690033710) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564861) (lf 134151224066074) (lf 1564861) (lf 1564861)) (node (lf 16443580645) (lf 1071934784022396942) (lf 16443580645) (lf 16443580645)) (node (lf 3490121) (lf 9224281855247157641254) (lf 3490121) (lf 3490121))) (node (node (lf 101716168335525) (lf 9371900852629469298742) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 134151224066098) (lf 1679437) (lf 1679437)) (node (lf 69276682272814) (lf 107757643005972) (lf 69276682272814) (lf 69276682272814)) (node (lf 8043618164838932889616) (lf 8781541999571487998020) (lf 8043618164838932889616) (lf 8043618164838932889616))) (node (node (lf 3288719377) (lf 8855401038958056620110) (lf 3288719377) (lf 3288719377)) (node (lf 6040485971) (lf 76969169551372) (lf 6040485971) (lf 6040485971)) (node (lf 136905775308983) (lf 107756703334426) (lf 136905775308983) (lf 136905775308983)) (lf 7379535384781250838556))) (node (node (node (lf 2080514063) (lf 9371864816135868874792) (lf 2080514063) (lf 2080514063)) (node (lf 1126004373065261226) (lf 90170758299668) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14832853149) (lf 9002749776382260445198) (lf 14832853149) (lf 14832853149)) (node (lf 2105585) (lf 9002902910864219226148) (lf 2105585) (lf 2105585))) (node (node (lf 990895282853224588) (lf 9150512897748741242926) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 46734412161093) (lf 1157552658589745188) (lf 46734412161093) (lf 46734412161093)) (node (lf 61579698176040) (lf 127550328356884) (lf 61579698176040) (lf 61579698176040)) (node (lf 3539297) (lf 9224254835848416624682) (lf 3539297) (lf 3539297))) (node (node (lf 3087368235) (lf 8043699252721969889338) (lf 3087368235) (lf 3087368235)) (node (lf 14832738445) (lf 1157536168196784198) (lf 14832738445) (lf 14832738445)) (node (lf 13577380161132323012656) (lf 1098989367538040852) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 7600842268271616311320) (lf 9224416979728653418564) (lf 7600842268271616311320) (lf 7600842268271616311320))) (node (node (lf 32439284441139) (lf 9372026969911710318676) (lf 32439284441139) (lf 32439284441139)) (node (lf 134155184308437) (lf 747674507313201164) (lf 134155184308437) (lf 134155184308437)) (node (lf 113643749955258445950943320) (lf 1126007667169984538) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 9150566931048665137180))) (node (node (node (lf 10035389090458612408334) (lf 9298275998224501112872) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 16980091067) (lf 17247649812) (lf 16980091067) (lf 16980091067)) (node (lf 14967070879) (lf 765690007481827342) (lf 14967070879) (lf 14967070879)) (node (lf 3473689) (lf 9076870031144286797860) (lf 3473689) (lf 3473689))) (node (node (lf 270353) (lf 9298276001523035996206) (lf 270353) (lf 270353)) (node (lf 118211393167559) (lf 91270270304294) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846282987) (lf 1125990074983677972) (lf 16846282987) (lf 16846282987)) (node (lf 3391869) (lf 9003056036550084984874) (lf 3391869) (lf 3391869))) (node (node (lf 95119232770189) (lf 9372026955618059157562) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858267791) (lf 1157559258209747018) (lf 114912858267791) (lf 114912858267791)) (node (lf 68177774944308) (lf 747687700647411738) (lf 68177774944308) (lf 68177774944308)) (node (lf 7526983236581629083676) (lf 9003056051943247773766) (lf 7526983236581629083676) (lf 7526983236581629083676))) (node (node (lf 134153036562613) (lf 9372081028500401651824) (lf 134153036562613) (lf 134153036562613)) (node (lf 8120901719) (lf 1044912086343630860) (lf 8120901719) (lf 8120901719)) (node (lf 69277555056730) (lf 137447141425178) (lf 69277555056730) (lf 69277555056730)) (lf 7822230222052832739358))) (node (node (node (lf 14429905049) (lf 9372080991117006307372) (lf 14429905049) (lf 14429905049)) (node (lf 12819325111) (lf 93469293232154) (lf 12819325111) (lf 12819325111)) (node (lf 1826977) (lf 8560172033800502018062) (lf 1826977) (lf 1826977)) (node (lf 3457327) (lf 7305793449980110340134) (lf 3457327) (lf 3457327))) (node (node (lf 125356406571173) (lf 9298140896832749518900) (lf 125356406571173) (lf 125356406571173)) (node (lf 15638012103) (lf 1157555957527330858) (lf 15638012103) (lf 15638012103)) (node (lf 16980418765) (lf 1044928579017981972) (lf 16980418765) (lf 16980418765)) (node (lf 6862891436130552741904) (lf 1126008766681628722) (lf 6862891436130552741904) (lf 6862891436130552741904))) (node (node (lf 91277957943850287122137102) (lf 9298140907827865796680) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965261) (lf 1157559260625666158) (lf 7583965261) (lf 7583965261)) (node (lf 9298262528114529304756) (lf 909818389160312858) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 6862972507520915324956)) (node (node (lf 8120639543) (lf 1157533965281181708) (lf 8120639543) (lf 8120639543)) (node (lf 1794139) (lf 738668406630416398) (lf 1794139) (lf 1794139)) (node (lf 68727732084829) (lf 9076545771971115532324) (lf 68727732084829) (lf 68727732084829)) (lf 8043708244528061857822))))) (node (node (node (node (node (lf 581671) (lf 8855419026968287068190) (lf 581671) (lf 581671)) (node (lf 8120639513) (lf 1157552656979132428) (lf 8120639513) (lf 8120639513)) (node (lf 52232909840411) (lf 891790796242714638) (lf 52232909840411) (lf 52232909840411)) (node (lf 14020102025499227422780) (lf 7453250307880231714852) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 117659959279768) (lf 9371756733043346669614) (lf 117659959279768) (lf 117659959279768)) (node (lf 12819226783) (lf 141300398063642) (lf 12819226783) (lf 12819226783)) (node (lf 1777873) (lf 7453376396575170412558) (lf 1777873) (lf 1777873)) (node (lf 3506491) (lf 9002893904764476096550) (lf 3506491) (lf 3506491))) (node (node (lf 29689901285415) (lf 9372080995515052818484) (lf 29689901285415) (lf 29689901285415)) (node (lf 8560262142083443769540) (lf 1157562554597195818) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1135039063198040236) (lf 107756703334420) (lf 1135039063198040236) (lf 1135039063198040236)) (node (lf 6862900443329807499280) (lf 1107996566926999602) (lf 6862900443329807499280) (lf 6862900443329807499280))) (node (node (lf 131403384971431) (lf 9372062992111659581512) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027448525) (lf 1157562559563251828) (lf 14027448525) (lf 14027448525)) (node (lf 66528440148023) (lf 1107976775717404698) (lf 66528440148023) (lf 66528440148023)) (lf 6862999529118679597084))) (node (node (node (lf 41784394874893) (lf 9371765736944066543656) (lf 41784394874893) (lf 41784394874893)) (node (lf 67624193450011) (lf 1157532865903755278) (lf 67624193450011) (lf 67624193450011)) (node (lf 8389369947) (lf 1071934784021938190) (lf 8389369947) (lf 8389369947)) (node (lf 9445881521099733975230) (lf 7453367401470543560740) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15944730714125) (lf 9371783754641110941742) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548465) (lf 141304022384666) (lf 1548465) (lf 1548465)) (node (lf 1876133) (lf 9003083042754686468110) (lf 1876133) (lf 1876133)) (node (lf 3539277) (lf 891806189405749290) (lf 3539277) (lf 3539277))) (node (node (lf 128105521160359) (lf 9298140897932261146678) (lf 128105521160359) (lf 128105521160359)) (node (lf 14027432139) (lf 891820487016497220) (lf 14027432139) (lf 14027432139)) (node (lf 131407411798191) (lf 1126007667169984532) (lf 131407411798191) (lf 131407411798191)) (node (lf 9371873810140984098832) (lf 8560199085085080240196) (lf 9371873810140984098832) (lf 9371873810140984098832))) (node (node (lf 3288670225) (lf 9371927887421373104206) (lf 3288670225) (lf 3288670225)) (node (lf 64327135158341) (lf 76969169600524) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144050661371822294) (lf 130849266090010) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 8855274910680699322396))) (node (node (node (lf 43433863667727) (lf 8855392010868080934952) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124061) (lf 141298653020180) (lf 4094124061) (lf 4094124061)) (node (lf 16980353181) (lf 7231871352502177021966) (lf 16980353181) (lf 16980353181)) (node (lf 3547567) (lf 8781559996377811468324) (lf 3547567) (lf 3547567))) (node (node (lf 52231030431771) (lf 9298113871936450363438) (lf 52231030431771) (lf 52231030431771)) (node (lf 117111747322053) (lf 1125990077601628196) (lf 117111747322053) (lf 117111747322053)) (node (lf 132506789159081) (lf 747687700647411732) (lf 132506789159081) (lf 132506789159081)) (node (lf 3482023) (lf 9076689890457726533674) (lf 3482023) (lf 3482023))) (node (node (lf 102266259734699) (lf 9371873833230728282170) (lf 102266259734699) (lf 102266259734699)) (node (lf 43435743043599) (lf 1157555959406379078) (lf 43435743043599) (lf 43435743043599)) (node (lf 9445818464106941382832) (lf 134148203888660) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 9371783742546483036184) (lf 909835981883523142) (lf 9371783742546483036184) (lf 9371783742546483036184))) (node (node (lf 31339638579237) (lf 9371927891819419615318) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106587207) (lf 9002758782482003574796) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554793) (lf 1098987168514752538) (lf 136905775554793) (lf 136905775554793)) (lf 6862945487022662680606))) (node (node (node (lf 29139004497941) (lf 9371729710346070769708) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091053) (lf 141303619682324) (lf 16980091053) (lf 16980091053)) (node (lf 778333) (lf 882783596854001678) (lf 778333) (lf 778333)) (node (lf 3473693) (lf 765703201621360678) (lf 3473693) (lf 3473693))) (node (node (lf 1351717) (lf 7822257255745224917044) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1107976778603741222) (lf 1646665) (lf 1646665)) (node (lf 15772246187) (lf 909818389160312852) (lf 15772246187) (lf 15772246187)) (node (lf 3539325) (lf 1044942872669356082) (lf 3539325) (lf 3539325))) (node (node (lf 12684992677) (lf 8855365006862502707272) (lf 12684992677) (lf 12684992677)) (node (lf 122609439694991) (lf 141303216980050) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104664576181) (lf 909817289648668698) (lf 139104664576181) (lf 139104664576181)) (node (lf 8855148809891132719132) (lf 1071967769371230282) (lf 8855148809891132719132) (lf 8855148809891132719132))) (node (node (lf 65424767508531) (lf 141303619682337) (lf 65424767508531) (lf 65424767508531)) (node (lf 5973286937) (lf 9224254819355742208012) (lf 5973286937) (lf 5973286937)) (node (lf 139105067229403) (lf 1126034055449444378) (lf 139105067229403) (lf 139105067229403)) (lf 7527109338470707314718)))) (node (node (node (node (lf 13490266265) (lf 9372026940224896368670) (lf 13490266265) (lf 13490266265)) (node (lf 16711622839) (lf 1157560353560641548) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694811) (lf 1098956382188765198) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980598973) (lf 9076563786369625047076) (lf 16980598973) (lf 16980598973))) (node (node (lf 10330573028833030774804) (lf 7822239238048180518958) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 516145) (lf 141300800765978) (lf 516145) (lf 516145)) (node (lf 1712289) (lf 9224263827654508593166) (lf 1712289) (lf 1712289)) (node (lf 3473729) (lf 891803991187963942) (lf 3473729) (lf 3473729))) (node (node (lf 12215189671) (lf 9371846809433940754486) (lf 12215189671) (lf 12215189671)) (node (lf 6040420427) (lf 141300532297778) (lf 6040420427) (lf 6040420427)) (node (lf 1135039062795190444) (lf 127550328553492) (lf 1135039062795190444) (lf 1135039062795190444)) (node (lf 6862999522521609830416) (lf 134148203888690) (lf 6862999522521609830416) (lf 6862999522521609830416))) (node (node (lf 131403384938639) (lf 9371900864724097204300) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432137) (lf 6124958620587021942796) (lf 14027432137) (lf 14027432137)) (node (lf 65978684325942) (lf 891806189405683738) (lf 65978684325942) (lf 65978684325942)) (lf 6863008536317934354460))) (node (node (node (lf 112711552966797) (lf 9150422822457658785832) (lf 112711552966797) (lf 112711552966797)) (node (lf 67623924883483) (lf 1157552657113350158) (lf 67623924883483) (lf 67623924883483)) (node (lf 6241820701) (lf 738668407570071566) (lf 6241820701) (lf 6241820701)) (node (lf 1056895) (lf 9002893903664964468772) (lf 1056895) (lf 1056895))) (node (node (lf 51129237069837) (lf 9371846805035894243374) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515681) (lf 141298250432548) (lf 1515681) (lf 1515681)) (node (lf 1908841) (lf 91262015455252) (lf 1908841) (lf 1908841)) (node (lf 3539285) (lf 7305793452179133595690) (lf 3539285) (lf 3539285))) (node (node (lf 15637749925) (lf 9372062982216054931510) (lf 15637749925) (lf 15637749925)) (node (lf 112713566560397) (lf 141300398178372) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317913600174) (lf 1071965570347876372) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 6715317487938654404632) (lf 9224281871739832057924) (lf 6715317487938654404632) (lf 6715317487938654404632))) (node (node (lf 11879702697) (lf 9372062995410194464846) (lf 11879702697) (lf 11879702697)) (node (lf 64327135043605) (lf 76971317084172) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144050111280234678) (lf 891820483057057818) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 8043699236229295472668))) (node (node (node (lf 113260302041231) (lf 9150548923247225389096) (lf 113260302041231) (lf 113260302041231)) (node (lf 8389107765) (lf 141300398063636) (lf 8389107765) (lf 8389107765)) (node (lf 6376087583) (lf 8781397854696597929998) (lf 6376087583) (lf 6376087583)) (node (lf 3440913) (lf 1044925280483426340) (lf 3440913) (lf 3440913))) (node (node (lf 10551960982613844549646) (lf 9298122879135705120814) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 125358554284229) (lf 141298384650278) (lf 125358554284229) (lf 125358554284229)) (node (lf 1080992018976014504) (lf 891802890870751252) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3408249) (lf 9002920928561263624234) (lf 3408249) (lf 3408249))) (node (node (lf 128655344124075) (lf 9371909862027747311674) (lf 128655344124075) (lf 128655344124075)) (node (lf 52232104501263) (lf 1126008767151816774) (lf 52232104501263) (lf 52232104501263)) (node (lf 137455464251635) (lf 1108013059601661972) (lf 137455464251635) (lf 137455464251635)) (node (lf 6198817663272125448220) (lf 9224281872839343685702) (lf 6198817663272125448220) (lf 6198817663272125448220))) (node (node (lf 64324987412501) (lf 9372081014206750490710) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564384967) (lf 8560054939110678544396) (lf 14564384967) (lf 14564384967)) (node (lf 9445854497302006923448) (lf 1044946171204288538) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 8043555122140730982430))) (node (node (node (lf 46182978224149) (lf 9371765739143089799212) (lf 46182978224149) (lf 46182978224149)) (node (lf 4228341791) (lf 141303753916436) (lf 4228341791) (lf 4228341791)) (node (lf 761937) (lf 1044913185855258638) (lf 761937) (lf 761937)) (node (lf 3490079) (lf 891803990382493734) (lf 3490079) (lf 3490079))) (node (node (lf 3490021413) (lf 8855364995867386429492) (lf 3490021413) (lf 3490021413)) (node (lf 114912455614661) (lf 141298653085738) (lf 114912455614661) (lf 114912455614661)) (node (lf 16980467885) (lf 1107976775717404692) (lf 16980467885) (lf 16980467885)) (node (lf 3506559) (lf 1126007667169984562) (lf 3506559) (lf 3506559))) (node (node (lf 1433647) (lf 9150539933640156676168) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 141303753916498) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905641074869) (lf 1098968476816801818) (lf 136905641074869) (lf 136905641074869)) (node (lf 6862945485923151052828) (lf 9224471026222716846154) (lf 6862945485923151052828) (lf 6862945485923151052828))) (node (node (lf 12416639143) (lf 88520081489932) (lf 12416639143) (lf 12416639143)) (node (lf 16711885015) (lf 909804096046317580) (lf 16711885015) (lf 16711885015)) (node (lf 9372081034555501134042) (lf 7231871364596804927524) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 8043618172535514284062)))) (node (node (node (node (lf 13423149208) (lf 7895990182247599030312) (lf 13423149208) (lf 13423149208)) (node (lf 16711622809) (lf 141296773840910) (lf 16711622809) (lf 16711622809)) (node (lf 1126021967399051466) (lf 747675606019424270) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 2089087) (lf 909817289648783396) (lf 2089087) (lf 2089087))) (node (node (lf 32437673631771) (lf 9297978763947629002798) (lf 32437673631771) (lf 32437673631771)) (node (lf 1056825) (lf 141302814277658) (lf 1056825) (lf 1056825)) (node (lf 1990891) (lf 9076707889463073259534) (lf 1990891) (lf 1990891)) (node (lf 3375433) (lf 8560199068592405823526) (lf 3375433) (lf 3375433))) (node (node (lf 10920940896786848227366) (lf 9150512902146787754038) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 128656686547147) (lf 17247649842) (lf 128656686547147) (lf 128656686547147)) (node (lf 62129856700463) (lf 137447141163028) (lf 62129856700463) (lf 62129856700463)) (node (lf 9150404794865009737744) (lf 1126030756914511922) (lf 9150404794865009737744) (lf 9150404794865009737744))) (node (node (lf 8781505959783715651726) (lf 9372081008709192351820) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 50033618231379) (lf 639588118403596300) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775538359) (lf 1071950177184858138) (lf 136905775538359) (lf 136905775538359)) (lf 9150404801462079504412))) (node (node (node (lf 112161730035853) (lf 7896107275837910876200) (lf 112161730035853) (lf 112161730035853)) (node (lf 104466222637226) (lf 1157560353694859278) (lf 104466222637226) (lf 104466222637226)) (node (lf 14832853205) (lf 738668409717555214) (lf 14832853205) (lf 14832853205)) (node (lf 2105599) (lf 891802891676336164) (lf 2105599) (lf 2105599))) (node (node (lf 103364831715468) (lf 7896134300734210031662) (lf 103364831715468) (lf 103364831715468)) (node (lf 2105505) (lf 1157536165915082788) (lf 2105505) (lf 2105505)) (node (lf 66527500509225) (lf 108856348983316) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473761) (lf 8781532978078582079530) (lf 3473761) (lf 3473761))) (node (node (lf 32438747504683) (lf 9150485882748046737466) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027432133) (lf 1157559257807093828) (lf 14027432133) (lf 14027432133)) (node (lf 62129856913489) (lf 111056177938452) (lf 62129856913489) (lf 62129856913489)) (node (lf 7822131139562495524888) (lf 1107993268392181828) (lf 7822131139562495524888) (lf 7822131139562495524888))) (node (node (lf 11879686289) (lf 9150566961834990714964) (lf 11879686289) (lf 11879686289)) (node (lf 134705007206597) (lf 7305649320498383061004) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440393785) (lf 1071964470836232218) (lf 66528440393785) (lf 66528440393785)) (lf 8043735265026314502172))) (node (node (node (lf 1187857) (lf 9150666016837537234984) (lf 1187857) (lf 1187857)) (node (lf 12685107381) (lf 111061479538708) (lf 12685107381) (lf 12685107381)) (node (lf 8523603999) (lf 765690005334343694) (lf 8523603999) (lf 8523603999)) (node (lf 3375385) (lf 1125990074984054820) (lf 3375385) (lf 3375385))) (node (node (lf 270367) (lf 9371927869829187059758) (lf 270367) (lf 270367)) (node (lf 5839069255) (lf 1157533967026012198) (lf 5839069255) (lf 5839069255)) (node (lf 2056427) (lf 1071946878649925652) (lf 2056427) (lf 2056427)) (node (lf 3506553) (lf 1098971775352061994) (lf 3506553) (lf 3506553))) (node (node (lf 11068316686594672508940) (lf 9371927876426256826426) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 114912858300615) (lf 1157552661139882058) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528305913909) (lf 1108019656671526932) (lf 66528305913909) (lf 66528305913909)) (node (lf 6715326497336932417564) (lf 1107994367903809606) (lf 6715326497336932417564) (lf 6715326497336932417564))) (node (node (lf 134702859460773) (lf 9372063002007264231514) (lf 134702859460773) (lf 134702859460773)) (node (lf 16577650887) (lf 891789696731332620) (lf 16577650887) (lf 16577650887)) (node (lf 69827377979451) (lf 130849266352154) (lf 69827377979451) (lf 69827377979451)) (lf 8043564129339985739806))) (node (node (node (lf 1761433) (lf 8855364991469339918380) (lf 1761433) (lf 1761433)) (node (lf 4228243487) (lf 141298250317850) (lf 4228243487) (lf 4228243487)) (node (lf 106390194915959185433296928) (lf 7305793436785970806798) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457325) (lf 1098969576328544294) (lf 3457325) (lf 3457325))) (node (node (lf 1026919682631073957) (lf 9150539922645040398388) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 128107132035271) (lf 93469293559850) (lf 128107132035271) (lf 128107132035271)) (node (lf 16980517069) (lf 891806189405683732) (lf 16980517069) (lf 16980517069)) (node (lf 6420169578360718196752) (lf 1071965570347876402) (lf 6420169578360718196752) (lf 6420169578360718196752))) (node (node (lf 61027123585067) (lf 9298122893429356281928) (lf 61027123585067) (lf 61027123585067)) (node (lf 5436465229) (lf 1157559260223012968) (lf 5436465229) (lf 5436465229)) (node (lf 9298276040563618513076) (lf 91262820859930) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 6862963500321660567580)) (node (node (lf 16577388711) (lf 141296639819788) (lf 16577388711) (lf 16577388711)) (node (lf 14564368537) (lf 1098955282677645324) (lf 14564368537) (lf 14564368537)) (node (lf 9298289549712696230074) (lf 8560036937906308562980) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 9371783745845017919518)))) (node (node (node (node (lf 42333143965709) (lf 9297942731852075089960) (lf 42333143965709) (lf 42333143965709)) (node (lf 67624059232283) (lf 88520215904270) (lf 67624059232283) (lf 67624059232283)) (node (lf 137453719216330) (lf 891790796242763790) (lf 137453719216330) (lf 137453719216330)) (node (lf 115457138711704186097745982) (lf 1098968476816916516) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 49480036745243) (lf 8043618181331607306286) (lf 49480036745243) (lf 49480036745243)) (node (lf 1564849) (lf 141303619682330) (lf 1564849) (lf 1564849)) (node (lf 15638241477) (lf 1098956382189273102) (lf 15638241477) (lf 15638241477)) (node (lf 3539273) (lf 1071947978161930278) (lf 3539273) (lf 3539273))) (node (node (lf 11342766245) (lf 8855401025763917086774) (lf 11342766245) (lf 11342766245)) (node (lf 42336231399437) (lf 141303619682354) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735759) (lf 1044942872669356052) (lf 140203907735759) (lf 140203907735759)) (node (lf 9297996761853464100880) (lf 9002902928456405270596) (lf 9297996761853464100880) (lf 9297996761853464100880))) (node (node (lf 7583703087) (lf 9150548944137946316878) (lf 7583703087) (lf 7583703087)) (node (lf 6040502355) (lf 882782497342128140) (lf 6040502355) (lf 6040502355)) (node (lf 140204310421719) (lf 108856349179930) (lf 140204310421719) (lf 140204310421719)) (lf 7527109337371195686940))) (node (node (node (lf 3154255887) (lf 7896134297435675148328) (lf 3154255887) (lf 3154255887)) (node (lf 137451571470506) (lf 141298250317844) (lf 137451571470506) (lf 137451571470506)) (node (lf 14832804045) (lf 9076536752677232869390) (lf 14832804045) (lf 14832804045)) (node (lf 3416479) (lf 9076689887159191650340) (lf 3416479) (lf 3416479))) (node (node (lf 990895282853224588) (lf 9298086850338686091310) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 46184589230149) (lf 1157555957124677668) (lf 46184589230149) (lf 46184589230149)) (node (lf 65977744687144) (lf 130849265893396) (lf 65977744687144) (lf 65977744687144)) (node (lf 3375473) (lf 7453376411968333201450) (lf 3375473) (lf 3375473))) (node (node (lf 3892674603) (lf 9371864826031473524794) (lf 3892674603) (lf 3892674603)) (node (lf 8117504253868195217548) (lf 108862456348742) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 111225898279995991730552880) (lf 1107996566926999572) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 9371765728147973521432) (lf 9003083072441500418116) (lf 9371765728147973521432) (lf 9371765728147973521432))) (node (node (lf 3624304691) (lf 9298276022413756923988) (lf 3624304691) (lf 3624304691)) (node (lf 134154915848388) (lf 7231871351402665394188) (lf 134154915848388) (lf 134154915848388)) (node (lf 113643749955258445950943288) (lf 909835981346619418) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 9298140883638609985564))) (node (node (node (lf 10035389090458612408332) (lf 9372062974519473537064) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12685058221) (lf 141302814277652) (lf 12685058221) (lf 12685058221)) (node (lf 14967038159) (lf 8560054940210190172174) (lf 14967038159) (lf 14967038159)) (node (lf 3490073) (lf 9224443983734231646244) (lf 3490073) (lf 3490073))) (node (node (lf 1319071) (lf 9372062977818008420398) (lf 1319071) (lf 1319071)) (node (lf 117661570236615) (lf 141298384912422) (lf 117661570236615) (lf 117661570236615)) (node (lf 16040943819) (lf 765703198936973332) (lf 16040943819) (lf 16040943819)) (node (lf 3416479) (lf 9224480015829785559082) (lf 3416479) (lf 3416479))) (node (node (lf 11611234469) (lf 9298276008120105762874) (lf 11611234469) (lf 11611234469)) (node (lf 122609439695047) (lf 1157560357721391178) (lf 122609439695047) (lf 122609439695047)) (node (lf 65978550091828) (lf 765702099425329178) (lf 65978550091828) (lf 65978550091828)) (node (lf 7600770212876601507868) (lf 9076843028238220197958) (lf 7600770212876601507868) (lf 7600770212876601507868))) (node (node (lf 134152768102564) (lf 9372081032898448162936) (lf 134152768102564) (lf 134152768102564)) (node (lf 5973401625) (lf 1071933684510507020) (lf 5973401625) (lf 5973401625)) (node (lf 69277555056698) (lf 1099005860212703258) (lf 69277555056698) (lf 69277555056698)) (lf 8043591150937750011934))) (node (node (node (lf 1499295) (lf 6862999539014284247086) (lf 1499295) (lf 1499295)) (node (lf 12819325103) (lf 141298653020186) (lf 12819325103) (lf 12819325103)) (node (lf 1810649) (lf 8781532962685419290638) (lf 1810649) (lf 1810649)) (node (lf 3391797) (lf 7453367402570055188518) (lf 3391797) (lf 3391797))) (node (node (lf 1368103) (lf 9371927873127721943092) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 1098971778372239402) (lf 128107132035269) (lf 128107132035269)) (node (lf 16980418733) (lf 1071950177184858132) (lf 16980418733) (lf 16980418733)) (node (lf 7600761199080276983824) (lf 111056177938482) (lf 7600761199080276983824) (lf 7600761199080276983824))) (node (node (lf 97318524510375) (lf 9371927884122838220872) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436448785) (lf 1157560360137310318) (lf 5436448785) (lf 5436448785)) (node (lf 9298276040562678857908) (lf 91264968343578) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 7822203199355556839452)) (node (node (lf 3825639449) (lf 909815644810723340) (lf 3825639449) (lf 3825639449)) (node (lf 51133398278219) (lf 747675606019375118) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084797) (lf 9224119724561060380708) (lf 68727732084797) (lf 68727732084797)) (lf 8855364983772758523934))))) (node (node (node (node (node (lf 11342651537) (lf 9150566932148176764958) (lf 11342651537) (lf 11342651537)) (node (lf 12416639157) (lf 1157555955514064908) (lf 12416639157) (lf 12416639157)) (node (lf 67626341195803) (lf 909805195020632078) (lf 67626341195803) (lf 67626341195803)) (node (lf 14020102025498824769596) (lf 765702102109732900) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1261038684137005076) (lf 6863008546213539004462) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 17114325167) (lf 108862456250394) (lf 17114325167) (lf 17114325167)) (node (lf 2105561) (lf 891790797048430606) (lf 2105561) (lf 2105561)) (node (lf 3375425) (lf 9076680881059448520742) (lf 3375425) (lf 3375425))) (node (node (lf 100617059377319) (lf 8043618185729653817398) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 107762944606258) (lf 1663051) (lf 1663051)) (node (lf 1080992568731861164) (lf 108856349179924) (lf 1080992568731861164) (lf 1080992568731861164)) (node (lf 8043492064049366286352) (lf 1126010965704917042) (lf 8043492064049366286352) (lf 8043492064049366286352))) (node (node (lf 131403384971407) (lf 9372081006510169096264) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027448521) (lf 1126035157578367094) (lf 14027448521) (lf 14027448521)) (node (lf 69826975031351) (lf 1125991174495322138) (lf 69826975031351) (lf 69826975031351)) (lf 7822230220953321111580))) (node (node (node (lf 95118293082253) (lf 7379535391378320605224) (lf 95118293082253) (lf 95118293082253)) (node (lf 32439015923739) (lf 1157533965415399438) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869853) (lf 1125977980355690510) (lf 6241869853) (lf 6241869853)) (node (lf 9445881521099197104318) (lf 882795692421578788) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 33537051025429) (lf 7600959373956556062766) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548449) (lf 1157516374705487908) (lf 1548449) (lf 1548449)) (node (lf 16443547845) (lf 9076897040647423164430) (lf 16443547845) (lf 16443547845)) (node (lf 3359055) (lf 909820588183666730) (lf 3359055) (lf 3359055))) (node (node (lf 15637749927) (lf 9150666024534118629430) (lf 15637749927) (lf 15637749927)) (node (lf 114912724082829) (lf 1157533969039278148) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773255855) (lf 909835981346619412) (lf 140203773255855) (lf 140203773255855)) (node (lf 9372026932528314974224) (lf 8781560013969997512772) (lf 9372026932528314974224) (lf 9372026932528314974224))) (node (node (lf 7583703081) (lf 9150666037728258162766) (lf 7583703081) (lf 7583703081)) (node (lf 46734814781461) (lf 882782497342177292) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144050661371822262) (lf 134148203626522) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 9150422815860589019164))) (node (node (node (lf 113811198713999) (lf 9150539916047970631720) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107771) (lf 10804936724) (lf 8389107771) (lf 8389107771)) (node (lf 6376087639) (lf 7305658328797149446158) (lf 6376087639) (lf 6376087639)) (node (lf 3383707) (lf 9002920925262728740900) (lf 3383707) (lf 3383707))) (node (node (lf 10551960966121102983182) (lf 9371900848231422787630) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 125907840344261) (lf 1157562554194542628) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835670185) (lf 765702099425329172) (lf 136904835670185) (lf 136904835670185)) (node (lf 3506545) (lf 9224263843047671382058) (lf 3506545) (lf 3506545))) (node (node (lf 1053944579064430763) (lf 8043735281518988918842) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 61029271330891) (lf 1098987171535028294) (lf 61029271330891) (lf 61029271330891)) (node (lf 16577896691) (lf 135247849734164) (lf 16577896691) (lf 16577896691)) (node (lf 9371873814539030609944) (lf 8781560015069509140550) (lf 9371873814539030609944) (lf 9371873814539030609944))) (node (node (lf 33538661834789) (lf 9150666042126304673878) (lf 33538661834789) (lf 33538661834789)) (node (lf 65427317907539) (lf 7231889365801174908940) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905641238745) (lf 1107994367903711258) (lf 136905641238745) (lf 136905641238745)) (lf 8043537107742221467678))) (node (node (node (lf 46731190542357) (lf 7822230229749414133804) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091037) (lf 135247849332756) (lf 16980091037) (lf 16980091037)) (node (lf 778329) (lf 891790796242960398) (lf 778329) (lf 778329)) (node (lf 3490077) (lf 9076563787469136674854) (lf 3490077) (lf 3490077))) (node (node (lf 28590255439909) (lf 8043618184630142189620) (lf 28590255439909) (lf 28590255439909)) (node (lf 57729259987013) (lf 1157560355305472038) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175161549) (lf 91264968343572) (lf 16175161549) (lf 16175161549)) (node (lf 3359103) (lf 1071964470836232242) (lf 3359103) (lf 3359103))) (node (node (lf 11611185293) (lf 9150512912042392404040) (lf 11611185293) (lf 11611185293)) (node (lf 131405532717199) (lf 134151224066130) (lf 131405532717199) (lf 131405532717199)) (node (lf 134706483601589) (lf 90165456699418) (lf 134706483601589) (lf 134706483601589)) (node (lf 9150296715071022415900) (lf 1098989367538106442) (lf 9150296715071022415900) (lf 9150296715071022415900))) (node (node (lf 65425170161715) (lf 134151224172660) (lf 65425170161715) (lf 65425170161715)) (node (lf 8120901657) (lf 7453376395475658784780) (lf 8120901657) (lf 8120901657)) (node (lf 139105067032763) (lf 1126035154961088538) (lf 139105067032763) (lf 139105067032763)) (lf 7600896314765679738910)))) (node (node (node (node (lf 11275534480) (lf 9372080983420424912926) (lf 11275534480) (lf 11275534480)) (node (lf 12416622761) (lf 1125988426924900364) (lf 12416622761) (lf 12416622761)) (node (lf 67626072629275) (lf 1107963581577723918) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980549821) (lf 9224137738959569895460) (lf 16980549821) (lf 16980549821))) (node (node (lf 1515673) (lf 7896026214343152943150) (lf 1515673) (lf 1515673)) (node (lf 499769) (lf 10805198874) (lf 499769) (lf 499769)) (node (lf 9445732885817342951584) (lf 909805195557945358) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3506497) (lf 8781541983078813581350) (lf 3506497) (lf 3506497))) (node (node (lf 12215238823) (lf 9371864823832450269238) (lf 12215238823) (lf 12215238823)) (node (lf 6040436811) (lf 111061479538738) (lf 6040436811) (lf 6040436811)) (node (lf 1957999) (lf 130849266090004) (lf 1957999) (lf 1957999)) (node (lf 7822230214356251344912) (lf 135247849734194) (lf 7822230214356251344912) (lf 7822230214356251344912))) (node (node (lf 7010555477762724118670) (lf 9371927886321861476428) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174948557) (lf 6272532573176966791180) (lf 16174948557) (lf 16174948557)) (node (lf 69277219209270) (lf 909820588183601178) (lf 69277219209270) (lf 69277219209270)) (lf 7527091322972686172188))) (node (node (node (lf 94568470151309) (lf 9297996775047603634216) (lf 94568470151309) (lf 94568470151309)) (node (lf 94905178124558541550600218) (lf 1157555955648282638) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369933) (lf 7231862345302922264590) (lf 8389369933) (lf 8389369933)) (node (lf 1056893) (lf 9076680879959936892964) (lf 1056893) (lf 1056893))) (node (node (lf 85837127663781805736280084) (lf 8855355985369596788782) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105529) (lf 882795697723179044) (lf 2105529) (lf 2105529)) (node (lf 66528037642313) (lf 93461307146260) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375457) (lf 7453367404769078444074) (lf 3375457) (lf 3375457))) (node (node (lf 15637881001) (lf 9372080996614564446262) (lf 15637881001) (lf 15637881001)) (node (lf 14832738507) (lf 1157552660737228868) (lf 14832738507) (lf 14832738507)) (node (lf 1144046262788145326) (lf 1098987168514752532) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 6862891440528599253016) (lf 1044942872669470788) (lf 6862891440528599253016) (lf 6862891440528599253016))) (node (node (lf 11879702673) (lf 9372081009808703979598) (lf 11879702673) (lf 11879702673)) (node (lf 102762974726248130400632852) (lf 1125976880844062732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 909834881834975258) (lf 2039929) (lf 2039929)) (lf 9371864809538799108124))) (node (node (node (lf 113261375783055) (lf 9371909852132142661672) (lf 113261375783055) (lf 113261375783055)) (node (lf 4094009373) (lf 108862456250388) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 9002758783581515202574) (lf 8523604055) (lf 8523604055)) (node (lf 3457297) (lf 1071946878650302500) (lf 3457297) (lf 3457297))) (node (node (lf 14966579343) (lf 9371909855430677545006) (lf 14966579343) (lf 14966579343)) (node (lf 125358554316997) (lf 1157532867514368038) (lf 125358554316997) (lf 125358554316997)) (node (lf 1117020815994978472) (lf 909817289648668692) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3424633) (lf 9076707904856236048426) (lf 3424633) (lf 3424633))) (node (node (lf 1417261) (lf 8855419042361449857082) (lf 1417261) (lf 1417261)) (node (lf 61028197523471) (lf 1157562556476244038) (lf 61028197523471) (lf 61028197523471)) (node (lf 2007157) (lf 1099009158747635732) (lf 2007157) (lf 2007157)) (node (lf 6346391615862070296604) (lf 1044943972181098566) (lf 6346391615862070296604) (lf 6346391615862070296604))) (node (node (lf 33538661720085) (lf 9298239996915272777818) (lf 33538661720085) (lf 33538661720085)) (node (lf 16577667287) (lf 9002776796880513089548) (lf 16577667287) (lf 16577667287)) (node (lf 9445854496202495295672) (lf 1098989367538040858) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 9371720695450234617886))) (node (node (node (lf 46182978256917) (lf 8043618180232095678508) (lf 46182978256917) (lf 46182978256917)) (node (lf 8523341883) (lf 137449758998548) (lf 8523341883) (lf 8523341883)) (node (lf 729169) (lf 1071934784022134798) (lf 729169) (lf 729169)) (node (lf 3424553) (lf 909818389160411174) (lf 3424553) (lf 3424553))) (node (node (lf 99517413531813) (lf 9150512901047276126260) (lf 99517413531813) (lf 99517413531813)) (node (lf 119310502125765) (lf 1157532867782803498) (lf 119310502125765) (lf 119310502125765)) (node (lf 15772262573) (lf 1125991174495322132) (lf 15772262573) (lf 15772262573)) (node (lf 3539327) (lf 909835981346619442) (lf 3539327) (lf 3539327))) (node (node (lf 61026184060971) (lf 8043744296414825070664) (lf 61026184060971) (lf 61026184060971)) (node (lf 8191291231262545068174) (lf 137449758998610) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664461525) (lf 1107975676205760538) (lf 139104664461525) (lf 139104664461525)) (node (lf 8043537106642709839900) (lf 1126034055449444434) (lf 8043537106642709839900) (lf 8043537106642709839900))) (node (node (lf 135802102669479) (lf 141296639623180) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384921) (lf 8560199054298754662412) (lf 14564384921) (lf 14564384921)) (node (lf 9372081034555501134010) (lf 7305658340891777351716) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 8855274911780210950174)))) (node (node (node (node (lf 109962438312080) (lf 8043564134837543878696) (lf 109962438312080) (lf 109962438312080)) (node (lf 1531963) (lf 1157515273717448718) (lf 1531963) (lf 1531963)) (node (lf 122060556427466) (lf 765690004797341710) (lf 122060556427466) (lf 122060556427466)) (node (lf 69827243729007) (lf 90165456814116) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 50029859676187) (lf 9371765740242601426990) (lf 50029859676187) (lf 50029859676187)) (node (lf 1056817) (lf 130852689133594) (lf 1056817) (lf 1056817)) (node (lf 16242262244) (lf 9224281842053018107918) (lf 16242262244) (lf 16242262244)) (node (lf 3424585) (lf 9002920926362240368678) (lf 3424585) (lf 3424585))) (node (node (lf 10920940896786848227364) (lf 9371873831031705026614) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 128657491853515) (lf 141302814277682) (lf 128657491853515) (lf 128657491853515)) (node (lf 69826438094895) (lf 891820483057057812) (lf 69826438094895) (lf 69826438094895)) (node (lf 9371765723749927010320) (lf 7453376426261984362564) (lf 9371765723749927010320) (lf 9371765723749927010320))) (node (node (lf 8781505959783715618958) (lf 9150539936938691559502) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 49483795300435) (lf 9002650696090946486284) (lf 49483795300435) (lf 49483795300435)) (node (lf 140204444672215) (lf 1098971775351734298) (lf 140204444672215) (lf 140204444672215)) (lf 9297978754052024352796))) (node (node (node (lf 918828892453732493) (lf 8855337967672552390696) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1126004373065261226) (lf 1157562552718147598) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14832853197) (lf 8560027918612425900046) (lf 14832853197) (lf 14832853197)) (node (lf 2105597) (lf 8560181053094384680996) (lf 2105597) (lf 2105597))) (node (node (lf 120957017759884) (lf 8043708253324154880046) (lf 120957017759884) (lf 120957017759884)) (node (lf 9445588753034933305504) (lf 90170758676516) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 65978214719560) (lf 111055640674324) (lf 65978214719560) (lf 65978214719560)) (node (lf 3490145) (lf 9002893906963499352106) (lf 3490145) (lf 3490145))) (node (node (lf 31888924573739) (lf 9298059835337991585850) (lf 31888924573739) (lf 31888924573739)) (node (lf 14832738501) (lf 1157560357318737988) (lf 14832738501) (lf 14832738501)) (node (lf 62129856913457) (lf 1044946171204288532) (lf 62129856913457) (lf 62129856913457)) (node (lf 8043492068447412797464) (lf 1126007667170099268) (lf 8043492068447412797464) (lf 8043492068447412797464))) (node (node (lf 16174686381) (lf 9150666041026793046100) (lf 16174686381) (lf 16174686381)) (node (lf 1098999269854716100) (lf 738667310205927436) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 66528306077785) (lf 1098986069003108378) (lf 66528306077785) (lf 66528306077785)) (lf 9150548916650155622428))) (node (node (node (lf 44531361898509) (lf 9298239969427482083368) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685107373) (lf 141300800765972) (lf 12685107373) (lf 12685107373)) (node (lf 14967070935) (lf 7231889366900686536718) (lf 14967070935) (lf 14967070935)) (node (lf 3408153) (lf 9003056033251550101540) (lf 3408153) (lf 3408153))) (node (node (lf 270365) (lf 9150666020136072118318) (lf 270365) (lf 270365)) (node (lf 5839118407) (lf 909818394999078950) (lf 5839118407) (lf 5839118407)) (node (lf 1925323) (lf 1098968476816801812) (lf 1925323) (lf 1925323)) (node (lf 3539321) (lf 1107978974741020714) (lf 3539321) (lf 3539321))) (node (node (lf 11068316686594672459788) (lf 9150666026733141884986) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 131405666967755) (lf 1157555959674814538) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727329169461) (lf 1126034055449444372) (lf 68727329169461) (lf 68727329169461)) (node (lf 6862900449926877265948) (lf 1126008766681727046) (lf 6862900449926877265948) (lf 6862900449926877265948))) (node (node (lf 103366442524836) (lf 9298276037806919712880) (lf 103366442524836) (lf 103366442524836)) (node (lf 1108007568621101254) (lf 909804095509250060) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 68727731871803) (lf 134148203888666) (lf 68727731871803) (lf 68727731871803)) (lf 9297942726354516951070))) (node (node (node (lf 12282224793) (lf 9371873825534146887724) (lf 12282224793) (lf 12282224793)) (node (lf 8523341871) (lf 91270269943834) (lf 8523341871) (lf 8523341871)) (node (lf 1827037) (lf 7453367389375915655182) (lf 1827037) (lf 1827037)) (node (lf 3506477) (lf 1107976775717503014) (lf 3506477) (lf 3506477))) (node (node (lf 125355869667493) (lf 9150548929844295155764) (lf 125355869667493) (lf 125355869667493)) (node (lf 128107668906183) (lf 141298653347882) (lf 128107668906183) (lf 128107668906183)) (node (lf 16980517037) (lf 909820588183601172) (lf 16980517037) (lf 16980517037)) (node (lf 6641530507245635469328) (lf 1098987168514752562) (lf 6641530507245635469328) (lf 6641530507245635469328))) (node (node (lf 61026049810447) (lf 9371909869724328706120) (lf 61026049810447) (lf 61026049810447)) (node (lf 7583965263) (lf 1157560359734657128) (lf 7583965263) (lf 7583965263)) (node (lf 9298276040563618382004) (lf 882796790993436698) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 8043555121041219354652)) (node (node (lf 1107989974287311014) (lf 882794047046451212) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711885001) (lf 1125976880844521484) (lf 16711885001) (lf 16711885001)) (node (lf 9372076526007534436538) (lf 8781397866791225835556) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 8043681222930297585694)))) (node (node (node (node (lf 42334217707533) (lf 9371729708147047514152) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638576115755) (lf 141296774037518) (lf 34638576115755) (lf 34638576115755)) (node (lf 137453853434058) (lf 909805195020681230) (lf 137453853434058) (lf 137453853434058)) (node (lf 115457138711701987074490430) (lf 1107975676205875236) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 49481915793435) (lf 8855274920576303972398) (lf 49481915793435) (lf 49481915793435)) (node (lf 1564833) (lf 135250735710234) (lf 1564833) (lf 1564833)) (node (lf 15638241445) (lf 1107963581578231822) (lf 15638241445) (lf 15638241445)) (node (lf 3391821) (lf 1098969576328806438) (lf 3391821) (lf 3391821))) (node (node (lf 128104447402149) (lf 9298122883533751631926) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249052440094493458444) (lf 141303753916466) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 140203907735727) (lf 1071964470836232212) (lf 140203907735727) (lf 140203907735727)) (node (lf 9371783738148436525072) (lf 9076689904751377694788) (lf 9371783738148436525072) (lf 9371783738148436525072))) (node (node (lf 3288703017) (lf 9298122896727891165262) (lf 3288703017) (lf 3288703017)) (node (lf 1744981) (lf 1098955282677137420) (lf 1744981) (lf 1744981)) (node (lf 140204310421687) (lf 111055640870938) (lf 140204310421687) (lf 140204310421687)) (lf 7600896313666168111132))) (node (node (node (lf 25840603766799) (lf 8855364989270316662824) (lf 25840603766799) (lf 25840603766799)) (node (lf 137451705688234) (lf 91270269943828) (lf 137451705688234) (lf 137451705688234)) (node (lf 16980353237) (lf 9224110705267177717774) (lf 16980353237) (lf 16980353237)) (node (lf 3449251) (lf 9224263839749136498724) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 9371873826633658515502) (lf 1302559) (lf 1302559)) (node (lf 5100863557) (lf 1098968479837356068) (lf 5100863557) (lf 5100863557)) (node (lf 136904835899561) (lf 134148203429908) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408241) (lf 891806190211219498) (lf 3408241) (lf 3408241))) (node (node (lf 3892690987) (lf 8043708259921224646714) (lf 3892690987) (lf 3892690987)) (node (lf 1695823) (lf 141300532396102) (lf 1695823) (lf 1695823)) (node (lf 13577380161131920359472) (lf 1126010965704917012) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 7822257240352062128152) (lf 9224444001326417690692) (lf 7822257240352062128152) (lf 7822257240352062128152))) (node (node (lf 3892740147) (lf 9372062998708729348180) (lf 3892740147) (lf 3892740147)) (node (lf 134155184283844) (lf 7453232280287582666764) (lf 134155184283844) (lf 134155184283844)) (node (lf 113643749955258445950812216) (lf 108857154650138) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 9371927859933582409756))) (node (node (node (lf 9731956877) (lf 9372080988917983051816) (lf 9731956877) (lf 9731956877)) (node (lf 12685058205) (lf 130852689133588) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 9002776797980024717326) (lf 17114587351) (lf 17114587351)) (node (lf 3522841) (lf 7231889380094826070054) (lf 3522841) (lf 3522841))) (node (node (lf 1319069) (lf 9372080992216517935150) (lf 1319069) (lf 1319069)) (node (lf 13826064583) (lf 1157552658723962918) (lf 13826064583) (lf 13826064583)) (node (lf 16040943787) (lf 91262820859924) (lf 16040943787) (lf 16040943787)) (node (lf 3441021) (lf 891820483057057842) (lf 3441021) (lf 3441021))) (node (node (lf 103915460059277) (lf 9372062984415078187066) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405532717255) (lf 1126010968322555978) (lf 131405532717255) (lf 131405532717255)) (node (lf 68177573347380) (lf 90163309215770) (lf 68177573347380) (lf 68177573347380)) (node (lf 7822131141761518780444) (lf 9076870049835984470086) (lf 7822131141761518780444) (lf 7822131141761518780444))) (node (node (lf 134153036538020) (lf 88520082333708) (lf 134153036538020) (lf 134153036538020)) (node (lf 8120901717) (lf 1125976880844259340) (lf 8120901717) (lf 8120901717)) (node (lf 68177976049722) (lf 1108013059601661978) (lf 68177976049722) (lf 68177976049722)) (lf 6863008537417445982238))) (node (node (node (lf 1761439) (lf 7600869301964008489006) (lf 1761439) (lf 1761439)) (node (lf 12819325087) (lf 10804936730) (lf 12819325087) (lf 12819325087)) (node (lf 1810641) (lf 9002893891570336563214) (lf 1810641) (lf 1810641)) (node (lf 3359031) (lf 882796791933206566) (lf 3359031) (lf 3359031))) (node (node (lf 3154452519) (lf 9150666023434607001652) (lf 3154452519) (lf 3154452519)) (node (lf 14027399365) (lf 1157559256062263338) (lf 14027399365) (lf 14027399365)) (node (lf 15369609389) (lf 1098971775351734292) (lf 15369609389) (lf 15369609389)) (node (lf 7822122127965194256400) (lf 1044946171204288562) (lf 7822122127965194256400) (lf 7822122127965194256400))) (node (node (lf 131403519221927) (lf 9298239987019668127816) (lf 131403519221927) (lf 131403519221927)) (node (lf 7583965257) (lf 1157562559160598638) (lf 7583965257) (lf 7583965257)) (node (lf 2023543) (lf 1044926379994693658) (lf 2023543) (lf 2023543)) (lf 8043564128240474112028)) (node (node (lf 8120639541) (lf 1157536164304470028) (lf 8120639541) (lf 8120639541)) (node (lf 52232909905995) (lf 765690004797292558) (lf 52232909905995) (lf 52232909905995)) (node (lf 14020102025499227619420) (lf 765702099962249252) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 9371873817837565493278))))))
set_option maxRecDepth 524288 in
private def p31787 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24a431c892d095e24342588825055e0aa4162886d8afa03bc0eb41a38c7218dc15782a9092212540d1901b03ae15d233acb7916aa10245b141a3855e0aa480e81a30a9e076a128c4d7092218ec31c86370916132c26480ef1fe614320d1c90b203a039431a863b125218dc497862b090200640b3886d034609440ab86750c821b8430384331ffa1e62485d01d09aa135c26c8495092218d431c892d0c7624a431b892f0c56122c24082b5055202f43cc843304a6181c36d863d0d7e409c2b9890b1fe6143448780ef06f620940d384b10a7d409e15482af03b5407624a84910c6a18e44968637125e120415a82a911c215d42a9901d14ca282c05e8799014a2a72485c63505420aa411b890b0c7224b431d8929121a13242579025962e2be41148b78a0470264810c5d71549407e331863d0cae023280ec491003218d431c892d0c7624a431b892f0c56121c240901b01ca059c436850d034609440ab83390cea0f04320891b0dc215442158606a03718d431c892d0c6e24bc15782a903c223842a98ac114ca072458e501989020ad415480bca02f199c32186e30c0d405615482a1104208e2809cb4f06862dfa808c63b0c6e134c281500f8452251a806c1d101d9402e0a7813aa01318ec31b84d90a05401e31a8461091d401626185ce8ef3401412382430ef140163ba82510f51400e14c85c11fca1a2a800cfe301653ffe150847901a11aa623a86a907613ff612f8ffb81be02e27fcc549092d3fde1f883ba9fd30e1c22c8ff11fd2123c1888ff587e20b3a4fbc9f713f20ada7f9c2c5087a0cf27f8c435086e0b3a7f7ca3d14760ada7f6c68905313fa61c38fe9091d3f767ee82989fd7151c2d34fe985de0dba7f3c6450d753f9631f86ce9fc711d433186dd0d6119ce36e86729fc300b405d46a98d621b7435446b78c861adc23a4fdf84a210bc0ab83210cee1a8e35c86a29fbb1a1c373c6e90dcd3f6e72a840b1c9519f636e867c955f2ac455782b69fb308ac7514fd7893a0b327eac4d50a153f4e26385ce9fa313542834fcf83660974077816a958b2b1456382b69f9b152c24b4fcb89c6125a7e4c0ef04ba07627e3c499092d290626a8496947f28fc52082b69f8b2bb457582b695932b2456582b69f8709ec11a4a459486291415b4fc189ca0c627dfc6210b591a0e37486828c3f18b430f4fbd8dba198a7ddc2990d861b143464fb782b600ba7d2c4a9092d3e6631d86370c6a26bc28989a8938f05cc0bc8a1a905b120423c84189057122c15a82b30056018a413c63b0c7220b441384af105525b631c84870902153c1e083ad12d9248619f830e923b02fc05048498c7618e442448219042136c31d86370c6a0aa41508921092614a429585ed0bde08d40c384791042120448e84169243208426d863b0c6a14a4150882109b618ec31b8635055224842f98235155a14aa490c821112e0d9c48ec35f1f35225e2408479082d212625984b5138d208631d86370c6a135441085f30bda124c2a4854b1092225c58e8b1516120e947dc8502912f0aa41508235042e247410b863b0c6e140c493831b112e3e547d68ab09093085c4248b15123b3e5c5b64917839603b244bcf99163921264248897163a07a45c14897912e07a455089171f522d7248bc40b1f49225e31c8635163e3ea448e839d0b0a161c4ea4849842e212415080fd055e07dc48b8897073a3ea40e0891d9622102c54049178c7218dc58f8b8315423ea45ae840b124624ac49248979f520aa415082350c7618dc31a891d1242160449489170a2a225c556c1410a0924761e1848b08f2211c1b6484996323e5c5be484785e60b82410c91d1f6e3eec2508b15161203f431c8637090e120415982af05520edc58e83a5094a126455681d9162e04c408988211092154c4234fbb9f6e24741fd84d5092e152458a8b1d1f662c227dcc31b05853ede2408479082e13542518fa98c7618dc7d44fb5865a0b3a7d9c3a50735249e31d8637124d3e9e052809e9227145c28989129f3f0f241ce492b8aa606fa493c15d0a0924762408479082e13547cf85490a9617ac48e8a9116d2249c0028b3e924f2db40f48b6501fa0a8415781f70566249c1b08197145605340bc8af7044e221a493cb6d03d203f415082af03ee0b7c49085b105f62d8a490c63b0c7218d449689270a22245248ec0fd05420abc0fb8493090211e420b83fb0c7618dc7d3892b16f6140c1888fb1170618ec31a848708f20f5c5a483c9123a248428889109f633df41ce4faf85ca0b7a495cfa701fa0a8415781f707f624aa7d6c3a5058524ae31c8637037a24ac1cd4fab844e07027d4c32b0a053e9e0f48b8307f63e961cd83a914d93e7e1fd84d50c7218dc31a85ef042e125c0e081e303d2169c5b68f9f07353e8e0e58fa1822603aa7cfc4a109462e0c1d28b36925715542ab892a9f3b02940374f9b800200145134f9997063e5e0f481c09f2b072c0df4f93839a06fa7c8c31b06193e3e2c388dc9f1b16144d64f8b86860c3a7c4cab502262d527c3cab102262cba7c2cac102262dd242ac63b0c7218d442e88550a26206a7c1c05f009d3e0608881049eff2a645ab840b16c921fe31c863710fe22ec2a988bc9efb0f0c1714f7b8c7618d40c2852a9ef305cc09f4f7795f205cc5b94f7586fe069c259853c9ee70acc15781070261) (ReplayFast.packedGroup 6 0xee44dd503181b240c280fc25320993fae33182af055204740eb495b8c7218d47f5468b8532022c34586598da2196233fc07d0cfe068a3c5c7c10866019480f903c8d971a2c14c467f8c6a18e431d89d90cfe161403f89c88cff198c07e86350c7218ec4ec86450e9208141f3863713b618ac24082b505520a843c580b90a9e1f042df843304a61b2c36686470c7a19fc36d81eb0c0609a42e8823912b5198e31d86350c722764331880d00fa01fc0d189c90b5616145508ae7163e208480a8b890456256a331c6350c7619143a4863913b208141f380d90cc618f432b808a8cc718dc31a863b13b60aa424082b501721f0412984330c8a1d243c5854f01b2006431584790cc61b6c0588603012e174420c89d08f1718dc31a863b13b618e44ec848709020ad415782a903b60eec05c890113761e2c2a98a64a0af1274264505581b2023402e86818cb21b4432646458c7618d431b89db0c7227643158071209e01d4039880d0f8227240d185ab07b616140fd827115422c7c04a892b12b616fc80a86d703d61914340505382ee2b82828c6e90cfd413e24082b5055202e27f1c0d7012e11347f180b0a09b18ac36d8606a0971ae432e419d833a14fa7bbd04720920b9c7bb8adea0932b5457881731689411e5778b3102e62b3a822c63b0c6a0634295504389a614a2820cb4316aa0d0c5b9503f83ea169a81ec253016526ae31d863506f60dd44d547998aa61e6281dc1ff0b85263631d86390c6e12842b984950a0920e631d8635107212bc4c648398c7618d441c8980925b18ec31c892c8d5f40d4357503988ea40de32c86d10d651906320864ea06b1ba4334503389a614aa818c08d205602ca816c22b0381262e08e898aa04b18e431a85470b4a3dee1e18398932718e431a899293cb18e431a82af054207dc2a3899387aa16924c8c39905aa0b024c7c4090739263625a8858931712a407c4839896220e24b1c63b0c6e0acc1548509094240240b5493d83ea16aa474c2af0552075a458c303059520ee31d8639024e132a3d7c6450ca51c8631c8637090e12041dc85768cdf137c7bd46438da6170a31fc49f0c7618e408f84ca84a307dc126c1e9034503ce31c8635132618ec4c8863705520a84284824d0f5e03cc2508503201213547e784cb107608dc2589025127903ce12686370c76142431a863913262654243848105660aa43218551131a03cc0b5900909460eda079c6350c72264c31b89950aa226343d7824d0c7614244c8862b05660a8407280ef02ba03cc41d85032022080c0d384b109aa094457c89e316e62de42fe81170cde18fc34586c1053214fc0ba8377070622c44c58721008e0652321c7af049a18dc31d85090c6a18e44c989910c8603bc079883b0962132c5ba47af849a18dc31d85090c6a18e44c98995132223a481785530c860574252901101f204745bd8aff0c6a0acc150819115c605cc45846438c6e18ec28482b3055205ac804849909462dd459a84af057d093631b863b0a1218d431c8993132a26443158481056a0aa400c8167205a190c4c788e9049a40bc5ba89e5095e12c44b1883b00161c840d4838300ba192c31e86db0c0e10cc3d7502f8c7618e431b84a10aea1254281498f803218dc31d850902ce40b40b1863509020ad4154902f0942140c26a84d7131e1ebe05c87aea05f18dc31d850902ce0abc15481e0a05b18e431a89930c6e265415782a90a9e154c0f088e8a057198c36e86568c8718dc31d850902c6006431a89910c56122c23c82b3054212b424c85032022135426b898f0f5e009c39080db03520e0c29f86c70c86194402c8039032a0dc445880431315263e31a8637132a18ac240847905520a8406b843304a6181c37186430cce02c411d841b127a02644c7450d8c821b0a284c50d09221422814c63b0c72132c00684c8a03b18ec31c8b75158204b426846998c7218d42d3457d8b860bac36986c50d3115de2be84930aed1e2e03480670f1524b624c84c892370ae41e0490d8c8a19c239ec4a7059d0ec602e864d0c7e196404541a38c6a18e44968637125e121c24083b10346128c24c84a116ea15441e0891a8347068c31a8639125a18ec31b84870902140c39e83df07c6246c48682c507713f862078b5292530364046482583520e0c29f4799849a181a39ec63b0c6e068c28185050c6a120415a82a9203a1cf47f087988e7b0ec431a8639125a18ec4948637125e18ac21982530c0e406c36d82930406081431e88250e7a1afc29f800d06fe243280ec6350c7224b431b892f090e12042a785510776246a80dc2530866170c303890f8d9a242e36e86da91c318e431d84ca90db2b3c0028b26876321b431a863b125218e449684af121a12c44128637125e18ac2438481055e0aa41d884a3094a0edc0ec891b001a23842a883df08561cf412681ff13ca181c03486e5011a1aae322865e876321b431a863b125218e449684af121a12c441281a30c6e24bc3158481056a0abc15485050a063f244708553049a242c15c8339058a246c1ef842b0c0e1b7c31f86ab076201ac05e8798921718d431c892d0c6e24bc470855316d2121c24083b7166a246c1d38a6490db18ec0d1863709421414485848709020ee431a8639125a18ec49484b1104a18dc15782a910d9242e31d86370346128428185050c6a)) (q (ReplayFast.packedGroup 6 0xdcc0cb86370c6a26bc01388df0a2a18dc31a89af0c76237c2978043145d16ee35c8650878f06a41c1805880ef01dc25684a10a9e18dc31a863913ba18ec31583c70b7a1d2c10283e70b861b3c36886c10b7612b401386370c6a18ac41287288b7b01dc25090288b77002c26541fb8c7207ea2bec6350c6e1d2c15a848709020aa405c87c300ce0ee44e043c78c7201dc25081fb8c76132203bc2a909020ad405c80770c6a18dc3e180d70c722774013848b090e07ec10283e7078e12bc258898710be0c1400580bb0e5200640d4838307610f1e31b86350c7227740fd83e7040a26ec3e141fb80ee18dc31a863913ba009c3a583c7001a217c25881fa878f18d431b80770c7227740138987095e07ee31b8635090e12041dc898b138101de31a86370f86035c2a7863913ba009c31582b90b7a261c1bf84af07c629745b1857d05d60a2c14981fb0406081434a869b0d2e24bc42f874b0dd21ae436880070cd21b54326872900f601dc2dd805d139a203c05283c7019116f631a86370f8618dc31a863913ba16f42dfc203040a217c006874a8b7b0bcc2a786370c6a18e44ee80270c5616f43a583e7139212c442f800b0e5206a41c189d90b7e276c4ca82c51382019c52d89ab14a5276e06b801d076127660138383035218dc31a863913ba0f9c06b86cf0daa1b4435c864d0cba0174046801d00ce265416289c0939318dc31a863913ba16f43a583e71377035c2a7862b0b861b5435c865d011516f617980d70942153c31b86350c722774013862b00120034394885f03520e0c2588b63168626ac5bb85bd0a8e1b3c2b986d1058a19344ca801d00b926ae31b8635090e11e42bf83c907ae27322bec37f095e0f8c2be498b94ba2cbc1d38b629303151c487c49b092d24060c180528f7f12542ba47838866405c81e476b8dc6199e35c86668d4f151c24b40bb85520a8405d82390cff152426a864486a7129c24b41438942050c24b40bb89020aa415a80bb0c6a0d4c2f8882d0cfe124c24a814b029a053c353831b10f21b340ae87828d9b1b343df87ab01361daa43cc2b51ffe012403f82e28f0718ec31c8aa514ea1e0c54a84c905ca0bc415f8a848f07009c31c86370c6a03a408884b10f1627742eb89d48d9b1e0c3fa809712a91a9e31d86370a0519fe1a984d90c89191e17982ca8c8b128424b45f18c6e18d42a484e30bdd0d4e240847906a6106431b86350a9213542f7435386a618dc31a85490be10d4e24082a9056a02ec31a848b05660a8448087cf12aa0d4c0318fff0e3e1fd404b89ef142a006c00e8041007e19fc07989450e4e05ac27784ff031e06544c5835f0c8a1b321a9c6350f9e255424082a9056a02ec4808353154a21e4546840915210d4e01c86350c6e2584129843312aa153c16880270c56243c5b886030816100436c8b610c8e0d84353894506ee0d4a487c40f081a2d4c43cc36109ae0c623e7c7cf10f208ac1168aec920318dc31a87c30f7e1eac2eb87cf10f32c141138b2290e3026c55248598c6e18d433547cf94fa2a941148a808cff18dc31a887b0f9e21e433f8870906318ec31b84a10a09203631d86370942136428247c19f7614fa3c5c0270c7218d44af84b110611e0e04c809510151c9e31a87270f051d26116813c8e4f18dc31a88df11aa408c45246db95be2ddc0f48b168d9b120424584a1067a01e617982cc804f18ec31a8481056a0aa40138079017a1f02344c2f3002119ae26a85f28c8b159c24b463d84a610cc301890f0b7d0f6e25582cc80f301e431e86db0c6e18d431d89db086618e44ec862b07b61e6448043db87b6153c81343db8c6a18ec31b89db086601e431e901e80f318d431d80d70c72276432b80790e92031e1f38205011501e636680270c6a18e431d89d90c5601d44e483db00f21c9c4d58007001221642688203140a29742e080a5018d01e631a86390c76276403a89c900f2080c322885880f318d431d8079120201d44e486cd055e18d431c863b13b20f6c31582a90f16076c2a785be8c8b18d431c863b13b20f6c358863713b610cc06b862b001a26041c0847508a201c440640798cd6195c31a863b01ae009c31c89d909160ad415986450e9226ec23383db139201e403d880d034609c4066803900c61c9c31a863b0c7227644dd83e313020f6c4e486570c8a1d240ff86890c6e276c12980d70c5601e403d880d034609c414c81a5001a21624ddc6350c7618e44ec86570c8a1d240ff863713b6154c366862b0f1616fa4d5c007001220e2063c6b10cd618dc31a863b13b610cc06b80270c722764315848b056a0acc2c281a300ee20342288475018e00e402b80630e4d1e2e31a86390c76276403a8073139216140d1464583fe035c1f380650111009e31b86350c76276c31c89d9003219143a480d907ce08140138901209e1e2a39ec0d90866019481e467f812e4082331ca950b622a82292c08105c5009e4dd8feb0c8a0abc154800f204e017c0eb84a71fd618d431d80f702b6009c41587c101e61cf42b386370c6a18ec4ed8253086619fc40686630c722764322874907ce0064315848108f20acc150810b092e065426e84db0a4a10544d58fe313a126ee7f586350c7618e44ec86450e9208141f380190c6e276c2438481055e0aa4007902703ae12a407b80270f8210cc129903100ce) (ReplayFast.packedGroup 6 0x20e442e48b78c2e146a34ac6390c6a1a52453c63b0c7222ec45c84af114d223e4d0851313351a5634a88b70b06160444748b78c6a18e434a81a30b0a233a458c2af054207dc36d81a2909b12bc426487b938617544e248718b0e178242bc9d710ae12d44bf48638c6e068c48385d3121121862ec85d7000d217e3fe89a50baa268a3ffd00b0a091ff631b8635127e25142e989428fa7001457446af90c614444304045856600e41508195060e120423c82a90476106c3578045113224fc0bb86e8808b0c1c240847908360ad401c8fff06961ba43f6804511391abe183848108f2106c15a80391ffe18dc31a86d502ee0d2c35788bf117a22dc2ea88708f870c6c18545178a2e145401346e99532103c5bf46d5953208b45bf46d3823a2b82367c0210e01010e02080430fa91abe31d86350ffe1ff428987d28adf229c4b4851312c9023606b8067040202322b1c5630ade125a34ec1b500c51a564498f8f119519c61c68437091d14f6319853c8cd315c421f86128cbf18dc108856b0b9502f606f80bc8cbb094c302465b8a962902329c49d1161194625182ca8c9f128c167464389a614c22dfc4750d5e03322dec0d7048a0264057457d81ae093c00d80b2834f072c0e88d06811308141f38475206e0222003c6370c6a0ad424082a9000e02e43e140778a9617ba003c00700ee18dc31a848709020abc15483c11382069c03585bc8a732dcc0b98ade83f70c0c26441a780ee18dc31a863913ba0abc1548a650a7227042aa85bc800f001c1818007093a07ea003c007007201dc31b86350c72277401382af055214e44e083df0afa12bc258898710be002c00681a70e521d2c06d838300b6081432786c50cb6023403485bd83b624122bec6350c6e14e44e0863913ba01dc5ba8555204e241229cc077090e12041dd452f89460b321d5c18302990dde44b8858869b18ec31c82f120ad031e0b5833d0a11001e00383ab05f60eac1bb800700ee18dc31a863913ba009c2438481055e0aa40f0834d120a12c442f82f3001a031c1e0874b00d227021d5c3770c6e18d431c89dd004e261c25783ab069b01dc5ba8abb0c6e18d415782a906990eae01386370c6a261c1bf863913ba0f8c00382d1095e0ba434d86b90daa0ddc03b863b0c560abc15484c9093a07841d5903b120911be26c83b1894a249a1bbc0e5000e01dc31b86350c722774013848709020ddc394846f130e12bc80e83b109a30eec1ed446f80ee18dc31a863913ba009c17982fb00160ec442f84b116e90dde00380770c6e18d431c89dd004e0ad4243848105520ddc05e87c308de0bcc17d83c1076227045ba8a65141601ac258801b120a217c077887a88df18dc31a80270706001c168863913ba18ac4c384af07c60ba434d86b90d8e20921bbc027070606a406d800705a218dc31a863913ba006402e86530d261a741bb8987095e0f8c1744377800e01dc31b86350c722774013848709020bcc17d83c113820ddc1d88b750962217c006857c876318dc31a8077090e12041e089c106ee0ea429c8b2c86ef299452683a514b500261968030800f18dc31a863913ba009c00384af0962261c42f81a7001a002c3a5872901b208141f38383076218d431b80270c72277400384af130e12c442f800b0e5200343a581a7056a1204154801900120474297850f06ee02f43e1801b00ca21ec077890486ef009c1c186370c6a18e44ee874b07ce081406c862b011a197435c86c70a75002600c80270c6a18dc31c89dd000e12bc4c384b110be00343a58009018f01dc31b8635055e0aa453281e1147a24140e58a48801301dc31b8635056a120415782a9017a07843e180651209001e31b86350c72277400385bf000e069c0638303001218d431b846f0d861b14369863913ba18ac1bb885f001a04b43a583e70756170a237c0270c5614fa1bbc111040718ec31c8499099500a6033842d2061002603b86370c6a18e44ee8027056a122c2438481056611bc236838306f61ca44ca80630016002401580290032217c3a5887b0f86080c127903100ce16f2063c007034e009c31b86350c560ad4245848708f20acc51683051686190c063853d07060ddc1bd8729135e2654031832d06dd031e003807716ea069c31b86350c72277415782a90d861b2436286930ce2031c3a5800d10be080c08b80e5069b29740f081d11209031e32d89e30c6e18d431c80c713b9069e01386370c6a069c0d4885f00161ca2003c0770c6e18d431c89dd004e18ac4c3837f07c60d343a584d116ea28b45a18a5d0a720bac34d86b90d8e190c29e8f750352217c00387288c8718dc31a848b08f2143c1a78373135d14e603b86370c6a121c24082b9075a16f2268c6350c6e0d343a5863913ba261c1f1802706fe01dc31d862b055e0aa42688127025a001c0f08729120a06a40ff852f0a1e14f426486c3093a1b141d586428a5f122c23c82b3054214ba1a6c92d06990eae03b86370c6a18e44ee848709020abc15481e1078224142aa89c0869b18dc31a863913ba18ac102898707c60364045865d0d72009c1bf865f0d261a7417486bb0d8e122c23c8a2d075611d41a689af06e6143c29c43ab804e18dc31a898706fe18e44ee83e301b20814045865f0d261a7417582b90c56197435c86d50b8601dc2438481075616f61e089c08a5f))) (q (q (ReplayFast.packedGroup 6 0x213405c87b70762255c41e89d708f2121c1eb89db09ca0c5418c82b50916121c1598911116a0c14163832d092e018c2f58073001e041c0a6483d907a2dfa3dbc0b9147e255a05cc479109a1394484848b06e6255c0c189c9029a078c10b80b903822c5a05cc84d09ca121c23c83d7091624241b98957149a060c0a687b70bd60c5c2a489c903c6085c0a4899d13ea0f240f1807d009600ac05c47b792122134272847909160dcc4ab89c903c6060c0a68217149a052431b86350bda0fec4fa87b711560e745b149f583822c7a3dbc21703c6121c23c83d700fa012c02f814314ea02e60e082a9056a120405c8639163a2a0452489f50b6202943db4a4d830626a40a64957890e11e41eb884d09ca0ec40738ae715d225144ab85490c8920f651b834f107922d6488863b0c7220cc4b48107111e229c2c088b492e7000c51b484d9212039c48a8973149a27644268b6d16ba2a8453ec40b061d21361d8848b121211e41b680e7122a25cc52689d9107a18d427186370902105c2f684930be6085c24383d71222078c4268a75879226760e08b14909b18ec31b8aad111d20f6243847907ae18ec31c8b8916f22134488899d111e266c258810710792936245890908f20db451f497392123dfc4b949158916242423c836d090e0abc1508ae115ce2b641a181f707ae244648a86390c6a24424b4c6390c6a009c4d684af12d128fe0c189c9147b01f40294a1f800628b250ac4d902c6052a4ecc81b068628a21d8c4d913b21744484848b090211e450a83b1139a05340c18373109f106418c43b1890e11e41eb80e705660abc56f8ae7128a185c42783b1026128564ec85d105520a844f7c23910bd276e0018a34929b120423c85d1082a121c1eb894515b20d0c4a649d98ba2039c4848ae109b226a40a6818313af000c51749c98306043a073c9d701ce124c31c8635000a27242d385a503c60f0c5868b3f139f0704430839c93932d0c4848b4501ce124407e848b090e0acc1578b4b0c2e0ec42518131060a20e2413c4b3104d039e4e489cf09ca125c2a3800516862d2458690150296053c1d88ab30226039a4e7c9cf13af00144108b4e80ef18dc31a8076939f13640028b3b01fa2cfc2048b4312122d1424084790ba21054245836d05660abc4e687fd12de14441d8813110a527362e889a985520a8411c485f890211e42e88415091624241b687fd06862c4424084790ba2105431a8975151a25bc115851112a91ff63fe886110bd2506013863b0c6e250242fc6370c6a217a4a0c9410baa26a24e5cb1903d22df24e4c0fd121220840028986938b000c50c49c38c7218dc24084791042405420c8005169e2c345448b49167e2706115840d12a224ac4a9499f959a2b7453c8adf0c7218dc2458487090211e415482a104722ba420c822b081a0c5c4b7895112a612bc495893115c60c1416382c50a8e15ca073c1cb01cd242633786350c76137c2958187121200044cf42c78916121c163830492f32bc457c82e715dd245631c8635122a3e340d149158b02161c48a49678c7218dc4c185d312f125962d8858c906718ec4198967096a12c44b249678c7618e44d384b312cd26c62a888c6902718ec31c8813117612c445c4843804e26b42588842934301d4008499980e6003a488c9111341212e4258b7c902318e440848338c7618e4419497780720a84159819708f2122c1b9848707ae261c48f834f111d21264248b00909b2d3c4268b88928b26c457348ab96862ddc1e48b62903726644bb8b4490232514455881b095e20424ddc9bb02e205e457d49bba0a62b2a4d8cad507922b72424caf707922bc241ac639109220d24cfc00315a9255e2438481077618e415982af05520a8456f8add15c6255c51f499986960d3c59d484d87922dc2425cb4507922d92424c639109621244264977868a2d5a4b9cb7d168a3e7c5b24835909625cc258883492eb25d47f08a9092eb10342048a8c90a718e431a802713aa12c44294925890211e420d48cb919628da431c86310c218dc0d188630baa2492491c2a1055e07dc5bf8ae116fa2c645ab81e916ca068c31c8409124616041ce496f8c7618dc01389cf0baa253a2b7c63b0c6a15ba4a6c6370c6a267c4d085d31331252e31b863512ee25bc2e9897490f718dc31a887b10c225342e9894a935f185c2f049ab881e0c3a43dc6370c6a21ec4a44995881a0e724a2c63b0c72251248fc2a1055e07dc31b8b7f15c22df458c8b6503d20f240d1891f1317174c1ce498785420abc0fb8b45169e2d2c56a88c9161925fe4d688bb116b144c4d3488f8c7618d444788b492e3054c09e49119222160c4ce4957875216c44d8484b8c76212a499c16d027d217641c863b0c72215c2ea882712ae12d449948578c7618e431b88569097212c4248970907318e431a8027107221742598984902b18ec31c8814915712c425988aa903b001456f48178c6e18d440f881d0ba6205a4a2c8d7103212d445448cb85420abc0fb8a2f143228d450f88c98c2e0932427c6390c6a009c4e584b1109d20564658815096223224a1c5170c7618d44a08513128924be0f181c0924f00145a149099f362862128cb0105660a8415782a9159209447e24905907e2d12467c6370c6a22fc45e88418ba60c3a41fc00515c120ce41f8841095e20ca42ec6390c6a) (ReplayFast.packedGroup 6 0x41b4505816320860652837c31b20de2d6c838c4d7062941be072863b0c6e0c6c284814f20da282c0b18aff00be003c03d89f4a0db18ec31b831b0a120acc1548019063a05ac59a84a3201141ae2938628a0d308342e64a25832606540d6810c850b0a140684a219442289424750678b6212e281bc16d026a40da832c4ab20a603da831c2e505c141864858feca0bf078c086505d800a3b7a4c3c9870279416e12e81ab056d280e0028f4e9403280c50082b6a0b32a4454782b6820b07a4082505783d206f22adc5b10ab53dd67f58f74a0a7053c09e504d867e3e0a824c38905bd40fe08f810a94a7102c529503d873240ee17283c305c140de497810e9faf0c0c7eb5029800630ba813c20d0b95408e0f48faaa043001471a493d85ca24f2097c12f0b95407e26d890ea03b04940f6810ca0370d0c185501789b60d4a487c549121d40560e481bea00b0e7c1cd5001840a1a427ffc2ed05bd3fce0bb813a8ca70c6c3294feb8636191a7f3c34305b13f8e17d82de9fc319b414c4fd385f60b827e4c2f105c13eee26684c904260fb42e54fa9893a125a7d2c0051b813e660b8813a9f1f070c07d4f8d80be004a7bfc40b061a0e6c7bbc31b073e25ca7bac30b167f0cfc578c2f305bd2bb60f1811102192b2e2d8855c9533047407b4a9588160c32546c1cd03792a2625580fa950b178c24b4a8182fe04640854a79823a042a49ec93d05bd29d608880e894a72444526c30f0786255a524c40b12420b7a51fc18d021528d61b582de945707240de4a1f87520e624fac10f13df05b409d49db83c6276609f89d782da043a4e7c3a7073127160e581bc938703a409d8111138305b408543538a920d4a4cfc227133b06fc09e81c3130f053c07d4979874a0e624bbc217027d25ce25582ce92af0cfc171494d8b620ea42ae493d867e0c2a48fc557037d24562a48fa49223102c1ce49098a76143435948c981ae4002022c133008918f6317863c81130364044478381ae1e0a424c0b91eed1e66317901a8dbb143c4ec402987c200a2368c0b912f11b1605c8848811b0f84046465d8c5e197235dc6310f311ae605c9048833b18cc0ce46b58c724012349c6391fa5170e31885c28b8318c42e040b181ae02c2057c0d7015d02ce06b80b28c3718b430d461d8c5a1872300c62f0c01017606d805c80b3036c02c453f8c6614fa043c0d9010d022e06c808a8c0718bc30146078c5e181a2ffc62f0bfd181631786048a7718cc29d46798d2619e234dc6b90d3519b635c866c8d431b14350467b8d8a19ea34bc6d10d2d1a7e36e869e88eb1aec23a46b38d6a11d2358c6b308e91a3e358847485331a3c14c468d8d1a0a62064c0d50191032e06a80ca80b7036c02d40cd81aa0332334c6370cd11a76071869c878f036c1e345bd884e16f2412c63310490e361c68ff2916b083c7e448ab8a2e3e62031c0e300c502de06f80b6816b037c05a45458c76151243dc4d71f51173e31c85ce8c5318d431445cd8c7217322e5c6390b95172631c85c881a3037406846278c6a189a312c6350c49188e31a86228c2718dc309487188763ff242fc0b915e11a4614c84751fce1a42343c6870531213e14c86930d211ff602f80328be30dac17143b1838221c41ce419980be012a0c9c193053a066205cc0b90762138c2f8854b1f8d17c605c85f30be11f4e093810a8be30ec42f8882115a917c62f883b1017220844a28add0fa60fec1ce47d389c618ec31c86370c6a17b47e08493067e132417282d88be3001448a43b1817217cc1d885f115aa1f4c27280b91302270a3e9c3b1169e2cfc484848b090211e41b68b3b082a10245a78909168a2b5458690150ffa25bc5448511045617822f8c0b90be624244c383b18be218e424a86350762169404085a6876317c405c84911076121c23c83d7090217c42728415091624241b683b08be317c43e980b903ea206a3e9c7d30be202e44c086390c6e120423c82a90542106411c800515ba2b3457189c114f1213611c814c8d870e0c23a86b50d8a1b0c412481b824e04322f8c0b90be217ce24c883a8be324242f988cb0be225da2f9ca4d0fa60a84243847907ae12041548419047221ec2f8c00512890ec648f87d305420abc0fb894d07620d0c5ae88c916210ec680a87fc81cf2d741e48b528173136407380b915aa18e431a884d0762152c81f43b1909a02e41d88a2708f2122c4848373167e2c342438b4b07ae17cc18c83fb15120e6c40d82170be22d241d48a52903706fc04f806b14a517ce31b86351676206c48881e30382085c2f983fb061d213605c83b1144e11e4245890906e62cfc2408b4f109e2cec40d883d88120c3a1d8c4d901ce02e456a89c903c62c341d582b5842e070205cc0b901ce18e431b8635056a138c2a585ed0b4e16941fd83c303ea0e7456e42b5817218e431a83b1092a13942d381f505690ec605c86390c6a0ec441e884d11560f0c0fa85a7021e124c4b98479091624241b9885f06320fec001839d1455217e31d8637155a217a455c83d017218e431a893c909b24241d889d6907b0ec407389c4876302e416383b10172039c4cf47b78c7218d42d381e3139d0ec605c82b5058f07d44e442b59212039c15482a115c227bc57440b98f6e287c484884d09ca02e418c83fb0f6e275c15a834f14563e7c51a42b59212)) (q (ReplayFast.packedGroup 6 0x2e431d863705660aa41bf803d09aa140c282833902d6125c2a583d7111e1b140b98a79128900f61bf848b206611e407f836d033a02e431c8635017a2be4582803d01b6210a01ecb050ade18d400580db0e4a00f40278a1a81b70aa41508513128102f61bf8173091640cc23c80ff06da22ac0ce856f0d7218e431a80bd021614e45748841108502f60bb816f02ea122c819847901fe0db445582b9017218d4005800d07c621040138725017a0e0c00c833900b603cc325842f0d3e0c8205ec6390c6a18ac24082a9004e26b4392874701b60e0c02d82050b760a6412980bd0f650f8e0b981770c6a0acc1548875146e2ba42898f83023a28440b58ac702a621da1bfc6b9091640cc23c80ff06da06742b780b90c7618e431b86350c5622fc45c88bd11760dfc40985350a6e002c006870b0e76036c10283e3103a2d3c43f8899048e09bc14c85bb0006016a43fc2a9054208ea40ec637117a18d445f82a90542175411d889887c7122c819847901fe0db425180b90c7618dc26a88490a0614141a98aff06723f3c43f437f891640cc23c80ff06da1ae425180b906fd067635c84a301fe122c819847906da02e417288d706860674453837f95f2233c4248b78833b235c1a186b90572122c819847901fe0db405c88ab103a2be429c810b033a009c4768968833b18e431a837f0a2606744d686c707c61a6c175496996f20aa41508940903b122c819847901fe0db445588d706860b9435c80b9103a25a428988ed108221d631d82b305522c140bb8173146e2ba47c1811d142205ac563815310e923b631c863b134e128c05c8637090e11e426a85030a0a0d4c24b83390a963f3c1eb88ed1336154c2c08b8291af0b9435c84a3091640cc23c80ff06da18ec31c8b4311ae229c4b48513134e2acc26a8353092e2d242a585b116952ace05c82a905422d3c4a0c2371281235e42f863b0c6e145c41984af004e23644248b4f115f175409f48498c7618dc26a87fe9067145c31d86390c6a235c28888dc8d73122c819847901fe0db424383050d7215bc4198b5516760b9c59448338d72121c2458305206611e407f836d0ade1b4431d863710660c6c284814f115e0d0c4248b2f063a27dc7c1907d02752126243848b060a40cc23c80ff06da1ae42b780b9103a229c424907920f922be243848b060a40cc23c80ff06da1ae42b78b43164e41ec453831d069627dc7c18a269067121c2458305206611e407f836d0d7215bc368863b0c6e18d441988af09aa2acc7c1907d027e04ec10b814f0bde124c282507d890e122c182903308f203fc1b686b90ade1b44240817720f628841738a2c95671ae4245903308f203fc1b6863b0c6e120419e8ab320e7129428148af969e2ce41738b789067122c819847901fe0db435c863b090241cc419907b119e0d2c5138f83067a03cc28888aea0f7121c2458305206611e407f836d0d722d0c40e856f0da202e40bb8849144e41e608e90789067121c2458305206611e407f836d0d7215bc36880b906860b9c4678539106605dc08e8a2d20f33e0c0635073a0362c9a35cc0ff20662cc45ab8b4516e60b9c35c8abd057e18ec31b831b063a14240b38a068d7340cc5988b4505ce41cc35c8b7b20ea1efe31d86390c6e03a4075814f03861efc282507389422dec35cc2c1075a2982063c63b0c6e122c24082b30552031a07fc0b9206618ec31b82b3055220dc43d80ff0d721294454816b0a120c6c5599072a0eb044c088810b15c12ace15480b9056605ac243848b060a18ec31a856f0da227dc4fd815310cb2414357c6af10c927ee15982af05520a8455d8aaf05ce2aca4fbc2b3055e0aa41508a0513f60b9c4fb49058a2e18ec31a88750a2621da454c4d706660c52419c10b10911ae643d80ff090e122c41b830509ae40cc31d86370a0a140c0a7831b06661ae4839856f02162124827481d9022145c41946b9855202e4159816b029e1ae22b7c63b0c6a15bc28b88a90a2222b235cc11d0d72241440e504f817204ec5778f858da20afa43dc4d7017218ec31c863705660aa424c85050a06132c199812d02d503fe23c848b20660dcc41b80b9209e03fc088887b094a3e1483a89fb156641dc42f5075a0ea2be45029077157541d615982af05520a8483a907920da27da83cd06d15de41de0a980e8a0eb0acc15782a9054241b45574f8586663e12839cb31168a41b45b9487b855202e431d863709ae14141598503066605ac819883701fe053c827887b120b0474482492784520702482c9050d73217c35c813a920b24141738005159d241600282bf159d21ee05c84d70c6e18ec2818333106e2d0c28280ff05520acc0b5811d103920de251887a81ff40cc08580ff120a41cc493848709160c1431d881110722124289883681ff41cc493848709160c1407f8810a0e7042c8278acf15be2b54836c2e7057d413e23c848b2066413c1b950338c7618d4819504f817218ec31b831b0a120acc15484d70a0612940b58f8580be413c018499981ca04447c28ae3021a042c8369073008e2662839c10b02da043431d86370636142424582b3054241cc5ad835f032a058c34e8998a0e718ec31b831b0a12053c2458479060e0dc4337813b15fd41be2078a9ca0db04440728f8515c6042c31d86370636142431a82b305420b8c837907116b6) (ReplayFast.packedGroup 6 0x2de2101c63b0c7220e428989b7108a12d44b541ff96c60e945ba41a39232144c446402b8c7618dc24984950a0618d415482a10056080c23781ff03460c4411a866a8347080c237884b034603fc15482a1046a120415c8487076e1d1c2a683df113115362a683a515ee2c541138a908e8f18ec31a88c711821444459454d95fe2c741138a9c83ff080c237884b092618dc31d84950a0600ac19981a30572141401e8487090220fc45a854d0afe0edc0ff863d87aa0b8a1efc63b0c6a1d1c45241ff85520a8411b86390c6e0c4480c87270f9e227443e889b114622843bd81ff0aaa0f7c2e9863c907f080c0d1883e90ef0f54170483f89260abc15481db01f1080e42584930c6e18ec24a850300560ccc282803d05660aa4150816b029a21dc41f82030472043c24a814d0a9620842f58ae715be3f0434a82db102121de15484930c6e18ec24a850300560ccc28282b3110e05aa425c4930c6e18ec24a850300560ccc07f8505007a0aa4150884b10ea21dc42682b3055205ac08e86b8914f16842a64877807a00ac24986370c7612542818333109621d428282b30552152c43b810f110e04740b5488783c6068c24986370c7612542818505063605744438ac1111f2c745158a64910f3eb458a8ab91456296a43bc0ff0c7618dc24984950a0a00f415782a103ee1ae40ae883e90eb0d84027c04f00160b7a425c0ff0a2e00ac0d1863b0c6e124c24a8505007a40cc101810b1096152c43a882109020ae424383b70c722b7c5738ae315ba28642d883a506c2265a43ac4810572121c1db8639055e0aa44dd817902ba2b345538adf15ce2b8c56e81d910cb072c2d883a511e9212e08584930c6e18ec24a850300560ccc28282b305520a84425884d02d51b760f186dc909703fc24a803d08de1ae41b08843905a0c6241fc10f0c7618e415982af0262207617d84c8902f230c462855311011ece5b6861716e11ae615982af05520a844e386b915911cee57f817714651c865828617160100ae819803d0572124c31b863b092a140c2458481067a141401587210e751d1e288889e8e4318e431a848b08f20f542d582e300fa1c8239dc2b9092618dc31d84950a06122c240833d0a0a058c0d182a905421534392c23506ed068e15c863b0c6e124c24a85050a06122c24081a3067a059c36d472180960dc20d1c5470a9203fc24986370c761254281803d0666068c5b6872516e1068e15c81a30db70abc15481d70e41068e24986370c76125428183330a8e152407f8505007a40cc23781a301761b6c17183c3139e29c430b8a6c8db70ae453c89e505520a8411b848709020d8446589bb0e76204416d869517122c7c5808a6d077208a41d3889a83470ae40a786db034618fc05d8b790c2e2dda0d1c2a9054208dc31b89e503461d1c44388950baa04ec5824747834618ec4dd891306c2232a36dc1e3021e1b6c470873b81de1c82392c617017503fe81984930c6e18ec24a850301fe2d5c41b831b16ca2cc439283a714c11c961618b308e17080c5b946eb95c2078c31c863513961b761ea85aa8da718e431b863511aa234446985f38baa24aa07fc0ff2066122c183847906e200f42f982de81ff0c1c07f833f0c7618dc24984950f86140a357c08105c117ce24986370c761254281831b007a40cc17282f3057e2cc21f1c10f0216002c041805081ff00f416f84930c6e18ec24a850305e6122c2408f83067900f601e9033168a17cc41f403d807a126431d8639099203fc1f183030d5d1ae60bb817314311abe31c863b0932132c05c812d018d0f8e07f848b206611e41b68f831f3600f424c85f3091640cc23c80ff06da3e0c1f180b905660abc15482a115aa2b241a18a1902ee233c4248ae88be717cc01e43e381fe00f459d8499000a20ec56c437f8c7618d4432403d81fe40cc05c863b0c6e0acc15486b9094600f45798b5707c60dfc282814f02d629e456c856f82e604ea1bfc0b9007a03fc8198b5715e6122c23c836d05520a8426a86d309de0dfc4828135046e250a1bfc0ff017200f426a8b6115e640cc5ab8b55091611e41b6863b0c6e0dfc2b788a7106612bc01388af11b10dfe07f848b206611e41b686b9094600f45ab83e313fe1b4c27786af09aa002c027837e8d5f02e4579863b0c6a042c07b8ad9156a05cc0a986ae8da703fc05c803d07c62cec36e810b0da51b7615482b30c7618dc284816b023a1b4e0028ad886ff2d8405c8af306fe2cea1f1d03301fe02e435c803d16ae2bcc59d84a3091611e41b6863b0c6e0ce428184d516c23e0c1bfca290dba05dc40e419d957a03ce0a989c281b70c6c28440bd8a1a1baa01ed033007a1ae407f80db145e02e457d848b08f20db405e804481b740cc01e86b9091611e407f836d1f06122c819847901fe0db4029804f01722bec58c80bd16fe08a406d849500fa249431c8635021e169c49140db96320acc05c8afb094618ec31b848709020aa4282849702d6070483286d30016272c2978547077502f605c8afb094618ec31b863509aa141424b814f0a962d94425839d027a0fec10b866a807b1ae407f848b206611e41b6819d0ade00f41a590410a2e0d0c4198a27009e002c05e901310be02e431d82a90542249440b8237161a12c4114889e817b217c2518848807b122c243903308f203fc1b686b90946)))) (q (q (q (ReplayFast.packedGroup 6 0x5211dc07f00a5001e31a86370056001c26a802d912e17b2003c03d0c7618e400384991039001e1a6802d158e2c1411d802b007a18ec31c863505660abc5bc800715d204c40b981131022206442a881f0a22204c16d85a5102a16045c44007847600b40038b39069a2b1c5b08b050c7618dc085811107c612845c289c3029e03ac1ef850887c7001c1a6802d16722b1c5b08b050476042c088863b0c6e270c0a780eb0f7e14245c283df86360c2c161855510650d3653c802d04761294015849709aa2c140038b610c7618dc245848115d205cc09d814f0a120c6c19e80010616413451b42518c7618dc187830d0a2e036a11dc02d005640cc31b863516ae2bec5bf84d50bde17b410b83fb0475093625284968477414c31d863703473e442844045a066044483a870a805b40cc0168045067e2d5c57d85d10c6e18d415482a10daa1ba411d889712aa21044a94045a06617440168afb16ae068c0228a2e834700f40d182e307c60b7a041c08300a5068e2e8848108f2106c016903315f640cc5ab85d1069a248a06dc13b029e036a0bac90b0d1d00b62e8817503461c8401641a382ea2bcc01586390c6a16941bd8af682eb174415482a1046e00ac0ba8403163e2d7411481a307bd05d630b802d8ba20aa415082370c6a120423c84150f9e25d44aa4007855e0a842d0857f0b6a05d40f181f7021600b430b8007049a2bfc4938b1c849b128c015803d0c7618e431b8575017623a407783390a1105d62da803d0056128c24b84d505520a8411b9033090211e408781750dd6105443141758b4216d4126857f007a00ac25184970c2e09443d9851702e605d22dac03d0056128c24b84d50b69001e2d0857f000d16d67ba8b608b4300f401584a3092e13542d089931711168601584a3092e135415482a1046e40cc2d08b7d163e2d7458082290b6a078c0878ae702e60f7e1ef816e8b6b16845808927163d168601586390c6a16941e185a115e6263c57b45a18056100e34c81e3069a249c588434d80561a6431a86390b4a0f0c0f1898f124e2c52126c03d0056128c24b84d505520a8411b834d0c7218d45aa8af916f209345bb85a516c60dee1e1898e849b00f41a68b1716f208a45aa903316e618d430b88a50347145c0b7417589aa0acc15782a905422ba456c816f159103fe419863b0c7218d44bf402da06600ac01e84a3092e13545ab8afb16fe2cfc0b74007807a00ac251849709aa0d34016800716ba03fc5b04007807a00ac251849709aa001c5c485b110663fac18540078c7618dc07f89e9160205bc28b8833068e04fc2dc85b70446001c2ea851111b1001e3158027000e14dc29a85fb0bfa1a420b7c63b0c6e0c2c187831b10c2414c28440ff8b62185c2c5402d8c56278c5aa8af916ee2de430b8027000e17ec2fe858b0b1e16d42d983c312ae0c2c18788b706f6100c0ba816f0d2100ae01e802b03460932015c0ff005a145c015863b0c6e124c24a8503063616841858b288b4300f4126810b022200b401580ff0c7618dc24984950a0a053c2458487090211e443a8a2102ee2bbc0ae80e915610936016802b092a40cc15482a1049a411c56788211099093624986370c761254281832b01fe00b428b831b0b4200f41a680ff005a05cc24986370c761254281832b049a18ec31b8493092a14140a78af302ba3e240748ab4849b124c31b863b092a093428145a186162b622a6c40b1549068e0d1810e849b03fc01685170f85068e17986ae805b00f40d1810f0d5e00b4179803c805b00f40d1810f03c6042c01580ff0c7618dc24984950a0a140c31c8487090200b41268b350b422cdc2a688db076e22d446185571105168659a8637090e12042a585a1165a0edc59c8b0905c6211418886d30ba623341ca88c48a9b093459a85b1165e18fc58489c5156109362a485471672185c59b402d807a068c085802b0c7618dc24984950a0a140c31c8635090211e415482a1000e23741268b350a9202ec0b18333005a08dc20a8726849b153c2a988b51109068e01584930c6e18ec24a85030c7218d424384810346001c46e854d049a151c3a3803d0c6a120423c832b069a105446a86750f6718e431a88dd0f66009a126c6390c6a068c46e8027005600f41268b37069a1ecc5bb424d8c7218d40d188dd004e00ac01e824d069a22c43d9c4af05e622b23a3cb35076e26c2126cacf055e0a840fb824d161115360d1802b055e0a842a5874703ee2b3c584824d166d068e01580ff0c7618e431b848709020abc150854d0a92152c0fb8747159e2c2459b83b7166a07a40d188930aa222523a3c4930c6e18ec24a8503007a0d34195854b0a9203fc18d874710422b8a3a3c82115ce2b7c56c85b110660c2a2a6c02b007a122c243848108f215344f288a705c60b843a387b3159e2c2459a884506c200045104845965a120423c8b29082a102436947b3892618dc31d84950a06120423c82a905420cac20a823912ea22742ea88d28e8f0bcc59c454d805603fc01e863b0c7218dc42283c307aa1ecc4498891112a14443a3888b16720b6c1a6854d1111211601e802b0c7218d434a85ab05c20bcc59b47b3805603fc24986370c761254281803d090211e41e183d50f6620fc30b8747166e0cac5ae84150812234a41fcae9171207a4591474781fe262c3d9454d895e) (ReplayFast.packedGroup 6 0x11e40ff80ff082a0f5c4a580e7167507fe2e88487090211e420a83d70d8a252a0d1c02b000e05b407f8b2916b6402c31d86370a12263418d839f057903fe003816d0c7618dc09d813f029e21840d140bd8b62261420d8966808b02f429d402b906e011443d84d7000e05b431d863701fe07fc41b804510f6001c0b6863b0c6e00ac284831b06663e1415f89f7062227ea015c02b008a02e400382b3055e0aa4150814f09fe2aa407681cb1f8913fe0a789ee83ff20dc02280b9000e05b431d863715de100c0ff88371562011443d80b915de001c0b6831b066627e4188c153209d07fe41b804510f6135c003816d0c7618dc07fc4a50a06141418d814f209d011641b84d7000e05b431d863703fe0114252846f0a0a402c5774045906e07fc26b802b156218ec31b804509260c42022c83709ae01140ff8b3109fe2ce4015800702da145c24c851b0c2e03fa28dcb2f008a2cc428d833f05c60f0c07f85b10b11145e26b849689ff07fc01588371562135c31b863509fe124c2f782171f2a2c2227fc02b106e2ac426b863b0c6e0c46282814f122e2c220ffc4d70a7200ac28b84a509ae0c440a784ff062e0fec01681fe8623135c0228007090220dc243802b0a9e0edc28b84a50aaa124c24c863b0c6e142418d831102f20cfc0b68993055e153c15481d90c72155c2db85a116e62d945be8865163116de31c8b7116f22e244328b228b4322dc7d68b6c8aaf2af456188b7158d155600384d7008a0acc150819506c214e616f831505ca00f228bc00709ae011415982a10a2e11bc0ca819106c20b8c08e80810219145e015863b0c6e135c282814f0a060c6c16183a503ff2ae448b8b1482870d8445440458c7618d41af8528805700ac02280070286145c1af8b7b067e05b445b8b8303fe0b9443b41ff906e00ac0228b35000e0acc15081430a2e0d7c1b0819508de2b0426b863b0c6e07fc15f85090a06053c24c899901d1145e41b802b008a2cd405c887b16922bfc5ba82e703fe001c0b6863b0c6e100e8058508872f053c07441438056011426b8837166a0c5418d814305be080e17282be828700ac0228837166a21ec5a4906d16e9011626b80450ba2210a022c8370286001c15982a1008a0d7c1b08194808b135c31b863b0942140c418831b029e20dc003816d10f6413a015c4d7000e18ec31b802b094220c4281814f06660114101837f93de2c12101c837028711bc36d40458c6e18d415982a90a9224542f7814302d500ae5c284d70c7618d40228aff00562dec294836706be28cc0018b4883ff20dc01e8b34808b135c05c817903fe0c4416f82e5008907fe003863b0c6e18d428485030282124c2f74179800e18ec31b86350bda21642498aac808b20dc59a9071007b0c6c15f402b8a1e20dc59a800705660a840998195005621ec5a48b7505ce001c0b6863b0c6e036c15f402b89ae0d8418c855505c5001e31b8635206600f4015800709ae05e42d0804509422dec57f81ff17060dfc1b082030e7616d45c2437f808a05e42d084a115fe00ac00384d7049a2b048198b7b05660aa4454816b06fe282a101c33f06c21cec45b41ff96d218d431c85a5078618dc1ce83fb0bda2e143db8b1c808b001c41b802b007a40cc31c8635008a03fc0ff8b7d0b4a0e5c5b241ff840600f40158007008a20dc2d0849901fe153c31c863516ee16945b181ff1ef5080e01e802b000e011441b817901fe18e431a8203160216941cb8af68407100c01e802b000e20dc02280ff0a7203b407481c3039604442a7848709020edc58a83a50a2e0b0417282028a73100c01e802b000e20dc02280ff0c7618dc15982af05520a840a781530a120c6c19982c3074a280207fc993166d01162018179000e40cc31d863701fe2bec02280e9029e054c2848333140d03fe0bc8007007a155c29c85b101fe0d8435c810f0216078c088858b0a26419a29cc5a1093205e4003803d20662be40bb8539145a21d408545578b42100c24c802b000e135c126817905660aa42ab8af90b6e22a40b58a0506ff054c1bf45b78c6e18d419f88b716f216d64bb85ee8aaf100c2bf8179000e18ec31c86370c6a16c441980ff11ba22dc2ab87210276053c0a98509066628422abc6370c72236c201854f000e20dc26b802b0c7618d424384810bda0c441db85091186053c2ab80ec8807168424c803d0056001c26b824d02f240cc31b863505660abc15482a1157a2aa42018ac3157616c441980ff06c2285c0bb813f116e085c2f78ac48b43001c26b802b092d100e015800709ae093415782a9106e0acc1508aaf0c7218d42d28ab9072f0f0c4bc4179800e20dc26b802b007a0acc15782a9054211bc24b814d0292050c27f831702f22abc56083fb005a2ae20bcc397000e135c01e802b092e052427f8317062a0d840a681430c7218d42018a330aaa16945c1817903c6223a0bcc10f0d2a05e4571455587860fec1ce8b688807001c26b802b092e05240a7849908de20dc20180e902223e1c0858ace8807001c26b803d0056125c0a484ff062e12641fd802d0805145e31c8637102d100e5b18149029e03a4088811302162b721cbc00709ae05240a7846f20662af402280e8805b0e94160903b072d001e015800709b2053415482a1047218dc31a802c87c7105c2f643df89b2058c0a4434d80ea)) (q (ReplayFast.packedGroup 6 0x14240b18a04807b00ac003863b0c7218dc31a848b090212b401e807709b211bc44b817901ea28540d1833d0a06124c2d38f7301ce2d8459c8a11057b0c7415f41a3834601dc07a84d9005600f444b8179017211bc25686390c6a08dc0738b23158e072c36e81bc846f11bc05c802b000e122c23c82b3055e04c43378376834701dc07a8a1509b200ac01e889702f202e4237848b0902068c19e84a3092e151c5c282f30579068e25680070c7618e431b86350a06258c2498b850b4e3dcc07340f580ee1364015889702f226a203bc03d005603d40d1823706222bcc03b802b16c208a4003816d0c7618e431b8635125e169c24985050273053c09c4311807a03d40d184d10a9a24bc11b8077062218ec31c86370c6a169c2d58493078614140a7837f01ce22d42aa898f16d115562aa80ff15ed155631c8637081215544a8855312a5155631c86370c6a23e447d85f311f90dfe1bf80068a9b00f407a823700ee1f3a268c03d01ea08dc03b882c846f0aa4150823483470aa415084d1046e0acc15782a90542068c7e244d181ea00f401582b3055e0aa4150807716462c4407f8fc481eb00f4188802b000e18e431a848108f20acc15482a10922125426984d50b4e06440f18107046e03d420a80e681eb001c0b682b3055e0aa41508b0516462e1409d81bd029e070c0e580f515890c4601580070c7218dc15982a9054212842a3895b0ae60e7c18884d309aa06440838237124a1532188c639094218dc2a3857512b612b4015800702da120423c8831062213442aa841512ee01da2aac6390c6e151c2b9839f0c6a0aa415085ed046e1536073902516e113460778f72862318e431b85470ae60e7c8128af6807b00f409b831086ef0bcc0c1837105bd0c4601e802b01770aa41508724807b0c4429c833f007a02ec00380db160a19bc0c38ae9000228da06dc00702da18ec31b80db06150c46188803d01762dfc1bb854d16090dde01e84d106ee2e12268c02b007a02ec24584810942155458280b908de20348048ac7029e058c18d833d061603b419f81c309a20b7a2aac03d062202ec5bf854d8a9a0942188c03d06222dc229cc63b0c6a410a1bbc46f158e2e242d8854f095a18e415982af05520a8459181d903960ddc574883f026207dc089882286ef18e431d88ff0c6a240c0158007091611e4337818316fe0dc428888ee8623068c09b8af683471354003816d0c6e18d442484930b6902ee01580bb007a2d845a9802b16521354015863b0c6e0afc160831b074a140c2508b5a826f1354015848108f2105c0bc40bb807a00ac5b083770056135431d8637094614140a7800702da085c0a0813715e500f601e80bb03460c4410b8933000d106e26984968623128c015800702da18ec31b841b01fe2d742d883110c2e2d5c26987fe89a318e431b902f058a15da20dc02b000e05b407f8b5b201618ec31b8509058a2632188c4810056174423c84150835068e05d8133007a1744256802b000e122c2438305031e249443f80e7020e218c0d1802b09a20c4429c44d1805618e431b88610ba62574188c58301fe2d720d1c02b0ba202ec492813310fe106c07f81a30b622d72073c55501cd063e003863b0c6a0acc1508191031e134c1b5852881cf1e2c43088528177273401585d1124a039c23780b9095a001c15982af142a406418880bb09a215540988f730cde218c5be8b570b061ba429c45558c7618e431b855510c2174c4ac895d096220ba2aac63712de14e425888510baa20a229cc6390c6e146e4e985d512a11346015861716ba2a84207896f03ff144418740bb817607fc20d431190f202e20ffc6350d9a198c54e40e78ba200ac5798b0101ce2bfc0ff8afb0e422494188441b8c7218d44ea886112bd0c462e8887f0ba218d457b84090f9e25520ffc4a120220c6c31a84d30c7614a419f802b06162bca073c63b0c6a039c30b8afb09a614a419f802b15e605be187840915ed039e2d882b3055e0aa4150858b097a078c088810d02022b2205ec2b3054204340c8403d83fe0c4401580070c7618e431b863501ce02f45948b5d15e616c44c189850baa24d40a0803d0a1102f607381ff062212b431c8635017a2bbc59b846f0b62261430b8b31097a19bc7c38ace817b039c0ff831105660abc15482a1017a2c042d8896d148902f618885d1005618e431a848108f202f431d8637057e0c6c18e850902c62832073c0e705be0cfc0b7841a818f00ac31d86370916120419e9073018d106e0ff831100562ca45ae85b112da295a0ffc3110c7618dc25182bd03fe134c20d850483ff00ac18880e7057a0b7c19f81ff0c7218d40b78b5d16ae16c430b89848837194419c854f090e120415982a909a205aa0ffc5d10c7218d4240847903fd0af625180070c7618dc26c841b0a0a050415e441b8946174401580070c7618dc240847909b214140a0841508350c4607384ad0056146c5ad80ff06222bfc29c8555166a128c7c890088aab18ec31b82bf063626641cb85088a7300ac8378b5a8a37145c2e8802b090211e415482a1082a146c11b841a8a3700ac4ba42bd90c218dc31a82bc8a2f174401580070c6e18d42408479101a050420a841b10c20af220dc6370c6a24c44be85d512f50c46560846f15fd0af649c85d3126d07fe05e8b0081cf00ac2e884870902) (ReplayFast.packedGroup 6 0x374026400f81c6038400747b781c60374330c361009903262e28574815f02bc06490350cc11b2e49486590d951ece07180e10f17044400b474f867e01321c5c0670581082e091820b002d011e1c58046840f083c103810c8e8f124c24a825d04c2142a39dc16701f5158626582110ac2076a29ec1a9070614f2340c20507ce022c340805a8e4f10341cd472587e20fa4170472188ee11fc1b8470b84c219a2375c36106291ba61c990490a8906c60d8855507260b7a36ec4dd06ce0c520f8c1f1021d1b6e2228ffa8dab047424f903f000f03e454c810d0502081c003434f8daa0d2c1a78eee8dab3c041a28ef48417082c08646d382b605240a5840300ed011e0d7804700c50a1e14386628507118414186248da312ac4b9831705960fc422c8435070e0a6a357c4e5062a3f0434ac2df05c60fae22b83ea80ef056c03b86950d5e03ea35cc409073504ae0a5814901ee03ec09582550d711abe12a86ae8d8b137c0a446b984fa1abe0d6823e8d333e746ba412b825603da34ac15b00ee083c07d439387261512349c11d0ce119d60c6810e8ce710f414d467181ee097407c466f84b200ba331c46120d518fe17382c08c77060c26f81b383660eaa12bc14d04ae052231cc4df0a610fae1f582b68c6f0d2c187463589b2125a315c20d20d2173c2ca86448be705842dcc231029516de0b1803285df0ca4177829a8b6b13942d5c14d0367042c0a4827b041206ca2d1c14d036605222d0c4e5029506ce0d98257047d16361d682c08b17038c070811d001d162607180dd0306012a2c1c31b0061155e13084f50cd225ca2aac3890a4206c42a2438f8a0a0e3c2a2454d830a043a29cc6210b4914b602f87fd0062098c7fd451789c20c5a268c20d204e173c2ca83768967166c813448f84261a4a245c43312163ef43398605016208b40aa448788be0a0c2d1862489030cac8384479a05624a202bc66d0d6e015c065446f830a0f7a20ac3390595100e0a4827d02950f8e2a0852c86ff1504283437789aa3f1a003c00720b50ade00386708547001c7f4429b800e123a11fc007056d08f6114822d1961077e11e829b047d07760ef82a303b9063e048818e85b30f2416c436f82b2052207fc0ff10110d3604b87a88623228c45285d311390b4e11481be85670d8418c42af80be00ba154c3a907350a861d481cd11e9094613c861c846f0f0c50f41fb8a963f2a0d1c7ad0ff2025449d419d83b603ea0cac74f0f9a02643e5418f80be00420b7c4bd15da163209bc30f067e3ec207fc953012a1ef207ac40b0735036e1d282c0818f174c3fa40bd865a0c5205dc3c9073101de0ad80f680e305b4082403d8afe186a015d0350191009e30b8588800f18ec31b848b0902001c015803d05ca01dc0388b55017613640638b61004e140c282816302820cf411b8839017a21742ea8826804f01c401580c716c201dc5aa803d0c7218dc31a84870902128c2508b2916b62d4c1db83a501b6009c25789bd0ba626fa013c63b0c6e009c2e989b881b701c401584a3165212845ad8b53074a120424383b7018e11e420a807716aa00f431d8639136a12bc4d940c7826e02ee0158071018e02ec5b040c7805601c4579800702da2c4405cc229027d01c607a80db018e2c1403880b9067e05ba063c0c709a600ac31b8635090211e41f180c709a600f403882e505c202e41b5863b0c6e124c80885051056268207ac46f00ee0acc15780c70cde04c4038803d05ca0d3417040db80e202e419f80da818f01c401e82e5000e0b8405c848b005611e41b88047134102f617286390c6e215c25984af10b502e67d7803c80e300f4172800705660a8405c80bd0922129425180c701ea14e40ca805f002201c402640f580ee00f4172802b000e122c23c82b3055e0dbc023818f0262004a05ec00702da02f442f80f510922d3a07ac0bd01fe217a05ec0f50172063c29c8077007a0b9401581a320820b4c1a182e715f62cc43288339140e02f42778a99033902f600382b30172063c29c803d05ca18ec31b82a90a0a05ac08e80bd002a01ec41a41a381b601dc01e82e50da21f0c328418f8056122c23c836d06de134c82240f58172001c15982a1032214e4808833f0f8501de01e82e5125900f631d863900ee128c0fd803c81cf0744075403d807a00ac5aa8b6301ea2be407384d309aa2dcc5bc840904a1039e01e80f515f2039c003816d201620c207ac03d00ee039c05c84d906a62de4179851681cf00f45ba802b007a2d5407380b901ea036c57c40e7807a01dc251863b0c6e039c26c846f0a0a2aec0a7900d14b9039e073833f007a063a0bcc1532019039e5788077807a001c15982a100ee039c57c817903460cfc29c8195062200ac003816d0c7618dc2458481067a100a188c2e300ff017c03f804c834700f40738077031f2be401580db16a905e601e807701ce2be40158b5501b603d6015833f0a724102073c077000e0acc150849901ce20ec0c8901106360afc41d886c81cf03d418d86390c761264265800700ee063c083802b0c6e0afc5948aef13ea053c28284d501cd03d631c863b0932132c03b818f0c7e044431b8509029e03d40748aa881eb27bc00340e781fe2ce203bc02b0c7618dc245848109b201dc24c85050a06058c19e4077807a2cbc15f802b16aa18ec31b831b063a))) (q (q (ReplayFast.packedGroup 6 0x23c42ec88e2815f00ac53d84d9029900ae23d829f0a26134c05780cb005502be0ff80b10a262a8c244847b055a0a9c241829f0c262a6c0578a9f0c4a172c10d8a930b62146c4ea421b89a6086a057c5130afe2a6c15384830c2602c455181ff09a6143c4f08489055a088c18880af0a56066c2a085cf110a037406980e10fda1d044a9895512a209e422a85fd0c3e08147ee43118c2a29fc11485e08447221444e40b1854e120c11186130161088e28984d308f60a7c33480cb8c8a1892058c0dd1546144c269847b053e038406580af0c4a29fc114822301620932111ca7f15360ab407182a714e607640e5870c8197144c0ff8aa308f60a7c06586250446167c1888a128b3f2784336859114fe08a42cf466d89a6278424482ad01ba3f1c2e7859f0bae00ec3eb459f8a1e037406980df01c21f4439c877b089a010421388990a3a1eaa111c0dd1536134c15682a7044609345398311142600fc53f81d90452072c3ec431181ba0ab407182a705620a7c028836710f9088e06e80e10161032e28783111536134c4f08489055a1dac06585cf0437150429540cb8336037406980e10cda088c10d85d70e96203c4ee844d007e167c065466d8336037406980e10fea1d144b0895f089a00fc13a80cb0bfa167e1028fe08623037454d8489055a18542ec844b0ba60c443f98277007e032c33686ed0c3e15fc2e5859e8a2707fc551847b054e120c14f8627015e00ac30985130f520c442ec876a8f532a5c07180dd02ee012c509476b8622175c46f4513952e144c54f861711aa05dc4328a128a272a6c54b89e109120ab4069848d056203842bf8a7f04520c443a0895312aa09dc0cd851302e617f44a78a770a8a12b4085880b0d6a25423a1c4d31f8d1af61b387cc8b3f037c54b89e101a603844a987a90e86257421385b107ce2a4c38f854112b107fe5518a7f045224ca058c59d0b3e0212015c0af01ba2a8c2a7866903fe151c53f8a9f04521fb44aa80b104f2115430b894f07061bc401586bc8de306a429d40b181be1e8c378886f09ee13e44a9893b0866094c00e80b08de3037c3d186f1049e006c27a8953086602c6303876b016107fe33484a1015e220c0ff849709ce13a4378886e9107221455141ff92aa253c24b84d709a62a2c0ff8a968cd319a453f47ab913e22841f3871f83520e0c484471d87ce40022c7c6170b1d19a65518669045204f238cc4d706660c5a334caa3045202bc15682a705620a7c3788669110627b2334c0df0de219a4250801b0f56174c3d484eb092d1bc60a780e301be00dc4f6801f00361e72334c2ad054e0ac414f84950a8e29fc82c840915160a7c06e8a9f0266122423d80e301c20c6449381e303d229dc042810f07ae19841af8a24815f2a8c443866914fe038c06e80df01c208a438286f10df61c7c386844d084e09e4032824b015d19a615380df1546038c443871d01c219a453f82290de21bec38c80671471221e55180e30e3622161148a7e91070ccc43ec87d15151ca606f80e3005d1c7638e85d70ba61c7a38ec71d0bb21ca243fc03b1425219607180dd10c901360268a1290fb102482c478b85ca1e2a02bc26d00ad16ce13682450b66015e02b8685045d21ee204830c90f30014543487586960c2a405c20507ce400a2dec6670b79031e06385d70baa202a063c0c70fd921b60288a1290cb05b4025485b8d561ebc42d486388ea1ebc02d425188aa0942430c0c10d010316062838303521a4414c80a9209624a2062c1a901891ef60d483e7040a094c43080c5818a030c14c85bb20961ef2430c25308660e0c0d483e7040a1a4423a80c10f5e0f1c052808890bf03743f680df04f209c43668599120d217682585bb07ca217242cc48901ba08040fe87c70fba15b4247482f89120ab406e86ef0dca186c2bf85cb0a9e15a442f4597891211ec156829f0b2e173441785ca8d97037406f826904de1f8430cc5990d99180e10081a505321b2c2dd88588a7b037406f80950b321b3407187070706091424482ad01a6197c2e690271092202433584ad0a9e2e1c30186e10dc6143435b86190a791666244847b055a0a7c2cc85cd105e409a42fc603101121761c0885b92522166052805c8d97069436548578ada1ed242ac4c1002d214e06e80df013602642eb876890a3038c06e870503521fba426c0dd01be1fc404b87a6869b037406f834c9097038c06e870507060de43f7851d0fcd1cbe06e80df01c21cbc04b87328f7b0f1c05289288f77038c06980df01c21e8c3de87bb0e021cc43dc821d044a18bc10281a90706213c364853a900f1eec04a88069093025421988088e6f037406f80e10e6e0254398484580b61904346484383f203367f080cc9083037406f85d90baa03fa41fc0dd01be174c1a6c34d0fe520ee1e48a1e90731c9414d48379ef60b8a41ac83519ae0e9c7164835874a0ea466548338306042a418c1770a3120be312901f0c5120b62728314905708442b685ce904f0ecc1da829a90470cac18b482189be061c0a6481f83ea19d240ec2e1070e0b8a322c5470c8920662a584d50bed205e26a85490c1217d22abc167094a1cec19c85070aae142a40ac06f013206fa409c3a5159520460e4880d81da06fc0a787ff842e052a3e7c3a707351f3626e83188f97120422c83168f8705b445b47bf81c6) (ReplayFast.packedGroup 6 0x10cc31780a701c61c6c070874101ba1fb40108489055a034c06f87bd0706015c2e7885f095a209436386c90a1a16ec42783ff03f220a4015848f0b3224c436683e508aa1aca055c0a701c61c6c070874109ee14044a7893b003a10c405586650166092c03288e684970ab415381da8157038c38d8383035211ec24686410d4214341e3831f0a7600e41a583070a1e0dc449f40a780420a3c148824f0156092c053825310de239c4a984f7129e038c38d838301c21d04244805d20aa16ec1f083e70d8e251c02b853f095a20aa2adc60706fa05d2295c1a907061f02294c0df01c61c043d18021034206a43bb84f70971146e23d829f0c4e18942a3841a8a2713d441f43b786fa0074347869f063d0ebe06e8021102e13ec0348097084e1cbc2a785690ad61fa43ec83e100ce07f41d74069804213ec39788170a9e037406f82a10d9a0edc2b4856b0f421e1421083e103fa01a41d7ca6f081a0ebc35686ab12510ede06e80df0eae09e422680e30df6122415680e1069a20fc21285ff0db21b84373850d0c3615fc2e684ad104a0edc3d244fb902e153c0108489055a038c06e80df01c2026404d86f305421b342ec844b04de13ec3b482470c021b6437086e70a1a186c2bf85cd095a20941db876489f7037407080df0e5615a42b5875f0ea601a453741d381ba037c010881705421b343b1826d0e6e153c069821d108208ac2b4856b0f6a1e240fe80691fda19f40e944b981ba037c3dc8095100912de1c683fc87ff080402e80ab109d0ff624482ad0b9a038c07083b7898621521c6c48d0562151c2e2841b0a890a8623d829f0c4e1894111c4d30c89015e010805712a103fe01080dd01be03fa0ecc489055a0a9c241806700ca076c1dd88e480af037406f88068057008406e80df120e1f7c04b878c804300844f6802b09aa015c2a585f501c6037c01785010061015e02b80dd01be00844f6802b102e2a6c07180e1010a078c017816714e6271453f4057891211ec1eb829f054e0ab415890590056205c54d802113da02bc54180571ef502be25183390c8d008601588171536122415682a7091a120c158829f0032008405781d9067a128c09a854b20b22a7c2e5822305420b34188c48909060eea150c48d09060cf4172816f06062a4a111ca7f091a120c19e8a9b055a0a9c1e183c9150e3f241708a93071a28e40ed85b10541076601588170912120c0ec83bb0c9d05be2d8816e83b300ac40b80af15162a6c541831d03b1086e0a980ec83ff0c1400841d980ae0b0a09ac4d50bea17dc065c4d509f62a12058c5f50cd6152c3314021804202be0158817153613540578823150502be02b8fb90a2d015e15682a705620a7c1d29058809b126426a805680432a2c010830b01ba2a2c0268a7b14ee00ac40b8a9b09aa038c158829f067e02bc0a7815314e602c454980cb153e20643108a9703220d2c43640cb81c603842d880cb0a6612dc3c584b88197129428285f91f1e156a058c4a5067e1354158829f016206442a085290a0a178c12640b1867e038c06e805107c6284c1a58a96815f0cfc07180dd1f3204ec509816d00a10086545804d14ee0c7454186530041015e2a08fc70436178c281402181ba29ec0718021029e3e6409d8a1302da05cc0288057152d008606f802b063a2a0c251831b09aa038c24682b10a0e15140108309015e007c36740af81c6037c384801d0eed008606e80e30002284c010813b02da014402bc36b10f1008607180df003e008437d86fd026a148437a404d951600ac26a804d029629dc02b8a93029e0574539811301d1015e18e865315050136545802b00ae20643108a970616038c06e833f0099015e15684890056205c2e580dd01be2a7c0578a8b14ee006454d84d513c211ec069829f01c229fc0fb81e900ae18a428780cb01621cb43ca875507ce16c42268a930a823f1c3c985e30e3e10943cb40b1853e174415682a70562109c05883ff20b102c653f82ad0912172c54f80b11535032e071848d09061c4c38a833d0b62128c549854109920bc443c4057855a122401588170b96037406f8a9f02662a6c2e880e3054e0ac414f866b20b20ff41ff80570e221c0c37c87150e2e09141368581045e287c2de868480af04cc4f080dd01a6037c07080b10e5a1e543c787550f1a0f9c280805704861dca058c13313c202c40ae89c514e502c600d80dd01a621ac3e485b310d102be1868a8a805700ac0588a76805700ac53d84d9015e05b40a640af805629ec26c83ab015e06140a640af942600ac53d8a97019602bc54f88b71545032e19f834b1f822a2a058c0dd01c60004509874f005629ec26c8aa3015e2a7c4108a970f860532057c02b14f602bc0588187030a284c0008a76816300ac53d84d90162052c0ae80cb1516208c5418a7309b2122415682a709060ac414f8645153641641db8a7f03b20e940e588f281972a5c23d829f0c4e02c449080dd005629ec50a89ed1546038c7e08a8b019601361a5804c8197038c06f8723134a24fc3d885d5003600744d188730a022622058c29f15460ab415382b10162284c43e802b14f613641d58a771f820d8443c40b1954611ec14f8627152e02bc0158a7b09b20ab415382b10072065c3228a7f1536162c53981d9039602c454585a1029e03b2058c03908f61234183834b06e2)) (q (ReplayFast.packedGroup 6 0x38439880e30e02008424480d308e611b41be838306f2068c25c87b109f2139c27a80ff0ef2019c30286e5109e08040fc82050ede1e4402b84c30c55019e010847b01ba037c14f85d10baa0166366851d0c4d010e01080dd00ce1cdc04a80a9015a010c14582250d96015c1f3805901fe212432e80b38dbe196404540598042019c39b8095015202b402186cb00ae0f9c06e80df04de1b3413587d504d21f8411080e30e0e091423d80d3091a02cc25c8383018a065428084fd0ff2007421881570d8e16ec35186b700b20c7c1a48039060e1fec293837082af038c06e8707070611ec158829f0a7e1bc4258850f0f8e031e3138629020e07ec0c840c58706006c0aa86770b760172059c0dd01c61c1c23d80df053e13d4278851f09ee1fe401b86270c5200740fd89f0815b038c06e802100ce025438380df0c6618bc25c880909ea13dc3fc8037003a277a054c0e301ba008403380950e0e11ec06f829f0342066c0d481950faa12e427484f70152147c31386290157152c2fa40a981c603740108067012a1c1c0d484b901be06840ca84f90ff2007427b80ff0cd6031c5078a151606089c590404381ba00840338095048a1cdc06980df054e120c021846708d60f741f083e707ca200c40080570fee165c42c86cd109e20bc2e888410ad2184a021c0dd0042019c04a873701be010c0fc820503fa1f8402b87dd0b321b3405380ff1092210432e86e30db21b9c054844f1006166c1fe853d097102a607180dd0042019c04a870701a61adc1c1861b097215fc1fe40a789120a9c241865f0ad62064309404381c603740108067012a1c1c122873701a61a344278fed05321a8428686e51f7a412c42e80a70c0602ac0218691015224a2021c02100ce025406e87c70fee038c3838245091a0ac423280ad0a7612e42628545016603fc30280c70a3a147c02187fa8167038c06e802100ce0254383873701be13dc27a81950ff2006c2be838b064102b6232803901ba0084033809501c61c1c23d80df091a0a7c28783510ff60dc41b9830709ae0b6c401844f0d9a189c314854b0bea032c3fc801d063d02ae0698067048a3fb4053884f0dca1a34286864101c6037401080950e0e11ec06f829f015a0164232801b003a06540d1850109f203fc25c86050de21744063850f0c4d029e07180dd0042019c04a8707048a037c1be8383034612e427a84f901fe065400d848a80cf008415680e301ba034c06f848d05620a7c07087ed0e821c6c053815700ce02cc02b863107ce02ac25088170a361b3413c8455018a253c14784ad0a8a143c2698295127e155444e8645033600fc34688430cf600ac0bd80fd03ed0a56069802101ba1fb4071871b01c21d0405980570c620f9c03380a701be02ac25088170a361b3413c80c5129e11540ab8379008202b40d0886f09ee03fc21986b70dc6181a056c68d0d2219040568058815703843a080b300ae0f9c3188067014e038c38d80dd0fda008406980ab129e06a41c18861018902ae06e87ed004211ec06f848d05620a7c055827904ea1b3444e851f0a8a092e313862902eb152c1bb40ab81c21d04059805707ce18c40338157014e038c38d80d301be1234158828f095a1514055884f04961b94437801b141200dc27a80ff0866181a055c0e10e8202cc02b83e70c62055c05380e30e3603743f6802101a6037c0d0819b10de227405584f90a3e03fc49d86cd0866181c1be845502e90a3e31887990b86254c36b84f7109e068443740b380ce055c05380e30e3603840108489055a034c42f80b313ce173c256852b129e1ad442a40b38042217c0338157014e038c38d80e10e8203743f680d301be128440b851b0d9a18b4059894f03520314427846b07c21b944a386070ad2254a059c4a1096d019e0ab80a701c61c6c070874101ba1fb401080d301be0a540fc820503fa00ac02b88e70b321b3422a80b30ad615b407f894708660f8403386070f061b8c00d801d0d6e21bc0d1838309f2253a059c0e10e82081402b81f900560804414829309120ab415384830d6a13444a78613016603fa0abc0e10e82122415384830a9e055c4a98613051e07e4102802b09a2015a147c4830a9e03843a08489051e019c1dd8946851f038c38d828f10de068405380e10e82008406983c708e211ac1f3857d00ae199c42f8298878f038c38d828f10de006c0d080e10e820f1c2369054878f038c38d80e10e820a3c43784790af9055e1ff80570aa2251c2a988e701c21d0410283c701c61c6c147886f003606842a780a70042122415682a7090607841e080e5058a055c498885d0ced0ffe2a780e30e360a3c43781a10166253c31780a701c21d040108489055a034c2e7885f0d6a130441489310402217414c43c78a9e038c38d828f10de0684059894f09120ab449d83c700ae173c35a84c10f6620a21e3c0e30e360df4147886f003606842a78489055a0a9c24185530aa2239c4a381e10782039415c8fde851f153c071871b09120ab415380ab01fe092c0d281a91052253c35a80570aa6239c077c0ef03c1092e05580ff0866038c38d80dd0fda11ec24680b3129e13e449d837d003a092c32086a100b20c7c01c803f00820c1c44e893f0a420dc2125c0e30e3602ac07f80b3129e13e449d801d01c21d0415682a70cca1cf40ed88e68167) (q (ReplayFast.packedGroup 6 0x1142fa404381ba037c3ab80e30e0a08141f3850f0de2216c3644041891a0ac428e85448057037422387eb08d211ec14f84ad005614fc3f785410c52189c2ce8376805712b406e84490fce101c06f8757084e1cbc10283e708f60a9c241829f0d7e1b044858fe50cba17041a6857f0c26032c331804d0c51007601e802109120ab407180dd01a6037c0708041012e109c04c87050e661fc400e8057091e173c35a87e3095a010c3f7885107ca18cc41286c710ba1adc0fc844b0c3200aa02bc01d007a0084020809701ba02643f8842701be1234158854f0942205c28d83af0d9a0d34225883f04a6181c36c86e700ae0a34428861d0986143c2a240578a9e0104010803d0132025c06e87f1075e0d3412984270c0e1b8428686d90dce037c25088170a361b3441f844b003a038c3828489055a015c145861b0afe173425684c3008614fc3f740578a9e0104010803d0132025c06e87f1075e0d3412984270c0e1b9437180df0942205c28d86cd0c5a0074069884f00ae09cc01540578c5a128406e80e10e66038c3828489055a034c158829f10ba213c3f18277098e1f442e681070a8e106c0c884d90c55007601e80210082025c06e80990fe20384399842701be1f1400e854f0942205c28d83af0d9a0d3441f82530c0e1b7c32c808d0fd215b43ec806514dd0076010803d0082026407080dd012e038c38281a50fe2122415680df0b96173c021805700ba006c00e81950fca13bc7e385950b26021202bc0dd01c61c1415684890b9e010c25680e10e660694241864d0b76196434b86c7011a14fc3f487ef09821f8c1f2891b05d5010e1c183810fde13043f14041807a008424482ad01c6037c033806900ae173c02180a90e5e1bec020808707060e043d284c10f35021e07180df0df61db40d280ad00b5010607180df0df61db40d2820101ba1d5c15684890b9e12b406982a700720104060879f018a1e9431988250a561b1c364904b121a021c08b80e5039e07843c240c588f61234260854110ee0dca056c0e301be1bec3b681a5055a12242e784ad01c216ec363853f10aa1e92054c2ad091200f403485cf095a008407180dd01be038404d874d015221543b240a981ba038406f8021007a026c39580e30de606941008383104a1b1c36485bb121a016c00081148087008401e8067055a122403485cf095a010c24780a901c6037406f86fb0eae1e940d48383104a1b1c2dd803b00b502a61568489007a01a42e784ad0042038c06e80df01c2026c379872b0eca1d640d48383104a0f9436385bb0d36016c00182e880cf037406f884d01361d9a02bc03d09120ab403485ca808700f424482ad01be010c3d380690d69010e01e802109120ab406e80df01361d9c27d86b4807b008424482ad01c6037c02187a30e0200f40d081a503521ddc3b784b909e6019c02b86b509860e342e64067808600f406f829301c21cc41f3808b008600f429480ff01be038c38081a10eee00843d181a9097213e43d6842f06fa0a4414b80dd0ec6034c32b865912161ac4302845300ce1ec2053c0c32072022a028c3e7040a1a2a022c0cb0a2d00f606f80e300861c0406e8763007600f406f80430f46008406e876304da038439880d3054e120c02285d1043a184c250851b0d9a18b422a81d30199011601e80a901be010c3d180dd0ec609b4071870109120ab4069805b0b76014405380570b96011432f88170f1227ac1208298814f037c07180430e0202a407086810e61014606f80e300861c04054805b0b76038439880510d02015a028c03d01be010c3d180dd0ec609b4069804500a20a6412182410eee1e2427684fd014e164424b405181be010c3d1802101ba18cc31689eb09721b3426a85e309e2125a022c0e101be010c39881f903fa1e443c48599014d00f605480df00861e8c01080dd0ec609b40718701015a119402880c50d9a011402d8649026a1b9c01e4135815a014406f80430f4603fc123862f01ba1d8c13680e10e62122415680d30c9616ec48582990c0208142a785cb00ad011606e80df004202b402180ff08561ed421781a30ec6038c380848908f61234241803900821ec4022837106560ee2022c04301be03743b180e30e0201043d8803f0efe008406286cd015a014405487a30a1e148412880450971031606f80dd004203fc056842f0346010c3b180e30e0211ec14f80c50f62055c01f877f0a4e198c313854b0269055e02180df01fe02b406e84650f46091c317876304da038439880d310861e442cc80cd80ae081406640c581be010c07f80ad01ba11943d182470c5e02a43b1826d01c21cc4071870101a6010442187910b32015c102884480a303fc06e80df00861d8c07187010f46008423d829f0ba208b42ea85fb00ce1b343d886270c4a0104269864514622bf40c38050815b037c02187a301fe091c31780a901ba1d8c13680e10e62038c380802101a602b42ea86cd00ce1ec4020845310861c743c8859900ad019e2e8847b053e037406f802101fe010c3d185d50d9a1894313850f09120ab403385230c8a1eec2e785911f8d02b606f80430f46091c31780a901ba1d8c13680e10e62008424482ad01a6181436c86e30dca1b9c42781f9040a07f43c880570f12166436684550c361adc2bf83e110ae172a054c0df00861e8c06e876304da) (ReplayFast.packedGroup 6 0x1b3400e803d00520264070809b0e560f9c07186f30c6211ec069829f008a0a24135875100b600ac3b486050dc61adc1be838306f21d6c3b2875d09ce147c0588626805700743188021007a00a404c809b01ba038406f872b07ce011414480410d9a09a43aa826b0ea2016c02c867904420a3407186f308f6034c158829f00561acc28680570eb601740ca84f709fa1d9438f80430a1e031c3a6405d803e055202bc02b01ba037c27a84eb0a02015c3b2405b81ba037c1538483084a108c21087690eb61d7c27580cb0ac6184a02bc0df01c6037437982b1053e010c29d874d0a1e041c0a58190808b037406f802100821b3400e803d00520264070809b0e560f9c07186f30c6211ec14f80450d92015c0ca824303420164236842508461da43ad84f50eca14ec28780cb0c4d016637280dd01a6037c23a860500561da202bc0df01c6037437980d300ae11d41be83830eb613e43b2405781ba037c02b4045803a008401e80290132037407080df01361cac10280e30de618c4069804d032a011402bc42508461da4280875a808b008406f80dd007a00a404d80d3003a18c404c80e30de603843958205009a065402086cd07ce11ec14f80450ed213b427b84fd0eca1c7c2878a850c4d013612181a1109d011600e8021007a00a404c80dd01c2037c04d872b040a0f9c07186f30c62034c1238605109e1b8c0d481a10d6e1d940ca837d09f21d6a020c01d004200f4014809901ba038406f809b0e5608141f380e30de618c406985d9089609bc0208769084a091c30286e30dca1adc427837d070606843ad876509f20652020c02904de00f422585d9003a008404c80dd01c2037c04d872b040a038c37986310912034c2468041084610843ad875f09ea14043b281950352090c295884f095a12bc37787590c3a186c16285110b020c143ae82db0ec10106010803d0052026404d802b0896007406e80e101be1cac10283e70c62034c23a86ab01ba038406f808b0e5500ae06f80e301ba1bcc1be83830eb613d43b24029807a037406f80210056128440b8041012e146c366844b01c61c14213801d0e5e0f9c31880d300520edc207840b16dd00a601e80210082025c06e80df0056128440b851b0d9a112c0718705084e0074397820507ce18c43f2804509f2139c0ca824f003640c403287d90052125c2b387e8808b0374071870501a61fbc42880448083037406f80210056128440b851b0d9a00f43ab844d01c61bec2a7801d0e5e08141f3863101a6010402c87a5009a0a440d0877509f213dc3ce855b0699013606f80d30e5e038c37d80dd0eae113402c87a504f2015c1be804d0a261e7202cc1a90706015a020c0dd01be1d5c010802b0942205c28d86cd04f200f407186fb0e5e007431880d3084a108c2108087069a1e743d087a50a0215c40d487750f0a0924028402b804200f402c802b012e037c211879d08421e8407186fb00821e9400e803b01c6037c37d838303521224241805b0b761b1c41284af07820b143cd405981c6037c01e80210056025c37d80410f4a0e0c0d4844d003a1cbc10283e70c62034c02b404181c6037c01e80210056025c37d844d003a1cbc10283e70c6211ec06e80d3053e021c02c876d008211d435b87af0dc601a43ba81a100ba1e7427a8067069a1de42e885d30d221b3413a86270a3e1dea034c08701be0ab415384f7069a1aec077878480bb038c06f86fb0342007c02e4067810e037c27c84f50ef218141a64041807a0084015809701be01643b680e30df6007439782050c6203741be837907021e743cf879b09f213143ba804103421b3413c806700990166010803d012e021c07180df0df6113400e872f040a0f9c318847b01ba034c14f806906fa0de43ce879f09ea0d3404485d10ba60162044c09701be038c37d80d30e5e1134043806906fa1e7427a834d09f21de40598604810f037c2128423069a13d43ce4069834a015e0538862809b038c06f86fb01a611b41be879d09f213d43bc834d109e1b94302402b803a008401e872f040a122407180dd01be120c382875700561b34034806706fa0e0c3f287ef09f213d40ca866b049e006c507802906720f043f4402b81ba00ac3e280e30e0a007401e802108f60a7c026837d0706212c3f287ef0c52189c27384f50155013639780dd01c61c140d280df0eae109c10283e70c62034c153848310b61b943648475080e112432e87e7069a184c2f180430fde0ddc020404389622092015c0dd01c61c1401080df091a0ac401588510342066c0ca87d109f21f941be806900ae147c2a2402b807a037406f8757084e038c382801d00421cbc10283e70c62034c01586cd0896010c3f1804d00ce01a41be838306f21f943f787e709f213d42aa8195069a1f44127860504ee4182034c021007a037406f86cd08961d5c213801d0e5e18c40ec808880cf0a9c24185d10c2620fa026c0dd01c61c1406984ad098a019a021c381008500ae01e80dd01be1d5c21380e30e0a0074010872f040a0f9c31880d300560134256805700cf1b0c3f7405788f60a7c2a0824a809b037406f875701c61c14069848d056201343f785451096010a026c0d3008b0e0c021c85b08e900ae06e8021007a1cbc00e847b053e11a420284010892111c3f387eb005601043f780430c52189c5a8859d09aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36604b80d91d52107600180051ce20bbc63540d98846025c21381cb01b233e46c88f9d075a128c75840d9884e072c211809701b2000c002841d1f3a0eb425184248857128476a4427812e000c00284a1080d109673f82ef18f1036604b8003000a0362211c0ff012e2f2c0018b9505de00145e04421893212846ee441f99f2107660482ef19cd101e64e8e9f05de3b5206ccc2105de35f204bc4a3012e03642038415894a3842203c0d9012e03fc2518bd31a0a366c20281d107523e72202c4a11dd11006089907687ff35b42558db681b312641ff80970942036408a83e51e26368c2528e1903a23e721ffc4a1012e0ff668683c11a210f961d383a51a21036624c80ff012e2e6c1d3863f17b5025e25280d907ca025c25083ed094638b441a81cd1f3a35821f6c4a31995036624c80970572128441a863f19a6036472b43e5812e03fc1f280ff17320f9e1d3899084b302943c340b5816a0964131814a80e701cc08643e589462eca1dfc3a7077d0f1e0018005186e0bbc6fa4097812e0f1c002813d82a603b483b813d02760724088822702da042c65643c7894203fc25183c7173a2e7c1d28134878f03fc0e4838d037a04440f1810d000a2ef45e283a701b10a562508cbe812f128c00280ff078e0c841f281c9000603941f3854f075220ec0ee81a31f3a01bc1cd8bd117722e3c5e3809700520a5402487da87cf07241f38f9d074e128475b43e7979e126c5e68115178d0f9667983e3894233fc1f0c3a513210f7667582ef18190c8619082bf83960afa1e7c003000a0f3a190c00309420de460682ef06410f3e60182ef19c10f1e25184a109320f1c1e783791b150f3e1d383790c7e364a1e3ccb3197632fc1e0c3a50c7d0efe1d28cfe877b061401443b7844e070400281e3027e275c74f427589320ccc4548163142a0f7c2aa8274875f00146fb438d839203aa1c5c5f50b523d0a1c3c5af09790e0e001800518890e060028d7686fb02640374379892220421a8c05308b610621a6c3671042061c18c85e90a610d26113813d027e40dc0028dec866307a46dc43279d7636ec1138eec8413043c104810a81ff129407f4321800a33aa07fc00301fd0c7e113813c85ef07bc08742ef8b1212440d9c18303662722176c11301cd0bae101801085d307d408642bf8922203207fc4a101fd04561d3863e80db073403640ff857e128c08a80ff18f1045615f80ff022a128c6014115857e03fc25182bf092231fc1998114857f1244199805f062e0afc29642c5874e0b0215fc43b006104561d48115062d0a861d283a71a5d0a660a787fc852b0e9c14a429782c61ff214ac491022d0a4e1fd82a8852300bc01984431ff50a3e49e82be851b066c14d835506290a2e18c831508ae10dc20c428986ba066a13ec2fb0029081e103823e84bb102c48882d7061d095612e82550b4108161028c2884f321c401a40ff81fe07620cdc327033509de17c82e084e7179c13942758a1200d412d86da84e7096c309426f844e09b64ed81c084d7089c7ca416982d2058c7e1823504fa043a134c6210bd9094e091810c848b0d0c4d54225844a30340e48c7083fb061412b41d983b209140d481fc84a3053c10b85a0849f0614063424b81d603b42af8111029e17e408585550a1109260e5821c848f0f0c7e94245848a322c24c863f194509160ec824501a63012122c499044a0b041738c6d184608840df8c5d042e2852120c0eb058212d42ae4225839607446004221844e06fa10ec0eb0222417c0de41d983b230c424c863f186d084e09380148117124c0fa8621011604342d383cf097e084c2e740d9892203641544205800a30c20fecc9d181207442ae82c103fa039a100c2f7079a0b820fec4b5093232620f5c435087a0c5a07fc1eb01fe32720f5c3a5075a3022066c1d1019907860e5905683b306a461a41d38d2a0c620d4cf7b0351073e19f863c8353418c16041a585f621da0d1c3bf08fa0ef20d0c1cb01d5057e0f185a88083057c020419b86620a6a0cac419003906460e5817b845606fa0abc35f02ab0b7c171831507d60c6209ac49101dd045e18c811587f60e6a07fc3a5074e3032077c39b01b30b0c1fd831b062d034e1d681d105860c6c066c06f201a028c0a7803480a30364028407784fa01da065c2ed05dd031e2d5810e818b1b4418a403d870a00f2059c32b0f9502c626d8fcc815b060408540ab8b6a043a022c4a3008902a626b8822814f134c1f1409b8c7619d2046c4e30be5022e2a58fbe8113152c29c4087830a18e2034c4e5062d0086252802080cf129439d405d8b161b5202dc3f7091d01661f684b280af128c20a404d89560b2a022c32b0c8d010e2a084ca8083138c2dc403d88fe12141c382cb0592129c1dd402b883e11dc20e402983ea043a010c16701ed007e04581eb20a2195200ec47b01ba037c14f8021007a00a404c809b00821b34022802b08ca11a4224875d003a1da412386050dc2143400f86270c521354055401f81be038c06e86f30a1e14743788764803b037406f802100821b3401e802901360264022802b080a11a4232801d01c21cac10280e30de618c4069804309aa178c06584970eb613f40ca8037003e27f418f85a10d4a27c4110804c80870a9c2418042808b0a9c24185d110a6010e15086128057037406f80210082) (ReplayFast.packedGroup 6 0x11e1c08046826b0f542f84047805a04d40168047094211fc786413589323c22023c02d008e12946644047805a0e0420e402d805a011c2528cab08d20a540e5824901d6044c65640478702011a028c63100a1011e023802d026a126423f8dd2826b00b421d40b5863601a2023c381005a12946b3402d808e04d405a840b005902d61ee8135016a09ac15f8cf887bb04d40238453016a12946684135816a011c5298430816b02d41138f93016a089c80a8449008e0e9c41b833f14f902d624c8135039210ac1d6838107ba02d2215c3dd070210aa22dc11307190f761bc8135892612441268135075a07341c08f9d1c0e2edc0e9c0d9142904d60238a530891036610b81be808f074c06c83a5026a036402384930922093466782bf0396088467b40d9808e124422d828d01b212841ee8a6302ad0366023845b0922128467f80d914c60004357815719d60cfc6a784b3018e00340b6818102fa355445b8d57011a09d611f825983da094a0e9c04708ca10c42498491049a3344000824919cd011e02382271f260e040238227202a1122023c38109261244023842b075a07341268e07093202d61208ed2808f130402381cd075a153c249849105720de4126827503ba02d40e98259176d011e260844901ca07242338001094207742488275016a2d9c245846b0d5e031c25980a5008e1bdc01d875289833b241bc84a51c810f761138d4f04de0f7225fc22709730704081c103027d12de11583b0801b07d41ea800d10ed08ee1b58187047617c225ac2db00ea0f340088289008d12ce146849101ba1abc063835d05090036086800d010912c60008c12895f00045ff40d981b234ea247c1d1075a3e72245c4a11d3d11fe1d6847d83a2090223cc3ad19f111de0bb813e88eb1284697447389423b0a1b4c4a109323d6a1adc36906b60a6a238c4a11ea511b665a81d983920762235c4a11ece3b5413a8bf488cf12847b3828d1939119669a828d1811033619980cc88971284150442189423bda20fc4a11b890a3624883c681b3124453180d918190a26144841308220a32203c2fb14910ff61138f7885130c64144831687970f2c13b43dd827e3de40bb8c4e879f000460643c78f6e03621dbc3610f6e1aba1c0c3a7207a0b12041c5f1031a19d41b58082864308ac76343098bf215da0e9c49103d61c941dc40d98dd60d840e940d385523ba204bc09701a6128424c8f0d1e1203642518ee281b30f74685409781a6025c18484a301b23b82184c0d3012e0c241d384a109320c8431f849901a609746d143219dfe0f04781430981a6128424c83fc827b128c09e421b8946126468e420d841a173a06ccd9b04ba3b8a069c4a50612086c06980d88497128c12543098436034c04b84a304960b9e2528d610942102c41a839a84971294712421b89460c8410d80d31d6236c413584268437128c10d824b07520b9c07a80d3043607240ec838085cf092c19080d3012e3abc1358dae8497034c04b813d09420974794421b85ce034c125821b094609ac67942e78946034c1e7424b894632ca10dc4a3094234820ecc44b037905a62508e84827b12846db40d381a604f417381690b1a12941e08cd082d304f417380d308920b1425284a119ad04f6069813d02d20eb40ec84a5043507661cc82d5058905a6252849919a504f625284a10932395a069c3c701a604f413584a1076d04f6069813d0392128424c8dd7075a09046e9413d81a60f1c65c82271f2a10c2069c41f074e18fc1e3841f03920e9c25082b9034603940ee8499080e05a4002813d05520b0c069831b06122f0c12588ea82d30f1c20f81c9074e128415c81a301ca077424c80971b9a089c7ce88e5000600145f781d91d2a017c0b4866f0521107e24c84a1078e025c20f8421074a11560e58240884334ec12e8cbe883f119c0e582211975101e110842087c70b5c48843dd875a18fa1e3c4a107c60b9c1e383dd0b1a001420343e3878e129424c8e4d09320f1c1ee83791da50f1e1ee83a70c7e0f8c1ee8499083e0f1c2298d92878f12642528379078d107e24c84a1094a0f7472b83791db50f8e1ee83a70c7e0f7404b845506f2129423243dd87ba000c002841e87bb0f741f1445589323b2a1eec4550782000c00284a107b91156233845508a611a624c8cba88cf128424c8d4a88ab11541e0809708b5115604b845488cb1264721445b894234ea22ac4991a6d114e1d280f4889f00146f8444b95da0e32211c4a50845109625484a71ac1108e2518d6081ff12842518e2c81b3128c713409781b2025c07f841d894a385a07fc0ff0896036404b84a51ace089c7c98cd08437126472640ff812e03fc7548097083a03fe04b80ff043612ac7588003000a109210dc0d9012e000c002821a81ff112c04b80ff05ce0014001858d083d086e7038df305de30d207fc42301b2025c10d84a50572112c2a780d9012e03fc2488d67016a33440d181dd014a0eb40e68786880f000c203444d800630d2225c09701b2112625084a51ca110be0028df28437381c24f8ed281b3036407f809704362f6421781791a15111e1d68240843710bc0e580d9012e03fc10d826b175910be04b842f09423c32219c227202910be06c8097085e054c21980ec887712846eb4433839210c62508d44885f03fc04b84a117e9109e25084a31e65)) (q (ReplayFast.packedGroup 6 0x294c67b4591805a32ac65b8cad049232fc29c8cc30b1b13547fc44b7881612da2c0c24909e911d609587b708e915fe1b0831907f61f3a2bec6090af511d6095815d053e0ac40cb8148809f013c23a802d089704ac0ae819d053e0a9c2d0844b047115e6534812a8acb055c1af829f054e1f340ae85a10bd608e223ac3810aca013c23a84d7078e00b44cf84ae88eb135c23a4565870200b42618cdd133e32b209cc227038206fc0f181c3021e03ec0b68138867b00b415c84d90256057419e819c809f0e04027433d892e120c24680fb0e520cf42b2850a8ae33f4c096843180ea09f2027c0db098600b4027857114a634f42188ce48ae33304656843189b210c2027c56d14a603940168cc1058a32bc82b800103862fe407d80f9029e15bc09d8cbd02da0dac027456d805a32dc4cf8cf68ad70fec40b4569882e00722b0c29f054e08e40a5455b839209422a8c4d90c8914c65b785308a7f276c493453b88121f3a0cec12b02ba0a9c156819c89a3150426845319db204ae26c812a8a53072c128438783860e1c2bc4523874a06a227dc31b0a0d0f3e675820719ad0b1665582071959036e16288770c7a0cfc00680db0a4600b41e784970a96151c27d822b0a5215841e390150ad914a67ca8e9e89f70b946a4858d1edd0f3e162863d067e003406d852309aa0f3c26b822b202a15aa1e7cea109b212fc76c42c590ee0b9400680db005a32e46be865b0aa219142ad40db8a4600b429884970a96151c06d863d10ee003419f82e5058a10340c885530a5213ec1e383ce89f70c3c69d42c5858a13ec1e3853f0392000440681bf044e318a27dc0e503ba0ae40d1802b0a7607241d3881511e50b1617284fa81b700b429884970a8e152c43b800d05ca15c406d82c508ea15a206dc2e501b637922b8c2c5195915a665b8cbf08123eca2b3c1c9071a04040de4553839205ea29cc409149a263a291c523005a18f443b833f05ca14e42a984970a96151c2b385690ac20f1c2b6822b00023e4c64e456d800230222b0c5610ad726ac69a4569805a39545b78d491ede04ac0e682211db1159e65c855b8b1a375a2a9c4d70a4618f419f853909aa154426c855b0aa5158611589ab1f263d9a2adc55b13563b222adc02d1356267c7204553805a39544cf8ed88aa3376c26c84d31b22375429ec2291ef114e643b82e50c7a0cfc291802d0a62125c2a585470a720f1c29e8551081a036c3e783ce8aa30b1429fc001182114f616284748a730ae40d1802b0a7214f420687cf081a08ac01689ab14aa333c69d812b074a077c4a3453d805a14ec53e8e4b16be3db409581cd04423b4229dcd3f08a6355a29cc539058a00b46558cb7147232fc204812b074a077c8078cae8a730b14661453189ae148c26a863d067e0e0429884bf09b2340c4d58cf68a63330c26c84b9195d04ae0ae812a88eb0f1c23a44b9845212e2294c0db19d5065614f8483054e08e40ca452789ae0a6c063832f02fa0604034823f08720584285452387e600b4291800d0c7a21dc19f82e50a52125c2a384fb1d42339c21d8e9e89f70cfc29382c509f633aa295c40b1d35149e2938a7d1d3610ec74b45298a523a8426b89ab1d2514a626b82c50a4f33bc672840d061d148e0068d7d070232b228fc22904d90fce016865a87730fcc1dc451d86c218f228dc3a701dd145e0bb8c528a2700046344145872e051205ac3a7073602d4161437d874e0df41cd425181da09440df4511906604441c6450d86c23df44ca45019a1e0f942a385491a26345420684fd845a26ba27dc3a501dd13de6a485491a8913d669d85491a7d132e67284cb19ed13ce1db847489e3055406384ef867e1f0a276c3b70002303a275ccff076e0f3a274cad7177e1b4c73144e7881a0da205ac3fb01691346003811f054e158407c44cb94aa12cc69c44c7853e0a9c11c801c898700b4103c58b040d130626d8ff88967061426f80c688e3151c238448b99fa290c0ab447d874e20da23ac00117f111ce2708fcc88e317142bc446b8002307a234c28b05c5119e2e285a488cb138c0a64281881e0c32103c69314f2047454c810d01f206ac140820688c70dac7f1445586c23f8a003d03f023e001a225c4e31229056e369815b0e5106ce2c481b2889339c4144c00118d50a1627082888093000461a400d801a00a4024863d08c60a120abc4dd02ad111e74d84e31cc510ee1158f92884317e421044319f2e07a410b81bd029a070c0b68f8101f110ae113822b1c1d10860e1857a883b103c1b4c22b135d026618d86ea805b12442498097005a02646948d0708ea112c24c824d1a56115466642418002301204cc02d012e124c24880991b7e0e9c20f8d9d093209340e68dc10482358a15fc00118390266016809701320afc24c8ef2857f025c04c802d1de20e9c24984910842093423e8e12852b00046334099805a025c14a8369057e07341d687cf00de02647c942bf89323d3a14ac02d012e0a540e48379057e0e9c120822108e50afe0e4844708e10a5604b802d052a0e9c0168097057e129470184a104420f760e68e3a857f12940168097094238ec0e68f9d03a62ed214ac4a51c69011e0008c8a805b00b40238cb1005a011c685849109420f9414a80ef1a11023e0f6808f01090a56023802d1a1612842298d10809318f400680490051) (ReplayFast.packedGroup 6 0x151c4e48c0e854308ac67f81c10006078c4e48c0c84f709ec150822b081a12bc01683b1074233b2150c08f081a3ecc20680050f9e33aa13dc005011f074c2578d07011e12bc13d826f03a633d213dc27b03a6023c23a84af0746074c15087268747338c7cb82231a6109ee0e9827b095e341a1d0c547038b07141cd427b83a6023c23a84af19ea34b42738d31097e338c127c933005107f62a385c50ae5071e26f81c6838b0e7c0c8c1bf0842177a047c4af03a600b422f84af03a6341c0e2841d09b212bc0e98191149e34bc1118d31011e093a0e3c54d03fa061413d814c811f044c04741c5805a12bc0e9845f098612bc0e98d0709b212bc20681d304561c9c1d183a1038a29446968d27061e0c344068375068e0c7404f81c71191132e18e830c838b08ac26c84af081a074c01682b91a5e34b42738d31101a151c2ef81c30bf20712263c3ab0306095c0a48239029e29d4056441d883a130e1d28726883b12bc0e98d2b095e074c683841d095e074c11584d9149e34bc4c08d311f2e093e1278ce2883b107425784d90e4e074c1d28d071a5e34b44c084e71a6109ee13d8238896b074c016845e883b136420681d3005a3bcc20e8f59045606444d78f5b0c8a3d72257c40d0f9d11d6115822d1d4911a626c812b02ba158222fca4f0256333220ecb41025638da1c0c40d08163d3213bc34314f9096e2068f4c83a70e0402481d304ee34241db8c01005a000466f8a4704b509e638c833302ce09e403343b988be188a0e9c04903a60ee41c08cf11a1200b426b84971962140407743b9870209de0248a531961074e1c080491962164c5298d0881b707a451540498092074c13b404f8a821332024c02d01b6013c20e80fd08ea09dc1dc81e9009211a425a8d6680931074016804f08ea08ec26f84970092159419e441d84ee10740e9c1c903a611d220ec02d009e11d420e84af156e096e26c80c7030205f4259843104b21ba411f81610296096c28244b5805a0704546822b1ca2095472a44af805a013c23a84c3083911d623a8277009e036c2578ed703d212d45158e06896f18240e244b5809e12bc6c8847501b63b5c13b81e9005a3e5c546822b1daa163429844af88ea09dc02780db005a12bc25f8dd8895f07a449384bf151a375c2c68dda88eb013c2578e6504ee11d40e482211af912be13b81d908eb013c23a84af1be6013c0618e64895f11d402784c3091709bc7034475809e35f42618d6688d3136401684750679107656d812b1be50ee67298b6b025509de027827719a2036c6a3802d0772136424b841d19ce07a465c8f97037a08ac0e584f6883b00b402783b909b2125c13b8cd101b6351c2348d43083a34d465c824909ee174411589af09e20fec263441d9972092420e84f688d3296425943b9809e036c6a38cb919f2089c1dc8f9719cd0ee6027839784de32e213bc02d04ee112c19e4277809e33e40278cb9018700b44cf404f8702013a047cf97042e0e5c0a5404f809e023c06182770772294c26c80c1000211a4273848b1a720edc605448b8476164c603446989b200040168497026613d41db84eb04aa30421dcc02d09b2030465f8255198614e42798cb684ef023c06d80c31982294c2768d3c8187013c04780c303d209dc1dc8469097e33dc1e384ae88d312fc26b8cf6877307a45298277805a32bc4938cc30b1a271465f40c3811e036c68084bf1981013e047804f018613641dc8ccf078e09da1dcca53195509de0008bfa8187023c06d804f198e32ac8118cd8811f030c245808f04eb07240e9c4d91019023e061808f0916013c6ad83a7005a074c6fc82550e4e37f20e9c3a7039a074c7ce8bb084ab15247e540c3811e122c02780db018507162bd857503d60ee2061c4d9198a32b46768133005a0304675858d018633a42738cee818732b4287859314a6132a060c1cb1019023e1c0848b009e036c016859b011e092406080c309b2125c12a84e714a629bc27a846906aa0d7412c81c484ab122c06180db005a013c2cd808f049212d406084d90266354c52f84b7099611a41aa835d205a078c0868123038b149c092c3cd04ed030e0478249005a138c7e5854914c6031c046817d030209d2060c0db009e166c0478249096a00b426c81b3181e35542c68d5114d229ac5338d59018e08ac206902d02da18dc0f18d3d021a11a419f835506ba04946a6839b043a0e8c1d080a10a3207140e380c1018614d429b8690824b1364063818102fa0494293823f0b8e1c9412a860f0aed12d601684b309be06140fe829f029a298c2c68238811f036c027859b19b2167466a808f09ce336a068c40d135d023e06d804f09b206cc2cd808d14a6333c51d80c702aa05f40c0835d1fde034425a808e8b3b28ec259459b805a3304655824909b232fc2c68cc30b3632f429c8cb7147213c22cdca39096516662c68e968b2f135c1e34431824e10c47e9459589ae146a2c8c54906ed122e1c0848a8a2f102c3e7448b809e16442c980db005a16542458cc519d233b466e84d7044e139c7ca83c7092e33ac09f85490a2d122e02780db005a165c137848b09ae125c663824909ce33fc2a48d028b2f09bc68045958b2600b46558caf195a32f412484d7078e32fc24b8bf90a9205dc05c8cc28b270d7c3e683fb1f61164602785910b26294c672459384de))) (q (q (ReplayFast.packedGroup 6 0xbdc184c3090816103479643099e6e103c79142f79b7636c42048dae858b0b146b88d6708123592162cfdb081e103472042a190720dca13fc27f1d4235f42078e9284ff09fc20684091af509fe2958d8684f711047fd426987ee172207ac49901e9099628385030473099421f86128427136c1344209886a0fa422b829a83fb10242ed41d3822203aa0c4c2cd05960fa4339415f9cc2000c620412b865a0b2a08fc3a508f104762508208822b10941ff40238936008a07cc49b03f903be252812a8087126402140b389ae02ca047c1830b120bdc04740db85f6133a064c4e1121d030e09680f8815b0f0c0af408f9066060c0c485a28047151c0644007811e001c65883a703a6367401183f30239001e06183a7015a02ec061808f015a047c00381151bbd030e04780ad023e030c011802d196e33041e480bb033a0e9465e84c1197d001e06d8213074e047c056808f005a001c24b823903b2134407742398426023c056811f074e001405d8d84800f084c1d3811f015a030c0478023005a08e4002827f03b2001c08f80ad011e35bc13d8d6a84ff047c056808f1b02361413dc3c9033908e605d8dd08427047c05680c3011e008c65b8cc10792067465e901f12f232fa0cec34307323f9c15d830a81b7135401140ad8186023c0e98cb51b7a0e9c06d8d63033a35e4161831d015a2ea20cec1d3011e047c6e38cb5074e008c0f48f97151a085c6e2856b073504e63048fd481b7074c0478cb5023e371c06d81d91af1047e1f980228187074c04780c31b3a32c41d3802309c208e408ec0bb1b5101ce109812700e503d62a084c881df02ec6b740c38b2a023c01680ef01860b12077c02309c2023c01680c3195a092424b8549197d030e04781d3000a32d2047c0f501de023c08e83a7018504764c880f583a6023c68383a701de03d477740ef8046023c01680ef0b1a0f92061c25d1a1102b608e8020811f00b409c8207018606740478023005a02b4113811f1f2600142cc411f8a2e023a056c02309aa008c0168fcd018604e4047802d02b202b2061c11f018604e208fc1d3033a023c08f85171d79047e09c819d0679001e003811f203a0a9c07c891503b508262708208815b039400280ac8413152425b4139811e0e9c4c8819d0412023c1d381d30271082604781c9054106762ca808e81df008c27080ee82b30f244e7413981ea38ca047c02309aa056409c827b011d04e60478023005a09540ce408f8272023c10483c902b2244413f409b8b12026a13fcce5199e008c2e8802d0b02125a13dc08f04ba15b2104c023005a3fe40ac8023005a09ec2298fcd1a790566011827f122a04e40478209079205644bc802d079d09fe047820902b2008c01682331ff2335a119c3c912f108261198159004609fc016899f041109fe0168fcd19b108ce016802304aa00b4047827f079205644bc823284ff00b40ac80231f9a15e466c4233833a335a0acc023005a163409c815901de0e9467f826f19d508267e68d0082b3008c0168255027203046758023011a023c5318003181a060c1d5814904660564104823e84f73f346aa4139800a023e0e9827f19ea023c666802d04f604e4671427b83a609ec13fc4b5011f008c26a81d304fe33d4011802d0612349c205826b061a34bc18d808f063d09ee67a827b204634c2184c1d304fe33d41138023005a03bc7ca839f1a5e0df40df427f83a6008c01683091a4e114c13f437d838615242be43098046074c01680c104ff0954697427b83a609ec67a84bf04de338a060c02309c2030213dc023005a07ea11cc02d1f99023e0a786090a15008e011808f1986074c1f38dc8838f00146e4408f8046071c047853b0b2a367a0e3c1c707ce023a0e3c1c7011e008c0e984d70a7636f20e3c1c7047208a40478023005a14ec0df81c30392261c6b24239838e023c1d38023047209ec04783a7004600b435c84691ac908e60e3808f074e008c11c827b8d72363a11cc811011d071e28d808e83771364731418983e6062408740ad9cce37ec572812a811f023c0568023196208a449381e3000a2764656408f8046023c26c8cae811f00b4011808f195e11a4655408f811e008c658408f815a008c0168caf011e06ec65e8005038e32b20ddc80d03861a9c66083c90b1e185c0138399037617742d7839f061102b60e980231969023e0608cbe804702b4047802307ce3452011c0230471095e29984fa804709bc01142518a2a12ea11cc0ad011e09740028e9b0b2a33ba056c08f03a6008c77d8d330866030c71f405580023232011c08f00463aac016837d1cd2340c0ec82071c1d008e128827b09b2023c12e80030762060c1d584c704ae052411c827f0746053c056804b00aa008c08e80a519b50ec664b851b18210946128808f005a0df42348dfc874700b41d1851b1c962d7c3698bf08747336c53786d31741094613d808f04a2001473c425184f6023c1be8cef039209741288e9a86fb001413d42a186fa06fa13dc08f03a63b1c04781d3005a09ec2348e3e84f7023c0e98efb1a660e9c0e4839b04a20e02047c08f04f610343e7840d005a0e6c4ca83e50792344c353825d09ae342213dc27b04de12bc150827b011e00b4115840d07620e8c1d08d00854312bc2068fb304f60a8404743a3881a08ac1d8839b03820e7c0c8800303c6) (ReplayFast.packedGroup 6 0x47e33f811e803b152400e41f9908e0bcc01e836c803f07e400f43ff8a9e0ffa026c04d151106c625581b08833151c233404b8946012a201c49b08e109ce21c82728363015c19c81670042019c1ad8fd1009906b60be81ac81ef06c4085404d81ee12ac327804d0e16142428584d306b506be73e81f71d5d065e0c981af0806065a20bc1530add10460e58d2087ff0dbc1d483ad1dc5069e1ee8ef7034e384a1eec3dd0392072c69743dd87ba33320dbc1b70a890fa60028dbe87b710dc22b80e287631164208835501c507ce18083db07ea00420f7c1f303de03820ffc32b09463fd400d40dd87d20b82059c3b7053a02a4059848101be0ec421a81fe80ef129450a807707bd025609683030129032e06582ce8077182425382cb00760374281408b811602c21fcce51039a385a1fbcdaf1b5a36ec6d88c1b054f0d1441e411f823e0a9c76a436f9a1634441d28d048647138418942ab8646038a14ec3551ffd099e059819506b21202109c5f909b6152c31082130bde0fec10b891f0735035e1ac8314813b035c06a809c806f00dc133850a835b13641b7415d835a0aac14e84e302b90fa622e8008853712747e98fd70c8e3f8c1f4843d08ba0a6c07143f38956081a1f5c32d0c8d0d4e2708352807b00f47ff43e587a60d7416e43d7839a415a039c30300e50f3e38c88a908b20ccc00d84a3007a193c1f88ff101c50efe2d884bc87630d7c0a443ab86561b7207dc74701f50e4e2708ff8870b38d40e58f52820f0b8c40e8106855b1384156437d839207346b6436d87a600221adc1b9098a0e4a188cf2104523ab2131c7fd04c600c210ac3f9042a172a09cc481094602a409c801a809f126402742fd8bc204fc30a816d0c850bae0028e12856f017c2c142b5906a389c72883ad19a10ac60008c64855b104418b411f823e3ac41d48cf2854f0efc75b42a3997e07246d342a185422f7c1138bae854308b41148ba4853f025c24b4123845a3de2090c12102460382133c44504ce3fea14dc38505fa0b2a142cddb0452368211fc005046b000462c418989c20f1a004c00903110826004820883ff002415041f7801212ca077c00901dd0556004815483af00241ad41b580120a120cdc0090335055e0048156832b0024413416b80120faa0aec0090b4501de004807681970024065414980121aba055c0090155031e00480c6818b0024062414180120ada09cc0090545041e004900681c7002414d40e1801208fa06fc32b0c9d03760db839281b30d84240409581ee127c02684f909990216031869d0291012e19584d70a0500ee2508138803b128420d400f8a9616a2004c009003a003c244848300760214583864f0946065412a83ba807706d41958b06803b003c00e8a1d05d6003c58980e301c2001c3448b06803b0024007801d13e611ec07180dd0906012c394841701b100760078b0f08f6038c06e80df090603845238a7f1626105c052840b000e1c043b18b0700762874344800908f6038c06e848d0f7e012c0c3836c8013002400e82a7053e08d201fc4a30a15002600780e301be0df401f8009160e038c06f81b5006102160078084807f003c01f8b07010b001c589403f801e27cc23d848308320df4575803f09c2053c0a98aab09560cac07d89730a16070c1cf85f90c12157c58d403f801e0214555837d065625cc01f8310810b003c4f982a7056203940b580e5001e29fc15680df054e291c0eb80a50ee2074401f8b1a80370cac328400f801e006c04b83ab0329003e00d82d101c20374244847b07ae02140f1800f056a0072007c01b05a2038406e848908f60f5c042819503c6057404a81410382085c2328107001d05061fd81c102822a3c1138af482830e741cd83c917020ea45344095807e02540ca40d98282007204ac01b012e025406c415d891211ec15680dd053e03841eb81f701090256064809481b3122400d82d101c6123407081fe812b09541be401b803619fc0ca406589aa191201fc3cf0329006e1d8801b149e038c07080070d12292a00dc2a7055a076c241848907760ec423d80e301ba00fc5438a9b039a0ea438787db00ca006c5398095082e036400e409581c6038406086891505006e071870f01be1e1c7db89ed00360574433406586fa1edc43f403f890612241dd83b101c6037406f82a7053e03841f281c9039a2afc5a3803f00ca01ac0528735141202547db82350e7d00fe0e681c9157e120c24483bb01c6037406f82a705620a7c1f986ff0ebe0fdc1fd840b003a2d6411a87b71f8228c41af803f0efa162c0cb43f781be03743af80e30dfe11ec24187b5082e1edc01d8a3087e7120c24483bb074e2ccc17983da87cb0a9c15681db090612241dd80e301c20f941d383a916661a245a343e581ba037c3c387db012a06fa1d8c3b116790f3e253835304aa13841be419588f606521d8c0e101c601243448b2a875707ec239837c8747152c1d1424d89a609321d1c4d504990df623d82a709060a7c11a856885d7000c58542138a96084a0dac31b01c6038417540c3893e030a03dc07b002904a621e83ba802f12ac09481b5002d0c16327830486e708b41148d5e84b70dcc6de825b1e890dce19e8f57081e36fa19ec40b0812372207bc4ab01ed0276205809c829306bc0a441b5836a03da0f8c4410775062e0c581f085ef)) (q (ReplayFast.packedGroup 6 0x358400180051826356c211805b1ad602c451f8d6f02220efa02dc3431fce406c16c83c3063635bc16582e903ea016c007432986020ca21d8c1b70a050e4623086228717305c1a28d8e871300146ce4359867214b21abc2f703f2096a106c5a5041a16b201fc4d7007d0c4e28583590a1104f626e831306ae04f21bfc38909010d6624c855484cb135c132416986b205a21bcc33917cd0c8630b8f2a85ff0bfc75283211b190bfe1bc82ff045a3bea1bccd9d0452372217fc22b044e3b1a146c2b3051a1982030c2ff00c20042194c2ff01c50aae19482aa80d320b41d8806886db3bb430b8ee686c712642a18fba8413037c14e820901510cd619a82ff0ca10cbe2518a40864b0cbc19280e2864f0c9c1b1822d0452366a1b1cfd91b150d7e73f811b800231e208cc119023603821a8c4d90365098e02f826284cf0cac0ff80a9059e3fc413383ba82530b3409482ca862f1b7435e8367086e0d42177c1610a1107ae0f583f101c50b9e0008b8a85b70f244ca4283890e0a0c171428d87220f6a129c4d309320dfa125c3330db908de090810a84373e44018416b83f2389a095c02707d502f60138fb5025602f40f583f102d30d94071414b800a358a09ec36301c5045611b884681e3000460c4097800239c203dc07b1e22103c77e407b8816103478340278946009a016c3d5108d009e210802700f605a2013c07b004e0b6c016821a80f7094c04b80f1005a01ec08a81f703b20c5a08ac02d00f6076421c4097829600b404b8db1001a04f204bc07b044e052c04b80f1005a05ac529811482d700b425284331c4d045608a835f202a092a08ac4151f2a0c5a04bc02d012e04540b6810b022205ac03d8253071a10920b5c11502da14940874115851a03f4078802d022a0b9c171816b07860bbc1b681f7122236d21b6c02d1222362a177c0f1005a06be0d78f2685cf03c401680971e3607dc7564115805a0b9c1bc8d9b05be0b8c172800d010201ec6dc810d02220e341df811485cf09bc129428d81e200b479881f71d6236c41b68ee28437000473f40f1843603c40168426843700b410d80f10839086e01680f11dc6346c0e8802705b6000410e8e7e827b01ec6dc813d01ff07344a640f18842086c0b480f1005a129425080ff04a6003403d82b51c5e0734565421b80f605a40ec825282d3094c03d802705b600b410d800102d1086e546802d092612440f183a9039a0aa41cc83fb078606fc2af855d042e17e42eb85af0b0a0e2a078c02d012e094c0788ead029639ec1fe8378829700b404b80f11d5a094c137837881e300b404b84a11e3a094c03d81cd0922086c73d8a8d037e20440f182171c460434078814a8437009c00082da818f102c31b402780f6094c10d802d012e031c71184a91e3a009c1778ead039a08841bc421b804e031c146802d04360b9c2114317894a38aa173ca530809009e013802d018e12946f640c784a6009c016809705ce031c75682ef1cf5031e17380c7062e0bbc146802d14a6362a18bc027005a031c1468a531aed0b9e013802d062e35dc219807a818f00b46d880c708661042063c027005a124475881b31cfd009e17380c7004e108422d843481ff129407f4439894a380221ac2e7005a10762528e2685cf1084173811300f60e3410d42e7851a00b41734379805a025c6d6428d86f20a340168daf086a092c20e8026886b00b41bc828d1dc10de6016809706f210962528e2286f300b404b8dad04a600b404b807b03920de41108eac883b0a340e4802d092210cc4068eae882b128479e4411805a346a202c2ef07db09bc75842db812e00b463a83ed18ee0b6c2528c2e87db025c0168c751836294c63c42db84a60b6c18bc1d900f50b6e016828d188a126420e8113051a00b42508c7f0342094e0168ee3005a101401680971dbe0ffc1cc83c3103a0b8417c825300f607442a780e503ba0ffc0d1802d1b360b6c04b8edf09220aa439383fb08163bb477081b506ba0c5c5e980e3014a110c3c342db805a366c01680971dbe05ac77082e307862442143c3a91a09094e01684148437031c01680971dbe0a34770802d029b294c6cd40c7805a3b8a03dc02d1a0a009e0168d1b005a025c68b807b1a3e055c68c802705c60cfc53e8cb2804f00b404b8d17004e0f54691407b805a025c68b80271a46109401680271a4601ec6798499094a15440a68411199501ee01683fd1965009e016807b0436338401380c719e5009e0168026843700b41298cf3004f01ec25284a10436332c69081cb004d094e016807b04de32ca063cf97044e32ca03dc02d1a09009e01680271f423382013c54f01ca12b40ee802d012e345c24880c703ee06cc0a68d1f1806348c2d8802704d201ec16d828711ee240c2c381bc80f700b404b8d1702d623bc1a58d18804f00b4256814d1a4616c40fb8d1f0922025c68b80c7030205f417083c3004e349404680e104a6048403d414d805a12941f6814d012e345c7d08425801a3382210c499083b00b420e814d1d663b941138db283570c6c54a414d805a36cc016841d042e12440a584211dca08ac79d8c7b029a06ac0008e8104b2060404680e0884300b404b8f19051a3c940168db3005a025c78c8a531e5d10760168d1d1dca06fc0e681c91e7212a4714436d844e04fa0b5c2df09220b8c18c816b0629) (q (ReplayFast.packedGroup 6 0x940fa83f7107a19d41a18db4838f06446b081c7005908ce11e813e834b00b4006814b81f2052c0038db90792069417b839c834b00b407c81a5000e071a0fec409061e0b5c4c7419d868606744c88395061d06960a580f9004a35846b781a5082235c20d2c41d0175052e07c802d004a052c0fe8dc71b5a08cc6e4833d048e06946e1846f09962ea20d2c9af042e132c0d242479b920cf46e38d8d05fe26bc41e8dc3067e0bf2119c02d1b3a08740e583fc83fb03e401680250322071c29c8dba839f09246db41c78cfe36dc1248d9a83630d2c41e4145935e085c0a24191800e03e20a5c0f9024f001c6b040cf819e087207cc02d1ace036c6ed81b11b7e000c61083511b223684142853e81b719fc6eb82491b41033e0e48cb8815b000c60c4091824e036a016c025019e00b40a58d87015a024407c8d871b0610241548cac82070e6c1cf81c681f3151c1c38d79083608cc6c040ad805a02440038d76812300b46be405b894e1a9a016c103015a009407c8091005a064402d819102260e240d082d8838f3e4432741919bba378420482a91975024604880a7019d03e604880cf0a8e0f4406780910a8e0644197823301f106461c3809080b7358c02d8d6c825f0e64185831b073e0b22016c091005a033a056c0ad0122033c01280a708460bc40e340f9800a10946c640ad86f6024200ac11106060052053c54b065d0246067814b0206024405680f9004a029c17480f50a463792056c091015a03e62108d60815b033c2a3854f0206052c0488025015a03e407a8fa502261ae4002887b083e0aec16040f99bc2044c0e3854710ee0b9425082c0815b00946b882c50942357c1cd839f0322132c10b8373174628546ae40a7858a100a048c14b0206033c012809105ee029c6db82a91965029e0568dba8123052c08180cf0122029c21b80f9025d069650a8ba8825f0094204843481f3009407ac1cf107902b635c898f073e0f0c07c84190bf218540fe40a78a8e0fc2048c1030296033c0128091034a071c2048415084e0c3c186833f0636029c27f8252812304bc0128247086e10242e280ad01ea010c1728111012102b62e28547084e36246ca8d8d07360f6c0564247848e10de00281a51b9110d67d982d8825f0b146b8812f0a8e100a097c3f10e8635746b583731ef1040e0678103086a359c6e98551025e375a21ac1a507d1040e0a58ddb1b2236841428103124d109e00284259b92370c29e8d9c815b067405681bc883b0e9433f8d6c880b16bc2ac414b819e04de2a584d5004e125a097cfa31b41008e0e18022819f00940978d7d019e361c13f8d85026e10446bc41159f220b3a067c12f1b0a35f40678d790cfe360c1e48a1f1959033e09780cf1afa19fc6c18115195904be067812f029635bc6d484051bbe044c1c68cc0880b379c01284231bb10bb68028fd6829704bc0678025029610742028427084a0b841764427804a108c212cdab03c23792202c025080a0e1c0e38425000a03ac6ce81c91969109620481131f3e3702202c29b084637241e484051fad0b8617982e088471ae41cf8fd6883b052c212842285db0bb40f4841d022632ec5468ddc85db368c6d382ed1961109606784a7000a07e46df44239bae07846d0441d800a0e3465a414b819e01ac0a5441b868620f21e8c4a30c6908ce251841a825f08cc097867f05d201ac067412f819e08cc24e859105360c0c09782d90342044400a412f85360e22027c04f025e03d21bdc29b07d108ce6b7867f1ada0f446af40cf804a08cc0678d611aee0dec20e84219b66366c089838d196510766dd8db9048e10446d6437b819e36c2170c37b05c1091e123898e882b3ecc6cb40cf800e033a208c3c9131d100e7d98d6c819f033c6be43f1893218d21f5c00118410b660028dc4819f033c1f4423385b208cc6e380051b0908ce16c83eb1aee35e46be867f0466360a1f5c3f107d50ff633f8dc487e3052c2c880051b8a07846ce43eb829619fc174c0051b8237147d18d9c85b30b6417483eb1b72148c33f8de287d70fac6bf8d5b1aee35d41f8867f1b050fc60e5881287d7001c6d98d610226366c0d0867f1b6d0f461eb8caa85d30b646be867f1ace375c6d081cb01d6044c6e942d98b2206c416c8db90a46378a16cc5910362001c6db8d611aee07846cd41b19b62033e0248da080d7128c0fc403d8362134c2ab4025807a00941f983ea804b367c6b2803d004a0ba408883fc804b372c6e880251b9e0fac25181f91b7a20ec65b40259b9637441f584a707a236f465b80bb073e000c16782cd183e0b9416c833f063635941f5803d066e0ce41948bab019e24046c7815301da01ac01243d187d60e1e25381f885830b041cf838701d50246160839f01d6070c201400985e6002201ec3f11af60fac002802d1b79005600a809102510026170803d07a20022178c2f110ed0fc61f583f1095635ec6e88d9f000a36f403c8647087a0bcc65b83d71b9e0ecc20883c305ba075c235441187d60fc42558dcb1af600146de8079080b0e7c1cc43f19af6367c6b283f11b9a044c1fec38d196d0fc66bd83eb05360b521f5cdaf000e372a1edc1c3073e100a0a3c161028d0b560028dbc842b0854267405b80b6287c655405b860e32ac15482c505aa016a1e0c3451ad6207c60943bb8792259202dc54f0782) (ReplayFast.packedGroup 6 0x19414d802c80cb001c6cd8d050816034a016c19b1b390056008802d02020a5c00a8065053600147a2406580ca005601384e31f9a009c09e829b000a3d2400a81a0827b001c79481a1022204f40028f16827b009c13e82fb0429040614b802d002204040ae80288203040400880648203004409e8027000e05d414d8005020105d60ba8f2a827b0a5c0168011027a0a6c16a815d8536001475e826b1e9104f60f48007138a3ca2032c00502b900b6002802d00220ab4016801102b900b60088297000a00b4003813d00ca0ad414d8f4b204636f215ac0071e56408c012429780220a5c002815d055b0a6c7a2415d82ba3c8a14bc00500220a5c00882a3800e3b8214bc29b1ddd0a161b783ff074e3c320e9c1d31f19099e18d831d052e2f62129cf0d17b2123c685424b9d7e09ac33f8f528047089c0118f951ef23e5c013865b1ee1008e1138f791f2e101c7af80eb0c12008a123c67f048e118c75642478816118c7d98ec2844b101c78e41e1879224420d2c0051d49063e0028d06813b004404e80288203196c7a540eb837a0404075409d800a02720b4c02703f502760088169031e00040f0809d034a326204ec02703c2001c1238113013a092c260822501d5092e1c68c0a813b102c54a838d07360c3c18d837508520e7c1a3809d122203ac16783d90396288c3544247991207e463d41e198d6009c0038c6703f231920d5cd27001234620c7c51300023244089838d180d05a6002801102d200040c781ab0536101c63c41ab990e31d40cdc40b05d9063e0038001190e0124635416982ba000463b829b190905760038f4500923bf209ecebd05363aba08dc67f18fd02262028088812706ac323406f8cfe3272016c4e3121d0046008802d09c2000461a83c7204101a60028ef080230044016806909c20f1c1f4406980220fac016c02d079e00140168069012601bc003818f1b5901a6037806881e336740ab8da480d300040038c1a805b0014016806f00d206246b1406980de12c4016c02d023a0014016806f09c20f1c0038dac805b0014037811b01e20b9c15f815700d2054c0164069857e000460b806904022fe422d8c2281bb009c06e40f180de03c208dc13d00de046c0ae402d8ade00b20aec4e10002305c4088bf8827b01bc0038d9a8237000460e8b8b02ae054c2b78c2480df04f40028011023601bc049818f0283001c711406f800a01bc09ec11b023b009c133406f8236004427083c71c4633341d38bb5014a0474037413185f2050208dc0050262046a034c23300d104c60088001008a30c208dc0070022000461740fd9862055c61c40d78cfe0ad2034c2ab00d1024e2708093062a0c64209819a81270d940b4819b0559011e8118c808027104c09e4011800a035c123804709c20f1c02380d70466045402380d701fa138424282f9010a046c008801301260574098411b85f23f4c1f78010822f0fec80240d7808e13841e38117008e035c0da811b079604ac00380011902408c632418f85f2063a06bc117008e06240ab811b00d6000406b867f0a46329420b8b96822f011c0c4811b0002045c0358c56822f062433f852318bd035e5c9841718f902f619680d70179011e013811b022e19fc0238473000e0782123c4e10e320ccc4548a1507be058c2f38312808f19fc0238246822f0a1412984e1022e1c64199824b01ae009c24b85e50762142a08bc67f050a094c08d82c105920b5c08981a109c22f540a9856f022e009c15142d784d63bca164cec11f463a92160cbeb1eb6100476142bb89c20d32153c1391dbd045e1d2811701da0d9c0e58ef484a705d414284e1121e126412981e18546099c78f81e11e390a8e1338ede850b0a1408d4047852a03040234285800e091a129c007023504760e1811d034d091e000813918e908ce1ae84131f81046e2708233121e091c239811b1ea63d540f08ef08237062414d82890092046a123c499046713841198f4f0226009c24b85491de20e1407542338312000464c8c6b034b044c1c68c08829705241ae8125022b0c9403440f9830e1b1206dc39f022902b619c803a805b00046124029815a036c014802d004a052c07c835103ee07640d28c1d184e309420d8c20834b000c65a40ad805200b40a58d9d06a202b207ccd711ac6359c07c841b013635aa07ccd711ac6304c1538d6681b703e401480db0a960f420c8c181024100a60c880f9005a009411980a7048e094c014816d0349094e053800d1b4236ac6ce883d08360d146d2881f1831091e0068d711ace358c41e8343078108f680b808a846700b40c880f9004a36440538d99107a00346c6802507160d0c40f8d94834b0764119823c8323009406d80f90322379c0d281c78812040a0c8c0db032200b401281c7048e08f44c783c908da3672123c1c701b636446d08285202a32e20e3c19101b600946b18d710822359a0c8c02d004a036c07c81a5038e0644170823c8323036c0c841c781f2129c0e3423d998607646d541c783f203e20d2c0db005a36446ed851f1b4106461628d6d055232aa06dc0f9005a036c0a581a51ade36a433f8190834b069433f81c704920a8c10e41c79b3a369c41d8cb0834b357c33f8d6d19560df41d48acb00e635a20c8c2491bc5052e03580f881b700b406d8d6681f306440a580f9005a06940e38dbb1b5a))))) (q (q (q (ReplayFast.packedGroup 6 0xc6164185823a04e209dc003187104d650a88a906660f7c38c816304e60c4a093c4a70299041e1248c9c81eb138c0d9404f860e013a017c06b00e200bc04bcd9b000e3682038c02f004a013e035804900e200bc6d8802901de013c1938dbb01ea09f2027c029074636e40f4867f009d01c60248071005e35da03fc1531fe501c6013802f040e00a2027cdb7151a32ca017c06b005e013c1518049012e01c4013802f020e07ec796822b06120b440d5843b1e52151c03f4107812e01c40178f2b020e03bc7124107802a0c24796822b135e041a04bc04900e2009c0178e7d0276025c01782491e51025e168825506ae3cb411585511e5a04cc79589af035d01c60388127097e013c01780971d9a19fc09a4127824e009c0178eaf133e389209dce7d040e3892093c02f009e01c400a8127097e04d6768840d0f9e33da093c02f00e23abc00a84b91e5901c6024802f00e239f2083cf270476075a04bc523009d01fe7cb8f2b038217840f18615012d01c61378eae809f013c0fc84a3009f00bc77e803380923c8a017c06b14a6013c0178a3505ca01c477182bd0be20dac03f8bd8805f294c0388033020e013c0178bd9063a132c03d82c30cfe0352017c05f02ce019c3fe802f06763ff2019c107000e01c40198ea9020e385c02783511ce2005403d8267061900ce0388f0b1c2e041c038804f024e053c0a98bd900be00cc18d828e824f03a42b7813b02222704738410780e2294c771409787aa16b2038ca5300e203bc02484a5133e3ac2038c04f00e208ec04180491d6239fc14184b91e6d01c6024804f1c4e3cc40388e7f05060c2479b822b1f2a3ccc7bc89af1d62154479a407186a20fb2027c097000e01c40278c65094a081c128409780e2013c63584a5040e025a038ca5300e102760778e5e80e301241af8101009f02740278a530891013e0278071013a001c7888c6b00f618dc7858127061e2f6419f846f026a3aa204ec04900e301c4529835e80e3013c1848a5318f23b8c0068f37013a3cc4187851f067e01c4758409d869626aa027c04f020e013c1e5854b06ee0272083c027016102762a583d50c7a1c84083867f0419013e0c282fb0402027480f804e813b06147f18fd307a60dc433f809c830b294c0c2414789b6051a0c2c28504620a347844147830a062c0a38236851b385c33f8f0d08fe342a118c0490509051e1188146850b0a0c7138ee30cfe092479942839cfe0054713427d9f2e36e213dc81119c105fe70090231c5d04860f78121021905be0b781c902fd094e1dc839105c5024624c809080a705b419f805284a30004735424b845a11da123c0ab09de0522112c0011bd90856707842b08ed075e0008c7683a7312400a8c3282ff07346fc416f998a072c675416b81c205fc11b416985ca05ba09ac22d05f9049e18e828e820b072c5654101894a081a06ac2b90509027617a836281270a343754087824e359a01fc32b007d0056072801480eb03542df403b89aa00ea038c54d0506021a030c40f09f9010633f8e58805b00b400880151c82001c7128027000a07e47194031859e09ec018402d804e00540168cd1000e332c00281f9199900b6016804100c2001c00a806b024e102c154867f1c5901860208005000e009c00a8d6302ea388a020c027002a001471a804902d500b60138015005a001c708800503f2384a016ce17002b01040168061002a159c6a0404180c201d40208cf9022600b40b48d471f2e085c038846480eb00b403080411972089c0138f970cb6351a020c113071a00b60028061002a02747788f09022600b475480411e1604d451a801d1e1e0b941df8f0c8083009c287856f029e054c26a8bd900be1ff414882a50c1a0e3a016c07517b2010402f802c80eb3684013801900ea07e4771407584aa094a030c005002200a403a809309c6204404e801500c2024c03a81010226001c013810503a607e40138d2d104202c410b8f971a61074e68b823b1a3d04162058007004e0534187833f073a0f0c68b816905ba348c172825102090406080800703363472049c093022601d40308011005212fc1c6840b000e009c0a68cf28127001403a8061002a024c2b38cba8127009c0e981d7039208840498ec083af33ec135867f1a95074e0038eb304d619fc79c4075800a01d2029c91d00a501d6008806100ea00a40cdc02702eb102c0a6c0db073501d60038edf000e0532030c015013a00440ba8075000a066c089838d0226001c69381a11a763464013807905e60ecc1da8060833734dc0e4816920ae3daa03ac175002201d4089838d19ee12fc65b407582ea00540088ecb1b9a10cc69b406183ae0b7403a83d300c2038a0bac00502e902b626a80ac82eb0044777800700d63b820aec2170ad504f60a9831e805b058c14840238cfe3c0a00ac005002a008c016813d053634a40e4829b004e138c7e690571ea904f600a802d0ace034e68d80491a51005600280150022034c0cd802881a700b40118015002200a4069810189c62042069c007080e345a011c005002200a404e8015005a008c069829b0495034e011824b00ca09ac02485911e65019675f80491d61008e0cd80070046407c123826b0449008e01184071d5900b6016809d0b2200146858da11de20a6c7718f0d03a2123c5ec82fb03a500b60028591002a) (ReplayFast.packedGroup 6 0x2040d18ea5038f0e3467a41a3836602040bf802700520e040a681c71e9902060ae81b3010200a40d1807b02063a9a0d1c0290cea078c81686751da207d40f08edc8103057433a81b3005200ac0ef81a300f60a14116810303ea020478283c912910a1603d81031e0d068e33a81e31f5505760bf815d03463a9413ec1d919e9068e0ae81a3036605fc13981c7804e1c9c1cf82cf06360a0406b837883730944777415d82fe06cc0dc815d0372068c0d981c71b1d06e60d1817f04e6147c0dc81b301ae00c45eb4273836600a20d1c1b30072068c7b08efb1d8e2d347a68dc90702089c7d580a1013e29f41ce839b08a209c4216834100eb0f6403a41a3836605fc0d1802882ff075c33a81e304e605fc70989271c0505fe0d981d7005206cc33a81f504ba05fa139ce211c1e3eac6b841b3836609cc1338007004e09f408e8eb51d463aec1938d8b1f2a10342738eb707423ae213ec267000e09f408e83270a3e366c773840d135e3bac26b86451dd20a1c1cd427d84fa09cc0038027023a3bb479083271f2a3d0438c84d707f61a9c1ce83c91e8509f6139800704fa0474751828383b233ca13ec273000e09f408e851f1b36035c5e940d1996a34c40688d2c84fb09cc003811d064e25c45f2427383ae099e0c6867506ce28f2131cea9009e3b22085c10b1e1d092e7b4804f1e2108ee51f81110cea078c11d824b205a3aa2125c1e3045a41dc0e08bd884773b6483b8bf6846f3c2c1228efc84633c8479682771e7d0896796804f1dd9085611681c082ff05fc719413b8276385a104c0411c6907e6776841b1dc1075e020802c82db1444783410b881e08b430b89ab027e0cfc28a816d05be27441ad810a83533c2c02781a883a73da406b8bec8353165c7b2415d835205740dcc3e3135506a612e8ed08347097478381d91a7d065e06b8bf2832710cc788417f9c960b6c724415d99ee076475341419ed234d477e81c905a504d60ec839681af054c3a440ad845a04fa016c02d1c7102465ec80f31d51023e287802d811e00b4048814b005d0246016802f011e138400880ad078e0c1c0488de902fe37ac0c98df3026a05dc06b839b02ba04fa06bc1dd034605bc44040918122385c064ce0704de359a048c0911c22031e291867f1c39024604880d703510246700826f1ac101660488fd30192016440d40ad80d600b6020802d028238d2016c0411c6a023c0c28e33015a00b461880c71ac500b607a802d1bdd05fe0e98011185103de07b81b90dd102b60208e031ac6384c71a808f02fe135411083dd0a923ea4056417f9c062ed41138ccd02fe38cc2058fa682ff2ed41138ccd01520fec7d340db875201b2047c08f1c42357c70b840d1992036c017817f02920d5410387cf1c2105fe0478e211abe385c06d8dff02fe092c616417f8a1a00ba047c0db011e05fc1188197009208920cbc049185d05fe0bf80db005e065c055814902da0cfc1aa8207116e01240068e2e832f036c0cb817f011e00bc0228049185e092c700417f832e023c61f80db005e08540a48355040e0124718408f81b600bc1db80db005e03641b081970082023c0eb80491bda18f40bf41d786c20b8c1e189950915023e01783c7011e12440fc419781b600bc6b8819703ae08246ae4231827200ba104c4e502aa0d5410380491ac1081e17980dc83af304c1b98476832f165c017413b809e390206dc0411c2638fc71a8d6301b60504618840d027218dc71940db9c6a05046b18ccd1c6a10ec71d840d094e047471980db0d7104d666283a71bd904261048fc8811f38fc72a8e3119b60d8423e408789b204d2020c087075e021c0208e5b0212023c26c8108808304ec0438e4f03ae010405d413b810e393c0cb8e4508223972047c08f0275021e0cb81d7000e0ae41038231010d081e0eb800704c5065e0eb810909ca065c003802708e6395415c808719a21a9c70b83f902f5065e003844d000e385c72981971caa0ae4043822b1f2e06cc6f94197800e1134003801101ea37ca0b1c4e502c60ccc1ef81970b6d06ce27281b283af081c11b8e451c9e075c7154237840e06147154207840e384470b81851c2a0d0c53e8d5e840f042410382371c4a0d0c7138a7d010d08de11b823b1c6108de71384d9004e021c206822b135e332c717843b0d4e38b2103c185040e08dc131c42f0212000c07a8c34846f042410381fb1aca08dc07a844e840f098c72a82071acd098e084826300060014014827718660b1c6f8426380520b1413b8e4906d2392a128c409029908ee81484e3002206cc6f64237800609dc61942319caa081e1228e40821304241068231000e385c0038207010d08c6084820d1c220d240848d60841b38040038e0680830e94020420784de10ba100c4d70c8904260848e4f030a39140ebc02702ea35aa084c109030a075c01482771c2d075e08481851c2904260eb8109085d075e0eb818503f5075e0848185089d04260c281091c0a381c1a18a7d1ab904260eb81851c8208041a184a31c8200a4113830b027e070418f831b02da078c0a782cb02120d6c7e8403189460ce402f82630061080628f8e5483af06140eb81fb868629f401441d7894606140eb8e4703f6196c72480bb0752333a0fdc51f1c95075e33f81851c9608a40eb824f1c91075e11482c5135d06be2068fa68357)) (q (ReplayFast.packedGroup 6 0x2ac0be818102ae03dc092825901c60c94070861105dd016603881090062055c07b803989ae128c19580df0096158c1324031807200c470980591c22031c70b4059806200e40358e12806300e402c8ef100b200e401880071dbd00c60188059007204e463384d5094602f426a818b04b205ac30689c30946053c0a9850b06722f5205eceef1dea0d3c7f988751062053c12b40598cfe016403ac307005d016601c803100b23bf463581571e163fcc0a9807517b1016602c807f82ae00ba02cc03900b231c4035852318c9016601780310072016403580f7000e3b9c03f8ff317a6053c19980271fa1026e1cf839502d214ba01cc039006201861378028807300e40308e35000e04e4711406189c2009c7fc8039006204e4030838504390186003806080fb0cd43048032807300c4038807d02ae012401c807a80eb04940da4039804e0e4c03e804904de073a018c07500623a9401c80919dbe021e0038ef0807307dc63381851dde0d3c7788039061d00c603a806b00623a8c0038ea8810b31ac0038c64806300bc013825502920d54018407580ea0214701802d83ee00b2042c04900d608340fb807a80eb01d404280871d5a001c75f408782723af475f8027029a102c6c6408580d601c402480270726092475b407d804e138414e815506ba03740f580ca80eb01f403a84e3101a072468b80071a51020e643800718e901f603a818509c620340e48cb5004634a203ac14b00e100c62718087010a00c2029c08f19a900c6055817d030208cc04680e104160be408a401d803a00c401fc189005d007601880f50039008e0cd8d26803b00c4011803f1c2e014c51f801d02223c340738d0a80a7008c01f8ef11d523c2c70b803100ea3bf41a180531e1a0c2c18d8d0b02f2403414c8bd880eb138403e8f0d1a1605e45ec80bd07fe033201fc03100ea007451f81110046032401f802300ea19d40f18fab019228fc088838d197101d6011820900ea076467c407d89c2152414f407580a6033c11390151f2a3512029c67f0061008e0138031000e008c133807d00a601d476f4053804e02c400e808300a6097451f8111003a099c78180e71a11020e33a81e3031a387470f83bb0fa6386203ec023147e0444041807d038e380a041c027006202c400e8a3f0222099c03e808300520e3467b81e11a01020e7058e0d0792287c663407d8cea078c7d5805384ce00a2011c053000e009c0118edf023a01d67778065829a00e62058d9c8047014c003803100ca008c77080390051008e018806500520194013865b03363c1468480bb0752008a032c0270cb6001c0c28eeb1a0a19fc41d8ee880a7014c03280751d7a001c756802702ea014c0328d8d00eb001c03a8eb51d5e0d0c53e8d8a80eb00c401480270cb6066c7678cf7107619fc766406580a6001c032811d1d590196013803109c23f340298007023a3ae408f80ba80c33c747ca82271b59014e0eb80310cfe07641378249197d00fe0d08ed4807309dc7734033807e06dc025403186a2014c1688031007200cc0328ea8806700e401880530106165c12580331e163bf4030800d801a3c3a030c0611b4100ce027803280a700e403e8a3f0222014c7038ea9071a33e2029c07d007201d404d867503c6063449380530121026e51f81111e220e346a4407d8072082403e8ed91d5233e42a98d9080fb00e4104807d0052026c068826f1de103461168141081e027c122828101460adc0cb407d8072082403e80d11b423c2c116824f1e1e26bc1fd89710e322f62068c0390412147c03ec09b1bb500c601c803101b201f413140b9811e393a03ec03900620364125813b010600a401581a9001a094c09a810b1df900c601c811d005201d4018823b0cea0634029c07d033100c60188f11046e3bc2018c03119f2154c76c4031844e026c0188f4504b626ac02980b8806303441228031032d034601881d28137064c6a44075807239541048e171c0e19d40f18926807300e404d89c903c60edc03a800700520bdc081816d058e20cc08881830106001c0688ee7028a3baa068c3b7000e013c068416d876e0892081ce11205a38c204dc0750072020c04d800705ee00ac19381df001a001c1298955044a040c02783211e4d040e1b68eea8137165c01c407b811e38aa03ac06b007306cc0038039013601d403d81f91dbd01ee03a80390366001c03d81031c46144468b41038136001c020810302ba144468f415d848a00a2081c09b0082001c068c5111a3101ee03a8039013606cc0038231005101d60d9802700f601d4040ceef04a23bea03ac075007201ec04081b300521444115809b058e0342040c5111a6501ee01c81b304e6020403d815d02060b1c16d8f0482bb026c78a82771e0d02061398081081a040c139808100ea00e40d98553013634e427382c71a7902060d9827300ea00e4040840b013614447c58d52810305b469f40758072026c0eb40398366001c01c808102fe05747908ead164a3b7c1888f17081200a47d587270142027c186830f12221144138842d06ea01d20aec00702ba3a8c193901519e50576003815d034619d40f182151dc2001c0fa81e11dd5085612e82151e59068e00381a303f307e477341a3800e097479685531a3105760038d9b000e05741149015196505760038dba810305fc0ae8a3f0222) (ReplayFast.packedGroup 6 0xf601f800b895600840b3803d0672015c26a800a80df12ac4cf80248073129401c803f00ce008410781db04be059c002802f055e01ba01cc03f00ce00840b3820f03b6097c1308071005e0abc14a800118d600e4632407182ce00f419c8fd480cb08a44ce403f807e0024038403f80ea01f400484a5000a3bc4032803e81231294009407d801201f203cc293056501360028240805b12ac195802d059e08e4026406385963fdc167401789560a7417980d900f204a40f983f5002e018a044c05f0521011e0028d32807f00240028edf1a0e3bc4777831d074e0b0a009c009002600fc0028001023a319a01fc009000a0242009c00900fa001400480131df606e477840138012001476f8efb1de202247774009894a011c009802f007e002417980d900f2000414e8c6107ca07a40ca8c5f151a2ffa01fc0470026028401f80010092315a050c047002602840248cf28143004c023802f09ae00041e38c5718c6316c2578c1680270014009406d859e0b3418082aa802701b404a8051008e3afc0508cf503fe0cac00d8031059e004c05883b51d8a0f5c05e40a19b1a3b1c3938093873e0cac167408d881a0712036c005008e3afc02380aa80a3014400280471b1a3af40ba8ebe805700ac0ef82ff0f450146002804717923af46c68ead063a2a5475f4047894a011c035804700a200144cf8001023a3072028c051000a267c65a4051800a011c049808d133e01b46df8f79043e086433f80511b8901b6036902307ae0ff2036c06d014202c47a58f7f1ea902867a38f7f1ea101b66e380b11b8501462b781cd075215740a8805100d9024e00284b9133e3722046cbe717523dfc5f4404781860234062802f08e6138400080c7044e011c1b082b30dd60fec209813101420b7405f83cd0125031e0c48c1a811b030c01780c500020c9c0638b93174e408c04640c7818e408c064863d06c2320c60181af18f1032679a8f43035e348a063cc1b06c2070431e8330818b0124061c0050186267c6d640c3800a267411380071b7d010e09680c30ce2076c1088042817b001476140b988120aa204dc337076a0b3a046c51d17c5022e26b832b0189022618e887a80fb00145ea40739dea02c477c4071800a00bc777406f933e0afa030c0051ead014e1868f770d71012e00e8df280770394006401d803a003201bc00d006e08141688037011e03f40174037801a00040018def011e01fc6fb40338732084c1e18088805b012c1bf8032801b003401b81ab006e00b461a803b1856014c01b802d186a00dc0168061001a19fc1f08c3a80c300dc0168c2f186a00dc0168073186e00ec6158053006e00b40068041202e08f461d8c3d0176026c7cf403b806e00b401d800d008200a41de8c3d079226540a38c3e8077003401b8041005a07dc6158053005a00dc61a803b005a003401b80410cfe30ec04583a5017630f2029c51f187d00ee0168037030a30ba009c013065100e61f38c00806f00b401b8085007200b401d8007184232842a98c08807700b4006803b0052014c33f810680a719fc124825d192500ee01c802d0076001c6108c5b044e3e54037403b805a00ec294806e8077001c01cc02d006e00346328c79183600e4641803b18fa014c0fb8c5680a709bc60d403b845609742738f9518ee32041008c7e807331e401c8c57044e3e5408d4039811a06b401c8c81180620ec08d403983de04340c8810e806f00dc0168c6b001a00dc0168139005209746344037801a00dc183802d007200ec0fb806118b500ee64d834300e60c1c0148c99094626ac1858ca10636196c327803b193e0e7c0828c9c807300dc251830702ea00a201bc02d006e04e46474037805a00340c280290946301c2a98c970cb619fc64a883b192500c619a801b03fe0cac019807d060a182c7fb402d8006003600680311c26358c016826f1c0500b6006802d006300bc006803102ae023c70d4031801a00c4047802f02ae397401b851f1c1100de047815700a602e472e814906aa081c03d84af1ad5003600680371a0e00c47788efb1b3a103401c82ff03be01c4777802b017a1f3c0938ede817b07740d388e680e3001c15340399de2319c77d80391dde07dc0d88ef480733bc477d8d9d081a1f3c1534037801a00c401b8c8d0072147c62c4039991a00e46028553005100e62ad8c04806f00dc28f8039001a09f201bc031001a0764699400b801600da01cc00d04ea34a40fb800d007209d46938071001a06c469640718062003413a8d3280b30164069403980620034038851f00723d5a038c00d017a01c475f40bd80e200342ad8d2880e3003409c80710157001c756407189ca204402cc0071a2d00e609c80071e41003601c8059006200340388c7318d214e4635407180e204ac042407181e62e4202cc431001a00e402c802f02ae03dc05580711e1502ae0ab80f7000e04ac0ab8ee700e33fcc0a784d70666009c2834059805e00c401c800d02ae03cc5ee8177054204fa006c43100720164017815700e23aa47858247001901c6003815701ee01ac7518ee701560524123818102fa0d541ae8eeb079604840718161064a18442844059807200c47558031007200bc0598eed000e3c4201cc07100b200c4218804902ae03dc099826d00720c9a02cc0710862016405e8049050502f60a4835d06aa))) (q (q (ReplayFast.packedGroup 6 0xce012802f1d163a4c02a8e9704d6398c0158ce508760ea474d80bb00663a6202ac0571cc60094253802f1d160154001800d01360d6202bc02f1d163a4c01584df00b6405c74c827f1f3d01565df813d1cdd013e749802f005b3a2c1f38ce4803b00ac0208dee801b312c00e8c4900aa3114621804f18a6015c006802d074a311c05d8c51006606746264057809e19fc629404f98860074624804f188e312c00e81fd18910156625801d18920174629840900ae129c02a405d8cfe015e00e800d00ba00bc623401d989600740038c44803b312c00e8c5300ae003460a840d05522ff202bc4a70126312c00e8c530e4e305200ec057003a022c622405780be007402b8c4480bf017c5c6803709c2018c00e8c4480c7310c03181cb00b60032031c80d01da054c620405f803a0f3c622405d97fa312c624883b017231440538c5280af015c0228c4680af314462583c906a6003450f8bfc80ab0534625402d801a148c625401d800e312a006c00d193a00b400e8037189e005465480050a72322a016c05f00120fcc627400d992632740168ca900ae313c02f84e1001a12ac7e68ca7065601ac1678c8b073e02ea016c05f0ba2018c0048c4f00ba0cac02a802c80c700dc606806318be13944088c7080c7017c00e8c4f006e006c1148971079e2e5a02fcc9d000e31fa02bc009002a00da02ac4a500aa09340b280fa80ab2a040c580e103da062c08c810c80230024008405382020072028ce5f008a04740af404d803a37a201cc113009e001422d80e9029e014401c8cf501f20132028c005002a34ca023c40900a5010e0048e23002a3c8201fc3830077061c15d8316807312e400d402b805600e4163803a807300f401c802f007e02cc735403f800e39c201cc03d1cda00e47378e7104ba35d201cc185007a00e45dd8e6b005639c466f8201074e39d40e88698807b00f401f802e807b00f4023803f89b200ac406820101ca05ba01ec02b026e014401f84d9007a0c1c07281fa807f3a3475080e5060e0572015c02b005e039400e803f1cda00ac7378e730686039400e8e7114fa35d201fc02b005e039400e803f04ea33b201fc02b01ca0074021803f04ea338a01fc03f00a309d4674403f807e3e7c0288ce503922034271827e80a30f241a18fe705ca04ba021c0e5003a00ac0218e8f1d0633a40ac8e9c808704cc0218e8b15a62b4473d8ce303920e340de81bf01da067c0f281e704861a1c3418e8d0f9e14ec205822e8087010c01fc4d9007d011e0998ce5039203b40a781bb0ffe06fa021c0e503f633940ac8e7c8057010c022802b01ca007473b804319be39b473883c901760e7c1d48e750006129c1ce8c4307f601b41b28fc08087039400e802b1cd6337c05a8e70807f20340e48ce6805714a4072801d005600fc072801d0cfe3a7a01fcea119ce154c6be402b805602a408b80de805700ac072801d09ca012413d402b81ca007401584e5007a1394408800317f900ae072801d023a00aa01ec81119c500ae272803f007a1394408867f005500fe4088ce8807b001c7448e8709ce35da01cc3330b6e017c0b140359ce2001c735402b99d60304670401b8072001c01a802b00363bf40ab8f0b082e2f64000814318d5006e01582d10035004e02f840f045a004a01cc039056200f40158143005d00f601c82b1007200ac01a8bd308023b9422a802e807300ac0578035005600e4017815700022e4420b8c6e807300ac06c802e806b0024015808f00fe386a015c0350056061482e402ba0ba01a40158015004e0014040402b80120baa009c21b0146027a005d0210013002c13c800b002612a422580090026002c01c80450cfe00f4678802b1a0900f601c80130016135c33f8045000200f40158ea90afe3152015c00b02ae00ac0038da102463c4201ec00b02ae3b9c7518eed02e602b404b4039802619fc048402b800e3c2a010c22b0119002e017800b002600ac33f802100ee011c00284b919e900ae01780ef001200860c7800b805e00ac005800500ee3af477780670386004c33f82d31e99002e009867f005601dc01080050016015400984a900ca08d2010c02b0026019c0b381d50111002e0028efb00563bc4005853b004100ae0158013095203bc028402b805600140098bd51dde3b7c01c867f1df500e618e887b1de100ae077802b000a0024777402b81de002400984a90072001404d8bd51b3a02dc20580a50cfe00aa01cc0ef001201a2018c22b013d008603a8ede802703bc009401b80ea3bc200bc4950926056a009c0210062008413c801300363aa40108017000e3a8a00dc021003600c613c800880370694009c01b0042004c13c8009002e342c0038d0480370084009827909ae002400d800701aa0b0c04c82888037008413c80090026005c26b80011dc63ba403c8c648027008413c8009031e008413c8009006a008413c84a50026006c018800920b900c604a80308037008413c8009094a004c021801b006b0014043401b894a02c4287827909ae00145ea8ef71de63b7c039801b065607fc2d88269059e018c01a81f101e23fc421f8171014a0c8c28185210f0100d60ab86dd18cd008601f80670042083c0ed825f0072015c766803d1d5e33dc1d6803480af00e401f80670042059c10781db04be0abc03a823e806b059c161831b0069) (ReplayFast.packedGroup 5 0x1c0358068800f003c0088045000d0046017800e800f003c0038013002e0064008802e8033006c7514011800e004c0078157002e0044193800900f606fc0e48cf31ef2347a00bc00f005e004c00784e5002e00041e38084802f001c00980110012003c0ab807b076e000460d8c030aa6320a009c053000e004c6f6809d00a6001c0098ded006a00f46bb401380a600d40038ce11aee003c0e480130442397a009c07f0055003e00380530046005c00c801f01ca004c007802d1cd5003e00c8053030a003c0cd80168027006400b80130046001c02980211cbd007e00c8053003e003c00b825d0045007e00c80130046007c02680370076010200fc0190026001c02980ef00a100660028022802f008c0028013000e014c6b98d77002e03bc6ad401781ca0062009c023000e014c002801301ca005c6bb8019830a00a200bc023000a014c00c8013004600140038053030a39ac2198ce08027008c002800700a6004c00b803700820eac6f64017804600140038053002e06146bb4017807a001402981850069004e011801300a6008c0028017001e014c0028d751efe00d200bc023000a014c007800704ba35dc65680471b0e009410f867f002e0ea40e68399037a02ec1e2801f01b50096013899c80270014029800f000e356c6f58cc5006e01046f68227081606fc0b790171bfa00c405280131761008e003803f0066013c02a80090046388c0218f1701ae00045f080130105008e02a804f000e00fc0198053004a008c219800903ae089c7cb81bf1c7a088c0d34055809e00fc0298025000e00cc1138e8b1cf6338c7bf81bf039237ba027c053000e013c00481851cf5013e003803f0066014c012804f030a0162027c007030a10cc71140339b5a0614019403f80a600fc6bc8d8d196a36740048d630ab600ce02980331af100fe0038053007e3b7c02c8e7b0012010c2a98e22807f0614029803f033638cc0078eef1a4e00540e4817b1e9900fe029800901de398201ec027133d00ce0048028806308b404f402d803237b401f803c804b006c73640218006003408e801984ba003a00bc017001e00647488d8304ba3a7a00cc01700ea003a00bce9f000e0614742400f9d26013c73e8e6f001e0064010400f809e39f40078016804300cc6f8400f9d2a339473781cd01fe0aa454683a9143e15742af81bf1d32078c1e185af0bae003c74d4017802e3a5a00cc0190ae23a2a00cc0191d2e3a4c1f080951cf9006600b8e7d1d2615c40164017804a129c00c80551be200c47498e6309d2005c2238e6f004235ea018c06f1cdd00965df8e6f19ca009433f80a51d3609fc01840559cde)) (q (ReplayFast.packedGroup 3 0x3bc40178001010a0d84375828b0636080c16e4011839203ac005400f9a36389c00a81c902f63cda006c0050017014c0038ce7000600d46be800d0096002c26a881108663992005c5531d41000e0c2806b000e000c0058003000e012c006c053000e39c46be80ef007a3992001c06b000e014c0728029001e3a346738e710392000c00682211cca007441082172029003e003806b00d2003c07280290022004c00a806b000e0182009c6530501004600a800701ca00a47b485531a69003e00380e50052003c0088f6308b634d2008c01500d600442b380071a5235241228d428023001c00880391a81004622d8a02801f) (q (ReplayFast.packedGroup 1 0x2c00480011dc6003c6d840018016000c00380011a16001406940018016002400380011c2e012481040018016000c00380150022006c75484d9001a) (ReplayFast.packedGroup 0 0x70006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31787 : (runProg 6 (evenMask 217) (s31787,get4 s31787 0) p31787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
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
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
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
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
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
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h57 h68 h73 h75 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u4 := (R u68 Z141 68)
  have u74 := (R u75 (R u73 (R u65 Z434 65) 73) 75)
  have u77 := (R u75 (R u73 (R u65 Z443 65) 73) 75)
  have u89 := (R u75 (R u73 (R u65 Z446 65) 73) 75)
  have u105 := (R u75 (R u73 (R u65 Z447 65) 73) 75)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u54 := (R u118 Z2734 118)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s31787 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5293,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1430 32),(R Z6074 u105 105),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2308,(R (R Z7042 u74 74) u89 89),Z2308,Z2308⟩,⟨(R Z3180 u54 54),Z7502,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u75 (R u73 Z554 73) 75),Z5514,(R u75 (R u73 Z554 73) 75),(R u75 (R u73 Z554 73) 75)⟩,⟨(R u96 Z1603 96),(R (R Z6308 u77 77) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2479 112),Z7135,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3579,Z7591,Z3579,Z3579⟩⟩,⟨⟨(R u3 Z944 3),Z5649,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u68 Z1859 68),Z6488,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u118 Z2780 118),(R Z7236 u74 74),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z4763,(R Z7708 u89 89),Z4763,Z4763⟩⟩,⟨⟨Z1185,Z5785,Z1185,Z1185⟩,⟨(R u48 Z2048 48),Z6702,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3005,(R Z7419 u77 77),Z3005,Z3005⟩,Z5112⟩⟩,⟨⟨⟨Z267,Z5345,Z267,Z267⟩,⟨Z1480,Z6130,Z1480,Z1480⟩,⟨(R u48 Z2349 48),(R (R Z7075 u77 77) u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3248,(R Z7521 u89 89),Z3248,Z3248⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5539,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1647 96),(R Z6344 u77 77),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7157 u105 105),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3675,(R Z7617 u105 105),Z3675,Z3675⟩⟩,⟨⟨(R u68 Z1021 68),Z5697,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z1950 u54 54),(R Z6530 u89 89),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2823,(R Z7254 u74 74),Z2823,Z2823⟩,⟨Z4875,Z7740,Z4875,Z4875⟩⟩,⟨⟨(R u32 Z1215 32),Z5827,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2138,(R Z6916 u74 74),Z2138,Z2138⟩,⟨Z3041,(R (R (R Z7437 u77 77) u89 89) u105 105),Z3041,Z3041⟩,Z5141⟩⟩,⟨⟨⟨Z309,Z5394,Z309,Z309⟩,⟨(R u32 Z1520 32),(R Z6184 u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2387 112),Z7095,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3335,(R Z7539 u105 105),Z3335,Z3335⟩⟩,⟨⟨Z738,Z5568,Z738,Z738⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6392,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2671,(R (R Z7200 u74 74) u77 77),Z2671,Z2671⟩,⟨Z3828,Z7654,Z3828,Z3828⟩⟩,⟨⟨Z1070,Z5728,Z1070,Z1070⟩,⟨Z1980,Z6578,Z1980,Z1980⟩,⟨(R u118 Z2867 118),(R (R Z7272 u74 74) u105 105),(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨Z5007,Z7767,Z5007,Z5007⟩⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5852,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R Z2188 u74 74),(R Z6964 u105 105),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3077,(R Z7455 u77 77),Z3077,Z3077⟩,Z5189⟩⟩,⟨⟨⟨(R u68 Z386 68),Z5423,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u96 Z1558 96),(R Z6220 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2435 112),Z7116,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3451,Z7569,Z3451,Z3451⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5597,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6436,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2724 113),(R Z7217 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3877,(R Z7689 u89 89),Z3877,Z3877⟩⟩,⟨⟨(R u118 Z1130 118),Z5752,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2016,Z6628,Z2016,Z2016⟩,⟨Z2976,(R Z7401 u77 77),Z2976,Z2976⟩,⟨Z5067,Z7793,Z5067,Z5067⟩⟩,⟨⟨(R Z1359 u74 74),(R Z5895 u77 77),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2255 48),Z6992,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7478 u77 77),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,Z5253⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z5305,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u96 Z1444 96),Z6090,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2312,(R (R Z7046 u74 74) u105 105),Z2312,Z2312⟩,⟨(R u118 Z3189 118),Z7508,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R Z588 u11 11),Z5522,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1627 32),(R Z6316 u77 77),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2483 112),Z7139,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3615,Z7596,Z3615,Z3615⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5661,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1873,(R Z6496 u89 89),Z1873,Z1873⟩,⟨(R u118 Z2784 118),(R (R Z7240 u74 74) u89 89),(R u118 Z2784 118),(R u118 Z2784 118)⟩,⟨Z4808,(R (R Z7712 u89 89) u105 105),Z4808,Z4808⟩⟩,⟨⟨Z1191,Z5791,Z1191,Z1191⟩,⟨(R u112 Z2064 112),Z6712,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R Z7423 u77 77) u89 89),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z5122⟩⟩,⟨⟨⟨Z288,Z5368,Z288,Z288⟩,⟨Z1484,Z6140,Z1484,Z1484⟩,⟨(R u48 Z2359 48),Z7082,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3262,Z7525,Z3262,Z3262⟩⟩,⟨⟨Z678,Z5547,Z678,Z678⟩,⟨(R u96 Z1651 96),Z6356,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2557 113),Z7171,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3708,(R (R Z7636 u89 89) u105 105),Z3708,Z3708⟩⟩,⟨⟨(R u68 Z1027 68),Z5704,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1955,Z6540,Z1955,Z1955⟩,⟨(R Z2834 u115 115),(R (R Z7258 u74 74) u105 105),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z4903,Z7745,Z4903,Z4903⟩⟩,⟨⟨(R u32 Z1221 32),Z5833,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2146,(R Z6937 u77 77),Z2146,Z2146⟩,⟨(R Z3049 u115 115),(R (R Z7442 u77 77) u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z5146⟩⟩,⟨⟨⟨Z346,Z5401,Z346,Z346⟩,⟨(R u32 Z1530 32),(R (R Z6192 u74 74) u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2403 48),Z7099,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3392,Z7544,Z3392,Z3392⟩⟩,⟨⟨(R Z747 u11 11),Z5573,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6402,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R Z2675 u115 115),(R (R Z7204 u74 74) u89 89),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3832,(R Z7660 u105 105),Z3832,Z3832⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5738,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1992,Z6592,Z1992,Z1992⟩,⟨(R u113 Z2924 113),(R (R Z7277 u74 74) u105 105),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z5053,Z7773,Z5053,Z5053⟩⟩,⟨⟨Z1315,Z5859,Z1315,Z1315⟩,⟨Z2203,Z6973,Z2203,Z2203⟩,⟨Z3099,(R Z7460 u77 77),Z3099,Z3099⟩,Z5210⟩⟩,⟨⟨⟨Z475,Z5443,Z475,Z475⟩,⟨(R u32 Z1573 32),(R Z6226 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2458 48),(R Z7120 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3460,Z7577,Z3460,Z3460⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5624,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1843 u4 4),Z6448,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u118 Z2764 118),(R Z7223 u74 74),(R u118 Z2764 118),(R u118 Z2764 118)⟩,⟨Z3881,(R Z7694 u89 89),Z3881,Z3881⟩⟩,⟨⟨(R u118 Z1141 118),Z5767,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2021,(R Z6644 u105 105),Z2021,Z2021⟩,⟨Z2984,(R Z7405 u77 77),Z2984,Z2984⟩,⟨Z5071,(R Z7802 u105 105),Z5071,Z5071⟩⟩,⟨⟨Z1375,Z5946,Z1375,Z1375⟩,⟨(R u112 Z2269 112),(R Z7002 u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3147,Z7489,Z3147,Z3147⟩,Z5261⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z5330,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u96 Z1452 96),Z6100,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2329,(R Z7052 u74 74),Z2329,Z2329⟩,⟨(R u118 Z3204 118),(R Z7512 u89 89),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z5528,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u32 Z1633 32),(R (R Z6324 u77 77) u105 105),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2507 113),Z7146,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3619,Z7602,Z3619,Z3619⟩⟩,⟨⟨Z989,Z5681,Z989,Z989⟩,⟨Z1899,(R Z6504 u89 89),Z1899,Z1899⟩,⟨Z2795,(R (R Z7245 u74 74) u89 89),Z2795,Z2795⟩,⟨Z4838,(R (R Z7717 u89 89) u105 105),Z4838,Z4838⟩⟩,⟨⟨Z1196,Z5813,Z1196,Z1196⟩,⟨(R u112 Z2071 112),(R Z6890 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3026,(R (R Z7427 u77 77) u105 105),Z3026,Z3026⟩,Z5133⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5372,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1501,Z6158,Z1501,Z1501⟩,⟨(R u48 Z2363 48),Z7086,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7530,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z695,Z5558,Z695,Z695⟩,⟨(R u96 Z1655 96),Z6364,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2646,(R (R (R Z7191 u74 74) u77 77) u89 89),Z2646,Z2646⟩,⟨Z3759,(R Z7645 u105 105),Z3759,Z3759⟩⟩,⟨⟨Z1037,Z5712,Z1037,Z1037⟩,⟨Z1959,Z6556,Z1959,Z1959⟩,⟨(R Z2839 u115 115),(R Z7263 u74 74),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z4916,(R Z7750 u105 105),Z4916,Z4916⟩⟩,⟨⟨(R u96 Z1236 96),Z5840,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2162,Z6946,Z2162,Z2162⟩,⟨Z3054,(R (R Z7446 u77 77) u105 105),Z3054,Z3054⟩,Z5167⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5410,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1534 32),(R Z6199 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2408 48),Z7105,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3397,(R Z7549 u105 105),Z3397,Z3397⟩⟩,⟨⟨(R Z774 u77 77),Z5578,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1765,Z6413,Z1765,Z1765⟩,⟨(R Z2679 u115 115),(R (R Z7208 u74 74) u105 105),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3861,Z7666,Z3861,Z3861⟩⟩,⟨⟨Z1098,Z5744,Z1098,Z1098⟩,⟨Z1997,(R Z6602 u105 105),Z1997,Z1997⟩,⟨Z2958,(R Z7288 u74 74),Z2958,Z2958⟩,⟨Z5059,(R Z7778 u105 105),Z5059,Z5059⟩⟩,⟨⟨Z1327,Z5865,Z1327,Z1327⟩,⟨Z2232,Z6980,Z2232,Z2232⟩,⟨Z3105,(R Z7466 u77 77),Z3105,Z3105⟩,Z5224⟩⟩,⟨⟨⟨(R u75 (R u73 Z539 73) 75),Z5463,(R u75 (R u73 Z539 73) 75),(R u75 (R u73 Z539 73) 75)⟩,⟨(R u32 Z1578 32),(R Z6232 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2466 48),(R Z7125 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3515,(R (R Z7581 u89 89) u105 105),Z3515,Z3515⟩⟩,⟨⟨Z922,Z5631,Z922,Z922⟩,⟨Z1847,Z6460,Z1847,Z1847⟩,⟨(R u118 Z2771 118),(R (R Z7227 u74 74) u89 89),(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z4740,(R (R Z7698 u89 89) u105 105),Z4740,Z4740⟩⟩,⟨⟨Z1160,Z5775,Z1160,Z1160⟩,⟨Z2027,(R Z6652 u105 105),Z2027,Z2027⟩,⟨Z2991,(R Z7410 u77 77),Z2991,Z2991⟩,⟨Z5089,Z7849,Z5089,Z5089⟩⟩,⟨⟨(R u75 Z1403 75),Z6054,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2279 112),Z7015,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3154,Z7493,Z3154,Z3154⟩,Z5265⟩⟩⟩,⟨⟨⟨⟨Z247,Z5336,Z247,Z247⟩,⟨Z1471,Z6120,Z1471,Z1471⟩,⟨(R (R Z2344 u77 77) u105 105),(R (R Z7071 u77 77) u89 89),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3228,(R Z7516 u89 89),Z3228,Z3228⟩⟩,⟨⟨Z628,Z5534,Z628,Z628⟩,⟨(R u32 Z1642 32),(R Z6336 u77 77),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7152 u105 105),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3656,Z7610,Z3656,Z3656⟩⟩,⟨⟨Z1016,Z5689,Z1016,Z1016⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6520 u89 89),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7249 u74 74),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,⟨Z4852,Z7735,Z4852,Z4852⟩⟩,⟨⟨Z1200,Z5823,Z1200,Z1200⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6903 u74 74),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3032,(R Z7433 u77 77),Z3032,Z3032⟩,Z5137⟩⟩,⟨⟨⟨Z300,Z5381,Z300,Z300⟩,⟨(R (R Z1515 u77 77) u89 89),(R (R Z6174 u74 74) u77 77),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2377 112),Z7091,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7535,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5562,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1712,(R Z6376 u105 105),Z1712,Z1712⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z7195 u74 74) u77 77) u105 105),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3763,Z7650,Z3763,Z3763⟩⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),Z5716,(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨(R u118 Z1969 118),Z6568,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R Z2861 u54 54),(R Z7268 u74 74),(R Z2861 u54 54),(R Z2861 u54 54)⟩,⟨Z4968,Z7756,Z4968,Z4968⟩⟩,⟨⟨(R u96 Z1245 96),Z5848,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2184 u74 74) u105 105),Z6959,(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3067,(R Z7451 u77 77),Z3067,Z3067⟩,Z5183⟩⟩,⟨⟨⟨Z377,Z5414,Z377,Z377⟩,⟨(R u96 Z1548 96),(R (R Z6206 u74 74) u105 105),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2429 112),Z7109,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3434,Z7561,Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5582,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6420,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z7213 u74 74),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,⟨Z3873,(R Z7672 u105 105),Z3873,Z3873⟩⟩,⟨⟨(R u118 Z1125 118),Z5748,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z2007,Z6618,Z2007,Z2007⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7292 u74 74),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,⟨Z5063,Z7783,Z5063,Z5063⟩⟩,⟨⟨(R Z1355 u89 89),Z5870,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2243 48),(R (R Z6985 u89 89) u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3121,(R (R Z7472 u77 77) u105 105),Z3121,Z3121⟩,Z5236⟩⟩,⟨⟨⟨(R u75 Z545 75),Z5502,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1582 32),(R Z6300 u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2475 112),(R Z7130 u105 105),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3534,(R Z7587 u89 89),Z3534,Z3534⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5644,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u68 Z1853 68),Z6472,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u118 Z2776 118),(R (R Z7231 u74 74) u105 105),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z4756,(R Z7703 u89 89),Z4756,Z4756⟩⟩,⟨⟨Z1167,Z5780,Z1167,Z1167⟩,⟨(R u48 Z2039 48),Z6672,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2996,(R Z7414 u77 77),Z2996,Z2996⟩,Z5100⟩,⟨⟨(R u32 Z1419 32),Z6064,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2287 112),(R (R Z7038 u74 74) u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3158,Z7498,Z3158,Z3158⟩,Z5280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5298,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u32 Z1431 32),(R Z6076 u105 105),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2309,(R Z7043 u74 74),Z2309,Z2309⟩,⟨Z3181,Z7503,Z3181,Z3181⟩⟩,⟨⟨(R u75 Z557 75),Z5518,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1605 96),(R Z6310 u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2480 112),Z7136,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3589,Z7593,Z3589,Z3589⟩⟩,⟨⟨(R u3 Z953 3),Z5651,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u68 Z1860 68),Z6490,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u118 Z2781 118),(R Z7237 u74 74),(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z4772,(R Z7709 u89 89),Z4772,Z4772⟩⟩,⟨⟨Z1186,Z5786,Z1186,Z1186⟩,⟨(R u48 Z2050 48),Z6704,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3006,(R Z7420 u77 77),Z3006,Z3006⟩,Z5114⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5360,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1481,Z6131,Z1481,Z1481⟩,⟨(R u48 Z2350 48),(R Z7076 u77 77),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3258,Z7522,Z3258,Z3258⟩⟩,⟨⟨Z671,Z5540,Z671,Z671⟩,⟨(R u96 Z1648 96),(R Z6346 u77 77),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7160,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3677,(R Z7633 u89 89),Z3677,Z3677⟩⟩,⟨⟨(R u68 Z1023 68),Z5699,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1951,(R Z6532 u89 89),Z1951,Z1951⟩,⟨Z2827,(R Z7255 u74 74),Z2827,Z2827⟩,⟨Z4878,(R Z7741 u105 105),Z4878,Z4878⟩⟩,⟨⟨(R u32 Z1216 32),Z5830,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2141,(R Z6932 u77 77),Z2141,Z2141⟩,⟨Z3044,(R (R Z7438 u77 77) u89 89),Z3044,Z3044⟩,Z5143⟩⟩,⟨⟨⟨Z310,Z5396,Z310,Z310⟩,⟨(R u32 Z1521 32),(R Z6186 u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2389 112),(R Z7096 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3337,Z7540,Z3337,Z3337⟩⟩,⟨⟨Z739,Z5569,Z739,Z739⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6396,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2672,(R (R Z7201 u74 74) u77 77),Z2672,Z2672⟩,⟨Z3829,Z7657,Z3829,Z3829⟩⟩,⟨⟨Z1077,Z5730,Z1077,Z1077⟩,⟨Z1989,Z6580,Z1989,Z1989⟩,⟨(R u118 Z2878 118),(R (R Z7274 u74 74) u105 105),(R u118 Z2878 118),(R u118 Z2878 118)⟩,⟨Z5010,Z7768,Z5010,Z5010⟩⟩,⟨⟨Z1307,Z5855,Z1307,Z1307⟩,⟨Z2189,Z6965,Z2189,Z2189⟩,⟨Z3078,(R Z7457 u77 77),Z3078,Z3078⟩,Z5192⟩⟩,⟨⟨⟨Z403,Z5427,Z403,Z403⟩,⟨(R u96 Z1559 96),(R Z6222 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2436 112),Z7117,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3452,Z7570,Z3452,Z3452⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5600,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6440,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2725 113),(R Z7218 u74 74),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3878,(R (R Z7690 u89 89) u105 105),Z3878,Z3878⟩⟩,⟨⟨(R u118 Z1131 118),Z5760,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2017,(R Z6632 u105 105),Z2017,Z2017⟩,⟨Z2978,(R Z7402 u77 77),Z2978,Z2978⟩,⟨Z5068,(R Z7797 u105 105),Z5068,Z5068⟩⟩,⟨⟨Z1360,Z5930,Z1360,Z1360⟩,⟨(R u48 Z2259 48),Z6999,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3132,(R Z7486 u77 77),Z3132,Z3132⟩,Z5258⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5306,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u96 Z1445 96),Z6092,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2313,(R Z7049 u74 74),Z2313,Z2313⟩,⟨(R u118 Z3192 118),Z7509,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z5524,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u32 Z1628 32),(R Z6318 u77 77),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2484 112),Z7142,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3616,Z7597,Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5662,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z6498 u89 89),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u118 Z2785 118),(R (R (R Z7241 u74 74) u89 89) u105 105),(R u118 Z2785 118),(R u118 Z2785 118)⟩,⟨Z4818,(R (R Z7714 u89 89) u105 105),Z4818,Z4818⟩⟩,⟨⟨Z1192,Z5795,Z1192,Z1192⟩,⟨(R u112 Z2065 112),(R Z6886 u77 77),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7424 u77 77),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z5126⟩⟩,⟨⟨⟨Z289,Z5369,Z289,Z289⟩,⟨Z1485,(R Z6144 u105 105),Z1485,Z1485⟩,⟨(R u48 Z2360 48),Z7083,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3264,Z7527,Z3264,Z3264⟩⟩,⟨⟨Z679,Z5548,Z679,Z679⟩,⟨(R u96 Z1652 96),(R Z6358 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2558 113),(R (R Z7188 u74 74) u77 77),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3710,(R Z7642 u89 89),Z3710,Z3710⟩⟩,⟨⟨(R u68 Z1029 68),Z5705,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u118 Z1956 118),(R Z6542 u105 105),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R Z2835 u115 115),(R Z7259 u74 74),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z4904,Z7746,Z4904,Z4904⟩⟩,⟨⟨(R u96 Z1229 96),Z5834,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2153,(R Z6938 u77 77),Z2153,Z2153⟩,⟨(R Z3050 u115 115),(R (R Z7443 u77 77) u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z5147⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5404,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1531 32),(R Z6194 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2404 48),(R Z7100 u105 105),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3393,Z7545,Z3393,Z3393⟩⟩,⟨⟨Z748,Z5574,Z748,Z748⟩,⟨(R (R Z1761 u66 66) u97 97),Z6404,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R Z2676 u115 115),(R Z7205 u74 74),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3858,Z7661,Z3858,Z3858⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5741,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1993,Z6596,Z1993,Z1993⟩,⟨(R u113 Z2930 113),(R Z7280 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z5056,Z7774,Z5056,Z5056⟩⟩,⟨⟨Z1316,Z5861,Z1316,Z1316⟩,⟨Z2223,(R Z6975 u105 105),Z2223,Z2223⟩,⟨Z3101,(R (R Z7461 u77 77) u105 105),Z3101,Z3101⟩,Z5211⟩⟩,⟨⟨⟨Z478,Z5451,Z478,Z478⟩,⟨(R u32 Z1574 32),(R Z6227 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2461 48),(R (R Z7121 u89 89) u105 105),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3462,(R Z7578 u89 89),Z3462,Z3462⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5625,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1844 u4 4),(R Z6450 u89 89),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u118 Z2768 118),(R Z7224 u74 74),(R u118 Z2768 118),(R u118 Z2768 118)⟩,⟨Z3884,(R Z7695 u89 89),Z3884,Z3884⟩⟩,⟨⟨Z1142,Z5770,Z1142,Z1142⟩,⟨Z2022,(R Z6646 u105 105),Z2022,Z2022⟩,⟨Z2985,(R Z7407 u77 77),Z2985,Z2985⟩,⟨Z5072,Z7806,Z5072,Z5072⟩⟩,⟨⟨(R Z1385 u11 11),Z5951,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u112 Z2273 112),Z7006,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3150,(R Z7490 u89 89),Z3150,Z3150⟩,Z5262⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z5332,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u96 Z1457 96),(R Z6110 u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2335,(R Z7068 u77 77),Z2335,Z2335⟩,⟨Z3207,(R Z7513 u89 89),Z3207,Z3207⟩⟩,⟨⟨(R u68 Z611 68),Z5529,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u32 Z1636 32),(R Z6326 u77 77),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2508 113),Z7149,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3620,(R Z7605 u105 105),Z3620,Z3620⟩⟩,⟨⟨Z993,Z5683,Z993,Z993⟩,⟨(R Z1918 u97 97),(R (R Z6506 u89 89) u105 105),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2796,(R (R Z7246 u74 74) u89 89),Z2796,Z2796⟩,⟨Z4840,(R Z7720 u89 89),Z4840,Z4840⟩⟩,⟨⟨Z1197,Z5815,Z1197,Z1197⟩,⟨(R u112 Z2073 112),Z6891,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3028,(R Z7428 u77 77),Z3028,Z3028⟩,Z5134⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5374,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1507,Z6160,Z1507,Z1507⟩,⟨(R u48 Z2364 48),Z7087,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7531,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z697,Z5559,Z697,Z697⟩,⟨(R u96 Z1656 96),Z6368,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2647,(R (R Z7192 u74 74) u77 77),Z2647,Z2647⟩,⟨Z3760,Z7646,Z3760,Z3760⟩⟩,⟨⟨Z1042,Z5713,Z1042,Z1042⟩,⟨(R u118 Z1960 118),Z6558,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2840,(R Z7264 u74 74),Z2840,Z2840⟩,⟨Z4926,(R Z7751 u105 105),Z4926,Z4926⟩⟩,⟨⟨(R u96 Z1238 96),Z5843,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2176,Z6949,Z2176,Z2176⟩,⟨Z3055,(R Z7447 u77 77),Z3055,Z3055⟩,Z5171⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5411,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1535 32),(R Z6200 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2410 48),Z7106,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3399,(R Z7550 u105 105),Z3399,Z3399⟩⟩,⟨⟨Z777,Z5579,Z777,Z777⟩,⟨Z1770,Z6415,Z1770,Z1770⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z7209 u74 74),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3862,(R Z7667 u105 105),Z3862,Z3862⟩⟩,⟨⟨Z1101,Z5745,Z1101,Z1101⟩,⟨Z1999,(R Z6604 u105 105),Z1999,Z1999⟩,⟨Z2959,(R Z7289 u74 74),Z2959,Z2959⟩,⟨Z5060,(R Z7779 u105 105),Z5060,Z5060⟩⟩,⟨⟨Z1330,Z5866,Z1330,Z1330⟩,⟨(R u75 Z2233 75),(R Z6982 u89 89),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3108,(R (R Z7468 u77 77) u105 105),Z3108,Z3108⟩,Z5227⟩⟩,⟨⟨⟨(R u75 (R u73 Z541 73) 75),Z5483,(R u75 (R u73 Z541 73) 75),(R u75 (R u73 Z541 73) 75)⟩,⟨(R u32 Z1579 32),(R Z6294 u77 77),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2468 48),(R Z7127 u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3528,(R Z7584 u89 89),Z3528,Z3528⟩⟩,⟨⟨Z927,Z5633,Z927,Z927⟩,⟨(R u68 Z1848 68),Z6464,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u118 Z2773 118),(R Z7228 u74 74),(R u118 Z2773 118),(R u118 Z2773 118)⟩,⟨Z4751,(R Z7699 u89 89),Z4751,Z4751⟩⟩,⟨⟨Z1161,Z5776,Z1161,Z1161⟩,⟨Z2028,Z6660,Z2028,Z2028⟩,⟨Z2993,(R Z7411 u77 77),Z2993,Z2993⟩,Z5090⟩,⟨⟨Z1404,(R Z6058 u89 89),Z1404,Z1404⟩,⟨(R u112 Z2280 112),(R Z7018 u105 105),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3155,(R Z7494 u105 105),Z3155,Z3155⟩,Z5266⟩⟩⟩,⟨⟨⟨⟨Z261,Z5337,Z261,Z261⟩,⟨Z1475,Z6124,Z1475,Z1475⟩,⟨(R Z2345 u77 77),(R Z7072 u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3234,(R Z7518 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z634,Z5535,Z634,Z634⟩,⟨(R u96 Z1643 96),(R Z6338 u77 77),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2550 113),(R Z7154 u105 105),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3658,Z7611,Z3658,Z3658⟩⟩,⟨⟨Z1017,Z5692,Z1017,Z1017⟩,⟨Z1924,(R Z6522 u89 89),Z1924,Z1924⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R Z7250 u74 74) u105 105),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,⟨Z4854,Z7737,Z4854,Z4854⟩⟩,⟨⟨(R u32 Z1209 32),Z5824,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R Z6906 u74 74) u89 89),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3035,(R (R Z7434 u77 77) u89 89),Z3035,Z3035⟩,Z5138⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5389,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R Z1516 u77 77),(R Z6178 u74 74),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u112 Z2378 112),Z7092,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7536,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z721 u77 77),Z5563,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1723,Z6380,Z1723,Z1723⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R Z7196 u74 74) u77 77),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3764,Z7651,Z3764,Z3764⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5720,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u118 Z1970 118),Z6572,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R Z2864 u54 54),(R Z7269 u74 74),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z4971,Z7758,Z4971,Z4971⟩⟩,⟨⟨Z1255,Z5849,Z1255,Z1255⟩,⟨(R (R Z2185 u74 74) u105 105),(R Z6960 u89 89),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3073,(R Z7452 u77 77),Z3073,Z3073⟩,Z5184⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5415,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1549 96),(R (R Z6208 u74 74) u105 105),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2431 112),(R Z7111 u105 105),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3436,Z7562,Z3436,Z3436⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5584,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1796,(R Z6422 u105 105),Z1796,Z1796⟩,⟨(R u113 Z2718 113),(R Z7214 u74 74),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3874,Z7675,Z3874,Z3874⟩⟩,⟨⟨Z1127,Z5749,Z1127,Z1127⟩,⟨Z2010,Z6620,Z2010,Z2010⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7398 u77 77),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,⟨Z5064,Z7784,Z5064,Z5064⟩⟩,⟨⟨(R (R Z1356 u74 74) u89 89),Z5871,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2248 48),(R Z6986 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R Z7473 u77 77) u105 105),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩,Z5240⟩⟩,⟨⟨⟨(R u75 Z548 75),Z5508,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1599 96),(R Z6302 u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2476 112),Z7131,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3540,Z7588,Z3540,Z3540⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5645,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u68 Z1854 68),Z6480,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u118 Z2777 118),(R Z7232 u74 74),(R u118 Z2777 118),(R u118 Z2777 118)⟩,⟨Z4757,(R Z7704 u89 89),Z4757,Z4757⟩⟩,⟨⟨Z1173,Z5781,Z1173,Z1173⟩,⟨(R u48 Z2044 48),Z6692,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2997,(R Z7415 u77 77),Z2997,Z2997⟩,Z5104⟩,⟨⟨(R u32 Z1420 32),Z6068,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2295,(R Z7039 u74 74),Z2295,Z2295⟩,⟨Z3164,Z7499,Z3164,Z3164⟩,Z5287⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5303,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u32 Z1432 32),Z6080,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2310,(R Z7044 u74 74),Z2310,Z2310⟩,⟨(R Z3182 u54 54),Z7504,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5520,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u96 Z1606 96),(R Z6312 u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2481 112),Z7137,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3595,Z7594,Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5652,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1865,Z6492,Z1865,Z1865⟩,⟨(R u118 Z2782 118),(R (R Z7238 u74 74) u89 89),(R u118 Z2782 118),(R u118 Z2782 118)⟩,⟨Z4773,(R Z7710 u89 89),Z4773,Z4773⟩⟩,⟨⟨Z1187,Z5787,Z1187,Z1187⟩,⟨(R u112 Z2058 112),Z6708,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3009,(R Z7421 u77 77),Z3009,Z3009⟩,Z5116⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5362,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1482,Z6132,Z1482,Z1482⟩,⟨(R u48 Z2351 48),(R Z7078 u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3260,Z7523,Z3260,Z3260⟩⟩,⟨⟨Z676,Z5541,Z676,Z676⟩,⟨(R u96 Z1649 96),(R Z6348 u77 77),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7167,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3679,(R Z7634 u89 89),Z3679,Z3679⟩⟩,⟨⟨Z1024,Z5700,Z1024,Z1024⟩,⟨(R u118 Z1953 118),Z6535,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2829,(R Z7256 u74 74),Z2829,Z2829⟩,⟨Z4882,Z7742,Z4882,Z4882⟩⟩,⟨⟨(R u32 Z1218 32),Z5831,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2144,(R (R Z6935 u77 77) u89 89),Z2144,Z2144⟩,⟨(R Z3046 u115 115),(R (R Z7440 u77 77) u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z5144⟩⟩,⟨⟨⟨Z320,Z5399,Z320,Z320⟩,⟨(R u32 Z1522 32),(R Z6188 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2390 112),Z7097,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3339,Z7542,Z3339,Z3339⟩⟩,⟨⟨Z740,Z5570,Z740,Z740⟩,⟨Z1749,Z6398,Z1749,Z1749⟩,⟨Z2673,(R Z7202 u74 74),Z2673,Z2673⟩,⟨Z3830,Z7658,Z3830,Z3830⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5731,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1990,Z6588,Z1990,Z1990⟩,⟨Z2891,(R (R Z7275 u74 74) u105 105),Z2891,Z2891⟩,⟨Z5011,(R Z7769 u105 105),Z5011,Z5011⟩⟩,⟨⟨Z1309,Z5856,Z1309,Z1309⟩,⟨Z2191,Z6968,Z2191,Z2191⟩,⟨Z3080,(R Z7458 u77 77),Z3080,Z3080⟩,Z5197⟩⟩,⟨⟨⟨Z471,Z5430,Z471,Z471⟩,⟨(R u96 Z1560 96),(R Z6224 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2456 48),(R Z7118 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3455,(R Z7571 u105 105),Z3455,Z3455⟩⟩,⟨⟨Z883,Z5601,Z883,Z883⟩,⟨Z1818,Z6442,Z1818,Z1818⟩,⟨(R u113 Z2726 113),(R Z7219 u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3879,(R Z7691 u89 89),Z3879,Z3879⟩⟩,⟨⟨(R u118 Z1139 118),Z5764,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2018,(R Z6640 u105 105),Z2018,Z2018⟩,⟨Z2979,(R Z7403 u77 77),Z2979,Z2979⟩,⟨Z5069,(R Z7799 u105 105),Z5069,Z5069⟩⟩,⟨⟨Z1364,Z5942,Z1364,Z1364⟩,⟨(R u48 Z2260 48),Z7000,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3137,(R Z7487 u77 77),Z3137,Z3137⟩,Z5259⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5309,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u96 Z1446 96),Z6096,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2314,(R Z7050 u74 74),Z2314,Z2314⟩,⟨(R u118 Z3193 118),Z7510,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R Z591 u4 4),Z5525,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1629 32),(R Z6320 u77 77),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2485 112),Z7144,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3617,(R Z7598 u105 105),Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5671,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6500 u89 89),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u118 Z2786 118),(R (R Z7242 u74 74) u89 89),(R u118 Z2786 118),(R u118 Z2786 118)⟩,⟨Z4827,(R (R Z7715 u89 89) u105 105),Z4827,Z4827⟩⟩,⟨⟨Z1193,Z5801,Z1193,Z1193⟩,⟨(R u112 Z2067 112),Z6888,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7425 u77 77),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z5127⟩⟩,⟨⟨⟨Z293,Z5370,Z293,Z293⟩,⟨Z1486,Z6148,Z1486,Z1486⟩,⟨(R u48 Z2361 48),(R Z7084 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7528,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z680,Z5550,Z680,Z680⟩,⟨(R u96 Z1653 96),(R Z6360 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2628,(R (R Z7189 u74 74) u77 77),Z2628,Z2628⟩,⟨Z3715,Z7643,Z3715,Z3715⟩⟩,⟨⟨(R u68 Z1031 68),Z5706,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1957,(R Z6544 u105 105),Z1957,Z1957⟩,⟨(R Z2836 u115 115),(R Z7261 u74 74),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z4909,Z7747,Z4909,Z4909⟩⟩,⟨⟨(R u96 Z1232 96),Z5836,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2156,(R (R Z6939 u77 77) u105 105),Z2156,Z2156⟩,⟨(R Z3051 u115 115),(R Z7444 u77 77),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z5160⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5405,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1532 32),(R Z6196 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2405 48),Z7103,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3394,(R Z7546 u105 105),Z3394,Z3394⟩⟩,⟨⟨(R Z749 u11 11),Z5575,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6408 u89 89),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R Z2677 u115 115),(R Z7206 u74 74),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3859,Z7664,Z3859,Z3859⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5742,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1995,Z6599,Z1995,Z1995⟩,⟨(R (R Z2942 u89 89) u105 105),(R Z7281 u74 74),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,⟨Z5057,Z7775,Z5057,Z5057⟩⟩,⟨⟨Z1317,Z5862,Z1317,Z1317⟩,⟨(R u75 Z2224 75),Z6976,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3103,(R Z7462 u77 77),Z3103,Z3103⟩,Z5217⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5453,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1575 32),(R Z6228 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2462 48),(R Z7122 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3465,(R Z7579 u89 89),Z3465,Z3465⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5628,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1845,(R Z6452 u89 89),Z1845,Z1845⟩,⟨(R u118 Z2769 118),(R Z7225 u74 74),(R u118 Z2769 118),(R u118 Z2769 118)⟩,⟨Z3885,(R Z7696 u89 89),Z3885,Z3885⟩⟩,⟨⟨Z1148,Z5771,Z1148,Z1148⟩,⟨Z2024,(R Z6648 u105 105),Z2024,Z2024⟩,⟨Z2988,(R Z7408 u77 77),Z2988,Z2988⟩,⟨Z5077,Z7816,Z5077,Z5077⟩⟩,⟨⟨(R u75 Z1394 75),(R Z6042 u77 77),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2274 112),(R Z7009 u105 105),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3152,Z7491,Z3152,Z3152⟩,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z5334,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u96 Z1458 96),(R Z6112 u77 77),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2342 u105 105),(R Z7069 u77 77),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3211,(R Z7514 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z621,Z5530,Z621,Z621⟩,⟨(R u32 Z1638 32),(R Z6328 u77 77),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2515 113),Z7150,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3652,Z7606,Z3652,Z3652⟩⟩,⟨⟨(R Z1014 u4 4),Z5684,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z6508 u89 89) u105 105),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2797,(R (R Z7247 u74 74) u89 89),Z2797,Z2797⟩,⟨Z4846,(R Z7729 u89 89),Z4846,Z4846⟩⟩,⟨⟨Z1198,Z5816,Z1198,Z1198⟩,⟨Z2084,(R Z6894 u105 105),Z2084,Z2084⟩,⟨Z3029,(R Z7430 u77 77),Z3029,Z3029⟩,Z5135⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5376,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z1513 u77 77) u89 89),Z6164,(R (R Z1513 u77 77) u89 89),(R (R Z1513 u77 77) u89 89)⟩,⟨(R u112 Z2375 112),(R Z7088 u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7532 u105 105),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5560,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1657 96),Z6372,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2648,(R (R Z7193 u74 74) u77 77),Z2648,Z2648⟩,⟨Z3761,Z7648,Z3761,Z3761⟩⟩,⟨⟨Z1044,Z5714,Z1044,Z1044⟩,⟨(R u118 Z1962 118),Z6560,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2846,(R (R Z7265 u74 74) u105 105),Z2846,Z2846⟩,⟨Z4930,(R Z7752 u105 105),Z4930,Z4930⟩⟩,⟨⟨(R u96 Z1241 96),Z5844,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2179,Z6950,Z2179,Z2179⟩,⟨Z3056,(R Z7449 u77 77),Z3056,Z3056⟩,Z5173⟩⟩,⟨⟨⟨Z353,Z5412,Z353,Z353⟩,⟨(R u96 Z1546 96),(R Z6202 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2411 48),(R Z7107 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3432,(R Z7551 u105 105),Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5580,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u3 Z1774 3),Z6416,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z7211 u74 74),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z3863,(R Z7670 u105 105),Z3863,Z3863⟩⟩,⟨⟨(R Z1119 u54 54),Z5746,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2004,Z6608,Z2004,Z2004⟩,⟨Z2962,(R Z7290 u74 74),Z2962,Z2962⟩,⟨Z5061,(R Z7780 u105 105),Z5061,Z5061⟩⟩,⟨⟨Z1351,Z5867,Z1351,Z1351⟩,⟨(R u75 Z2235 75),(R Z6983 u89 89),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3109,(R (R Z7470 u77 77) u105 105),Z3109,Z3109⟩,Z5230⟩⟩,⟨⟨⟨(R u75 (R u73 Z542 73) 75),Z5484,(R u75 (R u73 Z542 73) 75),(R u75 (R u73 Z542 73) 75)⟩,⟨(R u32 Z1580 32),(R Z6296 u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2471 48),Z7128,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3531,(R Z7585 u89 89),Z3531,Z3531⟩⟩,⟨⟨(R Z931 u81 81),Z5635,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1850,(R Z6466 u105 105),Z1850,Z1850⟩,⟨(R u118 Z2774 118),(R Z7229 u74 74),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z4754,(R Z7701 u89 89),Z4754,Z4754⟩⟩,⟨⟨Z1163,Z5777,Z1163,Z1163⟩,⟨(R u48 Z2032 48),Z6664,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2994,(R (R Z7412 u77 77) u89 89),Z2994,Z2994⟩,Z5091⟩,⟨⟨(R u75 Z1406 75),(R Z6060 u89 89),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2281 112),(R Z7019 u105 105),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3156,Z7495,Z3156,Z3156⟩,Z5267⟩⟩⟩,⟨⟨⟨⟨Z262,Z5338,Z262,Z262⟩,⟨Z1476,(R Z6126 u89 89),Z1476,Z1476⟩,⟨(R (R Z2346 u77 77) u105 105),(R Z7073 u77 77),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨Z3235,(R Z7519 u89 89),Z3235,Z3235⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5537,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1645 96),(R Z6340 u77 77),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2551 113),(R Z7155 u105 105),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3660,(R Z7614 u105 105),Z3660,Z3660⟩⟩,⟨⟨(R u68 Z1018 68),Z5694,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1931,(R Z6524 u89 89),Z1931,Z1931⟩,⟨Z2821,(R Z7251 u74 74),Z2821,Z2821⟩,⟨Z4857,Z7738,Z4857,Z4857⟩⟩,⟨⟨(R u32 Z1210 32),Z5825,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z6907 u74 74),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3037,(R (R Z7435 u77 77) u89 89),Z3037,Z3037⟩,Z5139⟩⟩,⟨⟨⟨(R u3 Z306 3),Z5391,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨(R (R Z1517 u77 77) u89 89),(R Z6180 u74 74),(R (R Z1517 u77 77) u89 89),(R (R Z1517 u77 77) u89 89)⟩,⟨(R u112 Z2385 112),Z7093,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3331,Z7537,Z3331,Z3331⟩⟩,⟨⟨(R Z723 u74 74),Z5564,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6388,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R Z7198 u74 74) u77 77),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3826,Z7652,Z3826,Z3826⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5724,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1972,(R Z6574 u105 105),Z1972,Z1972⟩,⟨Z2865,(R Z7270 u74 74),Z2865,Z2865⟩,⟨Z5001,Z7763,Z5001,Z5001⟩⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5850,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R Z2186 u74 74) u105 105),Z6961,(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,⟨Z3074,(R Z7453 u77 77),Z3074,Z3074⟩,Z5185⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5416,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1556 96),(R Z6212 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2432 112),Z7112,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3437,Z7563,Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5585,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6424 u105 105),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u113 Z2719 113),(R Z7215 u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3875,Z7687,Z3875,Z3875⟩⟩,⟨⟨(R u118 Z1128 118),Z5750,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2014,Z6624,Z2014,Z2014⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7399 u77 77),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨Z5065,Z7785,Z5065,Z5065⟩⟩,⟨⟨(R (R Z1357 u74 74) u89 89),Z5872,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u48 Z2249 48),(R Z6988 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z7476 u77 77),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,Z5242⟩⟩,⟨⟨⟨(R u75 (R u73 Z550 73) 75),Z5510,(R u75 (R u73 Z550 73) 75),(R u75 (R u73 Z550 73) 75)⟩,⟨(R u96 Z1600 96),(R Z6304 u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2477 112),Z7133,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3564,Z7589,Z3564,Z3564⟩⟩,⟨⟨Z936,Z5646,Z936,Z936⟩,⟨Z1856,Z6482,Z1856,Z1856⟩,⟨(R u118 Z2778 118),(R Z7234 u74 74),(R u118 Z2778 118),(R u118 Z2778 118)⟩,⟨Z4760,(R (R Z7705 u89 89) u105 105),Z4760,Z4760⟩⟩,⟨⟨Z1175,Z5782,Z1175,Z1175⟩,⟨(R u48 Z2045 48),Z6696,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2998,(R (R Z7416 u77 77) u105 105),Z2998,Z2998⟩,Z5108⟩,⟨⟨(R u32 Z1425 32),Z6070,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2300,(R Z7040 u74 74),Z2300,Z2300⟩,⟨Z3165,Z7500,Z3165,Z3165⟩,Z5288⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 Z184 68),Z5304,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u96 Z1440 96),Z6088,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2311,(R Z7045 u74 74),Z2311,Z2311⟩,⟨(R Z3184 u54 54),(R Z7505 u105 105),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R Z586 u4 4) u11 11),Z5521,(R (R Z586 u4 4) u11 11),(R (R Z586 u4 4) u11 11)⟩,⟨(R u96 Z1607 96),(R Z6314 u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2482 112),(R Z7138 u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3614,Z7595,Z3614,Z3614⟩⟩,⟨⟨Z967,Z5658,Z967,Z967⟩,⟨Z1871,(R Z6494 u89 89),Z1871,Z1871⟩,⟨(R u118 Z2783 118),(R (R Z7239 u74 74) u89 89),(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨Z4779,(R Z7711 u89 89),Z4779,Z4779⟩⟩,⟨⟨Z1190,Z5788,Z1190,Z1190⟩,⟨(R u112 Z2061 112),Z6710,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3018,(R Z7422 u77 77),Z3018,Z3018⟩,Z5120⟩⟩,⟨⟨⟨Z287,Z5363,Z287,Z287⟩,⟨Z1483,Z6136,Z1483,Z1483⟩,⟨(R u48 Z2352 48),(R Z7081 u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3261,(R Z7524 u105 105),Z3261,Z3261⟩⟩,⟨⟨Z677,Z5543,Z677,Z677⟩,⟨(R u96 Z1650 96),Z6352,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2556 113),Z7170,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3680,(R Z7635 u89 89),Z3680,Z3680⟩⟩,⟨⟨(R u68 Z1025 68),Z5702,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1954,Z6536,Z1954,Z1954⟩,⟨Z2833,(R Z7257 u74 74),Z2833,Z2833⟩,⟨Z4900,Z7744,Z4900,Z4900⟩⟩,⟨⟨(R u32 Z1219 32),Z5832,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2145,(R Z6936 u77 77),Z2145,Z2145⟩,⟨(R Z3047 u115 115),(R (R Z7441 u77 77) u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z5145⟩⟩,⟨⟨⟨Z336,Z5400,Z336,Z336⟩,⟨(R u32 Z1523 32),(R (R Z6190 u74 74) u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2402 48),Z7098,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3341,Z7543,Z3341,Z3341⟩⟩,⟨⟨(R Z746 u11 11),Z5571,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1750,Z6400,Z1750,Z1750⟩,⟨Z2674,(R Z7203 u74 74),Z2674,Z2674⟩,⟨Z3831,Z7659,Z3831,Z3831⟩⟩,⟨⟨(R Z1090 u81 81),Z5733,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1991,Z6590,Z1991,Z1991⟩,⟨(R u113 Z2921 113),(R (R Z7276 u74 74) u105 105),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z5035,Z7772,Z5035,Z5035⟩⟩,⟨⟨Z1312,Z5857,Z1312,Z1312⟩,⟨Z2201,Z6972,Z2201,Z2201⟩,⟨Z3092,(R Z7459 u77 77),Z3092,Z3092⟩,Z5203⟩⟩,⟨⟨⟨Z472,Z5436,Z472,Z472⟩,⟨(R u96 Z1561 96),(R Z6225 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2457 48),(R Z7119 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3456,Z7576,Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5603,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1821,Z6444,Z1821,Z1821⟩,⟨(R u118 Z2763 118),(R (R Z7220 u74 74) u105 105),(R u118 Z2763 118),(R u118 Z2763 118)⟩,⟨Z3880,(R Z7693 u89 89),Z3880,Z3880⟩⟩,⟨⟨(R u118 Z1140 118),Z5765,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2019,(R Z6642 u105 105),Z2019,Z2019⟩,⟨Z2982,(R (R Z7404 u77 77) u105 105),Z2982,Z2982⟩,⟨Z5070,(R Z7800 u105 105),Z5070,Z5070⟩⟩,⟨⟨Z1373,Z5943,Z1373,Z1373⟩,⟨(R u48 Z2261 48),Z7001,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3141,(R Z7488 u77 77),Z3141,Z3141⟩,Z5260⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z5312,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u96 Z1450 96),Z6098,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2315,(R Z7051 u74 74),Z2315,Z2315⟩,⟨(R u118 Z3202 118),Z7511,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z5526,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u32 Z1632 32),(R (R Z6322 u77 77) u105 105),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2487 112),(R Z7145 u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3618,Z7601,Z3618,Z3618⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5679,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6502 u89 89),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2787,(R (R Z7244 u74 74) u89 89),Z2787,Z2787⟩,⟨Z4831,(R (R Z7716 u89 89) u105 105),Z4831,Z4831⟩⟩,⟨⟨Z1195,Z5810,Z1195,Z1195⟩,⟨(R u112 Z2070 112),Z6889,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7426 u77 77),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,Z5129⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5371,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1490,Z6156,Z1490,Z1490⟩,⟨(R u48 Z2362 48),Z7085,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7529,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z694,Z5555,Z694,Z694⟩,⟨(R u96 Z1654 96),Z6362,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2645,(R (R Z7190 u74 74) u77 77),Z2645,Z2645⟩,⟨Z3758,Z7644,Z3758,Z3758⟩⟩,⟨⟨(R u68 Z1035 68),Z5707,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u118 Z1958 118),Z6548,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R Z2838 u115 115),(R Z7262 u74 74),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z4910,(R Z7748 u105 105),Z4910,Z4910⟩⟩,⟨⟨(R u96 Z1235 96),Z5837,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2159,(R Z6945 u77 77),Z2159,Z2159⟩,⟨Z3052,(R Z7445 u77 77),Z3052,Z3052⟩,Z5164⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5407,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1533 32),(R Z6198 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2407 48),Z7104,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3395,(R Z7548 u105 105),Z3395,Z3395⟩⟩,⟨⟨(R u75 Z768 75),Z5576,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R Z1763 u66 66) u97 97),Z6412,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R Z2678 u115 115),(R Z7207 u74 74),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3860,Z7665,Z3860,Z3860⟩⟩,⟨⟨Z1095,Z5743,Z1095,Z1095⟩,⟨Z1996,Z6600,Z1996,Z1996⟩,⟨Z2946,(R Z7287 u74 74),Z2946,Z2946⟩,⟨Z5058,(R Z7776 u105 105),Z5058,Z5058⟩⟩,⟨⟨Z1324,Z5864,Z1324,Z1324⟩,⟨(R u75 Z2225 75),Z6979,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3104,(R Z7465 u77 77),Z3104,Z3104⟩,Z5221⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5459,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1576 32),(R Z6230 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2465 48),(R Z7124 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3510,(R Z7580 u89 89),Z3510,Z3510⟩⟩,⟨⟨Z920,Z5629,Z920,Z920⟩,⟨Z1846,Z6456,Z1846,Z1846⟩,⟨(R u118 Z2770 118),(R Z7226 u74 74),(R u118 Z2770 118),(R u118 Z2770 118)⟩,⟨Z3886,(R Z7697 u89 89),Z3886,Z3886⟩⟩,⟨⟨Z1152,Z5774,Z1152,Z1152⟩,⟨Z2025,(R Z6650 u105 105),Z2025,Z2025⟩,⟨Z2989,(R Z7409 u77 77),Z2989,Z2989⟩,⟨Z5083,(R Z7831 u105 105),Z5083,Z5083⟩⟩,⟨⟨Z1395,(R Z6044 u77 77),Z1395,Z1395⟩,⟨(R u112 Z2275 112),Z7010,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3153,Z7492,Z3153,Z3153⟩,Z5264⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5335,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨Z1466,Z6116,Z1466,Z1466⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z7070 u77 77),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3222,(R (R Z7515 u89 89) u105 105),Z3222,Z3222⟩⟩,⟨⟨Z622,Z5531,Z622,Z622⟩,⟨(R u32 Z1640 32),(R Z6334 u77 77),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7151,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3654,Z7609,Z3654,Z3654⟩⟩,⟨⟨(R Z1015 u4 4),Z5686,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6512 u89 89),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2807,(R Z7248 u74 74),Z2807,Z2807⟩,⟨Z4848,Z7733,Z4848,Z4848⟩⟩,⟨⟨Z1199,Z5820,Z1199,Z1199⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6898,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z3031,(R Z7431 u77 77),Z3031,Z3031⟩,Z5136⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5378,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1514 u89 89),Z6168,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2376 112),Z7089,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7533,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5561,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1658 96),(R Z6374 u105 105),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R Z7194 u74 74) u77 77),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3762,Z7649,Z3762,Z3762⟩⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),Z5715,(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨(R u118 Z1967 118),Z6564,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2847,(R Z7266 u74 74),Z2847,Z2847⟩,⟨Z4932,(R Z7753 u105 105),Z4932,Z4932⟩⟩,⟨⟨(R u96 Z1242 96),Z5847,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2183 u105 105),(R Z6952 u105 105),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3066,(R Z7450 u77 77),Z3066,Z3066⟩,Z5180⟩⟩,⟨⟨⟨Z357,Z5413,Z357,Z357⟩,⟨(R u96 Z1547 96),(R Z6204 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2428 112),Z7108,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3433,Z7554,Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5581,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u3 Z1783 3),Z6418,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z7212 u74 74),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z3864,(R Z7671 u105 105),Z3864,Z3864⟩⟩,⟨⟨(R Z1121 u54 54),Z5747,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2006,Z6616,Z2006,Z2006⟩,⟨Z2965,(R Z7291 u74 74),Z2965,Z2965⟩,⟨Z5062,(R Z7781 u105 105),Z5062,Z5062⟩⟩,⟨⟨(R (R Z1354 u74 74) u89 89),Z5869,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2236 u105 105),(R Z6984 u89 89),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3115,(R (R Z7471 u77 77) u105 105),Z3115,Z3115⟩,Z5233⟩⟩,⟨⟨⟨(R u75 Z544 75),Z5487,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1581 32),(R Z6298 u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2472 112),Z7129,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3533,(R Z7586 u89 89),Z3533,Z3533⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5640,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1852,(R Z6468 u105 105),Z1852,Z1852⟩,⟨(R u118 Z2775 118),(R Z7230 u74 74),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z4755,(R Z7702 u89 89),Z4755,Z4755⟩⟩,⟨⟨Z1164,Z5778,Z1164,Z1164⟩,⟨(R u48 Z2038 48),Z6668,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2995,(R Z7413 u77 77),Z2995,Z2995⟩,Z5097⟩,⟨⟨(R Z1408 u89 89),Z6062,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2285 112),(R Z7021 u105 105),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3157,Z7497,Z3157,Z3157⟩,Z5272⟩⟩⟩,⟨⟨⟨⟨Z263,Z5339,Z263,Z263⟩,⟨Z1477,(R Z6128 u89 89),Z1477,Z1477⟩,⟨(R (R Z2347 u77 77) u105 105),(R Z7074 u77 77),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨Z3236,(R Z7520 u89 89),Z3236,Z3236⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5538,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1646 96),(R Z6342 u77 77),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2552 113),(R Z7156 u105 105),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3672,(R Z7615 u105 105),Z3672,Z3672⟩⟩,⟨⟨Z1019,Z5696,Z1019,Z1019⟩,⟨(R Z1948 u54 54),(R Z6528 u89 89),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2822,(R Z7253 u74 74),Z2822,Z2822⟩,⟨Z4858,Z7739,Z4858,Z4858⟩⟩,⟨⟨(R u32 Z1212 32),Z5826,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2136,(R Z6914 u74 74),Z2136,Z2136⟩,⟨Z3038,(R (R Z7436 u77 77) u89 89),Z3038,Z3038⟩,Z5140⟩⟩,⟨⟨⟨Z308,Z5393,Z308,Z308⟩,⟨(R (R Z1518 u77 77) u89 89),(R Z6182 u74 74),(R (R Z1518 u77 77) u89 89),(R (R Z1518 u77 77) u89 89)⟩,⟨(R u112 Z2386 112),Z7094,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3333,Z7538,Z3333,Z3333⟩⟩,⟨⟨Z724,Z5565,Z724,Z724⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6390,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2669,(R (R Z7199 u74 74) u77 77),Z2669,Z2669⟩,⟨Z3827,(R Z7653 u105 105),Z3827,Z3827⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5727,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1977,(R Z6576 u105 105),Z1977,Z1977⟩,⟨(R Z2866 u54 54),(R Z7271 u74 74),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z5005,Z7765,Z5005,Z5005⟩⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5851,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R Z2187 u74 74) u105 105),Z6963,(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,⟨Z3075,(R (R Z7454 u77 77) u105 105),Z3075,Z3075⟩,Z5186⟩⟩,⟨⟨⟨(R u68 Z380 68),Z5417,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1557 96),(R Z6218 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2433 112),Z7115,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3439,Z7568,Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5586,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6428,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2720 113),(R (R Z7216 u74 74) u89 89),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3876,(R Z7688 u89 89),Z3876,Z3876⟩⟩,⟨⟨Z1129,Z5751,Z1129,Z1129⟩,⟨Z2015,Z6626,Z2015,Z2015⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R Z7400 u77 77) u89 89),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,⟨Z5066,Z7792,Z5066,Z5066⟩⟩,⟨⟨(R (R Z1358 u74 74) u89 89),Z5879,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2254 48),(R Z6991 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7477 u77 77),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,Z5247⟩⟩,⟨⟨⟨(R u75 (R u73 Z551 73) 75),Z5513,(R u75 (R u73 Z551 73) 75),(R u75 (R u73 Z551 73) 75)⟩,⟨(R u96 Z1601 96),(R (R Z6306 u77 77) u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2478 112),Z7134,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3572,(R Z7590 u105 105),Z3572,Z3572⟩⟩,⟨⟨(R u3 Z942 3),Z5647,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u68 Z1857 68),Z6484,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u118 Z2779 118),(R Z7235 u74 74),(R u118 Z2779 118),(R u118 Z2779 118)⟩,⟨Z4761,(R Z7706 u89 89),Z4761,Z4761⟩⟩,⟨⟨Z1181,Z5784,Z1181,Z1181⟩,⟨(R u48 Z2047 48),Z6700,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2999,(R Z7417 u77 77),Z2999,Z2999⟩,Z5110⟩,⟨⟨(R u32 Z1426 32),Z6072,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2306,(R Z7041 u74 74),Z2306,Z2306⟩,⟨(R Z3179 u54 54),(R Z7501 u89 89),(R Z3179 u54 54),(R Z3179 u54 54)⟩,Z5291⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31787 ok31787)
