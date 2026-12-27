import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s13142 : Store4 := (node (node (node (node (node (lf 1204359) (lf 17114325179) (lf 136905641074869) (lf 9371927876426256826426)) (node (lf 3825410057) (lf 114912858267791) (lf 140204578889919) (lf 945846091097194532)) (node (lf 828759099802173576) (lf 16711885015) (lf 3277175) (lf 93469629317158)) (node (lf 16443187381) (lf 9445732885817342951584) (lf 8043681221830785957916) (lf 16443187381))) (node (node (lf 900803498022609030) (lf 1548465) (lf 135805189939383) (lf 10805674092)) (node (lf 10478164998020239958036) (lf 14027448465) (lf 3514795) (lf 93469495377956)) (node (lf 103915460010125) (lf 122610245066955) (lf 3441023) (lf 137450362978408)) (node (lf 16577388711) (lf 15503777959) (lf 8043600158137004769310) (lf 16577388711))) (node (node (lf 927837191354310790) (lf 127007486189767) (lf 69827377979451) (lf 13557383329)) (node (lf 1351717) (lf 14564368595) (lf 3424565) (lf 81371109064724)) (node (lf 105015105872015) (lf 14832853149) (lf 9371657641756916432920) (lf 134153975529580)) (node (lf 8254890043) (lf 69826438094895) (lf 9371909846634584522782) (lf 8254890043))) (node (node (lf 29139004497941) (lf 972891882211819656) (lf 2072701) (lf 141303619682412)) (node (lf 1035927981531652230) (lf 122609976631495) (lf 3293523) (lf 1071967772995338276)) (node (lf 12282405011) (lf 17114587351) (lf 9371657643955939688476) (lf 12282405011)) (node (lf 12685107381) (lf 1153054011731607728) (lf 8043744282121173909550) (lf 12685107381)))) (node (node (node (lf 11208351879) (lf 12819226783) (lf 1135041812513849524) (lf 88520082391048)) (node (lf 972878685320454292) (lf 131406606491851) (lf 9445881518900173848766) (lf 91268861198374)) (node (lf 129205167038635) (lf 14564368537) (lf 3506553) (lf 1098969576328986662)) (node (lf 16443154597) (lf 16242262246) (lf 8043744272225569259548) (lf 16443154597))) (node (node (lf 112711552868493) (lf 1450145) (lf 9150697582724241866934) (lf 88520619311124)) (node (lf 516127) (lf 14027399313) (lf 3457297) (lf 11409670248)) (node (lf 846773498580123788) (lf 999920078253867210) (lf 8043483056850111528976) (lf 1071967775277039686)) (node (lf 3825639449) (lf 66528037642281) (lf 7379535385880762466334) (lf 3825639449))) (node (node (lf 10035389090458612408328) (lf 1035945575865450695) (lf 140204713140459) (lf 111063963279430)) (node (lf 12080971941) (lf 16443449557) (lf 3473729) (lf 111062084255780)) (node (lf 8781505959783715618958) (lf 16980353229) (lf 7896026202248525037592) (lf 1098993765584830546)) (node (lf 12819325099) (lf 132507191861423) (lf 9371927861033094037534) (lf 12819325099))) (node (node (lf 99516339626131) (lf 1053962173398221003) (lf 114852675792889672658288700) (lf 93467616018440)) (node (lf 57727112241161) (lf 1108007568621101266) (lf 3408225) (lf 945846088681275428)) (node (lf 12550856851) (lf 17114587295) (lf 6862972507520915324956) (lf 12550856851)) (node (lf 12685058205) (lf 16443662547) (lf 8043744286519220420662) (lf 12685058205)))) (node (node (node (lf 22541666230281) (lf 516145) (lf 140204444672231) (lf 10805690508)) (node (lf 6107160605) (lf 8781650092566125297862) (lf 1056881) (lf 115462278053970)) (node (lf 128655344107691) (lf 1794139) (lf 3244411) (lf 115462278299730)) (node (lf 9002857885867424645268) (lf 958573) (lf 9371927859933582409756) (lf 9002857885867424645268))) (node (node (lf 112161729937549) (lf 1671368) (lf 113643749955258445145505848) (lf 134151224279156)) (node (lf 1318945) (lf 185823505596499) (lf 3424537) (lf 9530343528)) (node (lf 97318524510351) (lf 1126021967331868874) (lf 6862891440528599253016) (lf 1098987168515031110)) (node (lf 12416639145) (lf 16846250187) (lf 8043618172535514284062) (lf 12416639145))) (node (node (lf 97316511015049) (lf 1035945575865442438) (lf 140204578660539) (lf 13557309544)) (node (lf 161631833489447) (lf 9003002018649834406036) (lf 3211591) (lf 7748524313849688014884)) (node (lf 11879702701) (lf 8523604059) (lf 8043618169236979400728) (lf 137447141638248)) (node (lf 1126004373065261226) (lf 140203773255855) (lf 7600959370658021179432) (lf 1126004373065261226))) (node (node (lf 954862087250813074) (lf 128657491869899) (lf 1153060609606779068) (lf 81373391061012)) (node (lf 101716168335525) (lf 5973401685) (lf 3514795) (lf 1098968476817358884)) (node (lf 102266796671122) (lf 1827025) (lf 7896026204447548293148) (lf 102266796671122)) (node (lf 4228341791) (lf 2023667) (lf 8043681238323460374586) (lf 4228341791)))) (node (node (node (lf 110512261111943) (lf 1564857) (lf 136905775308983) (lf 13557309580)) (node (lf 745503) (lf 5436465169) (lf 2105585) (lf 134149814780012)) (node (lf 103915460059301) (lf 8255135827) (lf 3539325) (lf 115460130308178)) (node (lf 16577405111) (lf 16040911047) (lf 6715398556030482104350) (lf 16577405111))) (node (node (lf 927828394321764486) (lf 179225630408775) (lf 1153058410315055288) (lf 141298250907684)) (node (lf 1319071) (lf 1089990970819895442) (lf 3260711) (lf 8781388850795878055956)) (node (lf 96218744414351) (lf 8389369885) (lf 6420178589958019465240) (lf 13556875368)) (node (lf 12416524441) (lf 68727060930637) (lf 9371783745845017919518) (lf 12416524441))) (node (node (lf 7674638256168252833928) (lf 14564270279) (lf 9372081034555501002938) (lf 130852689133672)) (node (lf 819750800968704134) (lf 7986667591) (lf 3162451) (lf 9002902910864219226148)) (node (lf 11879686313) (lf 14967070927) (lf 6862900449926877265948) (lf 11879686313)) (node (lf 4094074909) (lf 62129856946281) (lf 7896026214343152943150) (lf 4094074909))) (node (node (lf 5838921753) (lf 990906280989769868) (lf 115457138711704186634747966) (lf 93468421619732)) (node (lf 97318121808009) (lf 5973286937) (lf 3482023) (lf 1098968476817391652)) (node (lf 133053390700690) (lf 1810593) (lf 8855274910680699322396) (lf 133053390700690)) (node (lf 8523341855) (lf 2007157) (lf 8043744288718243676218) (lf 8523341855))))) (node (node (node (node (lf 1196166) (lf 12819292335) (lf 1135043461982863572) (lf 9371927891819419615318)) (node (lf 84628054252200188107194376) (lf 122609439695047) (lf 9445881521099734106302) (lf 90169349570596)) (node (lf 828759099802157192) (lf 14564384921) (lf 3424633) (lf 111061815328806)) (node (lf 12685058213) (lf 1925351) (lf 8043699236229295472668) (lf 12685058213))) (node (node (lf 900812294115631238) (lf 1548449) (lf 9372063017957968363734) (lf 130852689379438)) (node (lf 990895282853224596) (lf 14027432137) (lf 3547567) (lf 111061681422372)) (node (lf 6936768500368374268044) (lf 138003676356819) (lf 3506559) (lf 134151828045932)) (node (lf 135802505322663) (lf 1108016365720617126) (lf 8855256897381701435422) (lf 135802505322663))) (node (node (lf 1187857) (lf 127008023060679) (lf 68727731871803) (lf 11409825896)) (node (lf 99517413531813) (lf 14832804051) (lf 3375425) (lf 909818395200110628)) (node (lf 131403384938639) (lf 14832804045) (lf 6715371531134182948888) (lf 137452510462060)) (node (lf 8254906427) (lf 140203907735783) (lf 8855419026968287068190) (lf 8254906427))) (node (node (lf 46731190542357) (lf 120410416455883) (lf 68727732084845) (lf 137449758998636)) (node (lf 1384489) (lf 135804116164807) (lf 3342675) (lf 1098989370759610404)) (node (lf 12550840467) (lf 14967038111) (lf 7379454319987958022172) (lf 12550840467)) (node (lf 12685107373) (lf 140753663295664) (lf 8043618184630142189620) (lf 12685107373)))) (node (node (node (lf 13355835527) (lf 17114325167) (lf 2023543) (lf 738678858701897736)) (node (lf 972878685320454280) (lf 122609439694991) (lf 1056895) (lf 91268861231142)) (node (lf 129205167055019) (lf 16711885001) (lf 3539321) (lf 1098969576329019430)) (node (lf 16443154581) (lf 893033) (lf 8855419025868775440412) (lf 16443154581))) (node (node (lf 112711552966797) (lf 9445588753034933305504) (lf 9372063017957162926262) (lf 13557309582)) (node (lf 778271) (lf 1728595) (lf 3490065) (lf 11409670252)) (node (lf 846771849111306380) (lf 1126021967399051474) (lf 6862900443329807499280) (lf 1107996572296069190)) (node (lf 3825541145) (lf 16846282987) (lf 7600896314765679738910) (lf 3825541145))) (node (node (lf 79724190736521) (lf 963883583378350214) (lf 139105067163867) (lf 108862456528966)) (node (lf 12081004709) (lf 134704738771093) (lf 3506497) (lf 93469495066660)) (node (lf 3288719377) (lf 14832738461) (lf 8855256894083166552088) (lf 130849266565224)) (node (lf 16845889723) (lf 140203773485263) (lf 7379481348182792060968) (lf 16845889723))) (node (node (lf 117108525670547) (lf 119860593524939) (lf 114852675792886373586534460) (lf 111059802062856)) (node (lf 57727112224777) (lf 1108004270019068102) (lf 3440993) (lf 945846088949710884)) (node (lf 16308986039) (lf 106390194915959185433296928) (lf 8043564128240474112028) (lf 16308986039)) (node (lf 16980091061) (lf 2007283) (lf 8855401025763917086774) (lf 16980091061)))) (node (node (node (lf 1188972293469110281) (lf 1056831) (lf 140204444672215) (lf 91270270779430)) (node (lf 483357) (lf 8191291231262545068174) (lf 2105599) (lf 13557137512)) (node (lf 128655344124075) (lf 8255152219) (lf 3391869) (lf 13557383272)) (node (lf 1499191) (lf 892965) (lf 6715371534432717832222) (lf 1499191))) (node (node (lf 112161730035853) (lf 1736904) (lf 113643749955257345633878072) (lf 747687708901818404)) (node (lf 270365) (lf 120410953392339) (lf 3490073) (lf 134149948997736)) (node (lf 97318524477583) (lf 6241869853) (lf 7895909108658213191704) (lf 1126008766681907270)) (node (lf 16711622839) (lf 16846250155) (lf 8855274911780210950174) (lf 16711622839))) (node (node (lf 114908697059465) (lf 1646665) (lf 138004481663163) (lf 13557309548)) (node (lf 161631833538599) (lf 65426781003847) (lf 3260743) (lf 891802893152731172)) (node (lf 11879702697) (lf 6376054815) (lf 8043744270026546003992) (lf 1108019656671527016)) (node (lf 4094124085) (lf 9372026984762366017742) (lf 8855337967672552390696) (lf 4094124085))) (node (node (lf 954862087519273109) (lf 14027432139) (lf 1153060609204125884) (lf 90169484083236)) (node (lf 92919941079177) (lf 5973401625) (lf 3539297) (lf 1107975676206317604)) (node (lf 133053390700724) (lf 1826977) (lf 8043600157037493141532) (lf 133053390700724)) (node (lf 4228309023) (lf 16846315731) (lf 8043699252721969889338) (lf 4228309023)))) (node (node (node (lf 110512261177481) (lf 1564849) (lf 140204310421719) (lf 115459526590546)) (node (lf 6107389983) (lf 7583965201) (lf 3350935) (lf 747678911533727764)) (node (lf 95119232770189) (lf 121510733439179) (lf 3359103) (lf 11409391720)) (node (lf 135802102669479) (lf 16040911015) (lf 7895990176750040891422) (lf 135802102669479))) (node (node (lf 927837190414786694) (lf 179226167279687) (lf 1153058410180837560) (lf 91270270484518)) (node (lf 1319069) (lf 1089990970954113170) (lf 3309863) (lf 909818394126368788)) (node (lf 131403384971431) (lf 14832853205) (lf 6862900447727854010392) (lf 134153975529576)) (node (lf 16711622825) (lf 1957999) (lf 8043699237328807100446) (lf 16711622825))) (node (node (lf 1220755) (lf 13490512009) (lf 9372081034554964132026) (lf 141303619682408)) (node (lf 1035927981531660455) (lf 119311441748167) (lf 3195219) (lf 945866983428735012)) (node (lf 11879686289) (lf 17114587355) (lf 7895918118056491204636) (lf 11879686289)) (node (lf 8389107765) (lf 111225898279995991998988336) (lf 8043618181331607306286) (lf 8389107765))) (node (node (lf 5838921759) (lf 1695823) (lf 115457138711704186097745982) (lf 111060607664148)) (node (lf 101716168319113) (lf 8120901657) (lf 3506545) (lf 1125990074984267812)) (node (lf 93091568025198314593222676) (lf 1777873) (lf 9150422815860589019164) (lf 93091568025198314593222676)) (node (lf 12819325111) (lf 68727597867093) (lf 8855419042361449857082) (lf 12819325111))))) (node (node (node (node (lf 9597689991) (lf 12819292319) (lf 1135043461982863540) (lf 88520619204628)) (node (lf 101715094446217) (lf 131405532717255) (lf 9445881521099733975230) (lf 90169349603364)) (node (lf 102816082665643) (lf 14564368585) (lf 3449251) (lf 111061815361574)) (node (lf 16443220149) (lf 1990887) (lf 8043708243428550230044) (lf 16443220149))) (node (node (lf 900812294652502150) (lf 1515697) (lf 9372063017957968363702) (lf 134151224262772)) (node (lf 990895282853224588) (lf 16174948557) (lf 3293449) (lf 90169483788324)) (node (lf 846773498580123812) (lf 138003676356811) (lf 3539327) (lf 945866985710436422)) (node (lf 1107989974287311014) (lf 8121098345) (lf 9150404802561591132190) (lf 1107989974287311014))) (node (node (lf 1225023082331373585) (lf 127007083520135) (lf 69827243499579) (lf 11409825900)) (node (lf 98967590600869) (lf 16443416787) (lf 3408193) (lf 747687705076613156)) (node (lf 8781505959783715651750) (lf 16980353237) (lf 7895963151853741735960) (lf 115455969525842)) (node (lf 12685107371) (lf 140203907735759) (lf 9150566932148176764958) (lf 12685107371))) (node (node (lf 46732801155093) (lf 129206509478091) (lf 68727732084797) (lf 1108016361022341230)) (node (lf 22542605918217) (lf 135804653068487) (lf 3391829) (lf 1107996570014367780)) (node (lf 16308986037) (lf 17114587343) (lf 8043537106642709839900) (lf 16308986037)) (node (lf 16980091067) (lf 16577896691) (lf 8043744285419708792884) (lf 16980091067)))) (node (node (node (lf 13356032135) (lf 17114325151) (lf 69827109511255) (lf 747686057956655112)) (node (lf 253981) (lf 131405532717199) (lf 1056893) (lf 11409653864)) (node (lf 102266259734699) (lf 14564270233) (lf 3187075) (lf 108863060508742)) (node (lf 134702591025301) (lf 958569) (lf 9150566931048665137180) (lf 134702591025301))) (node (node (lf 94568470151309) (lf 14295867593) (lf 9372058511608756486326) (lf 10805690472)) (node (lf 122058542678175) (lf 185823237144659) (lf 3178773) (lf 13557153896)) (node (lf 846773498580074636) (lf 1126021967399051466) (lf 8043492064049366286352) (lf 1126010970805583942)) (node (lf 8120639513) (lf 16040943819) (lf 7822257243650597011486) (lf 8120639513))) (node (node (lf 97316511015053) (lf 1035941177416278150) (lf 139105067163835) (lf 108862456561734)) (node (lf 1368103) (lf 16443482325) (lf 3522881) (lf 93469495099428)) (node (lf 3288670225) (lf 6376087639) (lf 9150404799263056248856) (lf 134148204101736)) (node (lf 138001528610987) (lf 140203773452495) (lf 7896026211044618059816) (lf 138001528610987))) (node (node (lf 810733705035423890) (lf 128656686547147) (lf 139105067245757) (lf 111059802095624)) (node (lf 89464347826477860678582280) (lf 1108007568621101254) (lf 3473761) (lf 90167202086948)) (node (lf 16308953235) (lf 1827037) (lf 8043591149838238384156) (lf 16308953235)) (node (lf 12684992669) (lf 16846348531) (lf 9150548930943806783542) (lf 12684992669)))) (node (node (node (lf 92918464454791) (lf 96718788214909369626001440) (lf 140204444672183) (lf 11409825932)) (node (lf 745501) (lf 8781650092566125297806) (lf 2105597) (lf 9396125800)) (node (lf 97318390292645) (lf 6376087635) (lf 3416479) (lf 13557383276)) (node (lf 7986405415) (lf 958501) (lf 7379454321087469649950) (lf 7986405415))) (node (node (lf 113811198697607) (lf 1736908) (lf 136905641107641) (lf 90170758856740)) (node (lf 270361) (lf 1089990970954121427) (lf 3391773) (lf 134149948997740)) (node (lf 131403519221927) (lf 8389369941) (lf 8043483061248158040088) (lf 1098987168515063878)) (node (lf 12416622761) (lf 15772246187) (lf 9150422816960100646942) (lf 12416622761))) (node (node (lf 7674638256168252850316) (lf 57729259986953) (lf 9372081034555501134042) (lf 1108000967859552338)) (node (lf 100617059377319) (lf 5839151175) (lf 3293511) (lf 891802893421166628)) (node (lf 11879702673) (lf 8523603999) (lf 8855401009271242670104) (lf 1108019656671527020)) (node (lf 4094124077) (lf 8855513644349823500462) (lf 9371846801737359360040) (lf 4094124077))) (node (node (lf 3691241497) (lf 14832738507) (lf 2089087) (lf 9530605672)) (node (lf 97318121824393) (lf 8120901717) (lf 3285391) (lf 1125990074984235044)) (node (lf 133053122248850) (lf 1810649) (lf 7600896313666168111132) (lf 133053122248850)) (node (lf 8523341879) (lf 2056435) (lf 8043708259921224646714) (lf 8523341879)))) (node (node (node (lf 110512261243017) (lf 1564833) (lf 140204310323415) (lf 141301338177618)) (node (lf 745531) (lf 14027448525) (lf 3449251) (lf 111060607680532)) (node (lf 103915460059277) (lf 138003542139091) (lf 3383707) (lf 134151828045928)) (node (lf 12819292327) (lf 16577781959) (lf 6862999530218191224862) (lf 12819292327))) (node (node (lf 927837191354318991) (lf 179226167328839) (lf 2056315) (lf 91270270517286)) (node (lf 1319065) (lf 1744981) (lf 3326247) (lf 111062084124692)) (node (lf 105015105904783) (lf 14832853197) (lf 8043492068447412797464) (lf 135253487173736)) (node (lf 16711622809) (lf 69826572574799) (lf 8043744273325080887326) (lf 16711622809))) (node (node (lf 14161191059) (lf 119310502125705) (lf 9298289549712696230074) (lf 135250735710312)) (node (lf 1035923583082487942) (lf 135804250415315) (lf 3227987) (lf 111061681111076)) (node (lf 11879653521) (lf 14967070879) (lf 8043492070646436053020) (lf 11879653521)) (node (lf 4094009373) (lf 111225898279995991730552880) (lf 9297996778346138517550) (lf 4094009373))) (node (node (lf 152837887868952) (lf 114912858300615) (lf 115457138711701987074490430) (lf 81373256548372)) (node (lf 6789194545579406164104) (lf 14564384981) (lf 3539313) (lf 9224443983734231646244)) (node (lf 12416622757) (lf 1777825) (lf 9297996768450533867548) (lf 12416622757)) (node (lf 12819325103) (lf 139104933028053) (lf 9150566947541339553850) (lf 12819325103))))) (node (node (node (node (lf 13355786375) (lf 17114325175) (lf 1117027414004367540) (lf 137449759055994)) (node (lf 828750302635262088) (lf 113813078204559) (lf 9445881521099197104318) (lf 93469629579302)) (node (lf 129204361732267) (lf 16711885013) (lf 3473785) (lf 91266713714726)) (node (lf 12148056213) (lf 1990891) (lf 8043735265026314502172) (lf 12148056213))) (node (node (lf 900812294652559497) (lf 1515681) (lf 9372063017957968232630) (lf 137449759146106)) (node (lf 1302559) (lf 14027432081) (lf 3440913) (lf 90169483821092)) (node (lf 792728653582860428) (lf 138003407855819) (lf 6862891436130552741904) (lf 111063962845254)) (node (lf 3825655833) (lf 66528037642313) (lf 9371765731446508404766) (lf 3825655833))) (node (node (lf 10035389090458612408328) (lf 127008023044231) (lf 1702429936633724986) (lf 130853293531246)) (node (lf 11544101029) (lf 14295916693) (lf 3440961) (lf 747687705345048612)) (node (lf 8781505959783715651726) (lf 14832803997) (lf 7895990173451506008088) (lf 1098993765584797778)) (node (lf 16845873339) (lf 140203907735727) (lf 9298140884738121613342) (lf 16845873339))) (node (node (lf 1243039678521868309) (lf 129207314800843) (lf 68727329366109) (lf 909817293809418248)) (node (lf 57727112241189) (lf 999917878962176198) (lf 3318163) (lf 1126010968523882532)) (node (lf 16308936851) (lf 14966972575) (lf 8043555121041219354652) (lf 16308936851)) (node (lf 12685058221) (lf 16846332147) (lf 8043618185729653817398) (lf 12685058221)))) (node (node (node (lf 1122313) (lf 516153) (lf 1684415537855774774) (lf 88519813693448)) (node (lf 3959676957) (lf 131405532684431) (lf 1056889) (lf 11409653868)) (node (lf 128654538801323) (lf 16711884953) (lf 3219847) (lf 108863060541510)) (node (lf 134702322458773) (lf 860197) (lf 9298140883638609985564) (lf 134702322458773))) (node (node (lf 112160656195725) (lf 14228750536) (lf 113643749955258445950812216) (lf 10805690476)) (node (lf 999903581619609742) (lf 185823505580115) (lf 3211543) (lf 13557153900)) (node (lf 1433647) (lf 1126020867820241098) (lf 8043618164838932889616) (lf 108858899759174)) (node (lf 12416639157) (lf 16040943787) (lf 7896044219945569435678) (lf 12416639157))) (node (node (lf 114908697059469) (lf 1035945575462789254) (lf 139105067032763) (lf 115462278226002)) (node (lf 161631296618535) (lf 16443416725) (lf 3547567) (lf 1071950180809293860)) (node (lf 7583703057) (lf 6376087631) (lf 9371765728147973521432) (lf 135247849947240)) (node (lf 16845856939) (lf 140203773452463) (lf 8043618178033072422952) (lf 16845856939))) (node (node (lf 954848893111279762) (lf 128657491853515) (lf 1153060609606975676) (lf 1098953083654602760)) (node (lf 97318121824421) (lf 1108007568553951430) (lf 3490145) (lf 1071946878650482724)) (node (lf 16308986003) (lf 1827033) (lf 6863008536317934354460) (lf 16308986003)) (node (lf 16980091053) (lf 16577880275) (lf 9371909859828724056118) (lf 16980091053)))) (node (node (node (lf 110511187370119) (lf 1564861) (lf 136905775440055) (lf 108862456823878)) (node (lf 6107389981) (lf 8781650092566125265038) (lf 2105593) (lf 134149814780008)) (node (lf 97318390292621) (lf 8255168603) (lf 3506557) (lf 115460130275410)) (node (lf 12416639143) (lf 16577847527) (lf 7895963155152276619294) (lf 12416639143))) (node (node (lf 783713206245908614) (lf 1630279) (lf 9445854497302812229816) (lf 141298250874916)) (node (lf 270353) (lf 1089988771796639890) (lf 3211559) (lf 909817294614724628)) (node (lf 105015105904807) (lf 6241820701) (lf 6198817661073102192664) (lf 115462277791826)) (node (lf 16711622837) (lf 8389533805) (lf 9297996769550045495326) (lf 16711622837))) (node (node (lf 7674638256168252850312) (lf 14027399367) (lf 9372081034555501134010) (lf 17247862888)) (node (lf 127005338443943) (lf 7986667603) (lf 3342663) (lf 8781541981979301953572)) (node (lf 16174686383) (lf 14967070935) (lf 9371909843336049639448) (lf 16174686383)) (node (lf 8389107771) (lf 9372022478413690945710) (lf 8043618180232095678508) (lf 8389107771))) (node (node (lf 5838725145) (lf 13758980237) (lf 69827243729007) (lf 738671712144752660)) (node (lf 101716168335497) (lf 5973385241) (lf 3457393) (lf 1071946878650515492)) (node (lf 133053390684306) (lf 1810641) (lf 8043618171436002656284) (lf 133053390684306)) (node (lf 4228243487) (lf 1990867) (lf 8043735281518988918842) (lf 4228243487)))) (node (node (node (lf 756688309946753158) (lf 1548473) (lf 140204310323383) (lf 10805674088)) (node (lf 4093878293) (lf 14027448521) (lf 3482023) (lf 81373390766100)) (node (lf 97318390243469) (lf 138003542139083) (lf 3408255) (lf 135251339690088)) (node (lf 16577454263) (lf 16577781927) (lf 6863008537417445982238) (lf 16577454263))) (node (node (lf 7600842271574581174406) (lf 118211393167559) (lf 69827377979483) (lf 1071947981584711718)) (node (lf 1319057) (lf 12544308438262711230484) (lf 3424553) (lf 111060607369236)) (node (lf 131403384971407) (lf 16980353243) (lf 8855148807692109463576) (lf 137452510462056)) (node (lf 1531963) (lf 69826572574767) (lf 8855401012569777553438) (lf 1531963))) (node (node (lf 1728659) (lf 14564270217) (lf 9372076526007534436538) (lf 137449758998632)) (node (lf 1035927981128999046) (lf 135804250415303) (lf 3277139) (lf 111061681143844)) (node (lf 12550856885) (lf 14967038159) (lf 9297870667660967264284) (lf 12550856885)) (node (lf 8389107741) (lf 111225898279994892218925104) (lf 9371783754641110941742) (lf 8389107741))) (node (node (lf 1677893641) (lf 114912858300559) (lf 140204578889967) (lf 93469495361572)) (node (lf 828759099802173604) (lf 14564384969) (lf 3252619) (lf 891806195848364070)) (node (lf 12416622741) (lf 1712289) (lf 9371783744745506291740) (lf 12416622741)) (node (lf 12819325087) (lf 139104933028021) (lf 9298140900131284402234) (lf 12819325087))))))
set_option maxRecDepth 524288 in
private def p13142 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9d412c8380901b037408781fb101706c440148098226200c087480786ce0da41eb4805876a0442401c15903c608aa400c0dd01b20e0c3ffc1fb02251fee00487fa8ffb02fc05c87fa8f1702ec05e805b0f151fee09c80368ff30fdc15b47f7874209323fac2fd06be0e023f9c32704dd1fc61fa81768fdf07fc1ae80ac8fdb06240b947eb83da146a0aac05902aa043a3f4c30108711f9e0dd843a807f00fc1b18205840a02b23f2c3b50226043c0f1815b02591f8e0f784708fc30fac0c281728f93143c2394639821e07f40884637867a0d0c15c4601806600bc0ad80568be718dc3e445058c6e141218ec6370639177e31b86008b2318dc2c842938c6e0a4a1c0c637070108ae31b822a8bbb131c2e3457d812215f22edc5dd0bbe10fc2ed455b850e09c2299c55b00ea14ca2ddc3ed0f21160e2c185bb011e17ca31bc6390c6d164e2c985cd00ee150a3efc2530471131e2ff808f0b1d11de24e84c6855f137c157444788ee111a330c5af0b3e01e429d45cb8ba617541df85ca8c730e2c330838b0c711f7608d80c68fb7001c12745a38a2612fa2a5c54b00ee168a3ecc3d109111f5e19d832c8fab003407047d384b208ca3e8c04100721f3e0aa805882c3058406247cd82b204a23e5c0ad00811f260f3815104551f1e1cc824c8f8b0624065461d8c3a186c115473187220e2c39847c3854a0f8a3e0c25b02011a5e1c8838b0d2d1efe0c480c88f7b0d0c13c442b885611e23a3c39107161d1a3ddc18902e91ace1c8838b0d651ee617f836305d1113622684088f6f094c11d47b588ba115c10384928f67117c22a81e508e51e9602f81768f47017c15c4323858a08ca18ec31d06460e023ccc2c504691e361f982ba8f0b0e2c369470b84b608ca22dc2570499116622d838708b113761c586ee856313741584505846608c417e83430701140e12982bd046513b61fa878489d7095411d44e9854e015a273c30f00e113360a180dc89970e3438544c983c604a223ac4a10a45103e12d800700410ac620782b108ea0c4422f40b3867a0caa050c0b3014111ee17b87a48867123c2194431891e10c223cc48b08f510be2458478816b123c2174083816a020a234c48d08d111ae246846a87b712441ed44a589ce12921b5c4ed06d5131e275836a897f13a41b542158996085205bc4c90429011e05b80468927124c3d14497892e1e6224cc1e30a05011605b804487bf12441ef4495892a1e3202cc0bf00b1015e05f805680ab02fc02a40a581760292056c0b901590f8624c83e0811302f40444473892a11ca21dc4970875122624984888873125c21c4437892e10da057c0b9015d121e2498486890b124c24244838926120a238c49508e111be24a846e805707b401540ed81da08542638505097d128e10a836b094613323d8c38f07261ce23d7c7a70db9133e10a84cf09991be61c686f88f5b0e6414787ab801609423d4c04b00611b1e1c7838b0d8d1bae1c586ea8f4f0e3c1c586de8ee704e400480408ecf04e400480e08cb70c64157450186320ac227ac27704d9137627a8500888f111c26e82b08caf0c6416a82b081a71dcc0694639871e1d9c31c46378cae0e4432d83930ece18da3d2c0b300c606ac04147a386b61222042c08500e11806151833d07010f7624883dc8a07041428145c980be0aea2dcc36d06e209e22c8c2ff06be0a7c1c0457f85a208ca278c139022512ae27884aa808b053c14d80448ac3096c11843e587ca0e22259c4b30b2215fc04d8560896712cc2dc80910c0112ce04b808f0b9112c628284b0894f131c10a4049816a020c02484b10a0a129a254c4f10965127e24f84a88f4303cc064479f859e08d228ac00900050f7e0a7829b07bd144e28a85128ecf0fac3b3479d872e0f4a3cdc39904a1189602f80028c43124c1b2838083d30d1c28d40a385fa08ca034c1e9017601a4051451d82a60354080451b8176028a287c3e70711140e0a8812885270a7c1ac84c505260e041318305046913ce31083910c490f8e24c83e2898b0cec19e82348987131410a4293853e0a4c1c0442b89860852149c2590525109e2138385085513be1f881768947128c279449d893a140a015c0bb069600ac05244e58a2a1392250c4a109de0daa261c4c30a3a146a257c50f095d1e6618584388397072c1fa819d02e51e5e0c180ca8f2b030c08144c18a0a13023c9c3ed07111e461d983888f1f0e841c44087817a021a3c6c34908e514de05c80bd0a6d1e161d587848f17061c036478987560e6c3b6408b817a0c340454787817a022a3c2c39907111e0e1da83888f030ebc1c444ff875e13fa3bfc3b504e114461d8827089ff0e5c1c444b5876612d227cc2e3057512d60e7811288fb122c23e40a1891a0ce410a80a1098a145425a44f789220f7410a84f709f2132226ec4dd09fe14423bec11b00591dee1f883888ef309dc0174777831e032a3bac3190ee1135627384d4897b001401c449b893612f23b9c4bd047a126c26b477185a61dbe11e82b109a3134428784da8edb0fd41c4450d84ee08d2256c50d0959138627384e08ed7098c11a44df89ea137a3b4c019020119861c686608ecf125c24a818908091d9600580028ec7017c0bc4761858a100a3afc19501a51d7600280028eb7143c26844b78a1e12da3acc23b04a608ca3abc39f0849) (ReplayFast.packedGroup 6 0x2ec17881c3016a0844048852705360a642bc83c50ae902d610782fb035a0de4111843d08e2084c2468317062602fc05880bb06fe08a4250850907c602d423284a303ee0244293814f0af107de05f80b90a56053c2d941c386f2088c21e84710426083c1b9821d090e0eec242840b03ee070a178c0b9017616d4048857a842702e405d857c83ef02fc05d8211012207dc293856905360f1c2bc4211817e02e4295829b053216cc1e285aa841f02e405d80bd0a62024429d41c38422083c1098317062602e405880bb06fe08a417d84a10a1213ec1f180b508c60f6c2d980910af1070621e8373043a020424383bb090a102c1bc822308e202fc05c80b106fe08a405e83e306d607042d8852f0bfe15442fe85fb091a077c0d682fb029e0a6c17880a9099d070605f80b9016207040e180ed011e17142e3852d05f2170a1b5c0bf016202ec05e85770b1e163429485350b1607040e182f9891a06b417d814f0536133c178c50b09fa02d423183da81db02e405d80bd0a7a023c29a40d3891e06b417d8477086102061bc8223087a11c405f80b901760dfc11484b3088210fc297808101a6053c14b40d3817615dc1bc8223087a11c42ff833903be02e42d8835503f2122c058837f0452034c267852508fa102c076829787c617ea076c0b1017a154405f852f06fa089c14d84a305f610e42fe40d3817216c41aa81f9017a154405f852f09160df411380b1034e06b40d485e70bfa178c05b85fb053610e4166840b083217dc23e85f905e211d205bc37f04520f8a040c379044610f423880b9017612cc220843f0aee17fc19c81df0b620d540fc80bd0aa202fc297848b06e602c41bf822907760f842fd83bf029e0a6c1de85db0bea02dc069829101da0dac251849f0102011a076c2f305f217e411f85f0816f02f42a880bf0a5e02e42d880b1045208740a280750bce03542e780110356011c24f80b681a70de4111843d08e2110421f837f04520eec1f085fb077a02fc29783bf017216c405d85770bfe0ce40ef81f9017a154424580b1043a0a5c1fc80d30292033407685cf01aa01d42f340ed829e00440d584cf01da14641ec846a81a70eec1bf822907c217ec05e8551017216c442880d2852f0de4111843d08e2110421f85f506fe08a41f085fb017216c42ff80bd0aa20dcc222829701a704e403a83b70c9a18f403b80d2888b0a1c31884630c5d110605c80bb088a11042ee443f817202ec21f857d8afa16da309c27709ea09bc41f8293046118260d781a48bdf054409643418682146a2f5c3410fd50fee09c80dc85eb0bd41fd80b486c70d8c05645d5876a09b2166c1b7080210ea0adc15b00b10b2616482cd0701174e1d7813f022517463cd85df0f8d172e127829f04a11706137829d04e116fe12d87da8b2b06241f584088ac704f4098822a89a709dc13542af87621eca155c1fb0196202c0644263853a0fcc31b83f30f1a1fd415c4255875a09c211cc345069208d201ac37906e600d415583290ac600d4188825504f6165415e82630462094c11c82af09a516563b58254888f0b5c223416b82d60e222b1c25504c6158c05f80bb005e185a2b1c25504c6099c41f8611017e02ec01744bd88fe1e7212ac563017e02e401c8009097a214405d877904a9158e316838b0c5d155605c80bd0bd616fc03a85548aaf02e405e85ef0b8201d42ab44bd817e02e425e4035909621343298373044e02fc05c822306fe08a410e80bd0c22187442887fb064e185c30988530c46121c1f085d104f600d401b812f04aa158c07180cf0976008426a87de8ac702fc05e801e84ab184c30b861f06fa089c05c80bb06fe08a4304810104c203a412a8563011a165201ac6130c2e187c1be822706fe08a400280350c12040413080e904aa172a2e8c6130c2e187c1be8227017e02e41bf822900720014304810104c203a412a85d50ba20ef42e94853817e02e409f828d0079214605f80b900160a1c01c484b9096194a426c84d0ca5213e05f80bb0059213630a884b817e02ec3bc46538ca60e2c32848498962129a423c1df08d118d60748634908b0fac0ba484387ea071c22b4819870603ec115812b823220640884127824e088409542ef835e0322175c2ef06de0baa28ec1b10a39210613b823082cf0c1417e824e8243059c065411f823e0484115483f850e09b2266c0090736133241ec3ad051a09b241dc2d5055920e60ad80c688df11bc239836d067e122422f4837841a0da40574835867e11c2419c471081120a609b822a8c73046c08781110c7220a2228c35b08a21212417c3b504160804089482b86160c1c11947ff876a080c3ff47d984161f62413c3b5104e032c063811103c220aa1ebc3b507a720bc136415787a60f5c0ab83e281470d5c1c082ff014520c62c8835f04660bf41c0482f846a09bc118830506b20cec14f83808bbf0d5c2ef482982361f7441188290195168e2d1846890530784414482d875e043a415c3b5100a043c0fe882982a608aa413c0cb036a031a412c0fb0191208e08d87dd036a032a3fbc00d0fed2086079881c903f00241cd814301c1207606381e70191206e006825090330784065481786ca121a3ecc3650fb11f561d087d4901b04e400483af07362034278481583de08aa409c3270f19204608981e3021d177e17f85de901f)) (q (ReplayFast.packedGroup 6 0x174413641c180be05d20d6c33b068609ba0d5c32701a6098c13841a98bbe09c20d3c257101d025e14e809682f706c41774155826e20020a7c15b02a9053600483fa82970b3c119412587ee1722091c3ab097903b6406881e81a70ec43f940b787d61fb205ac3a1103502c602f87f88157080422840a986921f8a050c3b50225027e1fb8762813b0fdc3d2409b81be038407880ef105102660f7834508e1025e14f8230812707142b1409186620db4197408f83c6086c0e4812281070b6411d408187d6101a031c38304e608c414f826c80930e5c1f2404787de13e2022c28d04a90046022809d0021011605f80b906fe08a4022852b00c602dc008820f008e0bc417d80b1017202ec02285590666012404084b306a2128427d8509035a02fc29585b3010610cc1c883de810702e40228011008e0bc41d285b281030044107804705e202e405d80450ab20ccc1b980b106fe08a410e808101060f8424485b308160e94069408386fe08a41f180b9008a0eec0248011041e011c17882fb0176156419980b10102128427d85b303ee0e941ee40818022011c17880b9008a0dcc10e834d062a0d3c2d785ab010216cc04183cb079a0244047848508360e22047c47f011d024605c823f050a16a41d38650811f0df41b982ec81070dcc10e8489090e107420d808307620e22041c37306fe0a44171864e81030dfc11483c507c1011e02480b9008a004405d80810106011c1a683510b5e02442594049817201141bf822909220122041c0b9008a02ec2ac8011041e0df411382f705e616b42d78091096602dc0fb843908760b3420c83fd0b3a167c10981db00c206a40fa80a0810302e405f852b06fe08a4031c29b0091011e00880b9017601142ac83330162128425f851709ca011a024c3e30b65011e00880b9017601142ac8333041e02041be8227008e0fe421d4047817202ec2ac822306f2211c2db847307fa16b403182be808b0264008c04706fe08a414b80bd008e154404185fd05f606b404b80bb0aee02fc2978227016208a40a7829b011e01140ec81dd013e178c2eb8049001e00443ca85ce811f02e405485b0808b053c10a84ab0089020e04b8047017a154405d80bf0a5e02e42d8808106fa023c04981ab034e06a42e785e70bc602dc04185fb09660a6c1aa87e7017a154405d8577017216c405883f908020ffc2fb84c7066e0bdc2d14097808e02e42d880810176088c1bf837904521244245848d0c0e17ec25984c708920f841e187c88127011c055808f012602f42a880bb0aee02fc29780b90b6202041be82270162085426184a90a26026c2e7801108f617dc04b843a8137011c055808f012602fc2978081016e026c14d85fa815702e42d880bb03f207cc25980830bcd023e05d80470aee02e42d8822306f207640ef85e3011e131a04dc0bd0aa202ec2bb80b90b620df405884c30a261f9c04b85f7066e0bdc05584a2812f0fe41fe84c7067211a2049c0bf0a5e053c05b85fa81230df411384130871023e1ff847281070df41138415087101961d9845c808f024c0768227017e02e405880bb04460de411480bd0aba14a40f8808f0b1e11cc1fc804707fe0ff42b680730b0e074c0d4806505ee18140488565016e162c0a784a709621304041817b001e03040814091802205344248082808f0de411180bb011e163c238847307ce0fe405c855d03e202fc29480ed06fe08a42c681ad05f60f8c2c5814f05360244224809703aa074c2b3856d0712026c2b28011075210cc283849f008d026e11382230452030c09280ff01ae044a04bc0bb017e14a40a782fb035a123c1fc80b1012d024605d822906fe023c2c783e30b160de4111847108e60f9c22f83b30756024204bc4cf0a160e9421940918c8e190c1ec8644811f02e405d855d03e203b40eb808f0b1a11840d682fb0122116424680bb017e14a41b980b106fe08a410e83e30b16053c14d84cf0a16025c21884f708160eec2444097817608a41bf83e3074a162a048c48d017602fc29480b90aba02041b980b106fe08a410e8663012212142598355012e0f8c2c5814f07b210aa04bc0b9017615741aa848d017e14a405880970b16053c14d84cf0946142c2338432812f02e405d855d06aa123405f852901620dfc11483e1077611e429085230a4a127426784330296119c2b584a107920a642c2409188160204331848d017602fc29480b901620dfc11483e30cbe162c0a783a70772133c2c085830a160bd41168586811f075c2468461017202ec2ae81f1017e14a4076808106fa089c058837f0452023c22c84b30cc60f8c21c843b0cbe162c20583f907b2053c217851f0a4a144c267846903520cd42b684010b0d023e230837d06e6089c10e808f0912121421b83ab07ce1172047c0b901761574076841500ea15ca040c3730176087421e8081090a026c20a84130122025c07680b5011e162403d8572816b02e42d080790b79025e05c80bd06f2088c21e8471017e02c405d837f045216c429785ff0aee15442fc85e7091a0ce40ef82f306a6069c0f983e30bf6053c14d84a2812310f41bc822308e202e405e8097041e02d40488660816b02e405d855900ea15ba04bc0b90176025a04dc08106f2088c21e8471017202ec0e080b5012f026c04b84430abd02d621e8373043a12142058487017e) (q (ReplayFast.packedGroup 6 0xea403d80790a6d0ea605c80bd0a8a01d42cb434f844e08740d28373045212240a2834f053601dc19d82b306a70efc0c8407786fa089c21c821d06e6122403b85570bb217b42e683bf0752196203bc37d044e10e410e8373091202e403b85990b4e16941df840d0cc901de1be8227087202f403b841507be150c1d4865c853702e405e829b0a9615521a7c37f04520f820c8c0b9017a064420d42b3856618fa19dc0b9017a155c03d80790a810ace0ca8664853702e405e855500f601e429f4191817202f41ec414780ba036c1fa833a81b7088c10e829a80bb02f405f840f0522088c114821d05660d3c1c1805d03a203ac1a98851075a00340a381f480bb0d3c1c182b300ba02f405f840f05220df41b9822704460de4114821d076a0cb40088367024a042c16281910382040c06d81a4869f0acc02f83f700ba0a441be8227044610e41a78191058a0ae441a8402869f0fdc1488227043a07043c781a485670fdc02e8291044e088c10e82b300220d9c0e782c5032207040d2833b8f1e0ec432042b380be0fdc02e829106fa089c11183270566114c225834f03220b1421c840285670fdc148838906fa089c1fb843900ba088c10e83a1079a069422781c10ec20642148c29106760acc1ff83b30c810ffe148833b07e2088c1bc803506ce0494162877b083a0ffa159c05f064e204c1b382e3056608ea19dc291017e02ec19d83f98ef2100430a43dd86fa0de43c583dc86770a441b98379065200440e7864085230fc4111821d084201bc0e8833b08560874111842100de074419d839d043a088c0e8837306f20cac05f80bb08620a443bc84330c2d0a4610e822303a218ac14883f90c3110ce16a80bf01761de43bf862704f60c643b74431844e02fc05d82230452087432787790c3910be1138229000603243b4823288430fc41138223043a017402f803500220d9c09281d1058a10bc210817503220874111801103a202fc05d877d09e510be008833b07e210ae3bd87830212042c148884f0c210a461b980bf01720dfc1484209857a082220dc59b00ea151a188c31103b90a6e0e8806f80220dcc14d405d80ba01ba20cc7790c8110562a680770bd90ffe239845485670fb41be837306f20b9c159841d07fd104e1fa81cf02f1102e01a8010880300d40e7801081d31004074863a8803039431a406f817602f4163806e87ff0b1415743fd8efa09e21fdc0e5019d0fe6082884e87cb002431243e3801a189216cc2d505b219521efc54d0a9210342a743db86e60de410e83db00210f763df857e87b70d4c19443d980f201ec29c43c9865a0042075c37306f20cb41e440e981d603a431943cd86a60e743bd43c98022088c10e81d0878f19341c5864a852300dc01e800b05210f161f881748787056408043bd87d61eea1a1c34305a103c6078817d019103be06480cb01de20521dcc82b08710ede1678080804f03e441c802681bb0e7c0d0835481b7036c06e81a1001a0bb21aac0df02a603820f2c1e503a10c061f8875706aa0c040ef434782ba0162035c34703da146c0358002857f0afc39243ab854e08c21d3c11b02190cd608a80f9018d075e1f581890669066641d8503011105fe0d7802303ae12d2052c19902fe05d2036c06d00e20d1c05243a587d605da1cbc3b308bd0dae37383190db50d9e1fb87a286c70ed4087435186a202421aac3f103420e7c2164353813e182404e435186560cf42ea434f813a1fc4048434d82321e5a19cc0ef0671083e01b820f007507061fb81c08697002406c434587e20fd4241433b87e213fa19cc115018d0cde00083eb031205d419ac2ab02ed0cce1f4800105f60ada198c3e9058a0ada17ec33b05fa0d5c1c042fb85f608ca197c4e7080d0c5e1c58700862b17043108270862706bc0d98404861b177c13a859104e10bee11a85df05710be60c780c885ef0aa40ad42f581f2206204dc385013500fe1cc803e83570ec40d541a3873e068a0f9c39f03e5008e1d9802281db03b400487fc85e705640f7812883370e7c00481390ffa066c0a681390346202214bc28700160a5a178c2870f550bbe06480cb01e2047a0d1c1a30282038216fc70f076a1c9a166c3ad009107de1da81f6857f0c64396419f833e02da14dc37906550a661b08486852f09340d48250840f081c211428f868e1802131c3b10f2506a64288287035220fa11fc11b019508f61d981128133101c04c840484770ec43b6416d87ea1e42090c409080606dc3f4409b800205b409081190135085608d88230196058c0c185630219070e1d681c284030e742dd403f8f5a0a3c0a1881f099a0854100803e842b1eb41478143103e133401f801b049907fe14785d30f5a04fc02081ff06c507de000828d03ed081e2148207102d084e16f824e842306cc21d420f86ce02b2104c08909a220ea062c101018907de0fb8270840305740fa419b833603820fcc2d3047507de2e9813f0fde01020fac0dd01c206c40814023839e044200fc023003d07ce0d0876683e3068421441e785aa08f20cbc2090159022616a823a810f065c0704023810e02241868022805b00b4018834b0a3502ce138826d06ae02ca019c02d09d200ca0efc1b70875077616a876e83b709b41ac832a83b3079c0f0880483af080c2f941d583fa03820e9c0bd017601b20e1c28504e2) (ReplayFast.packedGroup 6 0xa22155c029036a0d1a0a2c153040603540a241978072065c01d42898512055a154c38b0db909c615482710e350aa61c9838b0d950a861b8837b05cd027e04f8230853f09cc03d413b876213d4420850d053e04ea018c2e1058601ea017c02f0bd600c214ec385080d08361ce820c85330a7c154803883e309fc13641d584ee09ba0e3c1d102e1068e16982ac82cb062c422413580b6061c1f88135030e13ba0b0c18702ee04d607e817482170e7c00481a306aa01e2045c08b00e1035e02f8010817302e4085820b01e204d403c81e303aa032a05cc0b902c2035c06341618172082c1a280f102c2121c14c848306de07c43e2843a82c3042c10581c701720592085c20b01e2042c1a280b902c2060c03c816582a6031a0b0c17302ee03540b0410b8f12082c078813500f2060c14e820b01e204d403c8183013a0f441f583f102ca12141b6836f06b6042c06a817100b6095416885b90469042e0788135103a01e205cc20b01e2054403c810b093202e41a2829d82e6035440e41c7838e073c03c80f102890a6e0be80b882df094422d816e835f0fd40d740af869602ba07bc0f7106d08961ac829d00f503ae0a9822504360ecc075429386be02d2148c38d0e4509c61c786cc82770ec409d822d064a09ba0d7c1cf02ee06bc0bc426587de0ae415b831b05ba01ea123c1b3082e125a0d7c1af014220143ff80b8848b06e40804241836201e2115c20b090906f6161823480ef0a141d6839900ed004600883bc811706f41878786802f005c0454029854e00a20f6c7a903da00ba114c30f037a10da0eac1e103fa01e2074c1d501d1089e160807a82df14340b784d2812b02541374223875a02ee13b80ba83230b140c8421d85420d1a10ac30b053e01ea106c2e504a1075e0a28040836b0aa4118419b871e1c7a07bc0f706d208340cd80ed091103de1b4820d07660ebc24340f581ea03dc03c41ab87d20b140d5406d843e06d403641d387620a5a0d5c1ab056d004600881d68387004419b41ab80220bea077c01101dd069e008831483230044199417f802205fa0b7c01105f905ae008830c82cb0044177409b8022026a0b1c0110c71057e008821482b700440d541478022070a09dc0110591047e008861281270044049410b8022047a082c01105e903f600882aa81d7004440440e98022200a051c0110145039e008883081b7004441340bf80220f5a05ec011034d02ee00883d2817300442f940b580221412055c0110639027e0088590812b0044149407b80220e0203cc011045501de008807504da09c411682fd049101d612b827304610186008800b04960bf413840298052056a02ec27b03cd00d612082308023017401a864906e60de403b8035065a0a441be805d05da004409282d9017202f403c85530b7a018403a805b0bd2057c0e94079806a01741b9837900ee0cb4148837d05da087409282d901d6089c05f80b9017602f431587fb034a0254299857080c3087403b837306f200d4196801101d60a441be805d05da089c05f80b9017602f42a985bd0b1201d42f481a502be1fec2f280610c5100d602e83c7017602fc3bc807705220df41b9805d05da00d430a8433024a186a03bc0bb017e0fe4200864080df0fcc15a405d8816017403b806f071202f405f840f044e08a405580c70202017403b806f071202ac065816300f501be02e878b06fa0de41f583f507ee0b44037816502de000c006842e80ef01e405e80bf081e0a441be8373044e0dfc114821d07420e640d2810107c202d41ed809f10a20ba40a48076816b017411380bd017e103c1d082290202032405d837f06f2058c05a86410efa09e40018245046102d602e8227017a02fc20783a104520404064816306fe0e641f0821d0522069403c88510292000c123807780ee0a6a03cc29106fa0dcc03c82e907ee017c05a8389048e000a05ac0b5044e0df4148805d03260dcc03c82e9013e02f405f840f045202ac08080c681570e0c111821d021202ac0e840b586e60df4148807907c60ba203dc00d000501e60c9805d0446087403c83a10faa01ec05a81d1020a042c0658165071102d60e780ab8476190203dc37306f2004404f8329047601ba03cc05d017a02fc20782270452040406480ab09da01e40b283f700dd01e60558399044e02f405f840f0452064c080807b00f102ae02e8227017a02fc207822903260404063829106e60dfc1bc821d09120f84159833b05360efc0c88145029210040828851079101e602e87bf018e1e2c1be837907120944055823505a2027c03c8124815702fc05d837f06f209941fe864080f7017411380bd017e103c11481930202031c05d8223000205e403d812507ba09141c48109083204a203dc193000205e4005805d044e02f405f840f04520404063829106fe0874055833b00f20e241cc83e102920acc1a9829a80f3088c10e84530212074202ec0bd017e103c148837d06e6089c114805d05d202d407e807b01ce01e205ac0db06e60df4148805d05d202f405f840f044e02e41bf82290ff60e8400680b5020607d406f813b052a0ed4200816b00dd01ee1b9837d05d202f405f840f044e08a410e81a501fa01ec073c0e90c1e182c073860c81b70dcc1be829100ba0ba405e80bf081e089c11480db028e03f4276834e80f702e405e859280f3)))) (q (q (ReplayFast.packedGroup 6 0x9dc27a826f04f60c42052c07b004a0fd411b80cd076202941c4818b03ee03fc1d140a5812e06bc33f402580f605ac012405980b208ea012c0cd076205fc03b8297107e0a1c0af855b014a0c94012417f812e02b6369838b0da901ee03d80cd015a05fa0c5c0970d960e2c366417f812e1a820bbc38d0db105ae1d88126812f059c1d884f5012e089403d816681ff03fc1314167871e0e4c34a415187260e3c38d414f80b61d72056c3b107ea08ec0e78023096a02b40b383cf08ad02f61d8855b064a0a1c41f800b035202f4125414987261ac2093c27703e2089207fc3850762073c011812703b207bc42180b5883e05ca056c1cf004612d40a88148812b0b5c05a406380b2018a03dc3b100c7210413b809509e901461c7805080b3210428684f500c6084a028c3930e5d00960058197054e016403d805104ba092c0c6802501fe086405681d6814b0e641ce8385076202920a4c149042e049a0a2c38f028902960e78023096a059c05240d381a6170413a81a7046605ac15a40b5832a1d7c25c83850706137c158405380a608c43de8232801b00340a68139027e01140fa40a583fa115c13e848880e302d4209401787e2029402d814b00e2005c00140db80b60b3c044818b04ce07ec0f284088117016c167818b089a099a023c0fd05c60fbc02382b705821f5c1ad8156810b0fac167808b0112062c02d80db010a10e209fc007029d03f607e807c816b073c0bf817680cf0e7c2148067054204fc05a41e1830a0e9200ec18f0eee052c00e802a820f0e74000824f020e0b9405a4071859e062c038402b859e00ac11a408b80b602240c582cf011507060c8862480fb0644103879903ce01f412840fd85c60b8416d82c50436078403d409d838203f404e41a787e609e416282c10762069c15741fb8432016c11481fb078a2114108422980b608642778267042308a421b830700e106d61c7874a82af108c108842c813f0fbc1328321057100be163809f02ae06d4017409f8586049404f84d282eb0c1413040ab81560b0412c822e815702ac03a8269050605d2055c03107060e1c11a82c1058608c412b815700f60aec141800104a101be055806e836f0e1410a8439043e06dc4194215870a0a7410a8402850b002c12541578582055a13fc28506ba09fa142c55b07060bc213fc0390ec907ae054847103d6032a10ac1eb08e1081e16283e9056906f61ce83ef042a081a018c2e105b606f413f82e105b606f4018823484d301d40ab826884ff095c118424982b2132211cc035000508ae11c847084370fa409083490f31078612b823283530ec403a800b0ab60a1c0d4806106ae13d43858058824f049c2f7823c80b3065c02c87cf04361f2a0dec275053d05d60de807a82bf20fc19e855a82b705e40f0817482af0c840af4077850a0e641d6807700ea09541368321063602f403d82db0491048e091815680ef0a1403b8254824708ac24283d504361f0a03bc123067a01dc1cc832b028f0d6c1444123850a0eb41364077850a051c0ad8511063e0c941d6826d024601ec03b87d282470e641bd82a50546048c1748248828f00040a341ed809607b2135c2cf0112016c0c5875d0115099e0c583a484bf0f9c2368404849b08cc1a18230828b0e4c3a24105836214740a98203028a041407f4227839201e2058c3210636089c058418d8606097a0b7c01b05ed059e0f785ee811b0ed4046827f044904fe17f82e6808b086c0c6403d808a20f414685d3027e1fbc4168029007900d600082770a1a21040b7826b0ac200d40b38257050e0a0c147807a82df000408f838304ce05ba112c50d108213d4109c1ad060a0a2c03d420d800201cc126820d017a01ec262826a83ff023434141e784b20b6c127418d82ba083a039c259042500ae015807282bf0c6c03d414f8b7e096c08382930499041e04b845a810b063404240db85960cba030c28700c1033e0d08300814f002c0ff403f801200fa052c05b014902260c583b680fb0cf4112406788520d8421240398002010401c806707561f3a007c05b001d017609e8112801f136c3ad82d509d612bc00780a700fa01fc02e867d09b60b54257800f014e01f4044808d00fe1d6c27586be811b0ed427a408989b60b54257800f014e01f403f875b0112094c42086bc801f0b5426d875b0f6e003a033c00105321f42007c08d00ba019c26d875b05aa13ac00782c880cf136c16a806680bb136c3ad805c811b136c3ad80cf03cd019e257807f00fa136425684db0eb6023403382bd0eb1033e13d84db0eb60b5427584d9095a12bc007808904a608cc15e80db019e053c11880010d76041c34d40cf89b612dc00080e5019e04bc020869f09b212b426d84af029d036e26d875b0112094c11982bd05aa136425684af01b6053e03f8067011a01f206dc0db0d6e210433b40db801e036c33d869d02be1af206dc2310002210433886790082036c01c4107808200e442082730f9d036e13980db020e053a164c00104620b24020803902660a9c02c88410d7d0b2635688410ce90ace1c98706855b0dc405641fd841607f422b427d88ba0d6c22b425f867a0d5c03d40e7873a0b8c124402184be08cc1848020814702fc13982750146039c3bf41858302061403c421585c60a0c13e839d00f60854183824f00020992144c371075a) (q (ReplayFast.packedGroup 6 0x1d4a028c74700d90066398805a802f006400b808901f9006600c8016805707341d983ed0902065c1cb401d8eaa0e343a7401987ea021200bc0cd002e00740588017003202fc13b80c1005601ba00bc01703ce014200cc063018200ac00c406f8d320e3434a405b8e6a0e343974019819a016c00c808680b7033402d80870eba1aba036c745071a1d22028c07b04d603f2015c0cd00a20074058802b00da033400c80cd010d006602d8135030e0064064402b819a1acc00ec01d005501b602d8187029e032411f806d03d5014603782a901fa1e7c13a814b059e01ec3c2802f059a0a340288215036e10d424b403d824a00f2037c07b00b61d92031c06f01f9006603188410032000a031c0f9030e032c124812900c6085c0f2402b8eee0be401581590489021e02d8187019207ac0d88219043e071a005c00b015d020e07b80d28057063c015400980120162037c3eb01b5019e0b6839900fe069a031c05b02e101660a4807a80a70fac3c14051875a0954136814704e6048a027c4d709c607e428181a2809b0e0c031404b87260e3c360404580fe1ae2020c70f07161c3201fc05100fe1b5a014c04d005900260148009007e0e840e987b0807f00a401f80090742074c01cc07f0dc100a628a8271005200de02880ac805303b401787b1006e0022007c7b502e5003638c838b0e2d00260068091001a14540078139001200e41c184f1021e20440e48169041e0d2c07a8029055608c411a804f02e900e609c80090ece05340438169033a0114086820f00f2047407f816f00a5003e047800d801a05840068711001a01040a28058801b003c1d0800d0a2a003c01c803f02fe03aa01dc07f0df900e61d0806f00120a1c17880390fee04143dc400f80ce020c076813903e6023400782bf017a1ca43958447037e0e4c16f8112801f1454033808301da02340f980b303160b54280800f027200243ba838f04f600ec335804b0d2502ce033808301da01f4046408380ce05fc3648067811e019c020815f0119019e02080b3011a037409382770a1a21041c18387057a094c033865b09b61d6c041819a81bb02341c9868e80cf002406e81a100ce037c0dd810b03da040a059c04101660232020c00902860e6c40f828d075a0104403820481ff04e4004820f043a0d1c156877280b3016436840f787260e3c3a840eb80fe1b3a05ec38f0e6502ce1c78720812f0e4c0da409583d20d9a03fc3bb00fe00bc02f800b0356025a03fc16b0776023413880b3017a0fd40e7823d040201fc0978791012a1bca05ec27101660eec04680bd0d860e840b640bd877602cc04680bd00f502ce1dd807b011a09c43d78061015d00e61438061047200e2047c3b5024e023a057c3b5050e156c41f80b306a20a14116850d04fd02461d0800c811b00bc056406184b604fc385807507060182017c08d0d4601640178672811b06441f2805981fe016435180590db60164138823701560b5411b813903e612d437282eb06d602442f08771078209ec30180f70ee5016603d8271046e023402c808f827200240474037811a0ed4000813909e20d8c3f28811006e00ec0e6812d051603ac10280ae835f061442241a780fe1bba0ccc8410a1a094c1044191846e02aa069c0d30de904960fb875c81571ebc02cc0ab0352016436986cb004a1bd418c81dd04f607fa069c38b0df5016602c80d304e1023e1b180a10fca023c10740d387160ed40938684805f09dc017850c81570494312819101a606440554161801604920abc1af0d5104960a2816a82430e2c34540e78e260e2c38a403181ce1c0a005c0310016189207ec1e70156034e37683910de1027e0ea81bd0e1101be00581a6808f011c0ec871a808f0e2c1484031806201bc05880470242027a037c06f016302c41c683910e7102c639d838b0e81027e018809e81570e2c37c409f8f5e02c406980ab04ea027c0c681d681a7017c058818d008e05dc07e82c50662058416d81b6816300c40698157006301d401880b10249039e1c5870481a71b0c36e83a101fa066204fc031015609dc069827500ea06e408280e7045a027a0ebc1e701fa0b141918259036d055e0ab838f0e05055e1d080fd02ed01f61c7873e80e70524351404787de0b8c1ce807d008e000403985cb04a20e240eb815683df1acc35a838d0d6106be1c586aa82430fa43cc82c501fa06bc3e98121056a13140db406f8f320b1407e82330fa60a8c121806e83d703241e180ca83cf0e3c1c983950e9907960bd81a483b30e4438e41d786ca0f2c14a41d58716132a0dec3910e0d06a636381a8837301dc0de40db8112036a0b0c2c5043501160a98044820b0e74106408580b60582036c1b900d9005e00b8084805700ac3bb40d581aa04120d7c34903d5022602d8088803b007417c4073873a01ca0c6c0c1031906a615986c4834f0a0422d4199871a1b8a03fc0250f4d004e03f801282cb13840cc408b89361d7a044c3f50112022c0b2814b048e143a0cbc457067e11ca0cac38f0d25063601287b083170e3c39e417f87261c520bbc393072a1d02038c3f500e102961c9866c804b0ec4012832703aa0292069c3f3064e0ec4069416b8dd61ba20a4c38f0291057e1c7870c81ff1bbc1c586f6812f05dc369407b8d4a01661c586a6804b01ec1d88059012e1a0401280a50762) (ReplayFast.packedGroup 5 0x1e40e4819d026e05540b980c30219003602f800d00120004020804703120072006c019006200d400c86ff001a06643434035806a00643434035803200d4018404180920684020400d80be0032024c0f1073e0fc40d083c5019205cc00080e9019500761f580f10772007420281cb01dd01060c4839f019e02e4070403b81e2067441c8078806701e418981ae805700241f28058804f01ec36a80a70ded008e0018082804300840018399073602ac3d8838f009a1a3401e867480430e6c018839b04460484344401d8132032a00dc1db04dd00660018270802b000c01d400f81fa000e00183f500420ec400781cf047604ac05080850032016c00d80150fb2175200cc0b70f7e1ffc120401587ea0ec4095823b039e007402d801b092a20bc2498064801f000c0108047003206241d883f50276032c064801505e601b400740198006008402380cd076201240c483f50276032c064806301f60062010c00301ce0ecc0e7812b004202dc25a8203010a09043df402180060fd407383b30256073c02d8021003a008c244846f04f9008e00180e7003605b200ec01d02d9008610584b4803b0ecc0e783f50256016c1e784b48037073c1d983f5069a008c25a805b00560a6c05a40198f9a092410b81a502e5001e00c808e8007006c0018007003306241f58335010e032c08c809900f200840e4819f0871001e001818907d6033406580890191000e01980b100360cd4043834d00f2072400b83b502c6010441787ff025e000c0518007004e014400c801d0116013a013c3f1084e009c0b94041869a0d8c0508115044d00ce00d801700de0d3408d8163047e208c3ee8387005a057403c81c9074e04f4101803300ae05e41bb80688037033402380410006003402a80470f7e03e407181890196070c073801b025209243f0819301a212ec26a816480ab024402340279056077a010c375060e11c42ca401b8a1a2104035801b0ef1001e003807504b60184385824d00420c240138054810f05f4412404180821efc0c480cb02b20fac0088095080a02a42b08189010e07aa04ec38d071619ba04ac1bb0f82041c1dc40918f7e06240658159019a0404043c21902f6021c05b408f8f7e06241f580cb011302640dd81ea802b032c12480c88007000c06b806e8007017c00b809d030605f4044808f02361f74001877d002a057403c8033039204f41d3408f81ae011a043c1d1043e07440c1808681130d0404a406f8d2e01ba031c0cb00c60322043c22103c60312042c115018e054c086406d82b20ec41c4812905e6092412f841108ad018e0ac8129043e040202dc19708bd007600e83910716))) (q (ReplayFast.packedGroup 4 0x4400180368013001c0108052800b007c00c800d00120014005809c80130024002801f0032003200fc00f007e00640184009807e19aa002c00f0012021c00280f30066208400f802700760362018c0090061006601f801900060294333403f807e006c022838f01550116001800c807f0064334803d807a001a019c00f0012061c3d040278266050403c400f8382003a003c027012e0044001800700fe0e4c1c783b5023e1a52003c0070022000c01f4027800e0044001807f09ba009a003c00f0382001a007c00f0021001e0088003005e001c0b3402b8022000c0258044802300ac00581ef00360042015c02b0021001e01c83b5000d00060008032808f00040f04041800206ba01cc00100e100d6000815a804b0004422402380021d9200dc0010a290066000875c802b00040bc40118352003604f800b80020042003c50d04ee06b400d4001801600040d480190002003400387bf001a0fac01a816d096a073c06a80b6801700641f58035001a000c0058023011a019c00a402387260634011800b0e85008e0058003004a008a005c00300320fac01a800d087a0104046807b00720184005404180320fac00680410f061ec2020c3830f6202ec0b34035801a0076010878080330004007809e8003003402f800100120ce4078809b069a) (q (ReplayFast.packedGroup 3 0xf40bb4001802200f4005803900060fac00e802f00fa004c00a801100060fac00e802f007a003c00b8047038a000200bc117032900061f58013002a00e41158000802b072402e400f8022005c01e80e507d600740158111021e07140e4812f0262024c1fd8041030a06cc25d8081094a138415e865b001d004e008800307d600740178017007a004c01a8025002a06040e4810900f200a40ca401380220fac00e803d000600bc07280390326034425d84e10726006a007c00f0d2200b402180128037003c39b86570e85001e03b80068033004400186de801b055c00682710006006c18b400d82a21b2c00180108017) (ReplayFast.packedGroup 1 0x40068023000e000a000c00d0002001400480038022000c039400583de000600680050002004401e800300161b8c1c880188017)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13142 : (runProg 6 (evenMask 217) (s13142,get4 s13142 0) p13142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h5 h11 h13 h50 h66 h75 h77 h89 h98 h116 h118
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u9 := (R u5 (R u1 Z12 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u6 := (R u13 (R u5 (R u1 Z199 1) 5) 13)
  have u7 := (R u13 (R u5 (R u1 Z205 1) 5) 13)
  have u21 := (R u13 (R u5 (R u1 Z211 1) 5) 13)
  have u37 := (R u13 (R u5 (R u1 Z212 1) 5) 13)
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
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s13142 := ⟨⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1602 96),Z2988,Z5746⟩,⟨(R u11 Z573 11),Z2010,Z3250,(R Z6952 u6 6)⟩,⟨(R Z1040 u116 116),(R u112 Z2274 112),Z3855,(R (R Z7573 u21 21) u118 118)⟩,⟨(R u89 Z1337 89),(R u112 Z2487 112),Z5152,(R u89 Z1337 89)⟩⟩,⟨⟨(R Z189 u66 66),(R u96 Z1649 96),Z3045,(R (R Z6082 u6 6) u118 118)⟩,⟨(R Z697 u6 6),(R u112 Z2065 112),Z3337,(R (R Z7083 u7 7) u21 21)⟩,⟨Z1138,Z2332,Z3883,(R (R Z7677 u21 21) u116 116)⟩,⟨(R u89 Z1401 89),(R u113 Z2617 113),Z5253,(R u89 Z1401 89)⟩⟩,⟨⟨(R Z352 u69 69),Z1797,Z3109,(R (R Z6462 u21 21) u37 37)⟩,⟨Z883,(R u98 Z2164 98),Z3566,(R (R Z7278 u116 116) u118 118)⟩,⟨Z1191,(R u112 Z2378 112),Z4936,(R (R Z7809 u37 37) u118 118)⟩,⟨(R u13 Z1476 13),Z2807,Z5302,(R u13 Z1476 13)⟩⟩,⟨⟨Z471,(R Z1869 u116 116),Z3158,(R Z6680 u118 118)⟩,⟨(R Z988 u81 81),Z2226,Z3704,(R Z7542 u37 37)⟩,⟨(R u89 Z1283 89),(R u112 Z2433 112),Z5072,(R u89 Z1283 89)⟩,⟨(R u96 Z1546 96),(R Z2890 u118 118),Z5572,(R u96 Z1546 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u96 Z1606 96),(R Z2997 u114 114),(R Z5954 u6 6)⟩,⟨(R Z614 u75 75),Z2017,Z3262,(R (R Z6965 u6 6) u116 116)⟩,⟨Z1077,(R u112 Z2281 112),Z3863,(R Z7620 u116 116)⟩,⟨(R u89 Z1342 89),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z5178,(R u89 Z1342 89)⟩⟩,⟨⟨Z289,(R u96 Z1655 96),Z3049,(R Z6102 u7 7)⟩,⟨(R u13 (R u11 Z736 11) 13),(R u112 Z2074 112),Z3395,(R (R (R Z7112 u7 7) u21 21) u116 116)⟩,⟨(R Z1145 u118 118),(R Z2343 u77 77),Z4763,(R Z7772 u37 37)⟩,⟨(R u32 Z1425 32),Z2646,Z5258,(R u32 Z1425 32)⟩⟩,⟨⟨(R Z379 u6 6),(R Z1812 u97 97),Z3133,(R Z6570 u37 37)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R u98 Z2176 98),Z3617,(R (R Z7504 u21 21) u37 37)⟩,⟨Z1199,(R u112 Z2388 112),Z4996,(R Z7824 u118 118)⟩,⟨(R u89 Z1503 89),Z2823,Z5306,(R u89 Z1503 89)⟩⟩,⟨⟨Z491,(R Z1918 u97 97),Z3181,(R (R Z6823 u21 21) u116 116)⟩,⟨Z999,(R Z2238 u75 75),Z3759,(R Z7546 u116 116)⟩,⟨(R u89 Z1292 89),(R u112 Z2437 112),Z5104,(R u89 Z1292 89)⟩,⟨(R u96 Z1557 96),(R u113 Z2927 113),Z5693,(R u96 Z1557 96)⟩⟩⟩,⟨⟨⟨Z158,(R u32 Z1629 32),Z3030,(R (R Z6030 u6 6) u7 7)⟩,⟨(R u13 Z622 13),Z2024,(R u48 (R u32 Z3284 32) 48),(R (R Z7009 u6 6) u37 37)⟩,⟨(R (R Z1093 u69 69) u81 81),Z2295,Z3869,(R (R Z7660 u21 21) u37 37)⟩,⟨Z1359,(R u50 (R u49 Z2527 49) 50),Z5186,Z1359⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z3077,(R Z6158 u7 7)⟩,⟨Z777,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3434,(R (R (R Z7158 u7 7) u116 116) u118 118)⟩,⟨Z1177,(R Z2347 u77 77),Z4910,(R Z7784 u116 116)⟩,⟨(R u96 Z1444 96),(R u113 Z2724 113),Z5263,(R u96 Z1444 96)⟩⟩,⟨⟨Z385,(R Z1817 u97 97),Z3147,(R (R Z6606 u37 37) u116 116)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z2185,Z3644,Z7532⟩,⟨(R u96 Z1229 96),(R u48 Z2404 48),Z5007,(R (R Z7836 u116 116) u118 118)⟩,⟨(R Z1516 u77 77),Z2833,Z5374,(R Z1516 u77 77)⟩⟩,⟨⟨(R Z509 u66 66),(R (R Z1923 u69 69) u97 97),(R Z3208 u118 118),(R (R Z6884 u6 6) u7 7)⟩,⟨Z1017,(R u48 Z2243 48),Z3763,(R Z7554 u116 116)⟩,⟨(R u89 (R Z1301 u81 81) 89),(R u112 Z2474 112),Z5132,(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u32 Z1575 32),(R u113 (R u89 Z2934 89) 113),Z5712,(R u32 Z1575 32)⟩⟩⟩,⟨⟨⟨Z177,(R u96 Z1644 96),Z3035,(R (R Z6070 u6 6) u37 37)⟩,⟨(R u13 (R u5 Z633 5) 13),(R u48 Z2039 48),(R u112 (R u96 Z3310 96) 112),(R (R Z7028 u6 6) u118 118)⟩,⟨Z1126,(R u13 Z2314 13),Z3879,(R (R Z7668 u21 21) u118 118)⟩,⟨(R u89 Z1390 89),(R u113 Z2613 113),Z5223,(R u89 Z1390 89)⟩⟩,⟨⟨(R Z348 u69 69),(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z3103 u116 116),(R Z6384 u118 118)⟩,⟨(R u112 (R u96 Z813 96) 112),(R Z2134 u97 97),Z3503,Z7211⟩,⟨Z1186,(R u48 Z2364 48),Z4923,(R (R (R Z7803 u37 37) u116 116) u118 118)⟩,⟨(R u96 Z1456 96),Z2748,Z5267,(R u96 Z1456 96)⟩⟩,⟨⟨Z405,(R u98 Z1846 98),Z3154,(R Z6658 u116 116)⟩,⟨(R Z983 u81 81),(R u11 Z2209 11),Z3697,Z7536⟩,⟨(R u96 Z1238 96),(R u112 Z2429 112),Z5062,(R u96 Z1238 96)⟩,⟨(R u32 Z1531 32),Z2841,Z5526,(R u32 Z1531 32)⟩⟩,⟨⟨(R u11 Z522 11),(R Z1974 u118 118),Z3233,(R (R Z6905 u6 6) u21 21)⟩,⟨Z1027,(R u48 Z2260 48),Z3830,(R Z7558 u118 118)⟩,⟨(R u89 (R Z1306 u81 81) 89),(R u112 Z2480 112),Z5144,(R u89 (R Z1306 u81 81) 89)⟩,⟨(R u32 Z1582 32),Z2946,Z5738,(R u32 Z1582 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R u96 Z1603 96),(R Z2993 u114 114),Z5856⟩,⟨Z591,Z2014,Z3259,(R (R Z6953 u6 6) u116 116)⟩,⟨(R Z1041 u116 116),(R u112 Z2275 112),Z3860,(R (R Z7606 u37 37) u116 116)⟩,⟨(R u89 Z1338 89),(R u113 Z2511 113),Z5160,(R u89 Z1338 89)⟩⟩,⟨⟨(R Z190 u66 66),(R u96 Z1650 96),Z3046,(R Z6086 u6 6)⟩,⟨(R Z720 u77 77),(R u112 Z2067 112),Z3339,(R (R Z7087 u7 7) u37 37)⟩,⟨Z1142,Z2333,Z3885,(R (R Z7679 u21 21) u118 118)⟩,⟨Z1404,(R Z2626 u116 116),Z5254,Z1404⟩⟩,⟨⟨Z353,Z1799,Z3115,(R (R Z6470 u21 21) u116 116)⟩,⟨Z920,(R u98 Z2167 98),Z3614,(R Z7493 u37 37)⟩,⟨Z1193,(R u112 Z2385 112),Z4940,(R (R Z7811 u37 37) u118 118)⟩,⟨(R u13 Z1482 13),Z2818,Z5303,(R u13 Z1482 13)⟩⟩,⟨⟨Z472,Z1899,Z3163,(R Z6686 u118 118)⟩,⟨Z989,Z2229,Z3706,(R Z7543 u37 37)⟩,⟨(R u89 Z1286 89),(R u112 Z2434 112),Z5078,(R u89 Z1286 89)⟩,⟨(R u96 Z1547 96),(R (R Z2892 u116 116) u118 118),Z5603,(R u96 Z1547 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u96 Z1607 96),Z2999,Z5974⟩,⟨(R Z616 u75 75),Z2018,(R u48 (R u32 Z3274 32) 48),(R (R Z6966 u6 6) u118 118)⟩,⟨Z1083,(R u112 Z2285 112),Z3864,(R Z7624 u118 118)⟩,⟨(R u89 Z1343 89),(R u50 (R u49 Z2523 49) 50),Z5183,(R u89 Z1343 89)⟩⟩,⟨⟨Z293,(R u96 Z1658 96),Z3050,(R (R Z6138 u7 7) u37 37)⟩,⟨(R u13 (R u11 Z737 11) 13),Z2083,Z3397,(R (R (R Z7113 u7 7) u21 21) u118 118)⟩,⟨(R Z1146 u118 118),(R Z2344 u77 77),Z4773,(R Z7774 u37 37)⟩,⟨(R u32 Z1430 32),(R u113 Z2718 113),Z5260,(R u32 Z1430 32)⟩⟩,⟨⟨Z380,(R Z1813 u97 97),Z3139,(R Z6578 u116 116)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z2178,Z3618,(R (R Z7506 u21 21) u116 116)⟩,⟨(R u32 Z1209 32),(R u112 Z2389 112),Z4998,(R (R Z7833 u116 116) u118 118)⟩,⟨(R u89 Z1505 89),Z2827,Z5330,(R u89 Z1505 89)⟩⟩,⟨⟨Z492,(R (R Z1919 u69 69) u97 97),Z3184,(R (R Z6857 u37 37) u116 116)⟩,⟨Z1005,(R Z2239 u75 75),Z3760,(R Z7547 u118 118)⟩,⟨(R u89 Z1293 89),(R u48 Z2471 48),Z5110,(R u89 Z1293 89)⟩,⟨(R u96 Z1558 96),(R u113 (R u89 Z2928 89) 113),Z5694,(R u96 Z1558 96)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R u32 Z1631 32),Z3031,(R Z6050 u6 6)⟩,⟨(R u13 (R u5 Z626 5) 13),Z2025,(R u112 (R u96 Z3300 96) 112),(R (R (R Z7010 u6 6) u37 37) u116 116)⟩,⟨(R (R Z1094 u69 69) u81 81),(R u13 Z2305 13),Z3874,(R (R (R Z7661 u21 21) u37 37) u116 116)⟩,⟨Z1360,(R u50 (R u49 Z2529 49) 50),Z5196,Z1360⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z3078,Z6350⟩,⟨(R u48 (R u32 Z793 32) 48),Z2110,Z3437,(R (R Z7160 u7 7) u116 116)⟩,⟨Z1180,(R u48 Z2352 48),Z4915,(R Z7786 u116 116)⟩,⟨(R u96 Z1446 96),(R u113 Z2725 113),Z5264,(R u96 Z1446 96)⟩⟩,⟨⟨Z386,Z1818,Z3151,(R (R Z6610 u37 37) u118 118)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z2203,Z3647,(R Z7533 u116 116)⟩,⟨(R u96 Z1232 96),(R u48 Z2408 48),Z5042,(R Z7840 u116 116)⟩,⟨(R u32 Z1520 32),Z2834,Z5378,(R u32 Z1520 32)⟩⟩,⟨⟨(R Z511 u66 66),(R u98 Z1951 98),(R Z3210 u118 118),(R (R Z6887 u6 6) u7 7)⟩,⟨Z1018,(R u48 Z2249 48),Z3764,(R Z7555 u116 116)⟩,⟨(R u89 (R Z1302 u81 81) 89),(R u112 Z2476 112),Z5133,(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u32 Z1578 32),(R u113 Z2936 113),Z5720,(R u32 Z1578 32)⟩⟩⟩,⟨⟨⟨Z186,(R u96 Z1645 96),Z3037,(R Z6074 u6 6)⟩,⟨(R u13 Z634 13),(R u48 Z2050 48),Z3328,(R Z7040 u7 7)⟩,⟨Z1127,Z2326,Z3880,(R (R (R Z7673 u21 21) u116 116) u118 118)⟩,⟨Z1395,(R u113 Z2614 113),Z5229,Z1395⟩⟩,⟨⟨(R Z349 u69 69),(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z3104 u116 116),(R Z6426 u116 116)⟩,⟨(R u112 (R u96 Z819 96) 112),(R Z2135 u97 97),Z3505,(R Z7219 u37 37)⟩,⟨Z1187,(R u112 Z2375 112),Z4926,(R (R Z7805 u37 37) u116 116)⟩,⟨(R u96 Z1457 96),Z2787,Z5280,(R u96 Z1457 96)⟩⟩,⟨⟨(R u89 (R u65 Z440 65) 89),(R u98 Z1848 98),Z3155,(R Z6664 u116 116)⟩,⟨(R Z984 u81 81),Z2217,Z3699,(R Z7539 u37 37)⟩,⟨(R u96 Z1241 96),(R u112 Z2430 112),Z5067,(R u96 Z1241 96)⟩,⟨(R u32 Z1532 32),Z2864,Z5537,(R u32 Z1532 32)⟩⟩,⟨⟨(R u11 Z531 11),Z1977,Z3235,(R (R Z6909 u6 6) u37 37)⟩,⟨Z1029,(R u48 Z2261 48),Z3831,(R Z7560 u118 118)⟩,⟨Z1333,(R u112 Z2481 112),Z5145,Z1333⟩,⟨(R u96 Z1599 96),Z2958,Z5743,(R u96 Z1599 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R u96 Z1604 96),(R Z2994 u114 114),Z5887⟩,⟨Z605,Z2015,Z3260,(R (R Z6954 u6 6) u118 118)⟩,⟨Z1070,(R u112 Z2279 112),Z3861,(R (R Z7607 u37 37) u118 118)⟩,⟨(R u89 Z1340 89),(R u113 Z2512 113),Z5167,(R u89 Z1340 89)⟩⟩,⟨⟨(R Z191 u66 66),(R u96 Z1652 96),Z3047,(R Z6090 u6 6)⟩,⟨(R Z721 u77 77),(R u112 Z2070 112),Z3357,(R (R Z7089 u7 7) u116 116)⟩,⟨(R Z1143 u118 118),Z2335,Z3886,(R Z7769 u37 37)⟩,⟨(R Z1411 u75 75),(R u50 Z2639 50),Z5255,(R Z1411 u75 75)⟩⟩,⟨⟨(R (R Z377 u6 6) u7 7),Z1801,Z3121,(R (R Z6474 u21 21) u118 118)⟩,⟨(R (R Z931 u81 81) u114 114),(R u98 Z2170 98),Z3615,(R Z7495 u116 116)⟩,⟨Z1196,(R u112 Z2386 112),Z4946,(R (R Z7818 u116 116) u118 118)⟩,⟨(R u89 Z1497 89),Z2821,Z5304,(R u89 Z1497 89)⟩⟩,⟨⟨Z475,Z1900,Z3165,Z6694⟩,⟨Z992,Z2232,Z3708,(R Z7544 u37 37)⟩,⟨(R u89 Z1287 89),(R u112 Z2435 112),Z5083,(R u89 Z1287 89)⟩,⟨(R u96 Z1549 96),(R u113 Z2921 113),Z5638,(R u96 Z1549 96)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u96 Z1608 96),Z3005,Z5978⟩,⟨(R u13 (R u5 Z620 5) 13),Z2019,(R u48 (R u32 Z3280 32) 48),(R (R (R Z6976 u6 6) u21 21) u116 116)⟩,⟨(R (R Z1089 u69 69) u81 81),(R u112 Z2286 112),Z3866,(R (R Z7654 u21 21) u116 116)⟩,⟨Z1349,(R u50 (R u49 Z2524 49) 50),Z5184,Z1349⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u98 Z1749 98),Z3051,(R (R Z6146 u7 7) u116 116)⟩,⟨(R (R Z773 u75 75) u77 77),(R (R (R Z2107 u9 9) u33 33) u57 57),Z3412,(R (R (R Z7146 u7 7) u37 37) u116 116)⟩,⟨(R Z1147 u118 118),(R Z2345 u77 77),Z4779,(R Z7775 u37 37)⟩,⟨(R u32 Z1432 32),(R u113 Z2719 113),Z5261,(R u32 Z1432 32)⟩⟩,⟨⟨Z382,(R Z1814 u97 97),Z3140,(R Z6582 u118 118)⟩,⟨Z936,(R u98 Z2179 98),Z3619,(R (R Z7507 u21 21) u118 118)⟩,⟨(R u32 Z1218 32),(R u48 Z2402 48),Z4999,(R (R Z7834 u116 116) u118 118)⟩,⟨Z1507,Z2830,Z5357,Z1507⟩⟩,⟨⟨(R Z506 u66 66),(R (R Z1920 u69 69) u97 97),Z3191,(R (R Z6858 u37 37) u118 118)⟩,⟨Z1014,(R Z2240 u75 75),Z3761,(R (R Z7552 u116 116) u118 118)⟩,⟨(R u89 Z1296 89),(R u112 Z2472 112),Z5122,(R u89 Z1296 89)⟩,⟨(R u96 Z1559 96),(R u113 Z2930 113),Z5695,(R u96 Z1559 96)⟩⟩⟩,⟨⟨⟨Z173,(R u32 Z1642 32),Z3032,(R (R Z6054 u6 6) u21 21)⟩,⟨(R u13 (R u5 Z627 5) 13),Z2027,(R u112 (R u96 Z3306 96) 112),(R (R (R Z7022 u6 6) u116 116) u118 118)⟩,⟨Z1122,(R u13 Z2308 13),Z3875,(R (R (R Z7662 u21 21) u37 37) u118 118)⟩,⟨(R u11 Z1380 11),(R u50 (R u49 Z2531 49) 50),Z5198,(R u11 Z1380 11)⟩⟩,⟨⟨Z345,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z3094,(R Z6378 u116 116)⟩,⟨(R u48 (R u32 Z796 32) 48),(R Z2130 u97 97),Z3452,(R (R Z7164 u7 7) u118 118)⟩,⟨Z1181,(R u48 Z2360 48),Z4916,(R Z7788 u118 118)⟩,⟨(R u96 Z1450 96),(R u113 Z2726 113),Z5265,(R u96 Z1450 96)⟩⟩,⟨⟨Z403,Z1828,Z3152,Z6646⟩,⟨Z967,(R u11 Z2204 11),Z3649,(R Z7534 u118 118)⟩,⟨(R u96 Z1235 96),(R u48 Z2411 48),Z5043,(R Z7846 u118 118)⟩,⟨(R u32 Z1521 32),Z2836,Z5381,(R u32 Z1521 32)⟩⟩,⟨⟨(R u11 Z518 11),(R u98 Z1955 98),Z3211,(R (R (R Z6895 u6 6) u7 7) u116 116)⟩,⟨Z1021,(R u48 Z2254 48),Z3823,(R Z7556 u116 116)⟩,⟨(R u89 (R Z1304 u81 81) 89),(R u112 Z2477 112),Z5140,(R u89 (R Z1304 u81 81) 89)⟩,⟨(R u32 Z1579 32),(R u113 (R u89 Z2937 89) 113),Z5727,(R u32 Z1579 32)⟩⟩⟩,⟨⟨⟨Z187,(R u96 Z1646 96),Z3042,(R Z6076 u6 6)⟩,⟨(R u13 (R u5 Z638 5) 13),(R u112 Z2058 112),Z3333,(R (R Z7045 u7 7) u37 37)⟩,⟨Z1129,Z2327,Z3881,(R (R Z7675 u21 21) u116 116)⟩,⟨(R u89 Z1397 89),(R u113 Z2615 113),Z5236,(R u89 Z1397 89)⟩⟩,⟨⟨(R Z350 u69 69),(R (R (R Z1791 u3 3) u33 33) u51 51),Z3105,(R Z6430 u118 118)⟩,⟨(R u112 (R u96 Z822 96) 112),Z2136,Z3506,(R (R Z7230 u21 21) u37 37)⟩,⟨Z1188,(R u112 Z2376 112),Z4932,(R (R Z7806 u37 37) u116 116)⟩,⟨(R u96 Z1458 96),Z2795,Z5298,(R u96 Z1458 96)⟩⟩,⟨⟨(R u65 Z441 65),Z1853,Z3156,(R Z6666 u116 116)⟩,⟨(R Z985 u81 81),Z2218,Z3701,(R (R Z7540 u37 37) u116 116)⟩,⟨(R u96 Z1244 96),(R u112 Z2431 112),Z5068,(R u96 Z1244 96)⟩,⟨(R u32 Z1533 32),Z2865,Z5540,(R u32 Z1533 32)⟩⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z2004,Z3236,(R (R Z6911 u6 6) u116 116)⟩,⟨Z1036,(R u112 Z2269 112),Z3832,Z7563⟩,⟨(R u89 Z1335 89),(R u112 Z2483 112),Z5146,(R u89 Z1335 89)⟩,⟨(R u96 Z1600 96),Z2984,Z5744,(R u96 Z1600 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R u96 Z1605 96),(R Z2996 u114 114),Z5951⟩,⟨(R Z612 u75 75),Z2016,Z3261,(R (R Z6959 u6 6) u21 21)⟩,⟨Z1072,(R u112 Z2280 112),Z3862,(R (R Z7618 u116 116) u118 118)⟩,⟨(R u89 Z1341 89),(R u113 Z2515 113),Z5173,(R u89 Z1341 89)⟩⟩,⟨⟨(R Z193 u66 66),(R u96 Z1653 96),Z3048,(R Z6098 u6 6)⟩,⟨Z724,(R u112 Z2071 112),Z3394,(R (R Z7090 u7 7) u118 118)⟩,⟨(R Z1144 u118 118),Z2338,Z4757,(R (R Z7771 u37 37) u118 118)⟩,⟨(R u32 Z1419 32),Z2645,Z5257,(R u32 Z1419 32)⟩⟩,⟨⟨(R Z378 u7 7),Z1811,(R (R Z3131 u53 53) u57 57),(R Z6478 u21 21)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R u98 Z2171 98),Z3616,(R Z7496 u118 118)⟩,⟨Z1198,(R u112 Z2387 112),Z4973,(R Z7820 u116 116)⟩,⟨(R u89 Z1499 89),Z2822,Z5305,(R u89 Z1499 89)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z1911,Z3175,(R Z6798 u37 37)⟩,⟨Z993,(R Z2237 u75 75),Z3756,(R Z7545 u37 37)⟩,⟨(R u89 Z1290 89),(R u112 Z2436 112),Z5097,(R u89 Z1290 89)⟩,⟨(R u96 Z1556 96),(R u113 Z2924 113),Z5658,(R u96 Z1556 96)⟩⟩⟩,⟨⟨⟨Z141,(R u32 Z1628 32),(R (R Z3025 u51 51) u57 57),(R Z6006 u116 116)⟩,⟨(R u13 Z621 13),Z2022,(R u48 (R u32 Z3283 32) 48),(R (R (R Z6977 u6 6) u21 21) u118 118)⟩,⟨(R (R Z1091 u69 69) u81 81),(R u112 Z2287 112),Z3868,(R (R Z7655 u21 21) u118 118)⟩,⟨Z1353,(R u50 (R u49 Z2526 49) 50),Z5185,Z1353⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R u98 (R Z1759 u97 97) 98) u114 114),Z3075,(R (R Z6150 u7 7) u118 118)⟩,⟨(R Z774 u77 77),(R (R (R Z2108 u9 9) u33 33) u57 57),Z3424,(R (R (R Z7147 u7 7) u37 37) u118 118)⟩,⟨Z1148,(R Z2346 u77 77),Z4854,(R (R Z7782 u116 116) u118 118)⟩,⟨(R u96 Z1440 96),(R u113 Z2720 113),Z5262,(R u96 Z1440 96)⟩⟩,⟨⟨Z383,(R Z1815 u97 97),Z3141,(R Z6602 u37 37)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u98 Z2182 98),Z3620,(R Z7508 u21 21)⟩,⟨(R u32 Z1221 32),(R u48 Z2403 48),Z5001,(R (R Z7835 u116 116) u118 118)⟩,⟨(R u89 Z1510 89),Z2831,Z5368,(R u89 Z1510 89)⟩⟩,⟨⟨(R Z507 u66 66),(R (R Z1922 u69 69) u97 97),(R Z3206 u118 118),(R Z6875 u118 118)⟩,⟨Z1016,(R Z2241 u75 75),Z3762,(R Z7553 u116 116)⟩,⟨(R u89 Z1299 89),(R u112 Z2473 112),Z5127,(R u89 Z1299 89)⟩,⟨(R u96 Z1560 96),(R u113 Z2933 113),Z5697,(R u96 Z1560 96)⟩⟩⟩,⟨⟨⟨Z176,(R u96 Z1643 96),Z3034,(R Z6066 u6 6)⟩,⟨(R u13 Z628 13),Z2028,(R u112 (R u96 Z3309 96) 112),(R (R Z7024 u6 6) u116 116)⟩,⟨Z1124,(R u13 Z2311 13),Z3878,(R (R Z7667 u21 21) u116 116)⟩,⟨(R u89 Z1388 89),(R u113 Z2612 113),Z5202,(R u89 Z1388 89)⟩⟩,⟨⟨(R Z347 u69 69),Z1765,Z3101,(R Z6380 u116 116)⟩,⟨(R u48 (R u32 Z797 32) 48),(R Z2133 u97 97),Z3500,(R Z7207 u37 37)⟩,⟨Z1185,(R u48 Z2361 48),Z4921,(R (R Z7798 u37 37) u118 118)⟩,⟨(R u96 Z1452 96),(R u50 Z2745 50),Z5266,(R u96 Z1452 96)⟩⟩,⟨⟨Z404,(R u98 Z1845 98),Z3153,(R (R Z6656 u116 116) u118 118)⟩,⟨Z969,(R u11 Z2205 11),Z3651,Z7535⟩,⟨(R u96 Z1236 96),(R u112 Z2428 112),Z5046,(R u96 Z1236 96)⟩,⟨(R u32 Z1523 32),Z2839,Z5459,(R u32 Z1523 32)⟩⟩,⟨⟨(R u11 Z519 11),(R u98 Z1957 98),Z3222,(R Z6903 u6 6)⟩,⟨Z1023,(R u48 Z2255 48),Z3829,(R Z7557 u118 118)⟩,⟨(R u89 (R Z1305 u81 81) 89),(R u112 Z2478 112),Z5143,(R u89 (R Z1305 u81 81) 89)⟩,⟨(R u32 Z1580 32),(R u113 (R u89 Z2939 89) 113),Z5733,(R u32 Z1580 32)⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),(R u96 Z1648 96),Z3043,(R (R Z6078 u6 6) u116 116)⟩,⟨(R u13 Z677 13),(R u112 Z2061 112),Z3335,(R (R Z7047 u7 7) u116 116)⟩,⟨Z1133,Z2329,Z3882,(R (R Z7676 u21 21) u116 116)⟩,⟨(R u89 Z1399 89),(R u113 Z2616 113),Z5247,(R u89 Z1399 89)⟩⟩,⟨⟨Z351,Z1796,Z3108,Z6434⟩,⟨(R u112 (R u96 Z823 96) 112),(R Z2162 u34 34),Z3510,(R (R Z7266 u37 37) u116 116)⟩,⟨Z1190,(R u112 Z2377 112),Z4933,(R (R Z7807 u37 37) u116 116)⟩,⟨Z1466,Z2796,Z5299,Z1466⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),(R u98 Z1859 98),Z3157,(R Z6670 u116 116)⟩,⟨(R Z986 u81 81),Z2223,Z3703,(R (R Z7541 u37 37) u118 118)⟩,⟨(R u89 Z1281 89),(R u112 Z2432 112),Z5071,(R u89 Z1281 89)⟩,⟨(R u32 Z1535 32),Z2866,Z5541,(R u32 Z1535 32)⟩⟩,⟨⟨(R u11 Z567 11),Z2007,Z3248,(R (R Z6947 u6 6) u21 21)⟩,⟨(R Z1037 u116 116),(R u112 Z2273 112),Z3854,(R Z7569 u21 21)⟩,⟨(R u89 Z1336 89),(R u112 Z2485 112),Z5147,(R u89 Z1336 89)⟩,⟨(R u96 Z1601 96),Z2985,Z5745,(R u96 Z1601 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13142 ok13142)
