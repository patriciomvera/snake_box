import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s29302 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 7379517368183718068248) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 9372081013107238862932) (lf 1417261) (lf 1417261)) (node (lf 6040420427) (lf 909808493555564564) (lf 6040420427) (lf 6040420427)) (lf 69276749652046)) (node (node (lf 7526974222789667537028) (lf 9371720695450234617886) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 102816485367955) (lf 141304022384654) (lf 102816485367955) (lf 102816485367955)) (node (lf 16174948559) (lf 1125997771565187098) (lf 16174948559) (lf 16174948559)) (lf 139105067032763)) (node (node (lf 7822230218758660702340) (lf 9150368781461153497132) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622761) (lf 16778215457) (lf 12416622761) (lf 12416622761)) (node (lf 14967038103) (lf 966760) (lf 14967038103) (lf 14967038103)) (lf 3457321)) (node (node (lf 52228882882575) (lf 9372026952319524274228) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325175) (lf 945830695518486536) (lf 17114325175) (lf 17114325175)) (lf 16980353181) (lf 7379382255796850196496))) (node (node (node (lf 188425) (lf 9298122867041077215256) (lf 188425) (lf 188425)) (node (lf 130303739125901) (lf 141303619682337) (lf 130303739125901) (lf 130303739125901)) (node (lf 59929625469003) (lf 81371243282452) (lf 59929625469003) (lf 59929625469003)) (lf 1153054011597390000)) (node (node (lf 26939175854093) (lf 8043708244528061857822) (lf 26939175854093) (lf 26939175854093)) (node (lf 101716973740197) (lf 1157559254720086038) (lf 101716973740197) (lf 101716973740197)) (node (lf 117661972979858) (lf 134151425392676) (lf 117661972979858) (lf 117661972979858)) (lf 139105067245757)) (node (node (lf 100615985488019) (lf 9371900847131911159852) (lf 100615985488019) (lf 100615985488019)) (node (lf 94905178124558541550665754) (lf 141300398473284) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885013) (lf 1098976173398802482) (lf 16711885013) (lf 16711885013)) (lf 3473729)) (node (node (lf 1319071) (lf 9371864826031473524794) (lf 1319071) (lf 1319071)) (node (lf 1548465) (lf 115458116829196) (lf 1548465) (lf 1548465)) (lf 14967038111) (lf 7379454313390888255504))) (node (node (node (lf 110512261243017) (lf 9371720694350722990108) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026049810447) (lf 1157515273583230988) (lf 61026049810447) (lf 61026049810447)) (node (lf 121509793849485) (lf 129752439291926) (lf 121509793849485) (lf 121509793849485)) (lf 1135043461982617780)) (node (node (lf 10134659219) (lf 7896026211044618059816) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 17247879194) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400518164) (lf 111062620389426) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1056893)) (node (node (lf 101715094462601) (lf 9150422825756193669166) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094124077) (lf 141304022384744) (lf 4094124077) (lf 4094124077)) (lf 104576584825608357357895706) (lf 3424599)) (node (node (lf 94569275629700) (lf 9298122893429356281928) (lf 94569275629700) (lf 94569275629700)) (node (lf 117111478853765) (lf 115454224056334) (lf 117111478853765) (lf 117111478853765)) (lf 2105561) (lf 7600896307069098344464))) (node (node (node (lf 41783321034765) (lf 8043708243428550230044) (lf 41783321034765) (lf 41783321034765)) (node (lf 11879702697) (lf 141297176444942) (lf 11879702697) (lf 11879702697)) (node (lf 12322920488879407095822) (lf 11408850970) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 113643749955258445950812216)) (node (node (lf 86321931657363) (lf 9298086847040151207976) (lf 86321931657363) (lf 86321931657363)) (node (lf 855785096552530070) (lf 13154394180) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 8117540287063797563540) (lf 115462277578826) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3440913)) (node (node (lf 85837127663781805736280084) (lf 8855401021365870575662) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 74773770223624) (lf 16980091037) (lf 16980091037)) (lf 8389369947) (lf 3408249)) (node (node (lf 101166412497032) (lf 8855401038958056620110) (lf 101166412497032) (lf 101166412497032)) (node (lf 57729259970569) (lf 16375513102) (lf 57729259970569) (lf 57729259970569)) (lf 68726792233005) (lf 9372080975723843518480)))) (node (node (node (node (lf 9463472261) (lf 7600959361861928157208) (lf 9463472261) (lf 9463472261)) (node (lf 33538124898317) (lf 9372026971011221946454) (lf 33538124898317) (lf 33538124898317)) (node (lf 120410282221707) (lf 90169885884436) (lf 120410282221707) (lf 120410282221707)) (lf 1974385)) (node (node (lf 7527046286980976582788) (lf 8043564129339985739806) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 100067639189650) (lf 17248190484) (lf 100067639189650) (lf 100067639189650)) (node (lf 14027432081) (lf 111058593857562) (lf 14027432081) (lf 14027432081)) (lf 1144052860663316666)) (node (node (lf 30238650343447) (lf 7527109346167288709164) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622825) (lf 141298653528106) (lf 16711622825) (lf 16711622825)) (node (lf 5973401673) (lf 15838658668) (lf 5973401673) (lf 5973401673)) (lf 3506477)) (node (node (lf 86441664234464075638292494) (lf 9150485880549023481910) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516145) (lf 882782497342078988) (lf 516145) (lf 516145)) (lf 6376087583) (lf 6198808649475800924176))) (node (node (node (lf 2751602697) (lf 6715326497336932417564) (lf 2751602697) (lf 2751602697)) (node (lf 130303739076749) (lf 10805641224) (lf 130303739076749) (lf 130303739076749)) (node (lf 59929625468997) (lf 909809593067192342) (lf 59929625468997) (lf 59929625468997)) (lf 66528305913909)) (node (node (lf 26939175837705) (lf 9371909846634584522782) (lf 26939175837705) (lf 26939175837705)) (node (lf 103915996995733) (lf 1056794) (lf 103915996995733) (lf 103915996995733)) (node (lf 48933972369477) (lf 7748398213060121411620) (lf 48933972369477) (lf 48933972369477)) (lf 9445872513900345131196)) (node (node (lf 819742003801809042) (lf 9150666019036560490540) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 138001394393259) (lf 141300801060938) (lf 138001394393259) (lf 138001394393259)) (node (lf 1794139) (lf 1098986069003452484) (lf 1794139) (lf 1794139)) (lf 3408201)) (node (node (lf 1351717) (lf 9372026955618059157562) (lf 1351717) (lf 1351717)) (node (lf 2105529) (lf 134149814779916) (lf 2105529) (lf 2105529)) (lf 761937) (lf 9371702673355143708688))) (node (node (node (lf 900812294652502148) (lf 8855220867485170778140) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12752126127) (lf 17248124940) (lf 12752126127) (lf 12752126127)) (node (lf 130305886822541) (lf 137449020801046) (lf 130305886822541) (lf 130305886822541)) (lf 69826975031351)) (node (node (lf 14161207443) (lf 7379535391378320605224) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 11006148641) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206611) (lf 11946278962) (lf 134705007206611) (lf 134705007206611)) (lf 2105597)) (node (node (lf 7969822190145161576596) (lf 7822320302841473335342) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094009373) (lf 1157562559026380908) (lf 4094009373) (lf 4094009373)) (lf 122610245066955) (lf 3408225)) (node (node (lf 57727649128485) (lf 9298239987019668127816) (lf 57727649128485) (lf 57727649128485)) (node (lf 116561655931012) (lf 765702099425329166) (lf 116561655931012) (lf 116561655931012)) (lf 66528037642313) (lf 8855337954478412857360))) (node (node (node (lf 95117487743115) (lf 9150539909450900865052) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879686289) (lf 17247191054) (lf 11879686289) (lf 11879686289)) (node (lf 5436465229) (lf 14093533210) (lf 5436465229) (lf 5436465229)) (lf 1153058410180837560)) (node (node (lf 117108525670547) (lf 8855401018067335692328) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825655861) (lf 17248698450) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834291348) (lf 134153975529546) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3408153)) (node (node (lf 846764701413179532) (lf 9371927869829187059758) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8523341883) (lf 97865662087176) (lf 8523341883) (lf 8523341883)) (lf 8389369933) (lf 3506553)) (node (node (lf 32438747504683) (lf 9298140911126400680014) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135754527527676485861384) (lf 882803388063301646) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 68177036410924) (lf 7822122132363240767512)))) (node (node (node (node (lf 10000375941) (lf 9298059816646293913624) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307651596) (lf 9372026973210245202010) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119860459298954) (lf 111060607123476) (lf 119860459298954) (lf 119860459298954)) (lf 62129722695729)) (node (node (lf 43432789811215) (lf 9150404802561591132190) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339638579237) (lf 1157559254585868308) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 93469494558756) (lf 1728595) (lf 1728595)) (lf 68727732084845)) (node (node (lf 47832447049751) (lf 8855337969871575646252) (lf 47832447049751) (lf 47832447049751)) (node (lf 33539064487963) (lf 1157554858552557618) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973385241) (lf 16375529588) (lf 5973385241) (lf 5973385241)) (lf 3506485)) (node (node (lf 122056529404054) (lf 9371900852629469298742) (lf 122056529404054) (lf 122056529404054)) (node (lf 1056817) (lf 675616917838544908) (lf 1056817) (lf 1056817)) (lf 8523604047) (lf 9371648630159615164432))) (node (node (node (lf 40134926082057) (lf 7822176177757792567324) (lf 40134926082057) (lf 40134926082057)) (node (lf 8707655931444491223180) (lf 1157554855733985288) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114897932) (lf 90170020102166) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 65978550091828)) (node (node (lf 82209907429036952849072136) (lf 9372080983420424912926) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 134702322573461) (lf 141300398063642) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135158341) (lf 115460130095146) (lf 64327135158341) (lf 64327135158341)) (lf 2089087)) (node (node (lf 963870386419851410) (lf 7822230230848925761582) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 138001260109995) (lf 141300801126474) (lf 138001260109995) (lf 138001260109995)) (lf 67626206978075) (lf 3539273)) (node (node (lf 3489988645) (lf 7822347338732888768584) (lf 3489988645) (lf 3489988645)) (node (lf 9445588753034933305504) (lf 9932275726) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1827033) (lf 7379481334988652527632))) (node (node (node (lf 13624500363) (lf 7600959364060951412764) (lf 13624500363) (lf 13624500363)) (node (lf 3288719377) (lf 1157532865769537548) (lf 3288719377) (lf 3288719377)) (node (lf 8707800064226900869260) (lf 801723204426416150) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 69277219209270)) (node (node (lf 29139004497941) (lf 7896107275837910876200) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508503) (lf 1157554857613033508) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470319253) (lf 111063828348996) (lf 134704470319253) (lf 134704470319253)) (lf 3449251)) (node (node (lf 50029859676187) (lf 7600977388355065577518) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107373) (lf 76974940848136) (lf 12685107373) (lf 12685107373)) (lf 9224371956933029675210) (lf 3514795)) (node (node (lf 57728185999369) (lf 8855365009061525962828) (lf 57728185999369) (lf 57728185999369)) (node (lf 1761481) (lf 11408850958) (lf 1761481) (lf 1761481)) (lf 65978214719560) (lf 8043708236831480463376))) (node (node (node (lf 112711552835723) (lf 9371927859933582409756) (lf 112711552835723) (lf 112711552835723)) (node (lf 16174686353) (lf 1318926) (lf 16174686353) (lf 16174686353)) (node (lf 5436448841) (lf 16375513114) (lf 5436448841) (lf 5436448841)) (lf 69827377979451)) (node (node (lf 99516071190661) (lf 9150566937645734903848) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120639541) (lf 17248911468) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003799) (lf 129756465823826) (lf 65426781003799) (lf 65426781003799)) (lf 3522841)) (node (node (lf 8117414157133615890572) (lf 9298276001523035996206) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228243487) (lf 9127657480) (lf 4228243487) (lf 4228243487)) (lf 14832853197) (lf 3416479)) (node (node (lf 102816082665643) (lf 9372026966613175435342) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027399305) (lf 1098993765584617486) (lf 14027399305) (lf 14027399305)) (lf 138554573168812) (lf 7600770210677578252312)))) (node (node (node (node (lf 13221666949) (lf 7896161310237346398232) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059301) (lf 9372081028500401651824) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162635) (lf 9933013012) (lf 59928820162635) (lf 59928820162635)) (lf 132507057660081)) (node (node (lf 5301985295) (lf 7600959365160463040542) (lf 5301985295) (lf 5301985295)) (node (lf 64325524299813) (lf 10067386390) (lf 64325524299813) (lf 64325524299813)) (node (lf 6040502355) (lf 115459727441956) (lf 6040502355) (lf 6040502355)) (lf 114852675792889672121417788)) (node (node (lf 118207768879251) (lf 8043708252224643252268) (lf 118207768879251) (lf 118207768879251)) (node (lf 32439015923739) (lf 1157562555134066738) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384969) (lf 7748542335944778924082) (lf 14564384969) (lf 14564384969)) (lf 3391803)) (node (node (lf 270367) (lf 9150666024534118629430) (lf 270367) (lf 270367)) (node (lf 1564849) (lf 93467883945996) (lf 1564849) (lf 1564849)) (lf 17114587355) (lf 8043492064049366286352))) (node (node (node (lf 110512261111941) (lf 9371702679952213475356) (lf 110512261111941) (lf 110512261111941)) (node (lf 1433647) (lf 1157506477490077708) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 107762206408726) (lf 121509793849541) (lf 121509793849541)) (lf 138555110105300)) (node (node (lf 936836693155217544) (lf 8855220874082240544808) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 103915996881045) (lf 115454224113690) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327672045637) (lf 134151828045866) (lf 64327672045637) (lf 64327672045637)) (lf 1153061709118423230)) (node (node (lf 84628054252200188107210760) (lf 7527109347266800336942) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1126004373065261226) (lf 1157559258746617938) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 67626072694859) (lf 3375445)) (node (node (lf 99517145063557) (lf 8855392028460266979400) (lf 99517145063557) (lf 99517145063557)) (node (lf 5637734469) (lf 801723200399654926) (lf 5637734469) (lf 5637734469)) (lf 1810641) (lf 8043564121643404345360))) (node (node (node (lf 42333143965709) (lf 9298059818845317169180) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288670225) (lf 1157554856002420748) (lf 3288670225) (lf 3288670225)) (node (lf 1695823) (lf 7748542320551616135190) (lf 1695823) (lf 1695823)) (lf 66528440295481)) (node (node (lf 28589181566997) (lf 9371864816135868874792) (lf 28589181566997) (lf 28589181566997)) (node (lf 11437512784544570728470) (lf 17248370730) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 134705007206597) (lf 13154238532) (lf 134705007206597) (lf 134705007206597)) (lf 3358983)) (node (node (lf 49481915793435) (lf 9150512897748741242926) (lf 49481915793435) (lf 49481915793435)) (node (lf 12685058205) (lf 81372987424776) (lf 12685058205) (lf 12685058205)) (lf 1126020867820241098) (lf 3457393)) (node (node (lf 101716168319113) (lf 9372026965513663807564) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874309) (lf 14093533198) (lf 57729796874309) (lf 57729796874309)) (lf 1941613) (lf 9371927853336512643088))) (node (node (node (lf 112711552868493) (lf 9372080982320913285148) (lf 112711552868493) (lf 112711552868493)) (node (lf 3624304691) (lf 141303082745870) (lf 3624304691) (lf 3624304691)) (node (lf 5436416017) (lf 909824986230177818) (lf 5436416017) (lf 5436416017)) (lf 69277555056698)) (node (node (lf 117110136283269) (lf 9372062974519473537064) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639157) (lf 16375513121) (lf 12416639157) (lf 12416639157)) (node (lf 14564384919) (lf 137453047332946) (lf 14564384919) (lf 14564384919)) (lf 3490077)) (node (node (lf 52228882915351) (lf 9371765743541136310324) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325087) (lf 9127772168) (lf 12819325087) (lf 12819325087)) (lf 16980353237) (lf 3539325)) (node (node (lf 102266259734699) (lf 9298122900026426048596) (lf 102266259734699) (lf 102266259734699)) (node (lf 972891882211803272) (lf 6272568606372032331796) (lf 972891882211803272) (lf 972891882211803272)) (lf 69826572574799) (lf 6715371531134182948888))))) (node (node (node (node (node (lf 1204357) (lf 7600878297068635340824) (lf 1204357) (lf 1204357)) (node (lf 59926672416811) (lf 9371927891819419615318) (lf 59926672416811) (lf 59926672416811)) (node (lf 6040436811) (lf 81370839990292) (lf 6040436811) (lf 6040436811)) (lf 69276749652014)) (node (node (lf 7527046280383705464964) (lf 7379481342685233922078) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102816619585683) (lf 9932382228) (lf 102816619585683) (lf 102816619585683)) (node (lf 14027448465) (lf 107759522054170) (lf 14027448465) (lf 14027448465)) (lf 140204578660539)) (node (node (lf 7822230220957683957892) (lf 9297942734051098345516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622745) (lf 16778272890) (lf 12416622745) (lf 12416622745)) (node (lf 999917878962176150) (lf 16778215528) (lf 999917878962176150) (lf 999917878962176150)) (lf 3522857)) (node (node (lf 52231030431767) (lf 9372062981116543303732) (lf 52231030431767) (lf 52231030431767)) (node (lf 17114325167) (lf 1098953083654619144) (lf 17114325167) (lf 17114325167)) (lf 6376087639) (lf 7600743184681767469072))) (node (node (node (lf 188431) (lf 9298239960631389061144) (lf 188431) (lf 188431)) (node (lf 130304007577765) (lf 1157502079175065608) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710733) (lf 10066542614) (lf 59928551710733) (lf 59928551710733)) (lf 2007157)) (node (node (lf 44531361898509) (lf 8855364983772758523934) (lf 44531361898509) (lf 44531361898509)) (node (lf 101716973740181) (lf 88520753332246) (lf 101716973740181) (lf 101716973740181)) (node (lf 119860996235410) (lf 11006820388) (lf 119860996235410) (lf 119860996235410)) (lf 139105067180253)) (node (node (lf 118208171532435) (lf 9298122878036193493036) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178124558541550600218) (lf 1157540566511796298) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368537) (lf 7748542345840383574084) (lf 14564368537) (lf 14564368537)) (lf 3522881)) (node (node (lf 1319069) (lf 8043708259921224646714) (lf 1319069) (lf 1319069)) (node (lf 2105533) (lf 9396092940) (lf 2105533) (lf 2105533)) (lf 17114587343) (lf 7600815242275805528080))) (node (node (node (lf 756688309946753156) (lf 7600842270470639566876) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 104465417232554) (lf 9395511308) (lf 104465417232554) (lf 104465417232554)) (node (lf 130305886871693) (lf 10067230742) (lf 130305886871693) (lf 130305886871693)) (lf 69827109511255)) (node (node (lf 12013707411) (lf 8855256902879259574312) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 141303619682330) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307530437) (lf 115460666966066) (lf 119311307530437) (lf 119311307530437)) (lf 1056889)) (node (node (lf 119307280507017) (lf 9297996778346138517550) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107771) (lf 141303082762348) (lf 8389107771) (lf 8389107771)) (lf 121510733439179) (lf 3359067)) (node (node (lf 98967322140804) (lf 9371909869724328706120) (lf 98967322140804) (lf 98967322140804)) (node (lf 117111747289221) (lf 6979534862) (lf 117111747289221) (lf 117111747289221)) (lf 2105553) (lf 7600959357463881646096))) (node (node (node (lf 41784394776589) (lf 8855364982673246896156) (lf 41784394776589) (lf 41784394776589)) (node (lf 11879702673) (lf 88520752545806) (lf 11879702673) (lf 11879702673)) (node (lf 14027448523) (lf 11945787418) (lf 14027448523) (lf 14027448523)) (lf 113643749955258445145505848)) (node (node (lf 99516071190675) (lf 9371873823335123632168) (lf 99516071190675) (lf 99516071190675)) (node (lf 101167352135830) (lf 13557309514) (lf 101167352135830) (lf 101167352135830)) (node (lf 9003002018649834406036) (lf 13556842570) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3457297)) (node (node (lf 85837127663781805736280076) (lf 9150548926545760272430) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228341815) (lf 90169080578056) (lf 4228341815) (lf 4228341815)) (lf 6241820749) (lf 3424633)) (node (node (lf 101166882300040) (lf 9150548944137946316878) (lf 101166882300040) (lf 101166882300040)) (node (lf 12101532535098593321028) (lf 966670) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 68177238007884) (lf 5829873772398985314328)))) (node (node (node (node (lf 10000343173) (lf 7822320290746845429784) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723179) (lf 9372062999808240975958) (lf 59927477723179) (lf 59927477723179)) (node (lf 120410416439435) (lf 93468420816916) (lf 120410416439435) (lf 120410416439435)) (lf 62129856946281)) (node (node (lf 3154255887) (lf 8855220868584682405918) (lf 3154255887) (lf 3154255887)) (node (lf 102266662445202) (lf 945837291111456788) (lf 102266662445202) (lf 102266662445202)) (node (lf 16174948553) (lf 115456103563290) (lf 16174948553) (lf 16174948553)) (lf 138555311210682)) (node (node (lf 47830836387863) (lf 8043618180232095678508) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622809) (lf 1157554858015686698) (lf 16711622809) (lf 16711622809)) (node (lf 8120901719) (lf 16375513198) (lf 8120901719) (lf 8120901719)) (lf 3375413)) (node (node (lf 86441664369572614550798358) (lf 9371846809433940754486) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 499769) (lf 81373255860236) (lf 499769) (lf 499769)) (lf 6376054863) (lf 7379400270195359711248))) (node (node (node (lf 22541666230281) (lf 9371657643955939688476) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304812884109) (lf 9127862280) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551661581) (lf 82470351618070) (lf 59928551661581) (lf 59928551661581)) (lf 68727329169461)) (node (node (lf 44531361882121) (lf 9371927861033094037534) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702859460787) (lf 2105370) (lf 134702859460787) (lf 134702859460787)) (node (lf 48933972369429) (lf 97867943788586) (lf 48933972369429) (lf 48933972369429)) (lf 9445872513900345000124)) (node (node (lf 963857191877664914) (lf 9372026947921477763116) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 105015911276715) (lf 1157559258209747018) (lf 105015911276715) (lf 105015911276715)) (node (lf 51133398278219) (lf 1126007667170328644) (lf 51133398278219) (lf 51133398278219)) (lf 3424585)) (node (node (lf 29140078370853) (lf 9372062984415078187066) (lf 29140078370853) (lf 29140078370853)) (node (lf 1450145) (lf 9396207628) (lf 1450145) (lf 1450145)) (lf 729169) (lf 6862963493724590800912))) (node (node (node (lf 900812294652559497) (lf 9371729701549977747484) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12752117930) (lf 1157518572118163468) (lf 12752117930) (lf 12752117930)) (node (lf 130306960629901) (lf 7748398205363540017174) (lf 130306960629901) (lf 130306960629901)) (lf 69277286588502)) (node (node (lf 14161436819) (lf 8043618178033072422952) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424645268) (lf 11006910500) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330785941) (lf 134152364916786) (lf 121510330785941) (lf 121510330785941)) (lf 2105593)) (node (node (lf 7969822190145161576584) (lf 7896107279136445759534) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107757) (lf 17247944814) (lf 8389107757) (lf 8389107757)) (lf 138003676356819) (lf 3440993)) (node (node (lf 57728185999397) (lf 9372026963314640552008) (lf 57728185999397) (lf 57728185999397)) (node (lf 116561924366468) (lf 882795691481792526) (lf 116561924366468) (lf 116561924366468)) (lf 66528037642281) (lf 7600977371862391160848))) (node (node (node (lf 112709673787531) (lf 8855401011470265925660) (lf 112709673787531) (lf 112709673787531)) (node (lf 16174686381) (lf 90170758299662) (lf 16174686381) (lf 16174686381)) (node (lf 5436465225) (lf 851994) (lf 5436465225) (lf 5436465225)) (lf 140754200232120)) (node (node (lf 117110136283283) (lf 9150548923247225389096) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825655833) (lf 2105448) (lf 3825655833) (lf 3825655833)) (node (lf 1761367) (lf 13556957258) (lf 1761367) (lf 1761367)) (lf 3424537)) (node (node (lf 990879889489035404) (lf 9150666020136072118318) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4228309039) (lf 107761266884616) (lf 4228309039) (lf 4228309039)) (lf 6241755165) (lf 3539321)) (node (node (lf 3087368235) (lf 9371927887421373104206) (lf 3087368235) (lf 3087368235)) (node (lf 14027399365) (lf 945853783786012686) (lf 14027399365) (lf 14027399365)) (lf 139104396091597) (lf 7895909108658213191704)))) (node (node (node (node (lf 11074117765) (lf 9371864807339775852568) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307602444) (lf 9372063002007264231514) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119860593516682) (lf 115458653700116) (lf 119860593516682) (lf 119860593516682)) (lf 111225898279995991998988336)) (node (node (lf 43433863553039) (lf 9297978755151535980574) (lf 43433863553039) (lf 43433863553039)) (node (lf 29140480991253) (lf 141297177247764) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033618231379) (lf 97867541135396) (lf 50033618231379) (lf 50033618231379)) (lf 114852675792889672658419804)) (node (node (lf 387339256781275159) (lf 7600977387255553949740) (lf 387339256781275159) (lf 387339256781275159)) (node (lf 33539064422427) (lf 97863917256737) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120901705) (lf 137455329034356) (lf 8120901705) (lf 8120901705)) (lf 3359031)) (node (node (lf 999903581619609750) (lf 8855401025763917086774) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 96718788214909369626001440) (lf 9395453964) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 6375989279) (lf 7379409277394614468624))) (node (node (node (lf 324281165013975049) (lf 7895963154052764991516) (lf 324281165013975049) (lf 324281165013975049)) (node (lf 8707709976289488486540) (lf 1157559253780561928) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082885) (lf 738672809643114518) (lf 114912724082885) (lf 114912724082885)) (lf 68177573347380)) (node (node (lf 82209907429036952849055752) (lf 7379481348182792060968) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 101716973625493) (lf 111055640731674) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 11409358890) (lf 46734814781461) (lf 46734814781461)) (lf 69827243729007)) (node (node (lf 1253401) (lf 6863008546213539004462) (lf 1253401) (lf 1253401)) (node (lf 855787295844221098) (lf 1157562556744679498) (lf 855787295844221098) (lf 855787295844221098)) (lf 52232909905995) (lf 3391821)) (node (node (lf 3490021413) (lf 8855365006862502707272) (lf 3490021413) (lf 3490021413)) (node (lf 1613893) (lf 82465117093902) (lf 1613893) (lf 1613893)) (lf 1827025) (lf 7527055287578597376016))) (node (node (node (lf 111062084059275) (lf 7822320292945868685340) (lf 111062084059275) (lf 111062084059275)) (node (lf 3288703017) (lf 1157536164304470028) (lf 3288703017) (lf 3288703017)) (node (lf 8707854109071898132620) (lf 9002812831175090257942) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2039929)) (node (node (lf 46731190542357) (lf 8855337967672552390696) (lf 46731190542357) (lf 46731190542357)) (node (lf 65425170161715) (lf 11408850977) (lf 65425170161715) (lf 65425170161715)) (node (lf 134704738771141) (lf 115461874925636) (lf 134704738771141) (lf 134704738771141)) (lf 3482023)) (node (node (lf 50031738724379) (lf 7896134300734210031662) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107357) (lf 630578722004631560) (lf 12685107357) (lf 12685107357)) (lf 999920078253867210) (lf 3539297)) (node (node (lf 10920940896786848227336) (lf 9298086866831360507980) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1761487) (lf 11945787406) (lf 1761487) (lf 1761487)) (lf 65978214719528) (lf 8855364976076177129488))) (node (node (node (lf 95117487743109) (lf 9298239962830412316700) (lf 95117487743109) (lf 95117487743109)) (node (lf 8855234388183685070992) (lf 1056782) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965261) (lf 966682) (lf 7583965261) (lf 7583965261)) (lf 68727731871803)) (node (node (lf 117108257235077) (lf 9371927866530652176424) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825541145) (lf 901153) (lf 3825541145) (lf 3825541145)) (node (lf 65427317907479) (lf 14093762642) (lf 65427317907479) (lf 65427317907479)) (lf 3375389)) (node (node (lf 1302559) (lf 9372062977818008420398) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 129751499767816) (lf 8523341871) (lf 8523341871)) (lf 16980353243) (lf 3441021)) (node (node (lf 96218878664843) (lf 9372062995410194464846) (lf 96218878664843) (lf 96218878664843)) (node (lf 14564270217) (lf 137447141720078) (lf 14564270217) (lf 14564270217)) (lf 131957301805228) (lf 9297870665461944008728)))) (node (node (node (node (lf 13221798021) (lf 8855392002071987912728) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 9372081032898448162936) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458688581) (lf 134150351650836) (lf 51132458688581) (lf 51132458688581)) (lf 140753663525072)) (node (node (lf 43433863667727) (lf 7822320294045380313118) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987297813) (lf 17248206870) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410953392339) (lf 11006705700) (lf 120410953392339) (lf 120410953392339)) (lf 114852675792886373586534460)) (node (node (lf 100615985504407) (lf 9371873825534146887724) (lf 100615985504407) (lf 100615985504407)) (node (lf 67623924949035) (lf 141300398358596) (lf 67623924949035) (lf 67623924949035)) (node (lf 16711885015) (lf 9224281861844227407922) (lf 16711885015) (lf 16711885015)) (lf 3375425)) (node (node (lf 270365) (lf 9372026953419035902006) (lf 270365) (lf 270365)) (node (lf 1564833) (lf 97865930522636) (lf 1564833) (lf 1564833)) (lf 14967070879) (lf 9371657637358869921808))) (node (node (node (lf 92919001391241) (lf 6862963500321660567580) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941189349391) (lf 1157507577001721868) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886871749) (lf 111060741341206) (lf 130305886871749) (lf 130305886871749)) (lf 138555110105268)) (node (node (lf 936845490254913676) (lf 9150368779262130241576) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 134702859460773) (lf 141301337702426) (lf 134702859460773) (lf 134702859460773)) (node (lf 51132995510293) (lf 11409473578) (lf 51132995510293) (lf 51132995510293)) (lf 140754602934462)) (node (node (lf 84628054252200188107194376) (lf 7600896323561772761134) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1126003273486450858) (lf 141303082745960) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 50033349713947) (lf 3391829)) (node (node (lf 99517413499013) (lf 9298113886230101524552) (lf 99517413499013) (lf 99517413499013)) (node (lf 5637767237) (lf 945838390622994446) (lf 5637767237) (lf 5637767237)) (lf 2105565) (lf 8855220860888101011472))) (node (node (node (lf 42334217707533) (lf 7822338307344378200092) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703081) (lf 141296640311308) (lf 7583703081) (lf 7583703081)) (node (lf 61028331806795) (lf 945838392502534166) (lf 61028331806795) (lf 61028331806795)) (lf 66528306077785)) (node (node (lf 46181367611413) (lf 7896134297435675148328) (lf 46181367611413) (lf 46181367611413)) (node (lf 101717107957911) (lf 11945787425) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510330671253) (lf 134153572876356) (lf 121510330671253) (lf 121510330671253)) (lf 3383707)) (node (node (lf 49481915809819) (lf 9298086850338686091310) (lf 49481915809819) (lf 49481915809819)) (node (lf 16980091061) (lf 675614712641273864) (lf 16980091061) (lf 16980091061)) (lf 1126021967331868874) (lf 3482023)) (node (node (lf 828759099802157192) (lf 9372062994310682837068) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 44535120437257) (lf 851982) (lf 44535120437257) (lf 44535120437257)) (lf 68727060930637) (lf 9298239956233342550032))) (node (node (node (lf 112711552835717) (lf 6715371534432717832222) (lf 112711552835717) (lf 112711552835717)) (node (lf 3892740147) (lf 17247879182) (lf 3892740147) (lf 3892740147)) (node (lf 7583965201) (lf 97863514603546) (lf 7583965201) (lf 7583965201)) (lf 68177976049722)) (node (node (lf 6641530511650192507012) (lf 9372080988917983051816) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416639145) (lf 17248977012) (lf 12416639145) (lf 12416639145)) (node (lf 14967038163) (lf 15838576744) (lf 14967038163) (lf 14967038163)) (lf 3359007)) (node (node (lf 34636696870927) (lf 9371864822732938641460) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325179) (lf 137448081276936) (lf 17114325179) (lf 17114325179)) (lf 14832803997) (lf 3359103)) (node (node (lf 95669055742090) (lf 9371909876321398472788) (lf 95669055742090) (lf 95669055742090)) (node (lf 1663051) (lf 9932324884) (lf 1663051) (lf 1663051)) (lf 69826572574767) (lf 6862945483724127797272))))) (node (node (node (node (node (lf 1204363) (lf 9297978751853001097240) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 9150666042126304673878) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410416455883) (lf 81371779514388) (lf 120410416455883) (lf 120410416455883)) (lf 61580100878382)) (node (node (lf 7527046286980976582794) (lf 7600842271570151194654) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 837769598330101906) (lf 10805739540) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14027432137) (lf 111057654333466) (lf 14027432137) (lf 14027432137)) (lf 139654890217690)) (node (node (lf 7822230220957885309060) (lf 9371729710346070769708) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711622837) (lf 17249026170) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 15838593132) (lf 1777753) (lf 1777753)) (lf 3391789)) (node (node (lf 52231030431759) (lf 9372080995515052818484) (lf 52231030431759) (lf 52231030431759)) (node (lf 17114325151) (lf 738667307118739468) (lf 17114325151) (lf 17114325151)) (lf 6376087631) (lf 7895891089861657165840))) (node (node (node (lf 144037499748360) (lf 9372026936926361485336) (lf 144037499748360) (lf 144037499748360)) (node (lf 130304007577741) (lf 1157506477221642248) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162629) (lf 765694402843852822) (lf 59928820162629) (lf 59928820162629)) (lf 68727597867093)) (node (node (lf 26939175854089) (lf 9371873817837565493278) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702591025331) (lf 141297311465494) (lf 134702591025331) (lf 134702591025331)) (node (lf 119861130453138) (lf 137449960325156) (lf 119861130453138) (lf 119861130453138)) (lf 139104664527069)) (node (node (lf 118209782145171) (lf 9298140892434703007788) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916399648939) (lf 141300801011786) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711885001) (lf 9224281871739832057924) (lf 16711885001) (lf 16711885001)) (lf 3547567)) (node (node (lf 1319065) (lf 9298086856935755857978) (lf 1319065) (lf 1319065)) (node (lf 1515697) (lf 129751768203276) (lf 1515697) (lf 1515697)) (lf 17114587295) (lf 7895963147455695224848))) (node (node (node (lf 900803498022609028) (lf 7822203199355556839452) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11812593834) (lf 10805673996) (lf 11812593834) (lf 11812593834)) (node (lf 130306155323589) (lf 134150485868566) (lf 130306155323589) (lf 130306155323589)) (lf 69827109511223)) (node (node (lf 14161191059) (lf 9150404808059149271080) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 17247944730) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771155) (lf 11946229810) (lf 134704738771155) (lf 134704738771155)) (lf 1056881)) (node (node (lf 101715094446217) (lf 9371783754641110941742) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074925) (lf 1157559260491448428) (lf 4094074925) (lf 4094074925)) (lf 138003542139091) (lf 3391835)) (node (node (lf 98967590576260) (lf 8855419050058031251528) (lf 98967590576260) (lf 98967590576260)) (node (lf 116561924391109) (lf 134148203429902) (lf 116561924391109) (lf 116561924391109)) (lf 1712289) (lf 7822320286348798918672))) (node (node (node (lf 41784394874893) (lf 7896161312436369653788) (lf 41784394874893) (lf 41784394874893)) (node (lf 16174686383) (lf 2214805518) (lf 16174686383) (lf 16174686383)) (node (lf 14966972619) (lf 13153894426) (lf 14966972619) (lf 14966972619)) (lf 113643749955257345633878072)) (node (node (lf 117108257235091) (lf 7896161319033439420456) (lf 117108257235091) (lf 117108257235091)) (node (lf 104465954168982) (lf 17248632906) (lf 104465954168982) (lf 104465954168982)) (node (lf 9002984002601856041108) (lf 129755928952906) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3490065)) (node (node (lf 85837127663781805736230924) (lf 9371909855430677545006) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228341807) (lf 6272631650169745866760) (lf 4228341807) (lf 4228341807)) (lf 8389369941) (lf 3449251)) (node (node (lf 828759099802157192) (lf 9371909873022863589454) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12101460473106039078920) (lf 16778215438) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 68177238007852) (lf 6198808653873847435288)))) (node (node (node (node (lf 11074084997) (lf 7896107267041817853976) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964941) (lf 9372081014206750490710) (lf 59926403964941) (lf 59926403964941)) (node (lf 119860593524939) (lf 97866467393556) (lf 119860593524939) (lf 119860593524939)) (lf 62129856913457)) (node (node (lf 5301739535) (lf 7379517371482252951582) (lf 5301739535) (lf 5301739535)) (node (lf 102266796662930) (lf 141297177133076) (lf 102266796662930) (lf 102266796662930)) (node (lf 14027399313) (lf 134148204068890) (lf 14027399313) (lf 14027399313)) (lf 139654822838458)) (node (node (lf 47832447000599) (lf 9297996777246626889772) (lf 47832447000599) (lf 47832447000599)) (node (lf 1531963) (lf 1157562554597195818) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 966766) (lf 5973385289) (lf 5973385289)) (lf 3391797)) (node (node (lf 86441664369572614550765582) (lf 9371864823832450269238) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 466993) (lf 82472767504396) (lf 466993) (lf 466993)) (lf 8523604055) (lf 7600761199080276983824))) (node (node (node (lf 40133852274697) (lf 7379454319987958022172) (lf 40133852274697) (lf 40133852274697)) (node (lf 6936768500368374268044) (lf 1157540562082611208) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344237589254090412032012) (lf 82470754271254) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 68177774944340)) (node (node (lf 44533509398537) (lf 9372026940224896368670) (lf 44533509398537) (lf 44533509398537)) (node (lf 99517816152213) (lf 141298653020186) (lf 99517816152213) (lf 99517816152213)) (node (lf 51132995625029) (lf 107763548586026) (lf 51132995625029) (lf 51132995625029)) (lf 9445872513899808129212)) (node (node (lf 963870386017198226) (lf 9372062976718496792620) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 138001528610995) (lf 111058593857569) (lf 138001528610995) (lf 138001528610995)) (node (lf 51133398278171) (lf 134148204118120) (lf 51133398278171) (lf 51133398278171)) (lf 3457353)) (node (node (lf 28590255439909) (lf 9372080998813587701818) (lf 28590255439909) (lf 28590255439909)) (node (lf 2105521) (lf 137448349712396) (lf 2105521) (lf 2105521)) (lf 106390194915959185433296928) (lf 7822194185559232315408))) (node (node (node (lf 11476770955) (lf 9371756723147742019612) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 1157522970164740108) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 765694407944257558) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69277286588470)) (node (node (lf 945853788350218387) (lf 9371783751342576058408) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1499191) (lf 17248321572) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 11946344498) (lf 134704470319301) (lf 134704470319301)) (lf 2105585)) (node (node (lf 7969822190145161560200) (lf 8855337970971087274030) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8389107741) (lf 141304022384750) (lf 8389107741) (lf 8389107741)) (lf 138003676356811) (lf 3473761)) (node (node (lf 57727112224777) (lf 9372062992111659581512) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430101705) (lf 945846087204503566) (lf 14430101705) (lf 14430101705)) (lf 62129453998121) (lf 7822338300747308433424))) (node (node (node (lf 95118293049483) (lf 9298122869240100470812) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879653521) (lf 141298250317838) (lf 11879653521) (lf 11879653521)) (node (lf 7583965263) (lf 15838576666) (lf 7583965263) (lf 7583965263)) (lf 2056315)) (node (node (lf 99516339658901) (lf 9298122875837170237480) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120639543) (lf 15838576673) (lf 8120639543) (lf 8120639543)) (node (lf 65426915254355) (lf 137452510462026) (lf 65426915254355) (lf 65426915254355)) (lf 3473689)) (node (node (lf 990895282853224596) (lf 9298239972726016966702) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 4228309023) (lf 111059801817096) (lf 4228309023) (lf 4228309023)) (lf 8389369885) (lf 3375485)) (node (node (lf 3892674603) (lf 9150666037728258162766) (lf 3892674603) (lf 3892674603)) (node (lf 14564270277) (lf 1062957271447273486) (lf 14564270277) (lf 14564270277)) (lf 139104127393965) (lf 6198817661073102192664)))) (node (node (node (node (lf 13221601413) (lf 7822347312344609701912) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 9372081016405773746266) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 9932963860) (lf 1679437) (lf 1679437)) (lf 111225898279995991730552880)) (node (node (lf 3154370575) (lf 9371765731446508404766) (lf 3154370575) (lf 3154370575)) (node (lf 64324987412517) (lf 10066599958) (lf 64324987412517) (lf 64324987412517)) (node (lf 5772050515) (lf 107763145932836) (lf 5772050515) (lf 5772050515)) (lf 114852675792889672658419772)) (node (node (lf 87421443301523) (lf 7822338316140471222316) (lf 87421443301523) (lf 87421443301523)) (node (lf 34638576115755) (lf 97865192816690) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901657) (lf 16778215542) (lf 8120901657) (lf 8120901657)) (lf 3522871)) (node (node (lf 122058542678175) (lf 9371909859828724056118) (lf 122058542678175) (lf 122058542678175)) (node (lf 1564861) (lf 90169349013516) (lf 1564861) (lf 1564861)) (lf 14967070935) (lf 7526983229984559317008))) (node (node (node (lf 92919001325701) (lf 8043537106642709839900) (lf 92919001325701) (lf 92919001325701)) (node (lf 8707709974640019669132) (lf 141296371941384) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323595) (lf 93468555034646) (lf 130306155323595) (lf 130306155323595)) (lf 136905641074869)) (node (node (lf 97316510998665) (lf 7600842277067709333544) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702591025317) (lf 111059332055066) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158293) (lf 129753781469226) (lf 64327135158293) (lf 64327135158293)) (lf 69826975227967)) (node (node (lf 13745439023113) (lf 7896026214343152943150) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150620029098) (lf 141301337882706) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 52232909905947) (lf 3490125)) (node (node (lf 99517413531813) (lf 9371873840927309676616) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734412161093) (lf 10066509838) (lf 46734412161093) (lf 46734412161093)) (lf 2105567) (lf 7600842263873569800208))) (node (node (node (lf 1155085) (lf 7896107269240841109532) (lf 1155085) (lf 1155085)) (node (lf 3288702993) (lf 1157540562351046668) (lf 3288702993) (lf 3288702993)) (node (lf 8707854107422429315212) (lf 882787997719232534) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 66528440393833)) (node (node (lf 46732801155093) (lf 9298059825442386935848) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633258007) (lf 11409825834) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311307415701) (lf 13154189380) (lf 119311307415701) (lf 119311307415701)) (lf 3514795)) (node (node (lf 50031738740763) (lf 8043708253324154880046) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091067) (lf 9126920200) (lf 16980091067) (lf 16980091067)) (lf 1126021967399051474) (lf 3408241)) (node (node (lf 89464347826477860678565896) (lf 9371900864724097204300) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14362984648) (lf 13153894414) (lf 14362984648) (lf 14362984648)) (lf 61579698176040) (lf 8855391997673941401616))) (node (node (node (lf 95118293082253) (lf 9372026939125384740892) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466419) (lf 2105358) (lf 1466419) (lf 1466419)) (node (lf 5436448785) (lf 16778215450) (lf 5436448785) (lf 5436448785)) (lf 69827243499579)) (node (node (lf 117110136316053) (lf 9298239969427482083368) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639529) (lf 1056878) (lf 8120639529) (lf 8120639529)) (node (lf 12618104422856315822102) (lf 134154512400466) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 3391773)) (node (node (lf 17044242358287) (lf 9372080992216517935150) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325111) (lf 9127706632) (lf 12819325111) (lf 12819325111)) (lf 14832853149) (lf 3473789)) (node (node (lf 102815948431499) (lf 9372081009808703979598) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912455598217) (lf 675621309711040532) (lf 114912455598217) (lf 114912455598217)) (lf 138554371571884) (lf 9371657641756916432920)))) (node (node (node (node (lf 7231862348606289805445) (lf 9298113859841822457880) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 17247830049) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551710789) (lf 9933078548) (lf 59928551710789) (lf 59928551710789)) (lf 140753663525040)) (node (node (lf 1187857) (lf 8855337962174994251806) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 141297311350806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211795902611) (lf 129753378816036) (lf 118211795902611) (lf 118211795902611)) (lf 139105067245805)) (node (node (lf 118208171548823) (lf 7896161321232462676012) (lf 118208171548823) (lf 118208171548823)) (node (lf 67623924949019) (lf 1157554859760517188) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384921) (lf 9002956961756329164850) (lf 14564384921) (lf 14564384921)) (lf 3408193)) (node (node (lf 270361) (lf 9372062982216054931510) (lf 270361) (lf 270361)) (node (lf 2105535) (lf 107761535320076) (lf 2105535) (lf 2105535)) (lf 14967038159) (lf 6420223621556246741008))) (node (node (node (lf 110511187435657) (lf 7822194192156302082076) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026184060971) (lf 141296639623180) (lf 61026184060971) (lf 61026184060971)) (node (lf 112713566560397) (lf 115458787917846) (lf 112713566560397) (lf 112713566560397)) (lf 136355885252788)) (node (node (lf 936845490254913672) (lf 9371729708147047514152) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 134702859460757) (lf 17247830042) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 137450362978346) (lf 64327135043605) (lf 64327135043605)) (lf 2105473)) (node (node (lf 84122774184073) (lf 8043618181331607306286) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126004372998078634) (lf 17247879272) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 67626072694811) (lf 3424597)) (node (node (lf 810742502202318980) (lf 8855401035659521736776) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 117111747322053) (lf 213006) (lf 117111747322053) (lf 117111747322053)) (lf 1810593) (lf 9371729694952907980816))) (node (node (node (lf 42334217805837) (lf 8855355975473992138780) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703057) (lf 1157559254048997388) (lf 7583703057) (lf 7583703057)) (node (lf 61029271330891) (lf 1125982378402955286) (lf 61029271330891) (lf 61029271330891)) (lf 66528306077753)) (node (node (lf 46182978224149) (lf 8855364989270316662824) (lf 46182978224149) (lf 46182978224149)) (node (lf 105015642841239) (lf 17248436274) (lf 105015642841239) (lf 105015642841239)) (node (lf 134704470204565) (lf 13154304068) (lf 134704470204565) (lf 134704470204565)) (lf 3457287)) (node (node (lf 1286173) (lf 9371873826633658515502) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 82472499068936) (lf 12684992669) (lf 12684992669)) (lf 6241869909) (lf 3506545)) (node (node (lf 101166882300068) (lf 9372081008709192351820) (lf 101166882300068) (lf 101166882300068)) (node (lf 57730333745221) (lf 15838576654) (lf 57730333745221) (lf 57730333745221)) (lf 68727060930605) (lf 9372026932528314974224))) (node (node (node (lf 112711552966797) (lf 7895963155152276619294) (lf 112711552966797) (lf 112711552966797)) (node (lf 3892756531) (lf 141303619682318) (lf 3892756531) (lf 3892756531)) (node (lf 14027448525) (lf 97863917256730) (lf 14027448525) (lf 14027448525)) (lf 69277487677498)) (node (node (lf 7822122132367603810436) (lf 7600842279266732589100) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416639129) (lf 1319030) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631447) (lf 901224) (lf 122609976631447) (lf 122609976631447)) (lf 3408159)) (node (node (lf 52228882915343) (lf 9371873829932193398836) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819292335) (lf 801715507442368520) (lf 12819292335) (lf 12819292335)) (lf 16980353229) (lf 3383707)) (node (node (lf 102266125508746) (lf 9298239993616737894484) (lf 102266125508746) (lf 102266125508746)) (node (lf 50033081294923) (lf 765693303332225044) (lf 50033081294923) (lf 50033081294923)) (lf 62129856700463) (lf 7895963151853741735960))))) (node (node (node (node (node (lf 9799024772) (lf 9371765728147973521432) (lf 9799024772) (lf 9799024772)) (node (lf 59926403964965) (lf 9298239994716249522262) (lf 59926403964965) (lf 59926403964965)) (node (lf 113813212455051) (lf 1125981278890573844) (lf 113813212455051) (lf 113813212455051)) (lf 69276682272814)) (node (node (lf 7527046286980775231620) (lf 7895990176750040891422) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 102266796671155) (lf 9933168660) (lf 102266796671155) (lf 102266796671155)) (node (lf 16174948557) (lf 111058056986650) (lf 16174948557) (lf 16174948557)) (lf 139654890217658)) (node (node (lf 1237015) (lf 9371765739143089799212) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 1157522972178006058) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 134156257230956) (lf 5973401685) (lf 5973401685)) (lf 3457325)) (node (node (lf 86440483642843358226989070) (lf 8855337975369133785142) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 516153) (lf 9395355660) (lf 516153) (lf 516153)) (lf 8523604059) (lf 9297843639466133225488))) (node (node (node (lf 1122313) (lf 9372080980121890029592) (lf 1122313) (lf 1122313)) (node (lf 130304812884133) (lf 141296371187720) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 801723200399687702) (lf 44535388872717) (lf 44535388872717)) (lf 68727597867061)) (node (node (lf 44531361898505) (lf 9371900839435329765406) (lf 44531361898505) (lf 44531361898505)) (node (lf 103915996995749) (lf 270362) (lf 103915996995749) (lf 103915996995749)) (node (lf 1744981) (lf 7231889378995314442276) (lf 1744981) (lf 1744981)) (lf 139104664527037)) (node (node (lf 118209782210711) (lf 9371927868729675431980) (lf 118209782210711) (lf 118209782210711)) (node (lf 138001394393267) (lf 1157554860163170378) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711884953) (lf 9224317900536851087428) (lf 16711884953) (lf 16711884953)) (lf 3375433)) (node (node (lf 1319057) (lf 9371873833230728282170) (lf 1319057) (lf 1319057)) (node (lf 1515681) (lf 9396142092) (lf 1515681) (lf 1515681)) (lf 778329) (lf 9297915697060171284496))) (node (node (node (lf 900812294115631236) (lf 7895990175650529263644) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 104465417232554) (lf 9396297740) (lf 104465417232554) (lf 104465417232554)) (node (lf 130306155323533) (lf 10067296278) (lf 130306155323533) (lf 130306155323533)) (lf 66528440148023)) (node (node (lf 12013723795) (lf 9371765736944066543656) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 141304022384666) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330785989) (lf 129754318340146) (lf 121510330785989) (lf 121510330785989)) (lf 2105599)) (node (node (lf 119307280490633) (lf 7600959373956556062766) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389107765) (lf 141303082827884) (lf 8389107765) (lf 8389107765)) (lf 138003542139083) (lf 3375457)) (node (node (lf 1384489) (lf 9150566955237920948296) (lf 1384489) (lf 1384489)) (node (lf 112163609419908) (lf 11006148622) (lf 112163609419908) (lf 112163609419908)) (lf 9445732885817342951584) (lf 7896107262643771342864))) (node (node (node (lf 86321394720907) (lf 8855392004271011168284) (lf 86321394720907) (lf 86321394720907)) (node (lf 11879686313) (lf 8657256462) (lf 11879686313) (lf 11879686313)) (node (lf 122059751022794) (lf 13556596762) (lf 122059751022794) (lf 122059751022794)) (lf 140754200461496)) (node (node (lf 99516339626131) (lf 9298113868637915480104) (lf 99516339626131) (lf 99516339626131)) (node (lf 104465887019158) (lf 14094180434) (lf 104465887019158) (lf 104465887019158)) (node (lf 9003002017000365523092) (lf 13556891722) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3522833)) (node (node (lf 103914386137229) (lf 8855419035764380090414) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228341791) (lf 93467615510536) (lf 4228341791) (lf 4228341791)) (lf 6241820701) (lf 3473785)) (node (node (lf 1400875) (lf 8855419053356566134862) (lf 1400875) (lf 1400875)) (node (lf 12101532535098593320968) (lf 882798990016725006) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 61579966644268) (lf 6715317487938654404632)))) (node (node (node (node (lf 13221568645) (lf 8855337958876459368472) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 9150666044325327929434) (lf 59926403915789) (lf 59926403915789)) (node (lf 113263389532298) (lf 107762072190996) (lf 113263389532298) (lf 113263389532298)) (lf 62129722695761)) (node (node (lf 25840603766799) (lf 7600878300367170224158) (lf 25840603766799) (lf 25840603766799)) (node (lf 1482805) (lf 1157554856539291668) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 134148204118042) (lf 16174948497) (lf 16174948497)) (lf 2072701)) (node (node (lf 5838725143) (lf 9371783753541599313964) (lf 5838725143) (lf 5838725143)) (node (lf 33539064487979) (lf 141299190399026) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901717) (lf 16778215534) (lf 8120901717) (lf 8120901717)) (lf 3424565)) (node (node (lf 104464343359638) (lf 9371873831031705026614) (lf 104464343359638) (lf 104464343359638)) (node (lf 1056825) (lf 6272568601973985820684) (lf 1056825) (lf 1056825)) (lf 6376054815) (lf 7822122127965194256400))) (node (node (node (lf 40134926016521) (lf 7600815248872875294748) (lf 40134926016521) (lf 40134926016521)) (node (lf 8707709976289488486564) (lf 141296371826696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947084) (lf 82471291142166) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68177774944308)) (node (node (lf 82209907429036952849072140) (lf 9372062969021915398174) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 134702322573477) (lf 141299189956634) (lf 134702322573477) (lf 134702322573477)) (node (lf 51132995624981) (lf 111062083518506) (lf 51132995624981) (lf 51132995624981)) (lf 9445872510601273245884)) (node (node (lf 963870386419859607) (lf 9372080991117006307372) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 138001528610987) (lf 111059332415562) (lf 138001528610987) (lf 138001528610987)) (lf 51133398212635) (lf 3490121)) (node (node (lf 2953117733) (lf 9371864833728054919240) (lf 2953117733) (lf 2953117733)) (node (lf 2105505) (lf 882782500161093644) (lf 2105505) (lf 2105505)) (lf 1827037) (lf 9371720687753653223440))) (node (node (node (lf 13624254603) (lf 9371765730346996776988) (lf 13624254603) (lf 13624254603)) (node (lf 3288719405) (lf 882794047046451212) (lf 3288719405) (lf 3288719405)) (node (lf 8117504253868195217548) (lf 7453286328980669349910) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 65978684325942)) (node (node (lf 1220629) (lf 7600959370658021179432) (lf 1220629) (lf 1220629)) (node (lf 65424767508531) (lf 141298250874916) (lf 65424767508531) (lf 65424767508531)) (node (lf 117112149942421) (lf 137450899849266) (lf 117112149942421) (lf 117112149942421)) (lf 3416479)) (node (node (lf 32437673631771) (lf 9150485876150976970798) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107381) (lf 5534653800828964536328) (lf 12685107381) (lf 12685107381)) (lf 138003407855819) (lf 3490145)) (node (node (lf 57727649128457) (lf 9372081006510169096264) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695945) (lf 90166933094414) (lf 1695945) (lf 1695945)) (lf 66527500509225) (lf 9371864802941729341456))) (node (node (node (lf 112710479093899) (lf 9371909845535072895004) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174686377) (lf 270350) (lf 16174686377) (lf 16174686377)) (node (lf 5436465169) (lf 901146) (lf 5436465169) (lf 5436465169)) (lf 69827377979483)) (node (node (lf 117108525703317) (lf 8855419032465845207080) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825639465) (lf 15838748780) (lf 3825639465) (lf 3825639465)) (node (lf 65427317907539) (lf 14093713490) (lf 65427317907539) (lf 65427317907539)) (lf 3490073)) (node (node (lf 990895282853224588) (lf 9372026949020989390894) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341879) (lf 115457848393736) (lf 8523341879) (lf 8523341879)) (lf 14832853205) (lf 3391869)) (node (node (lf 3892690987) (lf 9298239990318203011150) (lf 3892690987) (lf 3892690987)) (node (lf 13490495625) (lf 115455700910094) (lf 13490495625) (lf 13490495625)) (lf 138554573168844) (lf 7379409281792660979736)))) (node (node (node (node (lf 11074183301) (lf 8855364980474223640600) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577771) (lf 9372063014101892137072) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388921925) (lf 129752305074196) (lf 44535388921925) (lf 44535388921925)) (lf 111225898279994892218925104)) (node (node (lf 5301854223) (lf 8043618172535514284062) (lf 5301854223) (lf 5301854223)) (node (lf 64324987412501) (lf 10805755926) (lf 64324987412501) (lf 64324987412501)) (node (lf 6040485971) (lf 111061680865316) (lf 6040485971) (lf 6040485971)) (lf 114852675792889672658288700)) (node (node (lf 100615582834835) (lf 9371864818334892130348) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638576050203) (lf 141299190513714) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384981) (lf 882803390882021426) (lf 14564384981) (lf 14564384981)) (lf 3359035)) (node (node (lf 999903581619609750) (lf 9371927874227233570870) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1564857) (lf 6272631652368769122316) (lf 1564857) (lf 1564857)) (lf 14967070927) (lf 7895918111459421437968))) (node (node (node (lf 110511187370117) (lf 9297915703657241051164) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707709976289488437388) (lf 141296639524876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082829) (lf 97866601611286) (lf 114912724082829) (lf 114912724082829)) (lf 139104664330421)) (node (node (lf 114908697043081) (lf 7895990182247599030312) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702591025301) (lf 141300800765978) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 11409408042) (lf 48933972254741) (lf 48933972254741)) (lf 115457138711704186097745982)) (node (node (lf 84628054252200188107210772) (lf 9150404811357684154414) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1126004373065261234) (lf 141301337931858) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 67626341195803) (lf 3359055)) (node (node (lf 95119098552453) (lf 7896161336625625464904) (lf 95119098552453) (lf 95119098552453)) (node (lf 5100863557) (lf 765694402843820046) (lf 5100863557) (lf 5100863557)) (lf 1810649) (lf 7895990169053459496976))) (node (node (node (lf 24740957921293) (lf 8855337961075482624028) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703085) (lf 141296640262156) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898083468) (lf 9224254824853300346902) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 66528440295513)) (node (node (lf 46732801187861) (lf 9371846801737359360040) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437260579666835947542) (lf 11409563690) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 134704738771093) (lf 129755526299716) (lf 134704738771093) (lf 134704738771093)) (lf 3547567)) (node (node (lf 31887850700827) (lf 8855364992568851546158) (lf 31887850700827) (lf 31887850700827)) (node (lf 12685058221) (lf 5534689829625983565832) (lf 12685058221) (lf 12685058221)) (lf 1126021967399051466) (lf 3441009)) (node (node (lf 97318121808009) (lf 9371927886321861476428) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 13556596750) (lf 1646665) (lf 1646665)) (lf 65977744687144) (lf 9298122862643030704144))) (node (node (node (lf 112710479126669) (lf 9372062967922403770396) (lf 112710479126669) (lf 112710479126669)) (node (lf 32439284441139) (lf 17247830030) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965257) (lf 801734195516096538) (lf 7583965257) (lf 7583965257)) (lf 69277555056730)) (node (node (lf 117110136348821) (lf 9372026945722454507560) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639513) (lf 2105454) (lf 8120639513) (lf 8120639513)) (node (lf 14564384979) (lf 14093828178) (lf 14564384979) (lf 14564384979)) (lf 3440925)) (node (node (lf 34636696870935) (lf 9150404814656219037748) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819325103) (lf 134149546344456) (lf 12819325103) (lf 12819325103)) (lf 14832804045) (lf 3506557)) (node (node (lf 102816082649227) (lf 8855401042256591503444) (lf 102816082649227) (lf 102816082649227)) (node (lf 119310502109321) (lf 82473304375316) (lf 119310502109321) (lf 119310502109321)) (lf 1135039063399170220) (lf 6420223625954293252120)))) (node (node (node (node (lf 122889) (lf 8855401009271242670104) (lf 122889) (lf 122889)) (node (lf 130304812884139) (lf 141303082745889) (lf 130304812884139) (lf 130304812884139)) (node (lf 42336231399437) (lf 137448886583316) (lf 42336231399437) (lf 42336231399437)) (lf 140753663295664)) (node (node (lf 9346855575561) (lf 9371864810638310735902) (lf 9346855575561) (lf 9346855575561)) (node (lf 93091568025198314593222676) (lf 1157554856673509398) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119861130461395) (lf 11006754852) (lf 119861130461395) (lf 119861130461395)) (lf 139105067245789)) (node (node (lf 118209782161559) (lf 8043735273822407524396) (lf 118209782161559) (lf 118209782161559)) (node (lf 67623924883483) (lf 1157559257807093828) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564368585) (lf 9224317890641246437426) (lf 14564368585) (lf 14564368585)) (lf 3440961)) (node (node (lf 270353) (lf 9372080996614564446262) (lf 270353) (lf 270353)) (node (lf 1548473) (lf 111060070252556) (lf 1548473) (lf 1548473)) (lf 17114587351) (lf 6862945479326081286160))) (node (node (node (lf 110512261177481) (lf 7895981168451274506268) (lf 110512261177481) (lf 110512261177481)) (node (lf 61027123585067) (lf 738678858970333196) (lf 61027123585067) (lf 61027123585067)) (node (lf 130306960629963) (lf 10067181590) (lf 130306960629963) (lf 130306960629963)) (lf 138554908508340)) (node (node (lf 7674638256168252833928) (lf 7379517376979811090472) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 134702322458773) (lf 141303082745882) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 107764085456946) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1056895)) (node (node (lf 101715094462613) (lf 8855274920576303972398) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094124085) (lf 141303619682408) (lf 4094124085) (lf 4094124085)) (lf 67626072629275) (lf 3359063)) (node (node (lf 98967590600869) (lf 9150548940839411433544) (lf 98967590600869) (lf 98967590600869)) (node (lf 112713432342661) (lf 97859890528270) (lf 112713432342661) (lf 112713432342661)) (lf 1777873) (lf 9371765723749927010320))) (node (node (node (lf 24191134990349) (lf 9371864809538799108124) (lf 24191134990349) (lf 24191134990349)) (node (lf 11879702701) (lf 1157562552583929868) (lf 11879702701) (lf 11879702701)) (node (lf 61028197556239) (lf 11006148634) (lf 61028197556239) (lf 61028197556239)) (lf 113643749955258445950943320)) (node (node (lf 46182978256917) (lf 9150512894450206359592) (lf 46182978256917) (lf 46182978256917)) (node (lf 104465954169010) (lf 13153894433) (lf 104465954169010) (lf 104465954169010)) (node (lf 9003002018649834406084) (lf 137452107808836) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3408145)) (node (node (lf 15944730714125) (lf 7896161322331974303790) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091053) (lf 9127018504) (lf 16980091053) (lf 16980091053)) (lf 6241869901) (lf 3539313)) (node (node (lf 96768365985928) (lf 8855392031758801862734) (lf 96768365985928) (lf 96768365985928)) (node (lf 48933166948361) (lf 901134) (lf 48933166948361) (lf 48933166948361)) (lf 62129722466349) (lf 9372062961325334003728))) (node (node (node (lf 6346382602072256233604) (lf 6862963501421172195358) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 102816619602099) (lf 17247944718) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448521) (lf 97864454127642) (lf 14027448521) (lf 14027448521)) (lf 140204713140443)) (node (node (lf 7822230220957885309074) (lf 8855220876281263800364) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622839) (lf 2105462) (lf 16711622839) (lf 16711622839)) (node (lf 14430134423) (lf 16375513192) (lf 14430134423) (lf 14430134423)) (lf 3424553)) (node (node (lf 34636696838159) (lf 9150548929844295155764) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819292319) (lf 882780300735184904) (lf 12819292319) (lf 12819292319)) (lf 14832738461) (lf 5756068777307456864272)) (node (node (lf 102266259726474) (lf 9372026969911710318676) (lf 102266259726474) (lf 102266259726474)) (node (lf 5235114059) (lf 801722100888059924) (lf 5235114059) (lf 5235114059)) (lf 69826438094895) (lf 7895981166252251250712))))))
set_option maxRecDepth 524288 in
private def p29302 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b242f785f10d8e16ec1d783a31b72379c427807d02e1379e6fa85d90d8e1b2c4ce86cd13361b244cf86bd0b820ebc1d4856d069a1a6c6a4876f071a0bd417b86cf118e201c3aa814d0c2e010423b898a9b731b1c365899d0d92267c2e085bb0c46189427189909a930d342b686650d361d8437fc7710edd06b636686c90bde17c46fa85d90d8e1b2c4ce899b133e1af42dd83af074606b446382f504b636e40678dfd0dfe19943b087630d9e1b443b787570c2e16a423d869b0f7e0d3403c8dfa8dff1bfc0d48db9019e1b3436485ef0be21b1c365899d0b8216ec1d783a90a16143c2898515132a26444c58807093a0ef40a684e9006e001c6a48071051a07d46f346ff9bfa36e406786c70d9a266c0d688c704b61b2c4ce82f51bea176435e85c1075e0ea470186650b56145430b88070eae053436880270dfe07526fecdb9019e1b3436485f1040237d436386cb133a267c1d483a30c46189c4bc82c50596032c1468d61061a07b45844db98d8e1b2c4ce81ad118e0bd424886c91bea267c35e8db91bf938062e183af075a3802701c6c70d9a266c12d86cb133a0bd436485ef0be237d42ec86bd0b860ebc1d687630ece1b4436987570e02185c0ea847b004e1efc700c079017d36e6312850f0aca199425f8db90ec137f636686c90bde10546fa86c713222a342678df787762c6a0d6c6cd0d9217c41008df50d96071c6fb863b051e06b26fbc6c70d9a071c36485f1040237d46fb8df992f206b60da81ad159d37de36386cb133a1b246fa899f0c4e2cfa6fac6c70d962674366899b0d92172c4638df51bee1b1c365899d0d92267c366899b0b96231c1d485f11b4e25e43138afa9bef37dc36386cd13361b2c4ce85c91316172c46380cb051a0a2436686c9075a0ea42f885ef036a079401c800703ea01c46d64df78d8e1b344cd86cb133a17244c585cb118e1764364899f0d7a0eb41d48df71bfa09d42f885ef1bf20ef44c886250aca37fc0f281a9036a25e41a382f1053a1a6c38787650ee537fe36386cb133a1b344cd85c907de262a6fcc6c70d9a266c365899d0b92262c2e588c70b8617042dd83a90746137c1fc8df9007201040da82cb018636ec07e46f18dae1bc26fecdf70d8e1b344cd86cb133a17244c585cb118e1764364899f0d7a16ec1d783a9074617c42f78da712f2189c1a38df9076611241de89910a1e159434d87730da21cf426080cf01ae37ee0b8884e9bf31b1c365899d0d92267c4bc862716721b344cd85c91316172c46385c30b8216ec26f8b1f07f22644259803900822a44082807d1bc137de36386cd13361b2c4ce85cb118e1b246fac5f11be71b2c36483ad075218ec0da81dc9be30ef431c4a93952619545464def857e18ea6f6c1531bd719cc5634de98ada05926f3c6c90d9a0eb41d1822d0be12b465858a59040a2b426f2c6cd0d9217c26f1c6c7074616ec1d78171109e2974548815f158537862dd83af074605ba6efc16f109d37762e185c1002a00241fc4ddb853606ca6ecc20103d5375e36686c90bdd375636385a30b8d374e1bc81949b7b36f40b24dd1873a16d40ca4dcf86b2068c073816c9b9b1c3414f4dcb83460d4c1ba83b09133165c6e3889894a3147c1e54a4f949e29441d84dc9877a15dc22746218d9a18826e3c56f0ae20f2a6e2c71d0725370e3058604913311fc1f685c69107226404980911105226644c808f128d1dee3bd83929b8306d40f24dbf8dae1d4a6dec5ad0dea1dc43a44dbb834615fc03e816e9b731dc439d474f8daa1d3c2d647358ad2178410984310e121d4439a477b8e361df43bd4db7880a154a6dac7710e1936ce14f83930e1a1dc438e4db18a4a19aa1c5c50f0ace130439d873d0d9e1b443b086f70cca0e2c0b24daf8a1e1302520c26706ae06d451fca41147e0ec26d6c26706ae06d41164dab834a052c2e083b09b53059414f86f70eca1c3a6d3c1b506ae0b0a6d2c35704ce0ec26d1c51f090a36861de83f89b3f2a1454483b09b3b15f43574ad595aa2b641d84d9b8a46052e0d2814a831f06841bc818e9b2f0d346cb47178efa1c5a6ccc33103fd365e360856d0726059438e8d958ee21bd26c9c6c10d8a17926c8c4cf0945363e3b887549b1b030c003473f8efa1cfa39bc77d0e6d362e15f81c49b131b3436486c713ea17ec4f74d878b8616ec003800f0012115a6c2c3ad0746006c00a82369af31b343658d789b0713fc0984d81801a07026bfc00f078d35f600780069af7005c00349998d9a1b2c2e685cf133135e62e685cf140935de20a83ba9aeb1b343648d5a9ae7005421e83ca9ae3129c24b4d6f8962125a6b6c019000d358636686c91ac135ae07c8d6981d6001a6aec0171ab9359e2e58b3c9acb189c13d4d6380360f2a6b0c21d0be1357e18c827c9abb03040034d5b887617ba6acc409000d35066a085ee9aaf005c6a84d5581aa2a426a9c0170205354600381f50389353e00d81c29a9b057c06f4d4b899a18e26a4c6cb0d920ea41d1863b1a860b026a3c29504f535160af81589a871b2c36484d10c71350620a84009a7f19244b94d3b8d961b24157863a92071b343648d3b120534f620e84009a771b3436485df0bc225b2481c9030bb623fa69cc0c7000d34de10784231a6b057c0324d33841a07b2698c4ff094934be13f863a8c2b11dc12d85cd0c29) (q (ReplayFast.packedGroup 6 0x5f440387291316009c0168e010f7d05f644a86c70d9a266c365899d0e52262c2e48513035a1b244cf86bd075a0e8c6f38db91bc6033c07a80ef12f2213c1a382f10cca05f43b082370d9e06a46e64de38d8e1b344cd86c9133e26440d68db9168a176c4c68de7112a17042dd83af075213a427181491b0a032400380711bc536e66f38991112a1ca40d686c70d962674364899f0b8216ec1d683a90746189c4bc80f509d236e41628d850196363414683c700e207d41194de78d8e1b344cd86cb133a1ca44c585c9035a1b244cf89070bba2cea6d3c0550d8e1b344cd86cb133a1ca44c585c90a2611dc35e82f70cca1d8c368817d033a1b8442780750f7e0974059417d80aa1b1c366899b0d962674394898b0b92144c364899f0d7a35240be85db0f7e01e44c64d8d8b820ebc1d48d390291264631186c70d9a266c365899d0e52262c2e48513035a1b244cf85c30b762cec2ee85db120e26344c8845700aa01e403e87bf109e05f417a82f11bf2231a4c8c6c70d9a266c364899f035a1b2c4ce87291316172459d85db131a17744838623112a144c2e083af07520e8c26e899100aa01e403e80710f7e213c0be863b05ea0bdc4638807036a05340a482c1018e361a4c8c6c70d9a266c365899d0e52262c2e48a8d0b760ebc1d18a5702e2213c0af8abc912b1b1c365899d0e521b244cf89910c4a22541e480150032377c6f148958d921b1c4cf86cb133a264431286cd13361ca44c585c9035a170c2dd83a90746379c4c6844d08ae013c02a8ddf168a1774483807900f601f43df884f112a0bd417888c712f2369c0da8d8d0595379e2ed83b5163926560da82ca8e5306b436386cd13361b244cf8995131a176c39480270d9626741d683a91676172c0f188c6932b1ca401385c30b82368436386cd13361b2c4ce8995118e172c17a8729004e06b4364899f0d7a170c2e085bb075e0ea44c886250a1e159433287610d9e1cec6f385dd120e38043df802b100e05340a580cf018213041d9844d08ae013c03d80069bcf1b24363899f0d9626744c88625035a2d146efc6cb0d9218e2591c04f000d05f636486c7133e0d342b686cd133611ec12e819f0d96267435e83af02f9225636486c7133e0d342b686cd133611ec12e819f0d96267435e83af0c4a143c0bec6650ec21d8c36786d10dea1b843a58163015e16b40be8dd1112926563948027131f0eb41d481e28e5306b436386cb133a1b344cd86c9133e170c2e083ad07521ca42e588c7131e28c41fc81e50bba176c483898d036a0ef44bc86410c4e28ca4c7c6c70d9a266c365899d0e52172c46381ad0d92267c35e8df51bf6010401f88070f7e067428a847b164626342b485db1bbe015405986df0dc21b8c37286cf0da21b4c36a87330dd61d343ae842f027216b4309845d131e0f344ca84f3168d377e36386cd13361b244cf85db035a16ec1d783a314b201646ef4b238d8e1b344cd86cb133a1ca42e588c7007e1efc02088071bf637d40d685c30b762c8c6ff845696471b1c366899b08f61b2c4ce8515033a16ec1d783a300aa02cc37086e30da21b4c37587210e9a04ec09c80cf030605b44274183820e1b24363899f0d7a16d41d7839d0ada0d342d683930306064c44a4729835a1b1c365899d0d9a266c364899f0b8617042dd8e030bba176c483898d1c16381c591844d08ae013c02a807900fa1efc427819f04ba15b41a683e30dbe1b3c37a816302ca033c39484e10a1614544ca8807093a361c6f34e0b8d8e1b344cd86c9133e176c4c685dd120e06b4365899d0b820ebc1d683a907460bd417b82f11bf6231c4038979036a05340a580f1046e0304704c071000d381e36386cb133a2644364899f0c4a381c31c8a329c0f1b1c365899d1322143c364899f0c4a1af433287670da61c043b186d10dc21b344cd8e030bb626342ee8907035a0eb41d18df507c608dc0d48b3f03aa19040da88c687c7015403c87bf033e0f8a701c1ad167537ee17a82f7118e01044034df584b60974463803f0f7d379e0d686c70d9a266c364899f0b8617042dd83af0752053451880f301ca17742ed8007120e26340388456964706b436386cd13361b244cf83bd132f26342ed8b3a8e5306b436386cb133a1b344cd86c9133e1af42e185c10b760ebc1d180cf09d205b4311884f0cca35240af87630bba176c3688907131a1b8422b80790f7e09741f1c47b016506b636386cb133a1b3436485c10b7617bc0d683e30a1e144c28a89911316201c1de84df09c203d431d43e3835a1b3436485ef1bea176436386cb133a267c35e85c10b7616d46f380cf1bf6188c3128627132225e426f80f501ee0ecc21d83bd100e213c4c5819d0ada0d341f186cf0dea1dbc0b086990aa6265c29e853f16450f8e36386cd133611dc39483e29bf7379c0678df50bb21b1c365899d0d9a266c364899f0d7a170c1d783ad1bf6213c0cd856d069a352434d838d05ea0bdc3b78777118e201c36786d50eaa1be430b816508ee11ec02a898b0f7e010405f4dfb9bce033c36686c90bde17c46fa85d90d8e1b2c4ce899b0d7a37ec33287610ec61da436786d10daa1dbc3ab86ef1c06201c0ce813b004e38043df8e0584ba11ec30b4e038d921b1c4cf86bd01de03b44c889790aca37f61a3869a9bf70bdc178880701da25e26f3c1ad0d9a) (ReplayFast.packedGroup 6 0x25ec320834705e20a4c3328a8d0ec203a4367885f0dea37a219ac29312f506e66eb83a3075a03dc11b8009045e1b1c02a80270d96276c36689d90b760ebc01f80410f9e0204409819f04ba11ec059851505ee1b8436886eb027605fe067816c807303dc6eb86c70d96276c36489dd0d9a27642dd83af075a0ea41d189170bba2cec2e485cb135e23640f28027007e00e43e782eb10be05bc36686c713b21f3c23d8dd70d92277448b85dd143e0d2c12b80f70d7a0154041879b0166013402786df093a1b3c3b7869481ef06e400980f7038205fc69d81b904361b2c36389db0d9a276407b88d90b961b241d1839d066a241e1998686866b2c3c58486c707460e745a08335063626820bfc1b90436080436586c713b61b344ec80f711b2172c6eb86c913ba05fc5848b3b0d222d0436486c70d0e1c1618681ec82ff1b2c36389db0d9a276407b88d902f7172c59f40f7837201540d486c70d96276c36489dd0d9a276435e80f7135e11dc2e4817b122e06d44bd8627109a2cfa0bdc2570bba0d2c10986171b1e1c1207bc1b900aa06a436386c913ba1b344ec80f7004e00fc3e7819f04ba11ec05986df0d9e1c140bd897b036a245c2ee834b042505ee36380f70082204c01f87cf0d96276c36489dd0c4e05fa07bc1b900261b1c36589db0d9227742dd83af074605ec313862512f627540da88a901ee05b2457c0cb000d22a62e183af075a02f4044417b8d8e170c1d783ad02f602f43e7484f833636a20bdc1b90026375c36386c913ba1b344ec85bb075e0e8c04e817b036a245c04485dd168a0afc0b6417b8d9a1b1c4ec847b04ba067c0dc805503521b2c4ed86c913ba1af42e083af075225ec1a382f102fe204c0a680cf053e1c3438786cf0da21b7c38e86f7015e0e4c0bd8de910bd05ee36586c90d8e0ebc0778dd10c82227c0bd8ac282ff1b1c2dd83af074605fc06780d102da217a0bfc6cb0d8e276c28a82f10d9227741a386cd13b211ec12e819f037201540d486bd0b6a0ebc1ce829f0e1a1b3c36f86e90e3a02bc09b8393020e05fc0cb889e837306a436586c713b61b244ee86cd13b216ec1d783ad07520e8c42785c90b9626bc46c88950f9e06e40cf88a9036a25ec1a388af02e2217c0f182f1004e0104409851501a204ec14f8db50dd122be36586c713b60bc436489dd068e1b344ec85cb11b217244d780cf053e1c3436786e9131e009c02088130a2a04ea454c1b90d8e1b2c4ed86cd13b2213c2e489af0b96236444a87cf1bae1b244ee85bb075e0e8c48b85dd14b22d1402b885f02e2229e15f8017038906e636386cb13b61b344ec884f0b9226bc2e588d9112a1f3c6eb86c913ba16ec1d783a30c4e18944bd89d5036a06e448b82eb10be03dc0b848958b860ebc1d6803f017d213e1d18dd7075a1b1c36689d90d92277459d85dd122e08cc36589db109e2cfc313869116821b243638687061a0cc413d8b0e909f1b1c36489dd0d9634ec587863b0c720a3c253884f166a13346fb484f8d921b1c13d8497061a19cc3438b409057142c332479b8d961b1c4ed86c913ba0ea41d186230c4e18944bd89d50596033c07b80f510be204c0cd856d069a059428a82f702761d6637a87710dd11d5e3698758893b19b436386c913ba16ec2da83a3073a0ce42ab89a10ce6275a117c3ad074608dc026822e85d7057410085dd00ae022452c41ad820e01f4084849d019e0bac36686cb0d921b1c35e85bb075e0e8c0d68623109e22c445688af0b923524332882b0ec605c436887570c2e095c12e888100ea1e6a427c1070b6a0ebc1ce81968ecf19941f487670e5b1d6c396484d8d961b2431d41ad820e01f4084849d021a033c2da83af073a06b40cb86cd0d961b2436388b1115a22bc45385c90c4a2cfa3dfc0d501a62132394c7570da21cac1f347218026001a24ec6cd0d8e16d41d7839d08ee065c45641ad8b8216ec27484e30d9a1b1c2e185b5075e0eb41ce81ad032e22a4456849d04ae0974440879b017a02ec03483e38012001a0d6c3b30b6a0ebc1ce81970d9a1b2c36386bd115a22bc2e483e90c2e1cac3b2875683070eb41d481dd03c605f6006800680fb1b3436586c90d8e1af42e085bb133e266c4ce8729131611dc28985c9112a26440be8807033a0bdc03e890704ae177430b87570da21bac395818302760f8c1f4418383060154363817d100e1ca44c585c3075e0eb4013802d017e1efa0c1c6c70d9a266c394898b08ee1b2c4ce85c90d92267c03e89070bba1af412b86170eb21b4c3a687210eae1b4437587550d9e1c144c881ad168a189c4bc834b02fa201c17b819d112a144c1d483a3042606a416580cf01ee04dc0c1884e80fb1b1c366899b0d962674394898b0b9206b4364899f00fa265a463c04d000d0f8e1d980cf09d101f636386cb133a05f440382f7033a1ca44c585130d9a266c23b8db9118e01f403c884f0f7e09741f186e10dc61b4436986eb0e421d340c18138918f36e436386cb133a1b244cf898d0c4e25e40be880705ee1b344cd8729131617242898477035a170c2dd83ad0746115c11b83b3035206d41f488c70e62096c0ea87038dae1c0a4c6c6c70d9626740be880705ee2644366899b0e52262c2e4851308ee06b4364899f0d7a170c2dd8b450cca176c3b3898d0da61cb46dc83e91b4e0ecc22b4db98d8e))) (q (q (ReplayFast.packedGroup 6 0x3b407089d9020e1b3436386c914321b2c50b86bd0b8616ec1d780070e26013402780ef019e374443a88ad033615b41a6899d0dee1be436886d50e7a1ddc08a82d715f61a6c03e80f70bb2047c2268a090766137428584c113fd045636486c70d9a28643658a170c4a189c4ff80f51301038608386cd0d8e1b2450c86cb142e1af408a80e10232045c06388ad10ea282403e850b0c8e0bb41b68ac5162e053c6b286610ed60b6436b87148e272764076810700aa1b3436386cb0d920ebc1d1839d000e013402780ef1ba221d445689db15f60b5c03e811f1412163c389814f135234bc199476d84822bda389c6c90d8e1b3450c834d0ada066c35e83a3073a058c37986f90db61b5437d877703161a5c1b3866d067226a216bc6c90d8e1b3450c834d0ada066c35e85bb0b6a0db416b81630de61be436d86d50df61ddc0c586970b1219b42ab8a1085af0db436386cb0d9a285c17686c914320d342b686bd0b7616d41d1839d02a2053c50889a90aae0ccc33682750d2e0b5c3b6877d0e25276e36386cd075e374445686c914321b2c50b85c10b760ea41d186230c4a189c4ff898109c60b1427f813104fe26a40a78aaa93b317041d783a9002200240a640ed875a0ea41d1839d01da36aa070c5bb075e0e8c070816c81df1b2436386cd14321b2c50b85bb075e0e8c037806d02da00e42fb80f7125603bc2f089ff0c4a2d12076c00900aa03b400383af075217040a480cf0d921b1c3668a190d96285c35e85bb0b6a0e7406280e501c603840c989ff1302190443a88ad0aca18941a38a21133a2b0c37c81510daa28443bb81858aaa19b434b40ed875e0ea42e08149019e1b2436386cd14321b2c50b85b5073a065c456818510ea03bc076806f00da27fc01c85f7125618942f08b44830b066402680550d921b1c3668a190d96285c35e83ad073a15b41a6899d0dea1b3c38e89db1256061447b82f504a60e4c1b889d8830b1b1c36586cd142e010401d89cb0fba09540c249db8d921b1c3668a190ada066402a899d0dea1b3c36f804d004e0eb41ce806900e21f7401c8475016609444ecc24312dd061636686c70d9228642b684790d7a144c0cd87490b5a163c504871d0dbe0d342e083a9016602bc013802d030a20941c9814b05da047c03e49d78d9a1b1c2e185bb075e0eb41d1844f0812101c50880bb02de37444f887dd10ea22b4048815114d127562ec8456935f1d44377489f8b9a227a4d0c36d072526761a681649337031425049978c4e37f24bcc6d5033a1bbc09d48d78d9a1b1c46b85c912f1235e36686c711ae272a4c8c3ad0752370248bc5cb122d26364c68746931f1b4c371498d8efa1bea4c5c019079525ee09d875902c91f3e36686c90d8e22c42ed88ac81ef03dc6ef422f863a09f20dcca9f16220ea41ce82e1168e0b5403e40f7893a25ec03e84d100721b3436485c10b6a06e407b85030f9d06e636586c91bdd03de07b81b90182002c01c86cd0d9217bc578822f01d125ee1d4839d05bd1f3e57f87cf0bde2bc2409c13d018204b23e7c6cd0d961b1c40940e98d9a1b2436380e90f9e286246cc0510465127636586c9056218ea1c5c0bf0fb906e631180cf00721b2c36486c70d7a170c2e083ad07520e8c1ce83f91bae06e46d580ed0182263c46c898b057e03c407a897b0bb6286c4e78879093a28042e4819b00aa0ed41c5498b8d961b24363864101e6070c4bd85db0bbe08bc497497b8d9a1b243638a19045e03a246cc5c30b820fe436686cb0d8e236459d8a17139625e62e788f683730eb41d481e30b8617041fc86cb0d921b1c19a88d90bb6286c4e7882711f617240dc48d98b8617041fc86cb0d8e2cec58e8a3107c2273446bc5cb11ad03b636586c901de03b4320489f805e28ba42fc6c90d8e1b2c50d86cd1432170c2e083f9139e17240168a2e9027204c2ed8a170c8e2822409c6cb0d921b1c50d864714191f3e2ef892e893b1b2436386cd1432170c1d783ad074602fc11b87e1125e016c2ef8a5881d31b3436380e8866b1b3436586c7142e209447b89cb0b9e06e60188a2e81d3176c2f0892a81cf1b2c36480e901ce190207bc4dd1bbd01d6160863a80e7189c6aa403981ee375c36586c713b61b344ec83ad074600e411b81b911b2172c03a8ddd001201cc4d78a2f005e1f3a03ac07501ee375c01c822f845e001a03ac6cb0d8e276c36689d9037223642e58a1d04b60bd46eb83a3075a03dc01c823700aa1b244ee85b5075e0e74001849d066a033c0608abd153a064c44f81771b2e217c03a80e10f9e010c4098917805628ba19ac6cb0d8e276c36689d9037223642e58b0f01ee2b3c1d483a3151a0b0419a449d8d961b1c4ed86cd13b206e446c85cb0b6a0ebc1ce80c7122e2af20dcc0f71bae00e411783a3075a08dc36386cb13b61b344ec85b5075e0ea41ce81e50012001c0dc89af0b922af424e8b0f018e245e54e8193113e1e6e0ba8a76893b1b2c36389db0d9a276401c80f7075a0ea40f281b9135e172450e84770a26375c1d18237001208bc00380550d92277435e85b5075e0e7413a849d0582033c07580e70182275442f8a9d0326159c1a68dbd113e060453b449d81ee375c1d183ad007208dc02a83a903ca009c3cd86cb0d8e276c36689d9037226bc2e48b3f143a2b3c2898009045e001c36489dd0d7a) (ReplayFast.packedGroup 6 0x1bd43648a19069a15b40cd86cb142e1af42dd86250a1e1a6c2ec80a1133a130402c83b308ae00e2050c6cd0d8e17041d783a9019e034c05040a38d8e1b342e183ad075e01a405f87dd0d9228641a6856d033617041d481651446033c01680a1829a209201ac6c90d8e1b3450c834d033601a43658a170b8617041d783ad0dd202844c08035104a145417b8139026e009c06980bf13fe1f74015802d11ee272c05181a9036a24ac02b83f904aa0ecc1de803908ea1cd2051c3ad0752079201ac6c70d9a02844c086cb0d9217041d783a9006a052408a80f50c722a8201ac76100d21b1c36586cd142e1af42e183af075a0294504850b006a1f7405f8a1d027a00ec47b82f514ae2a34331815f031100d636386cb0d9a285c0528a090a161d2437e86c9143215b40cd80690d7a00d41c382f505da23dc03e811d023604f4456858f0b5a063405380a3144500d63b086c70d9a02844c086cb142e0294504850b006a1c743648a19069a066c35e83a3073a0e4c08b80e3022a03c4330864700fa046c456800706e20d9c4b789a904fe07dc19941178e3a066c36486c70d9a28641a686bd0ec21b2c50b850b006a0e4c3a485c1075e0ea41d1814d023a045c006884f0596188c3324117875e0ea42e0814d013a1b1c36586cd142e142c35e83a3008e061c0038d8d022e0b143118660830f1b1c36586cd142e142c3648a190ada066c03486bd030e22b42c785ad08ea00e41f789d6830f1b3436385b5075e046c03e83631ba626a208ec3af075217040a686c70d961b3450b850b0e921b2450c856d03361af402089cb08f216b42c78dd1115900d603486cd0d8e17041d783a90746096412a825111ee24ac4b781b51b5a07cc08e814d058200d46c6411d827a2642052c6c70d9a02844c0871d0d9228641a6819b00d21b2c50b86bd0b860ebc1d6811d0232047c456807d05da0db41c980a5027a02fc3ee825904aa23dc4c8892a814b1b1c36680a1130201a42e185c1075e0eb41d4814d109a01a436686c704b2095412888f7125625bc01a8dad03e6001a050c71d0dfa1ba436486c70d9a28641a6819b00d21b2c50b86bd0b860ebc1d6862705e2276441281870b4e142c2878513141227fc4e583890f7e047408f88ad00fa0db41c980bb0fba028405247bf80d217041d783a902922a8407980f709ba276a1c4c5c1075e0ea408c80e50291028636686c70b820ea41c48259014223dc0c68041115a04740a540a58d8e1b343658a17030e144c4e5850b1412169c37489d9104a0bc438e86fd0d9228641a6819b00d21af451d811d023e22b403e836d0726063412c80a511ee010451141878d8e1b343658a170dd2276441282f10d92286431387610dbe066c35e85c1075e0ea433086650f7e033c06b814d029227fc013884f022e001c0c38a1d0fba288450f80b2944301a436686c708ea11e401c89cb077a275a50fc6cd0d8e0eb41ce825504a224ac4b781f30485287601d803d11ad061e1d783a90d8e1b343658a170dd2276441285c10f7e033c0a482f10d92286431386bd0ec2198438e86fd069a066c03485c3075a057c0c48a09023a047c456807d06da061c1c980a1109906263a486fd0d921b1c3668a190ada066c03486cb142e1af42e183af075a191c03e811b115a163c2d681890146213605d87dc822f1b1c36586cd022e285a3dfc6c70d961b3450b82f10d92286431386bd0ec2199437489d9104a0a3c3a487bf109a2a4208bc119022e2824323807c909f00dc01a88d68f7f213c36486c70d9a28643658a170c4e0a3c03483ad07520e8c1ce87bf1b562a84005864101ee137407289db93ae001a3dfc6c70d961b3450b82f10d922864313828f069a15b40cd815d00d21af42e185bb0b6a0ebc1d683a9027a030405f87dd00b200e44ed89cb11ae11e40f285ad0352005c6a98007053e275c38784cf0da21bdc3b981610d2e14dc3df49db8b8617041fc8019077a040a427c6c70d961b3450b82f10d922864313834d0ada01a41d683a9147228ec427813d0352288c0f281cd11ed2766178819b0a2a034409b49a1833a15b4068899c92f705446f5471f95262a42380c6ed0eb61c0236bc19d12f5076e36586c91a95048e3b286ea80e71b2436386cd14321b2c50b85c10b760ea41d1807282431c7c1c940ed875e3742034c6cd0d8e1b2c50b81db0dae01a400380ed115a0484091807d1412191c57f476b863a26a2076c6c90d8e1b3450c83a30dae076c03480070b760ebc060816d10ea0d3407688250ed6188c06381070d96285c17b8515033a1af41d683a9073a276436786e90e3a1d8409c8665004e078c16f88f700fa073c4d049d98d921b1c3668a1907461b5c0ed8069000e16ec1d780c102da21d41a6856d01da20943b586230192067402a86bd0b6a1bd43b781630d2e05443dfc66d0aaa2842034c6cd0d921b1c1d783ad073a013453a82431ba225bc456808f0fba01ac03480390bee03a4578476b8d921b1c3668a190d96285c2e085bb075e0ea41d180c1018e032416284e302da26044ff87bf0c4e2a4236bc6d714e91c561d483a30586030c16541db81da0eb41d480130012076c6ee833480e713a416589ff00e62602389c67314211b5e54d86c70d9a16d41d7839d032e22b40ba8aaa85b3032c16242d7833a04ec05980ef8dd61d9437040ed80aa)) (q (ReplayFast.packedGroup 6 0x334067807513fe0394412810b0a06282203ac6c90d8e1b3450c834d0ada066c03486cb142e1af42e183af075a189428786970ede1dcc3bb86cf0da21b5437487490e7a1be42d684c1133a109c01c840513e211bc23587dd139602fc44a803d004e23dc41282f5027501ce36386cd073a16d401a8107075e064c456814f135205e40bb86c90d9617041d480a900ea27fc052814901422094007810900e601f4320827f05c1029636386cb0d9a285c2878035020e1b2450c834d0ada066c03486bd0b860ebc1d683a907460e74067800b017e36ac05287dd104a1b3c17b86e90e3a1d2409d8393015a16b203ac6c70d9a0e742da8107075e064c45686cb0d9217042dd807501e603e400c88250216282424d863b09bd01d636386cd073a16d408383af032622b436586c90b8216ec1d483a3029220940858a0909361554271833100e902a601a81070d9a1b1c2e085bb075e0ea400b800d00360524412810b141202844ff849b09c1028636386cb0d9a285c1d783a9006a041c2e08149104a0bdc2e183ad00d202fc3ee86c914320d340cd86bd014a02843678a39144a1c740548392814f1b343638019001e0efc1e189cb13fe028405340a3820e1b3436385c1075e0ea414180c300fa052405140e1869a15b435e85bb0b6a188c0ed81848147042441240358d921b1c3668a19069a15b403486cb142e1af41d683a9074600d4367876f022e028c2ec89970d361a644c086230c4a1c5416589ff01f20384495822d000e19b436486c70d9a28642dd85b500a207d408e40e18d921b1c3668a190ada066c01a86cf0dea0ea408b86bd0d96285c3b780a30bb2265c4c083a3069a1a6c31182cb019e267403485c3075e0eb402b884c8147094408b80350d9e1bd403486cd0d8e170c2dd83ad07520e8c1ce823708ae114c495825505e228fc1038a4b00a203846c380a5014627fc1de89ca81c3066c36486c70d9a28641a6856d006a1b3c37a8165019e01a451d811707520e8c07080c7104a0b044d0898085e3095436386cd00d20e8c1d68117046e24ac1078acc84ab1b1c366806907460eb408b8237125616ec2e1825108a600d4367876f0d9228641a6856d0d96285c35e83af132e296434d8ad11302015c31180510e2a1f746c380be84a3045c03486cd0d8e0eb41d180391bae08dc49580e900ba296208bc6c90d9a094408b85ee823b26a42ab8712822f1b3436386c914321b2c50b834d006a1b3c3b7856d0d7a09442ec869b0c4a27fc31189971302047408b800d00d217042dd83bd13ae35a42744251823a045c00680350d9e1cec36486c70d9a28642b680690d96285c2e185bb075a0e8c128845708a60ecc1de89ff0c4a143c26080d3104a09540208d8711b2070212cc051000d094601a86cf022e04741288039001a01a436686c70d9228643658a170b8216ec1d683a907460964311862713020bc406784e3058a032c14e8a590d2203a40038a5f046607d4343429d80d21b3436385c3075e0eb414e42f18d8e1b343648a19006a1b3c01c86f50ada066c03485c3075e0eb414e899c84b300d436780390ede1bd436486c70d9a28641a6856d00d21af42e183af075a1a5c12c829d80b2213212cc66d0d921b1c3668a19069a15b40cd806907460e740b18a5d1a760cdc3b58a4c84a300e4006876f0d921b1c3668a19069a15b403486cb142e1af41d683a313fe1894287869b01d208cc12c83cb04a1096639d86f50ada066c4ce842b0981094603486cd0d8e0eb41d483a3073a034c4128255007a001c3ee805100b2294c20e8a4e8313114c0748038823b045c00681a9006a1b3c3b7870d0d921b1c3668a19069a15b43658a170d7a047412881891302189c17880d10d2e0a744128255000e09d433686c90d8e1b3450c85bb0b6a0e8c1ce8337135219cc18e831b14222ab4028855684ab0ebc1d480cf0b8203840a44251822e003403485c3075e0eb405d804683131b1c36681b512561b1c36680690b860ebc1d680bb0fba015c524411d822e06a401a86cf0e1a1bd436486c70d9a28641a6856d033601a43658a170b860ebc1d6899d030e260442686cd0d8e027402b811d1255061e31382f1053d047600681b5008d045e01a86cf0dea1b2436386cd143215b40cd80690d96285c2e183af075a02fc3ee80a513fe045c3118627130204744ce8057125606d40c389cb066a03d4053418780d21b1c36685c3075a0ebc05f87dd0d9228642b6819b006a1b3c37a81170c461b2c50b8627130204744ce8059007202944ff85c11b41047636686c7014a27fc2e183ad075e01a405f87dd0e661bd43648a190ada17042dd83a9019e04740a684e9104a0ecc1de803900b211d40c38430822f1b3436380350d9e02944ff85c3075a0ebc03480bf0fba1dbc37a86c914320d342b686bd0b820ea434b869b0bb2045c067814d104a03444c0811d07f20ef401c8059030f03a451181b5005623da08ec6c70d9a0ebc1d485c1019e053441280d11302170c1d68069017e1f744e58335014606d402b892a822f19b436386cd0b860eb41d78069017e1f743648a19069a15b40cd85bb0b6a26740b080590072115c1de89cb014e13742678555167214f450840a78d8e1b342e183ad075e01a405f87dd0b820ea40a68a25005a2092052c6c70d9a170c1d683af00d202fc3ee876f0e76) (ReplayFast.packedGroup 6 0x37cc5248d6b1b3e057c09a411d95ee2bac3058af0822b295c55e815f151903e60648d30815b02b407c831d063e2c1a07ccb0d06322c62074c155158d038636380f9015b2ab4563831b155d01d636486c7125e2204493897b121d01ce2dd83a3075e05bc36686c90b860eb41ce80bb00e601d402880a50812101c12380e10be202b2070c5bb07460ebc0b780350d921b1c07088790bba2102070c3af1ba2170c1d680bb006a1b2436380e10bba1f844ba89f500ae024c51b40e1806a1b1c48d89051102249c2fe8151158102b61d6839d048e170c1d780bb0d8e2c2c52c8a79168609043de884b00ae2412052c6cd0d9200e42fb80e9014901d62e183ad075e02ec2dd83a302de1b1c6f28453007203dc07480ad14b201d43c840ad957e29640af8a8e81471b2436388790d7a16ec2da869b0d2a1584336855710e101ce1d78dd10b860eb405d85bb074605bc00080350d961b2436385b50752038402881f5015a028c22781db03ba154c344811700e6047408a813590ee172c41c411d806a1b2c36387df0b961ea208bc3ef008d04562dd85b50aa60ebc6e886c700e6045407c8a3d14d2027c5134115806a1b2c36389ab0b96233207cc153029e22aa056c5c30b760874229803915e216ec1d183af02de00d436486c70bb602b43e78879029e26b2051c3ad0746028a070c5bb07460ebc0b7839d075a08b469d833300a61b3436482330bde10243638689048e02ac56c8af7048229d2055c6c70156212a05fc31f03d902ae36486c712ea25a46f689448153054c56340a58d8e0eb41d18a59046601d43c8805d0f5d01d602c805b108101ce2da85bb0aa2170c1d683af01761b1c52b8b25145e29dc59a8b41013e14e43ec406987de011201ac0690d8e1b3401a8de110e900d603486c90d8e1b3450c86cb142e170c1d783ad07520e8c1ce8035020e01d405f8dab0fba2094039803900b2288c09a802b147223dc07b8a5d0c4e260405280a78bee03a452c40a5875a0e8c0da80a39bae08da039c6c70d961b3450b83ad073a0e8c1d48035020e01d46d5882505ee14542e183af00d202fc3ee80730d9228641a6856d0152029c312862713fe26040518dc913960cd40168a23014a015c06789951255029e05485c300d201cc2dd844f014e1b1c36683ad073a0e8c1d48035020e01d46d58825075e02fc3ee815d1466297409a802d0056015c54889cb11ee24ac6e48991020902a62e1806900e616ec22784530bb21b1c36586cd142e0eb41ce83a3075200d408380751b56209417b8515075e02fc3ee86c914320d342b6819b0d7a17042da862303b61a6c3b786cf0e921d843308503141213c42798a55145a02ac2d6407580e600d408386c90d8e1b3450c834d0ada01a43658a170b8616ec1d4839d004e01d44ff80a30152209428a82f7014a038401c8dc908a6272c2ec82e50359038603480e1053a10546eb8a5881c31b1c366802700ea27fc051807300d202b655b8423147902960cd80a48153028c0398035020e1b2436386cd14320d342b6819b00d21b2c50b86bd0b8617042dd83af075a0ea41d18149022a03d4067898102c21bdc37c86d10daa1c3c3bb81870d3606a42ec82370311028e0398035020e01a436686c70b8617042dd85b5075e0ea41ce8193115a05445088553014620940a481151a86133c52e8b1f1656113c20f803880eb01cc01a81070d921b1c3668a19069a15b43658a170d7a17042dd85b5075e0ea41ce86250a1e02a40c988ad02a228442ab85530cda124434b87730da21cf425f80cf01a601d2054c6c70d961b3450b850f0d9228643128073006a041c1a6856d033601a435e85c30b8216ec1d783a9015220940a480cf02c21bdc37c86d10daa1cf43bb84c10d360ecc227803901ee10ac52e40a98a1e066c17b80d3014b04ec3ac81608143002c003407582922092039c3fb006a041c03486cd0d921b1c2da83af073a064c4568073142205442c48a3d00ea2094084807d014203444c080a50d0a2b1a052c6c90d8e1b3450c83a3073a19b433989a904fe0cda050c6c70d961b3450b82f70a2a1b2450c834d0ada066c03486bd0b860ebc1d681610dea1b3c3748749027616b401380ab071501d636386cd073a16d401a8107075e064c456858902a21b2450c834d0ada066c2e083a907460524067811502c22b0c37986db0e86150433686731352127419b4073806a041c36486c70d9a28641a6856d033601a435e85c30b8216ec1d783a900e601d44128149019e04540b08ac30df203dc36a87770d3603844ea4075806a1b1c366839d0b6a041c1d78193115a042c3658a170a2a01cc29486c914320d342b6819b014627fc31280d302c21bdc36884990e7a12fa039c6c70d9a0e742da8035020e0ebc0c988ad074605e40a789a9014202a44ff80a5104a034c03a866d067201440398006814b1b3436380a913fe0e742da8035020e0ebc0c988ad029e26a40bc85c107520e8c0a581490016033c052807500a219b419c40a98d8e1b3401a8107075e17041d480a3104a052436386cd073a16d401a8107075e064c45680a3104a05d408a80f3014a102407b8a7c814b028400340a38d8e1b341ce85b5006a041c1d78193115a17040858a090936140a050c6c70d9a0e742da8035020e0ebc0c988ad029e26a40bc85c10746028c19b866d0a9e)))) (q (q (q (ReplayFast.packedGroup 6 0xf447d88270b960bd404e819d0a2a1c0409d407780762bec36386c900f21b2c50d803515d6172c47d8041104e1f840cf83ef00ee05940138071019e1af41d6839d0cba196c09d82d70dde1bac3a887650eba1b84058809f0c2609244ba824115e2358456c409f80aa1b2436385c30b7617646f0845710f201644ee409d85ea075203cc6c90d8e1b2c50d8035139e01d62e48aea80e300ec36486c70d96286c01a83af0b8617042dd83ad07520e8c03887e1017a02ec0068075139e172459f809d07920f1c271806b00f2001c16c81c480eb00ec36486c70d96286c01a83ef007e02740bd88fa80e300ec36486c70d96286c01a83af0b8216ec1d1807500e205c443c809f07de13a404e8a01167e2a4452e80d70b96015c4c288fb036a24ba04fc6c90d8e0e8c2dd83af00ea01c40b88879006a1b2c50d89cf0b920452038c027006a11ec12e819f0d921b1c3658a1b00aa02cc37386e30e4a1d6c3a987310dda01c44e785c90a260f9a038c02700761b2436386cb143600d435e83af0b8216ec2da839d07de13a4500850f0e3e027453e8b3f163e172c25d88fb0b5a0104413807105ee039c09c409d8d921b1c3658a1b00761c7c08d8b1b0caa2c8203ac09f002601d401d86c90d8e1b2c38f8a1a80eb1b2436380550146273c1d783a90b820534413809d00761b2c50d80350b7605fc43c80d3140213a40c0807481471b1c36483af075217040a6882700761b2c50d8035005a0614519811b1449027e36386c9075e0ea42e0814d104e06a401d80350b760e8c0b8809f10f2034c0688a01130a13a40c3805700b224bc4ee81b5077a028c47d418787661b2436386cb143600d41d4839d1446061401589cf11f60ef452080a6813f28e4512809f14c1061628a847b04ba067c2e4802d01660fa437387250e6105fe1d785bb074605fa0c0c0cf00761b2436383a9074621e406980d1140226141de82cb036a022208fcde1020901de013803b0d921b1c3658a1b006a0ebc2e185c10b760eb42d585a908f611cc3f089dd017600fc01e807900ee015447d8827125e21e417a83490dae034c08f4165806a1b24363825b04ba23ec01f87e0823700ec36486c70b8216ec1d984bd0235047e067811b89d2280207bc7510dc9039e0cb8181116101c636386c9104e0ebc2e085bb074605b443c80d31402138406484ff01da04aa01dc071075e16ec1d1816d007501d648b88fa80771b1c3648071075e170c2e083ad075200ec03a814d104e217c0c240758d8e1b2443c819b0d96286c01a83a9073a009c03a82f70a2a039c2e485cb139e23ec01f80730fc2015412e847b01661b8c3ad86ed0272041c07688b102120b944cf40e78d921b1c3658a1b00ea145417b802710f2066c31186bd0cca1da43a886ef02721b2436380ed11621e6c55e4075804e00ec36486c710f2066c03886230d96286c01a86bd075e17041d488270292039c01e804100e61f8447d805504ba11ec2e582f5016601d437284ff0ea228343b4882a81cf01c436386c901ce1b2c50d8035139e172431c84a701ba2a3203ac6c90d8e17042dd84e100ea280201dc6c70d9221e40cd80710c461b2c50d80350d7a0ebc2e083a90766076c0b289cf08ee17242898a8d166a061c01380f707d20e1c1c682ed05ea0bdc393872f0e56267c47d88270efa1d443b2803b02921bec3b486e10fc2041c08f811b0cbe02cc50688b102be13bc0c54187806a1b2436386cb143617241d785c30b820eb41d4814d145e209c0168185817a1f820b2c1db07661b1c36480e7130a21e40cd80710c461b2c50d80350d7a0ebc2e085bb0b6a0ea41f7814d104e01cc17b851500aa00540b289dd115211cc2b5899111f6172c59a86650ec21d8c3b887650e661d2c21685ad157a0fec29a85531429059636586c91be103de23b85c90a261d9a073c6cb0d920a3c31d4075951a2c6c2598b3480e301c403a40e189ba00641e4407180e2127407b86c90d96170c2dd8ddf09ba113c07386c90d8e0ebc2dd85b507460e740288409066606540b789ad0d12038443c40f181c603c4003407181ee1b2436383af0b6a0e740088071000e031406180c103260612073c63b1ad618e2051c89f139d01d607b80730022015436486c700ea0134027806f00d6028c4978d8b02ca039c5848207159d05960738de51675039e36486c70d96286c07b80350b8616ec1d683a90b96172447d89cf03ca0fbc6f2844c8147188c01a86cb0d8e1af41d683a901ce21dc420879104ae0d2c2ee819f08f6028c3b787750d9e1b4c36f87550e0e02cc7028213004e172c0d481e51071039e07b80cf0c4600d436586c70d7a170c2dd819b0ada0d340b281770dee17642ee86d1089a24b439e83b309ba36bc49040758c4601cc00880cf00aa1b2436386bd0b7616d41d783a3073a001c07380c5018603040c98de5030e24bc420834d033615b40b286f90daa1ddc34b866d066e155403a4187873a16d41d78193006a1b2436381b90bba061645886c90d8e1b2c50d85c10b6a0ea41ce850305c2283403e864702222a920bbc56d133a05dc34d40a78d9a1b24053803882f3003c1f783c682ef1ddc3a886f882c3170c2e0813587f20f5208ec3ef009101ce01a80730d9a1b242f8811c80e72bac01a86cb0d9218e431d8aab0b760e8c1d7816f00e61b1c1d683a9073a) (ReplayFast.packedGroup 6 0xb5e359867c853b14fc20142838b9e27b212bc6cd0d96271450785cf11dd07ce36686cb03e503a636686c701d2254a12ac20503d9094636586c7006a282c2e489c2848f1b343658a050c8a264a0fbc6cd03ed084e54d8aff05aa2b720fbc8e91af226f20c4c6cb0d8e00d446b81890b9a27320f8c6cd0d9607c20fac5cb0b9a253a0f9c96b1172173c4a641f192c622dc2e5896083cb1b3436586c7127625144a0893f126619142fc8b4a83b71b3436581db1332261c2e5898883b71b3436588c3118a172445f41d5801a34e20c6c8dd11be172446741898d961b1c46b88f882e31acc303407d8d961b1c03e41518d9a1b2c4ac89570b92251a074c9e50bf6278203ec17100fa1914321893480fb1b1c365817100fa191c4b240ab8b9223aa054c6490cf9029e00981c0814b0c7c0f74071802a0f1a01cc6cd0d921b1c1d785c30b7616d41d683a3073a000401c818914ea091c03886870d0a374c053804f0816102405d816f0bde08cc05281f10d9a1b2436380710d0a029c20485ef009e1a1c1868039031207540f640a7814e2b92047c2411bb101c653a80390312170c03886cd0d9217c4074808f009e0eb41ce840708160e8c19c83af0319023e2dd83a3075e013c0b783ad0b8602ec1ce83391ba2091c00086cd0d92076c204808f048202a405581e50f6a210c49d81f300ae297a047c5bb07460ebc0b78ac1011e075441d887f02a2242a0edc5bb07460ebc0b783ad0b8602ec1ce83391ba2091c36686c9014a076c0f8c24103ca07c44ab895b0f6a0bac42141f18bf21eec048888a83cb23fc2fc88fc83b716ec1d183af02de023c52d81d5121220ec02c87aa81d31b3436480710be20e8c01c839d06720eb453a8247014e062455b81f116522ccc0298b270482076c18f890300de24e2038c0390d9a1b241d683a301d207c4027840700e103a60fa83a300720e7419c83af1ba20eb412381890d9216ec0fb804f02de084c05581e5015200ec4ad895501d224ea0f2c6c9169a023c0f240a981561b3405485f912cd084e100803914ea0624120808f03d907de1d18039073a0ce41d68247014e0624594805300da076a0fac0390d9a1b242dd85b5075a0e8c2ab8409009e01c20c6c0bb0b7605bc052818d14920834578418d8d922c140c68aaa83e707a4338895a814f29d401c81f303121b2436380a70d0a14a4201845f15ed029e1d6839d048e0fec2dd85b507460ce42ab81f503ee24ec4d18241014d07de1fd85bb0b6a155c1d78dd108be029c44b809b127907d61fd85bb0b6a155c1d78dd10d921b1c047824108be00ec4ae895b12aa03a633880e8831b0c7c0c6866f121907ce1fd81f18b8616d423341db956e2ccc18f85bb0b6a155c0ed86b31661079649e866f1285076e3638035015617f44d341d594b608345a1418d921619c449240a98152053e2ff85fd006902a636680ab0bf224fc42486750151029e560853f1699023e560831f169900e62e185b500a2119c0288ae50d8e1b2401c868703ee1b34028804d03ea29d42e185bb0be2114c1d78dd1075a02ec047814f031a296452d80a71206117c2fd87d2831b01341d683af0b8602ec6e886c70d9200e434381f700a216ec36681f50be2114c53a808f029e108c578414f8f661f2c04d8794811f1b1c36480390d0e07dc3668051009a07d453a85c30b7617c422983af1ba2023c52c8a5b029e117c0c68902811f1b1c36480390d0e07dc3668051009a07d453a85c30b7617c422983af1ba20e8c0b78af708be00ec047895100b2210a0c6c08f0075053e22f818c8073014457280510b7616d42ab83af1ba201341d685c301760e7401c814f08be2b045a6853f049207543cc809b0f71075604880931111053e36383ad073a29ec5348a810a7e092453f86b3006a17f44b4403980a216d42e184670b76155c1d78dd1074601340b783ad01761b2436380391582296c53d8b4d0a7e27a443089eb0fa222843388057011e268c48c81f112a900e602885bb0b6a155c1d78dd1074601340b783ad0b8602ec01c8a81158e076c0f981f5007607543e0814f0f19076e52f86cd0d92170c2dd85f108a62d24211818c83ab00ec047884302a2255201dc6cd0d8e229445185fb110900e60268051000a1b2c36383a90746075429f8539157600e425184cf03b62b0c0f2803b13e61a443138abf12fa358416541e58d9219d43378d89134a07dc4ad40398a7e28f436485c30b76113c558841f007219bc4e941d58d9a1b2436389e713d227ac2fd867112aa07dc4d141b988be0ffa0d6c53f0801065e1e783c6831b00e436686c913a217e448985dd13a5062e4a389b50bf626ca0c4c3ad07520e8c1ce8ad4830f1b344b586c912e20eb41d185d90bba08dc48041858336034c179813a83031b1412d85cd0c2d05fe13480ba82f7166435d4171926e34fc4b14145828a04020b2c4850ae2171a08dc48d0175045631b85790d5504160d1817081ff032c25240e7869a1a62068c105000603fa051c5190b3a11fc2e3409f874a0e5c124409d833211a404d80798b5a26340c64077818a134425140718bde08ca01ec011118d00ee36486c70d96286c01a8aeb0b9623ec01d83ad0752077201dca75003e00f401d8a330d921b1c3658a1b145e195451a403d80e2033c0d486c90d8e1b2c50d8035004e01e40b28077007e)) (q (ReplayFast.packedGroup 6 0x1cf2170c7710e890b663b8873285071dc438c40258efa009212bc77d0e8509463a685ac84971d2c2d642478e9216b2122c7470b59009636c802484871b7401240b1833e02c20c0c477030105ee363817a822b1b2408a423b8d9636c20bfc1a702fd046e0d3811a8427006c1e441f78342374a0fac6c91b3902e60d380b8817b069c05e416d834605b205dc1a7017505ae0d1816a82d3068c0b4416f834605ba0c9c1a1032507ce366861e83e31b3430e41e58d9a186a0edc6c50c2905360d2814c829306940a441d58d921aba0dbc6c70d7506d6365866a832b1b2c33441918d96199a0c6c1a10321062e0d0819483131b1c35c41878d921ab20c1c6c90d5505d636486a8806f013401b41618aea373a0a8c35d1b75053e0288412823f1a3c345407d840e09e41488295052609e4147827d062a0c3c685807d092a193c25386530c7901f657a8af309de13b403e852b17be08ec1c9811f0e4617a439287790d2d01f624b840100fa158c11d811f882a106420e811f024b0e4c2d68dbf0e45047e56f8af91506046626e898a81db194424c86b10a521a32074c20703d502b638d839281570e4c392872281531ac4346407d88021264201807d08d213bc23087370e7101f62008499092e108420e84ed098101ce13e80a9093100e61228399049500de11081fc806b0eb41d483a3073a29d403e8249006a0b7c109803700e60bd419980ad126500de1d6803900fa00d4109839d049207fc186827d15b900d601b80350192060a03ec0350196060c01b40738d921b1c1d1839d120d00de5758aff075a0e7401b8a7504860ea403982df05ea07cc1e8807c80e70eb41ce803714ea090c01a80390d9a1b2c36485c30b8216ec1d180cb01560bd40f9811f07a2001c08c84a11bba0f041fc800b001a13a411680730be203b43218187168502ae1d6839d006e29d412183cf05ea07ca020c43d081d00de1d6839d049200da01dc6550c9d00de57f803b006e07c403e403787520e7417282df006a13fc01c81ff03f60ebc0658dd1006e00d406580390d961b242e185c10b7616d41d4839d08ce0f4c250807d000e0b9413f804100ea18ec274403b806a29d41d783a9073a03a416f8af715d6053c055815107a23744555803b02ea2a6c064813081572bdc01c83cf024a02aa074c1f715ee2bac58281db0d660f3c0c440378256001c1ea84a1006e0f040b04075800e03cc09540419aea361201aca75075a0e74124807509d6010417a81e5006a0ea41ce82df03aa0b9201aca75073a0eb4124807500820bd457b80e90d961b1c5758aff023e03b401a411f8d9a1b2c45a89590b96255a076c6cd0d96190c2fc896a806b00d44b985cb117903a653a804105ea0e741d68249079e062a020c07509d60e741d68249007217042dd83a903f603a40c681dd03c637cc10d81b5036e001c1ea80ed00820fbc26f811f03ea0b7c09780cc83eb06340fb81d505b1063601c839d075a09240ff818d05e1079603e8afe83b71b2c363814f15d62bfc58286b3006a27cc2e588e2831b2bdc07480390b7616d40fb855508262bac57f8ae915ca2c1429c86b305d503a601c839d075a09240ff81fb075e170c1d483cf01d207740f1821b036a06dc6a880bb008a063417840e980720e741d6824900ea03a4092c3a9073a2bac57f81890c921acc0ed8b051b320b7a074c39d00ea1b2c1d48b4b166e2cf40c486430c92076c16f81f7048e2d34560853d04ad01d653a839d075a092401c86c90d8e17042da83a9074603a417a825103ba078c006800701da01d41e98503024a07541998687015a079203aca7505ea0e741d6824903ea29d41ce83ad04920bd436589630d9a25841e780751295094653a80e905ea0e741d68249023207c61e8818b83e62baa08cc39d075a09240f88aea81d329d41ce83ad049200e41d785c30b8216d41d481fb03fe03a40c581dd03c6086c0da81b701763544076811908b20d8a0c5c0e908b200e453a839d075a09240c583d115ee053c22f81f3164a2cd41708412848f07dc176418b81d20e741d682490d9a1b1c57b814f12c217e44b240e980720e741d6824903f60ebc2e185c10b6a0ea40c581dd03c6003410d80070176091c074811987a2140c08c804481d303a457b4247875a0ebc2e18039073a09240fd83a903ba086c05d81e3001a001c6b083cf07a6011457b818d05be2bfc5788aeb04a2182c123418d8072030c6c6418b873a0eb412480ab031a0f4457b8aeb02a3062c36686cb02a206220c6c6cd0d96236c4f089e301d2359a055c3cf07a602ac5754151831a0a0c0a8436383ea024c04d879683e71b2c0f942838bf60a0a0c6c6cd0d9606320c1c039030507d636686cb0d8e0ebc2e183ad12a625844b28963110e17e40488b3d0f6e07c42e480bd007e252a0f9c1f303ea22ec2e488b285eb1db456c41d580720eb41d481dd03aa078a055c6cb01560bd219ac20703d90b662da85bb0aaa0b620fbc6c90d8e0cc434340ab8d9607dc6bc80aa85ef0a4c0d942f583ee26fc2e588d085e32b7418686cb0d9209f413d8213051e18ec57d82971a8e2a2456680c11aad0bb62dd85b50aa90bae36586c7006a284c2e588f285b316d42e085030d8e2c145558af715fe2a6c16c8ae885c314a424c418b8d9a1b1c0c542d98d6614f42788a0284af095c4e385cd11e1) (ReplayFast.packedGroup 6 0xf0c03e8013001a006c5a986ad175d01f61b2807d19fa176408f81ed040207141478313062e10042948cc901961af4332865d094a19bc196866a862f107433f85750bc219943658d2886270d9408f842c85a30a3c13d411f86ca01f467e85d9061a132c32e8b13162a31f418983170cfe11a41ff84010a52161429786d90d1a1a2c08f8d210d621a3c10085e3038a183c36684a3093e03242758c510ca2192c168844c8cff107436d465d81961994173828d0d9e0b3433486b10cfe197432846db882a345c2b583cb099a3482265c30d06ca01f467e85d904ea0c6436d84010a521a2c08f8201038a0704147830109961b3425180c904f20b5461646db883a320c20a856b0796133464746d98caa1a3434586b10d1e192c31684eb094e127a2c4c2010b1119be342866f09451b561fc81ec8d572e743568b508ccb032c35544cb86b6199426582c48da70d5c12f83b08da31a3c36546cf8d1a1a1c2b986648d9b18dc34546cb8caa18ba364c4b118351b1e211841d17391af615385128d77148c0a446b9851e070a355c2af0d551ade09e81008d6b006c35546af855a071203ec07d19e50db63bd836c8d5b0f8405646ab838a0a2c10087048d53084c253869b87fe125422c84eb07a91a6615782888d2f13c43134695894e14a424b4689883a2f5230bc20d00c517fe1ff85df0c0915762668610877f032c146436586ca17fc1df8617080214a42ae86891929185e1df85ff083a32521dfc3bf0bfe1a5430b83bf0d2a07ac10683650bfe17640f384150bbe181422f83fd007229ac5c28a6d00e20fb41f581e50b82259a34ac3bf0bfe09045e343658bfe0d9464c45ff877e17fc10381eb0bfa10741208bd48bff17fc1df469396be0c645b445ff840e17fc0f546898946129c1f4466f8af20752044c08900020212335c59f036d19a63458687070205ea333c68d0d0a0d540ea466586b60752173c0cb05150b8e173839705c5198e347862c8cc3100429484a30cbf129c1dd455d8192032c2ae8c5e8bbb0b5413e455d9862324c16a8d5e877f0efc64f44cb818a132c25143bf8cda081c1df841d080217a42f383b7077606cc0d7855d068e18ac2ee465d89d61292308c661094517062a2854b0b8d0efe1df83d10b82184466c465b8d1607541ca81b6877f081c2e0865b19b2105432f81790cca0f5432e83d71bb6198c25384cf077d199626686638942198600183ca8cbf11641e784030a52129400183c719b10efe1df8c208cbb2e0c2818d2c8cb70d9467946478c161752313c4b50929189616a84768c3f0094122461d8a76125a30bc46107fe117c5e7436586ca187464f8c95083a185a30ec365040e01f40f585fd040e10746c9861d0726319230ec41d15be14cc276861b8c2a335203ec5d900f911863058603080207bc2f186b10a520c342304613894e14ae00783ef0791143612081ea87cb11f41e343658c26327c30d83b31936327c2998acb1592182c2b4850d06ca1854101820b07fe100422d852b07c914ce299845d0805143632b85d10a1a125230dcacb15920ecc27684ef1936185c30ac60b06ca15a4101820b0c29185e1ff845f178d185621086148ad308fc35a860286cb182c0f681eb0bca179c1b2823d0ad20d0c30ac41907cb049412886590e5a17442e981d107c9184e10381eb0bb201f42ffc2410bfd17f61ff85fd0bcd184620a8423078e00545d345c1840e17022ffc20717b617fc3058179082a179a2ffcbdb0a062d522fdc41d07fd17de00f8b6a8bbb076c1b386ff0ea9176e09e800b0091172e29d8c648b930f5c25383c88b871ac434345c1823e16ee29484008b6b081c0d9411f83da17a4186811e8b5b006c2d5c53b0b53100424b85a7882a129c1e54575803608042ba8589838e07022bac4150bbe0f1c1eb85d48ad7006c20a83cb078e129c1eb83be8ac70a3c2a8c6550c61145634785e88a270c9c1454511883a143e29d84008a170a5c13c42b985720712082c58106c20412281c207098113ce147863c89bf107425983ba898307340d744bb83da06cc186839c893b0a4c13c4477852a09e203ec07d1a090f0618c842c80fb01f4637853b0802125c20a8423083a129c5d383c119b111d61a8823288e712c424a44698c22080c2f3409d86e20272230c68f0d11113632b8124885b09ec0f6828f07f308040e243c3841a108c1e181ed08021a3c18685290d150fa620e83ba8787083421185e88783004c1e543bf8caa18b42ed85d080fb01f464f43af803607121d1c415078d0cfe21183fe8643008c5ed40ad883a0eda03ecd0500fa19b410383a303d607b46c983af072631ac55381b306d60ba419f83210e2e02b40e481ae875f0c3416684f11992310c063828c8747081c03e81ed061a03b410381ed061a13c462183a319910eb629d840287530a3c0d943a3818e06cc1cec28f05150e4e29d849880fb01f4682438b85e21d5c128407d80fa081c0f68277036501f6103866d00fa07aa03ac0c100e905de0cd8176830b14440c241458016051208ec00f0239045e007811681cf1b040734389860236921c3c6c30cc9058e0cd816286db1afc35b40b3833e02ca057c19f015d04ee0ce813a826f067409b4139833a04e21b3c6c10d2d0d8e360869a862b1b0434942f58d821a62178c6c50c25090e3ad824285db1d943a042eb8eca))) (q (q (ReplayFast.packedGroup 6 0x31c14445598ab616bc2ac47cf84de1e523e5c01304520702217c56d06c50b6612382d9085d1f0610e81f88f7f013c20842f1840a06ca12ec25d05e10e2e12e847b07151ef635986508f77013c22184108f73105420847b7894e1ed6147863e8f6714e420047af887a005402084110b8e0f1a3d5c2f905c91ea612f82368c6b148c0a64195860a18d40ca44d989a6136419e479b887610423ccc41108fa104a3cbc69d0d151e5624081f2822b17cc08a85f48f23133c4c5478d82a609ea2d2c4a7020506262d281888efb12c42a8477b855e18fa09ac5b10b6604d23b8c2930edf06cc13d8201061a07f237ec375038a1bf40e1476d87da0f22375c47d0d9a129437584a28ed71b842cb84108ecf1a743458687070605ea3b2c30d04f51d8e10781ae8103069c0d1801301011d8615781c28eb7012c022800d03b91d6625984968eab1a442f44753840206ca3a8c3e107711d36009822903891c4e0ec833b04321c4c0fe474b8a7a126211ac043009212340bf423184620e8411a40ef85f2070a058c0ef0161063e17d826103c5049e0658127051a063c1bc818b09fa1d2a093c0cb06fe049c0c5874b8b3612923a4c53d092d01c621e8070844f089c111833a8e8f12040f24745870a16940c547438ae6061a39ec1870c7d1bd610d873c8c43120437a81fb042a08743104741843a17ca39ec1fb03fa1b3c05346df8afa1b7a39dc5990d06062239cc38306f6192a39bc37d06ea192a395c01b00a21c8c0e281c103fa0d3c39546df8dbe061c1aa81fc8e6b014438a873380360f2c20883170a3e165c2b7847f067905962ca81648e4b107c1db4719843a17d2053c0130436029c38c872503891cc629c84028e5f14e424b472783fa07ec0e081c50e460d3c3934725869e1c92395c65703f61c9e1bb872584c20cea391c1c50602070238fc00d03b2070238ec00d03b2070a38dc3e1076d1c6610d8013014e0c040e24717891607ca38ac051081d1c4e1a781c488ab11f4233445188aa16e4228470f8b4606da386c54f094914660ff835103f5059628c81648e0f117c201421f889e17ca042c21f065207f2041c221006e02140418353002205b2380c43907da0cf237ec2fb0df516860ff86fb03f5049e1bf81270b42064a37dc26706a20cea37cc53f0cf917ae25e83b8822b006c1ad85eb022a0f2a37bc5f10be60d6c2be81828deb120413281f28de717d42f886ef890e07ca376c48b03c91bae28b859d8b3a0cf2374c54f08211b9e15782868dcb146c0da46e383fe07ec1a88269046d1b8621d840e8dbf0d7c2f681868dbb149c185814c8db7149c0a446d98a4e0652369c44900e11b3e02681fb06ee07f2366c5710aee128a01ac0350da5170601a85c082cb00d40b240a3806a028a2e3c03511310e2601a8388876300d46e5433d806a171a19dc03507610b2619d839506790b1e164839f058d1ae60f981e504ca085c0fd46b58a52116420946ad863609ea2c4c5d50b12179a355c4b5092d1aa6414810b0fcd1a5e00d81c08cdf10ac337468982da022233fc0c51b21020e02680828cdf08042f3466b8b9a06ba332c4f10931197612081ee8caf01440fe464b80a207fa020c04f0081029e10d80a68c8b0b54327464380320f1a30dc6b30c95185618d81ee8c1f0a6c0d845ff89620ee22e5c1c70d71161632a864a8aeb088402681fa8ad7107c1ff45698dfe091a2b0c539093110c616c84308a67013c221840e8a5f08140d744cb863609f2234c2ff03690e360cf82510496263c09180b1071a04ea230c001017602e4136804882d705ac0b78359020110862bd835302dd0f0e2b7855686cf030c156828a862f006c1e3420b86ba08ca101c60b0bcd07a632a85d280fb01f40f4831317b107a603e820306ca07a418b8c6b18ca082c305841d0d5a179c5af8201001a071218bc5330a760e4c20084ed083a2b7c570861a8417318c63282ad09be2fea0f4c367041607a4009800d062d07a610081c1038a0f040e3828f18d609e413d860b0ba607a4322860286cf17ec2e58402862f0c4c34483ff041608343558ba2841714cc0f58d930bfa10741fe8adf19aa12642768614840701f4189836500360c5c23483670402080c10581c50382071c1e18bef0c1615d42e984610ad2178c1ff84010d86196432b81e90ac2117422d81250332066c0ab8ab8878716b41e184cb0842191a265cc7b018e030c1578c2b18061a5c646442187ae1aa21b3c469000a0c5c03e8365003619b46c981ed03d608fc11e85fd082a10841e583c7094e0f5c1e18cef0c16191c2b585d10bca071c32c834306ce070c3bc828f1ad602ac0cd80df15150f0e00d8415078e0f5c1e584a70b5a125424b84f107fa0f0c63d80c7185511a618b807d06260d9400d8469040207140e081c7099616b45f78beb0c16174c157865517e1132e5df8bc3055e182c2e98655178911a618b807d03d617f4189836508d22fbc5f5856b0d6a0abc5f84469803610541e383d70796129c18985ad092a125c5e183fd0785113637f8dc4883313c424a43c38c1617443218600862f01f41b2801b07820c4c3368bc114ca299c5e185330c160c5c0f685e70bca0c3c20a8421083215ac1e58367094e1ddc24a84ed0e9d0c5e00d82010aea0714230828f03d209ea189c45f048217fc0f5411f883a198203ec36519fa) (ReplayFast.packedGroup 6 0x24ee294893a92df007c5ba496b8d1e18fa4b4c02100462d524b3cbb112cb007c5ac496380462f424b0cc15018230fa15cc2190571257600f8b5c92b7008c62145898c1616224acc5291049255e63c80c71851255664080c3180d254e63b80c317f91456157877b0a2a07122f1c21b0389018603085e319dd25465b7801f17b1253e31e87e78fce18ea34fc63d0c761a7c270465f863631d22f1c0c900c211461908c3e80c301842288c1301822462228c06108a223c447b80c5019630340628005183a0b54117865f183d11460308451018a000c608841d11e20ffc20084590a5214fc60f8c190c1616242f183d70d1e0f5427d868b128f1a144a2c37b036d11460628c0900c301842288c68811b1bd410d807e80c311444a28061000624640638cc3078232c2030c00515ce2f6437a8ba10856057c030808d0116370c679494588a232624a0c63f0c721b9618286e49233249c61e48fd97b2031c0118c3c88a3114435ac0c91232310a228c45101960324337c85d186d174e1eb83d488a31144064866f18be308c305800318e60b542858279051e07140e18201038e17942e9868f128a31c2337c0050c16197c06488fd128219bc624831d0d660b5c35a86008cdf250400183c10c16032400289471546313442086f5051e2e4433781c49283001432f8023127a177418e8be4927b008c5f1490b8402242a47ecc311946177418e8ca488a3032c2288c930196182c0648003128224f420e83e90bc6179c25384bd08021a3c10088fd0a5218e439186e5093d2506065885d80462f4a228c0c9129e11446398953184511463058003078225444a9845112711ed634787b488a3032406785d9000a0ecc4a08c3b152e107437a845106a621745c649538c16000c16a850b04f20a3c0e281c30402071c10185e50ba61074347894519d1254600183c11976033c2ec8005076625046758afd083a1bd4228835310ba2eaa4a7cc5f0192328c4a78c310bba0c64648494f8192001461885dd061a07f41008203083a325a4a5c31d05ad197e37484150cbd251e0648005129610544a3865f8a9e104c1e9865f093d252e374894798ba008c5f949458ca618ea4a1c68f0ef525060f8821504ca07ea47dc8fb018e030c5fa493f8482029249ecc4f0196316249dc415104924e665880c9186919ae215820f0cd524de60880c11875112e0118bdc888f111c2254935853624ca43bc4bd053621da499c4bd1a99132619e85c10992127a497c1cd118924b61ec8425076d21760af885c896f0f7425b83b89257008c5de492780462f62492c41f07752486248807c8b871a3c2e141a3834615342a384368a2b080428a491b8a820b845598ab5048d068e20981a3082124660118bde922f195427886449227008c5f0490f800a1ee2486c02317ad242e20a8202876b129c30586470ba606c41da8653051e178c347864092130f840e68646920f10ac10149058856240e107820291f723ec5ff490183e21bb4138826f008d23f662980c91a3923ee0608c2691f331e40618c0091ef23dc06480c1182523de61e80c517ed23ce61180c117f5058e107816291e32fec0628c6891df12cc1dc48eb8336067406c48e38962187246fc4b107d1236e215820f00c923661078dda8ebf10ac1dd435382d20d4c1ae81fc8e070114024826d09051bc6021811b0091076e378877883a7076c0e987030ebd235e65a820f1731095e12b8540919b0a5c43a41bd83c606f2462c2930361230e262849e917f194c2eb48bd82a6037a2dac2930b6922ee18c81ec917330dc0608c0c916f305c0608c408bc312c414a85e08c530734314466b8cd60eda45ac31d1a8d177e26085df076d22c619881fc904f209c02348ad839a2dba455c4bd077507d60fa868a8cd719ac2f345df8bbe1752225c44b067922a62cb83c2886f013c21b833d08c6103a0d1c465086d01fe0d181a700fd22960ae815891471a4431948a1858e0b2c19882f9077d227e06580c5058d22661be803482c30584043433586320cd2220c375067510de21b8440826b119427d8134912f0d4c0b648958d020d540c1488b8632351a2cec4130f321672444c5b90b7e13a2443c59b031922165dc8bb706322eca440c2fd029121fe25084a50ade13a2115c22b044a0cea43cc201061a195a43bc1b10772173c318484f882a213a43ac31904f521c6065828890c30cc401b485f8ade15dc208484f8a521efa426c33105cd212e2a786e90dd71bac20944e787ae0ee2272c4e70b6e1392314c1b10c52175a2f0c3bb0c6617840d945bb8b76128a424c31b0669210e6bb84108883110419e4841863a09ea41dc04f0a9e1ba43dd84410ccd20e607d8d9b02051ee624b83bb0a521ee2389c00d0e250e2e0cf838a8f5f013c3d74083809a020a053c377014d1c061f587008dc7014437147338e66103a0bbc34d02ed1f7623e87dc81df0bec077476b88761daa12ec0c10141078623d825c83bf07841d281de905708340f540e78ada039a0cac521032906261c281888db30c2c36c48298196128236dc30b0db51cee1bd873a8dab0abc3738289061a000c36a418f843a06fc0e28001000600340fd818f0511209e18381488907120c05d482580a210423f3c35f0fc315e40c347df887605e23eec47f078d1f6626684a10fa7000c1e447d186fa16be13082488ab7)) (q (ReplayFast.packedGroup 6 0x125c477849504f20ff432488c50b9a1802043c07f00c2021c17688fb108622dc479891b063225c44878d47094e256413d828f0c7e1a744b940878006001449b88fb11e6246c29d83190802100c24b8985082a106c22e84a902b2056c45d81ef02ba02741008087148d095e20a821f840217ca03fc21f02aa0184225807f043e05540308429116d087e03f8429043e01fc1fd81a904ae0c4465d81131965095e6308c6b04ae31ca188c00307810c3e34e89470f2d087e10f842900fd0a7e34e863e82ab0014393821d07360eac12481fa822713c416a8419122e1774322827909520c4432c8499053e0554388802112f2044a12bc4f105aa106448b85dd04f2132c32284ad061e196424c8651053e161c12b870a81031a741eb852909d61a143cb83d506f61c3a03fc0610102000c03f8ae319ca319c393899080ff1f3c03f899309e226541c98c6a932b13c416a8419122e09e432284a7051e194c1c9863d18e1264e0018cbb078231ca3e7cd0918da171629d86648b7b107c5d2408180c21f3c040807f19c902062de808080ff0014393807f0b8a1ae22dec4b30c3a12cc03088ef092a0f5c27583bb07aa10542de47cf810212cc030800311de12541eb84eb07760f543e78c6713230f0465747cf88b210541d685bd883e31b45c982290f961f3c2f9408180c2087c49b88f30a1e105420f8005116e1c9c0408a44843f000c47983c1123501fe1d98003000a1c9c10e85bd0b8a01fc10f498d852621e24c4c02116ed261e5718727192d261620f8400917f0a3c45f863c8e7f1a3c2fa44f58e7e13d24c0c29310811c9e0018005043a1c9a4bec5391add25d600f8b7a927714ec67646f78dee07121f4c52109c1092e0db868480c3092c06580c900c219ba125c93b020e092c1f48429123124ee12583e908520184496cc3d018e330a1f4c3e9018e24b449d891887d30184661806107d21444660492d80c224b41f4493b87d2092c2888906925b14542888c3c80c3092c030829311f224b4064806107d2092c19a829304f230d416a8cba925b0184125829311f224b249cc4b3092e24ec1dd492d84960fa40308293066a22f60678275019a041c13d8939096622f424b48f9800a1dba1f4c3e911f2032c63143e987d2092c030829310f224b247cc8f918d10fa61f480cb18c60fa4064824b00c20a4c611827912af0b54639492d8b6a318243cc1b310f209ea47cc3e9049610a6259890e87d331a412584b311f20fa42148c8891f3092c259806107761054215841d0526000c00280df036605741008087173d1da600287708497092c06185e10ed1092e125885d0ed3092c2e54387863e0b5a125c387049603142f0c0231761092e1258927070d0ed618e85dc870f23dc125c06112ae0ed447c84f108e60b5420c864504f209f425684a90d860a4424c853502aa0084089819d027626bc0918769049624b41c343b580c2255c28885e111f2124413a88fb126e25844b8866b121e25641da8973000600140e381cd12ea03045428b8b16b2068c1f98143009125d60018005152e03345c68b5d03460fcc0a3804892e731240608c1e92b3306c0608c4492af23e403085e111e6255627882d518e2106413c864509e7129c2794953804629c2117cbe500fb008c624406192a6018403e84b30a2208bc4878c9692a708bc4a98c090186324a4a9c22f00c2328c17684f105aa326c20c891704f2191425384f319410bb660480c1186108be03e806105da144411789078966243c45cc41919d508be03082ed096601f4288822f121e145661d80c719810bb6117807d00c20bb438985cb09e2041c24880050a22106424c84a7096214a428a80c31996331466088a71216104228ac003000a03346088c1b0822105428a4713999a030c60e45cb9172031c0618bf685db08bc66480c3183108be03e80610006001411784b30ebe137c1e084970a520eec20a841115c62e7c37a8cae845f0bb403e8061045e13c416a84190bba19143a58279094e12c41868653051e03b431e8d12845f0184117807d0a22000c1e082ed092224dc4b0860b12361c4c48384b10aa2172c0f44713800600140608a8517621bd45c5842b0406007c1008b590cae07040fd81d706ee1c4a483c275000a033454b8c450dea229c5c68201120d246e61a80c1181508be176807d00c223ec16a822f05aa13c413e830d01da343a47dcc190182310a176c27500fa0184248800511f2033c25984df019a041c4778495092e14242c185290a5a13d41dd82ed082a10942088b2f165a092a47cc93d108730740608c46885312cc00284df092e1064294884312ad01f647c806100fa12cc00288ef09be125424b83d70a1213ac2c1852907760f5420a8425085211642088c89190a182c30086b3123523e6030807d0966137c00284970a520eec20a8411190d01f662f806100fa254c47c897511f62554278841512b2126247cc97511f210744aa495380c225cc4a98c2f018230124bdc0c317f5255647d84f1092a129c258895492eb254c4794973980a030c63f407d80c2001403e88f312a631cc27884190932129c2588529082210544aac00318c61454638495398e613c420c84a7096225ca03ec061092223cc63984f10832126425384b112e623e44a9807d0a7225524b9c2d50c8a31c413c84f38ca613ca4b8c53d1295) (ReplayFast.packedGroup 6 0x5924f8c0170df927b61cf83010af505960b284a093432f2400f8b64834306844d041658342059226ac1a109a915060d085408b3b06842ce499583422652375c1a10dd522660d088988883068422041d583420752223c1a1088d1bd60d086f48993068426441a38342068a425c1a1109510de0d084368457068411544d9834213623d7c1a10f5d089e0d082268dfb068437e45a183421682053c1a1014d1cae0d0872a8e6b068439a470183421c02399c1a10e6500d60d080348b8306842e040a38342028a2e3c1a10b8d27ae0d08dd4871306841c4433d83420cf219dc1a10675279e21989e713d3000420749e787d610cc1e349e5834210ec1e583c500020fb41f5876b0f360cf42b985ef0bea278e135871693c3088c13781c0843f182410f49d5817605fc4ea499182560bf617e814c832f0684064800f07de13fc1ea8197079203e4366847d098626424a9c43b0dc200041e348b38e1a153c0028412886310c412343a9840a0ea241ec00b01f906864a981a08fef081445d41a18342278453147ad87ae084a3cec21d03811d6e198828c877f0cc41df44db882a0c5a1d5c45f07590e9e259875e834b22cc3ce802d0fed06861d381a10349016641e80590f590e9e26d8a7085ef081417b41a788760f1a0d2c3a7034e0eac0d2875a873709040b841a1874e06841cd81a507a204ac09780c705bd01ee03d8e0893c3008c54b44db803e28a226ac4d509b60cf24eec30913b7099c0f149d98aee138a4e9c4dd0c79273e157863c8df7006c0eb89cf0095052628e814883ab006c6a786fb038905d60ba81d50a8a15e44df417b836e05ec2cf80fe938f0c0c438451d8a3a148c25049a78a46271a2a0c5170af20cf20c6c37f025a06320c9c9a7025a064a170c24705c21502394c7290301046e08d89d293af05a4005857a85cb0dd417249d584c607ea4d1c48f1345274e24183d493a308540eb81c093430abc4d0408786fe021a105c2670415273e13481c088830be422049cd896a353244cc2f9116222646cc49cb8d3a1e5c34385990ade154a2bdc0fb020215ec0b749c781ea05223c6c78d092d27164e2853b0a7a34924e2cd270a7e348a4e1cce519a210ac5cf493b927633e4634853f19c124ee49d853d0a72319a49dc93b18e926fe06584a28b3b217c2ce49b58ae210142ab49ad80a207ea4d5c2af037d1eae1df87ab05cd26a63648cd319b612d460746c993521b2460949a9897a12cc67a49a7818e064a4d2c21903f9268e13880ba93431bf4145499f8c7e18e42928305036926762f985ef06bf0d7c0c1c5790305266626684a08dd71bac208459d8a2e16724cbc1c9036105960b283c88cef14e433b49958f3237542094165879605942514993863a32f24c8c5970679261e21e83c692f709046794979857e070a04ec59301390e2e362838a82ef1b040bb42b9802e0ae2034c00f00d119660288c608b8b19642e2423384ce0d7c11945c5804624342e28be292e70d4419949638d3a1a1232cc65912c60144176802300422f1c4b9800692c7014417680230042001c5aa800b00122ec44b18b8692e700345aa4971843a229a4b1c4b30526353237ac04d0de90236026808c8297052c2db816e92b30a5443c46918d222f724aacc63018e308a0b0c003000a05824a3c69d044217d2493c21d0d3a17c215ac2b50e39244e34782010be9243e1478d4c920f080447dc69d0be91d9e16a8766917b14e469e485d844212623dac27b0f6a19ea421c30d1a890bb624882ec8f9f1a742f7476789e21ef2389c6b30ced178620a85f485db01fc17687670e26241c06185e08ed308a43b447138f9e14ec1c9875909e21c4a3e7c97b096612542788c728ed30abc0e2476785da01fc42e41618f76110c11481610e9902f613680bc885314e43ac42ed85da01fc2e584290a291c9e32a862c8de71a742d1c7970d0e1bcc1c2c39902f50bb603f8385018e172c1768c2287d30abc3a6438580fe0e14259861d18c50e162e5807f8b460e143b4806100fe0fa42d140e58d3a0392388c4a71a99168e03f8cb1070a168c149887518d11c2e25e85508b4701fc2d18c9900fe0c4465845a380fe31a224cc4430be90e1603f892707090fa65738cf10e4e32621c2c07f11ed0bb629d8758810f0bec16f4085870a06da03fc085010e1da403f41138d3a0c3c2d1868480ff021425980cf010e01fc0308c5f1946327464f8c9b12e2329430e89870226328411ac2970aa1044e1d980050d3a03ac18682d101c90216043807f010a044c49e84f109321d2c0118be50c4a008c489806117ba03ac18685dc8227317c6518113193503ae002876703fd038e0118be4810b021c03f827500c20ecc001800505da210c45b88f311f625844b8871112b225cc042869d0b0e1c2c49b801f01c603045ac80e505820e9404f830106061bcc2ba823481cb18fc31d885f07d1038e5fb8a9716ba1a7400180e501c603ac15b86390476012402287b784da0772072c69d0006001431f863b01ca135c0da81a3074a0c2411a86f28e2312c4387c2950aa11c2e29d84970f6e23e22c3cbb101822ed20a3c1470089021e04385870cb3258c18c85dd1279161e639849998d6245c4aa408780fe021c24c8587052621d445e45878966125c214853b192d12666378c7318be31ac24c842918cd126614984b30776))))) (q (q (q (ReplayFast.packedGroup 6 0x9be34586870b32154c2db81b484d709ac0f9426586ae08a4115832d0581064e12386ff062900d61c1803481fb09ac0f985bf036902ce5de8bd3176a17145ea40ab853e1a7431c8305036a23ec059829f0d3a1a1c1a785f1090e02ac00282810d7102ae34e86390a4a149c2d888fb0166258c2b88687015612442f8829f01fa0ac43bd832d0aa60a94221843b081209bc138804b021b007400340fd8d3a23ec0598963053e1a1c1a780ab01fa0004086411181c2084c160410d91f61a742f884870d7103f62d88571092235642a940b38d3a18e437988fb0d3a17c424388c9061d02ae34e85a30d3a18e418580ab0d3a17c447d848701660e640f940b3853e0ac41a7869d0c7217c447d8305067609944c384870ae20ccc35c85750002001407e40ab853e0c3434e86390be202ac27588fb090e0c142ec866d134e15c43418897016620a413f828106620cb40888193025e09340868c5b189619745dd410d836a1414292810c849b15c42cb8db68223149c36d81310b360cf2059c8fb053e1a7431c85f1069e0c1405982c0821b0934088810d0fe21fbc3f1819b0fe50936354824d0b1e042c3fa88011006201435f846b0ad10936447888d1126066e2c5846b0d8215a2066c0cd1ab102ce24381f304de070400086b881571a7431c829f060a06d414f869d0c720af44d3869d0c72146c29285270a0a23ec2b885f1090e1764311866d0de61a1c44b81f3049a09bc132827103361cec05589c11246208447687d710da0bcc01880570692034c36b40ab8d820c543b987750ef20bac4c784bf01661fac41f8833108e06741a582f301560dcc43740b381a620343ff87850ffa015c23c80b2833727e40cd89fb123a23944af881910ca1b041a582f306e6113407349a7860a261e0da85b1061d0af64c3829f05620af447d869d0be2121c31c830f0ae20cf428d899b0de61a1c2a984090d711cee2b3856510d91ae60f983990d720cca379c73b0de5261e47d869d0be2121c31c88c98b6223222a3c5970a8e118c19e435d81860d721fbc3f70426148c0224769877e226442642a5854a0aac19d41938b36064a370c43b14a2069a23fc43b0dc21dac23f47238846080a321ca271226376a23fc98b0c8611fc26a408d811a30e43b48986811b0034391808d1869261e37a8c348e4700341f7852b130e129c61d87231846269c0658a32934f187461e47238a5605e41f7800d000e01ec03583af0e46269c0224a33878230da3b4c76918850586027801302c2001a3b4c0130ed230ec027800705da30f40658a31186d1da65198c37146a1da46204a3586262ed23b4cc3f00261d343b4828f055a31145fb870b188d28ce0098a318782308a053c037014e15d2380c32f0675074e2e681d286b31194231801909aa0d6438083ca93c71a741e388fb13c617ba26dc3d709b519d633a8606940b04f450245a5800a00044f9415d80ca0eec0ae85a4900f073460a47f5900e04443fa45558aaa1032502c0010089066e0cf819b0f1d23260da83a503e50c2e293830b0369163635f83730b1a04923fdcca116ee073467f479f940a2dd2162c1c1037e005c162462f852a18ba016c8c90ff600b43cf47438d021d0a517c43306790ef602089871ae611fc1de41958a42065423482888947133425149e788c6279a4eec2bf114e1e744ee863c945b1a6423489ce85530aa42894a2989f6131e263833c944f12d414d8632943f030c00c82ad143d28063408a00825304f40944a25809e282a511c2b105112886156828b143f1bf4144416d8b2a155a044c08902da17d250ec4890be5286e06581a0943305cc27581308347013c0d14441869e110250bc59708fa0cf24e3c261074a0e642d048818a0211941ea43bd89b20ef42a68410829305242918881138d2856198887b851621ec14647ad894e1eb2509c003000a283a11dc2ff047525e63dd85330b2e110c00a81a70fba0f2c28f8dc70679230632a85d690fb117c2b5487b85f2192c32b873700690b0e17c82df072a0b0a3fcc27f0cd10a1606382dd06560a123f6c0170572070c0e2826706751e7600b89788ce308743ce81fd03f607143918261142115fe18381e286b300641e383c908fa13520b7c3bd027a01a437d848900d602ea037c1510afe35ec1d7806f06b205ba308c051109505ae0e681b081fb05ac07e459d8a9e128a233c0ff0b3a26fa1c8c32d0d1a0e04146438f8b2e119a19bc33705920ddc0fd438d898e18420d0c1a10d3104ee1c6838f072202c6058813a8bf30c2419d442f89a2266a1a6c34d085d15a60cd856d0ad2039a2c9c26f0e2d11be00183c686db166c0c54091833211bc048859300f104261b681090ffa04443fc41098212042c460436d90fa1fb4086887a86d31b141b485f90ce216441b6497b97b225ec6584a11869e0ddc19d462b84f6125c315867a941f1b843cd85c7034d2836261833c941710f43994a099a160a546644a0599fa073464f4a0396d22ddc14a8b629403126c31f49ff9926073466249f588920f2a0c6c18d0315275e1028ba4816700bc05942c587420e94162456f818a0d7600c84cf02c901b60028001027a03ec036835d13ad0f962cb856f09860cf42e383e48c07001425042fd825604c429182fc8b03182c3014361818204f4095416d8b020d840b648a9894222a425249f3899a) (q (ReplayFast.packedGroup 6 0x121e27d84f707ea11ee4f3822b081911d6133847488f3004c591446d928215f42b9855c88d70e84133868880971a2c025868488d3199c025865a889f003c0694435914a040a207c2310f5207fa0cec01503390fd621c8a2e86bb1c542a38824861f0e2c187835d081d0e3638a882506bb118c1154105871a0cf206bc44507ea35fa06ac4a7019e0a3c06b80d50c7a18fc36e81050fc9098e1ae84351742098c5d4435d9752113c1ae8ba104c72e4c29d82630a1e125c5c58415094e262a227cb9b17522e5414a82230aa2184c5a8443597520d745cd83fb0ade10d45c58d4f052e071c2a887ad11810d76065835d003615bc0b28b8b094e11a42a8435d81962e541ae84a7105213ac01d82cd05120a3c0b5844f16a10d762a8829b06ba2e2a234c28f053621c41738b9500361bf2233c33d0b8213f42524441858e22841df839f06b600b221acba908822e9421a846688832ea41478b8b0882119e5d4828f172a227c0b5855116a2129c227c00f02c9110600d8551094e05945c980cb02aa2e6c4668b98886b2e7c1478435173a006c2a884a704260f5c6b184150b122e9a21ac551094e12f420e877d17162e8406285ba87ef047403481d50f6d0ef61f780e084571524115438b887e10d419e43898bee2f521c2c01f16c50e0e158828a87031a8431d4379879227641e3405b84ce17e202bc0570f1e016c42d405780ae01743e64373818e28521b8c23703f10da6359858086af005c510434f87c218a43a8434d827a20f21a5c5490a86283441443498dfe0cca1a3c05108cd062e09e8a05009209b40ee839703150c2e18586408687032c0ba835b0a250cce318862d068e0bd2197c6c10d8618b2192c0091645053614786d10ff103c618180f102990c0617d830110e10c5632a864c8547043419d82a305b60a22187c799082210fc19e42f397a60b0600f8b68857b25a415bcbb50553008c4ae429f804630fa140c2811a3e14fc68c42818a7614f468d426f803e2f6a134c2070a190996106872284c714ec355424d8f1a037a125c02317a9054620a850e81530c3405440d182a20342116cbd5195a090466c41fd874a0e7c11b833703f908ae2a1833c84470a540b542178c7618fc290846883ef001409641e1802e030c5104145856e05120edc34306d106964e5802a833f255c611419d809e0ef20cdc1a90f3d045608a83ae8327003c1fb4185857e27c20c0c01b13c105fe15889d28277165c4da412f801a2742088c3251349043606182a882170d543a141098ae6225205ec6d3089208a43e585930be500fe246803f017903f6006825881cf0e4412540d3800e01140278460819b00e413186cf049102c62478a1c81570b54621409b89ae00aa049c24119f9024627a8244805702ac015829f0d3a18e418280fc810b166c0fb404b8b3e251201ac9630b3e0c3a018c47d142e27ac4b1402d8ff219a41ba82de80571a742f7829f01560d5c31c83050bb2188c33681b506161b944cf85bf0b6214140668035021a07840888091088622cc0a8817f005600c4025826f03360c3c04281b70d060e6439c8381045a04bc08482bf012600b40d2888504822fe45c7815f1849024e5ad8b4f02be2d5a018c3890e7236b2015c151038e012c015809b033a00c408580b10302034c2c5846b0326024c3ed40d390c6039c4f74093833a162c0c9887312da159c0698093027506064358a0701cf06140ed80e681631f5443389fd13ee277c23c86c10161042e01882f30b9a06045c08b6116fa2dfc3ae85c5135e04e204dc22308f2026c3f4881b103a206440a86c50163162c2b4409b88f2067c04d8823103e093440b409b805e11e42e6872880570544015822310162044406880f1012067c1324091853e1a7431c830501560d5c08885bf0b6e085c227837b045500ae0ce815104d21d1401589b90f8a26dc4d889bb1292226c362856d012100ae2b380d300561f244de89c91366253444e86c101230dc4085809080571b1401587b10f861e4c236837101361f1c0ce858b021601e2015c25b05e600ac441847b016109a63c5885710a2215442c826510a5078614f869d0c720c1406681b50b6225140f0426588f609362c582bc83c31a742f780ab053e1dec31c86e5060a033401a81b50b6216dc1ab868b04d2110c32583850459066e137819b0f42235446888d3119e15b4126419b8336099423c86c1069a15a43ba875703c223a42c588dc83371e943d1819b0f4d09be417882d0f1220c441988370b1611ac0cf819284d320a42a9426591ce23b447088f50ace09362c5838a84471e143bf87830f02066c3c3410d8d3a267c14f86390dca0c140da85ef021a1a2c2028217105209ba10bc29f01560d5c34e8639060a044413882290582266c137410d819a1a7431c829f060a06d42d88944819b1a7431c829f060a06d42d885bf0b6e267c37285ef01561a1c4b18265019a101412687d9089d033614f869d0c720c1405585ef0dca06d42db85b10d0e258c4cf8265061603341cc8223042e099c1348973009620a415882810aa6356c204810c819b0a7c34e8639060a02ac2f786e5036a16dc2d8868712c6267c132830b06ae0cec220832f06f20cb4097822d02220afc0dd827111660332132c44304ca266c2a942eb96b2201c60442bd8a0e064e3608565032509c62db85bf089d) (ReplayFast.packedGroup 6 0x142423882e086db129c3e942fd81f213fc2a584a10a0e0bf431a839706d9162603b842f07060ac4500454781f213fc2a5814310fd1106294870686c3133c295423b909a13fc0bf84a10a8e11020c6c0f909fe04f40bf854b031905fe27f836081c305fc511823b01c115e61668a1882a305440bc45259ae214aa28bc53b1309141651182b10d3a085a27cc29b13990936149824c846f0cc414540a38a9e001400186e9082608dc21c849f01460f220d1c04f03ea068a038c0150b8e01c226ec92b17650fd61fe83f4894712cc6a644358c1623fa1fac3f506b9103e253849308691016502825c846f10cc2bb843b0a9e08dc0028524846f153c251870d046e167c333414389f2050c28342cb80222c8a12fc00f141d027e028809e81d7030401e409f942a0cc44588d990186097c124809f072a1cdc207828701d60b2a1fec4650a9a053a112c69d11f617bc112879487a31c341fe84fb09ee0e2a1bdc3d3093e217c29281b7880a0af20d1c54f034620ec3dd87bf0b6206da0fac54f03ea104c3cc83d308ca13220fac4f7118506de0db839506f607d20bac0010a2e0e4407c83d307a213ec3d5840d01ce0c9c1c581750a8212762688489008a0af21fec59d0e1a153c27d84690af2012a19fcc67009202a449d87071779095e0548c68835700ac638404998be02a46348257000a01246398c6303561dc4479895709e2177418680ec86031374015425784ae31ba14cc6550665095e633804918be06ac6318bbd08be007c1ff8b5f082a05e4632887d172600f4026877117f506ae62f8c67009202a46318c7318d631a4630836518da095c18681a518e20a5432a82230a0a06ac2a842579a8e07b46388201040a168c47d8b93089231920e5c205097507262538418809309d40548c6b18e6317c634804918c20724002895505da22c420c8c650402129c260852b16bd0726630833118de31cc63580a918ce1d6c1458589029a01346388b93177a069422f833f18d901260548c6918e609d4024895505da008420c81ab98ca067e3098b5e809331cc633836518da31ac62f8c6f154e02a46348257038e07340cf8b5f18e206ac632852b07de129c0248419184506ae0e581c909621df42ff847307760f741ec8d6f03560a642e6841b07fa07ac2c6860084af31ac639852f17260c0463888c103d20f5c30486d318ca06bc258825707750c063188c65002a11244f1419f98e6319c1b28c6d18de02a40d2830d0cba2ef2054cc6b0152319c62f858f092231d46378c63033e19345af849d0601163e62f8c6b0152319c63a858f18ca15bc236814918e216845af458f8b1e2d7c1f081cd069e18fa2c7cc6f01960c0632f8bbd0be231820a4c0cb032e14ac1f7800f09860524022811d06021eda054cc670152317c635858f0b4a067e6328c630ade2fec4628293039a09e45af8197033d16962d28c648b1f12442c78c630c9a2d7c24e865f8b160efc5c9458f8ed2032c026858e8cb7134401545a58ade1692233c0c908cd12760648c63033e1272326c22307c2073431fc56d18e118f607c84ff0a52128420184a708b2174e2e983b88153319c6308c6f177a117c12087070cba181c29480a88c73133429545e18a5204242f084008c631a7401584a7032a0eec31d8415051e1d4c47d4629802a27d2237c3ff08061054294846f094916963b4884d0b4a1102307c1a5061a168a2fdc45f0e6117e625987508be3090432e870708be19d21dfc04d07c50d0e1a1884d0ff20efa2ddc5890eb5169e0608d6c8b4700ac25383bb082a241c0f645a198d60734111860f18c6155c5fd459b8042308a2ccc7b30b4e1cba2abc0cb0f22133c33f86cd105213ec2ab446d819605b62668999094611b40b64597894e1542094c1290317062c05045938a5203e224ec49d11e1163e5c9858b883e19822bec41d0af916261988899051515f61dd8401094e14a44df4573882a241a2b8c77d18e1047e030811e8adb0ee425388bf036115a61458289042e0c3434786788acf287c1b34049801e176c024814306f105be0bc852b02de0972241c00f07de14ac0bc837909f2064c29183d500d61bec24145018316156a142c2ad050a1fb2068c4dd01a2358a0c5ca050bb609b417d81dc825302840058813025214040c5437f801a068216fc3310349042e157869905ce085c1ba810b0d021a9c0c783388587005c156856480cf002c1b0813d04ba204c1bf804305860b7c07d83a500ce1bc22b2c8710dfa0b9a2aec1c71181154e22f85fa8a8f213419883bf0c6e19a2022c8270089149e291851f0089149622b8453099a130c4ca866684c72e8c5cf82631755146e18c865e8a0f063409544db8406136c3234505896218c2263c45902e10fae06484ff07aa03e41f5859b098e128227ec3a104910d561aa87e0891714a43da44818902122c4a943c597ae09046574105878a04120f8c79512a607c227ac0c91b05135e38a85c7104911ee06482fd0b3603e21e2c4c307da0f12082c9e708f608ac2328104897f2644098438f871e03e2243c57714190bfe17f8190860b121c0da839f060a1cf2243c63d090e18e2247c0cb10f51236261822a890f0d6c0c3440588ca101c202844307160fcc375849f0006148c38142378a2e131a0fdc5a103f614641cc8236879b121c27d84f707ea118c1e68a290789))) (q (q (ReplayFast.packedGroup 6 0x151428e833d00ea162417e83f107aa116420140758196049c095851d0a8a152c19e88290a520ecc1fd887f054601d407a884d05ce014c084811f0c32111c2f7411f880210745ee87071a09038e04c80250196038c08f869d00560654262863b0ff20a34196817b054a258c29485c10c32350208fc451023e05345da8c471886311461a865508be1c1c12085290c0e1ac4117414d8196008c5f18bd117c219540a6830d065a07b40bd82010bc208be4df8685094e198a094c0cb109a1d6c1988769055e0aac3d5804d07320df41b8411f81960cc443087ab072214a408f80230251038e1d980e30b49062661f8bb51886310461a845f0482370a071c0250afa112a04cc02507f6026407c85290292038c01d414989fe20a407c83c30aae065c12d40e389160266071822f029214fc14e809917c62f441c38bde829324ac6114099804602640528c3481c7009406583fb057a11441df8189049611b42ab8149001e14ac0718565094e2f8c2b18be08313032c0c4422584c62f8a0c4c11f0046162c5c6411f8b162e1a083c1cd07c215b206bc56f07ca130c1f584be807706245ea4025844a035c5e98be3004a2f5417a856f176a0af45d882d50c72142c5f040258076035c1128bd317c62f7c01282d50bba09e4186828f020e091408f8bdc848b1e5c3a68529032326145c3410797c62f6c5e9810717c100965ed8a7314de2ed427f80c901f2128429484a70802100c3a883b9082e106c22e802507ba0912083c655020e0b542ee89690c8a0b8c13c8315061a043c14786b10e3a1a3444381911121089606b8bd3007608945ea801b04ee133431c816501920af213bcbd517ca2f842b78bb1052e09ec18e8bbc844b035c5e98be517c629cc5ed8a6f044a2f845ef8277176a13fc06480f9085e12842948bb1094e100420184b70ea2105c20d845d0c3d09de2ee831d1255089606b8be517a62f6c5f1865517be1acc30d831509d60b545da80c901f2128429484a705ae09dc2a841b181c6110407c40d78076007c06b822501c7008c2688c3881af122c01182bd1886023443e8b8c8077038c01d80d717aa0bd40d883618c720af20d8c0e30076035c5ea82f517b62f8c5f0865503610bd606481970ade0bf20d8cbd3178e2f8414a8be305c60af45da836105aa0b1c0d88977038e1b6c08e40d78076035c011801f0c0630c206bc03b01ae008c14f84ff0192198214fc2bd0c7230e206bc0e30076035c337801f08ed035e06b8cdd003e2de40cb82638046311a06bc01f01ae089607c85290e0e33640cb8b7481af008c1fd82bd1872311414a80d718820d940d98c35041e23e41df826281af003c1f780d70792310c31a845f08dd00ee071803b17a62f1c5ed8be3044a0a7c08f82cd05aa2f745da869d010b03e427a8745010a1a1a14fcbdb044a09e408f829317ba196c5d8422587662f8414a816b16aa18941128bb4807700ec0118c310c7a03e2112c0c90a8d00ee071803b053e19bc00f84ff019203e45b485290a96050c26483f107aa10044c28415083a2e6c1128cc6853f00ec071829f09fe008c08f8c410056126c01a429f804612442f880c900c223dc6208c430526117c0d9857307fd00ee01d848b0cdd00ee14f80e30cda184c27584ff0046311c54a8a99188a195414a8d470aa200ec31781b3068212e416782d3023e0bd44cb844c8c27124401185f1019223dc6238c4505261c2a2f8c4a50a521c1c2458c42853f0a7c30980f88a8f06342a341298e0e310a071c0e302522f8c2458cdd003e065c5bc41298cbe17c407180c909fe04a45e98bd5178e065c4cc8b5504462f82094c5f10cbe038c06484ff003e04a4330c0f91332133e29481898e0e3362094c60308ee04a426782c70caa0622301cc95032e2d8a23bccbf032e2da20c4c0c909fe0a5423b82cd09ea04b40c486d9130619244bf44cf99b6065c5bb4129819213fc09485a7099e180a094cb6b0252336a32fc48b01c518f629486318e0e327a094c12900ce15761eb855c8917032431e40e38916038c61c8bb509a30af40bc84150372310a245c3b301c630c461b8c49176a122c5fb829304f60c6c3188c348917197c6a38c4500ee1344245465f863a308a071c0e3127a19bc16a802304f22f1c1498bb081c7197c21784eb01c624f433782d500461ef45ef465f8cde24f416a8023178e11dc5f0464d802606822d8cd11076a344a085c0cb021504a60608128828716c40a1444f87de113a235c26d08d5135e26b83c688f710ec4ce425b89fe11ea0e9c25b03a518fe18389ec8a0b030c28240d181a2229a31ac4c3145107c638b81f08547031c15140e1818603822c4c0cb0b110e0e21d85f485f3030c511419981860e0a016c2f9005901e60cc80788c130b5c62345f18be218245ed45f18be232cc5ed8d0319aa33f422f81b9083e10745d18cfb0aea08e40b88d008c63311c62185a508be05c42b582390aea2e322d2c5a518851826011801f187e065c5b845f18be22f6c30480ff0c2714a43838cfc8c1313fc14f424b849630e2302c385178d18064ba8be48be333145ed8d030636024c0f745cd978e171e0118c308b4b2ed461c855318810536145814d051907de2758133059a07da2d1c3f107a9087e3028415043d168625883ba8b1f15dc27040ed89e203b22c6c3bb0772125424b85830abe) (ReplayFast.packedGroup 6 0x1de03b82bc808f00940238bd680ef04141e689e7001e0fbc1ea83c908ca121a023c01d008e01dc051c9e7079a0d2c07f4077804a01dc023801d029208ba03bc01d05ea0912023c047003a01dc0b685c680ef01dc023c01d0146011c0b682628153009467540a3803a011c1e68105082a10f421d8439014605b44ad80b7015233145cd8903198d02a60548c49184622d4622416d879a279c06480f9091a128205bc4cd0fb20fb418240a98c4a16c463840a381461c32023c025016e02a400e8025008e05b46608ced116a33a2079ccc1195e0f14033c31903dd011e00e802505ea243461d401d808e2f8c0238bc7003a019c02380f317ca05c42478347061a14a40bac2d717bd05c65f28bdf17a2032c09d82d70a5203fc27587bd059a0a2414781b306b6081c3dd8bdc82770c7c5de409380a20282023c04718be011c2e38047003a019c0498ca5193e05d449f8c908127032c38684ff0b8d011e023809302ea098a049c1dd008e32ec639893f1a19011e0798067003a011c247834702ea0c34294807d05ae256a023c13b03ba011c63580930149011e09d81dd003a019c01180cb02e231bc62180bf008e08145918ba682e31acc120850d02e21604052820508b231b42998b9283bb008c09d80f300ce00740658d0f1892011c5918bad031b0814286413b804604ec033801d186a13fc07c8829094e011c1dc88af07ae102c1ea413b99ba008c0798067003a04ec2478347061a14a40ba8c5505ae315a0bac01d00ce032c0238258827708b466f8cad03de0c7c63240f380ce0074065808590961674386854f02e9019e0128c97004a339c0128bd700ce007427f8829094e032c0128cd1010a22a42e94085804a007403384ff024e334441484a70196338c079823b010a32ba079c02504ed021601280cb031a0534042826919c9019e012824517ad0076033801d17a5011e001800102750076079802300ce011c00180010dd6007461b40f380ce0094660406781e6019c5ef413b8dd600762a4854300060072079c0470002000c033802302761bac62185430a92007627f850709421474079822b086e007423185a282770094673406780ce011c0628be303ba000c00086eb02762ef20eec0030002212c5f240c5804a2f5a033c04700ce01dc65180c500060004375813b18bd031600180011096329203bc025192d019e023802300ce0314001800100ee337462384ff0dd612841a18549094e32ec1dd8507082a148c1c64077818a000c000834300ee13fc37584a10a52152425382d70a0e0c742918c6118ca35dc1c64077986a01dc11c817108b2053c611813b8a52252a03bc64b135a0c3410082d71a8e06cc2948c45052601dc5fb40c5800600044258c4909fe1bac25082e70a92141c291838d045604ec24283d480cf008c0238003000200946758cd1187613fc0338ced03ba03e42508529094e0b5c1dc830d07ae07fc1ea8239098d019e27f804700061294250854b0a0e148c079829f00120bf2023c0671992019c5e9806704b6011c6678023186e032412c8c63127e32aa033c25b008e019c64f8bc7194a031406485c6818b09641a18c9080cf096c03386b518de09645918cb70fee2e9a033c04700ce03240628be5176a2ef4043c31d010d0316033804706c20324062802317ee26046114361819201f2033c25b008e019c5f2825916460d6e5e88bbd170e0c8610280be80cf096c1908259000e008c033834386361972033cc350cb20c7400f827b16ce0a4c0338c0a8643096c023825905cf32f463a83190cb9096e0128cc104b600940238ced19ce009461d8ceb01520c74171c59305ad07766738caf078a1852023c04703ba153c07c82e3000a104c3cc837b0dd10b8e0ee854f01f2167438684f709f6012c2a08463081a0f44242849c83bb0774012804704b630ec27f80f90a96141c28e8c97053f13fc25084a701f215140128cd119ce2e7c671890519ca0214274806704ef1d445b6425b804a2432023c1a3008e07760128bd7016f032411740478346009412d84ff01f212842a58545094e141c28e8467008e0bf42178cc1192e33ac671870f19d1011e27f806702820fc405b83d5008e115423581dc84b700940d18bd703460916012822f804630ea105cb7316ea0c4c5b341f9852e32820d8cc09052a306a0bfcbd10632021e2ee8be280cf032427f817f102610bc0438066832f1c1c6644195824e032c27f82f501f204ac41482c30a8a042c0c4c51d09d105ee27f80c901f2152c283851d02ca021417a887e810b1a74016808482cb032407c854b09fe141c2508017031a04fc07a806a805b00b410b406b8386276c0e2406987de05e40348007091201ac230414d819613fc414887f1112147c1c783d481af032427f801b032e129406b816481c7354c0e1820b03890266147856880eb028415e4025813201d401282f501f2133c5ea4025804a01d40718023053d038e1b08bd4804b05ec0718075013200940a68bb50362310a0a6c14d064105ee012809901c6062419080750196008c5f18bd517a22f845ee836500361594094c165023f0a3c2cb40e381320094065884d0eb600b4071869d0251038e04c80250662032c3ad87ab06fa07e4426802d06b601d41a187c10bda22843c8824a80eb026401280cb024e038c27a84ff01f20b7409585290a96)) (q (ReplayFast.packedGroup 6 0xd60bd803518c506261768cbe82ff12d411a417b806a0124633413599d6106461d4049826a00d4024817b07de0c5c20a801d191606e45e0417b826a00d412b41358092047600783ef079205e42538134808b003c1f783bd09a6011424480bb074a09b435d811c826b105434d411b867e31ba079cbd9031a33ca071c01d1961037615f80e2815309040544073803a04ea024c11b01e600d4639801d18d201cc4908c6d00922e4c20f83bb094e12c40d54049803a31a46358073124231b4024807f00120f8c5de817b17f604d401184b3051e308c24a80dd03ee09e2039cc691276146c0398c7482f701244908c6d026a0a3c15f857082cb107c3d9411b803a03cc03f803518c20efc5c9841f177a06e463740f3806a3192054c45f0a1a087c1ff4035815200d4660404b82de120a018c57709a600c434e84d907aa165402540a981e602a401a816502fe325c37a83ef062e04bc37782130aee129c675801d02f6125420c84eb18760f5408d816f08fa064c271892708a505fe6718ceb001e0fbc1e484a70e1e33a41de824d182102a601a80a9198105b62598748815300d40b2816d015203cc00e807f077e05fc2588c9719d600340038ce30aa20eec1478135138505fe01a81650b8a30ec00e807f077e2e7c6748c97001a001c0bf8ce50ebe129c2598c11057e1ada0bfc971026a30440b8c28f094502a60b6803502ca02a40b8803502f700746738ceb1276252c676417181e605b40b2803519d2007403f83bf0b8a338c61d8b9f0cd63394015869d094e00b424a824d09d6204c60840a98c4612c414a80a919d503ce01a80f319cd05b601a8cd082cb00d4093c01d19c100d60938151006904ee5ec81b919e5049e01a801d17b233cc00783ef074606e2053c771182501e610688ba806b01e401a853b02e101e60b2803580f2003409d817b024e007403f8007026a0a3c29d8d6f006a05b415f8759176100d629d8d6f02da05fc2008403006a107c22f80a7174d05fe3b281a482f70534093413b824e01e409d817b0a222f720bdc5110756341209dc53b001a04ec5f683c108022f9c21186f5171104ee1d58cd8824f007403c812717b2007403f800d078233cc43e813a826b1d340e2821d00a501e600e813500f20a040b84165803a330a03cc13502ca05ec0bf831d0b8a14ec0c487310e5e1ecc33e827d095a12a420b86bf0b220dbc03c815a83130c7429d809682ff059409a817b0a76007403f8be502fe32f41df8985175905fe18c809682f700740bd8bd9063a14fc04b417b803a33e204bc403012e056a0b2c01d026a27140b28be90e0e345a0b2cbd5024e059418e815b012e1cc20b2c7071a5504d609a8165029905c60cb8bd282cb14ec288816511c605b65f087071a1505962018497094e00ac682845f17b9053666c83ab17a904d600e8cc3003a32640938135003a01fc6798bd919ea117c445856b027732c41df8ba0826b00746798bd908be154c2b583ff19e22e8420a860f128e32c2093c01d19a500d61e08cbd197632dc18e8034824b1dc4607410b8d8e16f207fc30d1a6503e60108c4681e308341078c90818b004c2f140a39746080c5d34087801a19c2042c60b0b02170c2f2404783620a4c0fc40358d661be2012c1d71b01007600e8025006a032c0518127010a011c26e80ff008f009401a81270146032c00e8047010b13fc07c812b10520b0c08585430311011e0238bdf12b6011e01280350196007406b82bd003a011c01a82c3010a0094051800d14362f942288bd514e629bc5f18bb117a22f8409d80a503da1acc16b84b7097a17ac385823f047a0d1418a85310a6e0eec23882e90249021600e8035004a032c06b8023008e30d449f8c48808f00d40658085004900d601a8bbd006a2f4c0128035008e032427f870d17ca0c7413e82cd09ea05cc2c9815a80ef0f045e84047808e00d426e4047804a01dc01a8bd3006a011c0438bb4808f00d45da803517ca00d4023817e816f007c5af4035804a02dc012801d006a014402380f1018a03fe0118c22818b009401a804700a2007406280f189fe032407c80fd1af604d42a185070dba1474250810501e20c3c3f384e8818b00d400e8025008e041410e80c5004603fc620410580a226b432b837709fa0cda07fc06101af03f415e40c5806a011c66f8cbf19ba0ed461c4047804a014400e81a30a9e184437484130f32055422b83d30aee127a01ac047006a318c63a8c61068631ba023c047006a32ac664893f199d011e02380c5063203e429481ef012a056a062ccbb008e00d44c98cb705c632f2023c035004630d4624893f188500d601281a30a9e03e401a8047000a1044209879907a6127c42f81b708ad011e2a7870d07a20f4c2064035804a153c0d1801d03ea0004002870d0b3a00d40258637038608cc0e24025818a008c00e804701ae009461d40a999d21544671404781520074012804701fe032c1618ce719da1acc0118c3b029a0abc2b440ff808e009407f8ce7198233b41a18105195d052600f8b6c820b009466880c909fe007407c84a10a52129c37a871307761a3c20a8719138503fe02380251876330467685dd063a319a023c01d004a011c0ca822e808f009400e824509fe03240b284a105fa319c253817b19a2330400683c1077632bc37a89c2803b007402380b782da) (ReplayFast.packedGroup 6 0x1f2c1148449007e1b4a0ddc31b0859016e157805b04be039400080050341016e157869d0c7600ac1f481a5065a0c9c0ea822f11f6016c0dd876083ab353c18481d48467094c063825b0d7a08fa077c2a101de0a220b6c2af033a0ebc6a78245046605b212dc32d04c5063e0c781930006061a0c9c2af04b5061e157828b0d32085c1aa81870b6e28b20c7c2af031e003412981c50432064c4a7426985420b6c2ad4263818e098a133c33b0656098e16e828c84bf006c50981a084b71d840e2894f061201aa0c9c1930369095e1dd884f092d045621d808907960d7c08a41938b6e14840c3877a817700344f383ef0a560de40c985230175094e150871c81771bec05d41e3803616620dec01b0ec20abc1d7826703c60e5c07781bd0dcd09360258d38848b0ebc23a8d4e847f0cec1138024837b0ce41cf8339054e06f211ec88109b108ee21d86e101120f2c35184e283771a74015822f11f61f3c0dd863b0a4213842dc826a846b10ec399422f84e2163a0dec3a106a206f20fbc017056607da115c0c104b1052e15680171aa20a2a062c017055a031415c8221050a052c2bd4221802e0acc31f81c2843f1bf4145421180da0972105c2ed08f1052e0a5883883ff199c2cf846883fb1874207839283f70c9401a41f993ce279421d84d50a9a10320fbc13f020107d601a82bc81a3229c3ce80d104ce15fa085c3b3021501a6007806883af279c2274033835200ca068c2bf01a104de060834c80ff007403f406780ce2f1a086c31b0a7218aa033c01d1932019c03cc079193d019e033810d192e01440fd81fe821b0fec08d83ab193d019e0fa8c91021a04dc64b8c9f0482019c64f824103ae32541768505193a01241658b9483af0c040ce8c9d10562e5209bcc9107f607e42828c9d06ca328a086cc91194207dc64b8c9f048207f464a81d7021a019e649806718bd043625882ed03ea0434011813718622d8c005813d1946326c2b1857a83fb328464d87af172a20ac64e808913ca328c34784a70e4d07de65081f7192a0fec471811a83ef047430241f583ee07d464b805103fa07fe64a82ed01420e120fec1f703ea325c0fdc0510b4e171a0fcc035070907de6528c91193e09040528c5e83eb329429c863083e30cc40cc418393ca11ec0f880890742060a0eec0791865058e146830d0cb902266ad848102c500fe01f808883af0bb416540af863a14f43a580af04f906de06082ca80e307341f085de80830014020843d00e210420d5c38b06b9024e049803482bb107c0ae416d8cd20a1a0b1c38304d6356a0a9c4150231048610384ba81bf089c2f94079803a3264090807901be054c1b985cc82a7058c0b640df9932037c090cc97178e117c1d6833e81bf01e40d58bc71922326462f8c09192a048412082ed092e07bc0a9830d073a037a0d5c9e70f5e2f1c6488039048206ac3ef86048357326c5ca8c91193a0794118860b041a23fa0b6c1ab194a05b462f41ab992e17340d5805100f2031c6be860483631ebc3d441ab9922329462f893f178d058e65285390e0e2f1a082c4b30f7101e600e81050c0a00d403c816307fa324c64a8c99024201fc1928b9518be1714618814306ba0e2c3af8c9c82c7181401a810500f232445e38c93192a00e464c8121048201fc1928b9502c6125c0f7875f0a520c343cb8c9c82c70b1c2728047126101e60828605006a003c1f789e70f5e01e4028825907ea275429387d280f300d43d787df1922324c64e8b9500f2317a082c01d1926181401a8c5f194a06ac02880d9020a058c64c816d981205b464a41ab836232640d5816d181106c63d78c0903622f341a18ca8836314f418e8d45172e24fc5c241ab979624fc6534163806a279c12f87af03fa1ea44ea81fb022d04e60af8834826f007c5e3412387f600d2090cc0909663252056c3970159042600a88c6815b0e9416d80ac819b12c43af40838442110c2ba80cd010503de00185a881b301441ca83a104921462057c57902b502b61528288809308342864037806e110c3dd8221021217d2019c0490066007c5f1404980660fec13a804916f100ce01980af118a07341374033815e00cc0ca801f015a2ec2057c0af032a0fec13a804901ee0a4c46288eb04f209ec0d982d5059e0b4c129834114562dec6e281210a721cbc2b088410dfe36543558123095e12ac32481390cee03640b1836281ef00cc0ca83fb04ea01245bd8b5900321662057c1950cda00cc1fd8275009202bc14988c511d609e40d9827b14560b3c16982530682371414180f703ce1dbc19180010b5503de3498b66815f00cc0ca83fb04ea01245ac80ad87f602a600c85ab0235027625889248067027405481ab032a09bc0f38033003e2f7a019c3e1015a17e40e683b9003e12a438d8725098205ac2ea8417068a0a4430682110e1203dc4d780af0066008409b41ab832e02a61fd8275009202745b88b6b032a0fec13a804901522d4420f866b124a1ecc5b984a709622dec0158b768153007403f804d007a1dc45ac409d8152065c0ca81a3032a0fec08d85c5063214ec04b8497080610040f78a73095a12a404e815a834731845e883ab196d065e00f8bd4815302a41fd827500922d52054c3fb04ea01245ba83fb04ea01245b380a90415065600e83fb04ea01244a8417b8e3633ba031c02900c5)))) (q (q (q (ReplayFast.packedGroup 6 0x7408e8bd883a300745ec87af030a2f5a0e7c62304ea06dc5ea812304fa00745ec84b5176200642538bdb16aa29bc5f180330caa245c0338bb50b0e358c10981f7082a0f5c035840107fe23042e8828f092607440e786cb04f6076c2c2427d803a2f640f8c4970a762ef20dbcbe102462d5400e8bd9096209f20c2c5ab177903fe00e8bd917c603fc5eb853b053e14140f8819905f22f745e8818506c903fe00e8bd905da19b450a82cb17a206dc5c38505033203fc5ee429f9ade2f8213ec75117b5090e1218067003a2f64176832516aa041c5ed4243803a2f64176864d009e024a0dbcbe517c22f8c03bc01d17b212c45378a73083201dc03383bb077211c45de84731ade13b42c1852d04a22f6c1a7824280ef00745ec84b108322ed4176807708f22f4c5c380cd07722f745ed823307c22d5203bc2750126000402880771779064600e8bd905da2f7c0c88bd30ece2ed40578bbc832300745ec81910a7a2ef20c8cbdf003a2f6416b8759061a2ec40cc8be109621d245de4175803a2f6429c819102ea2f8400e8bd9036e2ec415f874d117a2f720dbc01d08522f620bac01d12fa2f62059c01d17b214e40ba8be2812700745ec8093020a2ec2049c093003a2f641d98b55016600745ec82ed036e35ec5c3806700e22f44102827989822f6a049c01d01262f620d5c6e1078e0f2c1e781aa84ef0c644c9426f811a30da136c3770b5d0976253802b135107e61ac81f8844b0c0c18381c2843f341c1078ba88423331c1078b9a8137026c5b7405986521c0202bc05700b22452069c25b054502c609e800b080a176c06980b11b5a08420facaa705c106f625384b1005632e20d8cc7118da1d5463a41ab89c627646e3840c8327006c0c981a102aa06f20cbc00f16dd059e00b82ad028f087c2ad410380e2019a07cc50d1885023613a80f9011a30c40cb8c3b188601c461a87af028e2e32046c27503ea040c04682bc820703e400d8275020609245188c34820703e46218c41020630d45128b8d00922ed207ccc3901f206ac61a8167003a30f417680fd056d06ae07c8c39003a30f40cb8c3b035631140468b5d187e1d4425384b313ba2fda0d5cc43187206ac1a18bb4835730ec00e8c3d05da06ac62080cd08f22e320d5cc3b003a30f42588a95153205845c68c471ade11cc1dd85290abe13b42c18415084e104417080010781065e1fd816784ea00d415b40f9987230c400e8c3d05da09d407c81fb171a01c461a8c43028f06345da40f981f200cc61d40f9803a30f413a8071186a2d741768c3f0bf207345fb852f01f1049613a8070820730fc39587351216310a07cc2cb171903a62a885c91181023600e8c3d011a00340228c3905da09640d08c23146630d2072c3350b6a2fea06ccce519ce32bc1e280e881572f7c5ee820317b5029e00e819519c1026e12e8c3c81270bb40504071812601c401a82f2812701c4019803500fb2db400f8bd680e3011c038807d181a1ebc5cd81a904fa331c3b188d9199601144ff8b6880fb01442d3866e80e3011c65f8071181a007449c8cc280e3011c00e82771985011e028804700e2336404d8d0d0b4e02ac5ef827914120ef44b74071808e014404d804700fe01f4682809316ea01c467e404780fa01440538047028e169c112404781b21ebc02881a90ee21dbc60b8b8b008e1d8c02282ea81b3007402881a90b4e03640728c3d0bba0c3432581b10cad039602885a703521dbc1478295024a039420c829f094e14ac50140e5988a0ef45ae40a780fa0144053814700fa029c66e807f1a12024c5bc80e5175603ac07c40e5920a3402053c01d00a2029c6698cf100fe1dbc1498c1301262dbc0388cee814f01443b880e5181e305c081876f00fe0a3c0b38b5903f6029c5c54167981e01c460a40e590f20a540728cdb00fe09b2072c28f053e039402881ab01d609740cb816716a224145b84197832e01c413741ab824a06aa14fc051083213c433285dd05aa19142538529061a194432988250d62190434686de835730e45ae807f0125049601382bc81cb335c03f809316e6041c67d40a78ebe10ac10784a712d617a203ec05100fa00740728cd308fe029a072c01d00a201fc3b78293052a304c67a809316de00740838cee80fb014403e879b0d2a279203ec07d024a1244028877102060394147876e824b0144092805100fe1dc45d88c1f00462fdc0578bfa828f1dc460e409b8ee2306203ec03700a201f40d585bf0136275414f800b07e6051a14fc95904d50a4600f8b76851b007c5a8407d80a211fc03e8bdf19b201fc049896e80fb014423f807d051a0af4049807f18c90a36028847f00fa014412e8285816e2ef203ec285016601f429e8023063a1822142c25d0c0214f418e82d705072f8c00f8b7885032d643218b7684fb1f7c179427785da024c1794083803e2dba01bc03701061a9442e41ab87fa06aa139c9e703061dac26c89e484e325bc5ef426d812609ae5bb801f17c1059e61c825d16d5040e4ac8c1a802300440b3810284c708140f5416782ce0ce2130c1df04e5097e14d88a2847b0ff400d89e707ea13643b6404593ce05e429583ef047a01120e0c215138e0702097c12f001a26b432b871f14220712124c21d135a195c1bb824904c20b12122c73512161caa117c4150e6907560268720807f) (ReplayFast.packedGroup 6 0x33040378c3b122e33aa037c0d919a203542538101182201f40608d6300de04da06ac0d919a2006c67181011822036c660849509d633ac48b8551187624dc147816f1a9e01ac09f80d48203036c66082970d5612d4319827b0a521a3c18686730d1633b206dc0d919a2052460880db192e047c0a28c3b19d212d445c40db81b233440a48c1101b60a6c07dc14519d1036e67180d919a2036c674812d02d62db206dcce301b233440a48c11096a04ca06cc0d9192e338c06d8c11096617e45b68035023e04d206dc0d9192e0bb400b80fb096233a40d080da81f7036464b801719c60bb43a88b6d006a068407d8ce881b700d46718b6d0ea2036464b82ed094e12cc6088017057e0404112806a81b3036c06c8b6c81b7338c1f080db039a1d440b585d709e633a20a2c07d025b0514096803507de19341df86d3192e32bc0908ce4825b2e7c007814513e633841f781790a5615dc253849509d60f543ee812d08a5051600e803519c209d40a28514828f09d401a414587de1f4c0e48cea82530a5417840fb818603ec1ab8c9681f7052466880d916da036e258812881b333ac0b682ed01b6036407d814681b705b401a82ed1876106425384b31822066417c814505c903660b6803505da0ecc67580fb1822036c1dd89c3077e036207dc035015a03ea0b6c03503520bb467484b119c605b461d8ceb0aa20ee4147829b07ae0a240c58c1082db33a423984f119d503ee01a800b027a0ac40cc82f901f604041d884a7084202d42738404829305242b78ce0829303846748ceb0186338c03e80a107de14ac25385510832159c14785011875051e2598c1081bb005c06e411f99c6031c0a3801b023e01f40d0824c828f031c6718cd1028e33a40d08017001a30445b6801d0bf233820a3c12719a2031c67184b102921d445b6800d028d052614781338aa233aa08fc0c70036068408f8ce8825b011c0a48047025a04cc657800f025a09d401185150342339c0c68c968267124416f893b092e129c295807c825b007c01a8b6c81b700746708ce301b633442598759092a0ee420c8529127613ac1eb8c3b07aa08cc0898c9710ee33a206dc275003a338429580db094e106428a40db99c2319c0bc852b0892129c5cf8497083235340af8529127630ec14780db0722156c145813305b60fda094c75119c5047e2b2812919d503fe286804681db007c02340d181a2338206ac2fb0259034620e8cf0816705f45b740778046011e0238bd7013e2f5405981b701a22f94055802b094e01da068c0b317a6027c5ea804717ae05d401980668167027c5ea804717ae00745ec80b317c203444be8be481a3027c5ea80d1176203fc5de40b381a22ec4055804717ae066418680b30a0a2f92068c04717ae00745ec809f17aa12cc0f840ab813e2f545ee804717ae00745ec8511177900c62228030813f011c04f80d5006a2d5400e8bd917a62f6c0688bb117ae24bc03385ad1779027e0688be1176200745ec84b500ef011c13e8bd6808f2f8c0238be500ee06445ea4077808e01dc000809f04e62f7204fc0770036019c001804717ca027c5e8884902422f4a04fc07700322ec400d8067008e2f9400e8bd9013e2f4c04980d517c1027e03b80191762006c03380010ee1024e25a825e80ef2f8c03b8093094e0f2c21d8439008e1db41824093803a2f64023816c80ef00745ec804717ca2f8408f8bb117b612d432a862d03061a42023c01d17b2011c03b8001000a01445de8bd101260f045e981a103c203bc5f1818517c22ec425a8bdb0ac601aa049c077177a013c5c3805117a20014000804717aa024c10083c1038a2f4c14782ad055e2ec44998be0812700740f688bb061a2f4c1b3828b03422ec44d4890e80ef011c00e8bd900ee2e1c505820b17a901de023801d17b2024c5e98be3013e2f541768a1517a202ac5ee81e100b601dc5f040ab88561d7c066820d0bd2129c4a18be0813f027c0234093808e09d40498bd5013f1ccc11a841517ba027c5e8820d0155027e023872b040202aa023c067013e2f4c076804717a103b604f806701da2e1c5e987f7177903b604f804f01261ebc5ea409f803a2f6404f8b87009e1ebc5ea87b90962090c5f0409f97c6019c02a80ed013e2f42076c01d17b20954178830d051e0a2c14380c7059a03b45da4185803a03443ef87af17622f745c38119008a2f8208cc7af0c46236405d806681ab035408c8bdc81ab061406a8bd6830b00745ec89e50112129c34e816d977a1d245f240d5803a2f640b68be501c22ec45ed872f094e14ac5aa819300ce077c0b581cd0c5203520b6c01d17b200ac25381f082332f6c08c801b002a003c0338b8716aa047610784c08233176408e8bd70f5e01145aa818517ca0464033823d02d906163d7804516aa19b40c9811900cd047600e818517b104663d78b87041e09e2068c0d101c2069c5f040d197a62f6c00c8be3023a2f8408c83bd01a22d540338033039a07445eb8b8708761d8c5ee41a797b62f8c08ec019003a2f6408f811d17ae2d540e78bd30186159c033816b051e0a2c5de830d03f9047e00c8be30c462f7c5ed8655023a2d5408f83d7118217440e6860b00ce2f740fc8114823f069c5ee860b03d2071c0e680670426047c6a7411d803a2f641f7811d17ae279c29584d5094e10644408bb4823b)) (q (ReplayFast.packedGroup 6 0x1bc63081e318ea00c4636826518dd00c6055800300b2031c63580c117f60104032803518e605fc0188024818f016403280f880f302ac060807880cb022c05580c100f2031c18880648147011405d4065818e02ac060808b00f20164509800300ca08043958697038a32cc48d8cb5173232dc0e3828f0c8e0f5c1b68d4c80cb031c05580c1011601e402c8a130146032c659806512c1028e5cc822f0145032e05580c1011601e402c8a13019632d403288b6819702ac060808b00f201640658cb71832019603287348197016400184db0406071c20a81c30e6a0f2c14787111235031e05580c1011601e402c8a13172631b46378c6b018e091463040c780b2284c6368c6f041a03fa045c0ab00b20304020808b00a6284c038807d01f622ec5c982f717f5022e02c87af00a501661768cd505da010405580cb192a04446568c65000a000c3388cd7026e337c0608c0f0dea2e740a6806f008e33640af81c1003e2dac09780c70402016402f808b0109044617680cb192a010405580c9024e0c4463240cb808202ac064812705da03046078c650526032c43a8cac81970bb40f3813e818f000c0a081d90de1028e0518ba480cb057c20a806481870aec1c040ab84de01060638077019609d449682ed1872255402080ab000630fc2d5806f0f5e284c5c68c411886083c101841509ad01060618077018e02ac0b782ed187209d42e58955022201bc02087350e562e3420a82011a6904460618077015605540b782750b96255400281110a761aac0a58024818701dc06180c703b9052e0c780030ec202ac0028d9906621f4437340ab82de0bb406180c7019602ac6568c65181e30e40c08cdf19ba052c66b825d0831052e0a58175192906060b782ed015631940618181173a32b4065800306421d2464a89a9055e0fe405f40ab815631cc05580c7184605bc2788185033e12520c2c0c70b3502ae0b780ab142603e607b806e815706040638077186a2e34620820d01f202aa0c0c16f05da031c13a800300ee30e44aa87af009905d62788627092a009425386d5139e0b34329864e81ef14ec07b416f819623f20b6c14d18c905760a58cd6826f32fc09b8c9502ba01bc29e831d02da1bd45ce8d4519ba303c3328017045630e20b6ccad045a02920aec123071104de0a5813682a721ec18682d719b1052e125814b018e04820a5c335197d052632e8046828f0fec13a803516ea03645af414596a2107c200853b16bd04fe13a813780e232b209ac01d032a330a099c017078104b610283a902b9049e0c48cc2823f2dac4928b5080af268c12e805680c3018469e801d18260fec08bc53b023501861fd8061006a259a030c01d1826018408b88df0049045e00e8c130c9a2e2c4c2853b17f502b606380ac822b029c65880d1082a0804609806f008e33cc011845f187a0a7467c88fb004a23346618cef003e2dbc43b823300f1029e0538047004624b41df8082820333cc43e804681f732d465b8b9900fa06cc14982951816009465989050406054c65640318056278c6d1803081d701bc20f84010a76318206ac01f16cd02f6659801d196212d40238023003e30d45b38cbb02fe1544655828f0536031c2ad828b1922003437e40259a16011c148801d19ea31c405e8cdb001e0094026c5ab00dd009605e8cdb19fe003c012804d19721f7c3d780470072341c06a82311202090421a40bd803a33d40128ca1009a32e417680eb00de0c9405e40eb803a33d463880d98a761c1c02340bd9752023e10280fe80a700cc0374025809a32e4023865d0522013465c8053011e01bc023824119b6007467a82ed064a31c45d48319199600944158d06811f013465c80470482117c0768b77024633fc0128dc31a0d0096029801d19ea00940f082331a22097420c8c4480a700940298ccb003a33d400d804d197231c418c85ad00de1ebc5d48d331a0e07e411d4053804a007400d804d0ace31c404780bd00a6311406c806f087606aa06cc01d19ea05444c440538036031c12d82690d7a001c19d818101be10ec029408f804a007467a804d1972341c688892100de1ebc06a80fe804b011c0808d1301d6036466d82ed009a32e400f8b77004a341c047820d064a2ea2047c04d0a1a32e2012c01f16ee12440268cb9011e003401286f70dde07cc3ca85b90b66155206ccd1301b203ae2fd806e81b3006c0268cb9022a14343d780d4809b011c02680d900de007c0918b76809b31c407d8cdb01b201bc00e8cf505da14ec03b8c45130a2ea402680eb0b76306c2148d1281f709ac06c806f003a054467a40db8186052a06cc0fb1942007467a80d919b60bb407e826a81b3342c00e8cf501b2176407d8ca10e6a1ebc06a8415040633fa06ccd0701b6036207dc051023e332c00e8cf51a16036c07d8d13066222c46cc82010472021467f40fb823e332c00e8cf501b6176407d8c1b1a1606a4688893919b61ebc5d4876319fe1fec0e38369022e08e4371411f81f6263460d4101803a33d207dc07100a2030c08040db9a0e124406d8a150306341c24880db01f60144080c0a104d503ee66d849100a226a43dc40db99ea0bb45098cda81b309240388ca081ab2ea46838201043e0834650872b197101f646b820713ad01be09380d919a203ec67180db198201bc64b8223028e2db2037cce301b6) (ReplayFast.packedGroup 6 0xa404380350a5601a4129805301b61aea043c087003600a40378047003e16ac5af4111806a14ac03482530d75014e00d8053000d042667986f51742021c002804710fa01ba043c01d0052006c003804700ee007c61e8b6f00a7012c081803480a300642d540378036001a014c01d00a60144669802917421bd464c803719e233bc0048cf312122dba028c053005201e45d0402980a600a46098051010e2542001c0030259037600180dc8207000c1bf4101800605f2058c003016103f6001864c81f3000c0b340ef800603ba07bc003044103d600181fa81cf000c0b140af800602ba06bc0030595032e00181ca8193000c0904069800601a2063c00307c50316001840e8183000c0a140bb800616ea059c0030ad102ae00181d68147000c07340a180060e4203dc00300f5026600181a08127000c2bd408b8006144a043c0030141021600186bc80eb000c144405f80060a2a014c053006e33c40148c9919e6017c03a8cd30e5608041018cee80eb014c0148c9900be0144001817b0165017e029803719e21054215873519a500a60298c6902be000c029803719e2083c02f88db0ec609646698029032d00de0018053003a31a40428cc3006e2e8402880751932021c669809310f60c340458c1319de35140838529008e2dbc0118411029e1e6461e843f08ca050c19e408b8006014c00e80510115024e001805100a60074012808719a631a401b8ba100ea326449a8c13011702844a840878006014c00e8085198601442dd8272810b014c00e8075024a326203ac01d00a601440438b6f046a334c677871b082a1c54310874080a7000c029808500a2022c2dd8027127201d45fd80a1050901d60018047061a14f43a58749004635bc33d84eb094e056c012868f02e601d4098812b04fe0c2a03ac00300ea2fda029c05300ce01c4001887a8117079c0428021000601446b6800300a216ec029806704e6022c60b80030f5e2e2c6be82eb0ec5022e00180510b7609cc013805300ce022c29e803100061ebc022887b061a011c00f8d4516a1022e0018c6d18de31cc35987af01262e4c012820f013206ca042c053020501fe00b8b5880a7000c0d481e704b2006c020403f807e0404037403f80ce00fc4bd82631961009e00e8011804e33e4008806f00fe31d2013ccdf19f2009c0628c1e804f000c66f8011004e329400b80bb004a011c0d0803512e9009e0558ccf00a60046300801d19f2009c66f8011175a02140608ca4804f0074008802716f601140514027804e1802004c00901910046045801119bd022e04580c68193000c59140c7800611e465240c18156333c0388cbd040a31d413b81ec8157007467c80ab18e902ee00e8cf9002212c405d40ab802202ac01280c5183e066418680c1194a00445d68255197a031c28b806e818f000c12c800b0c0103160088bad01823294259892500de343c02387b9031a014465e40c18c0202160018c75076606a40068085004a068466783c100c1021600180ab064a0212055c4b101550216248893b1add00f600184788023340c008803d0006004400e8cf9064a021201ec75116f50046001801103f61802008c003003a33e42598c1f0962009425382b103320be41ba803d0021016e0f0805a817733e4055cbad1a2a2c04581847309de13b40668d6f07721684238855f0e9e340c3bb82988147028c0458ca4814718040018cf902fa14ac2538d1500961064624409f8006007429581d7008a03d405d408b98ea011c4ba8003008e007467c808b0b5601bc19287df04b2343c65e807d0a19022e0078600810b24ec24b40078006001a03fc1510c0101e6001810880cb1ebc0374061997a0106020802080b3018460b404180ce010402c821d0432086c10a807900fe01bc0858085004a143c032408580060abc11b818680ff000c06b4079800609a413340598006086c023821d00b201446bd800301fa011c00f8b7316a20e9c5ac4059806a01bc05b810b0a1d010603380470082007c02c806f00f2000c07e8b69135a195c136830d05a206fa03cc003135a195c13680fd003a285406289ab16f62d7c4d4874880b301640234065813a2e4a02cc00300b205141bf8025013a2e4c1d58ba680b30fec01a8b51023e02742598025114e2d62020c00303aa019a010c003003a334c65680050042011c02c80710082325202cc003142a337c29e8c648043000c01083250711010607e85f6807f000c02885bb00e100860018cdd004232540388a1502a6337a010c003173a319466a805101fa2dac0108c391aba303c421800319b20074669864b0cae21ec11c8201043a335c09b808519bd001600e8cd302da01ba001c07701560324001800519a6010403f8126800b02ac00180c1019223dc002806f0f5e284c5d08cf1013e007c5b7804502320092002c003008204d2001c041000601640028c63009a01640208005007e324c3d78a1300e23324108809f0a1a32aa01fc0ab00b2010400280c1019200fc03787af013e007c0518b68807f0104002805901ee318a018c6ab0049001602c80050f5e01bc07b8059000a1ebc037811b0062078c63a40318156016400287af018201bc08d803f18da1bd4630892118e500160458003000a019403c80c7172600c43388c6d18de01bc21181b9008d00c602c80c718d62e4c045806500f2))) (q (q (ReplayFast.packedGroup 6 0x16ac2978015173500660018019006632fa00cc0030246238c0128033198a041c5b44007801e001465a8cad037a125a001c007003200bc01d8b8b1756000c012829b096a15445d140038032000c007802f000e2e2c5218a4707f62e8c0168b9d096623bc3ac8495096e0eec1ec8020805b0114016403b80060024003804712ca000c0178019000e00ec0238979009e002408285f68077003c60b800f00122dcc5778aed07f61ebc66b84b311de1d641dd849507b60f7c010c55f0b060b62003c003005e006400380250042010c00280d7173a12c42ff8bab08320f5c5c680b1005b0a340234007800600640108505000d008600780d71749001e17c819906ea0ac40028096800700bc037804d005a001c00180270a7200ec012805103320ac417c8021042d014660c85fb008d00ee026802d00de000c013803b12fa00ba026c3b3009a01e4017805100f200bc037808b01da0064017809b0a4a2d4204dc02f0da6112400a83ef13c6011c013873108be25ba03cc02f001e06a4023806f003e2dcc0a8811a80a30144369844907de011c00f828080a300bc045802500321aac5c5404d80de00bc0d480cf009a187408d404d80de0064017800f0352129c03c80a9182e18a45c5403b80de00bc29c803a800f01bc0168003004e0064017800f08522b7c5708007095e12ac66c87310f66116c22e8430805b00140264021861a01440134019800a032c0168025017a00b40128019004e00bc0658005001e32d4605804d000a010c01084b10e923182016c019019600140078cb5005a302c0cc82b105f20dd404bc3390d4e085a016c02f0196001406d8cb70032009c02a8cbb0d6602cc147816b16ce00b43978d4d00de19640228105004100b600284a7096614ac6564019819600140078cb518c20064012869d0056141401684a71816243c03a4019805e032c002800f196a318465d806d195a024c27c8018812700140fc80bd181501b600280db0caa003c65a80b909620d3c2d088770efa10643dc862d16ce1054605828f186a01b439f408b80de06a408b40658a1a3062021c1f901c2060a017c01d000a32c401780f3174100be00e802f00de00244a8402f803a246400e8cf7005e334c0218025003a003c6788005196233bc04586d3174208142978065038e176c456408b803a0f5c1f788ad1181010e00e802f19a60fec0078cf10352046c0218ba10da60fbc4a84043803a003c678800519620fec1028321004e1c140d2402f803a001465883b30006009c00e83fb000a32c40d4811b12f60292001c01d001e00bc67880790006097400e83fb0352046c00189251742007404981150775000e00e800f19e233bc282802500ee30f40698cf7069e2dbc04d800b027a000c5d080b5140a1574021402f803a01e40d483fb0116025c08d88e30a760094282802e812f0fec00781a9182e02ec08d88e3004a06641868097008d022e1fd81a9022e1d6203cc01d02da334a017c25d092d003e0078207005e011c2868078805f00bc0078207023d019600e8ddb182500be064800f800a01945cc80db001e04745b3400f800a01945cc80db196e182c0d485d9046201f40178cad001e0fbc48089110e4606bc03785cf008a02ac36c892880cb00140178cad003a00146588cb718c2011c1d58064805f0074017806f000a022c658851118c100be0458005005e2e6400480ac811703240458335005e06a45c980e501ae046a045c02f173603d42ec808a807f06a401f40b9803a0014063402f8352001407880b9085606cc1db85e7035e0bbc0e9802f0c2e32da05cc0550bb202e2063c0eb196102e6002807d01fe241406d403f800a013c063803f196a32b4056ccb701b624245b3403f809e031c01f80ad19f62dcc66b83e101ae23bc60b40ad81ae013c063803f015a041460a850316b100fe00e80051962334c6788cef0a062dbc004803f174102b60ae8c64811700146558cc7198a140c5b440898112022c08c80b881170014044819d008a019c023807d011603ec286896e81170484045812500be0cb419d80ad05510496152825b0551022e155808a817306740028089046201144f3803901720982090c0051956047e07f8cc882331d1c37681e5086627a41e340898d3a022207dc005033a03ea084c01d004a016c013407f801a01fa049c1b3012607b206dc0051965036625980588177045c03740a797261d346364093851e0c3402f408781da2dc2026c01d1962068c037401998c2038c60580190099020e18d831f18c501e619a8c6e80e331cc2a88c6a80d3244c33d40518d1e19ea020c01b013100a609e8092800f1cbc037400580d200a4020811b00de001c002853b0eb201a401480410236014403780d918310146014806f00d2010408d8007000a238c0128069010600a4020811b00e2011c037853b03320c3404b4007805201bc020811b00d20144014806f0082046c03480470756001c000808300d200a4020811b00e201e4037801d18322e9c27c8d37004a341416f8599004d001e023808300d200a4020811b00e201e4037853b003a001c05d800f0ab2077c1a9896507562e9c0cd813881070104033406980d2021c20a8047003a05e40414087805201cc0374069805201bc002801d02760074014806f083e029c5d0404180d200740f38029035201040844069803a) (ReplayFast.packedGroup 6 0x160028cd680170c646324005800e00f45ce820d03d6001411640098002001c66b8cd90626011a000c0670012003c00a806f00160044000800d002e004c0828c1716b22e2c215871b18290046003801500de002c00880190782095c636875f1725006600384a7096612c401283c1007a001406e8bfa80230054037800b0022006425880250132318a00cc06f0032026466382570ebe2e6a00cc06f004a0cbc24b84950b0617fc2d082570a1211c42af802105c10046003803d008e004400c8cc700923322008c01d0016078404c80251352168400584970a5210543df801f092a004428485fe803f10942138ba48023002c24b8529008e007c29a852d092a008c20a87bf00420cbc128872d081a119400883e70bfd0086576842b1485004600e832f0022091c04886ff0caa0ccc316842b0d1e028c5cd4015803a001c008806f001617640168015092e1254294858307760ee420a84710abe1424206841102260004012832f03ea0f0456d8ccd198a091c32a83488033001c5cd83c11725005600e8005000e078402d84e5010a05840b4802d0776011c01c801518322e2c032824100ba211200ac01d02c200b41dd8415008e078402d84e5010a05a43ac8105003e14a400080a101de08fc11380df00ae2d42007c01d00ce00240088015001e002c01680190c3a051c00f8bbc8033318c29d84971ade129c010401580ce0024005801500b2036426f861d18d900560338009001e002c00a8025114e08040038017003231b41e08cc68033001c0f58511083a17f4637400f83c2003c0058015004a03f406c810b0775005647188df18d9003e00e800b002217640f0810900b626a44718071051e0274053400b803a004400580ed003a2dbc01a806f00e60344119891880170074008801d12a20074005803d1741002e00e8c69000e0074006800b0782330a005c007003a011c6798049004633c41198c3c8013019c005801d001e001c00e800900de00546098019198602640128c69063e22ac0f681ef007a2e8402e8047012a055a00cc007003a0f046344015800e007400b8c69017e080400a86af1985005609980068017019c0058007002e011c00a831b0d5a0d0c1478c6f0e9203143a54015802e011c00a802509621d2463182ad004603e40038c4307f2143200ac007002e229c04c82010a1a3322005c00b0e922fec47783d7000e1254275874907aa011c22c8c73073631ba005c01d00ce12cc36484b100162e2c5438a83002a303404c80ed00fd0056003831b0d5a132c30a81ed05d2093c1b582091b65002e003801301fa30341e08bfa801300740038009001605942148b8b00261cbc364809903763032005c007003a002c66181bb001f00344a8400b803a00241fd866d001613944d48c690ab224ec4c28401174203441148115123d002e0038005003a0abc02f830d12f607ba004c007003a00241fd866d18d224ec0d6831f017e105403480d08013001c06785390f6634f420f8009014e0afc1568025021a318a004c0070a720c7c471802a800f00140238009000e2e6407a80d4800f0074071800f001232ac023800b000e0ecc00180550046007c61a8b67018231840578061002a009415a81b50186006460581710d3d006615f8028802b001c05c80e3008e008c61a801f16ce015406680bd0bfe32d460583d70161002600780470016038c0038099004a12c40048b990172036c06683b9004602f43a88cb507ae30d460580b116cd0026003800f0016026401280e301da2d9c0048c6111c601ba007c00300cd002e001800f002e002c4d0400f8006324400680e3000e036c60585f916cd001e00e8cb1195a036c0038077186a003c02380150f5e011406a4015803a014c06a400f803a01dc61a8037003600940258b67001e1a5c6a78201051e32ec0748551094e358c20a807b00c62e62007c01d00ee30d40078cab004a00dc02581c71976006c0bf88c101d2302c1eb828f062e0ebc035807b01ed003e00e80370096009400d8cbb001e09a4035400f851e0ab42a884b51815001e6488003803a000c00280071962330c6348319029233ca003c00f0352001c00c802f002a046c636843b02f20a12017c019000e19b4001800f000a06a46638cab18c6020c29e802f04aa2e6a017c01d000a0b2407a897916d215640ef89ff119500660038003001e001400c8cbf1956318c041853d03da35bc24b8205096600ae0ac81770cf500660038005003231846378343008d00660038015863a14f40ad874b021e02bc04640078006003c0028027002a01bc00c8007196a331c636831903da00fc03e4007804e006400a806f0006001c65f8003000a32ac664802b004a12c412b808f173500ae01584a7092e125404083b8800f009c00c801500de0014017803315ae2b4c6568007037a171412b83b9077614a429a852d092a2e642848415084e1034048811300da0092019c3191a8e0094015869d094e07b41008205093217d46bb8b9c805f009c00c801518ca2aa4553858d005b129c25880218056009200cc01500de000c007800503520224012801918c631b4630897902522e4a00cc1a901120094001800f000a006465a888b198d00660d48089004a00646a38319012500664bc8003000a32ac5cd820502410056001800503520fec08d8019006632ac0918b6913fe)) (q (ReplayFast.packedGroup 3 0x8041d78697051e071c07482828013001c0028047001225bc12081ef063202da004c0410581001600e8005006a014c2b38110800b001c29581790aee105408083ef0f5e1f7c2038409008a027c1ea83af03fe080401380bf036100060338001000a319400e8009001632fc07e874d055a303c0b0806f19a614ec006400b80121d34147800b04f5003600e803119a500260038009197e002c0a48cd880130074004802519aa2e7466e8655001a337c04281e118ca05a4607825d09ca35340af828f10d20bfc03a400d99aa337466c86b3062a0b3400380e7008d00260818388800b00040338009000a01ba005c00b000d) (ReplayFast.packedGroup 0 0xc0338001000a00240128271010e001c023801b0a1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29302 : (runProg 6 (evenMask 217) (s29302,get4 s29302 0) p29302).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h19 h50 h51 h53 h57 h71 h77 h99 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u19 := negOk (f:=f) (i:=19) (fun eq => h19 ((cell (p:=z) (x:=18) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u115 (R u113 (R u99 Z2604 99) 113) 115)
  have u119 := (R u115 (R u113 (R u99 Z2613 99) 113) 115)
  have u123 := (R u115 (R u113 (R u99 Z2615 99) 113) 115)
  have u83 := (R u115 (R u113 (R u99 Z2617 99) 113) 115)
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
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s29302 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4992,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,Z5852,Z1095,Z1095⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z7194 u77 77),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,⟨⟨Z295,Z5221,Z295,Z295⟩,⟨Z1286,(R Z6168 u71 71),Z1286,Z1286⟩,⟨(R u112 Z2064 112),(R Z7443 u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3141⟩,⟨⟨Z509,Z5428,Z509,Z509⟩,⟨(R u96 Z1450 96),(R (R Z6445 u19 19) u83 83),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u99 Z2233 99),(R (R (R (R Z7621 u19 19) u83 83) u116 116) u123 123),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3512⟩,⟨⟨Z742,Z5649,Z742,Z742⟩,⟨(R u96 Z1605 96),(R Z6863 u116 116),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2390 112),Z4741⟩⟩,⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5045,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1131,Z5942,Z1131,Z1131⟩,⟨Z1932,(R (R Z7279 u116 116) u119 119),Z1932,Z1932⟩,(R Z2892 u116 116)⟩,⟨⟨Z356,Z5287,Z356,Z356⟩,⟨Z1335,Z6284,Z1335,Z1335⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R Z7498 u19 19) u83 83),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3191⟩,⟨⟨Z550,Z5493,Z550,Z550⟩,⟨Z1489,(R Z6564 u123 123),Z1489,Z1489⟩,⟨(R u112 Z2280 112),(R Z7727 u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3617⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5724,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1649 96),(R (R Z6964 u19 19) u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2434 112),Z4789⟩⟩,⟨⟨⟨Z187,Z5101,Z187,Z187⟩,⟨Z1164,Z6048,Z1164,Z1164⟩,⟨Z1959,(R (R Z7327 u19 19) u83 83),Z1959,Z1959⟩,(R Z2998 u114 114)⟩,⟨⟨(R u65 Z434 65),Z5357,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1354,(R (R Z6336 u77 77) u119 119),Z1354,Z1354⟩,⟨Z2162,(R (R Z7580 u19 19) u83 83),Z2162,Z2162⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z599,Z5539,Z599,Z599⟩,⟨(R u32 Z1521 32),(R Z6672 u116 116),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2319,Z3719⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5777,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1753,(R (R Z7075 u71 71) u77 77),Z1753,Z1753⟩,(R u112 Z2482 112),Z4851⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5167,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1232 96),(R Z6104 u71 71),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2002 u35 35),(R (R (R Z7411 u19 19) u77 77) u83 83),(R Z2002 u35 35),(R Z2002 u35 35)⟩,Z3075⟩,⟨⟨Z486,Z5395,Z486,Z486⟩,⟨(R Z1409 u123 123),(R (R Z6411 u19 19) u83 83),(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨Z2184,(R (R Z7605 u19 19) u83 83),Z2184,Z2184⟩,Z3394⟩,⟨⟨Z694,Z5573,Z694,Z694⟩,⟨(R u96 Z1561 96),(R (R Z6787 u77 77) u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2351 48),Z3859⟩,⟨⟨(R (R Z1039 u83 83) u116 116),Z5824,(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨Z1834,(R (R (R Z7104 u19 19) u71 71) u83 83),Z1834,Z1834⟩,Z2754,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5013,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1103,Z5859,Z1103,Z1103⟩,⟨Z1906,(R (R Z7202 u19 19) u83 83),Z1906,Z1906⟩,Z2840⟩,⟨⟨Z299,Z5230,Z299,Z299⟩,⟨(R (R Z1304 u81 81) u121 121),(R (R Z6184 u19 19) u83 83),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u112 Z2071 112),(R (R Z7466 u77 77) u123 123),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3155 u117 117)⟩,⟨⟨Z518,Z5455,Z518,Z518⟩,⟨(R u96 Z1457 96),(R Z6472 u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2247 48),(R (R (R Z7625 u19 19) u83 83) u123 123),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3533⟩,⟨⟨Z746,Z5669,Z746,Z746⟩,⟨(R u32 Z1629 32),(R Z6891 u71 71),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u48 Z2405 48),Z4752⟩⟩,⟨⟨⟨(R u3 Z147 3),Z5061,(R u3 Z147 3),(R u3 Z147 3)⟩,⟨Z1140,(R (R Z5978 u19 19) u83 83),Z1140,Z1140⟩,⟨Z1941,(R Z7299 u77 77),Z1941,Z1941⟩,Z2962⟩,⟨⟨Z365,Z5302,Z365,Z365⟩,⟨Z1339,(R (R (R Z6299 u19 19) u77 77) u83 83),Z1339,Z1339⟩,⟨Z2138,Z7505,Z2138,Z2138⟩,Z3206⟩,⟨⟨(R Z559 u67 67),Z5503,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1501,(R Z6616 u119 119),Z1501,Z1501⟩,⟨Z2295,(R Z7763 u119 119),Z2295,Z2295⟩,Z3653⟩,⟨⟨Z883,Z5749,Z883,Z883⟩,⟨(R u96 Z1654 96),(R (R Z6968 u19 19) u83 83),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u48 Z2462 48),Z4798⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5111,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R Z6052 u19 19) u83 83),(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R (R Z1199 u71 71) u83 83) u119 119)⟩,⟨Z1969,(R (R Z7331 u19 19) u83 83),Z1969,Z1969⟩,Z3018⟩,⟨⟨(R u65 Z447 65),Z5363,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1358,(R (R Z6349 u19 19) u83 83),Z1358,Z1358⟩,⟨Z2168,(R (R (R Z7584 u19 19) u83 83) u119 119),Z2168,Z2168⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z614,Z5544,Z614,Z614⟩,⟨(R u32 Z1533 32),Z6688,(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2332,Z3759⟩,⟨⟨Z1002,Z5784,Z1002,Z1002⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z7083 u71 71),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,Z2645,Z4864⟩⟩,⟨⟨⟨Z276,Z5175,Z276,Z276⟩,⟨(R u96 Z1241 96),(R (R Z6112 u71 71) u77 77),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2032 48),(R (R (R Z7416 u19 19) u77 77) u83 83),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3101 u123 123)⟩,⟨⟨Z492,Z5404,Z492,Z492⟩,⟨(R u32 Z1414 32),(R (R Z6424 u19 19) u83 83),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2188,(R (R Z7609 u19 19) u83 83),Z2188,Z2188⟩,Z3433⟩,⟨⟨(R Z718 u77 77),Z5580,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u32 Z1576 32),(R (R Z6807 u19 19) u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2362 48),Z3863⟩,⟨⟨Z1044,Z5830,Z1044,Z1044⟩,⟨Z1844,(R Z7118 u71 71),Z1844,Z1844⟩,(R (R (R Z2759 u50 50) u53 53) u182 182),Z4914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5019,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1119,Z5865,Z1119,Z1119⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z7219 u19 19) u83 83),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,Z2853⟩,⟨⟨Z309,Z5255,Z309,Z309⟩,⟨Z1309,Z6224,Z1309,Z1309⟩,⟨Z2083,(R (R Z7489 u19 19) u83 83),Z2083,Z2083⟩,Z3163⟩,⟨⟨Z531,Z5469,Z531,Z531⟩,⟨Z1472,Z6516,Z1472,Z1472⟩,⟨(R u48 Z2255 48),(R (R (R Z7630 u19 19) u83 83) u123 123),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3569⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z5692,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R u32 Z1640 32),(R Z6930 u123 123),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u48 Z2409 48),Z4767⟩⟩,⟨⟨⟨Z161,Z5081,Z161,Z161⟩,⟨Z1144,Z6012,Z1144,Z1144⟩,⟨Z1950,(R (R Z7307 u19 19) u83 83),Z1950,Z1950⟩,(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨⟨Z378,Z5312,Z378,Z378⟩,⟨Z1343,(R Z6312 u77 77),Z1343,Z1343⟩,⟨Z2144,(R (R Z7571 u19 19) u83 83),Z2144,Z2144⟩,Z3211⟩,⟨⟨(R Z564 u67 67),Z5514,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1510,(R Z6624 u123 123),Z1510,Z1510⟩,Z2305,Z3660⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5761,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1658 96),(R (R (R Z7040 u19 19) u71 71) u83 83),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2473 112),Z4816⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5149,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1209 32),Z6064,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1973,(R Z7349 u119 119),Z1973,Z1973⟩,(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,⟨⟨Z471,Z5376,Z471,Z471⟩,⟨Z1370,Z6384,Z1370,Z1370⟩,⟨Z2172,(R (R Z7589 u19 19) u83 83),Z2172,Z2172⟩,Z3333⟩,⟨⟨Z622,Z5551,Z622,Z622⟩,⟨(R u96 Z1547 96),(R (R Z6718 u19 19) u83 83),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2342,Z3763⟩,⟨⟨Z1009,Z5792,Z1009,Z1009⟩,⟨(R u115 (R u99 Z1799 99) 115),(R (R (R Z7095 u19 19) u71 71) u83 83),(R u115 (R u99 Z1799 99) 115),(R u115 (R u99 Z1799 99) 115)⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z4878⟩⟩,⟨⟨⟨Z283,Z5186,Z283,Z283⟩,⟨(R u96 Z1247 96),(R (R (R Z6118 u19 19) u71 71) u83 83),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2041 48),(R (R (R Z7420 u19 19) u77 77) u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3109⟩,⟨⟨Z499,Z5409,Z499,Z499⟩,⟨(R u32 Z1426 32),(R (R Z6432 u19 19) u83 83),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2205,(R (R Z7613 u19 19) u83 83),Z2205,Z2205⟩,Z3439⟩,⟨⟨Z723,Z5584,Z723,Z723⟩,⟨(R u32 Z1580 32),(R (R (R Z6812 u19 19) u83 83) u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2376 112),Z3875⟩,⟨⟨Z1070,Z5834,Z1070,Z1070⟩,⟨(R u99 Z1851 99),(R Z7155 u71 71),(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R (R Z2782 u114 114) u117 117),Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5036,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1126,Z5871,Z1126,Z1126⟩,⟨Z1927,(R (R (R Z7223 u19 19) u83 83) u119 119),Z1927,Z1927⟩,Z2882⟩,⟨⟨(R u3 Z319 3),Z5269,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨Z1325,(R (R Z6243 u19 19) u83 83),Z1325,Z1325⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z7494 u19 19) u83 83),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z3182⟩,⟨⟨Z542,Z5483,Z542,Z542⟩,⟨Z1483,Z6532,Z1483,Z1483⟩,⟨(R u112 Z2273 112),Z7705,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3591⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5702,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1645 96),(R (R Z6959 u19 19) u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2430 112),Z4779⟩⟩,⟨⟨⟨Z183,Z5087,Z183,Z183⟩,⟨Z1148,Z6036,Z1148,Z1148⟩,⟨Z1955,(R (R Z7322 u19 19) u83 83),Z1955,Z1955⟩,(R (R Z2993 u114 114) u121 121)⟩,⟨⟨(R Z401 u71 71),Z5336,(R Z401 u71 71),(R Z401 u71 71)⟩,⟨Z1350,(R Z6321 u77 77),Z1350,Z1350⟩,⟨Z2153,(R (R Z7575 u19 19) u83 83),Z2153,Z2153⟩,(R Z3260 u123 123)⟩,⟨⟨Z590,Z5533,Z590,Z590⟩,⟨(R Z1516 u77 77),Z6644,(R Z1516 u77 77),(R Z1516 u77 77)⟩,Z2312,Z3707⟩,⟨⟨Z923,Z5770,Z923,Z923⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z7057 u71 71),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2478 112),Z4821⟩⟩,⟨⟨⟨Z262,Z5155,Z262,Z262⟩,⟨(R u32 Z1218 32),Z6084,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1977,Z7370,Z1977,Z1977⟩,Z3061⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5389,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R Z1385 u19 19),(R (R Z6404 u19 19) u83 83),(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2179,(R (R (R Z7593 u19 19) u83 83) u119 119),Z2179,Z2179⟩,Z3340⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5563,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1557 96),(R (R Z6751 u19 19) u83 83),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R Z2346 u77 77),Z3829⟩,⟨⟨Z1029,Z5813,Z1029,Z1029⟩,⟨Z1830,(R (R (R Z7100 u19 19) u71 71) u83 83),Z1830,Z1830⟩,Z2734,Z4897⟩⟩,⟨⟨⟨Z289,Z5192,Z289,Z289⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z6152 u71 71),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2048 48),(R Z7436 u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,⟨⟨Z505,Z5416,Z505,Z505⟩,⟨(R u96 Z1440 96),(R (R Z6437 u19 19) u83 83),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u99 Z2224 99),(R (R Z7617 u19 19) u83 83),(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3456⟩,⟨⟨Z737,Z5597,Z737,Z737⟩,⟨(R u96 Z1601 96),(R (R (R Z6816 u19 19) u83 83) u123 123),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2386 112),Z3879⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5841,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R Z1870 u116 116),Z7176,(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2795,Z4940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4994,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1099,Z5856,Z1099,Z1099⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z7196 u77 77) u116 116),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,⟨⟨Z296,Z5225,Z296,Z296⟩,⟨Z1292,(R (R Z6181 u19 19) u83 83),Z1292,Z1292⟩,⟨(R u112 Z2065 112),(R (R Z7449 u77 77) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3147⟩,⟨⟨Z510,Z5429,Z510,Z510⟩,⟨(R u96 Z1451 96),(R (R Z6447 u19 19) u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2238 u123 123),(R (R (R Z7622 u19 19) u83 83) u116 116),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3515⟩,⟨⟨Z743,Z5651,Z743,Z743⟩,⟨(R u96 Z1607 96),(R Z6878 u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u48 Z2402 48),Z4743⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5052,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1134,Z5956,Z1134,Z1134⟩,⟨Z1934,(R (R (R Z7294 u19 19) u77 77) u83 83),Z1934,Z1934⟩,Z2946⟩,⟨⟨Z357,Z5288,Z357,Z357⟩,⟨Z1336,(R Z6286 u123 123),Z1336,Z1336⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R (R Z7499 u19 19) u83 83) u123 123),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3192⟩,⟨⟨Z551,Z5497,Z551,Z551⟩,⟨Z1490,Z6604,Z1490,Z1490⟩,⟨(R u112 Z2281 112),Z7741,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3619⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5727,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1651 96),(R (R (R Z6965 u19 19) u83 83) u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2435 112),Z4791⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5107,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R Z1195 u71 71) u83 83),(R (R Z6049 u19 19) u83 83),(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,⟨Z1960,(R (R (R Z7328 u19 19) u83 83) u119 119),Z1960,Z1960⟩,Z3005⟩,⟨⟨(R u65 Z440 65),Z5359,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,(R Z6340 u77 77),Z1355,Z1355⟩,⟨Z2164,(R (R Z7581 u19 19) u83 83),Z2164,Z2164⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z600,Z5540,Z600,Z600⟩,⟨(R u32 Z1523 32),(R Z6676 u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2326,Z3733⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5778,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1756,(R (R (R Z7076 u71 71) u77 77) u116 116),Z1756,Z1756⟩,(R u112 Z2484 112),Z4860⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5168,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1235 96),(R Z6106 u71 71),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u99 Z2004 99),(R (R (R Z7412 u19 19) u77 77) u83 83),(R u99 Z2004 99),(R u99 Z2004 99)⟩,Z3077⟩,⟨⟨Z488,Z5396,Z488,Z488⟩,⟨(R (R Z1410 u83 83) u123 123),(R (R Z6418 u19 19) u83 83),(R (R Z1410 u83 83) u123 123),(R (R Z1410 u83 83) u123 123)⟩,⟨Z2185,(R (R (R Z7606 u19 19) u83 83) u116 116),Z2185,Z2185⟩,Z3395⟩,⟨⟨Z695,Z5574,Z695,Z695⟩,⟨(R u32 Z1573 32),(R (R Z6793 u19 19) u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2359 48),Z3860⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z5825,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R Z1839 u35 35),(R (R (R (R Z7105 u19 19) u71 71) u83 83) u123 123),(R Z1839 u35 35),(R Z1839 u35 35)⟩,(R (R (R Z2755 u50 50) u53 53) u182 182),Z4904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5014,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1104,Z5861,Z1104,Z1104⟩,⟨Z1912,(R (R Z7215 u19 19) u83 83),Z1912,Z1912⟩,Z2841⟩,⟨⟨(R u3 Z306 3),Z5231,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨(R (R Z1305 u81 81) u121 121),Z6205,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u112 Z2073 112),(R (R Z7470 u77 77) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨Z519,Z5459,Z519,Z519⟩,⟨(R u96 Z1458 96),Z6476,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2248 48),(R (R (R Z7627 u19 19) u83 83) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3563⟩,⟨⟨Z747,Z5671,Z747,Z747⟩,⟨(R u32 Z1632 32),(R (R Z6904 u19 19) u83 83),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u48 Z2406 48),Z4758⟩⟩,⟨⟨⟨Z158,Z5072,Z158,Z158⟩,⟨Z1141,(R (R Z5979 u19 19) u83 83),Z1141,Z1141⟩,⟨Z1943,(R (R Z7301 u77 77) u116 116),Z1943,Z1943⟩,Z2965⟩,⟨⟨Z366,Z5306,Z366,Z366⟩,⟨Z1340,(R (R (R Z6300 u19 19) u77 77) u83 83),Z1340,Z1340⟩,⟨Z2140,(R (R Z7567 u19 19) u83 83),Z2140,Z2140⟩,Z3207⟩,⟨⟨(R Z560 u67 67),Z5505,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1503,Z6620,Z1503,Z1503⟩,⟨Z2300,(R Z7765 u119 119),Z2300,Z2300⟩,Z3654⟩,⟨⟨Z894,Z5751,Z894,Z894⟩,⟨(R u96 Z1655 96),(R (R (R Z6969 u19 19) u83 83) u123 123),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u48 Z2465 48),Z4802⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5114,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R (R Z1200 u71 71) u83 83) u119 119),Z6056,(R (R (R Z1200 u71 71) u83 83) u119 119),(R (R (R Z1200 u71 71) u83 83) u119 119)⟩,⟨Z1970,Z7336,Z1970,Z1970⟩,(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,⟨⟨(R u65 Z452 65),Z5368,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1359,(R (R Z6351 u19 19) u83 83),Z1359,Z1359⟩,⟨Z2169,(R (R Z7585 u19 19) u83 83),Z2169,Z2169⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z616,Z5545,Z616,Z616⟩,⟨(R u32 Z1534 32),(R (R Z6696 u119 119) u123 123),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2333,Z3760⟩,⟨⟨Z1004,Z5785,Z1004,Z1004⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z7085 u71 71),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,Z2646,Z4868⟩⟩,⟨⟨⟨Z277,Z5179,Z277,Z277⟩,⟨(R u96 Z1242 96),(R Z6114 u71 71),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2035 48),(R (R (R (R Z7417 u19 19) u77 77) u83 83) u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨Z495,Z5405,Z495,Z495⟩,⟨(R u32 Z1419 32),(R (R (R Z6428 u19 19) u83 83) u116 116),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2189,(R (R (R Z7610 u19 19) u83 83) u123 123),Z2189,Z2189⟩,Z3434⟩,⟨⟨(R Z719 u77 77),Z5581,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u32 Z1577 32),(R (R Z6808 u19 19) u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2363 48),Z3864⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5831,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u99 Z1845 99),(R Z7121 u71 71),(R u99 Z1845 99),(R u99 Z1845 99)⟩,Z2774,Z4915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5028,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1121,Z5867,Z1121,Z1121⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z7220 u19 19) u83 83),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z2864⟩,⟨⟨Z310,Z5256,Z310,Z310⟩,⟨Z1315,(R Z6228 u123 123),Z1315,Z1315⟩,⟨Z2084,(R (R Z7490 u19 19) u83 83),Z2084,Z2084⟩,Z3179⟩,⟨⟨(R (R Z535 u9 9) u139 139),Z5473,(R (R Z535 u9 9) u139 139),(R (R Z535 u9 9) u139 139)⟩,⟨Z1474,(R Z6517 u119 119),Z1474,Z1474⟩,⟨(R u48 Z2259 48),(R (R Z7631 u19 19) u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3572⟩,⟨⟨(R Z773 u77 77),Z5694,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u32 Z1642 32),(R (R (R Z6933 u19 19) u77 77) u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u48 Z2410 48),Z4774⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u132 132),Z5082,(R (R Z167 u2 2) u132 132),(R (R Z167 u2 2) u132 132)⟩,⟨Z1145,Z6020,Z1145,Z1145⟩,⟨Z1951,(R Z7316 u119 119),Z1951,Z1951⟩,(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,⟨⟨Z379,Z5330,Z379,Z379⟩,⟨Z1347,(R Z6317 u77 77),Z1347,Z1347⟩,⟨Z2145,(R (R (R Z7572 u19 19) u83 83) u116 116),Z2145,Z2145⟩,Z3222⟩,⟨⟨Z565,Z5521,Z565,Z565⟩,⟨(R Z1513 u77 77),Z6628,(R Z1513 u77 77),(R Z1513 u77 77)⟩,Z2306,Z3672⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5764,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1712,(R (R Z7053 u71 71) u77 77),Z1712,Z1712⟩,(R u112 Z2474 112),Z4817⟩⟩,⟨⟨⟨(R (R Z244 u71 71) u77 77),Z5150,(R (R Z244 u71 71) u77 77),(R (R Z244 u71 71) u77 77)⟩,⟨(R u32 Z1212 32),Z6072,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1974,Z7350,Z1974,Z1974⟩,Z3052⟩,⟨⟨Z472,Z5378,Z472,Z472⟩,⟨Z1373,(R (R Z6401 u19 19) u83 83),Z1373,Z1373⟩,⟨Z2176,(R (R Z7590 u19 19) u83 83),Z2176,Z2176⟩,Z3335⟩,⟨⟨Z628,Z5560,Z628,Z628⟩,⟨(R u96 Z1548 96),(R Z6727 u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R Z2343 u77 77),Z3764⟩,⟨⟨(R Z1014 u19 19),Z5794,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨(R u115 (R u99 Z1808 99) 115),(R (R (R Z7096 u19 19) u71 71) u83 83),(R u115 (R u99 Z1808 99) 115),(R u115 (R u99 Z1808 99) 115)⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z4879⟩⟩,⟨⟨⟨Z285,Z5188,Z285,Z285⟩,⟨Z1250,(R (R (R Z6119 u19 19) u71 71) u83 83),Z1250,Z1250⟩,⟨(R u48 Z2044 48),(R (R (R (R Z7421 u19 19) u77 77) u83 83) u123 123),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3115⟩,⟨⟨Z500,Z5411,Z500,Z500⟩,⟨(R u32 Z1430 32),(R (R (R Z6433 u19 19) u83 83) u119 119),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2208,(R (R (R Z7614 u19 19) u83 83) u119 119),Z2208,Z2208⟩,Z3451⟩,⟨⟨Z724,Z5585,Z724,Z724⟩,⟨(R u32 Z1581 32),(R (R Z6813 u19 19) u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2377 112),Z3876⟩,⟨⟨Z1071,Z5836,Z1071,Z1071⟩,⟨(R u99 Z1853 99),(R (R Z7172 u71 71) u123 123),(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R (R Z2783 u114 114) u117 117),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5038,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,Z5872,Z1127,Z1127⟩,⟨Z1929,(R (R Z7224 u19 19) u83 83),Z1929,Z1929⟩,(R (R Z2887 u116 116) u119 119)⟩,⟨⟨Z320,Z5270,Z320,Z320⟩,⟨Z1327,(R (R Z6244 u19 19) u83 83),Z1327,Z1327⟩,⟨Z2110,(R (R (R Z7495 u19 19) u83 83) u116 116),Z2110,Z2110⟩,Z3184⟩,⟨⟨Z544,Z5487,Z544,Z544⟩,⟨Z1484,(R Z6548 u116 116),Z1484,Z1484⟩,⟨(R u112 Z2274 112),Z7711,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3614⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5704,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1646 96),(R (R Z6960 u19 19) u83 83),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2431 112),Z4783⟩⟩,⟨⟨⟨Z184,Z5091,Z184,Z184⟩,⟨Z1151,Z6040,Z1151,Z1151⟩,⟨Z1956,(R (R Z7324 u19 19) u83 83),Z1956,Z1956⟩,(R (R Z2994 u114 114) u121 121)⟩,⟨⟨(R Z403 u71 71),Z5337,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨Z1351,(R Z6324 u77 77),Z1351,Z1351⟩,⟨Z2154,(R (R (R Z7576 u19 19) u83 83) u123 123),Z2154,Z2154⟩,(R (R Z3262 u119 119) u123 123)⟩,⟨⟨Z591,Z5534,Z591,Z591⟩,⟨(R Z1517 u77 77),(R Z6656 u116 116),(R Z1517 u77 77),(R Z1517 u77 77)⟩,Z2313,Z3708⟩,⟨⟨Z926,Z5772,Z926,Z926⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z7061 u71 71),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2479 112),Z4822⟩⟩,⟨⟨⟨Z263,Z5158,Z263,Z263⟩,⟨(R u32 Z1219 32),(R Z6088 u119 119),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1980,(R Z7379 u119 119),Z1980,Z1980⟩,Z3066⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5391,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1389,(R (R Z6405 u19 19) u83 83),Z1389,Z1389⟩,⟨Z2180,(R (R Z7594 u19 19) u83 83),Z2180,Z2180⟩,Z3341⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5564,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1558 96),(R Z6764 u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R Z2347 u77 77),Z3830⟩,⟨⟨(R Z1036 u83 83),Z5815,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1831,(R (R (R (R Z7101 u19 19) u71 71) u83 83) u116 116),Z1831,Z1831⟩,Z2748,Z4899⟩⟩,⟨⟨⟨Z292,Z5196,Z292,Z292⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R Z6156 u71 71) u119 119),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2050 48),(R (R Z7438 u77 77) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨Z506,Z5417,Z506,Z506⟩,⟨(R u96 Z1444 96),(R (R Z6440 u19 19) u83 83),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u99 Z2226 99),(R (R (R Z7618 u19 19) u83 83) u116 116),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3460⟩,⟨⟨Z738,Z5624,Z738,Z738⟩,⟨(R u96 Z1602 96),(R (R Z6817 u19 19) u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2387 112),Z3880⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z5842,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1871,(R (R (R Z7189 u19 19) u77 77) u83 83),Z1871,Z1871⟩,Z2796,Z4941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5000,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,Z5857,Z1101,Z1101⟩,⟨Z1899,(R (R Z7200 u77 77) u123 123),Z1899,Z1899⟩,(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,⟨⟨Z297,Z5227,Z297,Z297⟩,⟨(R Z1301 u81 81),(R (R Z6182 u19 19) u83 83),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u112 Z2067 112),(R (R Z7462 u77 77) u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨Z511,Z5430,Z511,Z511⟩,⟨(R u96 Z1452 96),(R (R Z6448 u19 19) u83 83),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2242,(R (R (R Z7623 u19 19) u83 83) u119 119),Z2242,Z2242⟩,Z3528⟩,⟨⟨Z744,Z5652,Z744,Z744⟩,⟨(R u96 Z1608 96),(R Z6887 u71 71),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u48 Z2403 48),Z4745⟩⟩,⟨⟨⟨(R (R (R u3 Z113 3) u19 19) u35 35),Z5053,(R (R (R u3 Z113 3) u19 19) u35 35),(R (R (R u3 Z113 3) u19 19) u35 35)⟩,⟨Z1137,Z5964,Z1137,Z1137⟩,⟨Z1936,(R Z7295 u77 77),Z1936,Z1936⟩,Z2958⟩,⟨⟨Z359,Z5291,Z359,Z359⟩,⟨Z1337,(R Z6288 u123 123),Z1337,Z1337⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z7500 u19 19) u83 83),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3201⟩,⟨⟨Z554,Z5501,Z554,Z554⟩,⟨Z1497,(R Z6608 u116 116),Z1497,Z1497⟩,⟨(R u112 Z2285 112),Z7747,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3620⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5730,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1652 96),(R (R Z6966 u19 19) u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2437 112),Z4793⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5108,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R (R Z1197 u71 71) u83 83) u119 119),(R (R Z6050 u19 19) u83 83),(R (R (R Z1197 u71 71) u83 83) u119 119),(R (R (R Z1197 u71 71) u83 83) u119 119)⟩,⟨Z1962,(R (R Z7329 u19 19) u83 83),Z1962,Z1962⟩,Z3006⟩,⟨⟨(R u65 Z441 65),Z5360,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,(R (R Z6344 u77 77) u123 123),Z1356,Z1356⟩,⟨Z2165,(R (R (R Z7582 u19 19) u83 83) u116 116),Z2165,Z2165⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z605,Z5541,Z605,Z605⟩,⟨(R u32 Z1530 32),Z6680,(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2327,Z3735⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5779,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z7079 u71 71) u77 77),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R u112 Z2485 112),Z4861⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5172,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1236 96),(R (R Z6109 u71 71) u77 77),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u99 Z2014 99),(R (R (R Z7413 u19 19) u77 77) u83 83),(R u99 Z2014 99),(R u99 Z2014 99)⟩,Z3078⟩,⟨⟨Z489,Z5397,Z489,Z489⟩,⟨(R (R Z1411 u83 83) u123 123),(R (R Z6420 u19 19) u83 83),(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨Z2186,(R (R Z7607 u19 19) u83 83),Z2186,Z2186⟩,Z3397⟩,⟨⟨Z697,Z5576,Z697,Z697⟩,⟨(R u32 Z1574 32),Z6794,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2360 48),Z3861⟩,⟨⟨(R Z1041 u116 116),Z5827,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1840 u35 35),(R (R (R Z7106 u19 19) u71 71) u83 83),(R Z1840 u35 35),(R Z1840 u35 35)⟩,(R (R (R Z2756 u50 50) u53 53) u182 182),Z4905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5015,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,Z5862,Z1105,Z1105⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z7216 u19 19) u83 83),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z2847⟩,⟨⟨(R u3 Z307 3),Z5248,(R u3 Z307 3),(R u3 Z307 3)⟩,⟨(R (R Z1306 u81 81) u121 121),(R Z6212 u116 116),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u112 Z2074 112),(R (R Z7476 u77 77) u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨Z522,Z5462,Z522,Z522⟩,⟨Z1466,Z6492,Z1466,Z1466⟩,⟨(R u48 Z2253 48),(R (R (R (R Z7628 u19 19) u83 83) u119 119) u123 123),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3564⟩,⟨⟨Z749,Z5679,Z749,Z749⟩,⟨(R u32 Z1636 32),(R (R Z6919 u19 19) u83 83),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u48 Z2407 48),Z4760⟩⟩,⟨⟨⟨Z159,Z5078,Z159,Z159⟩,⟨Z1142,Z6004,Z1142,Z1142⟩,⟨Z1946,(R (R Z7303 u77 77) u119 119),Z1946,Z1946⟩,(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,⟨⟨Z372,Z5309,Z372,Z372⟩,⟨Z1341,(R Z6304 u77 77),Z1341,Z1341⟩,⟨Z2141,(R (R Z7568 u19 19) u83 83),Z2141,Z2141⟩,Z3208⟩,⟨⟨(R Z562 u67 67),Z5507,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1505,(R Z6621 u123 123),Z1505,Z1505⟩,⟨Z2302,(R (R Z7837 u116 116) u119 119),Z2302,Z2302⟩,Z3656⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5752,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1656 96),(R (R Z6970 u19 19) u83 83),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u48 Z2471 48),Z4806⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5126,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1201,Z6060,Z1201,Z1201⟩,⟨Z1971,(R Z7341 u123 123),Z1971,Z1971⟩,(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,⟨⟨(R Z455 u77 77),Z5372,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1360,(R (R Z6352 u19 19) u83 83),Z1360,Z1360⟩,⟨Z2170,(R (R (R Z7586 u19 19) u83 83) u123 123),Z2170,Z2170⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z617,Z5547,Z617,Z617⟩,⟨(R u32 Z1535 32),(R Z6700 u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2335,Z3761⟩,⟨⟨Z1005,Z5787,Z1005,Z1005⟩,⟨(R u99 Z1796 99),(R Z7088 u71 71),(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z2647,Z4869⟩⟩,⟨⟨⟨Z281,Z5181,Z281,Z281⟩,⟨(R u96 Z1244 96),(R Z6116 u71 71),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2038 48),(R (R (R Z7418 u19 19) u77 77) u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3105⟩,⟨⟨Z497,Z5406,Z497,Z497⟩,⟨(R u32 Z1420 32),(R (R Z6429 u19 19) u83 83),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2192,(R (R Z7611 u19 19) u83 83),Z2192,Z2192⟩,Z3436⟩,⟨⟨(R Z720 u77 77),Z5582,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u32 Z1578 32),(R (R Z6810 u19 19) u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2364 48),Z3873⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5832,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u99 Z1846 99),(R Z7132 u71 71),(R u99 Z1846 99),(R u99 Z1846 99)⟩,Z2780,Z4921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5029,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1122,Z5868,Z1122,Z1122⟩,⟨Z1924,(R (R (R Z7221 u19 19) u83 83) u116 116),Z1924,Z1924⟩,Z2865⟩,⟨⟨(R u3 Z317 3),Z5257,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨Z1316,(R (R Z6241 u19 19) u83 83),Z1316,Z1316⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z7491 u19 19) u83 83),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,Z3180⟩,⟨⟨Z539,Z5474,Z539,Z539⟩,⟨Z1477,(R Z6519 u119 119),Z1477,Z1477⟩,⟨(R u48 Z2261 48),(R (R (R Z7632 u19 19) u83 83) u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3579⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z5697,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u96 Z1643 96),(R (R Z6946 u19 19) u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2428 112),Z4775⟩⟩,⟨⟨⟨Z181,Z5083,Z181,Z181⟩,⟨Z1146,(R Z6024 u123 123),Z1146,Z1146⟩,⟨Z1953,(R (R Z7320 u19 19) u83 83),Z1953,Z1953⟩,Z2988⟩,⟨⟨Z391,Z5332,Z391,Z391⟩,⟨Z1348,(R Z6319 u77 77),Z1348,Z1348⟩,⟨Z2146,(R (R Z7573 u19 19) u83 83),Z2146,Z2146⟩,Z3229⟩,⟨⟨Z567,Z5526,Z567,Z567⟩,⟨Z1514,(R Z6632 u116 116),Z1514,Z1514⟩,Z2308,Z3677⟩,⟨⟨Z920,Z5767,Z920,Z920⟩,⟨Z1723,(R (R (R Z7055 u19 19) u71 71) u83 83),Z1723,Z1723⟩,(R u112 Z2475 112),Z4818⟩⟩,⟨⟨⟨Z247,Z5151,Z247,Z247⟩,⟨(R u32 Z1215 32),Z6076,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1975,(R Z7358 u119 119),Z1975,Z1975⟩,Z3054⟩,⟨⟨Z475,Z5380,Z475,Z475⟩,⟨Z1376,(R (R Z6402 u19 19) u83 83),Z1376,Z1376⟩,⟨Z2177,(R (R (R Z7591 u19 19) u83 83) u116 116),Z2177,Z2177⟩,Z3337⟩,⟨⟨Z634,Z5561,Z634,Z634⟩,⟨(R u96 Z1549 96),(R (R (R Z6735 u19 19) u71 71) u83 83),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R Z2344 u77 77),Z3827⟩,⟨⟨Z1015,Z5801,Z1015,Z1015⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),(R (R (R Z7097 u19 19) u71 71) u83 83),(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z4885⟩⟩,⟨⟨⟨Z287,Z5189,Z287,Z287⟩,⟨Z1254,(R (R (R Z6120 u19 19) u71 71) u83 83),Z1254,Z1254⟩,⟨(R u48 Z2045 48),(R (R (R Z7422 u19 19) u77 77) u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3121⟩,⟨⟨Z501,Z5413,Z501,Z501⟩,⟨(R u32 Z1431 32),(R (R (R Z6435 u19 19) u83 83) u119 119),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2214 u35 35),(R (R Z7615 u19 19) u83 83),(R Z2214 u35 35),(R Z2214 u35 35)⟩,Z3452⟩,⟨⟨Z735,Z5586,Z735,Z735⟩,⟨(R u96 Z1599 96),(R (R (R Z6814 u19 19) u83 83) u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2378 112),Z3877⟩,⟨⟨Z1076,Z5837,Z1076,Z1076⟩,⟨Z1857,(R Z7173 u77 77),Z1857,Z1857⟩,(R (R Z2785 u114 114) u117 117),Z4936⟩⟩⟩,⟨⟨⟨⟨Z87,Z5040,Z87,Z87⟩,⟨Z1128,(R Z5930 u116 116),Z1128,Z1128⟩,⟨Z1930,(R (R (R Z7225 u19 19) u83 83) u123 123),Z1930,Z1930⟩,(R (R Z2888 u116 116) u119 119)⟩,⟨⟨Z353,Z5273,Z353,Z353⟩,⟨Z1329,(R Z6272 u116 116),Z1329,Z1329⟩,⟨Z2113,(R (R Z7496 u19 19) u83 83),Z2113,Z2113⟩,Z3189⟩,⟨⟨Z545,Z5488,Z545,Z545⟩,⟨Z1485,Z6552,Z1485,Z1485⟩,⟨(R u112 Z2275 112),Z7715,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3615⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5706,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1647 96),(R (R Z6961 u19 19) u83 83),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2432 112),Z4785⟩⟩,⟨⟨⟨Z185,Z5095,Z185,Z185⟩,⟨Z1152,(R Z6044 u77 77),Z1152,Z1152⟩,⟨Z1957,(R (R Z7325 u19 19) u83 83),Z1957,Z1957⟩,(R (R Z2996 u114 114) u121 121)⟩,⟨⟨(R Z404 u71 71),Z5339,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨Z1352,(R (R Z6328 u77 77) u116 116),Z1352,Z1352⟩,⟨Z2156,(R (R Z7577 u19 19) u83 83),Z2156,Z2156⟩,Z3264⟩,⟨⟨Z593,Z5537,Z593,Z593⟩,⟨(R Z1518 u77 77),(R (R Z6660 u116 116) u119 119),(R Z1518 u77 77),(R Z1518 u77 77)⟩,Z2314,Z3710⟩,⟨⟨(R Z930 u81 81),Z5775,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1749,(R (R (R (R Z7069 u19 19) u71 71) u77 77) u83 83),Z1749,Z1749⟩,(R u112 Z2480 112),Z4825⟩⟩,⟨⟨⟨Z267,Z5161,Z267,Z267⟩,⟨(R u32 Z1221 32),Z6092,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1991,(R Z7397 u123 123),Z1991,Z1991⟩,Z3067⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5393,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1398,(R (R Z6408 u19 19) u83 83),Z1398,Z1398⟩,⟨Z2182,(R (R (R Z7595 u19 19) u83 83) u123 123),Z2182,Z2182⟩,Z3345⟩,⟨⟨Z671,Z5565,Z671,Z671⟩,⟨(R u96 Z1559 96),(R (R Z6766 u19 19) u83 83),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2349 48),Z3831⟩,⟨⟨(R (R Z1037 u83 83) u116 116),Z5816,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨Z1832,(R (R (R Z7102 u19 19) u71 71) u83 83),Z1832,Z1832⟩,Z2749,Z4900⟩⟩,⟨⟨⟨Z293,Z5202,Z293,Z293⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z6160 u71 71),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u112 Z2058 112),(R (R Z7440 u77 77) u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨Z507,Z5423,Z507,Z507⟩,⟨(R u96 Z1445 96),(R (R (R Z6442 u19 19) u83 83) u123 123),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2228,(R (R (R (R Z7619 u19 19) u83 83) u116 116) u119 119),Z2228,Z2228⟩,Z3462⟩,⟨⟨Z739,Z5631,Z739,Z739⟩,⟨(R u96 Z1603 96),(R Z6833 u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2388 112),Z3881⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z5848,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1873,(R Z7190 u77 77),Z1873,Z1873⟩,Z2797,Z4946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5001,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1102,Z5858,Z1102,Z1102⟩,⟨Z1901,(R Z7201 u77 77),Z1901,Z1901⟩,(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,⟨⟨Z298,Z5229,Z298,Z298⟩,⟨(R (R Z1302 u81 81) u121 121),(R (R Z6183 u19 19) u83 83),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2070 112),(R (R Z7464 u77 77) u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨Z512,Z5453,Z512,Z512⟩,⟨(R u96 Z1456 96),Z6452,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),(R (R Z7624 u19 19) u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3531⟩,⟨⟨Z745,Z5668,Z745,Z745⟩,⟨(R u32 Z1628 32),(R (R (R Z6888 u19 19) u71 71) u83 83),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u48 Z2404 48),Z4749⟩⟩,⟨⟨⟨Z141,Z5056,Z141,Z141⟩,⟨Z1139,(R Z5972 u77 77),Z1139,Z1139⟩,⟨Z1937,(R Z7296 u77 77),Z1937,Z1937⟩,Z2959⟩,⟨⟨Z360,Z5297,Z360,Z360⟩,⟨Z1338,(R (R (R Z6297 u19 19) u77 77) u83 83),Z1338,Z1338⟩,⟨Z2136,Z7502,Z2136,Z2136⟩,Z3202⟩,⟨⟨Z557,Z5502,Z557,Z557⟩,⟨Z1499,Z6612,Z1499,Z1499⟩,⟨(R u112 Z2287 112),Z7753,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3652⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5731,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1653 96),(R (R (R Z6967 u19 19) u83 83) u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u48 Z2457 48),Z4797⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5109,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R Z1198 u71 71) u119 119),(R (R Z6051 u19 19) u83 83),(R (R Z1198 u71 71) u119 119),(R (R Z1198 u71 71) u119 119)⟩,⟨Z1966,(R (R (R Z7330 u19 19) u83 83) u123 123),Z1966,Z1966⟩,Z3009⟩,⟨⟨(R u65 Z446 65),Z5362,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1357,(R Z6348 u77 77),Z1357,Z1357⟩,⟨Z2167,(R (R Z7583 u19 19) u83 83),Z2167,Z2167⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z606,Z5543,Z606,Z606⟩,⟨(R u32 Z1532 32),(R Z6684 u123 123),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2329,Z3758⟩,⟨⟨Z989,Z5780,Z989,Z989⟩,⟨(R (R Z1761 u97 97) u114 114),(R (R (R Z7082 u19 19) u71 71) u83 83),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,(R u112 Z2487 112),Z4862⟩⟩,⟨⟨⟨Z275,Z5174,Z275,Z275⟩,⟨(R u96 Z1238 96),(R (R Z6111 u71 71) u77 77),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2027 u71 71) u119 119),(R (R (R Z7415 u19 19) u77 77) u83 83),(R (R Z2027 u71 71) u119 119),(R (R Z2027 u71 71) u119 119)⟩,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨Z491,Z5401,Z491,Z491⟩,⟨(R (R Z1412 u83 83) u123 123),(R (R Z6422 u19 19) u83 83),(R (R Z1412 u83 83) u123 123),(R (R Z1412 u83 83) u123 123)⟩,⟨Z2187,(R (R (R Z7608 u19 19) u83 83) u119 119),Z2187,Z2187⟩,Z3399⟩,⟨⟨Z714,Z5577,Z714,Z714⟩,⟨(R u32 Z1575 32),(R (R Z6806 u19 19) u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2361 48),Z3862⟩,⟨⟨Z1042,Z5828,Z1042,Z1042⟩,⟨(R Z1843 u35 35),(R Z7108 u71 71),(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z4909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5017,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,Z5863,Z1114,Z1114⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z7217 u19 19) u83 83),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,Z2852⟩,⟨⟨Z308,Z5250,Z308,Z308⟩,⟨Z1307,Z6216,Z1307,Z1307⟩,⟨(R u112 Z2076 112),(R (R Z7483 u77 77) u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3158⟩,⟨⟨(R u3 Z530 3),Z5463,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨Z1471,(R Z6512 u116 116),Z1471,Z1471⟩,⟨(R u48 Z2254 48),(R (R (R Z7629 u19 19) u83 83) u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3566⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z5686,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R u32 Z1638 32),Z6920,(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u48 Z2408 48),Z4761⟩⟩,⟨⟨⟨Z160,Z5080,Z160,Z160⟩,⟨Z1143,(R Z6008 u116 116),Z1143,Z1143⟩,⟨Z1948,(R (R Z7305 u77 77) u123 123),Z1948,Z1948⟩,(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,⟨⟨Z377,Z5311,Z377,Z377⟩,⟨Z1342,(R Z6308 u77 77),Z1342,Z1342⟩,⟨Z2143,(R (R Z7570 u19 19) u83 83),Z2143,Z2143⟩,Z3210⟩,⟨⟨(R Z563 u67 67),Z5508,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1507,(R Z6623 u123 123),Z1507,Z1507⟩,Z2304,Z3658⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5760,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1657 96),(R Z6997 u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2472 112),Z4812⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5137,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1203 32),Z6062,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1972,Z7345,Z1972,Z1972⟩,(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,⟨⟨Z459,Z5374,Z459,Z459⟩,⟨Z1364,(R Z6380 u116 116),Z1364,Z1364⟩,⟨Z2171,(R (R Z7587 u19 19) u83 83),Z2171,Z2171⟩,Z3331⟩,⟨⟨Z621,Z5548,Z621,Z621⟩,⟨(R u96 Z1546 96),Z6715,(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2338,Z3762⟩,⟨⟨Z1008,Z5788,Z1008,Z1008⟩,⟨(R u115 (R u99 Z1797 99) 115),(R (R Z7089 u71 71) u116 116),(R u115 (R u99 Z1797 99) 115),(R u115 (R u99 Z1797 99) 115)⟩,Z2648,Z4875⟩⟩,⟨⟨⟨Z282,Z5182,Z282,Z282⟩,⟨(R u96 Z1245 96),(R (R (R Z6117 u19 19) u71 71) u83 83),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),(R (R (R (R Z7419 u19 19) u77 77) u83 83) u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3108⟩,⟨⟨Z498,Z5408,Z498,Z498⟩,⟨(R u32 Z1424 32),(R (R Z6431 u19 19) u83 83),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2201,(R (R (R Z7612 u19 19) u83 83) u116 116),Z2201,Z2201⟩,Z3437⟩,⟨⟨(R Z721 u77 77),Z5583,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1579 32),(R (R Z6811 u19 19) u83 83),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2375 112),Z3874⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5833,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u99 Z1848 99),(R (R Z7152 u71 71) u116 116),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R (R Z2781 u114 114) u117 117),Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5032,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1125,Z5870,Z1125,Z1125⟩,⟨Z1925,(R (R Z7222 u19 19) u83 83),Z1925,Z1925⟩,Z2866⟩,⟨⟨(R u3 Z318 3),Z5263,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨Z1317,(R (R Z6242 u19 19) u83 83),Z1317,Z1317⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R Z7493 u19 19) u83 83),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z3181⟩,⟨⟨Z541,Z5480,Z541,Z541⟩,⟨Z1480,(R Z6528 u123 123),Z1480,Z1480⟩,⟨(R u112 Z2269 112),(R Z7693 u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3589⟩,⟨⟨(R Z775 u71 71),Z5701,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u96 Z1644 96),Z6947,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2429 112),Z4778⟩⟩,⟨⟨⟨Z182,Z5086,Z182,Z182⟩,⟨Z1147,(R Z6032 u71 71),Z1147,Z1147⟩,⟨Z1954,(R (R Z7321 u19 19) u83 83),Z1954,Z1954⟩,Z2991⟩,⟨⟨Z392,Z5334,Z392,Z392⟩,⟨Z1349,(R Z6320 u77 77),Z1349,Z1349⟩,⟨Z2151,(R (R (R Z7574 u19 19) u83 83) u119 119),Z2151,Z2151⟩,Z3235⟩,⟨⟨Z588,Z5529,Z588,Z588⟩,⟨(R Z1515 u77 77),(R Z6640 u119 119),(R Z1515 u77 77),(R Z1515 u77 77)⟩,Z2311,Z3680⟩,⟨⟨Z921,Z5768,Z921,Z921⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z7056 u71 71),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2477 112),Z4820⟩⟩,⟨⟨⟨Z261,Z5153,Z261,Z261⟩,⟨(R u32 Z1216 32),(R Z6080 u116 116),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1976,Z7361,Z1976,Z1976⟩,Z3060⟩,⟨⟨Z478,Z5381,Z478,Z478⟩,⟨(R Z1381 u19 19),(R (R Z6403 u19 19) u83 83),(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2178,(R (R Z7592 u19 19) u83 83),Z2178,Z2178⟩,Z3339⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5562,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1556 96),Z6748,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R Z2345 u77 77),Z3828⟩,⟨⟨Z1027,Z5810,Z1027,Z1027⟩,⟨Z1818,(R (R (R Z7099 u19 19) u71 71) u83 83),Z1818,Z1818⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z4892⟩⟩,⟨⟨⟨Z288,Z5191,Z288,Z288⟩,⟨Z1255,(R (R Z6148 u71 71) u116 116),Z1255,Z1255⟩,⟨(R u48 Z2047 48),(R Z7423 u77 77),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R (R Z3126 u53 53) u57 57) u189 189)⟩,⟨⟨Z504,Z5414,Z504,Z504⟩,⟨(R u32 Z1432 32),(R (R (R Z6436 u19 19) u83 83) u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u99 Z2217 99),(R (R (R Z7616 u19 19) u83 83) u123 123),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3454⟩,⟨⟨Z736,Z5595,Z736,Z736⟩,⟨(R u96 Z1600 96),(R (R Z6815 u19 19) u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2385 112),Z3878⟩,⟨⟨Z1082,Z5839,Z1082,Z1082⟩,⟨Z1859,(R (R Z7175 u19 19) u83 83),Z1859,Z1859⟩,(R Z2786 u114 114),Z4938⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5043,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1130,Z5934,Z1130,Z1130⟩,⟨Z1931,(R (R Z7226 u19 19) u83 83),Z1931,Z1931⟩,(R (R Z2891 u116 116) u119 119)⟩,⟨⟨Z354,Z5284,Z354,Z354⟩,⟨Z1333,Z6276,Z1333,Z1333⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R (R Z7497 u19 19) u83 83) u119 119),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3190⟩,⟨⟨Z548,Z5489,Z548,Z548⟩,⟨Z1486,Z6560,Z1486,Z1486⟩,⟨(R u112 Z2279 112),Z7717,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3616⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5707,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1648 96),(R (R Z6963 u19 19) u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2433 112),Z4788⟩⟩,⟨⟨⟨Z186,Z5096,Z186,Z186⟩,⟨Z1163,Z6046,Z1163,Z1163⟩,⟨Z1958,(R (R (R Z7326 u19 19) u83 83) u116 116),Z1958,Z1958⟩,(R (R Z2997 u114 114) u121 121)⟩,⟨⟨Z405,Z5353,Z405,Z405⟩,⟨Z1353,(R Z6332 u77 77),Z1353,Z1353⟩,⟨Z2159,(R (R Z7578 u19 19) u83 83),Z2159,Z2159⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z594,Z5538,Z594,Z594⟩,⟨(R u32 Z1520 32),(R Z6664 u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2315,Z3716⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5776,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1751,(R (R Z7071 u71 71) u77 77),Z1751,Z1751⟩,(R u112 Z2481 112),Z4848⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5164,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1229 96),Z6100,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1993,(R (R (R Z7398 u19 19) u77 77) u83 83),Z1993,Z1993⟩,Z3073⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5394,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R (R Z1408 u83 83) u123 123),(R (R Z6409 u19 19) u83 83),(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,⟨Z2183,(R (R Z7596 u19 19) u83 83),Z2183,Z2183⟩,Z3393⟩,⟨⟨Z676,Z5566,Z676,Z676⟩,⟨(R u96 Z1560 96),(R (R (R Z6780 u19 19) u77 77) u83 83),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2350 48),Z3832⟩,⟨⟨(R (R Z1038 u83 83) u116 116),Z5819,(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨Z1833,(R (R (R (R Z7103 u19 19) u71 71) u83 83) u119 119),Z1833,Z1833⟩,Z2750,Z4902⟩⟩,⟨⟨⟨Z294,Z5211,Z294,Z294⟩,⟨Z1281,(R (R Z6164 u71 71) u123 123),Z1281,Z1281⟩,⟨(R u112 Z2061 112),(R (R Z7442 u77 77) u123 123),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3134⟩,⟨⟨Z508,Z5427,Z508,Z508⟩,⟨(R u96 Z1446 96),(R (R (R Z6444 u19 19) u83 83) u123 123),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u99 Z2230 99),(R (R (R Z7620 u19 19) u83 83) u116 116),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3510⟩,⟨⟨Z741,Z5640,Z741,Z741⟩,⟨(R u96 Z1604 96),(R Z6842 u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2389 112),Z4733⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z5849,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7191 u77 77),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,Z2807,Z4960⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29302 ok29302)
