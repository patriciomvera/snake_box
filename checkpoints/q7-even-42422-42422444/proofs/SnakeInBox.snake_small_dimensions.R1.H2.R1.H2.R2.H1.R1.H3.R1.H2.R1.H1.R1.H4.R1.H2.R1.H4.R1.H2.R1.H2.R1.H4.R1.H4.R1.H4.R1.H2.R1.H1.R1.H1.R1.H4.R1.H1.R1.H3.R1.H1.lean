import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s28139 : Store4 := (node (node (node (node (node (node (lf 1220745) (lf 3539327) (lf 1220745) (lf 1220745)) (node (lf 11879653521) (lf 7822320294045380313118) (lf 11879653521) (lf 11879653521)) (node (lf 50033618231379) (lf 7231862342004387381256) (lf 50033618231379) (lf 50033618231379)) (node (lf 138554908508340) (lf 8707664928194223816730) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 14295474325) (lf 7822257235954015617040) (lf 14295474325) (lf 14295474325)) (node (lf 135801968418967) (lf 9371873823335123632168) (lf 135801968418967) (lf 135801968418967)) (node (lf 14564384981) (lf 93469628776486) (lf 14564384981) (lf 14564384981)) (node (lf 2089087) (lf 9076563787469136674854) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777367054) (lf 9371729699350954491928) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8389107741) (lf 9371846805035894243374) (lf 8389107741) (lf 8389107741)) (node (lf 8523604055) (lf 91268994875406) (lf 8523604055) (lf 8523604055)) (node (lf 3260715) (lf 9076870034442821681194) (lf 3260715) (lf 3260715))) (node (node (lf 11678351531) (lf 7379481341585722294300) (lf 11678351531) (lf 11678351531)) (node (lf 119860593524939) (lf 9298239987019668127816) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129722466349) (lf 129752305074196) (lf 62129722466349) (lf 62129722466349)) (node (lf 3473751) (lf 134156391448686) (lf 3473751) (lf 3473751)))) (node (node (node (lf 22541666230281) (lf 5829873768000938803216) (lf 22541666230281) (lf 22541666230281)) (node (lf 29140480991253) (lf 6641602578033813061672) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158293) (lf 93467615510536) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 9224470999834437779482) (lf 2039929) (lf 2039929))) (node (node (lf 100066162573463) (lf 5829873772398985314328) (lf 100066162573463) (lf 100066162573463)) (node (lf 8120639529) (lf 7822203208151649861676) (lf 8120639529) (lf 8120639529)) (node (lf 67626072629275) (lf 130853829984306) (lf 67626072629275) (lf 67626072629275)) (node (lf 3187075) (lf 134151559610406) (lf 3187075) (lf 3187075))) (node (node (lf 160531650773029) (lf 7527172385566955733016) (lf 160531650773029) (lf 160531650773029)) (node (lf 8523341879) (lf 7822239241346715402292) (lf 8523341879) (lf 8523341879)) (node (lf 778329) (lf 130851414065166) (lf 778329) (lf 778329)) (node (lf 3359031) (lf 8781560004074392862770) (lf 3359031) (lf 3359031))) (node (node (lf 130304007577765) (lf 7822257242551085383708) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 91268592222216) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856929839) (lf 84672461881366) (lf 62129856929839) (lf 62129856929839)) (node (lf 3342691) (lf 9003074072938827055186) (lf 3342691) (lf 3342691)))) (node (node (node (lf 43433863667727) (lf 7379454313390888255504) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322573461) (lf 9371729708147047514152) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771141) (lf 135249057988616) (lf 134704738771141) (lf 134704738771141)) (node (lf 13946306041455445885018) (lf 7748398213060121411620) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 101715094446217) (lf 9371657641756916432920) (lf 101715094446217) (lf 101715094446217)) (node (lf 67623924883483) (lf 7822320301741961707564) (lf 67623924883483) (lf 67623924883483)) (node (lf 120410684874907) (lf 2048122) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408153) (lf 9076870032243798425638) (lf 3408153) (lf 3408153))) (node (node (lf 12282355879) (lf 9371900836136794882072) (lf 12282355879) (lf 12282355879)) (node (lf 1564861) (lf 8043708256622689763380) (lf 1564861) (lf 1564861)) (node (lf 1958055) (lf 7748308132271480815636) (lf 1958055) (lf 1958055)) (node (lf 3293509) (lf 8560199085085080240196) (lf 3293509) (lf 3293509))) (node (node (lf 97318524510351) (lf 9371909845535072895004) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858300559) (lf 6567680476157833232392) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718383) (lf 9224173760060007530518) (lf 17114718383) (lf 17114718383)) (lf 3506545))) (node (node (node (lf 96766755192968) (lf 6641611572038928285712) (lf 96766755192968) (lf 96766755192968)) (node (lf 65424633258023) (lf 7527172394363048755240) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748119) (lf 1212436) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727731888189) (lf 130852890460196) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 119857371906203) (lf 6715389545532692463640) (lf 119857371906203) (lf 119857371906203)) (node (lf 138001260109995) (lf 7527082325669036064814) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241755165) (lf 5682272792713718054926) (lf 6241755165) (lf 6241755165)) (node (lf 3522847) (lf 111062083518506) (lf 3522847) (lf 3522847))) (node (node (lf 97318121824393) (lf 6641584557038233780252) (lf 97318121824393) (lf 97318121824393)) (node (lf 12101460473106039078920) (lf 9372026953419035902006) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 136905372803273) (lf 9002758786880050085908) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457359) (lf 137452510462026) (lf 3457359) (lf 3457359))) (node (node (lf 3288719405) (lf 7379481342685233922078) (lf 3288719405) (lf 3288719405)) (node (lf 5436448785) (lf 9002677715489687502856) (lf 5436448785) (lf 5436448785)) (node (lf 1085498367919390896) (lf 8560235088593331830806) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3277179)))) (node (node (node (node (lf 1613973) (lf 6346364587667236257808) (lf 1613973) (lf 1613973)) (node (lf 1466419) (lf 7600977379558972555294) (lf 1466419) (lf 1466419)) (node (lf 185823505596499) (lf 9076536749378697986056) (lf 185823505596499) (lf 185823505596499)) (node (lf 69826975031351) (lf 7748515301152875118618) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1237015) (lf 7896107262643771342864) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 9298113868637915480104) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368585) (lf 115459861659686) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544365527102) (lf 8560090982201348735014) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 105014032031887) (lf 7600869289869380583448) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980091067) (lf 9298086850338686091310) (lf 16980091067) (lf 16980091067)) (node (lf 8523603999) (lf 9076545759876487626766) (lf 8523603999) (lf 8523603999)) (node (lf 3457325) (lf 7453367409167124955186) (lf 3457325) (lf 3457325))) (node (node (lf 26941055131685) (lf 8855220867485170778140) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 9298239990318203011150) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845393964) (lf 137448886583316) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3375457) (lf 137455329034356) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10268844169) (lf 7600761199080276983824) (lf 10268844169) (lf 10268844169)) (node (lf 64325255864357) (lf 7822194198753371848744) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 7748434226463977652232) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641238745) (lf 7231871364596804927524) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 117659959279767) (lf 7379400274593406222360) (lf 117659959279767) (lf 117659959279767)) (node (lf 16711622839) (lf 7600869300864496861228) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139091) (lf 115461874925636) (lf 138003542139091) (lf 138003542139091)) (node (lf 3514795) (lf 8781559997477323096102) (lf 3514795) (lf 3514795))) (node (node (lf 11611218085) (lf 8855337958876459368472) (lf 11611218085) (lf 11611218085)) (node (lf 12819325111) (lf 7600896326860307644468) (lf 12819325111) (lf 12819325111)) (node (lf 1827037) (lf 8781559984283183562766) (lf 1827037) (lf 1827037)) (node (lf 3359035) (lf 9224434984231558283314) (lf 3359035) (lf 3359035))) (node (node (lf 1062952877965025450) (lf 8855337961075482624028) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1062963875027697860) (lf 1114120) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69826438324271) (lf 90170020102166) (lf 69826438324271) (lf 69826438324271)) (node (lf 3178861) (lf 9003083092232709718120) (lf 3178861) (lf 3178861)))) (node (node (node (lf 113811198828687) (lf 7895963147455695224848) (lf 113811198828687) (lf 113811198828687)) (node (lf 134702322458773) (lf 7600869298665473605672) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 8781695088973470040072) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204713140411) (lf 7453286336677250744356) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 972878684850667668) (lf 6715371531134182948888) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 103916399648923) (lf 7822338316140471222316) (lf 103916399648923) (lf 103916399648923)) (node (lf 8191345281055680184474) (lf 137454792163436) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3522841) (lf 7453286339975785627690) (lf 3522841) (lf 3522841))) (node (node (lf 31338833174565) (lf 9298140881439586730008) (lf 31338833174565) (lf 31338833174565)) (node (lf 1548465) (lf 9371900851529957670964) (lf 1548465) (lf 1548465)) (node (lf 66528037642281) (lf 7231862348601457147924) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490121) (lf 9224281871739832057924) (lf 3490121) (lf 3490121))) (node (node (lf 105015105904807) (lf 6420223629252828135454) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405532717199) (lf 8559928836122088685576) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 9002893895968383074326) (lf 1974385) (lf 1974385)) (lf 3309941))) (node (node (node (lf 29139004497941) (lf 8855220860888101011472) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855654) (lf 8855337967672552390696) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568621101266) (lf 91269531746326) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 14020088509751603462204) (lf 9224281854147646013476) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 51129237069845) (lf 7600833261072361553944) (lf 51129237069845) (lf 51129237069845)) (node (lf 9224227824150620029098) (lf 9371756733043346669614) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353243) (lf 7231799294908138962958) (lf 16980353243) (lf 16980353243)) (node (lf 3260709) (lf 130853293113386) (lf 3260709) (lf 3260709))) (node (node (lf 8560118009301034123428) (lf 7600815248872875294748) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906121) (lf 9371864833728054919240) (lf 128107668906121) (lf 128107668906121)) (node (lf 8255283307) (lf 7748398204264028389396) (lf 8255283307) (lf 8255283307)) (node (lf 3195219) (lf 134154512400466) (lf 3195219) (lf 3195219))) (node (node (lf 3288703017) (lf 6715425577628246376478) (lf 3288703017) (lf 3288703017)) (node (lf 14027448525) (lf 6272568599774962565128) (lf 14027448525) (lf 14027448525)) (node (lf 66528305913909) (lf 9224443976037650251798) (lf 66528305913909) (lf 66528305913909)) (lf 3391869)))) (node (node (node (node (lf 188425) (lf 7379382255796850196496) (lf 188425) (lf 188425)) (node (lf 168229171806259) (lf 7896161313535881281566) (lf 168229171806259) (lf 168229171806259)) (node (lf 14363033811) (lf 7453232278088559411208) (lf 14363033811) (lf 14363033811)) (node (lf 17114800375) (lf 115459056353306) (lf 17114800375) (lf 17114800375))) (node (node (lf 47832447000599) (lf 7822347307946563190800) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 9371909852132142661672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564270233) (lf 111062083518506) (lf 14564270233) (lf 14564270233)) (node (lf 140204578889919) (lf 7748515307749944885286) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 122608365592719) (lf 7379517368183718068248) (lf 122608365592719) (lf 122608365592719)) (node (lf 12684992669) (lf 9298113871936450363438) (lf 12684992669) (lf 12684992669)) (node (lf 14967070879) (lf 8781415869095107444750) (lf 14967070879) (lf 14967070879)) (node (lf 3162419) (lf 111062620389426) (lf 3162419) (lf 3162419))) (node (node (lf 90673421238059478307651620) (lf 7600869292068403839004) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59929625469003) (lf 8855419056655101018196) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104127393965) (lf 8781596016378737475604) (lf 139104127393965) (lf 139104127393965)) (node (lf 3490145) (lf 9224317903835385970762) (lf 3490145) (lf 3490145)))) (node (node (node (lf 110511187435657) (lf 9371648630159615164432) (lf 110511187435657) (lf 110511187435657)) (node (lf 93091568025198314593222676) (lf 6715398561528040243240) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307530437) (lf 8560172030501967134728) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121531563521933528) (lf 8707610890496253411364) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10330573028832560988168) (lf 9297861658262689251352) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416524441) (lf 7527091331768779194412) (lf 12416524441) (lf 12416524441)) (node (lf 138003542139035) (lf 134153572876356) (lf 138003542139035) (lf 138003542139035)) (node (lf 3408145) (lf 8560235097389424853030) (lf 3408145) (lf 3408145))) (node (node (lf 1368103) (lf 7600977376260437671960) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 7822320306140008218676) (lf 12819292335) (lf 12819292335)) (node (lf 1810641) (lf 9002956941965119864846) (lf 1810641) (lf 1810641)) (node (lf 3408193) (lf 115461874925636) (lf 3408193) (lf 3408193))) (node (node (lf 61026184060971) (lf 8855364982673246896156) (lf 61026184060971) (lf 61026184060971)) (node (lf 1695823) (lf 129751499767816) (lf 1695823) (lf 1695823)) (node (lf 13503521126143666798638) (lf 8781397859094644441110) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3260783))) (node (node (node (lf 927837191354318991) (lf 6420241635954756255760) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 9002839869819446395028) (lf 7379517376979811090472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 107761669537806) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139654890217658) (lf 8560172045895129923620) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 50031738724379) (lf 7600815246673852039192) (lf 50031738724379) (lf 50031738724379)) (node (lf 138001394393243) (lf 7822347323339725979692) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956382669815962) (lf 6124985643284297842702) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326235) (lf 107763548586026) (lf 3326235) (lf 3326235))) (node (node (lf 57727112224777) (lf 6715326497336932417564) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734412161093) (lf 9371864823832450269238) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621361844068098088) (lf 8781388850795878055956) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3244363) (lf 9224434994127162933316) (lf 3244363) (lf 3244363))) (node (node (lf 131404458746027) (lf 7600815249972386922526) (lf 131404458746027) (lf 131404458746027)) (node (lf 1071978771065200782) (lf 6124985639985762959368) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 13577312604388730732592) (lf 129752439291926) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3252619))) (node (node (node (lf 1243039680132481045) (lf 7527082309176361648144) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 135802102669491) (lf 7822338313941447966760) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553951382) (lf 93468823470106) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067180253) (lf 9003083054849314373668) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121508719730843) (lf 6641611576436974796824) (lf 121508719730843) (lf 121508719730843)) (node (lf 4094124085) (lf 8855256906177794457646) (lf 4094124085) (lf 4094124085)) (node (lf 14832803997) (lf 8781325797102559870990) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 8707773023381373927466) (lf 3211559) (lf 3211559))) (node (node (lf 32438747504683) (lf 9371702679952213475356) (lf 32438747504683) (lf 32438747504683)) (node (lf 1044953874766045320) (lf 9371873840927309676616) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7449960523) (lf 8560090972305744085012) (lf 7449960523) (lf 7449960523)) (node (lf 3342675) (lf 130857453863016) (lf 3342675) (lf 3342675))) (node (node (lf 7583703057) (lf 7379517371482252951582) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 8559964864919107715080) (lf 14027432137) (lf 14027432137)) (node (lf 1675407238955171892) (lf 91269800181786) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3506557)))) (node (node (node (node (lf 319511) (lf 7895891089861657165840) (lf 319511) (lf 319511)) (node (lf 12483723443) (lf 9371909846634584522782) (lf 12483723443) (lf 12483723443)) (node (lf 48933972369429) (lf 8781397851398063046664) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114783927) (lf 134150754304026) (lf 17114783927) (lf 17114783927))) (node (node (lf 5838921751) (lf 9298113855443775946768) (lf 5838921751) (lf 5838921751)) (node (lf 3825655833) (lf 6641611587432091074604) (lf 3825655833) (lf 3825655833)) (node (lf 52232909905995) (lf 107764085456946) (lf 52232909905995) (lf 52232909905995)) (node (lf 1148555360443678942) (lf 115459861659686) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 999903581552459918) (lf 7896026202248525037592) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228341807) (lf 9298239972726016966702) (lf 4228341807) (lf 4228341807)) (node (lf 17114587343) (lf 111060204470286) (lf 17114587343) (lf 17114587343)) (node (lf 3309875) (lf 130853829984306) (lf 3309875) (lf 3309875))) (node (node (lf 130304007577771) (lf 7896026204447548293148) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323595) (lf 9372026973210245202010) (lf 130306155323595) (lf 130306155323595)) (node (lf 138554371571884) (lf 9003083046053221351444) (lf 138554371571884) (lf 138554371571884)) (node (lf 3195235) (lf 9224444004624952574026) (lf 3195235) (lf 3195235)))) (node (node (node (lf 43432789811215) (lf 6346436645261274316816) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915996995749) (lf 7822203205952626606120) (lf 103915996995749) (lf 103915996995749)) (node (lf 134705007206611) (lf 127552476479496) (lf 134705007206611) (lf 134705007206611)) (node (lf 1121530463204868280) (lf 6567806592340562624548) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 119307280507029) (lf 7379409281792660979736) (lf 119307280507029) (lf 119307280507029)) (node (lf 67624193450027) (lf 7600896322462261133356) (lf 67624193450027) (lf 67624193450027)) (node (lf 138003676356811) (lf 1933420) (lf 138003676356811) (lf 138003676356811)) (node (lf 3522833) (lf 9003056034351061729318) (lf 3522833) (lf 3522833))) (node (node (lf 3691372583) (lf 7896134288639582126104) (lf 3691372583) (lf 3691372583)) (node (lf 17114325167) (lf 7822338320538517733428) (lf 17114325167) (lf 17114325167)) (node (lf 1958121) (lf 6051207677487115059220) (lf 1958121) (lf 1958121)) (node (lf 3522881) (lf 134153572876356) (lf 3522881) (lf 3522881))) (node (node (lf 61026049777679) (lf 8855392004271011168284) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879407095882) (lf 5534662808028219293704) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 16175194287) (lf 7748398205363540017174) (lf 16175194287) (lf 16175194287)) (lf 3375473))) (node (node (node (lf 10035389090457605750792) (lf 7527046280379342618640) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 65424767508531) (lf 8855256902879259574312) (lf 65424767508531) (lf 65424767508531)) (node (lf 65427317907539) (lf 90169885884436) (lf 65427317907539) (lf 65427317907539)) (node (lf 2072701) (lf 111061680865316) (lf 2072701) (lf 2072701))) (node (node (lf 120407194837147) (lf 9297915701458217795608) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911211163) (lf 9371900847131911159852) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389369947) (lf 8559955861018387841038) (lf 8389369947) (lf 8389369947)) (node (lf 3490077) (lf 8781532978078582079530) (lf 3490077) (lf 3490077))) (node (node (lf 97318121824421) (lf 8855148809891132719132) (lf 97318121824421) (lf 97318121824421)) (node (lf 14295867589) (lf 8855392018564662329398) (lf 14295867589) (lf 14295867589)) (node (lf 16175145161) (lf 7453232284685629177876) (lf 16175145161) (lf 16175145161)) (node (lf 3391821) (lf 129755928952906) (lf 3391821) (lf 3391821))) (node (node (lf 8781505959783715651750) (lf 9297915704756752678942) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465225) (lf 7453151213295266594824) (lf 5436465225) (lf 5436465225)) (node (lf 132507057856689) (lf 137449020801046) (lf 132507057856689) (lf 132507057856689)) (lf 3449251))) (node (node (node (lf 12147957909) (lf 7379517363785671557136) (lf 12147957909) (lf 12147957909)) (node (lf 105015642841239) (lf 7822347321140702724136) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973401625) (lf 93469494558756) (lf 5973401625) (lf 5973401625)) (node (lf 1139548161054703804) (lf 7453250308979743342630) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1302559) (lf 7600842268271616311320) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 7600959373956556062766) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 90169483231246) (lf 1826911) (lf 1826911)) (node (lf 3522857) (lf 9224416965435002257450) (lf 3522857) (lf 3522857))) (node (node (lf 1342130966965370923) (lf 7822194192156302082076) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1486246156383649867) (lf 9371900862525073948744) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 7181262891) (lf 8560172037099036901396) (lf 7181262891) (lf 7181262891)) (node (lf 3473749) (lf 130857722298476) (lf 3473749) (lf 3473749))) (node (node (lf 16174686383) (lf 8855256897381701435422) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 84671522357256) (lf 14027399313) (lf 14027399313)) (node (lf 139104664330421) (lf 8707628899397204787226) (lf 139104664330421) (lf 139104664330421)) (lf 3408255))))) (node (node (node (node (node (lf 1351817) (lf 5756068777307456864272) (lf 1351817) (lf 1351817)) (node (lf 16174686377) (lf 7896107270340352737310) (lf 16174686377) (lf 16174686377)) (node (lf 1522266157846528083) (lf 90169080578056) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1135043461982617780) (lf 8781451904489196240922) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 117110136348821) (lf 7527172381168909221904) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642742935) (lf 7896161319033439420456) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384969) (lf 97867675353126) (lf 14564384969) (lf 14564384969)) (node (lf 69827243729007) (lf 9224137740059081523238) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 87421577519247) (lf 6715425574329711493144) (lf 87421577519247) (lf 87421577519247)) (node (lf 12685107381) (lf 7822338317239982850094) (lf 12685107381) (lf 12685107381)) (node (lf 6376054815) (lf 7453232281387094294542) (lf 6376054815) (lf 6376054815)) (node (lf 3309867) (lf 9224443987032766529578) (lf 3309867) (lf 3309867))) (node (node (lf 12483657899) (lf 7600842270470639566876) (lf 12483657899) (lf 12483657899)) (node (lf 13826097355) (lf 9372026963314640552008) (lf 13826097355) (lf 13826097355)) (node (lf 68726792233005) (lf 130851816718356) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391835) (lf 135255903092846) (lf 3391835) (lf 3391835)))) (node (node (node (lf 40133852274697) (lf 6420169578360718196752) (lf 40133852274697) (lf 40133852274697)) (node (lf 64324987412517) (lf 6715389554328785485864) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972254741) (lf 8560054936911655288840) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528440393833) (lf 9224480007033692536858) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 117658348617879) (lf 6198808653873847435288) (lf 117658348617879) (lf 117658348617879)) (node (lf 12416639157) (lf 9371729710346070769708) (lf 12416639157) (lf 12416639157)) (node (lf 104576584825608357357961242) (lf 134152364916786) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3252619) (lf 135251071254566) (lf 3252619) (lf 3252619))) (node (node (lf 160532187643941) (lf 7600959361861928157208) (lf 160532187643941) (lf 160532187643941)) (node (lf 4228243487) (lf 7896026217641687826484) (lf 4228243487) (lf 4228243487)) (node (lf 761945) (lf 134149948997646) (lf 761945) (lf 761945)) (node (lf 3424567) (lf 9224281861844227407922) (lf 3424567) (lf 3424567))) (node (node (lf 130304812884133) (lf 7600959364060951412764) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629957) (lf 93467615510536) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574799) (lf 7748326147769501958166) (lf 69826572574799) (lf 69826572574799)) (node (lf 3178857) (lf 9003083080138081812562) (lf 3178857) (lf 3178857)))) (node (node (node (lf 96217938927759) (lf 7527028265980833103888) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025317) (lf 6715425583125804515368) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771093) (lf 137448081276936) (lf 134704738771093) (lf 134704738771093)) (node (lf 13946306041455445884986) (lf 9002776810074652622884) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 119309428007061) (lf 6346436649659320827928) (lf 119309428007061) (lf 119309428007061)) (node (lf 94905178124558541550665754) (lf 7896107278036934131756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407855771) (lf 129755928952906) (lf 138003407855771) (lf 138003407855771)) (node (lf 3424537) (lf 9224443984833743274022) (lf 3424537) (lf 3424537))) (node (node (lf 100067236446375) (lf 8855401009271242670104) (lf 100067236446375) (lf 100067236446375)) (node (lf 1564857) (lf 7896161325630509187124) (lf 1564857) (lf 1564857)) (node (lf 2023591) (lf 9002686729286012026900) (lf 2023591) (lf 2023591)) (node (lf 3342661) (lf 8707773037675025088580) (lf 3342661) (lf 3342661))) (node (node (lf 131403519221931) (lf 9298239962830412316700) (lf 131403519221931) (lf 131403519221931)) (node (lf 131405666967695) (lf 7231763262812585050120) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040714415) (lf 107762206408726) (lf 16040714415) (lf 16040714415)) (lf 3539313))) (node (node (node (lf 114361021636750) (lf 7379481334988652527632) (lf 114361021636750) (lf 114361021636750)) (node (lf 65424633258007) (lf 7600959370658021179432) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804653068499) (lf 127553281785876) (lf 135804653068499) (lf 135804653068499)) (node (lf 14020088513050675347548) (lf 134151425392676) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 981886983952629915) (lf 6862963498122637312024) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 138001260109979) (lf 7600869301964008489006) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369885) (lf 6051207674188580175886) (lf 8389369885) (lf 8389369885)) (node (lf 3178789) (lf 115460130095146) (lf 3178789) (lf 3178789))) (node (node (lf 101716168335497) (lf 6715371533333206204444) (lf 101716168335497) (lf 101716168335497)) (node (lf 12101532535098593320968) (lf 9372080996614564446262) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 136905372803241) (lf 9224119715764967358484) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490127) (lf 127557442535506) (lf 3490127) (lf 3490127))) (node (node (lf 3288719401) (lf 7822203200455068467230) (lf 3288719401) (lf 3288719401)) (node (lf 7583965257) (lf 5682272789415183171592) (lf 7583965257) (lf 7583965257)) (node (lf 1085498367650955440) (lf 8781596017478249103382) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 3309947)))) (node (node (node (node (lf 1613989) (lf 6420151563962208682000) (lf 1613989) (lf 1613989)) (node (lf 1378133375436881971) (lf 7822347315643144585246) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 120410953392339) (lf 6567788562548890320904) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684415537923153974) (lf 8781532969282489057306) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 2080579607) (lf 8855337954478412857360) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361651925142) (lf 9371900844932887904296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885013) (lf 127554489745446) (lf 16711885013) (lf 16711885013)) (node (lf 14093884494345342271550) (lf 8781451911086266007590) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 122606218076303) (lf 7822230218754297856024) (lf 122606218076303) (lf 122606218076303)) (node (lf 12685058221) (lf 7896161322331974303790) (lf 12685058221) (lf 12685058221)) (node (lf 14967070935) (lf 9224119712466432475150) (lf 14967070935) (lf 14967070935)) (node (lf 3506477) (lf 8781532982476628590642) (lf 3506477) (lf 3506477))) (node (node (lf 33538124898341) (lf 9297942725255005323292) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388921925) (lf 8855401042256591503444) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104396091597) (lf 7748542319452104507412) (lf 139104396091597) (lf 139104396091597)) (node (lf 3408225) (lf 137455463252086) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11342585993) (lf 7822122127965194256400) (lf 11342585993) (lf 11342585993)) (node (lf 33538661720085) (lf 7895981175048344272936) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632852) (lf 8560090965708674318344) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641238713) (lf 91270471270436) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1253401) (lf 7822122132363240767512) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 7822230229749414133804) (lf 12416622761) (lf 12416622761)) (node (lf 121510733439131) (lf 127556503011396) (lf 121510733439131) (lf 121510733439131)) (node (lf 3547567) (lf 9002920926362240368678) (lf 3547567) (lf 3547567))) (node (node (lf 12148088997) (lf 9150485864056349065240) (lf 12148088997) (lf 12148088997)) (node (lf 12819325103) (lf 7822257255745224917044) (lf 12819325103) (lf 12819325103)) (node (lf 1827033) (lf 9002920913168100835342) (lf 1827033) (lf 1827033)) (node (lf 3506491) (lf 9224443991430813040690) (lf 3506491) (lf 3506491))) (node (node (lf 1062952877763674276) (lf 9298059818845317169180) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472298815690) (lf 111059801817096) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 69826438094895) (lf 8560027923010472411158) (lf 69826438094895) (lf 69826438094895)) (node (lf 3244397) (lf 9224444023316650246252) (lf 3244397) (lf 3244397)))) (node (node (node (lf 95668115996815) (lf 8855193839290336739344) (lf 95668115996815) (lf 95668115996815)) (node (lf 6936804533563976614036) (lf 7822230227550390878248) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406084) (lf 9003083039456151584776) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139105067032763) (lf 8560090981101837107236) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 972878684850651272) (lf 6862945483724127797272) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 138001394393267) (lf 8043699245025388494892) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675162) (lf 134156391448686) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244315) (lf 8707664936990316838954) (lf 3244315) (lf 3244315))) (node (node (lf 22542605918217) (lf 9298239960631389061144) (lf 22542605918217) (lf 22542605918217)) (node (lf 1515697) (lf 7822320307239519846454) (lf 1515697) (lf 1515697)) (node (lf 62129453998121) (lf 90169885884436) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539273) (lf 9224317900536851087428) (lf 3539273) (lf 3539273))) (node (node (lf 96218744414351) (lf 6715371534432717832222) (lf 96218744414351) (lf 96218744414351)) (node (lf 131406606491791) (lf 8781289765007005958152) (lf 131406606491791) (lf 131406606491791)) (node (lf 62129856946281) (lf 111060741341206) (lf 62129856946281) (lf 62129856946281)) (lf 3342709))) (node (node (node (lf 46731190542357) (lf 9297942718657935556624) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 9298059825442386935848) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999917878962176150) (lf 93468555034646) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 139105067245805) (lf 8781596025174830497828) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10478164998020038606868) (lf 7822194189957278826520) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9224227824150620029082) (lf 7379517380278345973806) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853149) (lf 82472901722126) (lf 14832853149) (lf 14832853149)) (node (lf 3309861) (lf 134151828045866) (lf 3309861) (lf 3309861))) (node (node (lf 8560118009301034123400) (lf 7822176177757792567324) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1044953874766045380) (lf 7822347338732888768584) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7315742795) (lf 9002776801278559600660) (lf 7315742795) (lf 7315742795)) (node (lf 3227987) (lf 135254024044626) (lf 3227987) (lf 3227987))) (node (node (lf 3288702993) (lf 7527082316872943042590) (lf 3288702993) (lf 3288702993)) (node (lf 14027448521) (lf 6567716504954852261896) (lf 14027448521) (lf 14027448521)) (node (lf 68727329169461) (lf 9224470997635414523926) (lf 68727329169461) (lf 68727329169461)) (lf 3416479)))) (node (node (node (node (lf 319497) (lf 7526956208386795044880) (lf 319497) (lf 319497)) (node (lf 102816619602099) (lf 8855392005370522796062) (lf 102816619602099) (lf 102816619602099)) (node (lf 14631469267) (lf 7748380183268449107976) (lf 14631469267) (lf 14631469267)) (node (lf 16712130775) (lf 127553684439066) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691241495) (lf 9298086833846011674640) (lf 3691241495) (lf 3691241495)) (node (lf 1515577) (lf 9298239969427482083368) (lf 1515577) (lf 1515577)) (node (lf 16711884953) (lf 127554758180906) (lf 16711884953) (lf 16711884953)) (node (lf 140204578824415) (lf 8781532975879558823974) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 855771350710796430) (lf 7527091320773662916632) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980091053) (lf 9371900848231422787630) (lf 16980091053) (lf 16980091053)) (node (lf 14967038159) (lf 9224137726864941989902) (lf 14967038159) (lf 14967038159)) (node (lf 3195187) (lf 115460666966066) (lf 3195187) (lf 3195187))) (node (node (lf 11068532865974057410602) (lf 7822230220953321111580) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 12249124504285802504266) (lf 9298239993616737894484) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 138554573168844) (lf 8781695095570539806740) (lf 138554573168844) (lf 138554573168844)) (node (lf 3514795) (lf 8781713139655863271498) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812294652559497) (lf 7379409277394614468624) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 101716973740197) (lf 7379481348182792060968) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771155) (lf 8781532959386884407304) (lf 134704738771155) (lf 134704738771155)) (node (lf 1121531563521933496) (lf 8781397866791225835556) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10330573028832560971784) (lf 6198817661073102192664) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16711622825) (lf 7822239236948668891180) (lf 16711622825) (lf 16711622825)) (node (lf 122610245066955) (lf 1654858) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440913) (lf 8781596026274342125606) (lf 3440913) (lf 3440913))) (node (node (lf 30239724216359) (lf 7896125281440327368728) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292319) (lf 7896107282434980642868) (lf 12819292319) (lf 12819292319)) (node (lf 1777873) (lf 8781695092272004923406) (lf 1777873) (lf 1777873)) (node (lf 3440961) (lf 127556503011396) (lf 3440961) (lf 3440961))) (node (node (lf 25841409253391) (lf 9298086840443081441308) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028331806795) (lf 134149546344456) (lf 61028331806795) (lf 61028331806795)) (node (lf 13503584176538449985582) (lf 9002758787979561713686) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3285391))) (node (node (node (lf 113261375897743) (lf 6641602564839673528336) (lf 113261375897743) (lf 113261375897743)) (node (lf 9002857884217955877012) (lf 7527091329569755938856) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834291348) (lf 1163278) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1144052860663316666) (lf 8781532974780047196196) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1270064576834273307) (lf 7822176175558769311768) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 105015911276715) (lf 8043708252224643252268) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810525) (lf 81373390077966) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 7453367404769078444074) (lf 3391773) (lf 3391773))) (node (node (lf 89462576903014139050622984) (lf 7600770212876601507868) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 178125984563269) (lf 8855364996966898057270) (lf 178125984563269) (lf 178125984563269)) (node (lf 1621357445551554600) (lf 9002749779680795328532) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3260747) (lf 9224480030123436720196) (lf 3260747) (lf 3260747))) (node (node (lf 131403384971407) (lf 7822176178857304195102) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770998050958) (lf 6272559592575707807752) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 132507192107217) (lf 130851950936086) (lf 132507192107217) (lf 132507192107217)) (lf 3277175))) (node (node (node (lf 1243039680132513813) (lf 7822230214356251344912) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 101717107859607) (lf 7896125290236420390952) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 97866870046746) (lf 1777753) (lf 1777753)) (node (lf 139105067180221) (lf 6567806593440074252326) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 990895282651873428) (lf 6715398552731947221016) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094124077) (lf 9297978763947629002798) (lf 4094124077) (lf 4094124077)) (node (lf 16980353229) (lf 84671925010446) (lf 16980353229) (lf 16980353229)) (node (lf 3227943) (lf 8781559999676346351658) (lf 3227943) (lf 3227943))) (node (node (lf 58827831877675) (lf 6641602571436743295004) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 7896161336625625464904) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 9076599806370551054356) (lf 7449960491) (lf 7449960491)) (node (lf 3375445) (lf 134155988795496) (lf 3375445) (lf 3375445))) (node (node (lf 11879702701) (lf 7600878300367170224158) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 8707538817509052563464) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028053) (lf 8781397861293667696666) (lf 139104933028053) (lf 139104933028053)) (lf 3539325)))) (node (node (node (node (lf 1179963994568507400) (lf 8855121781696298680336) (lf 1179963994568507400) (lf 1179963994568507400)) (node (lf 12483739827) (lf 9298239963929923944478) (lf 12483739827) (lf 12483739827)) (node (lf 51132995624981) (lf 9002758780282980319240) (lf 51132995624981) (lf 51132995624981)) (node (lf 140204310192311) (lf 135250265948186) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615985504407) (lf 9371900831738748370960) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825639465) (lf 7379481350381815316524) (lf 3825639465) (lf 3825639465)) (node (lf 67626072694859) (lf 1458226) (lf 67626072694859) (lf 67626072694859)) (node (lf 1148555360443547838) (lf 127554489745446) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 999903581552427150) (lf 8855256894083166552088) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8523341883) (lf 9372026949020989390894) (lf 8523341883) (lf 8523341883)) (node (lf 14966972575) (lf 115458251046926) (lf 14966972575) (lf 14966972575)) (node (lf 3326259) (lf 134152364916786) (lf 3326259) (lf 3326259))) (node (node (lf 103915460059301) (lf 8855256896282189807644) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849541) (lf 9372081028500401651824) (lf 121509793849541) (lf 121509793849541)) (node (lf 1135039063399170220) (lf 9224443974938138624020) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3228003) (lf 9224480033421971603530) (lf 3228003) (lf 3228003)))) (node (node (node (lf 43433863553039) (lf 6420223621556246741008) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702859460787) (lf 7895990182247599030312) (lf 134702859460787) (lf 134702859460787)) (node (lf 121510330785941) (lf 129751499767816) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056315) (lf 7231889378995314442276) (lf 2056315) (lf 2056315))) (node (node (lf 101715094462601) (lf 7600770210677578252312) (lf 101715094462601) (lf 101715094462601)) (node (lf 32439015923739) (lf 7822257251347178405932) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245001371) (lf 1949806) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277077) (lf 8781713119864653971494) (lf 3277077) (lf 3277077))) (node (node (lf 1324087980348211239) (lf 8855364980474223640600) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 17114325151) (lf 8043699249423435006004) (lf 17114325151) (lf 17114325151)) (node (lf 2023657) (lf 6124994653782087483412) (lf 2023657) (lf 2023657)) (node (lf 3547567) (lf 135253084520516) (lf 3547567) (lf 3547567))) (node (node (lf 91276186993368266130636814) (lf 9371900838335818137628) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100949364644900102929465358) (lf 5682236760618164142088) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735759) (lf 8781415873493153955862) (lf 140203907735759) (lf 140203907735759)) (lf 3408241))) (node (node (node (lf 1225023082331250696) (lf 7822194185559232315408) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 34638307680295) (lf 9297978760649094119464) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426781003799) (lf 93468420816916) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727732084845) (lf 115459727441956) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 120409073885339) (lf 9371702677753190219800) (lf 120409073885339) (lf 120409073885339)) (node (lf 138001528610987) (lf 9298122878036193493036) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241820749) (lf 8781316789903305113614) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 9002893906963499352106) (lf 3359007) (lf 3359007))) (node (node (lf 101716168335525) (lf 9297870667660967264284) (lf 101716168335525) (lf 101716168335525)) (node (lf 116561924391109) (lf 9298113876334496874550) (lf 116561924391109) (lf 116561924391109)) (node (lf 16175145129) (lf 7748380189865518874644) (lf 16175145129) (lf 16175145129)) (node (lf 3457357) (lf 130855440597066) (lf 3457357) (lf 3457357))) (node (node (lf 8781505959783715651726) (lf 7379472335485979164702) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7583965263) (lf 7748299118475156291592) (lf 7583965263) (lf 7583965263)) (node (lf 132507057660081) (lf 7748542320551616135190) (lf 132507057660081) (lf 132507057660081)) (lf 3187075))) (node (node (node (lf 14295441557) (lf 7822239221555506102288) (lf 14295441557) (lf 14295441557)) (node (lf 135802505322675) (lf 7896134297435675148328) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973385289) (lf 97867541135396) (lf 5973385289) (lf 5973385289)) (node (lf 1139548161054572732) (lf 7748398214159633039398) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 17044242358287) (lf 7822203197156533583896) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389107765) (lf 7822320302841473335342) (lf 8389107765) (lf 8389107765)) (node (lf 6376087639) (lf 8781388847497343172622) (lf 6376087639) (lf 6376087639)) (node (lf 3162411) (lf 8781713122063677227050) (lf 3162411) (lf 3162411))) (node (node (lf 102816082665643) (lf 7895981168451274506268) (lf 102816082665643) (lf 102816082665643)) (node (lf 1486246157188956235) (lf 8855401035659521736776) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1941613) (lf 111060607123476) (lf 1941613) (lf 1941613)) (node (lf 3490133) (lf 134156257230956) (lf 3490133) (lf 3490133))) (node (node (lf 11879686313) (lf 9297978755151535980574) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 8559982879317617229832) (lf 16174948497) (lf 16174948497)) (node (lf 138555110105300) (lf 9076563780872066908186) (lf 138555110105300) (lf 138555110105300)) (lf 3441023))))) (node (node (node (node (node (lf 1613961) (lf 5829855753602429288464) (lf 1613961) (lf 1613961)) (node (lf 16174686353) (lf 8855337962174994251806) (lf 16174686353) (lf 16174686353)) (node (lf 185823237144659) (lf 7748371176069194350600) (lf 185823237144659) (lf 185823237144659)) (node (lf 2023543) (lf 107762474844186) (lf 2023543) (lf 2023543))) (node (node (lf 14295670933) (lf 7600959357463881646096) (lf 14295670933) (lf 14295670933)) (node (lf 135802505322647) (lf 8043735271623384268840) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885015) (lf 107763280150566) (lf 16711885015) (lf 16711885015)) (node (lf 69827243663423) (lf 97867675353126) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 105014032031895) (lf 7379508360984463310872) (lf 105014032031895) (lf 105014032031895)) (node (lf 12685107373) (lf 9371864819434403758126) (lf 12685107373) (lf 12685107373)) (node (lf 8523604047) (lf 7748380186566983991310) (lf 8523604047) (lf 8523604047)) (node (lf 3326251) (lf 9224471008630530801706) (lf 3326251) (lf 3326251))) (node (node (lf 12483674283) (lf 7822203199355556839452) (lf 12483674283) (lf 12483674283)) (node (lf 14631403723) (lf 7896161339924160348238) (lf 14631403723) (lf 14631403723)) (node (lf 13429788193594314408012) (lf 134150351650836) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3473755) (lf 137454926381166) (lf 3473755) (lf 3473755)))) (node (node (node (lf 40134926016521) (lf 6641530507245635469328) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987412501) (lf 7379472340983537303592) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045637) (lf 7231925392399170682888) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554793) (lf 6272640672762163413028) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 117659959230615) (lf 6346382606463792283672) (lf 117659959230615) (lf 117659959230615)) (node (lf 12416639145) (lf 7379508371979579588652) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825608357357895706) (lf 137450899849266) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3350935) (lf 137450094542886) (lf 3350935) (lf 3350935))) (node (node (lf 160532187676709) (lf 7822320290746845429784) (lf 160532187676709) (lf 160532187676709)) (node (lf 8523341871) (lf 7379535397975390371892) (lf 8523341871) (lf 8523341871)) (node (lf 729169) (lf 135249460641806) (lf 729169) (lf 729169)) (node (lf 3506487) (lf 9224317890641246437426) (lf 3506487) (lf 3506487))) (node (node (lf 846773498580123812) (lf 7822320292945868685340) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8707854109071898132676) (lf 97865662087176) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574767) (lf 8781343815899115896854) (lf 69826572574767) (lf 69826572574767)) (node (lf 3211625) (lf 9224444009022999085138) (lf 3211625) (lf 3211625)))) (node (node (node (lf 113810124972175) (lf 7600815242275805528080) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702591025301) (lf 7379508369780556333096) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007206597) (lf 8560235080896750436360) (lf 134705007206597) (lf 134705007206597)) (node (lf 13946297033705294348346) (lf 9224137738959569895460) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 119309428007049) (lf 6420223625954293252120) (lf 119309428007049) (lf 119309428007049)) (node (lf 94905178124558541550600218) (lf 9371846803936382615596) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407790235) (lf 127557442535506) (lf 138003407790235) (lf 138003407790235)) (node (lf 3473689) (lf 7231925411090868355114) (lf 3473689) (lf 3473689))) (node (node (lf 1384489) (lf 9298122867041077215256) (lf 1384489) (lf 1384489)) (node (lf 1564849) (lf 8043735278220454035508) (lf 1564849) (lf 1564849)) (node (lf 135255904026790) (lf 84672327663636) (lf 135255904026790) (lf 135255904026790)) (node (lf 3424585) (lf 8781560013969997512772) (lf 3424585) (lf 3424585))) (node (node (lf 97318524477583) (lf 9372026939125384740892) (lf 97318524477583) (lf 97318524477583)) (node (lf 131406606491851) (lf 78074452492296) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203773255855) (lf 7453367393773962166294) (lf 140203773255855) (lf 140203773255855)) (lf 3178869))) (node (node (node (lf 114361021636744) (lf 7527055287578597376016) (lf 114361021636744) (lf 114361021636744)) (node (lf 65425170161703) (lf 7822320299542938452008) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976631447) (lf 129752305074196) (lf 122609976631447) (lf 122609976631447)) (node (lf 14020088513050675216444) (lf 135250937036836) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 119859250954395) (lf 7379472332187444281368) (lf 119859250954395) (lf 119859250954395)) (node (lf 138001260044443) (lf 7822230230848925761582) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832853205) (lf 6272568603073497448462) (lf 14832853205) (lf 14832853205)) (node (lf 3195173) (lf 127554758180906) (lf 3195173) (lf 3195173))) (node (node (lf 128105521160329) (lf 7379454319987958022172) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035269) (lf 9371900854828492554298) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117024664621220008) (lf 7231889370199221420052) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3539279) (lf 129756465823826) (lf 3539279) (lf 3539279))) (node (node (lf 3288719377) (lf 9297942726354516951070) (lf 3288719377) (lf 3288719377)) (node (lf 5436416017) (lf 6051207670890045292552) (lf 5436416017) (lf 5436416017)) (node (lf 1085497268139327664) (lf 9002956946363166375958) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 3342715)))) (node (node (node (node (lf 107763146588296) (lf 6641512492847125954576) (lf 107763146588296) (lf 107763146588296)) (node (lf 168228903354419) (lf 7896134291938117009438) (lf 168228903354419) (lf 168228903354419)) (node (lf 119861130461395) (lf 7231871349203642138632) (lf 119861130461395) (lf 119861130461395)) (node (lf 1684412239320891446) (lf 9224254827052323602458) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 30238650343447) (lf 9298059812248247402512) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 8855401018067335692328) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368537) (lf 130853024677926) (lf 14564368537) (lf 14564368537)) (node (lf 140204578889967) (lf 107763280150566) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 105014031999119) (lf 7896017195049270280216) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058205) (lf 8043735274921919152174) (lf 12685058205) (lf 12685058205)) (node (lf 14967070927) (lf 93468018163726) (lf 14967070927) (lf 14967070927)) (node (lf 3359023) (lf 9076680887656518287410) (lf 3359023) (lf 3359023))) (node (node (lf 59926403964965) (lf 7379508363183486566428) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162635) (lf 9298122900026426048596) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091565) (lf 8560235087493820203028) (lf 139104396091565) (lf 139104396091565)) (node (lf 3440993) (lf 8707809069770579001418) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13490069641) (lf 8855139796094808195088) (lf 13490069641) (lf 13490069641)) (node (lf 64325524299813) (lf 9371720700947792756776) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762974726246480931749908) (lf 9002812823478508863496) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641107641) (lf 7453232293481722200100) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 13745439023113) (lf 7895909108658213191704) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 9371756731943835041836) (lf 12416622745) (lf 12416622745)) (node (lf 138003542139083) (lf 129755526299716) (lf 138003542139083) (lf 138003542139083)) (node (lf 3358983) (lf 9076707902657212792870) (lf 3358983) (lf 3358983))) (node (node (lf 12148121765) (lf 9298059816646293913624) (lf 12148121765) (lf 12148121765)) (node (lf 12819325087) (lf 7527172400960118521908) (lf 12819325087) (lf 12819325087)) (node (lf 1827025) (lf 9076707889463073259534) (lf 1827025) (lf 1827025)) (node (lf 3350935) (lf 9224480020227832070194) (lf 3350935) (lf 3350935))) (node (node (lf 1062952877965025444) (lf 7822347314543632957468) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1062970472097464516) (lf 115457848393736) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503584177088541573198) (lf 7231871356900223533078) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3211631) (lf 9224471046013926146158) (lf 3211631) (lf 3211631)))) (node (node (node (lf 113260302041231) (lf 9297915697060171284496) (lf 113260302041231) (lf 113260302041231)) (node (lf 9002857885867424759972) (lf 7896017203845363302440) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8117540287063797563540) (lf 91268994875406) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140204578660539) (lf 107763145932836) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1269787) (lf 7379454317788934766616) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 8855355984270085161004) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029609626) (lf 137454926381166) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277083) (lf 8781451913285289263146) (lf 3277083) (lf 3277083))) (node (node (lf 57727112241189) (lf 9372080980121890029592) (lf 57727112241189) (lf 57727112241189)) (node (lf 104466222612656) (lf 9298059833138968330294) (lf 104466222612656) (lf 104466222612656)) (node (lf 66527500509225) (lf 7748371182666264117268) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162443) (lf 8781713136357328388164) (lf 3162443) (lf 3162443))) (node (node (lf 131403384971431) (lf 7379454321087469649950) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978771065200842) (lf 5534689829625983565832) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 13577312605488510795824) (lf 115458787917846) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3162487))) (node (node (node (lf 46732801155093) (lf 6715425569931664982032) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957927) (lf 9371846801737359360040) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108004270019068054) (lf 107762206408726) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 139105067245789) (lf 9002956954059747770404) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1279072875734867988) (lf 7895981166252251250712) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 9224227824150619963546) (lf 7527091332868290822190) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832804045) (lf 7748308128972945932302) (lf 14832804045) (lf 14832804045)) (node (lf 3326245) (lf 135251339690026) (lf 3326245) (lf 3326245))) (node (node (lf 8560118009301034107016) (lf 7895963154052764991516) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1044949476249731208) (lf 8855365006862502707272) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315742763) (lf 97866467393556) (lf 7315742763) (lf 7315742763)) (node (lf 3277139) (lf 137453047332946) (lf 3277139) (lf 3277139))) (node (node (lf 3288670225) (lf 7822230222052832739358) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 82472499068936) (lf 16174948559) (lf 16174948559)) (node (lf 1675407239156768820) (lf 90170288537626) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3441021)))) (node (node (node (node (lf 188431) (lf 7600743184681767469072) (lf 188431) (lf 188431)) (node (lf 102266796671155) (lf 9298113863140357341214) (lf 102266796671155) (lf 102266796671155)) (node (lf 14631485651) (lf 8560036922513145774088) (lf 14631485651) (lf 14631485651)) (node (lf 16712130743) (lf 129752707727386) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838725143) (lf 7896161305839299887120) (lf 5838725143) (lf 5838725143)) (node (lf 3825655861) (lf 9372026945722454507560) (lf 3825655861) (lf 3825655861)) (node (lf 9150562459341049888920) (lf 130853293113386) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140204578824383) (lf 9002893904764476096550) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 999886538786652302) (lf 7600878297068635340824) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16980091037) (lf 9298122879135705120814) (lf 16980091037) (lf 16980091037)) (node (lf 17114587351) (lf 97866064740366) (lf 17114587351) (lf 17114587351)) (node (lf 3227955) (lf 127555295051826) (lf 3227955) (lf 3227955))) (node (node (lf 11068532865974057410596) (lf 9371756723147742019612) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 12249124504285802504260) (lf 9298239994716249522262) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 138554573168812) (lf 9003056024455457079316) (lf 138554573168812) (lf 138554573168812)) (node (lf 3539297) (lf 9224434997425697816650) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1171471) (lf 7822131135164449013776) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 7527055300772736909352) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307530389) (lf 111059801817096) (lf 119311307530389) (lf 119311307530389)) (node (lf 1121531563521802424) (lf 9002758795676143108132) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84122774184073) (lf 6420178589958019465240) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622809) (lf 7896026213243641315372) (lf 16711622809) (lf 16711622809)) (node (lf 138003676356819) (lf 1720402) (lf 138003676356819) (lf 138003676356819)) (node (lf 3457297) (lf 9002956955159259398182) (lf 3457297) (lf 3457297))) (node (node (lf 3154452519) (lf 9371864807339775852568) (lf 3154452519) (lf 3154452519)) (node (lf 17114325175) (lf 9371846808334429126708) (lf 17114325175) (lf 17114325175)) (node (lf 122060556402896) (lf 9224443971639603740686) (lf 122060556402896) (lf 122060556402896)) (node (lf 3473729) (lf 129755526299716) (lf 3473729) (lf 3473729))) (node (node (lf 61026049810471) (lf 7896161312436369653788) (lf 61026049810471) (lf 61026049810471)) (node (lf 61029271330891) (lf 135249057988616) (lf 61029271330891) (lf 61029271330891)) (node (lf 17114734831) (lf 93468555034646) (lf 17114734831) (lf 17114734831)) (lf 3309935))) (node (node (node (lf 44531361898505) (lf 6715389541134645952528) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857885867424645268) (lf 7822239234749645635624) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 127552879132686) (lf 1761367) (lf 1761367)) (node (lf 138555311210682) (lf 9002893903664964468772) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1270064576834289691) (lf 7895963151853741735960) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 105015911276699) (lf 7896161321232462676012) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869909) (lf 7453151216593801478158) (lf 6241869909) (lf 6241869909)) (node (lf 3440925) (lf 7748515309948968140842) (lf 3440925) (lf 3440925))) (node (node (lf 89464347826477860678582280) (lf 7822131141761518780444) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 178126521434181) (lf 9298086854736732602422) (lf 178126521434181) (lf 178126521434181)) (node (lf 1621361843598065704) (lf 7231871355800711905300) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3293515) (lf 115462277578826) (lf 3293515) (lf 3293515))) (node (node (lf 105015105872015) (lf 7895963155152276619294) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712209) (lf 6567707497755597504520) (lf 1712209) (lf 1712209)) (node (lf 132507192107185) (lf 134150485868566) (lf 132507192107185) (lf 132507192107185)) (lf 3309943))) (node (node (node (lf 10537345173) (lf 7896017190651223769104) (lf 10537345173) (lf 10537345173)) (node (lf 135802102669463) (lf 8043699242826365239336) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401685) (lf 1261594) (lf 5973401685) (lf 5973401685)) (node (lf 139104664527069) (lf 7231889380094826070054) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 120958896808090) (lf 7379481339386699038744) (lf 120958896808090) (lf 120958896808090)) (node (lf 8389107771) (lf 7822257252446690033710) (lf 8389107771) (lf 8389107771)) (node (lf 14832738461) (lf 6125057700878335901710) (lf 14832738461) (lf 14832738461)) (node (lf 3424553) (lf 9224281857446180896810) (lf 3424553) (lf 3424553))) (node (node (lf 1342130966160048171) (lf 7379472334386467536924) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 50033081294923) (lf 8855392028460266979400) (lf 50033081294923) (lf 50033081294923)) (node (lf 8255266891) (lf 9224173758960495902740) (lf 8255266891) (lf 8255266891)) (node (lf 3391829) (lf 135255500439656) (lf 3391829) (lf 3391829))) (node (node (lf 11879702697) (lf 7822239229252087496734) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 8781325793804024987656) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028021) (lf 7231889373497756303386) (lf 139104933028021) (lf 139104933028021)) (lf 3359103)))) (node (node (node (node (lf 1122313) (lf 9297843639466133225488) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 9372080983420424912926) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 9224119709167897591816) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 137449289236506) (lf 16577650871) (lf 16577650871))) (node (node (lf 118208171548823) (lf 9298122862643030704144) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825639449) (lf 7527055302971760164908) (lf 3825639449) (lf 3825639449)) (node (lf 50033349713947) (lf 111062620389426) (lf 50033349713947) (lf 50033349713947)) (node (lf 1148555359906676926) (lf 129753513033766) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1351717) (lf 9297978751853001097240) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 7379517383576880857140) (lf 4228309039) (lf 4228309039)) (node (lf 17114587295) (lf 127552879132686) (lf 17114587295) (lf 17114587295)) (node (lf 3391797) (lf 135251876560946) (lf 3391797) (lf 3391797))) (node (node (lf 130303739125925) (lf 9297978754052024352796) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 81372987424776) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 9224470996535902896148) (lf 1957999) (lf 1957999)) (node (lf 3260771) (lf 8781695129655400267858) (lf 3260771) (lf 3260771)))) (node (node (node (lf 5301854223) (lf 6641584550441164013584) (lf 5301854223) (lf 5301854223)) (node (lf 99517816152213) (lf 8043564134837543878696) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470319301) (lf 130851011411976) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727732002907) (lf 93469494558756) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 119307280507017) (lf 7822131139562495524888) (lf 119307280507017) (lf 119307280507017)) (node (lf 67623924949035) (lf 7527172396562072010796) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003676356763) (lf 1998964) (lf 138003676356763) (lf 138003676356763)) (node (lf 3293461) (lf 9224434977634488516646) (lf 3293461) (lf 3293461))) (node (node (lf 100617059377319) (lf 7896161310237346398232) (lf 100617059377319) (lf 100617059377319)) (node (lf 466993) (lf 9371864822732938641460) (lf 466993) (lf 466993)) (node (lf 1908903) (lf 7231799298206673846292) (lf 1908903) (lf 1908903)) (node (lf 3178821) (lf 137452107808836) (lf 3178821) (lf 3178821))) (node (node (lf 91277957943850287122137102) (lf 8855401011470265925660) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12322920488879407095822) (lf 6051171642093026263048) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 132507191861423) (lf 9224137731262988501014) (lf 132507191861423) (lf 132507191861423)) (lf 3457393))) (node (node (node (lf 114908697059465) (lf 7895981161854204739600) (lf 114908697059465) (lf 114908697059465)) (node (lf 65425170161715) (lf 9371765736944066543656) (lf 65425170161715) (lf 65425170161715)) (node (lf 12618104422856315822102) (lf 97866467393556) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 68727732084829) (lf 127554355527716) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 120409073901723) (lf 6420241640352802766872) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001528610971) (lf 9371909854331165917228) (lf 138001528610971) (lf 138001528610971)) (node (lf 8389369941) (lf 9002677718788222386190) (lf 8389369941) (lf 8389369941)) (node (lf 3440927) (lf 9076680883258471776298) (lf 3440927) (lf 3440927))) (node (node (lf 92919941079177) (lf 9371657643955939688476) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 9371900852629469298742) (lf 1646665) (lf 1646665)) (node (lf 16712016073) (lf 8560036929110215540756) (lf 16712016073) (lf 16712016073)) (node (lf 3490125) (lf 134153975529546) (lf 3490125) (lf 3490125))) (node (node (lf 8781505959783715618958) (lf 7822194193255813709854) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465169) (lf 8559955857719852957704) (lf 5436465169) (lf 5436465169)) (node (lf 1085498367919587536) (lf 8781559988681230073878) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3219847))) (node (node (node (lf 117110136316053) (lf 9297978747454954586128) (lf 117110136316053) (lf 117110136316053)) (node (lf 100617327796375) (lf 8855364989270316662824) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385241) (lf 1343524) (lf 5973385241) (lf 5973385241)) (node (lf 1139548160517701820) (lf 8560054953404329705510) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10551960982613777399830) (lf 7895990173451506008088) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094009373) (lf 8855337970971087274030) (lf 4094009373) (lf 4094009373)) (node (lf 8523604059) (lf 6272640660667535507470) (lf 8523604059) (lf 8523604059)) (node (lf 3195179) (lf 9224434979833511772202) (lf 3195179) (lf 3195179))) (node (node (lf 102266259734699) (lf 6641611578635998052380) (lf 102266259734699) (lf 102266259734699)) (node (lf 1486246157188972619) (lf 9298122893429356281928) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 62129722712141) (lf 115458653700116) (lf 62129722712141) (lf 62129722712141)) (node (lf 3539285) (lf 135255768875116) (lf 3539285) (lf 3539285))) (node (node (lf 11879686289) (lf 9371783745845017919518) (lf 11879686289) (lf 11879686289)) (node (lf 8855378520966094717072) (lf 6272631650169745866760) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 138555110105268) (lf 7231925402294775332890) (lf 138555110105268) (lf 138555110105268)) (lf 3473791))))) (node (node (node (node (node (lf 1351829) (lf 6198790635077291409424) (lf 1351829) (lf 1351829)) (node (lf 8855234388183685070992) (lf 9298059819944828796958) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 185823505580115) (lf 9002749773083725561864) (lf 185823505580115) (lf 185823505580115)) (node (lf 66528440148023) (lf 7453367395972985421850) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 954862087519273109) (lf 7822320286348798918672) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 7010591510958326464662) (lf 8855392010868080934952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384921) (lf 1359910) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544902398014) (lf 7453286337776762372134) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 122606218076311) (lf 7527082313574408159256) (lf 122606218076311) (lf 122606218076311)) (node (lf 12685107357) (lf 7822347324439237607470) (lf 12685107357) (lf 12685107357)) (node (lf 6375989279) (lf 8781397854696597929998) (lf 6375989279) (lf 6375989279)) (node (lf 3391789) (lf 107764085456946) (lf 3391789) (lf 3391789))) (node (node (lf 1417261) (lf 7895990175650529263644) (lf 1417261) (lf 1417261)) (node (lf 14631420107) (lf 8855392031758801862734) (lf 14631420107) (lf 14631420107)) (node (lf 13429734148749316948012) (lf 135249863294996) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3318163) (lf 135256305746036) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926082057) (lf 7379400270195359711248) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339638464533) (lf 7527046293573482151976) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132995510293) (lf 97865662087176) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775554777) (lf 6567788577942053109796) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 963870386419859607) (lf 6715317487938654404632) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416639129) (lf 7527082324569524437036) (lf 12416639129) (lf 12416639129)) (node (lf 121510733439179) (lf 1605700) (lf 121510733439179) (lf 121510733439179)) (node (lf 3482023) (lf 7748542329347709157414) (lf 3482023) (lf 3482023))) (node (node (lf 99517413531813) (lf 7896107267041817853976) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341855) (lf 7527109350565335220276) (lf 8523341855) (lf 8523341855)) (node (lf 1585318752055656528) (lf 137448483930126) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3522871) (lf 9003056040948131495986) (lf 3522871) (lf 3522871))) (node (node (lf 1062946280693907620) (lf 7896107269240841109532) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 990906280989769924) (lf 107761266884616) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129856700463) (lf 9224065673668950442006) (lf 62129856700463) (lf 62129856700463)) (node (lf 3309929) (lf 9224480037820018114642) (lf 3309929) (lf 3309929)))) (node (node (node (lf 113811198713999) (lf 7822176171160722800656) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702859460757) (lf 7527082322370501181480) (lf 134702859460757) (lf 134702859460757)) (node (lf 134705007206549) (lf 9002956938666584981512) (lf 134705007206549) (lf 134705007206549)) (node (lf 13946306040904549089338) (lf 97867541135396) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 828746454143238280) (lf 6641584554839210524696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103916399648939) (lf 7600977387255553949740) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675210) (lf 130857453863016) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490073) (lf 97867943788586) (lf 3490073) (lf 3490073))) (node (node (lf 26940786663461) (lf 9371909843336049639448) (lf 26940786663461) (lf 26940786663461)) (node (lf 1548473) (lf 8855392017465150701620) (lf 1548473) (lf 1548473)) (node (lf 1908841) (lf 6125057704176870785044) (lf 1908841) (lf 1908841)) (node (lf 3457353) (lf 9076707919149887209540) (lf 3457353) (lf 3457353))) (node (node (lf 131403519221903) (lf 9372080982320913285148) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439694991) (lf 7748272096877392019464) (lf 122609439694991) (lf 122609439694991)) (node (lf 1144046262788145326) (lf 7748515298953851863062) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3277173))) (node (node (node (lf 1220629) (lf 7822203192758487072784) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 7896107275837910876200) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164759) (lf 134150351650836) (lf 135804116164759) (lf 135804116164759)) (node (lf 14020088513050138345532) (lf 137449960325156) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 119859250970779) (lf 7527046284777389129752) (lf 119859250970779) (lf 119859250970779)) (node (lf 7010609527555859234970) (lf 7896017207143898185774) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832853197) (lf 6567716508253387145230) (lf 14832853197) (lf 14832853197)) (node (lf 3227941) (lf 129753781469226) (lf 3227941) (lf 3227941))) (node (node (lf 6789194545579406164104) (lf 7527028272577902870556) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107668906181) (lf 7822338331533634011208) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 93468420816916) (lf 7449976939) (lf 7449976939)) (node (lf 3162451) (lf 130855977467986) (lf 3162451) (lf 3162451))) (node (node (lf 7583703087) (lf 9371729702649489375262) (lf 7583703087) (lf 7583703087)) (node (lf 7583965201) (lf 6124994647185017716744) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 9224317875248083648534) (lf 2007157) (lf 2007157)) (lf 3375485)))) (node (node (node (node (lf 122889) (lf 6715299469142098378768) (lf 122889) (lf 122889)) (node (lf 168229171789875) (lf 9298086841542593069086) (lf 168229171789875) (lf 168229171789875)) (node (lf 119861130461395) (lf 91268592222216) (lf 119861130461395) (lf 119861130461395)) (node (lf 1684415537855774774) (lf 111061009776666) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 47830836387863) (lf 9371846788543219826704) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 9298122875837170237480) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885001) (lf 1392682) (lf 16711885001) (lf 16711885001)) (node (lf 140204578889951) (lf 7453367402570055188518) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 122606218043535) (lf 9371756720948718764056) (lf 122606218043535) (lf 122606218043535)) (node (lf 16980091061) (lf 8855392014166615818286) (lf 16980091061) (lf 16980091061)) (node (lf 17114587355) (lf 7453250295785603809294) (lf 17114587355) (lf 17114587355)) (node (lf 3457327) (lf 9224254840246463135794) (lf 3457327) (lf 3457327))) (node (node (lf 59927477723179) (lf 7527082315773431414812) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928551710789) (lf 9371909876321398472788) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057627309) (lf 8707809040083765051412) (lf 132507057627309) (lf 132507057627309)) (node (lf 3473761) (lf 8781596046065551425610) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13490135177) (lf 9297861653864642740240) (lf 13490135177) (lf 13490135177)) (node (lf 64324987297813) (lf 6641611585233067819048) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 107761266884616) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136904835801273) (lf 7748380198661611896868) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10330573028832560988180) (lf 8855139800492854706200) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16711622837) (lf 7379517379178834346028) (lf 16711622837) (lf 16711622837)) (node (lf 121510733373595) (lf 130855037943876) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375377) (lf 9224281855247157641254) (lf 3375377) (lf 3375377))) (node (node (lf 98967590600869) (lf 9371846792941266337816) (lf 98967590600869) (lf 98967590600869)) (node (lf 17114325179) (lf 7600959377255090946100) (lf 17114325179) (lf 17114325179)) (node (lf 1810649) (lf 9224281842053018107918) (lf 1810649) (lf 1810649)) (node (lf 3375425) (lf 111063828348996) (lf 3375425) (lf 3375425))) (node (node (lf 1433647) (lf 7896134290838605381660) (lf 1433647) (lf 1433647)) (node (lf 1062970472298815684) (lf 127552476479496) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 13503584177088541573166) (lf 91269531746326) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3244399))) (node (node (node (lf 113261375783055) (lf 9371702673355143708688) (lf 113261375783055) (lf 113261375783055)) (node (lf 9002857885867424759956) (lf 9371756729744811786280) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9002984002601856041108) (lf 93468018163726) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139654890217690) (lf 7748515306650433257508) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 50029859676187) (lf 7527028270378879615000) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001394393259) (lf 9371864818334892130348) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224362949183415074970) (lf 6051198666989325418510) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293467) (lf 9224173771055123808298) (lf 3293467) (lf 3293467))) (node (node (lf 57727112241161) (lf 6420178592157042720796) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 9371846809433940754486) (lf 1613893) (lf 1613893)) (node (lf 1621361844068098120) (lf 8560027921910960783380) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3195211) (lf 9076861041537218084932) (lf 3195211) (lf 3195211))) (node (node (lf 105015105904783) (lf 7527028273677414498334) (lf 105015105904783) (lf 105015105904783)) (node (lf 1071971074416656526) (lf 6051198663690790535176) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13577312605488242360368) (lf 127553416003606) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3211639))) (node (node (node (lf 46732801187861) (lf 7379508356586416799760) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957911) (lf 7600977385056530694184) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568621101206) (lf 1228822) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 139105067245757) (lf 9003056033251550101540) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914386186389) (lf 9371720692151699734552) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548349) (lf 7822239238048180518958) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 8707538820807587446798) (lf 16980353237) (lf 16980353237)) (node (lf 3162407) (lf 137450362978346) (lf 3162407) (lf 3162407))) (node (node (lf 1400875) (lf 9297915703657241051164) (lf 1400875) (lf 1400875)) (node (lf 1044953874296242312) (lf 9298086864632337252424) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8255299691) (lf 7453286327881157722132) (lf 8255299691) (lf 8255299691)) (node (lf 3293523) (lf 129757942218856) (lf 3293523) (lf 3293523))) (node (node (lf 7583703081) (lf 7896017198347805163550) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 7453160220494521352200) (lf 14027448465) (lf 14027448465)) (node (lf 1675405039931916340) (lf 6567788572444494970906) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3473789)))) (node (node (node (node (lf 319503) (lf 7822104113566684741648) (lf 319503) (lf 319503)) (node (lf 12215287987) (lf 9298122870339612098590) (lf 12215287987) (lf 12215287987)) (node (lf 1744981) (lf 8707610875103090622472) (lf 1744981) (lf 1744981)) (node (lf 136905775308983) (lf 130852219371546) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47832447049751) (lf 8855391997673941401616) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655849) (lf 9372080988917983051816) (lf 3825655849) (lf 3825655849)) (node (lf 1794139) (lf 137450362978346) (lf 1794139) (lf 1794139)) (node (lf 140204578693311) (lf 111061815083046) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 999903581552459926) (lf 7822239225953552613400) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564735) (lf 8855419035764380090414) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 107761669537806) (lf 14967038111) (lf 14967038111)) (node (lf 3277107) (lf 129754318340146) (lf 3277107) (lf 3277107))) (node (node (lf 97318390292645) (lf 7822239228152575868956) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 9372081014206750490710) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957301805228) (lf 9003074038853966594068) (lf 131957301805228) (lf 131957301805228)) (node (lf 3162467) (lf 9076870052035007725642) (lf 3162467) (lf 3162467)))) (node (node (node (lf 25840603766799) (lf 9297870661063897497616) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025331) (lf 7600842277067709333544) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510330785989) (lf 115457848393736) (lf 121510330785989) (lf 121510330785989)) (node (lf 1121531562716496056) (lf 9224119724561060380708) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 101715094462613) (lf 6641539518842936737816) (lf 101715094462613) (lf 101715094462613)) (node (lf 1531963) (lf 7527109346167288709164) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 1900648) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490065) (lf 8781695105466144456742) (lf 3490065) (lf 3490065))) (node (node (lf 3691323431) (lf 7822347312344609701912) (lf 3691323431) (lf 3691323431)) (node (lf 12819226783) (lf 7600977391653600460852) (lf 12819226783) (lf 12819226783)) (node (lf 2900074) (lf 9224470993237368012814) (lf 2900074) (lf 2900074)) (node (lf 3506497) (lf 130855037943876) (lf 3506497) (lf 3506497))) (node (node (lf 61026049810447) (lf 8043735265026314502172) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028197556239) (lf 5460875831733246869512) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194319) (lf 7453250300183650320406) (lf 16175194319) (lf 16175194319)) (lf 3342703))) (node (node (node (lf 1225023082331250702) (lf 7379472327789397770256) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 1499191) (lf 7896026211044618059816) (lf 1499191) (lf 1499191)) (node (lf 65426915254355) (lf 82473304375316) (lf 65426915254355) (lf 65426915254355)) (node (lf 139654822838458) (lf 9224254832549881741348) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 102815008792731) (lf 8855193843688383250456) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001528610995) (lf 8043735273822407524396) (lf 138001528610995) (lf 138001528610995)) (node (lf 6241869901) (lf 7748299121773691174926) (lf 6241869901) (lf 6241869901)) (node (lf 3473693) (lf 8707746001783609655338) (lf 3473693) (lf 3473693))) (node (node (lf 89464347826477860678565896) (lf 7895918118056491204636) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 178126521466949) (lf 7896161326730020814902) (lf 178126521466949) (lf 178126521466949)) (node (lf 16712081641) (lf 91269397528596) (lf 16712081641) (lf 16712081641)) (node (lf 3342667) (lf 127556905664586) (lf 3342667) (lf 3342667))) (node (node (lf 7010555477762724118670) (lf 8855193846986918133790) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465229) (lf 81372987424776) (lf 5436465229) (lf 5436465229)) (node (lf 132507057856721) (lf 135249997512726) (lf 132507057856721) (lf 132507057856721)) (lf 3342711))) (node (node (node (lf 99516339658901) (lf 9371756716550672252944) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015642841255) (lf 9371864816135868874792) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401673) (lf 137449289236506) (lf 5973401673) (lf 5973401673)) (node (lf 139104664527037) (lf 93469628776486) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 120958896808084) (lf 7527055291976643887128) (lf 120958896808084) (lf 120958896808084)) (node (lf 4094074925) (lf 7527172397661583638574) (lf 4094074925) (lf 4094074925)) (node (lf 16980353181) (lf 7231862345302922264590) (lf 16980353181) (lf 16980353181)) (node (lf 3457321) (lf 9002956957358282653738) (lf 3457321) (lf 3457321))) (node (node (lf 1342130966965354539) (lf 7527046286976412385308) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 58829979623499) (lf 9298113886230101524552) (lf 58829979623499) (lf 58829979623499)) (node (lf 8255266859) (lf 107762072190996) (lf 8255266859) (lf 8255266859)) (node (lf 3424597) (lf 137454523727976) (lf 3424597) (lf 3424597))) (node (node (lf 11879702673) (lf 7896026205547059920926) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 6125012661583527231496) (lf 16174948553) (lf 16174948553)) (node (lf 136905641074869) (lf 93468823470106) (lf 136905641074869) (lf 136905641074869)) (lf 3383707)))) (node (node (node (node (lf 2751668233) (lf 9371630615761105649680) (lf 2751668233) (lf 2751668233)) (node (lf 33538661834789) (lf 6420241649148895789096) (lf 33538661834789) (lf 33538661834789)) (node (lf 46734814781461) (lf 7231889363602151653384) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144050661371592886) (lf 9224434971037418749978) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 118209782210711) (lf 9298239956233342550032) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825541145) (lf 7600842279266732589100) (lf 3825541145) (lf 3825541145)) (node (lf 67626072694811) (lf 115460666966066) (lf 67626072694811) (lf 67626072694811)) (node (lf 1148553160883421374) (lf 130853024677926) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 29140078370853) (lf 9371765728147973521432) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309023) (lf 7527091336166825705524) (lf 4228309023) (lf 4228309023)) (node (lf 778333) (lf 129751902421006) (lf 778333) (lf 778333)) (node (lf 3424565) (lf 137450899849266) (lf 3424565) (lf 3424565))) (node (node (lf 130304812884139) (lf 7379535384781250838556) (lf 130304812884139) (lf 130304812884139)) (node (lf 130306960629963) (lf 82472499068936) (lf 130306960629963) (lf 130306960629963)) (node (lf 69826572574827) (lf 6272586621870053474326) (lf 69826572574827) (lf 69826572574827)) (node (lf 3309923) (lf 8781713144053909782610) (lf 3309923) (lf 3309923)))) (node (node (node (lf 5301985295) (lf 6862945479326081286160) (lf 5301985295) (lf 5301985295)) (node (lf 134702322573477) (lf 9297942731852075089960) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470319253) (lf 134149546344456) (lf 134704470319253) (lf 134704470319253)) (node (lf 69827243499579) (lf 7453250307880231714852) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 119309428007063) (lf 9297870665461944008728) (lf 119309428007063) (lf 119309428007063)) (node (lf 67623924949019) (lf 7600959372857044434988) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003407855819) (lf 2015350) (lf 138003407855819) (lf 138003407855819)) (node (lf 3375385) (lf 9003083055948826001446) (lf 3375385) (lf 3375385))) (node (node (lf 12282306727) (lf 9298113859841822457880) (lf 12282306727) (lf 12282306727)) (node (lf 1441185969646010416) (lf 7822347327737772490804) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 2023663) (lf 82473304375316) (lf 2023663) (lf 2023663)) (node (lf 3227973) (lf 7748542345840383574084) (lf 3227973) (lf 3227973))) (node (node (lf 97318524510375) (lf 9298122869240100470812) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405666967755) (lf 6124958618387998687240) (lf 131405666967755) (lf 131405666967755)) (node (lf 17114718415) (lf 97866601611286) (lf 17114718415) (lf 17114718415)) (lf 3482023))) (node (node (node (lf 114910844559503) (lf 9371720687753653223440) (lf 114910844559503) (lf 114910844559503)) (node (lf 30239992635415) (lf 7379535391378320605224) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415315) (lf 107762072190996) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732084797) (lf 129753378816036) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 102265185861787) (lf 6641602569237720039448) (lf 102265185861787) (lf 102265185861787)) (node (lf 102816351084699) (lf 7379508373079091216430) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820701) (lf 9224038647673139658766) (lf 6241820701) (lf 6241820701)) (node (lf 3490079) (lf 9224254835848416624682) (lf 3490079) (lf 3490079))) (node (node (lf 128104447402149) (lf 6346436651858344083484) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259970569) (lf 9298239977124063477814) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016041) (lf 8781397857995132813332) (lf 16712016041) (lf 16712016041)) (node (lf 3359055) (lf 135253487173706) (lf 3359055) (lf 3359055))) (node (node (lf 1450033) (lf 6715398556030482104350) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 8781316786604770230280) (lf 5436448841) (lf 5436448841)) (node (lf 1085498367919587504) (lf 9224281846451064619030) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3244411))) (node (node (node (lf 12147990677) (lf 9371765723749927010320) (lf 12147990677) (lf 12147990677)) (node (lf 135801968418983) (lf 9298086847040151207976) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973286937) (lf 134151425392676) (lf 5973286937) (lf 5973286937)) (node (lf 1139544861982818492) (lf 8781415882289246978086) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10551960982613777399822) (lf 8855220865286147522584) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107757) (lf 9298059828740921819182) (lf 8389107757) (lf 8389107757)) (node (lf 6376054863) (lf 7231871352502177021966) (lf 6376054863) (lf 6376054863)) (node (lf 3244331) (lf 9003083058147849257002) (lf 3244331) (lf 3244331))) (node (node (lf 102266259734699) (lf 6715398554930970476572) (lf 102266259734699) (lf 102266259734699)) (node (lf 120410416455883) (lf 9371909869724328706120) (lf 120410416455883) (lf 120410416455883)) (node (lf 68726792478765) (lf 127553281785876) (lf 68726792478765) (lf 68726792478765)) (node (lf 3424599) (lf 137454792163436) (lf 3424599) (lf 3424599))) (node (node (lf 16174686381) (lf 7600959365160463040542) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 6567779555349635563528) (lf 1728595) (lf 1728595)) (node (lf 136355885252788) (lf 97866870046746) (lf 136355885252788) (lf 136355885252788)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p28139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d8a396c7930e911b7e3c986de8e371cb438d46d18e5a1b42367c7870d9d1af63c386bc8ec31efc3b0475b8f7e1d6a387c7bf0e1d1c263df87088eff1f643bf47778fb21dda3a2c7d90e891c8e3ec87228f071fac3c147598fd61d6200dc7f700351e8e3d987c68d9b1ecc36646bb8f661aea3cfc7d10f551e563ee87a48f1f1f6c3e2478d8fb61e8a29bc79f0a6d149e3ca85268f171e3c29347898f1a149a39bc78b0a4d1cd63c48526867f1cdc19f46ad8e6a0cfa00dc6ad00351ebe2b787aea0470f8c84f41a9860a06a27dbc57906f52976188903c8deb1f6437a4739867e149c52e87388f37183c2048681092e195a397c72f067d1cee19f873b0e711c5e81187168f2f040c02646ff8c1e1a0432b46e3831a14dc3cd87970fa21f6c37f86e3026b05d409a81208fbf05340c681208edf14dc7e9879f0f361e1c3e8876f0fbe42c420447af8ae6159c77e43d38a6e3edc3d743cf87a614b41e74fd9871e3f62872c56f216d1c363fb870ca1c7115485d50c1a1820e1a870c4971f9100ae0b6802b0095437e0e590b4a1bb188c30647818ec21efc3c050db89820e1a3e9c7b30fa51f863d987e0a1b301ec0514fbb9f76404a86bc2df043543560c681769fcb3f9410750d384421a8282bc53720ae1b8a868c5671fd5433e3e887aea19b15bc341849f2189432e2b78683218943263418646a18f15d4250837ca18b191c351c6a30fbd430e06f82b71fa5430606e8052a17f09f405450bd820602a23f2c10301cd1c1638286470e5a1f9285dc79d081142e62bb8fc0a16f1a0c2d950b58206014a3d6c7dd0f5942ce1d8837c8f431e8429b50b18c12191a857c36b215b00141b850ab8af23f5a854c56d1f9d429e25085751f95169657c8b710b4a2db2852c06b053e02ca851c02303d641ea850c081062203da84fc1ef0a96174284ec52f21370c3407b509983fa018a3dac5710b620de43aa87b4a12f143c34f436f8a2a11a21b6c36d0a660dba84ac3f109ce14d2849c1e70b9942462fc84ef0cf506a60bd81a8a11f0d3411981a48ccf0c04333508d8a3a0cec29d869ea117120c289908987d614d21cac35107be0e52843c3d7008241d629390750201421623d835106c1420e23c808f015d03b617e80eca03308bc6b646b58a4e1ad4057474b8396061235cc6b90e761d2a370c06b09be1b4a36cc7c10d6f1e4c35b46ab8396014a075c4e3060219a407587f10f261b622a4c6ab0dc10a862a482a120321742840c2c102ed41fe143854305151bde3df86f68e670cfc05887330d871f64361507d8e660cfa83dc0b320f3016c3bdc6c30fb21aca354c6a90ef51c9e35587268e431fdc39046c78f261b1a83bc1e70ba141d636d87888d6b1b0c3ec878c8d4f1a9c35a50738f721b6e3fb86daa0b7416c3bb46d381661b4c07650718c1e1c4e38987cf8fba1f3a837c4051fe20832836c35720bb4174091506b8d561ae238ec2310e3a1b02834c73d06ad419e3cb85369faf14dc7eb83788da71b4c3f586c08f7b1a9c3de47478f7e1d1a832c169000605aa37cc6ab0df1418e0f883e70ba11fa63f587e8a0c341841ab46a18a6e1a843cb50618e86417e3768124a0bb1bac3a0c7870e81416e3ec87ec8d931aac364505986a61cf629b873d20af1f6c3cb505585c6086a829c2e301bd414608180e0a09f08bc092504d8a3214d281dc527207610ba824c52720921a1a825c5270d1641263fa8788a08f10442645045807600e445a41a983e606a2821c8bb006e23e2398c731067d3ee629b8fb902e941062e585b0a07f025c48a49ff86fe0eaa4f0c9ff007600e44f049ff93fe00dc57c5037a06e0cfa093c12702d929763558794946329741928a308e0f1fac383503d89ea03d281dc78b0eeb1fac3ba47918d521e44293475d8e161e4c3ae5039852a182419f868b206f1cbc3fac7f70fe940d61bf84c88e3b1fac38e503384620cfc38e87eb0e6140c62478636a05f03543b586cb8fa21b2a762c2bf1d8940b616b902b84ee086a814c1fb0616049c0d246d581da08c436a871f8fb21c7a813c30b03f60d32812c32905cd408e3d98700a0430cac1764113865a044a80fc7510ed54076280868a8e531fdc394501b85c2061280cc33f0f7a1efc39a50178fa21f7a80ac7b90ebf1fdc3af47a98fb61ea23ccc7990a6d404e0d981788d4b1a943824fcd8af20df47e681788ea31f443a8501184460492807c41d1ff51bb635286eca01b15cc7e0500b87120d5a350c6a10dc60492804c1250df73f8c37d5007880e40161ab8fc30ecd400e2d585a516a5400610e8fff841e3fc42034ffd8f0e1dba3cec79d0a6d3fee29b84070f3b1e743b6c7b30ed93fe62b98ff785763f4a7fac39d0b253fce20482111fe31dbc3c387189fdf05340914fed84c23f4e29b8fd304213fae3ce85369fd3088c7ee8fe7824a3f963888fe38fb61b8a7f0cfdd1fbf3f4c29b4fdd8446083a7edc009074d3f662b58fca9faf3edc3a84fd58a6e083c7e9c79d1fa31ecc38b4fcf9f7605da7e4cfc906f93f3638187558f0e1d527e5cfc906f53ec62b98fb09f931a8c3a84fc7871e3f161bd83570e9a3f0e3ed873c9f8314dc7dc81789f7f1f4437f46a38d463ef63cd85369f633ec47ddc5371f731bfc7dbc7d10f351bc63ee86f09f6b06d47d9c57302f13ec60da81789f5f0f8c0f7854b0b9d) (q (ReplayFast.packedGroup 6 0x41741aa51b9830e06028dbd05721e546d62108ffaa09314241939048a3670c9c34451b18a120c9c39c51af885241b28d6c957011a22b2453c951011e229a340c56b0d0146ae1728182a353116c88946d78d4e1b5a8d3c2c102f10bd617a8738a34b275453d80391091468e0c681211fc615b483351a19fc6048a8cfc49d080d467620e8354a3373f441065199871e0d4c3a0856b0a6d465e0c387daa32b116c85d5193836e3f028c8c4c10709463e7e18356a31b008c83d518b8f2a1e6284fc263213d1ea635281788b131ea42c451898f1e419a896c22f02450de62bc912d06f10f4e1e990e4a30f020407b51858ade14da8c1c18702411c163828178a3031074889517f8fd21cda8bec73d06a945ee15e8fd29fbf3f7c106517985ca06128bbc2df0309424e15e85771fd919860f390930f721f043e187f50e761e4433086889f7306d47dc51758ec21ff2358c7590d6117162e2869ea2e70aa431b433d8f161e2435386c300b20cf40595171830a0e0c024916f866e04622c3c5cb0f52161a0bac3b7036e05d23a8c4c308251546311855082eb3ef47df8751219e05d28b6c053009a45ae0fb8064a2a3004c00c8bec8d0332d429b874122a21a0417d51698212075402951678142453624380ca8b031fa439841758b0205d20c7c2fb001645340c78fbd0a6e1d443a08caf22530e3c8945165882e125c2095163802233c28b0c03b00b1457611e8218a29b14e417d9151000632dc29b87410a8245748a6515f898610528aed15b0fee2ea28adc013174d45561738656a29b32143fb8ba0a087098c1084cc5822e014a654c013187d1fae0098bae8e570c2c0f9834c831f1cac0c78f668f3f19648aa472b8a720bec0c791510a6e1d040018cc5175a1fdc65445c18a823a621c8c3bd202a173a0c7c18f22a20e4224cc6230aa90e362fc865484cb004c613418f8f360e348a88fbd0a6e1e647df87510f3e1d043e7817502f2063c15b914d06f23edc24b8499093a195c2e08017003209943f5840120851a060038ca721ea31822c2c26102750b0e20e85f084cb0adc31d86570caa1a0432c860f0b0a099413083db05860ef43a4872aa2b3098410651558c4617b28a9c3f30bc9450e6299121801e2ea26b0c41d1ac136ce11c910e9b5b36b420e8db28f3715046434459802630da22bc0a1090e11a21c6ccb522a20e341c8c5370e820bec0038f3721ea360a1c6d1510a82321c0d981af0a6e3ff48a9879b071a1f4463a438d9f7a1d4422b845918ea12741bd837d07220e34890479ba2861e643e785371ffa1e6c0669155223e0ec485a9157803231ba8aacfbd0ea23c1c7f682b700321faa8a1c0cd1f7a1d4422d91550fd60b8c8a15155a23e0ec485a8c6ea287116c3f591431e0d454e2a08c870366314a8a8c00b05f540de81b86888fef0d7c3fb514f847e085a8a3c00f181d41be22d906ea25b44b43ab458186f216042d85039887a104a17dc2fb18f91ede35287b685f70bec8a38fbd0ea206343cf8fbf02ea40e48a6c38f194d451e17d8fbd031a3efc0ba90671fc6451c29e8005196e44045d45147836a321a17dc2fb228e3982895c4970829331e3a083568bd706bc0bc42fb8bd614f48a3818d0c760bec79b90671fc644ac8808cc6a29719543288335212d452613190eaa28f15042f547178a823d9a148c717041d0a36148834305193fde24b85370e823fda8a2c49707123eda2f5c5eb18f9450e15b8feca2530dec24b8ff78826105c1ab4faf84c63f4a645c2631fed1f7e21d84128bd718ec0c687df05f70e3c7de853720ce1d443cf87411fc60dec2c4858706a60d5c092812109aa0bec2f58fae8fbf415c3ef8c8b225214e479b5129831a44a429c912a99171f7c29c8c8c8fbf322c0c690671fc6450c3ef8caaa28744a40028121029a2eba8a0c4a9096a14d2645ce8d031a419c7f180050242322c0a88ba08f531ea4833513f887a104289ec00f19f144ee1ae835aa03f407c2035139868a0d2c14551378d02183a89ac421080944ce131911aa263006c39a512f800a448a896c6a502e944ae0028c3ca253052c0905127836e05d281cc3790b4e161a3ead0390fa9449600b8cf8a247004c60147eb9c0a345c6e187e50fd642d2890c3bd0ec21e2a88fc38f1fad447624286349f5f3ebc33287e90f75446e111820ca2330634092511786be2fe288ac6230bdd444e81c8536a0df098c83751118206012a887c2cb043144361c7849d1f95442e16882dd0699442627b831501ed441e15b8176a20b1e3c38851038e360832880c18d21e543fe10e820ea1fb08742ff50fb800a3cda87cc241207943de22d8da8a1eb0e3c20f8356a1e7054409050f182ee43be09287d9856e1f62876cffd0dd543ae11090b2a0df1084112906ea1d319b432a50e7883e409a859cfe7041942c615b90a584fa086a851c27d20a9427e3cc87cf0c19423e20e8404a10f0c8c8435085835e0adc0bc5045847e40f2821c38f06ad40f61718218a0733ff42025027a00a10123fbc38f06a51e6e171905504ae1e6a3f5c49721651f7624e837c8fb7087409247d9843a08623e8c49d08111f1e2e687c58f7a1e2a3dfc32120710a860f782a08f670c2c84747ab87ca428a36ac2f90da91b8623e86e08f4b4114821479388fa42923c3c3df21090e5626d83948ec70aac81347498f26) (ReplayFast.packedGroup 6 0x32245bc097012222da4f6c90b011e27b2998c411082a1394229505f830e417a8cdd19b0dd14cbe28984148a9b3f8c7e1878f02460d542a685eea20b44142f8532d9f864bea995c49d06f54ca638d9298a64f09fc10b50f58ad61cf487a532584fa085a991c2c11f694c860a58bb8a63f13942768384a63b122c318531b80262f1298cc46108214c5e1708218a62b12fc8e89313a3e20e1a7eecfe30e223f72886c56b2219114616f8218889f1144297844ea03f407c1bd531185ca195a2f4c1230bd21552987c56b071e41a2986c5750af2344a985c49b0aea3fea86ac2bd2013063480490d4a6130adc0d78184a60f125c3a0900b07094c1615f849f1fe54c0e11182bf093e3ffa698c01919d5335e66b84291a61401e1c183870712125c8034cdd883a107c66e53019ff64bfe83492d1892e4b4297cc14d1a394b8e23e92e28e0b15dc382418f8af2063a88fc56b223d4b9e27692f88f570a5c97341758ad605d217dc56b05f5173e23f87aa83cf079c2e7528d873a4a32902c1c9240947b622291eca5e317d497845cd87ce17328f2c2a723c9199e2718666a5cb0cbc97252bb86664aea97ec311246117de24585f6a3a70ad48e951d987f647628ebc2b523ad490e1979242a3bb13cc8ee50a189e2428297dc35f06a94be62268533075d4bde18992f589de19f2268c2c7253d133e2688529099d4bce1408216a5e30c3c15792ef8cf614bc31c52ed89d219ea975c29d0e614ba6101855b2551173e2d385cea4f70d2c1a4927aa5cf0c9423c80910c1204cc058826b0e421afa972c64d0a1e1a72971c06b0eeb02cc21787750d814b863e0872d06c54b7e2718668a5bb136433147c587ce1f1483152db8a7e178a96cd0670f1e17c296bc5430a821a7a7dcc5731f714b560d783d38ade0f4a969c3c9070d17360f885cc8f8f07c41f387c68c1f1a0c30752d187120e1236bc6d700b549f614f927ca59f087430052cd8f5a16ba1bcc3b7036e0de2965c5e10a7217928d9c509236549f601081ed24fa02ca964c08902620a3a963c2a3051d4b160f981ac9cab139c8744d53a58a354c20f8e54a58b10742108d48a5870b2410c52c1855a01f424680caa57f06dc2b985b089d713ac07a52bd8a721a7a95dc09f0a2e045a2fbc2af0bee18e2222c1fd00c9110622084450a694ae61ce8384a1ab15b486a52b783a606122bfd04f045e14dc2bf85f0a56b0c2c12552b3862607cc0d25277a4ee127c81752b1870a0fa41c352af8cd61952956c67b061208e410c455386be0544879855325571e5437252a98b6e4a9e1f685e2a54b0b7c0c152a38ae614da950c23f0c014a7e0e781c106994a762fd82af0c014a6e10c82a304354a661109297824a083c94ac187056e060a8f8c3e904a610548f88412a527107c20352918ace419a947c2d704f6086a35dc6bb0dd14a368ef850d07094a2e74e85671d3d4a2615b8ffea50f211c01188d2a50b0adc10745878ace161a941c45b1fe53f9e7f3820e9fab08847ea52818442083a93fc6250bf949f6361907c81ff142419380fea4f7084c125404787de011a93cc35f0c460d543d38554a4ef127c204527583960754173527382061f94938c0df035713ac07b41a7834e0d240d5526f83e20f9c2e744718ef60162236c4710a5611b2936c48308d149ae01b8323020149a61f084db0f11499e15281f5027a05aa8a3c017228d4996932821b24c7044c196811908ca498a932c333241a0464931c5110829498624f8406a4bf068c0d0834c8c370cd428a861b0d3d424618790908f4f1d043d3525d87920e0a92dc50d07a149661f685dca4af345478c83b71e21495619d851d0231494e274867ca4a30fbc032524f82b60ab4097524d8cfa1802925c183030a066c0cb81c90699492629f853b239d48fe279923e808f07dc0238062a48f07e42ca52458a520eba921c50f0c9a1a6a920c339065e0612901c3312405171619c85c4a47f477433e8309030548f6197869aa47707e42f252178a16485a91cc19d0b3148de28b916ea46b0b9432a52338306060419581f5069948c627a80f6a45f13c407b522d880e47068e09114a4570d7c1a95229890211ba368c6d10ead489e1c185950732178a912c3f70bc5488e1908738875b066c0c143a9875a14c41d45221890a18e22e2c5190b89487e0b18142a43b12fc20a521b830a0c140c05219839a060290bc483212948561db837c8f631f4c3d85213833e0b3c0c1521189ce0e9a907c18524160602906c333013e145c08d520b83f60c141a652098942191a903c42906a948160a1920386520612900c1cb009547fe2ca8597061e47f6279867aa3f747e41f685e3079a0f3c102851b009547e61f685bd03f2178a8fbc59923eb16548f9c3f30bc547c624085130a6945ee2bb917aa3df0cb428880dd022d47b603291eb83ee06028f4c4850c6d479e2338410a3cb026c06451e3830a060418291e183fa06b28efc39d0705477618985910cf9476e24982b5019547661028064a3af124c06451d5800203da8e9c4930c7125864638a4b00d625828e8c4bf0709094e27384ed08250946129834704a1473e2f185dd03f247360cc8180a39746242f651c9882e3fea85cc2bd2171471e1ab91c58e821f228e1c5f1080e47067fe87c8a37f43b420346a38d4619128dec2bd1fa946ee38d820ea0bb))) (q (q (ReplayFast.packedGroup 6 0x3e1ca058015056e1d2c6915495830e1ca63358598858b1ca416254938e3a02caa48c41f2615523e0088c38a91b004461a54518a8214f47ba8f7104c651429ecd3d90e31522e00b8d26a91315b47bf54878a825182a42c28b0666014a69acd350ae234ba666c567199901ce10e8072a907159c761548180323752a3fc49f201d51f62a18dd68c4b18942fd547b803236fa9aac56926a951e67f592cf9fa21f84967820ea8ef00647515475828a050a967d2cf0c8951ce2a18e84a8e3399487b826326094a0e1319282a8df4f6c6ea546da196374aa35c5770ad23b9aa34c0171ced519ea308feaa8cb14ec7c154198ed61b2ca0c5463a8c63d842bc8eeea8c715dc2ba8ee0a8c351847c285731ddd51862bb856f1dd1517e68685771a4d51766da85771bb1516e24f849d1ec1516600c8ea4a8af127c7b054559d3e15bc7525311a62245e2a29c66b0b25514622d940e8c831a0c3204d9b8ae2366aa27d29306ee0d5aa26c5710aea3caaa25c19f059a060aa1cc5712871512628a8698a88f19ac957865123ee0d1484b47058d061c123cec79d252551162bc85711b75510e2bc85711d9951060c081c123ed50fe2ba87a0a87b19ac93b543b86761a7a28cc66b27e214643275427a01616627f8c45b083a3fc489952778c0217f498f9426a19315bc86446038cee180a049c09324ed503e2b7940ea1fb46a4131845b21f9501e0c38596a7e319aca0392aea00b107c1c183870712125c80249df8cd6180207dc0fb0372277a778d3f11de140168029292a87312748ca5437857a410a90cc2211f574a5c3d04ebd9d0615bc73f4ebb9d7a15bc75d4f95833a486277ac5770ae63eaa779cef50ade3bca7c9cf930aea15c47d54f939f2a15bc7c94efd857e3bf2a1ac211012603529d1c21d274617faa19c5ab0c8d50c62b7868a9fab0af47ea5303883a4c0aa17c5750936403aa16c00f183950ae1cf9429895e0e126b1cd630aea35626f4cde90aea15bc6ee4de99bbe15c46f4542789161132a12c69f0c9d508e0c6813480e301c40914ea7883e46a26edcddb1d4d50862b38f98a83f107c9eb52978dda1c6c94b519ba3364e92a0ec49f28370b048655419812a035287ecfdf213e105c87e5417843a42caa0ac6c91001504e07a8086a8233f7c87ec62121f94ff624f93fca81f3fac3e9860ea81b003c60c47d5883a1f5287fd0ff0c01502e22d8ff120854cb69969290a8131a2c08085498a92200297bc5ff25ee17f20bec2d902f9501e3279405865e1a7aa01c4f3075d500630085fb27ff0abc8f44ddb8032376a967c659259d4ff615f90caa7f7005c66953f99b5e005c67553f7802e34627e3c49d0ad63f1a9fac14d27491ea615d8fd30f4204e43d453f3802230fa9f8c5731f2541062b39040a7df15c43d04d69885235a29e2c56b27894fb60a893a49f6706dc7d953eb876e3d9a7dbc41d04461534388876727d51b467db86d101a94fae202809904194fa62b893e7876e3f229f2c5710af23bea9f1c5710a6d4f862628384a62317142629310a7bf0ffc34050dd876e1ed23eac45b04c61f5486e53c58ada4f12817d02f080d4f7600a8cd2a7b7006475053d98e823ff49ebc35725a2101a9eac1b702f14f4e00c8e76a7a30afc77753cfa3de014a9e6c421080d4f2e3ad878aa7934ea43d052859fa24a1299cc57926714f1e1d88052a78b159c77953c3883e45f29cdc56d2735467e20e919ea50b4a1495b53c1885215329dfc51b022d4ef61888182a7774adc0e983c921814ec620f93b0a773107c20e8d94a76f1b243f953b58442319a9d9c1550df21f0a6b5c223044235aa9d8c41d1ad54ebe06a86cf0e314eb61129334a75715b40bb53a98dda4e929d3c4c5070d4e961108122a74718842aa53298dda4ca29d0c56d031a0aec7e7539f9dbe383415d8f0ea737415c9ce4ed7a7363b5c2b98f4ca1ab088486a539d844244629cdc5670ada3b6293bc2bf24ed365e6cb85671b31392e15d81769c4f392c0a78e26a733053489645e982a217a26a8ce71085235429cbc0191a014e560088bc49fe7024c7f9507184c641c235dc2211fbd01c635d8070a7270afc2b48fe0a1db43b489653918ad61e829c7c6ed22594e361708182a71714a429883cca713004461b5387829a05446095385885241a29c1c1f706994e060088c40a6ff432c6c3537d9bb24dee0088c42a6f315a49bbc56f1ef14dd69b98f790ae63b9a9b9c5670ada3ba29b8c41d083e3612663c389198d4dbe19b8116a6db33a400c8cfea6d712042265369871241a29b3d1c50bdd483690680dea6cb0c2c0c1530d8e7a4bea687d30d1a5e15dc68753638aee419a229c48108a54d8632d856925b14d4e9a98124a6bf0e0c28684caa6bb127480f535b828a048a9acc53107a14d5e185830303054d5632d8644a6a7061c0c15351850241529a7c38920d93fc67f88404a69b0cc4395534b8ae61e829a4c2bb0e3602641085347a12e19429a2c20d1fa24342804c2bb20114d0e299846ea6830084437533f81b64cfa66ec3290699335e66e8cd6a67f0c1c079533d8c960c2433d533b84c63f7a99cc2bb1fc14cde0a892789a23344469485731a1d4cd615d820e9a2315c42bc8d1093df14a4295845293d314c42998452921b2c8c4f4808f120522de45b89ef011a2432670cce719ca0aec6705333854e) (ReplayFast.packedGroup 6 0x525e33585fca91f0fcc1d35477862206929c1c331270551be1fa83a6a8b707f40d2545986520a3a9a6c52923a948be27b91d4a0ff086483f4287850e1d2c2a182df05150a1e14382df22ee086439581828107084c209808301c93d2e186922e9e7f10e42094e0d85463372704c2a3271a4d3480d490d8cd64abc328850f09ca132245bc271046a085a0d4d25f0351074645b890c812b074404a4e079c0e382424e849f1e9138267a584a11e7d381e7068e090936381aa28c27704fa045aa13c2d303920612a0cc45308254ff613b8142a7e7139c1bf84cca7cb09c410b53db89ce13329dfc23f025d4ef6233828101514c4e98984cea77309b49dc8216a58f01ac2e750e58a7a47da75ac21b258e08623a7c74f1d2b1eb48724d61a77a037a6adcd5b1d223a542108d549ab73ad46b08d5a9d6b10a420f8eb4a77309bc9a4c2ad01414c4e265931189ce0e0a982c0df26070ccc10d52e380964efc027528385e24a0a94cc3fb0bc51c9e393880081eb13dc07a528385361cba93bc27d028501de03b80f2a34f0b4c170869aa2e3065c0df8180a26f18042fd848f055e18da894c0cb014143fe9898384a1fb139424090878a1614d21fbc3f70b2542063168493014a028c1998288a0df4ac48268386a04f0a8c15485fc9fe706cc0db8eb29ad310746b44fb78a360f4277ad311274d3bc695884f5075d39be1e490068fab494c30047c980fe48c23aec75d07251efe28390868ed714043df476989be4b8a336c66d1de11c562bb90808d9715b477a466d8ad64f92306c577234d079e1ed81e68aff15ac894444b8f9215fa0e1c6b700ad02560e1834c81270c14173408b8126022ca4793030896025415b82bf0576183436580150cd91b2e7768eef08b6098c3ea87d129423bac3b4866b226d19b63a58c528c1b3b9400a874b1a39112e981948f0126022c7ab90271ebe116c13187d5002a3d7468c844b1dc20aec7d7940b0ada105ca4f8f588897116c0e585410e9606047ad82b705b643f4a058567082e3d6433594ae813319ac3274095893a025406a86cb0e2a1dac10880990fa1025604a8ff2851b004c61a4093802a024c225948f051a183415d947728151836008946e8897024c225948f26064ff41a781cb0e96486c0c082b722e20a3422d826328164a0c20b84970c1a0e14958866b0cda0eba146ce6500064e02049c44b1cde116c131828d2742024ca0c8417083e0044306866b28710a36737826308b64c14981854108960a341ff834f29363bbc335860d082e0044a138c21043a000493b4e6fa606523c2a0844b051a179c77680932832105c87f428da7b6022c981948f08960a341a781cb0e96060415b8e6f08b6098ca059283082e125c306838525621644a014e6fa606072c0c08187291e39bca628d8700024e02737c6ed0e3643cc94c8c410002361a146c5411eea3474a288f7108b6098c3a58f7721fa0adc2b3940b051a3dba225d48f2606022c9a48fb720de39bc22593b928b539be045874b056e39bc9f987d52816398c0039370a7e741bc9c05171819a0824a2c82eb02524812737cf751cde502a7dbd303291e04c47db89f727e6525a049c2bb291e024c8b88771083e4984a058f8aa7731f549c053499a4a34743ea8d22a2e300448b88d891fe30004621409385761c6c9a4904301263e2a7dbd48f2606022c7f88fb708973e1c131844a9fe33dd47f88f729cdf10749dc80071cdd392e2b9934b0d4a392aa47c543260551de20f801128e351c46a5800317ad51c600380011805506615d94cd07120e1424b8407205e50647f9546f9842000c71e545b81163974001948ea87330ec0008d80a7fb33e4008800317894f6e00a8c52a607006464352978002303a8b8c093269215dc3d0409381264c12813d45b1ebe3d8415f92829ff306740c149f7883a4a5a045c53d0115112e2a08ff8811714ec04593fd08b6098c982801904c6116c2f38ea50a723a7c87e85672516528c146c66b082e1832045d3db083a14ec045947728160aec9e9408ba7b6107429d808b28ee502c00a82b700323a5c6809439256e3a7a045d3030a764f6c1ff808908da1074104828d019a0d3c9fe845b04c6502c8138b57056e0e2498f8385089612e424691711232022c4fb53fd8a7651da981c0110a764c0c29c93fca8b30224a388e66a7fb41bc6208c4327fa30f2837c003000241bc6a5530381125164981946ea99f159c7ac5427841a42cc38c81870e82509aa66c357204e4d243a1529784464a5c9ebc7710e864f5aa65c57702f14fce20f8d8500024fcaa64c3b12009531e1398142a98b1dc43a1941ea987150477454c18b2616d432754bf8af252f62b98f5aa9770674a5cc66b0b2952de24b9292a96b14f477254b38e324a62a57c6010c1a1d8ca575475a0ce3f4c7f1825728ea0482a55c659295552c6139921ea95f095c0a154ad8ee21d0c20e93d6a957061c2cc54a98af23a5aa53ce610ae23962a52ce9f0ae23a5aa51cea31d423a7422d8263281619ac20282b70ed244de32887cf226d41be732906f1cc54d6e10e935aa9433b848868ee6a93f19ac30650e7a1ce355aa4ec56d0e25526e773937321f91c4e2b98f788c1b18042fd821d0c420834389860c9ff33bac7fc8f80a1ff3e0c7768f870ae60aec9d08feb1efa3f4433590fea93306fc8e654979d42)) (q (ReplayFast.packedGroup 6 0x192c929424d855e17d41265589864e1a1a3e4c30d0f914b2e1fd820525954e3ea99958888d714b4299846a8f9708bc88a814d271e1f2aacbc3970a69565624585f722e6085aac9c21b0c3e14fc97255918a1a144402947db8cb21f6aac7c6770bf5563625990fea9a74a3422083c123bd470e8a7917329a546268c4911483d7108411791c281db07ac076527ba4f63832ac5c27f20a956262ff91db29cd561e95a86008fb71f6c300477588fa1dd2ac2c53b06e1560e1e08382a9cb10f4a72835aab03118405e80a4816b02d4050557fa0a21f9418380f6aa0f15d4a83557d8482085a11ec23d264946f628584cc978f15dc8de4bbb86520ccc06f4bb9978e2ee45e0808b177555ee1fa8596aaf30a3c0ac834c82d70d1413b816aaaef370c00a8d16a9b309b4a6c53118a2255d426584cf00924c4290ac571242955d6288916eaae707a417b833ea0b70c1c07ac0db01e902be14c8091015d1996332905b085538361818e0caae314341f48534aadf07d41a58345241d55b60e281428897108420387671ffa3f8c225556b85c255a610c955f0435559e2098411094e117c29a5565886a4c62ab1c0e701c20c1c9185561898243fa818c2a90c2a1574818555f854606140c192030e555576109914aaab70e7492e5559809641c4029555787f60fd42cd5117a22e384a955c35f02a2048c9558554a6cf4d9c1ab55558ea2130c8d582e521420392aa7c18303020b64166954eaaa70d241a5824caaa30d7c61b554f837e0d322f7d1890bdd55367af84671b95543621f8750a77b543493293bc9c1341547048450aa4b0ceca9249cb8a02272a917c309245d1b5e152834c81db1b5c07645638406158c96d411381ae044aa04c297026609aa0f2c3e503c94ece1ec95228d6b137c03586b4959b0f941f18859040a2b3280ad023004a152c9d94eb78a1201042d5940883cf079c02083231d6d0e461ed8390877b0f6c2d381e7202a0ef2aa5c2d70cae0cd410d4101863e141c080554980460a6423f80b0aa8f0d041a481daaa8b10dc20952b38b264acc2cb55438026310a856d0ad06b555062418534aa2b0c241a6526f87ca11fc011829d00d241ea36cd26f0db25452238c471016554fe353878aa5bf0c0496f553d8a0a0f643c8553b89c645fc333553988f654de1a8903a8ac3158481841f7840a07daa9ac385079917862c585e0aa6754c446f806b155554c6037806911d554be10c828883cb00dc0f28058aa5b0f7401c952b8a0e41d2a94c5330a5e11141d791d90b29549e93487458e8a1e1aa92c51d022d295e1fa84449397182434348b39166272c46a80971191272e046808f14ad22ce4ea88b30122272aa91c4ff077919261978648aa2b0f9ca8a552198fa5474647551f9dca3b9c2e58ee8aa3b063465c551b853a546a4ffc3e913fd4636036918ca943023c058518d87ca0a748c64ff3823e39ee39887070329118e23184149a0b34147f98e7aa7630c0c195834ca46b131491a5089a2e20d3416c924aa0e30fbca505043a0e2410a399c479064e023c3995073891e422275bd07302013a2675b81511c652fc608180a097cf2fc45f2814d17cd389e713814b02a23a226a7cd47029e353a793c14d181d3b6e0a68bd09dab3c54736c35f1e0d393e6e18dcf06be2fb25e6c14b1799388e6bb8d7d1a7e35b40458d449ad32a0c26d8a729aa70aec15e8e22822b045408c4d4d9aa6393c73684291a9935966b48ed5084235926cad3b11db535c66b88221045e3c9a6b8cd95044635c2a8dc06d016536760098bfe994b35d41118d9c98ef546c65282bb18ed546e16082bd18e55466012805aaa2f164c0ff81a48b7716ec327551583e20162127c3490696093aa89c2ad018d54462619055010640f2a7cc0a301521234a7c550f8206028aa86d3bd08ce540406e8414aa17038418382e8a5af144428b84149ac3147419d92d68e9f0b346b0437d8ade0edc3a7837ca59b172c9668798985b02d4051416382c2058c1a640f389ee0c540794bff97aa2ffc6038225179d2f56a858c2d045e2f52a85c22304422f82a84c48108d1541e24d8fc8aa0b0c0c1a65503829e49e280fc41d203d1bfe82a82e304ae1bfaa80c281043553fe190907ca80f1724a0351eb821645b284cc063213247aaa7ec103217a53ee05194f9854e032aa7bc2f70e754f168d689988cdb4f1433654f580d22492a79c2e1043553c62b58f92a9df3f8c896483b946620ec01188c4a9db28fc53f804113b1282601b803b141153ae12b82b7043553a61c48fc4a9cf25cc452806d12f1466e110919aa9cb0d642095355856e4d52a71c1ad030153861db81b707a542de1db81b7216d537e01380251015449e2b99126a9bb15041e852fb804e205a8e2d2fb238a4452a6dc4f701ed53661198216a9af14c41b854d5827e085aa69c23f0bfd4c0e1969302a663143c20a467f882a104c240851308dd19e633c867f095213bc209532788de4cc2910d4d1264e17dc11f92210821534631b91e9299b122c20854c58d3e425c28a8414a95f0ab410b54a3890e123420854a184020192a4fc3eb215d526e24084ef0a69045619980a50229515e187867a8d37029408b46498c921a6aa18d4310d0d1e0e3c18e0f28ae3d523c1c7831eda12847084783893a126c70e44a58e6e1e0c25241f783ee171a970d2e12045) (ReplayFast.packedGroup 6 0x1a1472b46b190fe2d3c5a883e5004a0e54358805a8d170c9439787310fea1c1c3458191036a38aa31cc63916ba2acc5778b2105ee047c192829b1cf518e627c812f052e18e44368aab16862ce45a48ae510e611dc1ef83210266009402d86af0d6e1a9c3fa8721067e1e2ca18868704d20bcc26b947890db18e414b88e115aa2b645648aa110b611dc1ef802510da240c17c91d512f1240e19084f90e721dac26b85ab15ae143456848e185ee047c715813316260c8414b8e7a8c730a5c5608b7916620bdc1908ff28a9300cc2a4863912fa21b45598b21023e300a436cc031e4e30540998aa1023e2b9231cc63910da2384010890318063c9c60a8c3102660d4454e811f15c1240e010847d12062b7c54d8b0100da0bdc190927c920704cc60748e1853e238442b886310de223c44482f7063a0244a7f8723281123860138c031e4e3054618813306a22192436c8e110aa21b443c811f004e300a470c47d0042238458e8aaf15d62d3c03682f7064a49f2470cc031e4e30c41a88b1f023e2ac231cc63911e6240c48988e11232244448f83250536136c1ef82f708ea1ce231cc6391012203440588111026047c09983511c5118e614b8639120a23d449388e512420c74464c47505ee136c1f087388c7300946018f27182a30c4099835111ed15262a486391186236c46488c711aa233c46682f706420a5423a8a3789b60f7c39c463988fa1dec31c8a43231a29423bdc47d107a210c420806d09b60f7ca9b4639853211f43bd83e50c7202445488a2b1ad22934190895f85ee1ce23bdc29908fa28945228a6114da0bdc26d83e1244518e61f2802320f255222a4ca291506295454588d314ca211c52580910532552417b86c329fd02be29f85dd0b16178c101820503f20d2c30a85430c261844302866b23a618e4239848b091e02bc2a480a50ef521ee85e869a8ef714ac1a2811702364f841e6804e8a9300cc31d80a712be1dec4e988b31516211c28495890a9249aa3bdc97d181e04cc48b8b57169621ec4fa829f29421dec0f2497d92fa4bec443497d804a0084492495f80662bec51c88fb15de278c4338025011a2fb21bac8f1049a00ec2d583751a662f2c0a789d291e32a2c0998b5c86eb0c8c2d58eb71a662f2c0a788b2849b226c41a881710f60c940468eb6815f14fc2ee858b0bc60d2c33586390916123c1ad852b23a619c4101820503f207fc1a286150a86184c057933d081a0934171869b06ea54d402843758bc60d14171869b014e0b8415b8205040600cc0fc85c907a20e04478837512be25f451b8a23000e32040a5814d184528de0538573036a006451b90130dfa1eb42d883b71b9528de66b80072642338a4beca37000e288c4be8bfe946f28dc4be8c810296307a51bccf702962f0a4bec1b50ae6404c37e87ad0b620edc797495f9ab6001c4be895f1d1925f671a8c1b02a23ae24afc97d083a4e1c7584375814e22cc1ba895f1b5a34121bac033107628dc51e8a3506ea2fba4afc1b503723392478c0a705c20814101803303f2257c00388f114be22cc6d88dbb17ea33c40d9883a94bf297c7448c1894bf052c0a68c4892bf029c0198d5b1446257c52f814f107622cc0d98c06849b0d2c3358639091619c499e848f23a614ac1a483450cb21884127824d03022b9a603ccd719d12b9e206835b00660b9c9f083cd1196021c06b804f15ce30cc6128c4d180d309665e8c4b185210746124c4b814e32f462582230ae207445f74c3380662b9c0538c33189e320465e8c4b044615c40e88db699033904721841d1c75313e2b98c4b1cc631364be8e4c9897312c65e4c33a4ae3b547138a6295cf313447848cb80660032127c12f000e093a057c53f0bba162c2f1834b0cd618e4245848f06b611cc29591d3040608140fc81ff0c2a150c309861102fe195c05784110436001c24b85dd0cd6474c2f1820504060d2c31c848f0066122c29586710b1607e41a486590c42093404388cb01b24f8405383cd009e2b9c6198c4d9996029c78c822318960744a228ddc986732f4619841d1bb615c47898c4b8446472a619cc331b8a00647474c338ae24f9c9b64bff803233a2573ce4d12fa44f4603497d883a38bc0098c0491e339ac729841d1ce1232e1a49412815f195c0bf835b006619ac2bd834b06920d142a1853f0c0a30cc12a821511961d448f384bf01e6045c1e6805111e2257c0578d511ca502be573897d029620fc05788b302e236ea573ce7f1d163aa475f93391be523c60198ae7189a312c4788bff1ae2054441d4c4d9a8e38d42148e28989731340db8c8095cf25f40da81b9189d25f601988f117fe20ec0a7814b003236aa478c97d03a223c40358c56919705fc1ad80331ab6288c6b288cb036a2b845738ae915be14049e54c33825e086c12748cb8066257c52f814f119620ea52fcfa91b2610847ce48cb919620fc0b88a2a92bf30cc5ef84291895232e41f817112be28940118838907f297c4658023107d359610e812f042a3672511cd651b2a3bda510c8d514ce2124963896c92bf238447788e711d62394280832109b60f7c82540af944228b45118a2b12be230c514953108ea328ca0a80ae99470c8480e4c7f98fe4ed465152ef86920d2c9774a858936431253aca7509ae136c5424a7594ea135453853cb87be0e5426d93caa4a7)))) (q (q (q (ReplayFast.packedGroup 6 0x9a65ee8edb179d085614d893511ce23dc1929572815f008c02b82b50a9217cc279834b23d20f840ff812f040a00cc31b852f0a5611cc31985e704d202ba0e8c35b0b16177433e83ab030216dc2a093a7070e013c92981152a5e085405181d117d62fa45f18bf320122f92134c025175102be1a281bb03fe08140fc834903be02bc14f8027053a089c43b887310c221d4280832504d2019c03594db104909a605982690d7e21c43fa8292853b216c429885110ba217c036951b0a020c9435f87f504d22164149c58b0bba19f42ce839284d30f7c26d953884530c9483e4227853e0bdc08f81e510ce524c0338069105603cc0c08bfd02e2220432480d7113620d4399889483cb01b438e951a815f08140fc81ff0692077c1a28819101a205c404880b05360bdc057859d0b6a175440f867d0a020c9431d9036815f177434f858b103e204c2808325146d008e27983e100ae17cc2a482b503ca02bc1a591e90c6e18cc297852b0bce08140fc81ff06960d240ef83450d0a089c114838907be09a4011857b0baa1a7c14e8293149e1404345429d900e1dec280884e8527136c1ef918d072a236c3ac85010e6d09a646a8a4d231a2122114c34503be0d241a581ff040a089c1148a2b11aa29cc526829d0b1628849188009075d08a610281f903fe0d2c1a481df068a008c2c58a47119e289c421829d00da173a011c5dd0cfa16742da85b70a8218ec1b08023145e292452782691079008e31d829306c21a141148a2d143e20e419280230d125054a8d429386c2234446d88c5100e09a61ec803b064a548c8ba868884530bdc342829d00da08a48c6884e84530d8431d8033206e08ac1928289107640f4a098bd6844f1a144698a83108e008c1f28a4b053a41ec937805b00ce25ac35980f30d8602c4a5080890122274c52a80d720fd02be02b82b50be60f8427981e50d0a15242f285e32552162c2c6859d0b6a16e42a0835b025e0a4c297852b090a089c5388a8b11a628e45258a7914522a0c1ef83250a02078414e82f70e761dac05788010eca295453a868907720aa431d837329a2131a113c2b50be61a142a48227148e28d44678a6f144e29dc539829d00da07841ec82f7064a02bc3b5907d09be294c36189670552420c18a89cf06660d32113c3df09b6089c1148a91145628ec5268a7b064a1414134422986c20d441148e8c86c313fc2808a808453136c1a883df0f161d1c0098360844f136c1a883df118e234446188db118a14140f082f7064a1e2439c8e4d0eee089c114842e85270ad42f985490c6e18c48b983470526179c33a85350bea0f7c27c86850c72136ca9c806701ee2584036806f114518e627c822b151628e45258a2905ee078431c87388d0b11ec23f88d28c73136c53a8a550a161dac6b445f589f208ac5388a47146a29bc5138a5314ee11ec1ec81e105ee1dac39c8a730a1629d2279c48f215d0f8610185e30a820f820f2c0570a920ad44668a45053a0794530858b22a648ec2ee81df069207fc519859d0b6a16dc5128a6d14c60bdc192872f0fea13cc33e8505072718ec34441e580ae0ad446685f314ca11f42a484db03ca17942f192a90b1a16d42dc83928be717cc98e4549855e17d431942b589260ad431b43e1856641921c9ca2514c629b45198a45119a14141eb832504d3078414e895e83cb0d140ef834b03fe07e4102820323d218dc2b08a33144a299c29584730926291442088cd053a0bdc1f080af14da06ee2da869e815f0c94280873880af181430886130a7e150c30a85e30bba077c1a581ff03f20814101857b0b1602bc97892ef025e179c31385f30cea42bc856853509f2152402b81bb045607945128a4514ca29445338841052a23220f2c22b037613e41ef81e514522a0c52a8a8b1472292c23b829505ee1ce43b58a750b56143453c422b94620c8418e8a4083cb11ec26d83df09f254e43c580670e8e032c00e8786837713e45308a711086291c51a8a7714a629cc513847b07ca0a5417b831d0e721dac53a85ab0a1a29ba02bc4f90bce04bc1a481df0c721a1414b805703760c840f28abd154e21645668a9d08f604cc715822b09aa2b2c288850d00a22824680422b8f221ce4392821f04d1079619084f909b6079442b8ac315360f8423a904b0f2216ac3928abf2812146c04b89da82270f7c23d84db022654e20ddc29715ba2a8c5628acf155a11d418e813307be0d4426d8e2b2076044e115873880af13e402b81bb160a044c59e41bb83ca136c14b888f166a2dfc58083e105ee11d418e873880af0a5c27c832100ae06ec0f2839310dd07961ef868a837721c44328113823e04cc715405786420a5c27c80570d620f94012875b15c204cc71581e505fa0bcc0c5898f00b62c9c357870d0e4206eca048035006e022408989ea83cb0f9423d84f9067e1ce435b84d503ca2cec28889ea8eb700941f28321052e047cab98e2b0d6e005c02c46b186420a5c5968af705ee047c09994ff0dea1c8c0a980112811015e26d83e10d16015c23a8b3307270bdc7f9405787c21e2c3c886a70eb655cc02b839315be00d401d8373079e2cba345c4db08f61a2a342c685163e2c8c58e84db07be11d4345c78b0eb60e52342c685156a2ac4557885508ea0094a93468585360bdc08f86b10d162bb457584db07be0d4423d87391ca6) (ReplayFast.packedGroup 6 0x108420e8d3c81b31824190829901220364393826a81b3182465140d7811e02444fa40b3932e26d430489ba815f010c91b406f8d1e1a4c31b834b0bc501a61918eb680af080c0b4402380ae15242f983e109e6008c03785e50bc64aa42bd858b0b1a16742da85b90a820d6c09780af02260a7c23f802702a601a406b8aa7155a2aac55483df09b60a743648793016608544b940d78a9217cc0ca802708fe0a7c06b80f5064a047c5648ad107be141406c873905f244244bc40d9864a134c26b84e115ae25e499f80f31576033406c928313ba1b6c02080fe823f11fc11886c70d920cfc17c82f1023e2b1c4bb8ab707b20a7427b933f09aa2b2a08fc06d06a2136c3ba822d1a9103d65678ad906a201b46bc8d55029a352206bc47f0be6152415a8067010e02cc36286c30d921d1c06b8acf0f0e2b6206bc22905e2035c07a8ab715720f7c26d829c81eb03d456383df09b61e2427e905b15a503d618a83d9053a136c26a80f51595035e18a8ac915a22aec1ef829d09ae03d456b40698af6054c2a485f3032a009c23f829f01ae047c17b8e2b180604cc0e18191045201a43618067016506462f988f1055218cc33b834d065205fc5b281711c7901a617b832504524bac3618707016606440348171221226844cb83090552337206bc02708fe0a7c2f98549056a06cc59c8b49167e0f7c1928505044e0a4c14e87390d920bf417980b113262cac04480f303ca035c4f68b42852713848848992844f019c04380b3062a1b1c361833f0f120bcc26b8b2b01ea2d120d9c02708fe0a7c2bd85f30a920ad411386c10d8a1b0c36487590e8e06cc0438315052608a4179829b166e2c9c1ec829d09aa03d459d429b87be136c14e8789165213f482d8b4085271e1c59e41b383660e5459e41b384520bf40d94227804e11fc14f85490f2602cc03381b283cb1214237846d0a16104a0d9d109132226544c784db07be14143a2878882a715242f9802702a607945748ae515c206cc571421580ce44220f2c02708fe0a7c2f9811f1806070c5818b13160e0f7c28281e50166019c03491091309079636386c32ae61e2418d84d709c22bd4586905b1309070e08f81e50bce18c42428001082235320a9c47f02a50656013847f03d2078c0a9caa1153a2a7c54c8aa304620f7c26d86c90539044e15a811303d2078c46e41138be60ad408988fb120223dc0d988f8822717cc2a482b502a6070c0ca811f11ce044c47541959216065448341c38386300c1af8e5c832b0f7c1a881c30226047c48781951211044e26d83df08f6237c47788e905360c942828113045a1ce20a9c5f30a920ad40a988df11ce23ac47788e905360f7c23d84db064a141439c82f905e2229491788e282a717cc2a482b502a6242c4878907121206ce1ef81958a0a1a2a0a9c2b505360bdc08f8e2b026606cc0a98941122e24dc19282a90e761cc48f487650e0e065449e41b38266047c17b829b056a24d44988913064a0aa410a873123d21d243838933032b4ecc0d9819082a70d4472640af87c2015c2a4806f0bca163409784f30be6162c1ad85e30a8216e42da857b2552008c15a80af003a089c14d8293032a23d44728925125e248c49082f7023e136c28283d7064a0ad411487390dea11cc0a9917302662442149c1e903c62a6a0cac2b50a9217cc00e8227053606545b38abd16d22bdc11882f70d8608a20cac2b50a9217cc00e82270536065411886c305262be45b88abf05ee08a2149c2310d92136c23e83d705260a74580429384621b1437b847d05360a4c14e8ac5023e07940a985e7026618cc1548b4e853b14142934195832a2b02149c6c904622de4560832529ed08c623e951a844f2cc44828adf166a2a945978b2d08fa0a7c0f1832507ae141426d85270e721b2417782fd01660e4c4c640af815e2cc44828adf166a2cbc596847d07ae141426d852720d607448ec886e83a3078c0109160815f02bc8ec822703d20742113cac110ae2b1454d8abf157a11f4036802100760f5c28284db0679074617b811f0386300c14d897d00420a7423e888f10c622144418425064a0f5c282873883873004728814f1c51065614d82f7023e065438587090d8e070c5bc847d003e546a0e1c6ad064a2bec57b8af908fa136c1eb85050f2102be47a88e5125e248c4908325015e476440840af87ae078c14d803b038655ca037c02309e60f8402b85f30a920ad41a281df06920d2c0ff81f9040a47a431b8633025e00cc297852b08e6179c0dd80af00de074414d822711ea239449782f7023e08a438f83930461089e113829d12f9089e14981e5044e215a149c29b16f22bec5608b73064a1eac17b811f2ae62d2c11486c70dea02c49648152844f546c35f86c30fea07945618ac515361404192926905262af20f2c29b05ee047c0f241d183762cc44828adf166621bc59a8aa5064a140401081d1044e0e4e03394da844f008414f80b324fa1b0c1799269164a2cb42c585dd074a494c2db838680df179c113897d00de4d04482406f85360a7447288a9023e01bc26f86d4853b0a6c010806d111e218c42b832505ee047c81942278bce0a74408886f044e215a14ec087053a0e4c5988905131a0a7c17e86e08727047c5e78393134a01b4454439380de53d214ec08711ca2a945628a9b271e25d419282f924f9)) (q (ReplayFast.packedGroup 6 0x4f7469f40ed81da035c45e8097122d03a639480570132139c037866b0b2a0fcc29a85fb13be0abc31b84bd0a7e1944181839280ef26cc4e3895b131626741908eb680df19ac2fd848f092614ac39480570132139c328803107fe16544ef806f04824a8417182d709920a6c1ce8203040a232a037c66b0bf61214247849308e61ca402b809909ce277c3288303006216541f982af0af6179c31d87c901f60e9c07484c506fe02241c991ef0b3a17542a085b900a638341a68325062e4f1403b806f049200040b488b3074a0f5c1ca842f025603ac88b8b7c825702241ff808b002a389c5dc407780ce092c0958077074903ee004800b049503a631384850e52139c335859507e60e9c262837f072617542a085b9069a4204196805327f101de1eb82fc80df0ffc71140578e5219ac2ca83f30bf6277c02b84e70a1e14d431486270701015e394866b0b2a0fcc15792af06060cbc1a685d90baa015c30893f080af14ac03740318cd616542fd8557006219543288611070100c633585fb0b2a155c01884550e520fcc4ef80770482104402b8493056a150c308853f25b6185404c81f9040a139cab88535097a144402880a91b9a3d9c7898e111a363a6412f80fa80af00c422a80770822277c181866b0bf616542ab872907e60abc2bd863b00ae0d1419782dd065a4b6c95480990c6e13ac1948455014e10b46e6405793be0904181866b0bf616542ab8729055e0d342ea80e900ae0262074c3f3072600241c6407793be0c0c15b866b0bf616542ab803108aa1ca41f985c90c420abc2bd863b00ee125c273933f048e104410982e305c20b5c1a685d5040607e410283e10462029c212805106360bfc6a08de31bc236e46d18ced0ae64f540db86fd0e061e543d686cf0a9e4afc2d780d501a611dc1ec860901d2412217fc455116610b404b80910c6e22d42a182fe8637115411884110cd617ec2bd863b0636229c216853509f235f423f8917101e245448e83dd08ea54ea23fc06b01ad10b6239848f06491096273850d20690f8624991d70152144429a431b882208c402880a719da35046f18db9036e23cc577806b12fd091e39489df0cd617ec2ca80770606155c01882af0496002c123854106350c961928097012222ec45c88a1067e22fa192c8a70772140c0478911122a0c9448e43b993e627c44fd833f89fe0c961ec953a86371154001841108b23a62123c4e707e60e9c262839280631ca4335859507e617ec4ef82af0af600c403b84e7048e55c48a08535097a143c288850b0ca20c0c99f85570c6e18142a1853f25b6158c30a81df03f208141c980510c760b8405480c901da35f418d806b1382261c4d7899912ae0c948d68eb6863723f448c88d505ff04cc68242478e5219ac2ca83f30bf6277c314824706920c0c2f185b50ca1091e4ef866b0bf6165401880770cd617ec3138485091e124c31484730e52139c2ca83f313be0abc2bd85e70c760e04328933f048e0d349548e0d2762178c196859d05fe2e345c78ad516162dcc49e89b5170a2d5c508830103c2138c18d42ff87ae0ee417e89bf1382269c456897b130e26bc4cc895705fe078418dc3d9053246c217ec06b124e251c4a289390cc654f43f8424783be080c0fc820501da0f5c1238b7d15b6251454789bf053e009c17e806b0da5091e33187ed0fde1fcc3bb86a70856091c456897b12da261c17f829f0e760c944e0424780d6249c40c88d507ca5462076cb8d171e2b545418b0b127a26d417f829f064a16043334077855e0264957832f06060d342ec85d500af184431b852b27e100c633585950bf6277c157824700ae11cc0188099255e0cbc1a685d90c2218da018c0570a46148423989df048e019c394866b0b2a0fcc2fd82af0af6179c31d84e70a6a143c288850b00622e345088b8f0cc61f9c2ab87f50c6e1814ac4403187e611cc27385350972142c25e85250a46179c31d847b08fa00c433187ed0eee10b41a783a680630abc5be8adb128a1584ac28077006200744df80ed1139015e4ef824700ae002418d405793be0924120824700ce1ca4335859507e617ec157857b0bce18ec19f84e70a6a18a424984850c4e00241c08651071a0e4c2ce85410baa16e42758057069a0c5c19683a507720f5e26f84dd137d0ee61ca842a874b2c2c5c68a11171e2a0c49e8ad503c60bfc284829f206d0e563b986a90fea1fc43318a1723662e5a1c9c5e3068a473c173438d89ce13141d343818cd6165492185b5288d0cfe4ef82470cd616542fd82af01324abc197834d0baa184434f431b8e5219ac2ca83f30bf6277c157852b0636026434b806f0bb20d3218dc5290e5219ac2ca83f309720e9a18ad105041d0be63ab86a50e9a3f8c2b6818d21e10bc61408467042e105420895930a7617da177c50b08de14bc266429d84fa040c9dc829d04360b541a6956d038a0804025429d81de0b2406f429b846e08ec1a6429389861d4481e82e3071908c6288869a845b12fc1c04227841231fc112822318b108562b793d5036e3a5437e41eb83d652ac8df904e83cb08dc9f241c385b60d320d9c2df2ad106560e9818114ae013a0c8c63f0b65054e026936f009d047e0db91270f6e4102089c14b02a2357207fc91f012e2302079c0f31a86372420f8de481e703cc6a084291b8d03d60a88d7081e7) (ReplayFast.packedGroup 6 0x1ac020888b16f62db457e8a05011f0c8c047952c80830bd4431888510660f6c1918041111213fc047907485eb07bc14f802113c20f9c238411384d2277c33585fb055e00c40f9823100ae18dc239852b226e4ffc15a8593061615ec2f3863b0822090495092fd05ea0cbc326821305c60b843b1869f0d36516c2ce854100660cfc089831906e20ee641389a91346269c4d589a5074b0f9c1d1c4ff00ed0c660538319004e0e8c0488be68747009c0358baf0a960e8c5c58c0921ee30121d1c54b029a2e4450980cf17ed0c66028832501fe00945df8bc9029a2ef217ac66b0b2600c44ef824125fa4a842fd805727fe09a415781f3046218dc2399137056a0c2c2bd85e70c7619540c281a52052516c1a281df0066425c2ce8541067e044c17a8ba9004e009419242f586e222a441389a91346269c4d589a51302267c14f83e709fe137418c82f486e30e5496f8371072220421cac92d00d62dda1b8c7ed0fde1b0c3de85cd12522dd40108792867f03b419f884114d6299c5348a6309c60dc219fc33f072a0f9496f953b0fde1ef42e68a8d09fe29f219fc849108a0cfc42640ed92d225944b5896d01da25ba1caca89151e29fc54984df06e10e4603588951122226419f8886870320b4035889686eb199c0358b9286e313fc3e343259032200c40a8811067e2072134c1f30cd6015c4ef85fb27fe0abc31b8593006209a432a837f03e2104419285bf229641520f8c9df00620c2c33585fb055e07c2134c1f30cd617ec4ef82af00ae18dc295832f0b7e1a7a0f9c9df0cd617ec15780310b26015c9ff86370a5e14ac3288099226e09a415a81f3068a06840cc81fb03fa024c0198411048213247fa800c84d30264335865113be00c418585fb055e131417181f181f60daa06dc0db14b904ae0f8812a81af09a45418a5513a6025c06b4269829e1a1c3fc87ff0fd21b7c1c98a8f14b62764a768a7f012e04020a7ca91152e2a0454a897108ea0f6ca9d40d79516274c51c806914f1015e4ef866b0bf600c418582af0b26189c0a78057069a1a440f9408d853e1da406b8a11011a2d5a0f9c03113be0c2c33585fb055e0d3432882db025a06920b4c2490349053e1cc839f0a6a12e4347809880af00c40f9853f03fa07ec0cc81a1068a19ac2fd86270a8618142c989df0bce015c1a783a3074214d43478651013212f4ab8806f0a22297404980510426090405483e1029e0dc400e80371a7e22cc048816919a2333c0a68cd882d303fc0b4829f0ed100de028826919d603fc0b4803700d60dd41c8426980a202441c08c52829f01440198269029e00dc675838d81220e3449c903f11750e3623f806b170900de07f816900d6254c41480371305053e028814f071a33ac07f816900d60e464a7803910450e360288091272e0e0607f806b02d1053e028837519d6053c459437581fe05a4020803b00d620820a7c0510122053c61c80ad01fe31520a7c051029e303c1ba814d00d603fc5de414f80a202b40a8814f01fe33d2134cd3f1166044e13481131a9d015e33585fb00ae1844328407788ea0bf202bc38d00ee00c40fd81f3034219ac2fd86270c0a164c4ef830b055e15ec2f3863b0c221854309809900ae0e0425880db2ae2033417183a704960f540338391171a2df45cb83d708f641221c8c0eb12da269c4d78999136a26f44c389c1052e11ec283831f0b4e19821c6c0770cd617ec31385930af618ec30886130132015c1c084b101ba036cab883a7141a255c50c8a03142e28441ea850501fb11eca9d40778cd617ec2c98455070218444ef8031061619ac2fd82af03420b8c12580670ea203340fe81fb03e6077c31386050b2615ec2f3863b013203a425884bd01b614d4ab8909507aa18541c6847500ee0e4407e83950642272c3fc87fd0fd21d841c989e5141e20dc01d85ab2a450e4623a8503012e0bf45a68a5b16aa2bcc5af887d16c616ac01b854b072101de23a8077072a140c17e8b5515e601a45b143958772254203bc07701fa0c844e5850108ea1fec3bf845c8727137433140fd943a03ac4ae407788ea140c18f82fd01fa01dc36d84df0e690e361c685030726025c18f80fd0dba1b7c39187ff13962a2ca048b128727265c0758b5a871b25540758a1485fb137417e43818cd617ec20882ff0c2202621b5c52f0a660e9a192c6550ca2143c264852f0a62139c31b85930d1a0c6e0ff85e280af015c1f883f685ff139c264852d074d0bf639b87e90cc50b7629484e727e1093604b81e6848f0a5c099831d04cd08c619c872a82570a5c099901481db137433184ff07b245fa074c66b0ca20264273851101ba1322037c4e7210d015e247836a80ab026495786972a0900c633585950bf6155c39480570132139c4ef866b0ca200c42ca83f30bf60abc2bd85e70c7601bc31b95710a6a181496d85630c2a184c27c851103be07e4102805101d2090499f83e1015204ac0768ceb01fe05a420c841b00d601dc33187e70fda1fc43fa86c30f22015441095891061015602a83dd01620a7c4b4416982d208c45058037160d08c601c803b13c505a6448824d10cd03fe3d28815100a010440540ed81da106420d809100d603fc4a2893902d2206207fc0ff0462025c824880f07ba2452118c805117e22ec0b4c3dd2a7502469e288a7012e0244450412b80a2))) (q (q (ReplayFast.packedGroup 6 0x1541ea852d07324fc432680db01d203ac05983930fde1ef4823910b03be17444e2899b0c1226f2075c66b0b2617ec02086290c4a035c04789df055e00c41858127012e14e402a83990a5a4fc4034857b0bce03aa074c66b0b2617ec02086290c4a035c04789df055e00c418580970a7203a402893f10a7a0e240c3857b0bce07c407d80eb81d6033482341f19d823ab4684837908223a040dcd179099103ee0288d251ebe3e0c0dc83b71305015633585fb0b260104314862501ae14d402a84b901f600141d340fb8cd6164c02a80410c4a035c2fd86290a6a12e47ed80310cd6164c02a80410c4a035c2fd86290a6a12e425e9141011e277c157830b024e025c08880510a7a14e4076855f00ae0e240c391db05fe029c00580fb03e20b84008826880ab19ac2c985fb008218a431280d7011e277c15780310616049c04b85350222014429e85390abe015c1c4818700aa06840cc822b074e00140048d5704d2052c6a5426997b22f7c5e98379176d08ae04c866b0b2617ec02086290c4a035c83741f19a762f3469c414fa5ba0e4c96f89b680ef54ec03b847716e9044629c908d0a22026204bc3f503fa018c29a834d0222014a034c9df0cd617ec1578031024e0104312853d0a7203b42ae85930c52035c047855f00ae15ec12680690a6a13e40a740698af619ac2c985fb008218a431280d7011e277c018855f00ae1574157853d0a7203b4093824d0a8e0f54296839927e203a4326805103e22e5458c8b5f14362e6c04b860900d107c60f781f30ba21f0439681f10077169c01d822b0db2341c124814b19f509365b78b551612224c0958b88829f010433585fb0aba164c314862501ae023c2af80570a8e053c5c0889f17262c6423d83d9004a07b401d83630d7201620a7c66b13be17ec15780410c4a14f429c80ed0aba164c31480d7011e157c02b85470af607bc1ed80fd0f821cb40f9814f1fea0024074804d03e208ae2d3803b19b507ce43e886b0266169c74f414f83de03f43e0872d0f721d7c1ed814f03e32c4458a8aff08ea00941b1414f87b6169c01d83bb06e60e9a089c6550a1e194207ec3db0ba1035e29c82dc811f0fa4ab8904d0131015e33585fb008218a431285470b26277c018830b055e15ec2f3863b00ae14e429e855d01da0b7406b86510132049c06d806f0a160f541fa846f0112023c04e832d069a077c07e811315122a5c5358a5b12de236423d829914fe141435a411387264b7c4b540fd8fda1fbc36187bd0ba229a446b884b2a92296206bc5470af618ec84682310a2a0dbc29a846f0ea20f541fa808914ba023e047851f01ae1eec3f4866314fe141c4ec40d781ae141c422906314f9035e4eb90771391023e047896914c6211453e8a7914fe138c23d87c4811f035c0478a93147e079c4ec40d793a628e40f38a86811f0e4c17e87e708f61b6c4e68a3324d6210202bc0410cd617ec2ae808f0cd6277c2fd82af0082189429e853901da151c018857b0bce18ec074805707aa035c11880fd14f627545338a83151e141c0f940fd81fa13fc28189d081fb03f403b8a7f152628fca7683bc81fb29544e98a3914f2093454340d780ae0f5408980410a7203a433589df0bf60abc312853d01da164c018857b0bce18ec328812701b608ac134836101ae07c40a7860912c6294407e8a54829f053c545426994f62a445338a83151e14140f9c47b05f9015e020853901d2015c33585930c4a0b741d341f1952e182452d40578cd6277c2fd82af0082189429e853901da164c01880050012295c02b4113808214e4074866b0b26189416e89df0bf60abc29e80ed00624fc4296805503fa0e9c002800900af476c459805681d301043358593211a104407440edaaba452c194828880af023c020853d0cd6164c01885fb13be0abc2bd863b014e044c328809909ce036c093805700a233aa02bc5e7234a36bc1b080ff29da015c23c83d52a7603b2093c32b0e55015e2f38fdb00ad044e20889df0cd617ec157803104620144053808f008214f42c9830b0af6179c31d8daf024e0d3419786970caa39542649179034a092497e8112824f19ac02086250a7a277c2fd82af006208c402880a71b5e023c2c9857b0bce18ec1a292bd0a5214b41d380090f92044e02b8cea811f010433585fb0c52164c1cc839f0a6a12e41c3405781fe469423c8d3f01da0cfc03581b914710106335859313be00c418585fb055e15ec2f3863b00ae18dc15a93ff226e14cc295847303e608c4134811301f607c490e93a714ba023c020812700660cfc2ce93f128761a7c326805124820cd405388b3173e20fc41d8ce1036e31aa093c763248240a2058c1fb024d010652e81450066010417a802701620c641b8833b09fe0f6417e83a3113d0cee4d8833b17110e8e27f82fd13862c6426f806b00760cf21b8c9bd172a0cee3c993b70ccd0c6644b89b917262e2c5c383e5063102c6013829f0a96408c6228bfb185630c43e0808b0d8e02c217ac32507ca0bd4455893f127a24dc18cc4ff2a750bd61f282f51296250c1d1893a85eb00941f2854b25c1010652e8041064a2494496892712520e94491408f83fa018c1a6833b00a5010652e808f077201042a0943a811f29741dc80410676549492a828910f50106020888716e62dac5bb8afb1402138c047404189be) (ReplayFast.packedGroup 6 0x5562b78640829f0d0c0b5413385aa4c12095d4d92441049e19581a882230fcc2f040b1855602c2080c4e713fd03fe1b994f081fb14349f940fb858e0eb2075c30924a503a6273957081b313a499e40d78a3a50ea067d34b0d4a449a03ec21700fa0282059d54b284902b623590fc814f121429a409d8af23aba04bc00506d502461fa83aa811f4b042fe408da212166203bc3fb2af501ae24183f90a69009e02683cb004d01a60ec804e80c7081494c405b87924e9a022c04500c501661138c7f203231ea02bc34903b1010662c818d18c900ee61e8c3b0b9630e201cc2c50e5d00c68a08414804f0f0c29a402593be00c401281ff0cd617ec157830b069a00e416d82d7004e03ea01cc66b0ca21a4434a85570bc614cc31b403786720cac3284027861605a2012c9df00620c2c33585fb055e15ec2f3863b0b2601042a386250c52035c047855f00ae14e429e855d01da009432a86510226423411890970a6a025c18b83d5043600ec1b7846f07fe1d440448a5d01d201a40138067006d009e26f8027049a016421587730ef21b6c3de80eb14362d7c0808039113d0166290847b140e2e040f38afe804f137c01383010cce0a5c33287e70a4211ec36d887913e249ac575403b8cd6277c2fd82af0082189429e853901da164c06b8629004a044c29a83990caa086c3289097068a00c41858231006e092420881b9034900de18582af01f5009e18086670fde1fcc3de873b01d6078c0f68868804b19ac4ef85fb055e0104312853d0a7203b42ae85930c52035c04780310abe015c2a3830b0af6179c31d8127012e00ec03392fd013a00dc846832f0c9a4af41a684f903be02a48eb803300b6009c07f80590f7a0094075881a80b31fbc3c2814f12920a6445888bf128a135420080cf0945009635387bd00b203ac0128928804f016c013806b00ee09340a787ef0f7a03ac19d8b8680ef303c03b80eb025604cc06c40778f821eec35b87e900b207440a7803913c901ae1c080eb0f761fa40a781f30499016e292805b064a0e44013806b1055016e1f283e707ba2db201bc09d13be19ac2fd82af006200ec033859325fa0c2c02086290c4a035c0478127012e14f429c80ed0aba157c02b85470af6179c31d809902aa00cc02d83d50a4a14d408884b900a2029c1d3834f006e01dc07f832519d60f741c64077814e009c03580b3011a2e7a035c06b07720f8c1ec833a804f25f4013806b0771016e03392fd055e049c185857b0c7601dc0f780eb01fa1f0c3dd80350df21fa408c80ff053e016c125811d02ae25f401380210726223202dd05505ae18ec2bd82af024e019c97e807703de03f401a811901fe497c95a820903e214b425c83a700b60d3c04880ad011907c629a8399208d01de03b81ed03c60e044054155a3ae013c05481198a220cb406e811880ef04ac03b80d984d2262203bc297026601dc4de89b1138a22bc2d580d880ef07c43f686f502aa25f40358943129624ec27f80768257246c5ac806b133502764ef866b0bf60abc018803b00ce164c97e830b008218a431280d7011e049c04b853d0a7203b42ae855f00ae151c2bd85e70c76015404c806f0a160f54234846f0ea20224095925f069a4ad40ef820900b60274931803501fa08ac0f887e70e4209a4123891b00d62d62123c297048e04cc1334269961e01ac47f4247863a0c8458d422b9362270c4e289a9105a26e44c488af09ba141423d953f03a107c61ba92df129503f611580eb0f821eec3f492df049a0a641ca82dd00d6137ca9e894c80b7019c02880e900d201ac26f8247049a314c13480ff01fa476c3dc87c1003a1c8435b82f503e20a5c133813300b621aa17acb4d16c611eca9e42478602199c3f387ef0fe61fd43de80eb048e1cec14b8b6116a62bc428290030d11091e0f88b61064e27e20f8c31d063e0c844f3412b80ce0c2c16b80fb825a092a034c2990cce1f9c3f786db0f7a03ac03440e981d203ec4d5882f1386262c095899c80ab1454a02403b808214e4335862500aa00ec06dc0990a2a4fc201dc0550cd617ec4ef82af00620c2c2c980410c52189406b808f024e025c29e853901da15742af80570a8e15ec2f3863b00de142c32680db07aa11a423783ff0ea202240f88247049a0a6426f803b013a0b74215877d0ef241ac3de80eb113e2c640e8894a85bb11f423d892c8077014401d429996ee2e4c5ad889902562c4201dc5e709be09a40f780fd0f821aa4215847b15fe00ec446426994362e0444f8b19064600e423d952a848f02242bd84e30cce1f9c3f687ef0db61c843bb87bd048e03ac034842b0a4211ec4458afd24d62812034cb8714262d640348896848f02242bd809d065a0d340ef81990ba2024c1048269161e091c5ac4269885611f423d892883e302242f381f1013a0cb4931834d006a077c11589b1138627144d4882d137222bc282847b004a137419e422b8ba21ee43e087bb0fea1adc3f48269072608ac1264269905625f402c422b938e267419085050b461a220f8c5e700a203a407d824d105e270c01d898a81f7198c1c9851f137226b44c281e712a903a63f387ef0db61ef407480eb83de1742074c9b11336256441680698072040202ac66b0bf6277c15780310616164c02086290c4a035c0478127012e14f429c80ed0a8e15ec2f3863b00d2)) (q (ReplayFast.packedGroup 6 0x401c20b841d004a32f2342c539197519e68758bd68ccf1baca59414b994e002495c8c61092e00145d4814b0456190465e407380e618fa332c26121d5198e00c8dd08c83534c012463f994e18e6002863180262ea2039c0732ad618e431f853b002607b464d8cb718c232e40a686308c7f004c0f68c9b197e318465c826104424d1231cc6410a76004c2fa80732ad60d3c1b8859d07fe18fc00086390cc627dc65e80250cd6105ca20905f27ad198e78a8d6d1fde107c330c6ed27ad19062fa80732ad60d3c1b883ff002618fc0008639197e318464d9159083e4f6231fd56b069e309c00689f7187e00942218417263e0b748034639843a50f402c40d1a4da00ca039c5f501a214ec039863e83db00045d4407380262ea400080730c720d3c1ff8d6703da3b9476393d7029a4ea2068c5f501a218fea908fb9191d03460098ba9000201cc0688639836a15cc7e082bb193503461a783ff1d8e3bb46b381ed04c2088488193d680e7000464781b50ae64a8c7e086bd1ffa0adc63092930432107c06880728c63159c9e446298cd6095230ac0051841184e0098c208c13005c68f432f865e171a2fbc0172635116600084588beb4c5465a45e18bc235f22f9c0171a3517be00b8d308bcb4ef477645e1800230da2eec0171a41175e00b8d1c8ba7061c2e8c1d30301112622480248b9f380c2a08dee8b9b06bc93b45bf835e0bce992935b24ed00e61798038887f10fc01245b7815601c22d7c2630d75073e1c081cf043102ce28e85390a760094335841708660f5c29685d70166164c24b94e88b1706e42a5c2b70a9516061db95068ac7126c8ca41918aea1e8435287990f5a06dc7d993e9076e0642290c41108ca14822b0c4a90fbd157e15e92ce83cf415c0f3455d8dda4fba162c52f0a56133416245578a6213322a7c223083a3ffa2a5c025082e3ef48348fbf071252540bb4549843a49fa15cc0130571151e21e94e5227e0d6c28593da857300145fc42a1887a44fc81c83fb2379062e3cc87cf0f5a1bc434181b51f72182c2d78fc10276062c15c82a087573fdc7e542f9831a0e3c17c83ab22ca0dea293c0a1246e0292292d4d924be4efa1bad02d06e9148e3d0906722fa1bb43c684172746048a268c29b0431073e0e78184870313441698380893346743d384988a43500420980250351147e15e94ca835313a4266414f847e453c0f1814f04fa06a418482188a3b12a479f4515876e447a287c1b7201914261c292b1280501c611080708a0f060c08c83868a0b0d7c653445d88ee1172053c50b014d140e28595408a0351ac77744ffaa16039a27ec30305d113de15e84f688bb13fc9d9878108b913e670d8f8b093e3daa27bc5771f75045608a80a289e713cc27b8efd1bf113de15e82bb1c3d13ce7658f2905823802271c41d0bdd13860028c3489bb0c6c2cc44d5aace12cc2094297877e0a5a269c30925e90fb61f691de899310f489f908b06b5128e15f820e88ff3fd495c847f0b2d124e1b2835a85bb0f0416e447f86264bb223ed2a723be177a23dc4890906104223cc4a72a8911ce1c18385077e07ba238d4fb015111ae1a491f6855f10bc31b8347055e4932217c5ff085e17ea225d303022d10de8f78386885b10b476393d11bed10b621b842d05823c7a21bcdff057a3872217c30f0cf910b615f82bb1ddd10ae1a281ac884b3dfc7c285cb1eed106e2e58cb6881b1034ab444198a6a4c7cab3440d864e0b1c169920b24651006a13834c87f75004274903880ab195402a864e87ef054c032916b068a33121cdc39b2b2d0f9e0a6824c87cb3c3c3418f0a81934ccca5780c8811b428404643e386b60fac1c143e188b608bc21091c122690f7621e802487270e4c63443db886e12a420943d988524b621ebc5352282119420a433f8eae0cfa1eac4af070d0f2e10d8303042d07be25981ee877b0e7c1cc853487774e7c1dd82c1057a37f21ddcec51be903d607a8bd4877305640ad834c875b375420e8dcc87570d5c830873f043a3efc8838218874b090410c43a3a4ba4b4c1e484e7216a014c08784ca81ff03fc7c9856928410e561ca8321a6e20c847b443959e6235dc79c844b1e69073e0e081cf0e564ec40c1402d805a47b20dfc1bf058e0d32133c68304cd0136289804c872700445d0404587de01121c8c4290f950e361f483a687030b1c8e6834c86eb0a6c17f4371802e314a1b7c679061e443a1b1c2e3207a4f8426287c901c90d860b0956c8107104c10d821901ca020c7a5433f8e8615fa19ec21d0f3e557219dc32b2a290ce61898591258901e6156807901950cbe972853f24850c9e15283258556085a191c6010b32105c8054321885235f218fcfdd03cd02c6058821686330edc0db8fcc862f0b4c45b834c860319cc2ca42ffa21e085c136834c85fb09bc10b42f5a5620e141cf853485bb0f1c29a42c58866117c206429f8582085214cc0151b990a5e1e2853484d3004467342678ace4b32126c2612335092624e93e8848f00446e142318032370a115d0ed2799047e0c6811e844f0e249ae41f3a4821a720f8c3870d5647bc3a540219076537c431802111e907be253853483db105c0128a2283cf088c0e841e38bfa1804245917283bf174c2c941d182a2048a0dcc90d004906a6152957882d754cca7341699cda309a0abc52d23d5) (ReplayFast.packedGroup 6 0xbec1138cb888070024630428d8012359a140c4db04cb0a041328c9900b63b44797828d18da15e42c58370851b105c2108cb105f60094656428184ca0a3464d8c8f18de10142bc8605083e00e41b8803526a20a04979854f18ea087465b814d1fde05e482e86eb036a1d547fe87dd08ba100a146c26500b60a347638f110af2107c01c8f150d3e3c743e590690f423c6c1c4949502690a36647841f06e210142bc828c8b173fec2a7c497093a31d417187e4851b019c637830d1ff6127463a4265994e326c146826518c20f64009854f26a200045f6454f98ea31bc24e8579050255f48078cbc87b3004c252428d8026099414683d900022e921ecc03907b240f410e8241094a15e40008bb5176617d45d744a580022e8a1eccc8f0af231d424e8039201e000461f82fb0d0e30ea146c26518ba0dc4146830d18ad0a3662d805b18ea12742bc83ff05f63fec632858b26e10996009805b1af6016c27d425f8b620e24a0340398d2e00e2059c0d70ca100e6059837107b20b9495b91ab030e099401c805b051a153ca259273094a4864875857104be098435c454f8cca4864252403984ca02cc1ec837100b61a3401c83711c120b9495b854e8073555400280388d1b0b9400291ab030e4adcaaa86bd007219940a48d771b020e3c98793910b12105c37687da807305bc066863b1e5e3d5401c8d7a84cb02cc1ec868d000a382413246bd85ca4adc29d80368d1b02cc1ec8e0904ca02cc1ec91ab030e0dc417292b72aaa382402d8f131e223c1c6b68f190ae21afc35e868d26d612c4874468da2f205bc34681032a1e1d3c05d929e8d7f016435046bd804a43d478b46bb81024142278d05109e255fa35ccdd70a7e374a1ecc3d90c611ade25e810b01c10f6600083d889db13b422646b584421ac62bc814687b310141ec8c8f0af21ac464d43d980020dc40599157061b0b8c81e810324e60c3482940b38c7218c40598ca686af061c7f440b3816610141ab8549196a00041ec85390cca1ac60a48c608ccb15c42b58f7887b355ac29c853b07b2153e02c86b719750f663358cbb0ae20f641c4859918c232fc0c386648a9355ac64d43d9804a19ac20b8fc5092e015420a40b3880a02cc63a8c8f057615e47f6853b197d02ce29c80b2826b1bb435281348167101400c8549191e326c2bc82f9197232ec63784e1016632f4214822f20d23ee41ec8389295515261ab8cb489c3000463043578c720d5a26dc05b002613821abc40506ae31d426d8539057612742a4854f1f623cda2a7c54f1f623e022a4c57927420aec7d88fed1ef23e0c0a3866b0a91136e202835700b631d41b8853909b61ac435a8f39044632bc35bc571028d1ad665e849d0446467c2a78767056e3f8c9a946b19da2127464a8571201e3baa26dc49d0bce1ac435a86b71e6e3cd42b890d11f923fec7e581490eda0ed41d984db207611d43e846b7a21a32e235ac3ff004a06e435a8417056e4002358c5e71da212747748571221a3fec20b86b08d6b19ac0dc85fd05b618ac34546b3800230ba1abc3570d2f000431844fb800230d21abc3570c7d135e0028ca688ef016c34b435780b631d41ab8477080912960098bd688ef12742bc879d093a11dc9ef8d8088ef15e41ff900f0b163612202c05b19650d5e1068c9a84b73b440098614841b55ac64741478f42051c7ef414984424f2409b8fde828f1bb409b81228073088420f820d0dd61c649d281250292051c01c420d8e823ff41ab8355080a11dc2034039841a083c12d803888ef13ec26b847707be1292358ceeb004a3b9a357d27101cd172639494b9071217243da46a9a55e4514394469f9e2e0bec76340378cd60b948bc81130ca200dc34f46a78b924afa01bc66b006d0dbe2618293207a415417195110caa0a8c12a867306dd1a76692853f1a4105e610b821b043a0adc09186fb02f11a6ea7c84108d2f00646e54687848255f433581e2857347240124227819a009415c8417044d0ae615c81b886a714b418d42b98cd60ae4394433980022f1215cc2cb05c2545a02dd31500b632d2116d21d045a118423283bc80e70d4c1ab835d082e125202dc2b900b601cc9f084c5003236a43f2905105a213d48ea91228573449402dc07327c21a5c1b8839d0672548415c93e1073a016c7dc8686857301cc19c8c8e80e71a5c03982b88d2f1a5c9f0838906e24e9c1e08339098a016c65d8ca7191e15cc00c906918de105c20e9051197a13d401283ae8d2f01cc63a4695800a17da349c00f18411a3600c868c8d1f34547048d0c8d1b36fc7048db486734f848bc91ab067248d20cac3c9032a4972345d213069a4a7c8e6408b9c9a022c6d44689873a477c95c864b254e164a039c07318f91a1620b8025190117d620e918885af0b5c10d4323883e4ca49eb424d835e013a08ac0bd0229052e335832280e701cc0a585f50d0a0934344853f256e074c1e492d3059e490c0c081ad03fe171a344c07319751a1603986848beb052c03985f52a420dc4343853900261a1c1e486890d1605340908fe320ce329c0028c3b0ada3082345cc39000a3cca344c013200a1a240a681211fc6419ca1c856d184200046b34689987200046bf46879dd23de42b686e2849b55ac0098017178a348468e8d15000214fc0a68cd3049a34920a5c5f500e60dc465d814b0792))))) (q (q (q (ReplayFast.packedGroup 6 0x11e41cb84b308c214d2215c74b0396060490d956108560baa3bdd2d522ed1de61a5826f0535146e29585130a3611c23bbc385070e4ac492283d08eeb043c04d83cd07d600ca3abc1cb243606043a58757240609cc175834d020607f490047578a7a072c90d81810e96150c3ab814305d607ec1a1832d009a05b23b9d427039609f40c092770ec6085a3b5c74b03960b6ca58868a8ed34b140d68185068a0baa3b2c52b01951d868ef928d0ebf0fe41f683d08eb714349ac84ca8eb3105c1ce913a8eaf437c1e384568e9f142c263852f08d11d261e091ec8d771ac435d474788664c623a2c4c103bd036e20a841301b6015427784528e87040c3f29051060e0ba4006832900ea028239fc4132452105221ac4c108261054240846f0a26436a040c413082a020421a80ac8e73086403f80de8d1b1a3487f41df83be104a39bd3a700921cca14dc29b042d1cd6081804d814202a405e8029009a11a2399d3e1098a558a22bc10308ae42f2225d5910896014a398c3f501d21e5a2e6c4670829145e2e68fc0815b02b4237851701c11cb614e827d020642f49dc91668e4f0e748e8472585ba0e1a391d2b907f212bc1f6847d06360d2433d84488b6f16dc9a54721892e4ae238fc47d03fe0d2497684488deb0e7423c86f48e3b540ca384031886200c2386c433046e18b42ff470b877a11ca384c39d25724a34265852f0a624c7c856470787f20fb48e74703883e4bfc94946fba25e38aa37cc0d90b311bde21a84d48deb13248ef46f3a2d61e5a378c43d072e1352377c2dd077a0e0a329d10901ae194a337c00f19fd09ae16680f701c1089e391826a81671084113403785ca45e48d58037258a1d3c33780b28dc70edc2b8825f9f7a033c85590cf04bd089e1129188827342e409c917a8373009411381b88dc315d42b88fa48dbf15c42b58f9e8dbb3fac7e486cd007a035236dc22523891b668c487d920191b562b88e7e8da73f047e481af278d1b2625582c901e303c4072409d8aee0272363cfbd0f423efc37690ef27551b1602e8152880b1014754856f1d5d1b0e75d856929051b0615e82bb1b4d1afe2bc85771e451af62a78e3e8d77457c261875108a619c402a46b98d06482235ac68320851ace2cb859303464bb2358d15f0986036a2c8c5911de615cc7cc46a9a122164a34fc2c11f651a66a2493310d311a3624b90ca8c3715bc30d46678442128a30dc2bd232516de38d93ac8b2315dc779458b833a06022c2c5790ae215d4781454f8af215d4722454b86e615d469a4549a436538a291c26d04ee0bfc1a6830f2ab914868b880fb069913c6261915f05c6415430d865689b705441af852289af15e42ba8e8286fb15e42ba8ece842b098ca08909e82bf08540db845522560df20a7c15f029d0236040808c88ff15b4a1141ed841207b217cc57905f10fee21e83fa87f30e7423f4317858e0c5a1f1c22f27810e462948390872f0e5c1f141bf839206fa016c3f900590bfe81682fe88ef120ca4f4449873a1662056c40b015900e608e803883d710840f540ed854603b21abc2b706ae0602202c5750ae23b0a19ed36504a908561db833d29d608521c8c4e92936104a19ec5790c1e1ec485b4269a85a342a105c3b7042907b61108ca4836b12ac79f417982f22f0400a8bea82f3003c134417184320cf410d414b8b22194209dc0391cb101c68928039807232dc00981ed00e23182055c14d1fda1e643d086f1026a05c42c24071803205340bc805b04424e941f386e50dd21bc47e880710156052c23b954d036a095c647820b261204ea0dac411014a105c2db414b80e21122055c179029a4e943748fd107ce08840a5805b1eaa55348af839080e305e41f38019029a0dc40da8405002631bc6478ba9000a32fc9d286ed23ce119c20b80710156329c052833f240609d43458cb8880b1ad40bc4391a66a31d20bcc01902f10996261875103bf1aec2784179880a05e40da8c9b18de1a5c318820d04ca0dbc02d80391976318426b82f1197e05342bc82f91972077c1c88cbc83bf0bc428e85210cd6105caca84330bfa0f5c10e934f03bd0f661ec8d66836b052c65a4179880a15c4132814d036a05e464d41b5993606d401c956b0b3a04c46da82f10a8906d6132814d080a15c40a584db193e05e60da817904ae04ec37786f31fc63efc09187d91f69136e0a58f1308bb55ac77141df8cd6077a224c14b00b63d52113c4172511052e2a4814d09b60dc40a58449000a089c009845d044205249d285710dd23f4410782b7256e30f222ec14b0012004c0028bd6889315240a6814b044e136c22e854b0af2468c9e481470026088c5d98bb108922e722a5c45d0c25136e26d814a8a9300e43f5845d800a052e22e840506e2052c113854900261acc0a68d7704424ca49d293ef0dd24a1479b454988ba00e4799445d802607b4113814b080a318420f81490cce1d047fe944e8297089c202845d029a052c647857900264f245d3800118bd052e22e814d080a089c64785790d62468c0a485370f42004c10e82230e821d5409a81870af2052c0008bb10a922eca0a5cc67029631922a4c54b0d51117611384050072324c2bc81490072318c140c0010fd5089e00c8549044d099601c8cb6844f326c1328281191e100c63780670af20ffc1b8805b0a9e0c348da8c75197a) (q (ReplayFast.packedGroup 6 0x150c18384250936008c63e874b056e48648658f1c884b008c63e92191e3d0c1e0118307084a31f490c8f1084d7072c2a090df02064e2c02583ef079a1434135442598fa008c0e581850eae0a442a1921b050e0b64006834d243e095c7f5906724320fc43b68fc3283e3c321f8d40f08b636fa183c54318fa008c18392191e590c1e63e824700460c1c79185af1bbd0c1e14883071d4e3cf2183d2191b810a4600287a4848f008c3ab8f608047150c011404d84420af4148851e804732d464785410046091c0268c750f06031e1608cbf219632ea026c247018e008ca31804d060e361c6bd85631a7d0c1ea318cb3093631bc8ca949100223cec0028c40848f031c01194631ec236247c582470f0646546ec827d04360f2c15b82ed021a1b4a123cf8b009a37648d48011083e310c079c0051e79031e01194631982031c6c18d871ada35ec34182bd1509031e660802328c631f40638c750f421c6c3338c9a818f3304011946318fa3f547888f1d093652447839195000a031c6df40e182061f94070830705d20ca439a40c78206008c3e087c52afd008e2a180230a7a31f465a854128c203cc7c28ee91b06385c24f80c71ff6107c79b40f38a8251840798eef1bee3bb4341849f218a465415b842d214a36d2079c54128c203cc27c8d87018e3fec20f8f3a81e71504a3080c720ce3fac7e1876d01e650746a281a7a83e3812079cd89283e3cf2063c54128c21c24a8e8cb91f7a3efc0bb86c7085901b61608704808b3cac2bb8ecc804715040118543048e5184022806d018e360c7b38f831d4e3cda063ccb50a8251842a180c71dda361c3de8f3a818f1504a3091a918c2107c653406da8c237646e98d3f1b9a370c6eb918501e6107c98340458a7a150463e94610046150c123846d000a31bc9c49381008a4ae424b9194808b116c0d3952120ce46a47f18045024a087403688ed042e09b40634311802230f2145c18d0d8d091e2a1804d84fa040c026872c82131b2c0848efa8083010462d40238a82008c65d41098d9615a478140f39fd61db48ca92931a7d02f61238c2e808b2f5c6bf8d6722023602011c543017a1674a3087a10e36008c7898f6d1dc63daca1b8dcc8047011405e853d062200142ce94610516042424b8ffb082e03cc0028109095e0b741bf83c107e2008c12582a306861fa490f40238c0217fc01182b5091e165c0b0d45b034a058401943f1869219dc1cdc5e30b250a2e2ce946120ce3f0c7f5846d070e0e0c3f7849707123fec20b828b01e74dc407991951e750a2e8b4859d28c20a2c1cd80c50c5a01cc7838ed10abe3cf21cdc39b07ab0d841a6439b82825212145c349068e19dcac39226808b14f463e8311000a02f42ce94612a4213d43d086ed024204940a2821d00b20e6c1e383c1051614d41d78385092e3fec20b842f0c020ad424791090cfa03ac0198349008a037a1cdc3d507061fb4973805d07e200cc15a842e862300341cd852b0a5e02f429e859d06220e748ef872329a60d6c83985ff2b1e092c1a182a305561fac3e443118b3a518463e952106221e843768121084a05446108bd7273a309a212cee51afe4e7478a40bd8a7a31f408187db092e12ec2578425000a150c026827305061f2428482dd017a1f0ca8784552a1247a42d886030b4e102465a45b18b3a518485d84f48a13040c2128543009a050485a442582061f6c25d853d0b3a518463e800d0a860e6c22b853305061bcc3e483b106fe0d2423e8065009606bc95995210f321e843d686ed0b6216cc090803b084a1a0c0a88f7489eb3c4c7b68ee31afa43547b2446b8f423fec3768417024a180402c4311987600446e8410987821f6c1c28109062203941748309060a11aa145c4af263e1f6c1c285090212012427a80e505d20c0c30083470516050c0a2805902451fbe1ea838709761bba3f6c3d5075e0e0a3f5c04902851fa602487c887371fa41e382dd073650a23f4c15707360e0a2d3c7670eda3ff47f592a30ade288c7678d6b1dbe3be42a68f048b4b3f7c7e981ed057a35aa2d1c5a715fa2c042d185a48b4f06bc2d285ab0b4e2e0a188d231221213d4188834923ee0eba3f3d25f0b2d1f7e025907100ca44e40a147dbaac60e123e4c2e90d5d132e3e384ca817f09cc05f80a08f8f14b41e3916c8f8b1d3c263852b29f91f0e84e84fd01bd1f06294852f08d211c20b6c2ab02da1d8c12a8203297110d63a28434892353241e9402f892200bc0654629861e18a23dec41f25464c1c7fd47bb8092558a3dcc4c5257254823dbc0171c551ed6a1990c68f63405c86447ab8cb205523d3c1030f1909ae13580e68f4b072c3a590c1078247b4900810323de4ae42a446f38de642d239cc2df08a2040c3f280df0e7212ac84d479f86861de2386d0ff0966129c377870d039d1e7693b93b9037d0cf616f845125360cf23c9c00904fa086c86b9263217e4ee40508461000a032a3c0c1030f021e323c8c49721fd1e0686f810303be1434900805d079915260e582870a911df637886f50efa1e023c6c6ab24021e2e1f791ec850f1d2c16c81cb03020d2c0fd828702851e2637a87608f0f43fc25384b30e8e1bba383c6f525724a341ce8707094e1bbc218836706b51e1626090db25624cbc1e84781887a40e489f8479096611bc3bfc485085d1df621e9039227e) (ReplayFast.packedGroup 6 0x150c776828b1b6a0f846b3800900023b446108311883a4cda145c53d1dca150c7768623264a07ac10e86e90dda1e8ca5685ed222a3b4432c8417072e05ca021c02306a6150c02194bf024631bc65f94bf08b614dc3cc8ffd0f9e102424b86ff18ea127465940438a7a150c0218c6f197e116c14585731ee23e041f08d8300020c42145c5371ffa102424b92b9197a423c65340438a7a150c81690a5264a0eb4165821d0dca1ba47f186ed00861e543d190670ae63e0c7b88f81187a188ca56911502a215543ac8f3681a3034464741eba96a40b485293250596087402181d1184103460208c7d03d60a2c65c404384fa150c1b08163069a050c15693b9014a043c02180d0875b4c9410e90a505e604940e293b1030e4ee48fb80490c960e1a1a9c53d0a8640b41ba80250cd60d4c1a495950bfa55741b0816d2ad9048e3d086ed214a4c9415b821d0246051428b43598ada0a2a1a9c5430a7a1a1a15cc10b07990a36a2185731e4101060208cb481a70634808404199361504020408d875a370a020c023011a31d4020849d06b2034c774857105723bac80791b5051a3b4215ccee90ae2127415c40d3893a15e415d85370d9e1d547fe80d326561f743e8840709be11d415d80d50af23fac7e08fd1286a1efa020c041196502362a0854300460d640208cb318fa0d4c7748eed0ae2023477582231fc23f7c15b825704c60fbc6da435380460d640208cb318fa15e40468353084a14f42bc8feb20ce3f442219113197a088c2a684e32236181c7ba4443a6e210740008f7303ce30fa212cf3b1e72088c7f08fdf056e095c1318dc307df0fbc3f24353800a002402c853d0f4232dc37681d11751023629e808d084a009420b866b1ff641a424b838927e21ca41a98592884b009420b8f3b23523fec8898dc3092e11540818519255e42f43cb805305a209cc9c143f19cb23b849d08f5886b3323c011804119661a0465c408d8cd600941ac808d0e52514c35b81ff034a4fc41a082d1268d0fbe25e845686bb039432980e68083010465a431f804a110c22386ef09721c9207ac12101ea04920b9c44906363fd2020cc9b0a7a150c63e80410a82008c65383ef191e05cc000831f0ae632ea18fc35d196e2ea40f3c1e7197905ce18f857302e6360a18fc31f26e24c021f7cc8f0a8207ac3d086ed07de0004a908ba921e632da1f7d52107de31820b9c221083e0fbc9eb817323750fbe110841f0cc204921aec025082e110c2238ffb092e1c9218fc025082e4c7c2268ffb0a56125c9f841eba6e61c4a020c3ef18fa008c29e8c9b001200142a0804125720e74320849700b20d7418f8eeb03d6359a18fc57305763dc461e831f1f010d763d087991ff61bb438d8795082e083c1ad82bb06ba3bac61085e91dc90106a90804126e63b9c7258f7880831e8402086ed1842359c9f68ee480831e8435282bb0bd601021f7c54318ea15040048c7d004613149f087330e6e4ae41c4810301ae195c32782b70cb20fbc7638f190f723c5c2b9858887df131495c804126e61ee46e88d8122923df2020c7a128ea1c6c940804087cb072c3a58181056e061ca3a437d8a863daa03ac2bd00e90ace1f28f0c853b3b7c03a8f50818f159ca3a4075831a42a2011ccb5053a01d401185410566150c0588cc118ea127c06394611dda3ba4865900f056e0e9477540c7893e150c06342b38a8201d40158543198231d4a30849f056610b4183ceed21963ba2159c49f058232fc865876f1e310a760118009194d01d60118075053a0004148cc6f00222ea203ac07519690a1e1be86bf1d9101d603a8c9a84d715bc2b98ece80eb01d40abc5411975030e2c2859080eb008c03a80010f4e150c011807503960024236853d0e960a1c2a4818124360db415b82d9030e0d340ab8fe9018651d42b785711ec1091e0e586ab24020fbc3ef40c3839603840f8942b05ba030c24a841708863754a058f8682af399c7328da921ee1ad2077c50d02ad038615982a9028501d62a18023000201d42ce946118de3fac9c0845b04c61f4c307937a80eb150c03a8103004603bc070874f185903be03a859d004600243a1874f217a050485a95912716131a03ac59d0a865184011800100121d0c24b81030f8e115c12b828301de0ba406f807521c6543a077c10301de430a011c023048e02c60e581b30ee614f43a5818124360b4c97181fd069a09b490f80b10285091e011802b0a82091c7b382471afa008c63e826b048e0a44183856f039606040c390d31e250c1e2a08f251bce08842a18f910dc23c9499d8fa68523091c011826b18fa072c0c281810522486c14382d9030e00341a6921f04ae43ac78942478a82091c6c185430046150463e826b048e0fc418381cb0302061c212857524323c62212cf211f2e45246ee43f1839615040c281810522486c14382d9030e00341a6921f04ae43ac78c42478a86008c1238d8907e2126c3a582b726fd0fc6011826b048e36246bd856f03960614148921b050e0adc16c800d069a487c12b8fd307e235ca183c2470a823e12135c0230eae09aa123c0230056008c18381cb0302061c90d874b0a8615c42b78c7d0a82091c16c8287069a10947918de922923e6a212c1cb0522003490f825721d63c7a183c023060e00ae0e58185243614f41758343068a4814196802a860f))) (q (q (ReplayFast.packedGroup 6 0x3e2a078d5610a8203c407a80ff1e0a15bc77f40ff8ae615dc7d640f59dd61e8438d854121fe125c25384b30dde03d415e90cb1f0103d67108c8b057637ac107956503d903c6ab085410a7a43fc24b84a709661bbc299843308221154a0080a708c219642ff821d28c23ef43d08215202e1c6c10786c11b7a05546dd40e18a82007c7238e611cca4c5473380751c7a0346ab0802a80eb0af434640438a82010c03a8e59193a03443d0866d0e96072c1ab40d18dda330c111808522323242042c1cb2372049203ac01f262a01d478b801f00ea10ac763801f0a8201d4723842b01a23ef47df818d010a31cc38a8f1e810b558400f40758a82007c21580750a820344042854101a255842798fe0810b088c3d086ed024a0634ab08c712726325a03ac0d11cc2399c72f8e651c7a1a0c15e865b21a21f84321404380863d7400f8e63262a10ac7758f891ef601d478d404381c203c402180851e2103c62a08043010a031c0218085003e0f947ac8ee107e24e6c63a950d1af503860218e59010b4c5400f40438a8231f4021808501fe3c4407083e51dc1021629e801f0856034487f84a7010a105c21982dd26d20e0a070cf6100ea3d62068c7af0211010e63e801f008603fc29e80b71e863d147a48f091e8e3d0434182670b963ef40d790cf0b5a0ec403a8ed30302486c8f0804e816f10f4208843d07f61dfc1574043803e10acab0853d016e0eec0218edf1db21a3476e4043aac20eec76b80431f7a0a7480b87910c8e43241598f4d2742382a05bc43d08f2021621782af0c5a5342021cf531e1a01d47a740418e7a48aa011c4b1221603c200fc041003e396c01181cb2036010c0168f13039606040c3874b056e3fa47b440438082072c011901b003e396c0c0874b05b645e490d91e12402013c9718d61010a3c4c0e58181030e1d2c15b85411fd251d405b80431f42159c7d140b78dbe3e3c2b38f8c8087072c0c081870e960b6c2a1853d0782010c32584ad05ba0aac907814304ae505c0f140858082072c01181812436406c00f853d0a82396c0c3874b056e150c00481ad069655bcab692b504ae3c4c04281710c96078a042c0851fa643ac1c486df070a362a042d0eb1b2236342c38d8e803f007c02081cb010a008c80d8181030e1d2c15b8543005a3c747328fe91f0d007e02080850046007c0e5901b0302061c3a582b70a8200b463e8c9b01173fa40f59474805b03440b4401f81ea01040e580230e960b6c042868b01c245e42a1810f003e00043b5921f089e07c423692e3054e0f1c016849505ea12b416e401f8082072c011901b010a043c07a91790e960b6c345853d001a007c7238f151e0e309c1888f1a803f0db40e580e10302061c3a582b70a82007c7f494751ee63ce461f8f8106be154c2d0859f0f1a3584580401f86da39746f68e4d0116300c7318623016e0d7c495801f093107ae7ae85711f0103d601180410a8214f43a5808529321a240e5901b0302061c15b8005001205a463e805901ea1ba47f18fd120ce083c78c85711e2105a60e5874b05b61a2c07081eb02d103460e5874b05b6486c2a1853d0cd603420f5c245292d05a60e5874b05b61a2c070921b0a7a19ac81385fd02da050a087c5410a7a1d2ca4c868903960b6c90d8543063e19ac068800c818f1994a678f5a810b01040e5802324361d2c16d901b03024784900917925c6043c0278541010a0f3429983eb018e061c15b853d18fa0a2c0f581ad2ade55b412b821102d23c5c78391991e210846a3a82110cca3f447ad90d11eb107ae2a0853d039645e480d874b056e06040c3828b24360b6c8f0920125c6043c02783cd0a660fac06383e918ea00241ad81ad082e55bcab6825706a607ac879849d1fc63d6c9488f58818f058c000803323ca050a042c0410396008c80d8181030e1d2c15b85430a82021478e8f7d1cca031c7c14171a8ea3fa48758d96810b01040e580230302486c80d91e1009e0f042a0853d24b248046b091790e960b6c9718187056e02140b88043092e12b4325837f05ba0e5c14583ad02c600040a18059089e09441ca846b04ae2ce48598b470afa3c5a1d6c0230082072c8bc901b0a82125c1cb8181030e1d2c15b921b0a7a0db41d680b9035a13acab795532ada021c12b841703d7101c3b381eb0ee10eb602c844f04a20e547ff816916610e5e72f8e631cc239342b3900e82e3021402081cb0046060490d901b030e00240d6805918fa55bcab682572166326a042c0410396008c0c0921b2036478402783c1240235848bc874b05b64b8c0c382b70a8614f42a08171008612b432582dd01a231f414582ab241e050c0f1800d043a021409285fb0dd218847e8820f184e4aac78342ab84e618b40a182ab0bf90a2e78a8f6f018e3dc20b8c0410396008c0c0921b2036478402783c122f21d2c16d92e32402043c0c382b70a7a15040028009088206b41a5956f2ada4ad412b809b0bfe18848188c7d02e20a2c3058353004243cc3748fe31fa2419c10885a91e310d4e33c8c2685171f343eb81eb9fc61c6c8798211184d05c678a90eb1afd03460b18001028649ec0f14043870a500c3274041996a1504020854318fa008c06883530a7a010c7748eed1dd63b941458ee10ae24f8c9f78feb1ffa1bb43d181eb02e236d4171845b0fa237da145c53d1dca) (ReplayFast.packedGroup 6 0x9f41a9853d042e08741ae81b328c23bac2fa8ee486bb387470c8e130ade17d21a9c27d019a0d4c1abd4272ad2085c12f81810ec6050a1a9d4611dde51fc775408d869e37640468db5230a15bc8348ffd071249841c18da107621dea18fc1b31c2d083601b8015063e0832191c2b70a1d0c7e6378311a14a0adc2878cba841b083401b42dba64a0a6610d825f20ae0bca12fc27d037e0ab4293411b8582035201dc03b18a5033e3cc87cf08b646543e884970dfe33ca045c511023500ee2a0853d0a8600ea042c5811b9500ee067803b010a3cf479b8f2f0b023cc2042c03b019e02140458f6d1ece3d540c88ee28117330465d85811965021601d80cf006e02147b68f671eaa3dac1db93e907a61e0c0d79176810b0014067803b006e06240458084848b15bc2ba8f5a83133e147b093e902e306cc3c1403b819e329c01d8005001e310201dc005007651847de9017198205c40b98cbb0cb21c840aa4171801e05c201dc005031233049bc87990f5a32ec007868326f230ec61c803b04ce00fc2d64189806e509c122870929320b7c26840cf8a8214f4067818883db372c85881ec831300dc14c94bf05b63d9c7b18f55036e0edc12f818885b752fc00a87a10dda1a9416d8c7505f7428c63742dba97e0424852908505e50a6616d8ee305c2429414c42db802a0b447708ee91b6a09248518c7485a306cc1708c75214a0422131d0a31b6904260848dca819f150429e82db04c60b4401b8ca7073a033c3d081870dda0054637859705e607e423e42db84c60b4401b951d019f033c3508015043a4c946e942d184c615cc87d912082e73fd41f6817284c700dc168956b04c50b4601b956b0d250ace2a786bd0aee39a210ac21526ee3322155c4a10c890a9e2a58d350ade34a214ecd6f0aea35d2146d44d053909aea21828d1d9101161358044853b3c842b78f2283cf15040f3428b898a4e9c2a085430a31091e2a18ef4848b15043b04157830e0adc7f34037806e31f2026cf071e360f8c78a4037806e326a016c02d19d500de629803722420914000824718c2055c0268c8e84c7001476842478002091c660404d836e0132045c49b011505c60b88c2084a300046c442478a82318465d82210ade3eaa122c0371981087e2a08c3c83271d740c942158ad2333201bc037193508461db81b70b92061c89383790dfa0e243d686a728a500de01b8c5283db143c7ad41eb8a861aea0f3c5430d6106267b38f650312047a0d6c541297d00de01b81ad1966055c0b781b7019e1b8ca9041ad835a314a0b8cc3d02e230ea0d6c0370a8206b20dcc39d27c106b68908001197606dc80682bb18ea13149d3873325623eda0c6c4c527c23bc40724171831a033a01bc037193505a661e85671875043e007801517d900de63e8c8f006e314c002912081eb1504690403781ea00dc98a8cb518c20c8c6534037994e043c0b48cbd18c200dc110817083134fac68d4171819a32cc65a841f093a3f1c0dc8cb882d3314c2a08ca7196632ec1db8515197615c465c854321c2036a01bcc7522f207342a18036821f179c128810f02d232d44fb8ca682d3314c111810f0a82179c2278cb3079e32d46308ca71976107c1db8b3e821f4c542a08c61194e32cc65d85710a7a419c1f18cb6821309246e940f58002450a045c00f27d230f2042c00f186902060078c2e80874c54770402d802a4e52015c543003700ac02183730036150429e81cb0302061c040802d1c8e3c6478a8c270ae246da016c0430056006c1b981cb0302061c0c282b70a8231f41f2808b005a031a040c1cb030a0b6c0c0921b003e1504aaa8163028602048f0920125c61dd40274081800200140e5818505b614f42a095550ed6036c97184a90c96018ca3785928037326c2a0801f0056010c040808518ea31f4647801d006a04c42bc82bb1fd61e847e08fd31fa21a9418e820f02ee087c0c48cbf04c6096400d872e8103323c021802b18fa007c07a8c7505f615e465c853d021232dc0f38080821315e429e87a10dda10fc5d48cb727da318207ac0f5003d02168af875109860004132835d090211bc05682d12699020699c8bb28057326c0848c7d008600ac040857507c9020600f81090a8231f402183730f021d2c04280010102037412340858e960adc2a0808507ca08846cd41098a82323c02185851fd61f847e885370eaa32ec0848c75085a3f0466084a10f69042663e8cc1057a4a042018cbf18c23ebc865800118de125c3a140859fca021207fd4bd1dc103d68af8751098601542408265015a020488440d19ec215bc7ad40438086034465940e18206037a068c01f262a150400f80d12ac2038478e90ff1e3e125c078cec7194231dc86540e1803e034407880e101ea55842a090ff092e03fc7c581090ade15dc780410984461e8438d84a31bf6354c7f040ff81fe04247e894668213088c89984a31b4a367c36090ca81ff51843d0871b226636f43608fe081eb038407880d1003e150487f84a709661bbca51956508c2029412b94610bce1692078c01f01a203c478d85412ac204c429e90ff092e129c25986ef08661044a00865928c23c747638f1f1f7a405c0aa86450582173a078c0d101c203c400f40d181a2007a078c0f11f0e55842a0853d21fe125c25384b30dde10cc20894010cb251847768d530d46)) (q (ReplayFast.packedGroup 6 0x8ce6d99055207a0b8c357823306660a3a0f1c23f0432453c0f184d30cfa14bc8e142fb84660bec8ff42fd84660bf21aed14d01510d5e08f92d324ba0e8c273931109950d4e94993cd1e710cfe08286ae8647107c9858cc0863755447b1431985c6130c04141c78786071a11cc23925850c4665b9189197d0bee0fc93b085e716e48e741f78aee52220e3c1c703ee014216bc27905ad0b6e20989ef0e7d0b46a0c8414854f0b5410d429f800618c214cc2450e51098e0058c2e84bf119c34d411f87924974969811f0de5038e32b80d701c509263358025048a1ca4a29812d0bfa122c226853109ca0c6c2da8098848b0dac2764211a6c610a48c7420d85d249ca0f6c6f307ea1e5a0e8c0191bb215d46e5415d8bbe0f3c1fe4095812a05720dfd1ff032f178c8f9853128ae48e20c8c0530f16012a0c5d29f02bb06140ae8180831305cc91283490cf505fe10b9459043105c600c8dd882bf02542e3415d832e0b641a6414f8a824392011c3470045048e0ae814e823f14cc3984109a9b2148207ac531072100ae015803c8037006c01e4037823a00da00fc01f0079033e2b7818a816f14e429f80b6811b43fcab4849726a9015602a8cf8810b54847dc407d878a0e1a02ac7b7007b31f401bc03718a500ee29683ae806f150403e8055007a00dc01d80850b0a00540468dd302463ba2046c3b7031209f410d82b7011a0bcc0d783d303d9023637386ed1f7e50fc7d98eee810b015401e8037002a02146e98f8504fa4c940d985750531021601b81b3007a15c400a8055006e00ec9328c75023e09f49dc821b037e0b4c907879c80ab021401d803d006e0dbc932805500fb150c65f4055802a32ec302808d069e033c85290bf27720adc07a8319092e104c03e805481eb40b413e83cb069a18140469325043a15c41db85150d424fbc7eb8ee7030e1bb41c482f303f2165a067c5711b6a0be40db8dd10a7a08446e78dd527d2459436c408da05a5314a7982e1011a195c29186eb0dda050424b8755067e05fc90a81991ef1021601e803b006e021400a80cf0212057c07a81710322374c9de8f8282e33e2c9de8dd882bf00dc3c9947c819f32ec00a8085007a00dc01d8171019e062429e800504fa4c9410d821d056e07b40af8ee5184215740e841ed8a1e3bba0c4cdd902be36d20b8c037036600f42b8808518ea05c479e84a127cd05c601e803b18ea15c40428037002a1e4c08fcdd909420622067ced102be3cf2042c03700760dbc9328015010a3cdc0678dd2810b00f41db803b006e0dbc93280152ad6021400781712aee30bc29e827d264a4ee405a8f330796095408f82111e6905c60078373297e05c410d82b7232505c613e800517d902166da80cf1da100f601b803b02e2005401e8f5b1ec2372c2b7827d264a0c8c3d0821b1dc21bb40d9825e807b00f42a1808501ea3e0c1918dd681eb17946da403daac203d40f6803d04fa086c1e582ed06560bcc3738fbf198232ec34f8c7483db03d46474171806e00ec00a93151eb6372c13e90a529e60adc1a98ee080fb13bc13e932500fa17e4229408da9e64c5c17081410119042679d93bd1b850216106947c807b374c6ec86050d3249946d082c1053e00f404240f5a1fe55a41068497056e51b46ec40cf800a09f485f93b90142002423080ca810b06dc34189e713fa551c810403b8076021468d408da32e05fa042c03b06fa00ec0468037010a3d5438b8f6d0aea53849f381711dc5021601d8037002a373413e90a529e6150415b8ee30a1e3d9a01dc085006e150c692803b011a033c68c8d27093615d42a08d212196524480782b719a60e9469140cf819e021401b8ceb04fa4294a798541056e34341a98d20819f150c2a080851a4a00dc01d808d010a033c08480f502de343c2b18d268213042469640cf8a82150c042808d1a32349407a816f011a021468880371a424a8c7fe80ce81eb150c2a080851a4a023404280f5054e116c0f68085007600dc75391952302127424d8d3718ea344c66f824108a103d60428d2501ea07b40428037041215c48ca849d0d1e31d20f6c085011a3462084cd2f08b634a41538ea7281e460466a82572afa34aa042c541011a00dc08481ed002a0c4404241ed8212023401b801505f6005463a94bf03da12740c490a5056e1b720c4d3e71ba50426046803702123b8477482490b02005463a82631ddd04260468037036631d400a82d10212062413e82da810b374c0428dd8831309140c4408d8a8202321a9c57306f24d2a046c353011a346a106c1b304190d4e01b808d002a0d4c7b38dcd064709f41914353811a00dc7b3835303660d721a9c037011a005422e835306ae0d760468ee286af1e843768dcd2ad24c9412fc25f05e50d4e2b78f6c811b1504046420d84fa0d5a046c54318a600ec01b820d002a02346eb8f8304fa0d4c191c32304350d4e13e8eed284e06cc70d835304364c943bc835e811b083401b8015011a05bca30835d0246374a1bcc3791f810d7628782b7214a31ba046c20d006e00ec00a808d06ba374c77493252ad208dc1af435d86ba09f4992957d043608dc1af94611dde359c3d0849106f31bb42df435f836609f4a13825f241e050a1aecdd91b6a06ccab48da1056e4332046c20d006e00ec00a808d1ba63ba40d983531c2d023601d8037011a) (ReplayFast.packedGroup 6 0x96e12d89e90825096e209841513de526a117c5411d3906b61d18bbe82af08840ab413980720f8209bc56b1d39019e0d68067053e016c01c8e59035a019c14f80390af238f2033d46328c214e4033853f28c1019ea308137035a08bc09b8c2100ce04dc0d6829f18fa000400c945d1ace3b94776958d0e161184208841708661f2c775406782720d3c0339460845f51ac1f34139826e096c0d64137a8c206b40fb813928c604dc2bb948b0aee4974969839903de05c43a38f88826f518c0d68281026e518429c857729163ddc92e814d07de0e2411791ae850315dc0d695430aee03ca09cd463035a10242bb8281000a04e2140c57728c2522c1408f6c881315dcaa181ad835a1024220801f262a521c2044161803e00f487f84a709661bbca51847b0a820dfc29e816100c64ba401941618b26165c1898160888310242a08003184215cc61e443b82b2497c1dc867323ed109616b90a5264a0c0c1dc41ad881210940d6442b8506497a212c5710af2530a0d6c409035a3b82204ce77081252a2018c031082106e674681b91be110262038409071510661128d56871739dc2bb838b1d4910261ff83e2880f39dc201c5731d3d02c601580b1007909461cb85751dde101c2ba8373053e550ca4584031cce174415b81871fce088412844078ae215d47c24403a8c64adca4543e38f3618e40334157a56e055c2e843a38a82451a19cc3e31a0104ee0078d0082730a7c72680391e7904de14f85790aee396402d8e6680cf1e6c14f8c7d0f360a7c033805b002e04dc68b8f3d07fa08ac7684137826e005c29c833907fa04e411592f902750ce614f805b29160a061e4900507dd04ee09b8013002e08ac19c93fb083e40149eb85c30dda460c0c04139802e184c68683c9000240146b34137853e016c2f98f6d04560ff477140678f360a7c29c80671ec617cc72d8f55007205347b683fd287e0a04771406787461e6c14f853f0a7232fc033816f026e15e409d9462826f006414f8feb004e1db409c87a91fda0adc06780ab18ea36a402a87e5296e0fba067c29f026e3972033c53f0f360e8c65f8013053e14e40338f571cba033c09bc0391eed019e1d18cb30f36005c629879b0026019c067813707cf0a7c71e80391ddd04de14f83ef026e43d47bf80391cbd04de1f792b7053e04dc01c8c7c826f107c14f840702e20f9c09b8f1e87df004ca38803907870944aa140cfa616107c06743a38f36005c14f85391c9a3ccc68b8f2f0072053479e83fd287e3b44140c6ed23061742115c1d3256e0fbc1e492d307464f3a033c0670b8215040338e8d1d4208ac14080071c550a0620e85410a7e3a8c29c8e9b266e4a5a033c22b00ce00048ad406780ce08ac0008ca880cf08ac140840300ce14fc204853f0b3a10647af801707861a7220cc41d2a0613ec00b83c30671102601c841d08124c2c7c54409883a00e4a81930b1fe1019e20e829f00ce14fc38e8e648807116411543fd8272100a140c539050108ae2a0822b07e30a7c6434377853e3a32115c53f0a720ddc1158e4d1e623ccc6bb83f11e7108ae1bb85390a7e318465e842907fa31f401c822b26163e2c3e58f76845708bc214853f081205343e5822b20da4b447af44098a723d5c1e185d6880f4c2c73343fd997a396c29f853907fa3d8a201c577004d0ff621487cb1ed50fc61178039084205343e5912d04563d4c3748fe30f46419c31e85f086ef14fc29c85411ab63a647158e8d1d363a8c7508d57045e188c916918926ce125c1bb8389070a3a5a1f7d25d07924b4c0e985d10c9a171c027858f25950b8602d82e107c238aa1f5c4d50dee10ec1f5853487db0e1492d838287d707bc23143e5a6be0e121f0c3e10a86321a037c43d082240e423083e5074201ba1f2c35b06ca156428186750b250f8e002914687c304741e7c01b190d0f1e8ef928d0e4e1bd4383875e8757451c6804015802a36ba1c5d3151d310e060078d068647305c2b38c18855709a42b7940d1a0d084626a8433083104de3cf8380804f326c31f8027026e004c29b8ffd175200043818c60826f009c1ca80170f421a9429b86cf007232d46608c532ac243fc63a849726460b0430680d5197606bc07c81358792014a013ccb30c7e0e54013803900260c8c067c4e11751009e31f83951f7a405c3d086a50dda04dc01c80170026006423f8135175231bc65c8187196a330462982f1075632fc1c4838b019e32ec013859918ea196416082aa819f3ec4a7580ce826f04dc01c8cbd196a3304a178cb2826f32f48ab82f11966004c17c8cbf17521e8483386ed09c200e466083e3042244b465b838b026e14e40678cba8787107473743bb8742124a1dbc3cb043602a485e810d05d90bd695c83f90a7614fc38f41df800a454202ec6ef094e0bd2013c1b503be040c25b87470a6a017401343ad80260a7c60143a5845e4d821cbc039072b0a7c63e433f833a002c0c18181297650f40fc824327610266012866b097e0cfc21c906f01310cfe31384330bf50b96885833e853306740128299033a52ec28e948f0e5107d60c08183065607740fa824e831b0b940c64391856204ba1bec785098246443dd90da86f310a418ac22506290dae0018c3c86bf000c0ca407d896601f218ac315041e196438c8cc7247108ce1718db324e608ca199d2030dad)))) (q (q (q (ReplayFast.packedGroup 6 0x62c04a91ab0555065e077829f016a065ca25819d012a46ac20241ad800e06840d182e524bd065e14f8e97053e05be2bc8e7682330c3c2cc85950a8247ca08ace870af239ca077c29f00ce03bc0ad82a505622fc408c816f17e202d414f819d2356045208cc11927c20e2498a80ef054a0ac40ad829f000e029422a81ad019a06e405a4119800e03bc033801d02b60a7c15282b117e2065c08c8e770aee09a208cc0b500162fc414f8067033a50ac05080a50306141c22a8119052e0e1423083890cde06b68738e98832f02d407782a505622fc40ad834b06860a7c0ee81090b1639da084c5730aee3b0a077c34706960d0c14f8109000e03bc0cb827329b2050c2a081db0e6e08320cbc067003a39dc2b98577032e3b0c08f8268832f019c98a873302060f8c1c04139a50e2992077c109053e03bc09c809d89ae027473c413980ce0a7c08480ef0696007409c815702df003c67e85791a05057e151934882af42d49289110827304241a5834303ae076413283e281df0d2c1a18067003a09cc00385430286150406181db04ca040c85e80bf0f8211a4077957e82130d2c05a819d0b1646ac952812f04860a8c15691ff17e2028408481391f2a14f40cb4139853e0456033800f1a0615d46854109816a067406485070b7a07d205ac0b50212045409c824702ae042409c80b1022a02d418a815b262a057c13985430a82002c0a18777097212b4aba816f0a6605e61d783ec82df11a405441698022003c675415f8272055c0338541001e458c2b3801119dd055e08481390162045405a831502b60d0c033801d039645e40a1827303e21d24971413b8276019a09ac13500cd04e603e928b021202d409bc06700fa04d600e81950755045603e82150a82045207dd17101f65364200410982125274084856d016a07dc02d822e82134dd405a850100b6031e2a08e76816b02d403e80c71d2d02d605a80c78a82031a05ac13700fb004c033c1390212000c05a80670aea04d2033c15700ce01f474b415780fa0a7c05a93f68213074408441359a4e005c09a806700fa15d474b413580ce04e4752410980ce01f409c84091821019e03e80670162000c2a082ce80fb01f40848135181d01f6001816f00fa0f8a08acea50ad23a72084c07d00ce04e400f80c9000615040b440c9a2e23e540ce8181030614f4060833b02b604bc12181be818306748fa923880fb03042a080c1026a019c0d68003016a032409a80c100fa1c2c6808135022a0052064c1350182150474e81390182150409a85691d49030609a8157064604d40ab80c100ce04e40ce80070302060c1be832b05d64d5c184812f247216541cc855b239d030609a813900ce55a420682d30182055c08486c30b16067409793bf05f5030603381350a82030405d8c0e8183019c1af8178817743fc2599569058e10340f78533077e11cc84a83f507e600cc05d80c90a7e03040af40bb858e4ef405d815fa34e057a0f7d0ff21320a340f74135853e02d409a85690c120a7c0b781d1016a17bc1f1807d0e160456ab08114853b06048fc8594851b103423d94a3006509461ce843106b5074614f80b50bed04d614f813483234d5c125411588c204520b7c0b502ae17740ab856f0269055e03380b10272515209ac0b50272522a05ac067016204d409c80b5080a05e4146816f04a2034205ac1790272055c05a85751e3d02d60338179027204d40ab80b5016207447434157816a04d409c81d102ae019c09a80b11d2d055e03380b1027205bc2ba82511d4902d603385d1030e074c90d92b7026a05e4058813902de02d416c9111020607f41a6819101762fc412b80010746055c2ba82511b1243ac71b41579cb243ac6bd40b580ce074c90d92b702f204e4175810d0322019c95b81790272074c90d82eb021a0ca409a816f016a0a7421b844304a2055c72c444380ce10dc14e81350162110c2ba81571c59110e0338139086e0a7405881571c6d10de09a817902720e8e78f85751e210a7609a817900ce02c409c8d63053a05bc1288d7a826b05e4033813908864eec95b81d30792486c09a82eb021a10da0bcc067074605e4224819518791126033817907de110e1d18cba87df4eec11581d325a60f2403e844b009e478c0e783ef0e1510262ba8c1c82f305e42ba8cb287df09bcac043a38ade05e6660813980ce04e420481390a8204e403383a3062a056ca6c91710646162c0ce800b262a000c00381cb030646ac927812f067e0adc29e821d054647dc2938659186e0fbc107817887df1c6438887411ffa1e3c61782c3283e2f82191c00302d10c568b8844282730e8c02d831502720fbc001832287df11241d141398746016c033956b07de04e4224d31507c504e609c8e3287df019c1d1956b00b60c542b383e11c61016e14f805a862b019c18a956b07c231f20d6c19503590c5603383a3033a002c98a8003000e060c9c68c0d18260cfc5e882b71816107c18a8c1a87470e8c00183ef07460a7c0338c110ad6305c0ce800717a2002c0c1956b181a0a6415b8c0b06f2306a221c1c324950fbe2a083a300060b3e61e85711869070e16781c28747019c1d183ef08861024223d56b07c238b2221c571081238cc220d56b027110262a1956b00350fbe1d18039294d0e8e033879b007255ac0b78e5904a2391a140c5411d19) (ReplayFast.packedGroup 6 0x4ae00e9058823f002c68b411588420e92086cfe3021300748334105883e0412083c01d0a6d041600e930081ff00740a440cb869a409c14d40b5a23a533431a40afa27e10f400494010542442486b82df2419025601e853d00fa453c11f812b04ee08642fe85ff05da19dc269407da29e08fc961853d04fe09dc0f181230a4901c600e86a080cf00745e28d17261a3472011d02d1b660ee4a6c9325047a09f493b872b00060122010c29f00e1007604a802100ce004400e8db50ae615046e94021816a0254058819d01a200740b48066803b019c009801d004604ea00ec07d0042041405780b500ce00742e8819d0019030e20b80251ab5021e1f38e7680fb019c00980210a82030a011c5410043021c07f808700fa00840118405088e01f401181070042101408280871ab202bc05a819d05323aac065938d1d0d032e05a8379056e3fe2011c0b10046032a068c1cb0301032e01080d1010f15c42ba8f850ae215e47748087088231f2043c57100fa032c6468023816a067401191710302060c0e581c304e6021c29340c38042030a082c07d0209041e05780211d1e15c47494105990e041400380b0820b1504065854101ff008407f40cb8ae215e477440c787ae118401840c382de3a5a057c07d004202bc06185790ae25294774800b0161030e05780210186031c00594a6818f008408e80b101fd030e010807d294902be03e879a8043031c061802100ce00741ab83ff0a8202bc03380130715031e057802100ce003ca2f40c3815e0084a3040bf86ce0622057c0af004202fc03e9454817f02d406480b0815f150409b407982f60e0c1c3858f065d012605080a9010e4532010c0210092016c03c81348093008402d956b00f202d41f08049033a38aa024c0212ad601e498a80b50302060c19582e1000e0cfc0fa868b010e012415282a3025d021e1568390809300840c080b500f2016c011956b262a060c1708007067e07d40e0800b1ab6113c03380a5014201240578383070e485c325897d018216542ad813880f3008401180b501620c540ce8273249e06040e58526804302d4043802100f21c9c04dc00b003d00860438021004602d429e85430e5252e42a0944723e60d141a4820303f249dc1734079810e150404380c707fe007c0038079018e0ffc04d9005200e288c20e85731b31026e76885731e6d01e606180b507320dfc04380c707fe007c2a1802100ce0074003844f00f2146c1de8067003a146c1e880bf021a14f41b680cb04e6027c04d86330929032e29e80b50196056c21d40bf816a019c00e80bf020e121c29e80a101de0a0c0824107817e02d4033801d01520a0c29e80ef020b093c9538301069903be9339558819714f405a802300ce0074127814323ee032c2e2867303aa455203cc02300ce007413e90a529b210949929277276207141e885270a5601e2063d3151dc615cc7b340c3810e008405a9315003e14f42cb91f9254e4ba493b824e810f016c203802107c602d425f822d082a104c8f883c5077e526c2dd859a804302d498a80210342007c06180b5034215cc00f805b018d008698a80b5004202e40d1802300ce007404380c30a86027400385410252050c065927503aa497c077804901ae052c1c140ef816a019c00e80bf0f8e1f0437740cb83b6149c1a1833706b9021e010808700b615cc063c3e31d3d02e616b82fd24bd021e05a800b0a86001c096943d05fe021a04ec2730855021e2b9800b0a7a150479b8f670ae6019c6c18f711e323e0c7c093710db500860d2830506260c2c1a3834128ee061c02d80b500ce007498a8219003e059c32a8497097212b404e86ef0a6611141f181d90096008484686508043007c01180b500ce00740ec817300960db400680f90172021c0108417019615cc0638e24819737cc73f8eb31d160aec81740c780ce15cc2d08e7d0aa639d204ed315003e041a03fc48908990116082802a804701fc04e8023008a0824015807d295102760338023008a0824015807f0196027401180cb008a01fc104802b072e04540658397018d01fe03f80cb004603bc98a801f018503be065946100fe032c0338541002639da061c05b1ced01fe03f80ef0a82030c083c05b0275030e03f80ef0a82041a03fc02300fe016c98a801f080501fe0659460808b008c065807f0186047c033801d008a041403e8108823f01fcab083e2820f15dca458ea481df019c00e811e8187016c98a8363003e3a1203fc0cb004602d407780c304d6428c81e905505c64d44137955d0ce619ac12a807f0072041c08ac6d51cf1041e2b985791d5101fe011805500fe0382077c0cb004603bc08382b306de0f8a083c10700721e6a083c067003a008c06580ef020a0276009809c820b1cb401e40ef850e03bc01c8541022903be71c85791c91032e01180b1012b01f46434023816a03bc04a8023033a553a011c0ef016a062c0d68197012a428c08380ef016a019c00e8023019605642a1800b049e001c35d853d0491032e1a68283020a02840548487000e032a011c107016a0d2401186730b2a16641f9800b074d065e2a08094820f025405a81070192062a083c095000e13149d387332562040c08394dc8317521c04ac197012a019c00e811f053e04ea04ac0ef012a0a7c203410982123af204ac0b500ce007414f944b033a)) (q (ReplayFast.packedGroup 6 0x35ec7ae82250a7a150c06f40b385160372053c0b301c6039400183890142029a059c0e30142030c0378f2f0516150c29e80b281cb00bc01540e3805e001c01540df9e5e3d747ab8f5f1eaa188c11f40c3805e0dcc01580c3000e0376017802b0a7a079c0378248818700bc01580070a7a02840378543018602ce79c8f331aee3cc40598f3a81870c8405bccbd18c2089413540a78a7a07bc095937106350286037854103d502461328ba880df00bc005802b00d70e5c643402f805e01ac2a084f1013500be70482e3041200bc8ae806f003a00e463c406f805e5444171915d003e3214017951105c6457400f90f91d420d8c037903d20aa08747048c890142196404882c281431954328808b0b260cd40ff87b281231e8c0e1406f805e5444171915d003e43e47048209071202847508c85003e0d8c74b903d043a0b8c03784970caa19640488c888143007401c868503de38ea048c41d238e0b0a037c01f191208b4642402f80de40f482a82a31c120d8c171802f012218a4328833501160c2c3d981ff04aa514c1228024811716642ca83f3242100be6d99045053e01bc81e9055054608741b182e3005e0564a80958b069a3a5c0488ea10186125c25e81ab0142175404540a1a4be0a7c3f3859507121964050408b83f208142ed83cd009e022a050c1ad03ee02dc748402f80de41142278db3207a415415182e3014e00bc2a0853d205a148c8a586330006497c1dc846d0ce24424a89836d01c6125425e85350282176c03b8206805f411414f806f207a08741b182e320aa024474b8ea10466125c1f18d01005e196464480b7242a028205bc74d0ea61e3c3b693cd05863552053c06f208a0a7c1b190a3061a024474b8ea11a02125c1f193e90143357c0fa8eb281230b8c32a86710ce603dc17180e480df0b8c14984c304b61952035c319001240f482a82a305c60f8c017866b0ce6002c12a404580120952017c0ed0c32194200ac005001600bc00a810b227e024431d829108ca118481c825301d213340f68100805f01140154015808a002c015913f087a0d6c24190390a16125c002800b00de01140488009002a11bc03583650a0613a40da929d0c0231d4017821d04960d0414480a101f2029c07a8c82814f128c15f93ae80d744fc81c850b087a0d6c241801508de042c048863b07f611dc150806b0f2e1a5421e9039002a024431d810b054244fc1ad84770a16120c23783fb00d61e5c19c4015a27e10f41ad90390a16125c002806f008a02448f380a7036a132403580af22a239dc15e82150e020054016824d0a3d02be8a88e84814f44fc21e835b090640e4285810b012218ec26680af09d21892037c06f01ba011400583ce80df44fc048863b00de02dc29c80dd087a50041fd90390a161a5495b85d103a648f48ee858d0992171a037c0a70262077c06f806f087a10442308465053e0114048863b001206d429a842f06ca18ac1ad923f0265029e0ef810b087a10442328009053e0114053929d02670644300406f81ba01bc2a240df8a8a037621e800b18fa00148f3804522a20f82057c0910c7610f481c85572159029e048863b035240e2022c045014e1bc40d980de814f011409c80a7046e08ec21e8411012218eca0083fb0cfa1bd40e780ae808b04e421e8413014e08ec24b84110a16002c00280910c7603742a1940107f619f437a80df008a11bc23d835b071204cc0eb948c8267075c6e540dd812218ec3be80dd01bf04e421e84130822142c00280910c760a842a384cd058a535a06ec20902a610f400280dd23ce082406f801d0725037e9e98db481bb10f42098009014e08ec0d581330822037410d8eb5013e037a06ec139087a1044a008659014e08dc20984970a16002c002809100120adc93d80dd04fe11ec1ad838903421f8c3aa81ac84ff44a423741539d2e007477041398a7a00143188c8681eb007430940a7887a104c20886010bfe086410b80f5090a029c07582a90c2e0eec31b410b812218ec3be40918122042c002937c8217042c048843d23ce001400580450a7a1df4150410b8122042c7524091821600140484101a28e314a048c09118a604e48a34091887a1d4400590390822147425a8091211601ac0a94091a07212d498a843d0ea2002c28e83dd06b60244080815382a6013c8f38c87003607141ba410b8216001401c83ac82170014aa140e7803a3a12013c4b70216039a00ec01d004d02ce00e80b284f700747e7426b803a0c42020c01d008109a600e938484cb00749864251803a136a127c01d0d71091e00e87a8815700740554147803a051a11fc01d09c508f600e8fc0845f0074862422d803a407a10ac01d259d083600e900e83ef00747e241f5803a46d20f7c01d20d1078e00e8fde83bb00747fd41db803a3f220ebc01d1f95074600e8fd6838700747f541b9803a3ef20d6c01d06f5068600e8644832f0074321418b803a16b20bbc01d02ed062600e8fd282e700747f6416f803a486205fc7890dea0e7423c9583251a0fe429a80bf04a105a600e93c282cf00743d0415984f60a9a045c0e50116037a02bc32b00ae0ba20a5c271069905260c3807082770cc41534139801600f2093c1a324be03dc5dd8143066e049c35741358a7a04d2091d14f024609dc2924137803a462c2a841359a36334c68b841f00cd) (ReplayFast.packedGroup 6 0x19c07d803500b6013494681f301e60bd2026c0bd18c2019c07d804d016601bc87f84b300ba14cc10840b383ca073a037cf07020a3c4a026c0bd18c2019c07d853b0166059c08486ed009a00d402d81cf036609c40378217239e0874092818723fd02ce01a805b21fe12cc0f9805d0a66117c26a848b0192187c0cc819f240602cc1a680d104ea51ea079d1df07820e7429d94d324920d6c85685970906123c0cc85ff0166187a054c467015101be298839907c9019e65d8c6101d6043c08a8067006a016c0378f6d21a2041c009876d0e82310ca0f80f280df023465a8ca7093e01ba046c6390069019e63080eb006a0a7c63e80fb021e045487f9569092e0adc033808d019b432c65f408d80b63302033c03500b60bc4033808d02e1019e87f84b3094e033401a812d0a66019c8a8412da1fe12cc1088cbc822b00d402d8f791efe045487f9569092e0adc8658f7d05e2198a08ac0351eca041c00987411ffa30eca0f80051e69043e075810f03663852087c10f01f600d414f8c7d01d63184046831f022a3864ab482b705a60b1c0968e1121fe125c25990cb1c360794108805f069904b601a8109002643447e18bf90eda00140d34115836603aa046c1b9022a405c0468cb4821f00d4075805b0366387207dc371006903ae01a8c61053e31f40b78c9a81bf070c3b681091f8630bca0f80de818318bc2b240b1a94609bc23080a480bf14cc87f84a700be02c205ec16f18c102c60e082dd009d019e16e86c480c3004c01a403b88220bbc2094035990e02c401a803b00c2019c09783030271019e64380350272321c033813d039602c4030803b006a000c0ae82cd005a0124293876522dd019e90d8061807600d464380b122e20d340e48180807700d464380b122e2056201ac067006a321c2a080b10006002c0ae917100760d1c29e80bd025a030408780eb03960504030802d01f60f5c29a92f708ca476c05240fb9e7e147421c87d481d700d405880bd025a03040878c8700ce150c001815b0286061413982a9204e4bdc0759555082a11bc95d85130d5600b2060c0b10016321c2a0854302b60d0c01a800302ba00ec060814304e600b406e91ed2402013c15c92e281bb14b42999326818302c464380030396450a05ecc870162056c05e812f043a060c15b81670e36083c64d4067806a321c2a080b1001605748b8853d033a03040c081830676056c2a1812f0486036406d80fa806b321c2a080b1000645c4033853d01ba067406080350302060c19d815b249e04bc0a0824301f600bc293802c81f702c40ce8c870a7a45c40df40bd990e03ec058406780ce02c4001800b190e04d40ab831502b605a40e5814304e602f20b4c0b1001605a20abc13500ce02c4005815702d3003c6284157826a019c058800b002231b464381cb02d202c48b8854102f2177c0338003001600ec3c681571ac232b470384cf19563cdc2e581db173216ac58b416980ce02c4005803b1e5d04d603380b10006098a033c1910162000c01d806717562eb487a8bb080cf06440588c87026a0c540bc815b00ce003c0088d1b032a3732033c0b1190e0c5420f80b1190e056c001800b001e05a400880671c9e06560e594c6826b321c09a853d032200ec0ca81070e823d547b287f71ec50656643853d0a82107c00881951b9e37449968dd2832b321c05881cb000645c401d81570f06077209acc870162000c005815d001e04d20c8c15d18c105e629e8c8682bb001c0584061875201841b6815c829732e420d8cba816302c4643411f8762076a086c10d209d02ee1f7819481030fbc05d403b80760204643410f886617fc242841081a355a4169814b042d030e06183848193060c0c090ff018603641cc82f30b29030e37c818281373a341348d56810332d404d8c532ac2020204dc0c301610206058800322e206aa01dcc8707fe007c8b8811f0192150404d8081021e00ec06881598252066c902834c8103026c1ff801f02b2020407d815b1a2e072c3a58143056e095c0c48f068103026c1ff801f00060564040409b87fe026a08fc3ff003e0c540ad8543000605648b88ef50186047c1a181cb0352050a0acc19107fe007c003834f02b203240d685410eee12bc0bc8533089a125c2a1853d055e4dc40ee41ad87fe007c0c8810f02b603ec0e5874b0286001c15b8257020e06243a08ffd283e35b20c8c3ff003e45c40018191035703440e58129033648140a1834d035309cc0f892e3078201920c8c191030a15041ff801f018603741a7803b0eee0c54256864b092e001c0bc8533041a113494e8d2283230ffc00f8003018603741a781cd00761ddc00384ad0a8612e4aba81790a6611a4238802c831b06ccab5839d25720f9429884e50cea0fb494e81ce82b300bc0c6415389ee0072055c0ab003904e692580b08267082400e412b848e0072093c3d32612432a087d089059a492a085ce5b053e3a6207bd4ef021103d68d0810881db0e3c28a81d1261e01041d983b5084e108c89840e9823a00aa072c223028d038e11081e2805b043c01640df97b609a462340dd833a034462940c380064482059ce0d2abd00ee3bb875b07064c4c273803a814f061c13d406f883e0772035d09125da104a017c06b005e04c40378c9a8143426c093812e80df01bc64380c301c6028405980a727c2))) (q (q (ReplayFast.packedGroup 6 0xc430e92bb000a150401e93250282026428980528133024c39f83cd0895024e29693428063009400a8415006203641d085db0b2500160128009002a018c12a82170432023c1a683db016a05fc00280c70a5a0e842ed85970b2607ec06c8649082a027c04983650ac9024e2a281c70201023e1a08343205a0b5c947825502fd018e0058025805e018c012800701a2023c2a185410246536481680db24be12fc25a808b01b2429406e80de811f0fc4031402580c6000c98a8063053e1e6c64d802f00c600940478e0f03863f440098f5d1dc24eb40038d7a811f02c40318025011e0fc429e800701b6125c05b810903ae3f0c1a88cbd240e3182047c0630a860fc2012c063005e004c33580250a86026405185cd0116068c0478651204a024c19680a88147030c057408f8cd61a44308925f048617f2012c0250186326a012c025086619ac28e843f00c60f5c29680a30176036c205808b011e1514a7c802f00264234071408f8a7a027405282b5011d02c6031802f002602c405e854301a202e421f80250cd6048c06d840b097e022c060869b01ae038e328832d012502e605c8063017a03442a180b1005e001c16d80dd097e12d406fc3cd07ee00b205cc063017a150c058802f262a001c06d80df214a02e406c808a81bf004c7688e051e723c1c79b85b71aed034600180628183030c78340bd86ee018a058c0bd00c7018c63e40a3804a10cc335843f097e0ef4a6080da80c7018c04dc039190d01a60348ea080c7150c00d902d00c61504a624063803640b401e93150a7a150404d8349038a018c058814529aa04fc3b1816302da080c10e82410436165c2ca836d0ac20e241c680d90826105c0518ba90b4632bc8368e651cc649e472e4063a62a018c0fe859704a651ba058c02f003640b401e809b038a49dc97140a39752141465b409b8a82006c816853d06ea0bfc291821d0796086c1a6823518fa036c06c814923ed01a67428013267239da02bc0c508c2015c034925d0a82556c1c480710026104420b809b026607bc768409b83de3212034c069092e031402b8461262a1d142bd8013013602c41db80bf2aca528c13e8c7d014603e40688ea5020e1b3c060811b1be1034609980d1002604cc0dc9017020e1d04208841706e602047748eeb1dda359c1aa81ef02aa043407b83df0cba197c0f4819281a3004c04340b1803601c204dc0c500ae0bc42a1807080d3031402b829f00d20bc4a394069892e12cc0628057053e118406880690a7a3a12034c4a7018a0a7c0058003000e026c230931500264ab405883b70a7a09e492f85990b2a0dfca9485d900d103463a2829f0016001c04d93150026151406890bf28a20eda068c0131e3e03c478e409ba4ba15041c4809b1d41032e12b818880af4c543a28013041210b4230818904ae528c05240298186150c23391e70412004c08190bd2a1e436412f82850052012c02b81d9069249ca061c2910006030c63e40c9838a07541a640c38186082407440c589660172061d157190d03060098e76817b0a7c14040bb853e1e6a059d2d708ca1a6a040c0131da204cc746407f8026323a038c01301ce3b1a026c0131c79006696b81168027004c00bc06f18c1004e023816f00e2326c00c801305e231ba009c03500fe31d40408013009a005c0028c38802f011c01a814d02123f8c0238035002e04842e98c528103006463780b3043a085c653826f006a041c040801718a6073c65c40b382123f8c02380351fde32da03fc04702123f8c01a8451043a00640598fef1b9d01c601a829f0a7601fc0388009002a14e4009804d067a31d2026c035008e00e400a81c30fc20024630804d000a31046218c3d187e093c94a810c80e300d405d8c75008e00e4660804d0942429c1c48ca7020e020465f804703861f8405e8539030e32ec03887d9219502f665c853919761eac2cc40bb806a011c098845121ae087415180bb051e04ec0a4817c817700d4059c73906e102063aa87410afe013203fc061184e0004075405f8012016202dc26101c501366598035009a0a7c02d8033017603ea02dc035053e016c03080811751016e01a83712ad20adc87f8497006a016c000805f002630f462190cb1881017eab4831700be0faa026c04d00c230d47888035053e3964000807982de35ea026c04d006601be00080611751013601a804d06e1019e033800102de4fea033c5f70069013601a805b053e174495b93bb07920c1403c87688033006401a4047872a00d2019c035053e31f405e8c9b00ce318407d804d039e01bc019870d21fe55a4ab0958d092e01740588047030e05ec03f83b10895011e01a80c30712011a03fc10d1f0e00d402d8f89024e3e02023c23103de10a4a40403380de019c07d81cf068e0d2c1a18035009a016c0988033036608dc14d80cb008e151415486750bfe0f94226807f02220302023c34706960ccc192403380de019c07d81cf068e00d4630805b01660e141c38389073e47f491882dd01920314068818703020a74023836902ca00ca068c10d018a113c0b386ed024a048410e8145029a05ac2c78f7306d20302064c0350026037a059c4972ad201bc15b803500b6318402680b303ea06e47b58f670f623db2059cc61020e3ff41a98f6880df019c63083c7000a0e740c680c3030e04346548034809b) (ReplayFast.packedGroup 6 0x150c03f8001001a00840128027092e329c65c8fd91965009e209841501061cfc24080ad059214a48c340218036150c03f802118ea1284659402198ea0b04066400d8a8610d487f8497001a3ceca0d8e04801b003486582c118e900360008f751efa004c0008c7505820034a908cbf000606e43418ba9202e065c2c180408037003c03f801d190d003e0098c8f000232e40078cb71976041c3a082090186150c00d811d026202246538021196603b43fb94708043150c65f931500ea3302007cc87072e0a7c0078021004601a40244023853e004c776805b1c7900860b3871b01860824000801308ce479c014842d0312083c12b80a500f631f4a90822104f6359a007c00f0042009c011402b871e4372013cc530002004c0138ee71da21454021402798a6000465c8175262a32ca011c00100263ba47bc8e9f0a863e0c0c793151eb5003e00980231dd23e146908027007a003c1b5402782a63a7a011c001002606e486780231dde547c7728d0d28d2004c68680011dce150c776868304ce00fc0c540239982186c629401980261852008d0a505960b5ca6c8023084a0d3493281c524ed0036160827a8003000401580130266323a002c013060e3bba000cc8700020034015821704320014009827705da0c141848349029d0006643853d190e00041a4830b0231000610e8c87001a00041b9802b0a8600440918c7d0032051407a4019803200ac0028013012a08dc0648543002a49dc9fe803b069a10e484885990b2a176c1d34019805600140098095046e03242a181232052516c0d2927727fa07fc01d8019212200b2008c00d0056150c002801300d600448148027007a516c0d281c5068a07fc93b8019005b164c02880fd0cfd009e00990290056536492f902b06564ff2008c00500d600041b98011000e1664129800b01160b42008c541000a01ac8fb91ff0b320d2c2ed8253008a0e9a006c00106e600ac002801300220034013834b068e09b414d81a50a82085c03590e4804f00ac0008373001a00f4016834925860f2c36482c906160c3c0418027092e047c0a0804f2aae019429a853d012e15041cd402d8056003401e80250022150c1a680c9005a08640178053009619fc0fe84b70a8201dc1e6402fa5ae47bc39f402d8056003401e802d0a7a00942a180050426020c01384ab0a8200bc02781fd040a165c8ff801528dd00be00291fb079a024c1f486a9082100b6012854304360d84ab682012ab2013c8f7867e804b0044992827d0e5a040c0af83cb07a900360158011000a536411c807d24be0ee41a6800d025e49dc035924680230b54815400d800a00ac03e8239000e53642a1925f077204bc005806b01160b6a000c0012ac232ca000cc751966004c015800500023bbc01285430a8200bc77690ff1dd202fc24b80c50d063b44a51800d1b6a432c0e18109056e1f4c7e180110436308412b8161281e182c1c184550c420e24039402598a600dc02a8003004900060158001009a015493294d9000e150c001802d04fa02cc85f846104fd00b602a8003005901360008c7d005f00ac87f80c5001a14cc25384b30a82150c002853d0246000c95683f706fe13743594001806e563402e800118de003602690fe800300ac01b90ff092e001408e8541017e150c0098089000200340b0844b035e330465f806d197500062a18005000200446218c41283630f2015c0050af6004c0158071005e0a7c7528e77057a018c751808f0b3a2f1c8bd90b904f6096412e82f703c21ab43878003228e06f2047c29f1d460af474f81c3178e45ec85c827b0d06432c3f0825904ba06c417b81970e7613643f98007083219a2031c02b005e0a7c03880c30b9a125c30280131cee00147528089057a2f1c8bd90b904f608bc14a81e1063a0bdc1138228805f00ac038802f0026018c73b8e3d1da2023c02d853b1dd9016e009805b07b1023e0098ee5029a03d411182211dd6359c12884a480d30ff47c580ab019d018e015800500b3321c02bc3fd198101267158e6721263992015c02b0026323c64d80051982016463a80571966001402c8013085a1284065804901f21b4406a83890d9a1b3c38087e302ee52ac0d04049800e000c06180a7009101660018057000a150c02c806318a6003c6208c351886082c10f4063800e030c0028013020614f40318069013a09cc141812f09fe13f425580a101c101a60818007028601240ea81a30f91018e003812901de012202cc005057a330202bc003000a015c629800f1886186c10f405781861e1c002801301861d142168057070a0e1c1cf82dd08c2103c24680cb014901363a38056805f0054017811d006201c40048059028e321a018c0e9005f002c63e402580261a4a002c02f00c631d4002802b004a01340958e2a804b0094031800500564c540178c7500723a5c00a803900d1001603180050a86027a002c025002a0024031808f0062001404c834b05fe026c01280150012018c0478031000a02641a582ff0df502660128063069e0264051863f1c55028e04c809a813f026c63e4099804a00540048063011e00c400282a3043a4a6c15b83270696004c29e8143035e06940a780d90826105c11e826b00263baa018d10f059619cc1e5830b022619442ca86190375001601280150012018c0479315005e09541a68219042e)) (q (ReplayFast.packedGroup 4 0x34023806f000a01e2006c00d006a524434b8c60801b00d4023803901fe0f0a004c00119690016000822b0065000603f80050002002401c805880130e54002cc8700031504004853d0002004c0078ee71dd2021c73b863b053e38f40068eed2522008c7f180710022095ca078455082a125ca9090ef00090046006800f002639dc14f8e3d010e18ec776802300e23ba40dc901700023b9c9488fe30d06086c10b82b7043a00140cb84970cb6104c7758417002a0204092858303dd003e004800f1d3e0a7c00e8e6100723e1415e817328c9003e643829f0002004c042400d8a760026006800b00220024007800119710026000800d002a004ca8f8ee71dd23b9477580191cee0a7c00492911c7a359c7f19398803300540098eeb0a863bb409b800b1c7a054400c4011801a004c0088ec71dca04247f1801b006239da00dc013053e002471e93f51acd0046000800d002a006c78b8f7b00223a7414f80e51cbd006e006800b001a00540088071003631f40108ea100723e22010c1091fc6034a00dc071002a017c5e3401180620032007c35918f90036653801b0a8601fc0068c53000232dc65d814b197232fc0db826719824c540158cb2801b003c64d8cbb194e003400d807f000232e46609315063232cc17c8c7d00060044148400d8036) (ReplayFast.packedGroup 2 0x10006007c6438005191e31f401c80568007001c0008cb5053e321c005853d194e000c65b841f0121001e0038c60800b02346538009002e001464d956b1982041c7fe81091f865244a0f8cb2800b001400080350262042c0b780610bc1001601a804700ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28139 : (runProg 6 (evenMask 217) (s28139,get4 s28139 0) p28139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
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
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h6 h9 h35 h50 h51 h57 h66 h70 h99 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u16 := (R (R (R (R Z6065 u6 6) u35 35) u70 70) u99 99)
  have u80 := (R (R (R (R Z6066 u6 6) u35 35) u70 70) u99 99)
  have u64 := (R (R (R (R Z6067 u6 6) u35 35) u70 70) u99 99)
  have u128 := (R (R (R (R Z6068 u6 6) u35 35) u70 70) u99 99)
  have good : Claims4 f s28139 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3886,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u96 Z1244 96),Z5270,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2084,Z6796,Z2084,Z2084⟩,⟨(R (R Z2997 u114 114) u121 121),Z7439,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R u66 Z503 66),Z4852,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨Z1402,Z5396,Z1402,Z1402⟩,⟨(R u112 Z2269 112),(R (R Z6959 u6 6) u70 70),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3211,Z7576,Z3211,Z3211⟩⟩,⟨⟨(R Z749 u16 16),Z4978,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u32 Z1535 32),Z5550,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2407 48),(R (R Z7098 u35 35) u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3522,Z7683,Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z5105,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5784,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2750,(R (R Z7260 u35 35) u99 99),Z2750,Z2750⟩,⟨Z3721,(R (R Z7791 u35 35) u99 99),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z158,Z4751,Z158,Z158⟩,⟨Z1315,Z5314,Z1315,Z1315⟩,⟨Z2146,(R (R Z6820 u35 35) u99 99),Z2146,Z2146⟩,⟨Z3052,Z7487,Z3052,Z3052⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4904,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1431 32),Z5424,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2315,(R (R Z6988 u6 6) u70 70),Z2315,Z2315⟩,⟨Z3318,(R (R Z7602 u35 35) u99 99),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5012,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1579 32),Z5591,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2457 48),(R (R Z7141 u35 35) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3572,Z7708,Z3572,Z3572⟩⟩,⟨⟨Z1134,Z5141,Z1134,Z1134⟩,⟨Z1962,(R (R Z6718 u6 6) u70 70),Z1962,Z1962⟩,⟨Z2791,(R (R Z7298 u35 35) u99 99),Z2791,Z2791⟩,⟨Z3774,Z7824,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z320,Z4789,Z320,Z320⟩,⟨Z1343,Z5339,Z1343,Z1343⟩,⟨Z2176,(R (R Z6854 u35 35) u99 99),Z2176,Z2176⟩,⟨(R Z3126 u57 57),Z7505,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z605,Z4936,Z605,Z605⟩,⟨Z1486,Z5466,Z1486,Z1486⟩,⟨Z2339,(R (R (R (R Z7008 u6 6) u35 35) u70 70) u99 99),Z2339,Z2339⟩,⟨Z3433,Z7628,Z3433,Z3433⟩⟩,⟨⟨(R u115 Z980 115),Z5041,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R u96 Z1643 96),Z5627,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u115 (R u113 Z2614 113) 115),Z7181,(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,⟨Z3639,Z7742,Z3639,Z3639⟩⟩,⟨⟨Z1177,Z5182,Z1177,Z1177⟩,⟨Z2007,Z6737,Z2007,Z2007⟩,⟨(R u115 Z2831 115),Z7352,(R u115 Z2831 115),(R u115 Z2831 115)⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u80 80),Z4813,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1375,Z5373,Z1375,Z1375⟩,⟨Z2219,(R (R (R (R Z6908 u6 6) u35 35) u70 70) u99 99),Z2219,Z2219⟩,⟨Z3168,(R (R Z7535 u35 35) u99 99),Z3168,Z3168⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4954,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1510,Z5512,Z1510,Z1510⟩,⟨(R u48 Z2363 48),Z7053,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3467,(R (R Z7652 u35 35) u99 99),Z3467,Z3467⟩⟩,⟨⟨Z1021,Z5075,Z1021,Z1021⟩,⟨(R Z1840 u35 35),Z5704,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨Z2671,Z7224,Z2671,Z2671⟩,⟨Z3684,(R (R Z7775 u35 35) u99 99),Z3684,Z3684⟩⟩,⟨⟨(R u32 Z1203 32),Z5225,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2045 48),Z6761,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2890 u128 128),Z7377,(R Z2890 u128 128),(R Z2890 u128 128)⟩,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4736,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1254,Z5277,Z1254,Z1254⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6804,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3018,Z7446,Z3018,Z3018⟩⟩,⟨⟨Z512,Z4862,Z512,Z512⟩,⟨Z1408,Z5401,Z1408,Z1408⟩,⟨(R u112 Z2279 112),(R (R Z6964 u6 6) u70 70),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3235 u64 64),Z7582,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z764,Z4983,Z764,Z764⟩,⟨(R u96 Z1549 96),Z5564,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2411 48),Z7105,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3531,Z7689,Z3531,Z3531⟩⟩,⟨⟨Z1096,Z5111,Z1096,Z1096⟩,⟨Z1924,Z5833,Z1924,Z1924⟩,⟨(R Z2759 u50 50),(R (R Z7264 u35 35) u99 99),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3758,(R (R Z7795 u35 35) u99 99),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u66 Z178 66),Z4760,(R u66 Z178 66),(R u66 Z178 66)⟩,⟨Z1322,Z5320,Z1322,Z1322⟩,⟨Z2156,Z6832,Z2156,Z2156⟩,⟨Z3092,Z7491,Z3092,Z3092⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4911,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1446 96),Z5435,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2327,(R (R Z6994 u6 6) u70 70),Z2327,Z2327⟩,⟨Z3337,Z7608,Z3337,Z3337⟩⟩,⟨⟨(R u66 Z921 66),Z5017,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨(R u96 Z1599 96),Z5600,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2472 112),Z7148,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3589,Z7726,Z3589,Z3589⟩⟩,⟨⟨(R Z1145 u70 70),Z5153,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R Z1973 u70 70),(R (R (R (R Z6722 u6 6) u35 35) u70 70) u99 99),(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2802,(R (R Z7311 u35 35) u99 99),Z2802,Z2802⟩,⟨Z3810,Z7837,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z346,Z4793,Z346,Z346⟩,⟨Z1353,Z5344,Z1353,Z1353⟩,⟨Z2182,Z6870,Z2182,Z2182⟩,⟨Z3135,Z7514,Z3135,Z3135⟩⟩,⟨⟨(R Z614 u80 80),Z4940,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1498,Z5474,Z1498,Z1498⟩,⟨Z2343,(R (R Z7030 u6 6) u70 70),Z2343,Z2343⟩,⟨Z3439,Z7635,Z3439,Z3439⟩⟩,⟨⟨Z991,Z5049,Z991,Z991⟩,⟨(R u96 Z1649 96),Z5637,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2646,Z7205,Z2646,Z2646⟩,⟨Z3658,Z7747,Z3658,Z3658⟩⟩,⟨⟨Z1185,Z5194,Z1185,Z1185⟩,⟨Z2019,Z6742,Z2019,Z2019⟩,⟨Z2840,Z7359,Z2840,Z2840⟩,Z3848⟩⟩,⟨⟨⟨Z471,Z4822,Z471,Z471⟩,⟨Z1382,Z5378,Z1382,Z1382⟩,⟨(R Z2236 u99 99),(R (R Z6919 u6 6) u70 70),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z3184 u64 64),Z7545,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z678,Z4958,Z678,Z678⟩,⟨Z1514,Z5520,Z1514,Z1514⟩,⟨(R u112 Z2377 112),Z7058,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3493,(R (R Z7656 u35 35) u99 99),Z3493,Z3493⟩⟩,⟨⟨Z1037,Z5080,Z1037,Z1037⟩,⟨Z1864,Z5760,Z1864,Z1864⟩,⟨(R u49 Z2686 49),Z7231,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3699,(R (R Z7779 u35 35) u99 99),Z3699,Z3699⟩⟩,⟨⟨(R u32 Z1212 32),Z5235,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2058 112),Z6767,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2962,Z7394,Z2962,Z2962⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z4741,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5292,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6810,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R u115 Z3030 115),(R (R Z7454 u35 35) u99 99),(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z522,Z4876,Z522,Z522⟩,⟨Z1412,Z5407,Z1412,Z1412⟩,⟨(R u112 Z2286 112),(R (R Z6974 u6 6) u70 70),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3250,Z7590,Z3250,Z3250⟩⟩,⟨⟨Z770,Z4992,Z770,Z770⟩,⟨(R u96 Z1559 96),Z5570,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2431 112),Z7114,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3553,(R (R Z7697 u35 35) u99 99),Z3553,Z3553⟩⟩,⟨⟨Z1117,Z5119,Z1117,Z1117⟩,⟨Z1932,Z5843,Z1932,Z1932⟩,⟨Z2780,Z7274,Z2780,Z2780⟩,⟨Z3762,Z7802,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z185,Z4767,Z185,Z185⟩,⟨Z1333,Z5328,Z1333,Z1333⟩,⟨Z2164,Z6842,Z2164,Z2164⟩,⟨(R Z3099 u128 128),Z7496,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z590 u16 16),Z4919,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u96 Z1456 96),Z5445,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2331,(R (R Z6998 u6 6) u70 70),Z2331,Z2331⟩,⟨Z3393,Z7612,Z3393,Z3393⟩⟩,⟨⟨Z936,Z5021,Z936,Z936⟩,⟨(R u96 Z1603 96),Z5610,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2478 112),Z7155,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3615,(R (R Z7734 u35 35) u99 99),Z3615,Z3615⟩⟩,⟨⟨Z1152,Z5168,Z1152,Z1152⟩,⟨Z1977,(R (R Z6726 u6 6) u70 70),Z1977,Z1977⟩,⟨(R Z2810 u51 51),Z7328,(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3822⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4799,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1357,Z5353,Z1357,Z1357⟩,⟨Z2187,(R (R Z6891 u6 6) u70 70),Z2187,Z2187⟩,⟨(R (R Z3153 u117 117) u121 121),Z7525,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z628,Z4944,Z628,Z628⟩,⟨Z1502,Z5481,Z1502,Z1502⟩,⟨Z2347,Z7040,Z2347,Z2347⟩,⟨Z3449,(R (R Z7643 u35 35) u99 99),Z3449,Z3449⟩⟩,⟨⟨Z1005,Z5061,Z1005,Z1005⟩,⟨Z1723,Z5679,Z1723,Z1723⟩,⟨(R (R Z2650 u50 50) u51 51),Z7211,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3665,Z7762,Z3665,Z3665⟩⟩,⟨⟨Z1189,Z5200,Z1189,Z1189⟩,⟨(R Z2028 u99 99),Z6751,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨(R Z2866 u64 64),(R (R Z7365 u35 35) u99 99),(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z4829,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1390,Z5383,Z1390,Z1390⟩,⟨(R Z2241 u99 99),(R (R Z6934 u6 6) u70 70),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3192,Z7561,Z3192,Z3192⟩⟩,⟨⟨Z707,Z4966,Z707,Z707⟩,⟨(R u32 Z1520 32),Z5528,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2387 112),Z7064,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3500,Z7662,Z3500,Z3500⟩⟩,⟨⟨Z1044,Z5087,Z1044,Z1044⟩,⟨(R Z1869 u99 99),Z5767,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u49 Z2693 49),Z7242,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3706,(R (R Z7783 u35 35) u99 99),Z3706,Z3706⟩⟩,⟨⟨(R u32 Z1221 32),Z5248,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),Z6773,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7414 u35 35) u99 99),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4745,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5302,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2140,Z6814,Z2140,Z2140⟩,⟨(R u115 Z3043 115),(R (R Z7458 u35 35) u99 99),(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨(R u3 Z532 3),Z4887,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u32 Z1419 32),Z5418,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2306,(R (R Z6982 u6 6) u70 70),Z2306,Z2306⟩,⟨(R Z3258 u128 128),(R (R Z7598 u35 35) u99 99),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z774 u80 80),Z4996,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u32 Z1574 32),Z5582,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2435 112),(R (R Z7137 u35 35) u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3560,(R (R Z7701 u35 35) u99 99),Z3560,Z3560⟩⟩,⟨⟨Z1125,Z5132,Z1125,Z1125⟩,⟨Z1953,Z5865,Z1953,Z1953⟩,⟨(R (R Z2785 u114 114) u117 117),Z7287,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3767,Z7814,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z309,Z4784,Z309,Z309⟩,⟨Z1338,Z5333,Z1338,Z1338⟩,⟨Z2168,(R (R Z6850 u35 35) u99 99),Z2168,Z2168⟩,⟨(R Z3104 u128 128),Z7501,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z595,Z4927,Z595,Z595⟩,⟨Z1481,Z5456,Z1481,Z1481⟩,⟨Z2335,(R (R (R (R Z7004 u6 6) u35 35) u70 70) u99 99),Z2335,Z2335⟩,⟨Z3399,Z7620,Z3399,Z3399⟩⟩,⟨⟨(R u3 Z953 3),Z5030,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u96 Z1607 96),Z5618,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u115 (R u113 Z2602 113) 115),Z7174,(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,⟨Z3619,(R (R Z7738 u35 35) u99 99),Z3619,Z3619⟩⟩,⟨⟨Z1167,Z5174,Z1167,Z1167⟩,⟨(R Z1998 u35 35),Z6732,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R u115 Z2820 115),Z7336,(R u115 Z2820 115),(R u115 Z2820 115)⟩,Z3826⟩⟩,⟨⟨⟨(R Z378 u16 16),Z4804,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1364,Z5359,Z1364,Z1364⟩,⟨Z2201,(R (R Z6903 u6 6) u70 70),Z2201,Z2201⟩,⟨Z3158,(R (R Z7531 u35 35) u99 99),Z3158,Z3158⟩⟩,⟨⟨Z648,Z4950,Z648,Z648⟩,⟨Z1506,Z5493,Z1506,Z1506⟩,⟨(R u48 Z2351 48),Z7047,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3456,Z7648,Z3456,Z3456⟩⟩,⟨⟨Z1016,Z5069,Z1016,Z1016⟩,⟨(R u66 Z1756 66),Z5689,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u115 Z2660 115),Z7219,(R u115 Z2660 115),(R u115 Z2660 115)⟩,⟨Z3672,(R (R Z7771 u35 35) u99 99),Z3672,Z3672⟩⟩,⟨⟨Z1196,Z5206,Z1196,Z1196⟩,⟨(R u48 Z2035 48),Z6756,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2879,(R (R Z7369 u35 35) u99 99),Z2879,Z2879⟩,Z3861⟩⟩,⟨⟨⟨(R u66 Z499 66),Z4839,(R u66 Z499 66),(R u66 Z499 66)⟩,⟨Z1398,Z5390,Z1398,Z1398⟩,⟨(R u48 Z2249 48),(R (R Z6947 u6 6) u70 70),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3206 u128 128),Z7570,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z724,Z4971,Z724,Z724⟩,⟨(R u32 Z1531 32),Z5543,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2401,(R (R Z7086 u35 35) u99 99),Z2401,Z2401⟩,⟨Z3515,Z7677,Z3515,Z3515⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5095,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5773,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u49 Z2700 49),Z7251,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3712,(R (R Z7787 u35 35) u99 99),Z3712,Z3712⟩⟩,⟨⟨(R u96 Z1236 96),Z5254,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),(R (R Z6784 u35 35) u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2991,Z7429,Z2991,Z2991⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4733,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u96 Z1245 96),Z5271,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6797 u35 35) u99 99),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2998 u114 114),Z7440,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z504,Z4859,Z504,Z504⟩,⟨Z1403,Z5397,Z1403,Z1403⟩,⟨(R u112 Z2273 112),(R (R Z6960 u6 6) u70 70),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3222,Z7577,Z3222,Z3222⟩⟩,⟨⟨Z761,Z4979,Z761,Z761⟩,⟨(R u96 Z1546 96),Z5552,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2408 48),Z7099,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3524,Z7684,Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z5107,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5785,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2754,(R (R Z7261 u35 35) u99 99),Z2754,Z2754⟩,⟨Z3735,(R (R Z7792 u35 35) u99 99),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z159,Z4754,Z159,Z159⟩,⟨Z1316,Z5315,Z1316,Z1316⟩,⟨Z2151,Z6823,Z2151,Z2151⟩,⟨Z3054,Z7488,Z3054,Z3054⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4905,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1440 96),Z5430,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2318,(R (R Z6989 u6 6) u70 70),Z2318,Z2318⟩,⟨Z3322,(R (R Z7603 u35 35) u99 99),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5013,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1580 32),Z5592,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2461 48),(R (R Z7142 u35 35) u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3575,Z7711,Z3575,Z3575⟩⟩,⟨⟨Z1139,Z5149,Z1139,Z1139⟩,⟨Z1967,(R (R Z6719 u6 6) u70 70),Z1967,Z1967⟩,⟨Z2795,Z7300,Z2795,Z2795⟩,⟨Z3793,Z7827,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z334,Z4790,Z334,Z334⟩,⟨Z1348,Z5340,Z1348,Z1348⟩,⟨Z2178,(R (R Z6855 u35 35) u99 99),Z2178,Z2178⟩,⟨(R Z3127 u57 57),Z7509,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z607,Z4937,Z607,Z607⟩,⟨Z1489,Z5467,Z1489,Z1489⟩,⟨Z2340,(R (R Z7011 u6 6) u70 70),Z2340,Z2340⟩,⟨Z3434,Z7629,Z3434,Z3434⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5043,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1644 96),Z5632,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u115 (R u113 Z2616 113) 115),Z7185,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,⟨Z3641,Z7743,Z3641,Z3641⟩⟩,⟨⟨Z1178,Z5188,Z1178,Z1178⟩,⟨Z2013,Z6738,Z2013,Z2013⟩,⟨(R u115 Z2832 115),(R (R Z7353 u35 35) u99 99),(R u115 Z2832 115),(R u115 Z2832 115)⟩,Z3832⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u80 80),Z4816,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1376,Z5374,Z1376,Z1376⟩,⟨Z2227,(R (R Z6911 u6 6) u70 70),Z2227,Z2227⟩,⟨(R Z3179 u64 64),(R (R Z7536 u35 35) u99 99),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z668 u69 69),Z4955,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1511,Z5513,Z1511,Z1511⟩,⟨(R u48 Z2364 48),Z7054,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3488,(R (R Z7653 u35 35) u99 99),Z3488,Z3488⟩⟩,⟨⟨Z1023,Z5076,Z1023,Z1023⟩,⟨(R Z1843 u35 35),Z5707,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2672,Z7226,Z2672,Z2672⟩,⟨Z3686,(R (R Z7776 u35 35) u99 99),Z3686,Z3686⟩⟩,⟨⟨(R u32 Z1206 32),Z5228,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2047 48),Z6764,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2891 u128 128),Z7379,(R Z2891 u128 128),(R Z2891 u128 128)⟩,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4737,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5285,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2110,Z6807,Z2110,Z2110⟩,⟨(R (R Z3021 u51 51) u57 57),Z7449,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u3 Z517 3),Z4864,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨Z1409,Z5402,Z1409,Z1409⟩,⟨(R u112 Z2280 112),(R (R Z6965 u6 6) u70 70),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3236 u64 64),Z7584,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z765,Z4984,Z765,Z765⟩,⟨(R u96 Z1556 96),Z5566,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2428 112),Z7106,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3533,Z7693,Z3533,Z3533⟩⟩,⟨⟨Z1100,Z5113,Z1100,Z1100⟩,⟨Z1925,Z5839,Z1925,Z1925⟩,⟨Z2774,Z7265,Z2774,Z2774⟩,⟨Z3759,(R (R Z7796 u35 35) u99 99),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),Z4761,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨Z1324,Z5321,Z1324,Z1324⟩,⟨Z2159,Z6833,Z2159,Z2159⟩,⟨Z3093,(R (R Z7492 u35 35) u99 99),Z3093,Z3093⟩⟩,⟨⟨Z565,Z4914,Z565,Z565⟩,⟨(R u96 Z1450 96),Z5436,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2328,(R (R Z6995 u6 6) u70 70),Z2328,Z2328⟩,⟨Z3339,Z7609,Z3339,Z3339⟩⟩,⟨⟨(R u66 Z923 66),Z5018,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R u96 Z1600 96),Z5601,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2473 112),Z7149,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3595,Z7729,Z3595,Z3595⟩⟩,⟨⟨(R Z1146 u70 70),Z5155,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z1974 u70 70),(R (R Z6723 u6 6) u70 70),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2807,Z7314,Z2807,Z2807⟩,⟨Z3813,Z7845,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4795,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1354,Z5345,Z1354,Z1354⟩,⟨Z2183,Z6878,Z2183,Z2183⟩,⟨Z3141,Z7516,Z3141,Z3141⟩⟩,⟨⟨(R Z617 u80 80),Z4941,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1499,Z5476,Z1499,Z1499⟩,⟨Z2344,(R (R Z7031 u6 6) u70 70),Z2344,Z2344⟩,⟨Z3445,Z7638,Z3445,Z3445⟩⟩,⟨⟨Z992,Z5052,Z992,Z992⟩,⟨(R u96 Z1652 96),Z5665,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2647,(R (R Z7206 u35 35) u99 99),Z2647,Z2647⟩,⟨Z3660,Z7753,Z3660,Z3660⟩⟩,⟨⟨Z1186,Z5196,Z1186,Z1186⟩,⟨Z2023,Z6744,Z2023,Z2023⟩,⟨Z2841,(R (R Z7362 u35 35) u99 99),Z2841,Z2841⟩,Z3849⟩⟩,⟨⟨⟨Z472,Z4824,Z472,Z472⟩,⟨Z1385,Z5380,Z1385,Z1385⟩,⟨(R Z2237 u99 99),(R (R Z6920 u6 6) u70 70),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3189,Z7548,Z3189,Z3189⟩⟩,⟨⟨(R Z694 u16 16),Z4959,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1515,Z5522,Z1515,Z1515⟩,⟨(R u112 Z2378 112),(R (R Z7059 u35 35) u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3495,(R (R Z7657 u35 35) u99 99),Z3495,Z3495⟩⟩,⟨⟨Z1040,Z5081,Z1040,Z1040⟩,⟨(R Z1865 u99 99),Z5761,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u49 Z2687 49),Z7235,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3701,(R (R Z7780 u35 35) u99 99),Z3701,Z3701⟩⟩,⟨⟨(R u32 Z1215 32),Z5238,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2061 112),Z6768,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2965,Z7396,Z2965,Z2965⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4742,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1281,Z5294,Z1281,Z1281⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6811,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R u115 Z3033 115),(R (R Z7455 u35 35) u99 99),(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨(R u3 Z529 3),Z4881,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨Z1413,Z5413,Z1413,Z1413⟩,⟨(R u112 Z2287 112),(R (R Z6976 u6 6) u70 70),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3251,Z7593,Z3251,Z3251⟩⟩,⟨⟨(R Z771 u80 80),Z4993,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u96 Z1560 96),Z5571,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2432 112),Z7117,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3555,(R (R Z7698 u35 35) u99 99),Z3555,Z3555⟩⟩,⟨⟨(R Z1119 u6 6),Z5120,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R Z1948 u6 6),Z5848,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R (R Z2781 u114 114) u117 117),Z7279,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3763,Z7808,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4774,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1335,Z5330,Z1335,Z1335⟩,⟨Z2165,Z6844,Z2165,Z2165⟩,⟨(R Z3100 u128 128),Z7497,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z591 u16 16),Z4921,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u96 Z1457 96),Z5447,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2332,(R (R (R (R Z7001 u6 6) u35 35) u70 70) u99 99),Z2332,Z2332⟩,⟨Z3394,Z7614,Z3394,Z3394⟩⟩,⟨⟨Z941,Z5023,Z941,Z941⟩,⟨(R u96 Z1604 96),Z5611,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2481 112),Z7159,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3616,(R (R Z7735 u35 35) u99 99),Z3616,Z3616⟩⟩,⟨⟨Z1160,Z5170,Z1160,Z1160⟩,⟨Z1980,(R (R Z6728 u6 6) u70 70),Z1980,Z1980⟩,⟨(R Z2813 u51 51),Z7329,(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4800,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1358,Z5354,Z1358,Z1358⟩,⟨Z2188,(R (R (R (R Z6892 u6 6) u35 35) u70 70) u99 99),Z2188,Z2188⟩,⟨(R Z3155 u117 117),Z7527,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4945,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1503,Z5483,Z1503,Z1503⟩,⟨Z2348,(R (R Z7044 u35 35) u99 99),Z2348,Z2348⟩,⟨Z3452,Z7644,Z3452,Z3452⟩⟩,⟨⟨Z1010,Z5065,Z1010,Z1010⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5683,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7212,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3666,Z7768,Z3666,Z3666⟩⟩,⟨⟨Z1190,Z5201,Z1190,Z1190⟩,⟨(R Z2029 u99 99),Z6752,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2869,(R (R Z7366 u35 35) u99 99),Z2869,Z2869⟩,Z3855⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z4831,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1394,Z5384,Z1394,Z1394⟩,⟨Z2242,(R (R Z6935 u6 6) u70 70),Z2242,Z2242⟩,⟨Z3193,Z7567,Z3193,Z3193⟩⟩,⟨⟨(R Z720 u80 80),Z4967,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u32 Z1521 32),Z5530,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2388 112),(R (R Z7073 u35 35) u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3501,Z7663,Z3501,Z3501⟩⟩,⟨⟨Z1051,Z5089,Z1051,Z1051⟩,⟨Z1871,Z5768,Z1871,Z1871⟩,⟨(R u49 Z2694 49),Z7246,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3707,(R (R Z7784 u35 35) u99 99),Z3707,Z3707⟩⟩,⟨⟨(R u96 Z1229 96),Z5250,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),Z6774,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2984,Z7419,Z2984,Z2984⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R u3 Z113 3) u35 35),Z4747,(R (R u3 Z113 3) u35 35),(R (R u3 Z113 3) u35 35)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5308,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2143,Z6815,Z2143,Z2143⟩,⟨Z3044,(R (R Z7459 u35 35) u99 99),Z3044,Z3044⟩⟩,⟨⟨Z544,Z4888,Z544,Z544⟩,⟨(R u32 Z1424 32),Z5421,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2312,(R (R (R (R Z6983 u6 6) u35 35) u70 70) u99 99),Z2312,Z2312⟩,⟨(R Z3260 u128 128),(R (R Z7599 u35 35) u99 99),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z775 u80 80),Z4998,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u32 Z1576 32),Z5583,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2436 112),(R (R Z7138 u35 35) u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3561,(R (R Z7702 u35 35) u99 99),Z3561,Z3561⟩⟩,⟨⟨Z1126,Z5134,Z1126,Z1126⟩,⟨Z1955,Z5871,Z1955,Z1955⟩,⟨(R Z2786 u114 114),Z7289,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3769,Z7817,Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z310,Z4785,Z310,Z310⟩,⟨Z1340,Z5334,Z1340,Z1340⟩,⟨Z2169,(R (R Z6851 u35 35) u99 99),Z2169,Z2169⟩,⟨Z3105,Z7502,Z3105,Z3105⟩⟩,⟨⟨Z599,Z4929,Z599,Z599⟩,⟨Z1483,Z5457,Z1483,Z1483⟩,⟨Z2336,(R (R (R (R Z7005 u6 6) u35 35) u70 70) u99 99),Z2336,Z2336⟩,⟨Z3417,Z7623,Z3417,Z3417⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5032,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1608 96),Z5620,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u115 (R u113 Z2603 113) 115),Z7175,(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,⟨Z3620,(R (R Z7739 u35 35) u99 99),Z3620,Z3620⟩⟩,⟨⟨Z1169,Z5177,Z1169,Z1169⟩,⟨Z2001,Z6733,Z2001,Z2001⟩,⟨Z2821,Z7339,Z2821,Z2821⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z379 u6 6) u16 16),Z4806,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1371,Z5361,Z1371,Z1371⟩,⟨Z2205,(R (R Z6905 u6 6) u70 70),Z2205,Z2205⟩,⟨Z3163,(R (R Z7532 u35 35) u99 99),Z3163,Z3163⟩⟩,⟨⟨Z654,Z4951,Z654,Z654⟩,⟨Z1507,Z5497,Z1507,Z1507⟩,⟨(R u48 Z2359 48),Z7049,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3460,Z7649,Z3460,Z3460⟩⟩,⟨⟨Z1017,Z5071,Z1017,Z1017⟩,⟨(R (R Z1759 u97 97) u114 114),Z5691,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u115 Z2661 115),Z7220,(R u115 Z2661 115),(R u115 Z2661 115)⟩,⟨Z3675,(R (R Z7772 u35 35) u99 99),Z3675,Z3675⟩⟩,⟨⟨Z1198,Z5212,Z1198,Z1198⟩,⟨(R u48 Z2038 48),Z6757,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2882,Z7370,Z2882,Z2882⟩,Z3866⟩⟩,⟨⟨⟨(R u66 Z500 66),Z4842,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨Z1399,Z5391,Z1399,Z1399⟩,⟨(R u48 Z2253 48),(R (R Z6948 u6 6) u70 70),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3207 u128 128),Z7571,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z735,Z4972,Z735,Z735⟩,⟨(R u32 Z1532 32),Z5544,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2402 48),Z7091,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3517,Z7678,Z3517,Z3517⟩⟩,⟨⟨Z1070,Z5096,Z1070,Z1070⟩,⟨(R (R Z1896 u5 5) u33 33),Z5775,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2734,(R (R Z7257 u35 35) u99 99),Z2734,Z2734⟩,⟨Z3713,(R (R Z7788 u35 35) u99 99),Z3713,Z3713⟩⟩,⟨⟨(R u96 Z1238 96),Z5256,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),Z6787,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2993 u114 114) u121 121),Z7432,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4734,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u96 Z1247 96),Z5273,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6799,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2999,(R (R Z7444 u35 35) u99 99),Z2999,Z2999⟩⟩,⟨⟨(R u66 Z505 66),Z4860,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨Z1405,Z5398,Z1405,Z1405⟩,⟨(R u112 Z2274 112),(R (R Z6961 u6 6) u70 70),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3226,(R (R Z7579 u35 35) u99 99),Z3226,Z3226⟩⟩,⟨⟨Z762,Z4981,Z762,Z762⟩,⟨(R u96 Z1547 96),Z5558,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2409 48),Z7100,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3525,Z7686,Z3525,Z3525⟩⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z5108,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5817,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R Z2755 u50 50),(R (R Z7262 u35 35) u99 99),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3738,(R (R Z7793 u35 35) u99 99),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z160,Z4755,Z160,Z160⟩,⟨Z1317,Z5317,Z1317,Z1317⟩,⟨Z2153,Z6829,Z2153,Z2153⟩,⟨Z3080,Z7489,Z3080,Z3080⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4906,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1444 96),Z5433,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2319,(R (R Z6991 u6 6) u70 70),Z2319,Z2319⟩,⟨Z3328,(R (R Z7604 u35 35) u99 99),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5014,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1581 32),Z5598,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2465 48),(R (R Z7143 u35 35) u99 99),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3578,Z7717,Z3578,Z3578⟩⟩,⟨⟨(R Z1142 u70 70),Z5150,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1971,(R (R Z6720 u6 6) u70 70),Z1971,Z1971⟩,⟨Z2796,Z7303,Z2796,Z2796⟩,⟨Z3794,Z7829,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z335,Z4791,Z335,Z335⟩,⟨Z1349,Z5342,Z1349,Z1349⟩,⟨Z2179,Z6863,Z2179,Z2179⟩,⟨(R Z3130 u57 57),Z7511,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z611,Z4938,Z611,Z611⟩,⟨Z1490,Z5472,Z1490,Z1490⟩,⟨Z2341,(R (R Z7016 u6 6) u70 70),Z2341,Z2341⟩,⟨Z3436,Z7633,Z3436,Z3436⟩⟩,⟨⟨Z989,Z5045,Z989,Z989⟩,⟨(R u96 Z1645 96),Z5633,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u115 (R Z2626 u99 99) 115),(R (R Z7193 u35 35) u99 99),(R u115 (R Z2626 u99 99) 115),(R u115 (R Z2626 u99 99) 115)⟩,⟨Z3654,Z7744,Z3654,Z3654⟩⟩,⟨⟨Z1180,Z5189,Z1180,Z1180⟩,⟨Z2017,(R (R Z6739 u35 35) u99 99),Z2017,Z2017⟩,⟨Z2833,Z7354,Z2833,Z2833⟩,Z3842⟩⟩,⟨⟨⟨(R (R Z405 u70 70) u80 80),Z4817,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1378,Z5375,Z1378,Z1378⟩,⟨Z2228,(R (R Z6912 u6 6) u70 70),Z2228,Z2228⟩,⟨(R Z3181 u64 64),(R (R Z7537 u35 35) u99 99),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4956,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1512,Z5514,Z1512,Z1512⟩,⟨(R u112 Z2375 112),Z7056,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3489,(R (R Z7654 u35 35) u99 99),Z3489,Z3489⟩⟩,⟨⟨Z1035,Z5078,Z1035,Z1035⟩,⟨Z1856,Z5737,Z1856,Z1856⟩,⟨(R Z2680 u114 114),Z7228,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3688,(R (R Z7777 u35 35) u99 99),Z3688,Z3688⟩⟩,⟨⟨(R u32 Z1209 32),Z5233,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2048 48),Z6765,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2892 u128 128),Z7380,(R Z2892 u128 128),(R Z2892 u128 128)⟩,Z3872⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u70 70),Z4738,(R (R u66 Z87 66) u70 70),(R (R u66 Z87 66) u70 70)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5286,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2130 u97 97) u121 121),Z6808,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7452,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z518,Z4866,Z518,Z518⟩,⟨Z1410,Z5404,Z1410,Z1410⟩,⟨(R u112 Z2281 112),(R (R Z6967 u6 6) u70 70),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3248,(R (R Z7588 u35 35) u99 99),Z3248,Z3248⟩⟩,⟨⟨Z767,Z4985,Z767,Z767⟩,⟨(R u96 Z1557 96),Z5567,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2429 112),(R (R Z7109 u35 35) u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3536,Z7695,Z3536,Z3536⟩⟩,⟨⟨Z1102,Z5117,Z1102,Z1102⟩,⟨Z1927,Z5841,Z1927,Z1927⟩,⟨Z2775,Z7272,Z2775,Z2775⟩,⟨Z3760,Z7798,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z4764,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨Z1325,Z5326,Z1325,Z1325⟩,⟨Z2161,Z6836,Z2161,Z2161⟩,⟨Z3094,Z7493,Z3094,Z3094⟩⟩,⟨⟨Z567,Z4915,Z567,Z567⟩,⟨(R u96 Z1451 96),Z5442,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2329,(R (R Z6996 u6 6) u70 70),Z2329,Z2329⟩,⟨Z3340,Z7610,Z3340,Z3340⟩⟩,⟨⟨(R u66 Z926 66),Z5019,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R u96 Z1601 96),Z5608,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2474 112),Z7150,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3613,Z7732,Z3613,Z3613⟩⟩,⟨⟨(R Z1147 u70 70),Z5165,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z1975 u70 70),(R (R Z6724 u6 6) u70 70),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R Z2808 u51 51),Z7322,(R Z2808 u51 51),(R Z2808 u51 51)⟩,⟨Z3820,Z7850,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4797,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1355,Z5346,Z1355,Z1355⟩,⟨Z2184,(R (R Z6888 u6 6) u70 70),Z2184,Z2184⟩,⟨Z3147,(R (R Z7522 u35 35) u99 99),Z3147,Z3147⟩⟩,⟨⟨Z618,Z4942,Z618,Z618⟩,⟨Z1500,Z5477,Z1500,Z1500⟩,⟨Z2345,(R (R Z7033 u6 6) u70 70),Z2345,Z2345⟩,⟨Z3446,Z7639,Z3446,Z3446⟩⟩,⟨⟨Z993,Z5056,Z993,Z993⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5670,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2648,Z7208,Z2648,Z2648⟩,⟨Z3661,Z7759,Z3661,Z3661⟩⟩,⟨⟨Z1187,Z5198,Z1187,Z1187⟩,⟨(R Z2024 u99 99),Z6748,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R Z2864 u64 64),(R (R Z7363 u35 35) u99 99),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z3850⟩⟩,⟨⟨⟨Z475,Z4826,Z475,Z475⟩,⟨Z1388,Z5381,Z1388,Z1388⟩,⟨(R Z2239 u99 99),(R (R Z6922 u6 6) u70 70),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3190,Z7549,Z3190,Z3190⟩⟩,⟨⟨(R (R Z697 u6 6) u16 16),Z4960,(R (R Z697 u6 6) u16 16),(R (R Z697 u6 6) u16 16)⟩,⟨Z1516,Z5523,Z1516,Z1516⟩,⟨(R u112 Z2385 112),Z7061,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3496,(R (R Z7658 u35 35) u99 99),Z3496,Z3496⟩⟩,⟨⟨Z1041,Z5082,Z1041,Z1041⟩,⟨(R Z1867 u99 99),Z5764,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u49 Z2688 49),(R (R Z7239 u35 35) u99 99),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3703,(R (R Z7781 u35 35) u99 99),Z3703,Z3703⟩⟩,⟨⟨(R u32 Z1218 32),Z5240,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),(R (R Z6770 u35 35) u99 99),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7402 u35 35) u99 99),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4743,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5296,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6812,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u115 Z3034 115),(R (R Z7456 u35 35) u99 99),(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨(R u3 Z530 3),Z4883,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u32 Z1414 32),Z5414,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2292,(R (R Z6978 u6 6) u70 70),Z2292,Z2292⟩,⟨Z3252,Z7594,Z3252,Z3252⟩⟩,⟨⟨(R Z772 u80 80),Z4994,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u96 Z1561 96),Z5575,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2433 112),(R (R Z7119 u35 35) u99 99),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3557,(R (R Z7699 u35 35) u99 99),Z3557,Z3557⟩⟩,⟨⟨(R Z1121 u6 6),Z5126,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R Z1950 u6 6),Z5858,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R (R Z2782 u114 114) u117 117),Z7280,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3764,Z7811,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z300,Z4777,Z300,Z300⟩,⟨Z1336,Z5331,Z1336,Z1336⟩,⟨Z2166,(R (R Z6848 u35 35) u99 99),Z2166,Z2166⟩,⟨(R Z3101 u128 128),Z7498,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z593,Z4923,Z593,Z593⟩,⟨(R u96 Z1458 96),Z5448,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2333,(R (R (R (R Z7002 u6 6) u35 35) u70 70) u99 99),Z2333,Z2333⟩,⟨Z3395,Z7615,Z3395,Z3395⟩⟩,⟨⟨(R u3 Z942 3),Z5028,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u96 Z1605 96),Z5616,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R u112 (R Z2487 u80 80) 112) u128 128),Z7169,(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R u112 (R Z2487 u80 80) 112) u128 128)⟩,⟨Z3617,(R (R Z7736 u35 35) u99 99),Z3617,Z3617⟩⟩,⟨⟨Z1161,Z5172,Z1161,Z1161⟩,⟨Z1991,(R (R Z6729 u6 6) u70 70),Z1991,Z1991⟩,⟨(R u115 Z2818 115),(R (R Z7334 u35 35) u99 99),(R u115 Z2818 115),(R u115 Z2818 115)⟩,Z3824⟩⟩,⟨⟨⟨Z360,Z4801,Z360,Z360⟩,⟨Z1359,Z5356,Z1359,Z1359⟩,⟨Z2189,(R (R Z6895 u6 6) u70 70),Z2189,Z2189⟩,⟨(R (R Z3156 u117 117) u121 121),Z7528,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4946,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1504,Z5488,Z1504,Z1504⟩,⟨(R u48 Z2349 48),Z7045,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3454,Z7645,Z3454,Z3454⟩⟩,⟨⟨Z1014,Z5066,Z1014,Z1014⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5685,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7217,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3668,(R (R Z7769 u35 35) u99 99),Z3668,Z3668⟩⟩,⟨⟨Z1191,Z5202,Z1191,Z1191⟩,⟨Z2030,Z6753,Z2030,Z2030⟩,⟨Z2870,(R (R Z7367 u35 35) u99 99),Z2870,Z2870⟩,Z3856⟩⟩,⟨⟨⟨(R u66 Z496 66),Z4832,(R u66 Z496 66),(R u66 Z496 66)⟩,⟨Z1396,Z5385,Z1396,Z1396⟩,⟨(R u48 Z2243 48),(R (R (R (R Z6937 u6 6) u35 35) u70 70) u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3201,Z7568,Z3201,Z3201⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4969,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u32 Z1523 32),Z5535,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2389 112),Z7082,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3510,Z7666,Z3510,Z3510⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5092,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1873,Z5770,Z1873,Z1873⟩,⟨(R u49 Z2698 49),Z7247,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3708,(R (R Z7785 u35 35) u99 99),Z3708,Z3708⟩⟩,⟨⟨(R u96 Z1232 96),Z5251,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),Z6775,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2985,Z7424,Z2985,Z2985⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨Z141,Z4749,Z141,Z141⟩,⟨Z1307,Z5312,Z1307,Z1307⟩,⟨Z2144,Z6817,Z2144,Z2144⟩,⟨(R u115 Z3045 115),(R (R Z7460 u35 35) u99 99),(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z545,Z4892,Z545,Z545⟩,⟨(R u32 Z1425 32),Z5422,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2313,(R (R Z6984 u6 6) u70 70),Z2313,Z2313⟩,⟨(R Z3261 u128 128),(R (R Z7600 u35 35) u99 99),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z883,Z5000,Z883,Z883⟩,⟨(R u32 Z1577 32),Z5588,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2437 112),(R (R Z7139 u35 35) u99 99),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3564,(R (R Z7703 u35 35) u99 99),Z3564,Z3564⟩⟩,⟨⟨Z1128,Z5136,Z1128,Z1128⟩,⟨Z1956,(R (R Z6714 u6 6) u70 70),Z1956,Z1956⟩,⟨Z2787,Z7291,Z2787,Z2787⟩,⟨Z3771,Z7819,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z4786,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨Z1341,Z5335,Z1341,Z1341⟩,⟨Z2170,(R (R Z6852 u35 35) u99 99),Z2170,Z2170⟩,⟨Z3113,(R (R Z7503 u35 35) u99 99),Z3113,Z3113⟩⟩,⟨⟨Z600,Z4930,Z600,Z600⟩,⟨Z1484,Z5464,Z1484,Z1484⟩,⟨Z2337,(R (R (R (R Z7006 u6 6) u35 35) u70 70) u99 99),Z2337,Z2337⟩,⟨Z3418,Z7626,Z3418,Z3418⟩⟩,⟨⟨Z967,Z5036,Z967,Z967⟩,⟨(R u32 Z1636 32),Z5624,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u115 (R u113 Z2605 113) 115),Z7178,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,⟨Z3632,(R (R Z7740 u35 35) u99 99),Z3632,Z3632⟩⟩,⟨⟨Z1173,Z5179,Z1173,Z1173⟩,⟨(R Z2002 u35 35),Z6734,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2823,Z7342,Z2823,Z2823⟩,Z3829⟩⟩,⟨⟨⟨Z386,Z4807,Z386,Z386⟩,⟨Z1373,Z5362,Z1373,Z1373⟩,⟨(R Z2214 u35 35),(R (R Z6906 u6 6) u70 70),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3164,(R (R Z7533 u35 35) u99 99),Z3164,Z3164⟩⟩,⟨⟨Z660,Z4952,Z660,Z660⟩,⟨Z1508,Z5498,Z1508,Z1508⟩,⟨(R u48 Z2360 48),Z7050,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3463,Z7650,Z3463,Z3463⟩⟩,⟨⟨Z1018,Z5072,Z1018,Z1018⟩,⟨Z1818,Z5692,Z1818,Z1818⟩,⟨(R u115 Z2662 115),Z7221,(R u115 Z2662 115),(R u115 Z2662 115)⟩,⟨Z3677,(R (R Z7773 u35 35) u99 99),Z3677,Z3677⟩⟩,⟨⟨Z1199,Z5215,Z1199,Z1199⟩,⟨(R u48 Z2039 48),Z6758,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2887 u128 128),Z7373,(R Z2887 u128 128),(R Z2887 u128 128)⟩,Z3868⟩⟩,⟨⟨⟨Z501,Z4847,Z501,Z501⟩,⟨Z1400,Z5393,Z1400,Z1400⟩,⟨(R u48 Z2255 48),(R (R (R (R Z6950 u6 6) u35 35) u70 70) u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3208 u128 128),Z7572,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4973,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u32 Z1533 32),Z5547,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2404 48),Z7095,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3519,Z7681,Z3519,Z3519⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5102,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5777,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2737,(R (R Z7258 u35 35) u99 99),Z2737,Z2737⟩,⟨Z3715,(R (R Z7789 u35 35) u99 99),Z3715,Z3715⟩⟩,⟨⟨(R u96 Z1241 96),Z5267,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2079,Z6794,Z2079,Z2079⟩,⟨(R (R Z2994 u114 114) u121 121),Z7434,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4735,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1250,Z5275,Z1250,Z1250⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6803,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3009,Z7445,Z3009,Z3009⟩⟩,⟨⟨(R Z508 u73 73),Z4861,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1407,Z5399,Z1407,Z1407⟩,⟨(R u112 Z2275 112),(R (R (R (R Z6962 u6 6) u35 35) u70 70) u99 99),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3234 u64 64),Z7580,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z763,Z4982,Z763,Z763⟩,⟨(R u96 Z1548 96),Z5559,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2410 48),Z7103,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3528,(R (R Z7688 u35 35) u99 99),Z3528,Z3528⟩⟩,⟨⟨Z1095,Z5109,Z1095,Z1095⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5819,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R Z2757 u50 50),(R (R Z7263 u35 35) u99 99),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3756,(R (R Z7794 u35 35) u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z161,Z4758,Z161,Z161⟩,⟨Z1321,Z5318,Z1321,Z1321⟩,⟨Z2154,(R (R Z6830 u35 35) u99 99),Z2154,Z2154⟩,⟨Z3081,Z7490,Z3081,Z3081⟩⟩,⟨⟨(R Z563 u67 67),Z4909,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1445 96),Z5434,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2326,(R (R (R (R Z6992 u6 6) u35 35) u70 70) u99 99),Z2326,Z2326⟩,⟨Z3335,Z7605,Z3335,Z3335⟩⟩,⟨⟨Z920,Z5015,Z920,Z920⟩,⟨(R u32 Z1582 32),Z5599,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R Z7144 u35 35) u99 99),(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R u48 (R Z2471 u16 16) 48) u64 64)⟩,⟨Z3579,Z7720,Z3579,Z3579⟩⟩,⟨⟨(R Z1144 u70 70),Z5151,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R Z1972 u70 70),(R (R Z6721 u6 6) u70 70),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2797,Z7306,Z2797,Z2797⟩,⟨Z3799,Z7832,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z336,Z4792,Z336,Z336⟩,⟨Z1352,Z5343,Z1352,Z1352⟩,⟨Z2181,Z6866,Z2181,Z2181⟩,⟨(R Z3131 u57 57),(R (R Z7513 u35 35) u99 99),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4939,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1497,Z5473,Z1497,Z1497⟩,⟨Z2342,(R (R Z7023 u6 6) u70 70),Z2342,Z2342⟩,⟨Z3437,(R (R Z7634 u35 35) u99 99),Z3437,Z3437⟩⟩,⟨⟨Z990,Z5046,Z990,Z990⟩,⟨(R u96 Z1648 96),Z5634,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2628,Z7202,Z2628,Z2628⟩,⟨Z3656,Z7746,Z3656,Z3656⟩⟩,⟨⟨Z1184,Z5192,Z1184,Z1184⟩,⟨Z2018,Z6741,Z2018,Z2018⟩,⟨(R Z2837 u117 117),Z7355,(R Z2837 u117 117),(R Z2837 u117 117)⟩,Z3847⟩⟩,⟨⟨⟨Z459,Z4819,Z459,Z459⟩,⟨Z1381,Z5376,Z1381,Z1381⟩,⟨Z2231,(R (R Z6914 u6 6) u70 70),Z2231,Z2231⟩,⟨(R Z3182 u64 64),(R (R Z7538 u35 35) u99 99),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4957,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1513,Z5515,Z1513,Z1513⟩,⟨(R u112 Z2376 112),Z7057,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3491,(R (R Z7655 u35 35) u99 99),Z3491,Z3491⟩⟩,⟨⟨Z1036,Z5079,Z1036,Z1036⟩,⟨Z1858,Z5754,Z1858,Z1858⟩,⟨(R u49 Z2682 49),(R (R Z7229 u35 35) u99 99),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3697,(R (R Z7778 u35 35) u99 99),Z3697,Z3697⟩⟩,⟨⟨(R u32 Z1210 32),Z5234,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2050 48),Z6766,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2946,Z7382,Z2946,Z2946⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4739,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5290,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6809 u35 35) u99 99),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7453 u35 35) u99 99),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z519,Z4867,Z519,Z519⟩,⟨Z1411,Z5406,Z1411,Z1411⟩,⟨(R u112 Z2285 112),(R (R (R (R Z6973 u6 6) u35 35) u70 70) u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3249,Z7589,Z3249,Z3249⟩⟩,⟨⟨Z768,Z4990,Z768,Z768⟩,⟨(R u96 Z1558 96),Z5568,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2430 112),Z7110,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3540,Z7696,Z3540,Z3540⟩⟩,⟨⟨Z1104,Z5118,Z1104,Z1104⟩,⟨Z1930,Z5842,Z1930,Z1930⟩,⟨Z2776,Z7273,Z2776,Z2776⟩,⟨Z3761,Z7799,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z4766,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨Z1327,Z5327,Z1327,Z1327⟩,⟨Z2162,(R (R Z6839 u35 35) u99 99),Z2162,Z2162⟩,⟨Z3098,Z7494,Z3098,Z3098⟩⟩,⟨⟨(R Z588 u16 16),Z4917,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u96 Z1452 96),Z5444,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2330,(R (R Z6997 u6 6) u70 70),Z2330,Z2330⟩,⟨Z3392,Z7611,Z3392,Z3392⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5020,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1602 96),Z5609,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2477 112),Z7151,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3614,(R (R Z7733 u35 35) u99 99),Z3614,Z3614⟩⟩,⟨⟨Z1148,Z5166,Z1148,Z1148⟩,⟨(R Z1976 u70 70),(R (R Z6725 u6 6) u70 70),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R Z2809 u51 51),(R (R Z7323 u35 35) u99 99),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3821⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4798,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1356,Z5351,Z1356,Z1356⟩,⟨Z2186,(R (R Z6889 u6 6) u70 70),Z2186,Z2186⟩,⟨(R (R Z3152 u117 117) u121 121),Z7524,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z622,Z4943,Z622,Z622⟩,⟨Z1501,Z5480,Z1501,Z1501⟩,⟨Z2346,Z7039,Z2346,Z2346⟩,⟨Z3447,Z7642,Z3447,Z3447⟩⟩,⟨⟨Z999,Z5059,Z999,Z999⟩,⟨Z1712,Z5671,Z1712,Z1712⟩,⟨(R (R Z2649 u50 50) u51 51),Z7209,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3663,Z7761,Z3663,Z3663⟩⟩,⟨⟨Z1188,Z5199,Z1188,Z1188⟩,⟨(R Z2026 u99 99),Z6750,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨(R Z2865 u64 64),(R (R Z7364 u35 35) u99 99),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z3852⟩⟩,⟨⟨⟨Z478,Z4828,Z478,Z478⟩,⟨Z1389,Z5382,Z1389,Z1389⟩,⟨(R Z2240 u99 99),(R (R (R (R Z6923 u6 6) u35 35) u70 70) u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3191,Z7554,Z3191,Z3191⟩⟩,⟨⟨Z703,Z4965,Z703,Z703⟩,⟨Z1519,Z5525,Z1519,Z1519⟩,⟨(R u112 Z2386 112),Z7063,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3498,(R (R Z7659 u35 35) u99 99),Z3498,Z3498⟩⟩,⟨⟨Z1042,Z5086,Z1042,Z1042⟩,⟨(R Z1868 u99 99),Z5766,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u49 Z2692 49),Z7240,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3704,(R (R Z7782 u35 35) u99 99),Z3704,Z3704⟩⟩,⟨⟨(R u32 Z1219 32),Z5241,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),Z6771,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7412,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4744,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5301,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2136,Z6813,Z2136,Z2136⟩,⟨Z3035,(R (R Z7457 u35 35) u99 99),Z3035,Z3035⟩⟩,⟨⟨Z531,Z4885,Z531,Z531⟩,⟨(R u32 Z1418 32),Z5417,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2295,(R (R Z6981 u6 6) u70 70),Z2295,Z2295⟩,⟨Z3253,(R (R Z7597 u35 35) u99 99),Z3253,Z3253⟩⟩,⟨⟨(R Z773 u80 80),Z4995,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1572,Z5577,Z1572,Z1572⟩,⟨(R u112 Z2434 112),(R (R Z7128 u35 35) u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3559,(R (R Z7700 u35 35) u99 99),Z3559,Z3559⟩⟩,⟨⟨Z1122,Z5131,Z1122,Z1122⟩,⟨Z1951,Z5862,Z1951,Z1951⟩,⟨(R (R Z2783 u114 114) u117 117),Z7284,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3765,Z7813,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z308,Z4782,Z308,Z308⟩,⟨Z1337,Z5332,Z1337,Z1337⟩,⟨Z2167,(R (R Z6849 u35 35) u99 99),Z2167,Z2167⟩,⟨(R Z3103 u128 128),Z7500,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z594,Z4924,Z594,Z594⟩,⟨Z1466,Z5455,Z1466,Z1466⟩,⟨Z2334,(R (R (R (R Z7003 u6 6) u35 35) u70 70) u99 99),Z2334,Z2334⟩,⟨Z3397,Z7619,Z3397,Z3397⟩⟩,⟨⟨(R u3 Z944 3),Z5029,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u96 Z1606 96),Z5617,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7171,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3618,(R (R Z7737 u35 35) u99 99),Z3618,Z3618⟩⟩,⟨⟨Z1164,Z5173,Z1164,Z1164⟩,⟨Z1993,Z6731,Z1993,Z1993⟩,⟨(R u115 Z2819 115),Z7335,(R u115 Z2819 115),(R u115 Z2819 115)⟩,Z3825⟩⟩,⟨⟨⟨(R (R Z377 u6 6) u16 16),Z4803,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1360,Z5357,Z1360,Z1360⟩,⟨Z2192,(R (R Z6901 u6 6) u70 70),Z2192,Z2192⟩,⟨(R (R Z3157 u117 117) u121 121),Z7530,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z647,Z4948,Z647,Z647⟩,⟨Z1505,Z5489,Z1505,Z1505⟩,⟨(R u48 Z2350 48),Z7046,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3455,Z7647,Z3455,Z3455⟩⟩,⟨⟨Z1015,Z5067,Z1015,Z1015⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5687,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u115 Z2659 115),(R (R Z7218 u35 35) u99 99),(R u115 Z2659 115),(R u115 Z2659 115)⟩,⟨Z3670,(R (R Z7770 u35 35) u99 99),Z3670,Z3670⟩⟩,⟨⟨Z1195,Z5204,Z1195,Z1195⟩,⟨(R u48 Z2032 48),(R (R Z6755 u35 35) u99 99),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2878,(R (R Z7368 u35 35) u99 99),Z2878,Z2878⟩,Z3857⟩⟩,⟨⟨⟨Z497,Z4837,Z497,Z497⟩,⟨Z1397,Z5389,Z1397,Z1397⟩,⟨(R u48 Z2247 48),(R (R Z6945 u6 6) u70 70),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3202,(R (R Z7569 u35 35) u99 99),Z3202,Z3202⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z4970,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨(R u32 Z1530 32),Z5542,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2390 112),Z7085,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3512,Z7670,Z3512,Z3512⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5093,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1879,Z5772,Z1879,Z1879⟩,⟨(R u49 Z2699 49),(R (R Z7248 u35 35) u99 99),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3710,(R (R Z7786 u35 35) u99 99),Z3710,Z3710⟩⟩,⟨⟨(R u96 Z1235 96),Z5252,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),Z6780,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2988,(R (R Z7425 u35 35) u99 99),Z2988,Z2988⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u3 Z149 3),Z4750,(R u3 Z149 3),(R u3 Z149 3)⟩,⟨Z1312,Z5313,Z1312,Z1312⟩,⟨Z2145,Z6819,Z2145,Z2145⟩,⟨(R Z3048 u121 121),Z7482,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z557,Z4899,Z557,Z557⟩,⟨(R u32 Z1430 32),Z5423,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2314,(R (R Z6985 u6 6) u70 70),Z2314,Z2314⟩,⟨(R Z3262 u128 128),(R (R Z7601 u35 35) u99 99),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z894,Z5001,Z894,Z894⟩,⟨(R u32 Z1578 32),Z5589,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2456 48),(R (R Z7140 u35 35) u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3566,(R (R Z7704 u35 35) u99 99),Z3566,Z3566⟩⟩,⟨⟨Z1130,Z5138,Z1130,Z1130⟩,⟨Z1958,(R (R Z6715 u6 6) u70 70),Z1958,Z1958⟩,⟨Z2789,Z7295,Z2789,Z2789⟩,⟨Z3773,Z7823,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u3 Z319 3),Z4788,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨Z1342,Z5338,Z1342,Z1342⟩,⟨Z2172,(R (R Z6853 u35 35) u99 99),Z2172,Z2172⟩,⟨Z3121,Z7504,Z3121,Z3121⟩⟩,⟨⟨Z601,Z4935,Z601,Z601⟩,⟨Z1485,Z5465,Z1485,Z1485⟩,⟨Z2338,(R (R (R (R Z7007 u6 6) u35 35) u70 70) u99 99),Z2338,Z2338⟩,⟨Z3432,Z7627,Z3432,Z3432⟩⟩,⟨⟨(R u115 Z971 115),Z5040,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),Z5625,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,⟨(R u115 (R u113 Z2612 113) 115),(R (R Z7179 u35 35) u99 99),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,⟨Z3635,Z7741,Z3635,Z3635⟩⟩,⟨⟨Z1175,Z5181,Z1175,Z1175⟩,⟨Z2006,Z6735,Z2006,Z2006⟩,⟨(R u115 Z2830 115),(R (R Z7344 u35 35) u99 99),(R u115 Z2830 115),(R u115 Z2830 115)⟩,Z3830⟩⟩,⟨⟨⟨Z389,Z4812,Z389,Z389⟩,⟨Z1374,Z5363,Z1374,Z1374⟩,⟨Z2218,(R (R Z6907 u6 6) u70 70),Z2218,Z2218⟩,⟨Z3165,(R (R Z7534 u35 35) u99 99),Z3165,Z3165⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4953,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1509,Z5511,Z1509,Z1509⟩,⟨(R u48 Z2361 48),Z7052,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3465,Z7651,Z3465,Z3465⟩⟩,⟨⟨Z1019,Z5073,Z1019,Z1019⟩,⟨Z1834,Z5703,Z1834,Z1834⟩,⟨(R u115 Z2663 115),Z7223,(R u115 Z2663 115),(R u115 Z2663 115)⟩,⟨Z3680,(R (R Z7774 u35 35) u99 99),Z3680,Z3680⟩⟩,⟨⟨Z1201,Z5223,Z1201,Z1201⟩,⟨(R u48 Z2041 48),Z6760,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2888 u128 128),Z7376,(R Z2888 u128 128),(R Z2888 u128 128)⟩,Z3869⟩⟩,⟨⟨⟨(R u66 Z502 66),Z4848,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨Z1401,Z5395,Z1401,Z1401⟩,⟨(R u48 Z2260 48),(R (R Z6956 u6 6) u70 70),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3210 u128 128),Z7574,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4975,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u32 Z1534 32),Z5549,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2406 48),Z7097,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3521,Z7682,Z3521,Z3521⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5103,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1899,Z5778,Z1899,Z1899⟩,⟨Z2743,(R (R Z7259 u35 35) u99 99),Z2743,Z2743⟩,⟨Z3719,(R (R Z7790 u35 35) u99 99),Z3719,Z3719⟩⟩,⟨⟨(R u96 Z1242 96),Z5269,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2083,Z6795,Z2083,Z2083⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7435 u35 35) u99 99),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28139 ok28139)
