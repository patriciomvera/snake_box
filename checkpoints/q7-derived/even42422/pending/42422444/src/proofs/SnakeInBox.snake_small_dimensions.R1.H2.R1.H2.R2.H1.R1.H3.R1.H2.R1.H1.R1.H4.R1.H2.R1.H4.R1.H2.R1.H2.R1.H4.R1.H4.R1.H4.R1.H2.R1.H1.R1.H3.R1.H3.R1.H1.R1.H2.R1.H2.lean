import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s23470 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 107759924707361) (lf 1138821) (lf 1138821)) (node (lf 12550856885) (lf 8781415869095107444750) (lf 12550856885) (lf 12550856885)) (node (lf 14966972575) (lf 9224443983734231646244) (lf 14966972575) (lf 14966972575)) (lf 3318163)) (node (node (lf 113811198697611) (lf 7231862342004387381256) (lf 113811198697611) (lf 113811198697611)) (node (lf 127007486189767) (lf 765693308298412052) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129722466349) (lf 909820591002435626) (lf 62129722466349) (lf 62129722466349)) (lf 7526956208386795044880)) (node (node (lf 102815008776331) (lf 81371645247500) (lf 102815008776331) (lf 102815008776331)) (node (lf 113813078204559) (lf 8707745990788493377558) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712007896) (lf 1062958371630317638) (lf 16712007896) (lf 16712007896)) (lf 6420178592157042720796)) (node (node (lf 11342766245) (lf 1062977062656868364) (lf 11342766245) (lf 11342766245)) (node (lf 5973385289) (lf 891797396399898650) (lf 5973385289) (lf 5973385289)) (lf 3326229) (lf 7822338316140471222316))) (node (node (node (lf 319503) (lf 675614712372756488) (lf 319503) (lf 319503)) (node (lf 3825639465) (lf 891790799464349710) (lf 3825639465) (lf 3825639465)) (node (lf 1925315) (lf 8707745999584586399782) (lf 1925315) (lf 1925315)) (lf 3309935)) (node (node (lf 1243022086335823893) (lf 7305793433487435923464) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 99135754527527676485861384) (lf 8707809040083765051412) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 69826572574799) (lf 9224443987032766529578) (lf 69826572574799) (lf 69826572574799)) (lf 9371648630159615164432)) (node (node (lf 120956816408724) (lf 84670180179980) (lf 120956816408724) (lf 120956816408724)) (node (lf 5436416017) (lf 8781559988681230073878) (lf 5436416017) (lf 5436416017)) (node (lf 138004481663163) (lf 1044946172009840714) (lf 138004481663163) (lf 138004481663163)) (lf 6420241642551826022428)) (node (node (lf 163831125229611) (lf 6051207674188580175886) (lf 163831125229611) (lf 163831125229611)) (node (lf 67626072694859) (lf 1071941381495046170) (lf 67626072694859) (lf 67626072694859)) (lf 3326245) (lf 78067540279308))) (node (node (node (lf 110512261177481) (lf 6051171642093026263048) (lf 110512261177481) (lf 110512261177481)) (node (lf 8389107765) (lf 1062927585304739854) (lf 8389107765) (lf 8389107765)) (node (lf 1908841) (lf 1044926380800540710) (lf 1908841) (lf 1908841)) (lf 3375485)) (node (node (lf 30238650343447) (lf 8560199052099731406856) (lf 30238650343447) (lf 30238650343447)) (node (lf 50033081294923) (lf 693636813906198550) (lf 50033081294923) (lf 50033081294923)) (node (lf 9372026984762365821102) (lf 9224281871739832057924) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 6346382606463792283672)) (node (node (lf 270365) (lf 882798990016725004) (lf 270365) (lf 270365)) (node (lf 64327672045637) (lf 1071939182471790614) (lf 64327672045637) (lf 64327672045637)) (node (lf 69827243663455) (lf 1062964968700084306) (lf 69827243663455) (lf 69827243663455)) (lf 7822338307344378200092)) (node (node (lf 130303739125925) (lf 7748326143371455447054) (lf 130303739125925) (lf 130303739125925)) (node (lf 138003407855819) (lf 7305676355290286866468) (lf 138003407855819) (lf 138003407855819)) (lf 3473717) (lf 1071934784021995534))) (node (node (node (lf 42334217805837) (lf 6124994647185017716744) (lf 42334217805837) (lf 42334217805837)) (node (lf 178125984563269) (lf 693635714394570772) (lf 178125984563269) (lf 178125984563269)) (node (lf 9150666052579047833768) (lf 8781532978078582079530) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 878288799225069596)) (node (node (lf 84122707067016) (lf 1125974681821544456) (lf 84122707067016) (lf 84122707067016)) (node (lf 121509793849541) (lf 747680009434742806) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007735) (lf 8560199086184591867974) (lf 1007735) (lf 1007735)) (lf 7379409281792660979736)) (node (node (lf 1368103) (lf 1044943972181000204) (lf 1368103) (lf 1368103)) (node (lf 1761367) (lf 7305676349792728727578) (lf 1761367) (lf 1761367)) (node (lf 3178765) (lf 1126029657402949740) (lf 3178765) (lf 3178765)) (lf 7379481342685233922078)) (node (node (lf 16040452239) (lf 9224110705267177717774) (lf 16040452239) (lf 16040452239)) (node (lf 14832803997) (lf 909817292467552292) (lf 14832803997) (lf 14832803997)) (lf 3162443) (lf 882795691481792545)))) (node (node (node (node (lf 10000343173) (lf 1071965570347876385) (lf 10000343173) (lf 10000343173)) (node (lf 1482805) (lf 7305793436785970806798) (lf 1482805) (lf 1482805)) (node (lf 729121) (lf 7231889380094826070054) (lf 729121) (lf 729121)) (lf 3473761)) (node (node (lf 927837191354318991) (lf 7231871349203642138632) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 963883583378350274) (lf 8707745989688981749780) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1639378441399271468) (lf 8781596028473365381162) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 9297843639466133225488)) (node (node (lf 837756402579759242) (lf 882787994900283404) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 131406606491847) (lf 9224254824853300346902) (lf 131406606491847) (lf 131406606491847)) (node (lf 2056315) (lf 9224444002425929318470) (lf 2056315) (lf 2056315)) (lf 7600770212876601507868)) (node (node (lf 15637749927) (lf 129750157590540) (lf 15637749927) (lf 15637749927)) (node (lf 14564384969) (lf 8560235090792355086362) (lf 14564384969) (lf 14564384969)) (lf 3195163) (lf 9298086849239174463532))) (node (node (node (lf 581671) (lf 882780298318807048) (lf 581671) (lf 581671)) (node (lf 33539064422427) (lf 9224281842053018107918) (lf 33539064422427) (lf 33539064422427)) (node (lf 15638241445) (lf 7748524314949199642662) (lf 15638241445) (lf 15638241445)) (lf 3457393)) (node (node (lf 117108525703317) (lf 8781532959386884407304) (lf 117108525703317) (lf 117108525703317)) (node (lf 128107668906183) (lf 1044916485195890708) (lf 128107668906183) (lf 128107668906183)) (node (lf 1648379043718479918) (lf 7453376426261984362564) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 6641539514444890226704)) (node (node (lf 17044242358287) (lf 882795691481792524) (lf 17044242358287) (lf 17044242358287)) (node (lf 6107603027) (lf 8560235088593331830806) (lf 6107603027) (lf 6107603027)) (node (lf 1135045110511911098) (lf 1062960570653573194) (lf 1135045110511911098) (lf 1135045110511911098)) (lf 7822194192156302082076)) (node (node (lf 837765199746654346) (lf 7305586271203111387150) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 104576584825608357357961242) (lf 1125984577426210842) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3424553) (lf 107756703195148))) (node (node (node (lf 900812294115631236) (lf 7305550239107557474312) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 8523341855) (lf 1125977980356427790) (lf 8523341855) (lf 8523341855)) (node (lf 1621361844068098088) (lf 1062940779444273190) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3473789)) (node (node (lf 118209782161559) (lf 8707809033486695284744) (lf 118209782161559) (lf 118209782161559)) (node (lf 113813212455051) (lf 7748371183765775745046) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129856946281) (lf 945863681672626244) (lf 62129856946281) (lf 62129856946281)) (lf 7379400274593406222360)) (node (node (lf 29140078370853) (lf 1071950177184858124) (lf 29140078370853) (lf 29140078370853)) (node (lf 119311307530437) (lf 1125982378402938902) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114808542) (lf 115456640712786) (lf 17114808542) (lf 17114808542)) (lf 7379454321087469649950)) (node (node (lf 34637770743847) (lf 693632415859687438) (lf 34637770743847) (lf 34637770743847)) (node (lf 9224371956933029675162) (lf 7748515306650433257508) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3350935) (lf 891794094777704468))) (node (node (node (lf 1207006484530167821) (lf 7453160220494521352200) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 125907840344261) (lf 738671710534139924) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906726091) (lf 7453376411968333201450) (lf 15906726091) (lf 15906726091)) (lf 963877533110681628)) (node (node (lf 1269787) (lf 738668406630367244) (lf 1269787) (lf 1269787)) (node (lf 129756131049668) (lf 7453250300183650320406) (lf 129756131049668) (lf 129756131049668)) (node (lf 8389566549) (lf 909835984299442246) (lf 8389566549) (lf 8389566549)) (lf 8043492068447412797464)) (node (node (lf 127005875314855) (lf 108859570569228) (lf 127005875314855) (lf 127005875314855)) (node (lf 65426780905495) (lf 765696606833295386) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326221) (lf 137447141720180) (lf 3326221) (lf 3326221)) (lf 7527082316872943042590)) (node (node (lf 131403384938639) (lf 7453232281387094294542) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376087631) (lf 8781596025174830497828) (lf 6376087631) (lf 6376087631)) (lf 3293515) (lf 882796790993436705)))) (node (node (node (node (lf 13221666949) (lf 1071967769371164705) (lf 13221666949) (lf 13221666949)) (node (lf 11363716799950966136852) (lf 882783600075374606) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1827033) (lf 8707628905994274553894) (lf 1827033) (lf 1827033)) (lf 3309929)) (node (node (lf 10035389081661512728584) (lf 747672312853348360) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1646665) (lf 8707754996888236507156) (lf 1646665) (lf 1646665)) (node (lf 139104127393965) (lf 1044928579823796266) (lf 139104127393965) (lf 139104127393965)) (lf 6862891436130552741904)) (node (node (lf 981886983952621706) (lf 1044917583901540364) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1071978770998051014) (lf 8707754997987748134934) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8389615707) (lf 8560235117180634153034) (lf 8389615707) (lf 8389615707)) (lf 9150296715071022415900)) (node (node (lf 128104447385737) (lf 7919796236) (lf 128104447385737) (lf 128104447385737)) (node (lf 16711885013) (lf 945840592062660634) (lf 16711885013) (lf 16711885013)) (lf 3326235) (lf 8855392014166615818286))) (node (node (node (lf 40134926016521) (lf 1062924286097981448) (lf 40134926016521) (lf 40134926016521)) (node (lf 12550758555) (lf 945833994858676238) (lf 12550758555) (lf 12550758555)) (node (lf 1062977070777794724) (lf 891803993603883046) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3178869)) (node (node (lf 99516339626117) (lf 7453376393276635529224) (lf 99516339626117) (lf 99516339626117)) (node (lf 119310502109321) (lf 81371780251668) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203907735783) (lf 8781541999571487998020) (lf 140203907735783) (lf 140203907735783)) (lf 7822131135164449013776)) (node (node (lf 87421577519247) (lf 90167872618508) (lf 87421577519247) (lf 87421577519247)) (node (lf 119860996235458) (lf 945838393039405078) (lf 119860996235458) (lf 119860996235458)) (node (lf 114852675792889672658288700) (lf 1126010965705261130) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 7600842270470639566876)) (node (node (lf 1053944579064422538) (lf 8781325797102559870990) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 121510733439131) (lf 7453232293481722200100) (lf 121510733439131) (lf 121510733439131)) (lf 3195179) (lf 129749620105228))) (node (node (node (lf 11476787339) (lf 639585921662042120) (lf 11476787339) (lf 11476787339)) (node (lf 11806492702015303909408) (lf 7453160227091591118868) (lf 11806492702015303909408) (lf 11806492702015303909408)) (node (lf 132506789388489) (lf 91267384901670) (lf 132506789388489) (lf 132506789388489)) (lf 878285499884830736)) (node (node (lf 117659959230615) (lf 9224317867551502254088) (lf 117659959230615) (lf 117659959230615)) (node (lf 8634058123378647646346) (lf 738672810179985430) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507192107241) (lf 1062957271984472132) (lf 132507192107241) (lf 132507192107241)) (lf 8043483061248158040088)) (node (node (lf 160532187676709) (lf 891820483057057804) (lf 160532187676709) (lf 160532187676709)) (node (lf 117112149942421) (lf 738675009069023258) (lf 117112149942421) (lf 117112149942421)) (node (lf 1056889) (lf 1062977063327989864) (lf 1056889) (lf 1056889)) (lf 6420241643651337650206)) (node (node (lf 61026049810447) (lf 7305649321597894688782) (lf 61026049810447) (lf 61026049810447)) (node (lf 6241820701) (lf 882795694837497892) (lf 6241820701) (lf 6241820701)) (lf 3178821) (lf 765694402843910166))) (node (node (node (lf 5301854223) (lf 8781325793804024987656) (lf 5301854223) (lf 5301854223)) (node (lf 8412670170696942895236) (lf 8560036929110215540756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040943787) (lf 8781541985277836836906) (lf 16040943787) (lf 16040943787)) (lf 918841536971112478)) (node (node (lf 1270064574955225115) (lf 891790796242665484) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 61028197556295) (lf 8781415873493153955862) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867061) (lf 8781596043866528170054) (lf 68727597867061) (lf 68727597867061)) (lf 6420241640352802766872)) (node (node (lf 126456052383911) (lf 1071967769371164684) (lf 126456052383911) (lf 126456052383911)) (node (lf 122609976631495) (lf 7748515301152875118618) (lf 122609976631495) (lf 122609976631495)) (lf 3457297) (lf 7527109338470707314718)) (node (node (lf 1433745) (lf 747675611388231694) (lf 1433745) (lf 1433745)) (node (lf 14967070935) (lf 1044925281288912932) (lf 14967070935) (lf 14967070935)) (lf 3391829) (lf 1062940778772611105)))) (node (node (node (node (lf 188425) (lf 1062977062656868385) (lf 188425) (lf 188425)) (node (lf 12282290327) (lf 8560181040999756775438) (lf 12282290327) (lf 12282290327)) (node (lf 1925349) (lf 9224137740059081523238) (lf 1925349) (lf 1925349)) (lf 3309933)) (node (node (lf 29139004497941) (lf 8560054936911655288840) (lf 29139004497941) (lf 29139004497941)) (node (lf 40136939708425) (lf 7748542319452104507412) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007368015970476) (lf 1062942978467528746) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 7895909104260166680592)) (node (node (lf 51129237069837) (lf 82471291109388) (lf 51129237069837) (lf 51129237069837)) (node (lf 5436465225) (lf 9224263832052555104278) (lf 5436465225) (lf 5436465225)) (node (lf 69827243499579) (lf 945866980341727306) (lf 69827243499579) (lf 69827243499579)) (lf 7600815248872875294748)) (node (node (lf 32438747504683) (lf 6124985643284297842702) (lf 32438747504683) (lf 32438747504683)) (node (lf 16711884953) (lf 8781713113267584204826) (lf 16711884953) (lf 16711884953)) (lf 3195173) (lf 74769005379592))) (node (node (node (lf 92919001325701) (lf 1125974681820692488) (lf 92919001325701) (lf 92919001325701)) (node (lf 137451504222362) (lf 1044913186661007374) (lf 137451504222362) (lf 137451504222362)) (node (lf 16040911047) (lf 9224281855247157641254) (lf 16040911047) (lf 16040911047)) (lf 3449251)) (node (node (lf 954848893111279748) (lf 891787500795248648) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1044945627757707400) (lf 7305604289999667413014) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140203773452463) (lf 7748542345840383574084) (lf 140203773452463) (lf 140203773452463)) (lf 7822194185559232315408)) (node (node (lf 122056462254230) (lf 1062940778772611084) (lf 122056462254230) (lf 122056462254230)) (node (lf 46734814781461) (lf 9224416954439885979670) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980590812) (lf 1044950570056351826) (lf 16980590812) (lf 16980590812)) (lf 7379535384781250838556)) (node (node (lf 59926403964941) (lf 6125012664882062114830) (lf 59926403964941) (lf 59926403964941)) (node (lf 138003676356819) (lf 747687705881919524) (lf 138003676356819) (lf 138003676356819)) (lf 3359023) (lf 882783596853862414))) (node (node (node (lf 13624500363) (lf 7305577260705321746440) (lf 13624500363) (lf 13624500363)) (node (lf 1728707) (lf 9224047658170929299476) (lf 1728707) (lf 1728707)) (node (lf 9150666052579048063176) (lf 7453367404769078444074) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 878288798956634136)) (node (node (lf 84628054252200188107210760) (lf 1062924286635638792) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 42336231399437) (lf 7305658333195195957270) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507124990184) (lf 107760059318340) (lf 132507124990184) (lf 132507124990184)) (lf 6346391613663047041048)) (node (node (lf 1026919682631073957) (lf 107760058925068) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 990910679573217428) (lf 7305658335394219212826) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3449251) (lf 1071986461471785068) (lf 3449251) (lf 3449251)) (lf 7822194193255813709854)) (node (node (lf 11745452175) (lf 8707601871202370748430) (lf 11745452175) (lf 11745452175)) (node (lf 16980353243) (lf 8781541981979301953572) (lf 16980353243) (lf 16980353243)) (lf 3342661) (lf 765696601867165722))) (node (node (node (lf 113810124972175) (lf 7305604282303086018568) (lf 113810124972175) (lf 113810124972175)) (node (lf 5302198343) (lf 7231889370199221420052) (lf 5302198343) (lf 5302198343)) (node (lf 9224444023324234301610) (lf 7748542331546732412970) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 5829855753602429288464)) (node (node (lf 120407194837147) (lf 78073244532748) (lf 120407194837147) (lf 120407194837147)) (node (lf 61028197523471) (lf 7305793441184017317910) (lf 61028197523471) (lf 61028197523471)) (node (lf 69827109511255) (lf 1044943973120802886) (lf 69827109511255) (lf 69827109511255)) (lf 8855211858086892765208)) (node (node (lf 57727112241189) (lf 1071972167417741324) (lf 57727112241189) (lf 57727112241189)) (node (lf 999917878962176150) (lf 7748524308352129875994) (lf 999917878962176150) (lf 999917878962176150)) (lf 3195157) (lf 7527055302971760164908)) (node (node (lf 1974445) (lf 7453250295785603809294) (lf 1974445) (lf 1974445)) (node (lf 14967038159) (lf 1062939679798427684) (lf 14967038159) (lf 14967038159)) (lf 3359067) (lf 93466273333281))))) (node (node (node (node (node (lf 1597573) (lf 909835981346619425) (lf 1597573) (lf 1597573)) (node (lf 1491124) (lf 765690009763528718) (lf 1491124) (lf 1491124)) (node (lf 17114587295) (lf 90167873273892) (lf 17114587295) (lf 17114587295)) (lf 3342687)) (node (node (lf 783713206245908618) (lf 7453223270889304653832) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 127008023060679) (lf 765693308432629780) (lf 127008023060679) (lf 127008023060679)) (node (lf 68726792233005) (lf 909820591136653354) (lf 68726792233005) (lf 68726792233005)) (lf 7822104113566684741648)) (node (node (lf 120407194820747) (lf 81371779465228) (lf 120407194820747) (lf 120407194820747)) (node (lf 131406606491851) (lf 8781532967083465801750) (lf 131406606491851) (lf 131406606491851)) (node (lf 2040040) (lf 9224434995226674561094) (lf 2040040) (lf 2040040)) (lf 6641539521041959993372)) (node (node (lf 92919941079177) (lf 1071984262045827084) (lf 92919941079177) (lf 92919941079177)) (node (lf 8120901705) (lf 891797396534116378) (lf 8120901705) (lf 8120901705)) (lf 3211543) (lf 8855355984270085161004))) (node (node (node (lf 581647) (lf 738665108095467528) (lf 581647) (lf 581647)) (node (lf 8120639541) (lf 9224263827654508593166) (lf 8120639541) (lf 8120639541)) (node (lf 128658297356482) (lf 882796794214907942) (lf 128658297356482) (lf 128658297356482)) (lf 3342703)) (node (node (lf 1243039678521868309) (lf 7748515291257270468616) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 119310502125765) (lf 8781596016378737475604) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826572574767) (lf 93466408157226) (lf 69826572574767) (lf 69826572574767)) (lf 6198817656675055681552)) (node (node (lf 120956816408724) (lf 84670314397708) (lf 120956816408724) (lf 120956816408724)) (node (lf 7583965201) (lf 909809595886157846) (lf 7583965201) (lf 7583965201)) (node (lf 1144052860663447770) (lf 1044946172144058442) (lf 1144052860663447770) (lf 1144052860663447770)) (lf 6641602571436743295004)) (node (node (lf 102815948431499) (lf 6124994650483552600078) (lf 102815948431499) (lf 102815948431499)) (node (lf 50033349713947) (lf 1071941381629263898) (lf 50033349713947) (lf 50033349713947)) (lf 3162407) (lf 82465586855948))) (node (node (node (lf 110512261243017) (lf 6124958618387998687240) (lf 110512261243017) (lf 110512261243017)) (node (lf 8389107741) (lf 1071934784425279502) (lf 8389107741) (lf 8389107741)) (node (lf 66528037642313) (lf 1044926380934758438) (lf 66528037642313) (lf 66528037642313)) (lf 3391869)) (node (node (lf 10256777044239291973655) (lf 909801899304763400) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 181424653697099) (lf 6125057705276382412822) (lf 181424653697099) (lf 181424653697099)) (node (lf 9372026984762097385646) (lf 8560235113882099269700) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 6420169582758764707864)) (node (node (lf 270361) (lf 891806189405683724) (lf 270361) (lf 270361)) (node (lf 64327135043605) (lf 1071939182606008342) (lf 64327135043605) (lf 64327135043605)) (node (lf 115457138711701987074490430) (lf 1071972167820623954) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 8855355975473992138780)) (node (node (lf 15906218149) (lf 8559982882616152113166) (lf 15906218149) (lf 15906218149)) (node (lf 120410684874907) (lf 7748398213060121411620) (lf 120410684874907) (lf 120410684874907)) (lf 3359035) (lf 1125977980355747854))) (node (node (node (lf 1206988891270283277) (lf 6272568599774962565128) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 178126521434181) (lf 6125057704176870785044) (lf 178126521434181) (lf 178126521434181)) (node (lf 9150666052578913616040) (lf 882798993238163498) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 900827138327379996)) (node (node (lf 118757524684948) (lf 1125974681821560840) (lf 118757524684948) (lf 118757524684948)) (node (lf 130305886871749) (lf 9224119716864478986262) (lf 130305886871749) (lf 130305886871749)) (node (lf 974931) (lf 8707773038774536716358) (lf 974931) (lf 974931)) (lf 7526983234382605828120)) (node (node (lf 3154452519) (lf 1062958370958917644) (lf 3154452519) (lf 3154452519)) (node (lf 65426781003847) (lf 7748398207562563272730) (lf 65426781003847) (lf 65426781003847)) (node (lf 3244301) (lf 130849803501678) (lf 3244301) (lf 3244301)) (lf 7527055295275178770462)) (node (node (lf 96218744414351) (lf 6272640660667535507470) (lf 96218744414351) (lf 96218744414351)) (node (lf 16980353229) (lf 909817292601770020) (lf 16980353229) (lf 16980353229)) (lf 3195211) (lf 1044925280483049505)))) (node (node (node (node (lf 11074084997) (lf 1126008766681628705) (lf 11074084997) (lf 11074084997)) (node (lf 64325524299813) (lf 7748515294555805351950) (lf 64325524299813) (lf 64325524299813)) (node (lf 663585) (lf 7305676356389798494246) (lf 663585) (lf 663585)) (lf 3514795)) (node (node (lf 927837191354310794) (lf 7453232278088559411208) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1035941177416278210) (lf 7453376399873705295892) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 132507057823949) (lf 945849388021465130) (lf 132507057823949) (lf 132507057823949)) (lf 5829873768000938803216)) (node (node (lf 981871590655615114) (lf 891795194289242124) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 122609439662223) (lf 7453376400973216923670) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523849851) (lf 108859570946118) (lf 8523849851) (lf 8523849851)) (lf 7822131141761518780444)) (node (node (lf 128104447402121) (lf 129750291808268) (lf 128104447402121) (lf 128104447402121)) (node (lf 16711885015) (lf 8707809043382299934746) (lf 16711885015) (lf 16711885015)) (lf 3244315) (lf 8855392013067104190508))) (node (node (node (lf 1122313) (lf 891787497707765768) (lf 1122313) (lf 1122313)) (node (lf 34638576050203) (lf 8560235084195285319694) (lf 34638576050203) (lf 34638576050203)) (node (lf 15906676933) (lf 8707755006783841157158) (lf 15906676933) (lf 15906676933)) (lf 3482023)) (node (node (lf 99516071190661) (lf 882780301540491272) (lf 99516071190661) (lf 99516071190661)) (node (lf 119310502125705) (lf 1062930883705405460) (lf 119310502125705) (lf 119310502125705)) (node (lf 1648386740299874350) (lf 7748524331441874059332) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 6862900443329807499280)) (node (node (lf 52228882915343) (lf 891802890870751244) (lf 52228882915343) (lf 52228882915343)) (node (lf 120410953392339) (lf 8707809041183276679190) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144052309766652090) (lf 1071967769774112842) (lf 1144052309766652090) (lf 1144052309766652090)) (lf 7895981168451274506268)) (node (node (lf 1053944579064430763) (lf 7453160223793056235534) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 104576584816600607743361050) (lf 6272640672762163413028) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3457321) (lf 108856349040652))) (node (node (node (lf 900812294652502148) (lf 7748272096877392019464) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 516129) (lf 1125977980356444174) (lf 516129) (lf 516129)) (node (lf 1621357445551554600) (lf 9224434977634488516646) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3506557)) (node (node (lf 118209782210711) (lf 8781596009781667708936) (lf 118209782210711) (lf 118209782210711)) (node (lf 8634058124478226456770) (lf 8560027923010472411158) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129856946257) (lf 945863681806843972) (lf 62129856946257) (lf 62129856946257)) (lf 7526974227183351070744)) (node (node (lf 1315079681447624741) (lf 93466273333260) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 119311307530389) (lf 1125982378402955286) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114710238) (lf 1126015363751772242) (lf 17114710238) (lf 17114710238)) (lf 7527028273677414498334)) (node (node (lf 25841409253391) (lf 6125057700878335901710) (lf 25841409253391) (lf 25841409253391)) (node (lf 9224371956933029609626) (lf 8707745998485074772004) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375425) (lf 945837291111456788))) (node (node (node (lf 1171471) (lf 7748308125674411048968) (lf 1171471) (lf 1171471)) (node (lf 8412670172896167502018) (lf 6272640663966070390804) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906726059) (lf 7748524317148222898218) (lf 15906726059) (lf 15906726059)) (lf 1080971123422527516)) (node (node (lf 50029859676187) (lf 747675606019325964) (lf 50029859676187) (lf 50029859676187)) (node (lf 129757137707210) (lf 7748398205363540017174) (lf 129757137707210) (lf 129757137707210)) (node (lf 8389566517) (lf 9224281872839343685702) (lf 8389566517) (lf 8389566517)) (lf 8855148807692109463576)) (node (node (lf 127005875364007) (lf 1126008766681628684) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311441748167) (lf 765696606967513114) (lf 119311441748167) (lf 119311441748167)) (lf 3375377) (lf 7822230222052832739358)) (node (node (lf 1071952929991475342) (lf 7748380186566983991310) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6375989279) (lf 945846089486581796) (lf 6375989279) (lf 6375989279)) (lf 3342667) (lf 891803990382395425)))) (node (node (node (node (lf 13221798021) (lf 1071967770646528074) (lf 13221798021) (lf 13221798021)) (node (lf 12148056213) (lf 882783600209592334) (lf 12148056213) (lf 12148056213)) (node (lf 1810649) (lf 8781415882289246978086) (lf 1810649) (lf 1810649)) (lf 3178861)) (node (node (lf 9731956873) (lf 7231889363602151653384) (lf 9731956873) (lf 9731956873)) (node (lf 44535120453701) (lf 8781541973183208931348) (lf 44535120453701) (lf 44535120453701)) (node (lf 9298240007368016167116) (lf 1044928579958013994) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 7379400270195359711248)) (node (node (lf 1286173) (lf 1062931982679457804) (lf 1286173) (lf 1286173)) (node (lf 1071970524325265550) (lf 8781541974282720559126) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389615675) (lf 8707809069770579001418) (lf 8389615675) (lf 8389615675)) (lf 9297870667660967264284)) (node (node (lf 15637749897) (lf 137447141703692) (lf 15637749897) (lf 15637749897)) (node (lf 14564368537) (lf 1044919783730774042) (lf 14564368537) (lf 14564368537)) (lf 3490077) (lf 9150539919346505515054))) (node (node (node (lf 84122371432581) (lf 1071931485486940168) (lf 84122371432581) (lf 84122371432581)) (node (lf 16845856939) (lf 945833994992893966) (lf 16845856939) (lf 16845856939)) (node (lf 16040927463) (lf 8560199068592405823526) (lf 16040927463) (lf 16040927463)) (lf 3252619)) (node (node (lf 117108525670533) (lf 7748524298456525225992) (lf 117108525670533) (lf 117108525670533)) (node (lf 128106595131529) (lf 1125981278891311124) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203907735759) (lf 891820486144081988) (lf 140203907735759) (lf 140203907735759)) (lf 7895918111459421437968)) (node (node (lf 122606218076303) (lf 765703198936973324) (lf 122606218076303) (lf 122606218076303)) (node (lf 119861130453186) (lf 8707908120375079010326) (lf 119861130453186) (lf 119861130453186)) (node (lf 114852675792889672121417788) (lf 1126010965705277514) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 7895990175650529263644)) (node (node (lf 1417261) (lf 675618017215954958) (lf 1417261) (lf 1417261)) (node (lf 138003542139083) (lf 7748380198661611896868) (lf 138003542139083) (lf 138003542139083)) (lf 3244331) (lf 130849265950732))) (node (node (node (lf 13624270987) (lf 639585921796259848) (lf 13624270987) (lf 13624270987)) (node (lf 1614019) (lf 8559964871516177481748) (lf 1614019) (lf 1614019)) (node (lf 132506789388457) (lf 1125991174495961126) (lf 132506789388457) (lf 132506789388457)) (lf 878287698908119056)) (node (node (lf 117659959279767) (lf 1044909888126124040) (lf 117659959279767) (lf 117659959279767)) (node (lf 8634058124478159274122) (lf 9224110709665224228886) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194349) (lf 9224434994127162933316) (lf 16175194349) (lf 16175194349)) (lf 8855139800492854706200)) (node (node (lf 99517145063557) (lf 945863679390810124) (lf 99517145063557) (lf 99517145063557)) (node (lf 119311307415701) (lf 738675009203240986) (lf 119311307415701) (lf 119311307415701)) (node (lf 1056881) (lf 127551268618344) (lf 1056881) (lf 1056881)) (lf 6641602572536254922782)) (node (node (lf 61026049777679) (lf 7453223274187839537166) (lf 61026049777679) (lf 61026049777679)) (node (lf 8389369885) (lf 7748524313849688014884) (lf 8389369885) (lf 8389369885)) (lf 3195205) (lf 882787994900373526))) (node (node (node (lf 87420906365067) (lf 675614718681071624) (lf 87420906365067) (lf 87420906365067)) (node (lf 8412670172895966150788) (lf 8781397857995132813332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16846250187) (lf 891806192492920874) (lf 16846250187) (lf 16846250187)) (lf 954870333990141982)) (node (node (lf 1270064576834273307) (lf 945833992576417804) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 43435743043599) (lf 765694407810039830) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727329169461) (lf 945864781184254022) (lf 68727329169461) (lf 68727329169461)) (lf 6641602569237720039448)) (node (node (lf 126456052433063) (lf 111058593857548) (lf 126456052433063) (lf 126456052433063)) (node (lf 122609976631447) (lf 882790197145141274) (lf 122609976631447) (lf 122609976631447)) (lf 3490065) (lf 7822257243650597011486)) (node (node (lf 1974447) (lf 9224119712466432475150) (lf 1974447) (lf 1974447)) (node (lf 14967070927) (lf 1044925281423130660) (lf 14967070927) (lf 14967070927)) (lf 3424597) (lf 882798990016725025)))) (node (node (node (node (lf 319497) (lf 1071986461069115425) (lf 319497) (lf 319497)) (node (lf 12282282134) (lf 8707754993589701623822) (lf 12282282134) (lf 12282282134)) (node (lf 1876163) (lf 7305793449980110340134) (lf 1876163) (lf 1876163)) (lf 3342701)) (node (node (lf 46731190542357) (lf 8707628889501600137224) (lf 46731190542357) (lf 46731190542357)) (node (lf 57729796874309) (lf 8781559987581718446100) (lf 57729796874309) (lf 57729796874309)) (node (lf 9298226494919463764140) (lf 9224434979833511772202) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 8043483056850111528976)) (node (node (lf 85837127663781805736280084) (lf 1125982378402168844) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7583965263) (lf 7748542320551616135190) (lf 7583965263) (lf 7583965263)) (node (lf 140204713140443) (lf 9224317903835385970762) (lf 140204713140443) (lf 140204713140443)) (lf 7895963154052764991516)) (node (node (lf 1342104577880981547) (lf 7748299121773691174926) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 9150562459341049888920) (lf 1062934182240288794) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3227941) (lf 74775447830536))) (node (node (node (lf 110511187370117) (lf 5460875831733246869512) (lf 110511187370117) (lf 110511187370117)) (node (lf 4094124085) (lf 1044913186795225102) (lf 4094124085) (lf 4094124085)) (node (lf 16040911015) (lf 8781596026274342125606) (lf 16040911015) (lf 16040911015)) (lf 3473785)) (node (node (lf 954862087250813060) (lf 891787500929466376) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1044953874296258696) (lf 7748326147769501958166) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9372026984762366017742) (lf 8560199085085080240196) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 7822338300747308433424)) (node (node (lf 122056462254222) (lf 1071947978161569804) (lf 122056462254222) (lf 122056462254222)) (node (lf 64327135158293) (lf 1062931983217033238) (lf 64327135158293) (lf 64327135158293)) (node (lf 139105000063196) (lf 1044950570190569554) (lf 139105000063196) (lf 139105000063196)) (lf 7600896313666168111132)) (node (node (lf 59926403915789) (lf 6272586617472006963214) (lf 59926403915789) (lf 59926403915789)) (node (lf 122610245066907) (lf 747687706016137252) (lf 122610245066907) (lf 122610245066907)) (lf 3457327) (lf 891790796242821134))) (node (node (node (lf 909820593553129611) (lf 7748299118475156291592) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1613893) (lf 7305604288900155785236) (lf 1613893) (lf 1613893)) (node (lf 9150666052579048063144) (lf 7748515309948968140842) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 878296495538143256)) (node (node (lf 84122774184073) (lf 1062924286769856520) (lf 84122774184073) (lf 84122774184073)) (node (lf 59928551710733) (lf 7748380190965030502422) (lf 59928551710733) (lf 59928551710733)) (node (lf 974965) (lf 1126007667170377796) (lf 974965) (lf 974965)) (lf 6420178589958019465240)) (node (node (lf 1026915284316102788) (lf 1126007667169984524) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 972894631594852500) (lf 8707610884998695272474) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3482023) (lf 1071986461606002796) (lf 3482023) (lf 3482023)) (lf 7895981169550786134046)) (node (node (lf 16040452267) (lf 8781388847497343172622) (lf 16040452267) (lf 16040452267)) (node (lf 14832853149) (lf 891802893958037540) (lf 14832853149) (lf 14832853149)) (lf 3211591) (lf 891797393312587802))) (node (node (node (lf 113811198713999) (lf 693629117190586376) (lf 113811198713999) (lf 113811198713999)) (node (lf 5839069255) (lf 7305676346494193844244) (lf 5839069255) (lf 5839069255)) (node (lf 1941613) (lf 8560199070791429079082) (lf 1941613) (lf 1941613)) (lf 6346364587667236257808)) (node (node (lf 102814874558603) (lf 675621309442588684) (lf 102814874558603) (lf 102814874558603)) (node (lf 100949364644900102929432590) (lf 7453367393773962166294) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13798732086666477617206) (lf 9224416980828165046342) (lf 13798732086666477617206) (lf 13798732086666477617206)) (lf 9297933715856727310360)) (node (node (lf 57727112224777) (lf 115456506216460) (lf 57727112224777) (lf 57727112224777)) (node (lf 972895731106496662) (lf 8560181047596826542106) (lf 972895731106496662) (lf 972895731106496662)) (lf 3227925) (lf 8043564137036567134252)) (node (node (lf 1384593) (lf 7748398200965493506062) (lf 1384593) (lf 1384593)) (node (lf 17114587351) (lf 1062939679932645412) (lf 17114587351) (lf 17114587351)) (lf 3490139) (lf 1125993373518610465))))) (node (node (node (node (node (lf 1597579) (lf 1044943972181000225) (lf 1597579) (lf 1597579)) (node (lf 1523892) (lf 765690009897746446) (lf 1523892) (lf 1523892)) (node (lf 778273) (lf 1125990074984333348) (lf 778273) (lf 778273)) (lf 3375457)) (node (node (lf 927828394321764490) (lf 738665113464373256) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 127008023109831) (lf 7305793440084505690132) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639378441600868396) (lf 8560235099588448108586) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 8043465042451602014224)) (node (node (lf 120409073901723) (lf 738672804676943884) (lf 120409073901723) (lf 120409073901723)) (node (lf 122609439694991) (lf 882787998121885718) (lf 122609439694991) (lf 122609439694991)) (node (lf 2040024) (lf 1071965570750857286) (lf 2040024) (lf 2040024)) (lf 6862900449926877265948)) (node (node (lf 128104447402149) (lf 127551134302220) (lf 128104447402149) (lf 128104447402149)) (node (lf 8120901657) (lf 909811794909413402) (lf 8120901657) (lf 8120901657)) (lf 3424537) (lf 9298077842039919706156))) (node (node (node (lf 319511) (lf 747672307484426248) (lf 319511) (lf 319511)) (node (lf 8120639513) (lf 909805197839646734) (lf 8120639513) (lf 8120639513)) (node (lf 15906709733) (lf 882796794349125670) (lf 15906709733) (lf 15906709733)) (lf 3375473)) (node (node (lf 1243039680132513813) (lf 8560172030501967134728) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 128106595147973) (lf 945837293393559572) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826438094895) (lf 1125993373519216682) (lf 69826438094895) (lf 69826438094895)) (lf 6346391609265000529936)) (node (node (lf 14765236378) (lf 747687700647411724) (lf 14765236378) (lf 14765236378)) (node (lf 1728595) (lf 909809596020375574) (lf 1728595) (lf 1728595)) (node (lf 1144052860663447738) (lf 8781713139655863271498) (lf 1144052860663447738) (lf 1144052860663447738)) (lf 7379472334386467536924)) (node (node (lf 129205167038635) (lf 6272568603073497448462) (lf 129205167038635) (lf 129205167038635)) (node (lf 67626072694811) (lf 84670315135002) (lf 67626072694811) (lf 67626072694811)) (lf 3211559) (lf 90162369667084))) (node (node (node (lf 756688309946753156) (lf 6272532570977943535624) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 4228341815) (lf 9224443971639603740686) (lf 4228341815) (lf 4228341815)) (node (lf 62129453998121) (lf 9224416963235979001894) (lf 62129453998121) (lf 62129453998121)) (lf 3416479)) (node (node (lf 100615985504407) (lf 909801899438981128) (lf 100615985504407) (lf 100615985504407)) (node (lf 181425459003467) (lf 7231862349700968775702) (lf 181425459003467) (lf 181425459003467)) (node (lf 9372022478413690945710) (lf 8707809066472044118084) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 6641530511643681980440)) (node (node (lf 270353) (lf 945849385739436044) (lf 270353) (lf 270353)) (node (lf 102762974726248130400632852) (lf 9224443976037650251798) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204578824415) (lf 1071972167954841682) (lf 140204578824415) (lf 140204578824415)) (lf 9150503880653881835548)) (node (node (lf 129753983303844) (lf 8781343811501069385742) (lf 129753983303844) (lf 129753983303844)) (node (lf 138003407855771) (lf 765702104391434276) (lf 138003407855771) (lf 138003407855771)) (lf 3473723) (lf 765693303332282388))) (node (node (node (lf 1207006483456327693) (lf 7231799291609604079624) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 178126521466949) (lf 7231862348601457147924) (lf 178126521466949) (lf 178126521466949)) (node (lf 16040960235) (lf 882798993372381226) (lf 16040960235) (lf 16040960235)) (lf 927848736091652124)) (node (node (lf 118757524684936) (lf 675618010907656204) (lf 118757524684936) (lf 118757524684936)) (node (lf 130306960629963) (lf 7231889371298733047830) (lf 130306960629963) (lf 130306960629963)) (node (lf 1007699) (lf 8781560015069509140550) (lf 1007699) (lf 1007699)) (lf 7600770210677578252312)) (node (node (lf 1324087980348211239) (lf 1071965570347876364) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 47834326425623) (lf 8707628899397204787226) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260685) (lf 1126030756914561134) (lf 3260685) (lf 3260685)) (lf 7822203200455068467230)) (node (node (lf 131403384971431) (lf 7231871352502177021966) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832738461) (lf 9224281854147646013476) (lf 14832738461) (lf 14832738461)) (lf 3244363) (lf 1062939679260966945)))) (node (node (node (node (lf 13221568645) (lf 945866977925742625) (lf 13221568645) (lf 13221568645)) (node (lf 64324987297813) (lf 8560172033800502018062) (lf 64324987297813) (lf 64324987297813)) (node (lf 106390194915959185433296928) (lf 7453250308979743342630) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3539297)) (node (node (lf 1187857) (lf 8707610875103090622472) (lf 1187857) (lf 1187857)) (node (lf 1035945575462789314) (lf 7748524305053594992660) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139104396091597) (lf 945849388155682858) (lf 139104396091597) (lf 139104396091597)) (lf 6198808649475800924176)) (node (node (lf 981886983952629915) (lf 909809593067159564) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 131405532684431) (lf 7748524306153106620438) (lf 131405532684431) (lf 131405532684431)) (node (lf 69827377979483) (lf 1126008766682005574) (lf 69827377979483) (lf 69827377979483)) (lf 7895918118056491204636)) (node (node (lf 11342749833) (lf 130849669234700) (lf 11342749833) (lf 11342749833)) (node (lf 14564384921) (lf 8781596019677272358938) (lf 14564384921) (lf 14564384921)) (lf 3277083) (lf 9150512897748741242926))) (node (node (node (lf 1677860873) (lf 909801896485683208) (lf 1677860873) (lf 1677860873)) (node (lf 67623924883483) (lf 8707809036785230168078) (lf 67623924883483) (lf 67623924883483)) (node (lf 15906676901) (lf 8781541983078813581350) (lf 15906676901) (lf 15906676901)) (lf 3506545)) (node (node (lf 117108257235077) (lf 882780301674709000) (lf 117108257235077) (lf 117108257235077)) (node (lf 128106595147913) (lf 1071938082960162836) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507192090831) (lf 8560181070686570725444) (lf 132507192090831) (lf 132507192090831)) (lf 7379409277394614468624)) (node (node (lf 86440483642843358226989070) (lf 945846087204503564) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 981902380739748034) (lf 8781596017478249103382) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 2072701) (lf 1071967769908330570) (lf 2072701) (lf 2072701)) (lf 8855211860285916020764)) (node (node (lf 1053937981860438154) (lf 8559964868217642598414) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 121510733439179) (lf 7231871364596804927524) (lf 121510733439179) (lf 121510733439179)) (lf 3522857) (lf 115454224113676))) (node (node (node (lf 900812294652559497) (lf 8559928836122088685576) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 499745) (lf 6272568606372032331796) (lf 499745) (lf 499745)) (node (lf 1621361843598065704) (lf 1071947978564812838) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3383707)) (node (node (lf 100066162573463) (lf 945830696323792904) (lf 100066162573463) (lf 100066162573463)) (node (lf 8043708269824413548682) (lf 8707601875600417259542) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577380161132323209296) (lf 9224317900536851087428) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 7600761203478323494936)) (node (node (lf 160531650773029) (lf 93466407550988) (lf 160531650773029) (lf 160531650773029)) (node (lf 121510330785989) (lf 7453223280784909303834) (lf 121510330785989) (lf 121510330785989)) (node (lf 1056895) (lf 1126015363751788626) (lf 1056895) (lf 1056895)) (lf 7822176178857304195102)) (node (node (lf 61026049810471) (lf 6272631653468280750094) (lf 61026049810471) (lf 61026049810471)) (node (lf 9224362949183415074970) (lf 8781532974780047196196) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3408193) (lf 81371645354004))) (node (node (node (lf 3154255887) (lf 8559964864919107715080) (lf 3154255887) (lf 3154255887)) (node (lf 7822338331541218279556) (lf 7231871355800711905300) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16846282987) (lf 8560181056392919564330) (lf 16846282987) (lf 16846282987)) (lf 878296495940796446)) (node (node (lf 50031738724379) (lf 765690004797243404) (lf 50031738724379) (lf 50031738724379)) (node (lf 129757137707204) (lf 8560054944608236683286) (lf 129757137707204) (lf 129757137707204)) (node (lf 7852433461) (lf 8560235114981610897478) (lf 7852433461) (lf 7852433461)) (lf 9150296712871999160344)) (node (node (lf 100067236446375) (lf 945866977925742604) (lf 100067236446375) (lf 100067236446375)) (node (lf 119311441748119) (lf 7305793443383040573466) (lf 119311441748119) (lf 119311441748119)) (lf 3408145) (lf 8043591150937750011934)) (node (node (lf 1433773) (lf 8707610878401625505806) (lf 1433773) (lf 1433773)) (node (lf 8523603999) (lf 945846089620799524) (lf 8523603999) (lf 8523603999)) (lf 3359055) (lf 1044926379994693665)))) (node (node (node (node (lf 882795696851320965) (lf 1126010965704917025) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 12148048020) (lf 9224254820455253835790) (lf 12148048020) (lf 12148048020)) (node (lf 14899970264) (lf 765703203903062054) (lf 14899970264) (lf 14899970264)) (lf 3195245)) (node (node (lf 9731948680) (lf 7305676339897124077576) (lf 9731948680) (lf 9731948680)) (node (lf 48933166964805) (lf 891794097865015316) (lf 48933166964805) (lf 48933166964805)) (node (lf 9298240007368016167084) (lf 8781713122063677227050) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 7600761199080276983824)) (node (node (lf 15944730714125) (lf 1071939182068416524) (lf 15944730714125) (lf 15944730714125)) (node (lf 1071978770998050958) (lf 891795197376643094) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727731871803) (lf 8781596046065551425610) (lf 68727731871803) (lf 68727731871803)) (lf 9371657643955939688476)) (node (node (lf 1044928033423917192) (lf 137447141720076) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16711885001) (lf 1044919783864991770) (lf 16711885001) (lf 16711885001)) (lf 3359007) (lf 8855355991966666555450))) (node (node (node (lf 92918464454789) (lf 74774575415304) (lf 92918464454789) (lf 92918464454789)) (node (lf 16845856923) (lf 9224317870850037137422) (lf 16845856923) (lf 16845856923)) (node (lf 15638257863) (lf 909818391979180070) (lf 15638257863) (lf 15638257863)) (lf 3342711)) (node (node (lf 117110136348821) (lf 8707754990291166740488) (lf 117110136348821) (lf 117110136348821)) (node (lf 1044953874296258756) (lf 1125981278891327508) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507191861423) (lf 891820486278299716) (lf 132507191861423) (lf 132507191861423)) (lf 8043492064049366286352)) (node (node (lf 122606218043535) (lf 882796790993436684) (lf 122606218043535) (lf 122606218043535)) (node (lf 1744981) (lf 1044917584707518486) (lf 1744981) (lf 1744981)) (node (lf 139105067180253) (lf 8707908153360427843666) (lf 139105067180253) (lf 139105067180253)) (lf 8855220867485170778140)) (node (node (lf 24741897609229) (lf 675618017350172686) (lf 24741897609229) (lf 24741897609229)) (node (lf 138003542139035) (lf 8560036937906308562980) (lf 138003542139035) (lf 138003542139035)) (lf 3309867) (lf 738668406630522894))) (node (node (node (lf 11476885643) (lf 9224011622776840503304) (lf 11476885643) (lf 11476885643)) (node (lf 1630403) (lf 8781325800401094754324) (lf 1630403) (lf 1630403)) (node (lf 128108474212521) (lf 1125991174495977510) (lf 128108474212521) (lf 128108474212521)) (lf 878288798419763216)) (node (node (lf 1253401) (lf 1044909888260341768) (lf 1253401) (lf 1253401)) (node (lf 1679437) (lf 6272640665065582018582) (lf 1679437) (lf 1679437)) (node (lf 16175194345) (lf 1071964471239229508) (lf 16175194345) (lf 16175194345)) (lf 9297861658262689251352)) (node (node (lf 125906229502117) (lf 1062957271447273484) (lf 125906229502117) (lf 125906229502117)) (node (lf 121510330671253) (lf 9224110711864247484442) (lf 121510330671253) (lf 121510330671253)) (node (lf 3252619) (lf 1126027458379677800) (lf 3252619) (lf 3252619)) (lf 7379472335485979164702)) (node (node (lf 11142328850567594819598) (lf 7748371179367729233934) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832853205) (lf 8560181053094384680996) (lf 14832853205) (lf 14832853205)) (lf 3227973) (lf 945838390623084566))) (node (node (node (lf 113809185431691) (lf 675614718815289352) (lf 113809185431691) (lf 113809185431691)) (node (lf 1630279) (lf 747678909788897300) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 891806192627138602) (lf 16846250155) (lf 16846250155)) (lf 963886881576763476)) (node (node (lf 87421711769739) (lf 1062927584632881164) (lf 87421711769739) (lf 87421711769739)) (node (lf 61028197556239) (lf 765694407944257558) (lf 61028197556239) (lf 61028197556239)) (node (lf 13724936103172250435636) (lf 945864781318471750) (lf 13724936103172250435636) (lf 13724936103172250435636)) (lf 7527046284777389129752)) (node (node (lf 1384489) (lf 1044950569250865164) (lf 1384489) (lf 1384489)) (node (lf 118211661586583) (lf 882790197279359002) (lf 118211661586583) (lf 118211661586583)) (lf 3522833) (lf 9371783745845017919518)) (node (node (lf 1417385) (lf 7231889366900686536718) (lf 1417385) (lf 1417385)) (node (lf 17114587355) (lf 9224416962136467374116) (lf 17114587355) (lf 17114587355)) (lf 3473749) (lf 909820588183601185)))) (node (node (node (node (lf 581641) (lf 1126029657402867745) (lf 581641) (lf 581641)) (node (lf 3825655861) (lf 8781541969884674048014) (lf 3825655861) (lf 3825655861)) (node (lf 1925351) (lf 7453367402570055188518) (lf 1925351) (lf 1925351)) (lf 3211631)) (node (node (lf 46732801155093) (lf 765686711228645384) (lf 46732801155093) (lf 46732801155093)) (node (lf 57730333745221) (lf 909808496374530068) (lf 57730333745221) (lf 57730333745221)) (node (lf 9298240007367613317292) (lf 1071950177588068394) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 8855139796094808195088)) (node (node (lf 121506572230805) (lf 945840589646282764) (lf 121506572230805) (lf 121506572230805)) (node (lf 5436465169) (lf 8560199059796312801302) (lf 5436465169) (lf 5436465169)) (node (lf 139105067032763) (lf 8707908148962381332554) (lf 139105067032763) (lf 139105067032763)) (lf 9150341751067296202780)) (node (node (lf 163830319906859) (lf 666610817961197582) (lf 163830319906859) (lf 163830319906859)) (node (lf 1794139) (lf 1062934182374506522) (lf 1794139) (lf 1794139)) (lf 3260709) (lf 891787497707937800))) (node (node (node (lf 92919001391241) (lf 5534662808028219293704) (lf 92919001391241) (lf 92919001391241)) (node (lf 4094124061) (lf 9224416950041839468558) (lf 4094124061) (lf 4094124061)) (node (lf 15503777959) (lf 945847188998209574) (lf 15503777959) (lf 15503777959)) (lf 3187075)) (node (node (lf 954862087519248516) (lf 9224263824355973709832) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1044953874296242312) (lf 8707556839604143472662) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9372026984762366017710) (lf 8781560013969997512772) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 5829873772398985314328)) (node (node (lf 122056462221454) (lf 91267250044940) (lf 122056462221454) (lf 122056462221454)) (node (lf 64327403610181) (lf 1062931983351250966) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980476124) (lf 9224416987425234813010) (lf 16980476124) (lf 16980476124)) (lf 7896044218846057807900)) (node (node (lf 11611234469) (lf 7231817309306648477710) (lf 11611234469) (lf 11611234469)) (node (lf 138003676356811) (lf 9224119724561060380708) (lf 138003676356811) (lf 138003676356811)) (lf 3506479) (lf 1044913185855119374))) (node (node (node (lf 24740957921293) (lf 666607519560531976) (lf 24740957921293) (lf 24740957921293)) (node (lf 46734412161093) (lf 8559982885914686996500) (lf 46734412161093) (lf 46734412161093)) (node (lf 8855486620552901755048) (lf 8560172049193664806954) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 878297595049787416)) (node (node (lf 119307280507017) (lf 1071931486024613896) (lf 119307280507017) (lf 119307280507017)) (node (lf 51132458639373) (lf 8707610882799672016918) (lf 51132458639373) (lf 51132458639373)) (node (lf 1007733) (lf 1126007667170394180) (lf 1007733) (lf 1007733)) (lf 6641539518842936737816)) (node (node (lf 1026919682362613892) (lf 909835981346619404) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 990909030104334484) (lf 747682208323780634) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3514795) (lf 129750291873900) (lf 3514795) (lf 3514795)) (lf 8043555122140730982430)) (node (node (lf 11745419407) (lf 738668411999256590) (lf 11745419407) (lf 11745419407)) (node (lf 14832804045) (lf 891802894092255268) (lf 14832804045) (lf 14832804045)) (lf 3408201) (lf 84670314455066))) (node (node (node (lf 96217938911371) (lf 693629117324804104) (lf 96217938911371) (lf 96217938911371)) (node (lf 1468220762757857351) (lf 7453250299084138692628) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 68727060930637) (lf 8707773023381373927466) (lf 68727060930637) (lf 68727060930637)) (lf 6420151563962208682000)) (node (node (lf 120407060603019) (lf 909808493555515404) (lf 120407060603019) (lf 120407060603019)) (node (lf 122609439695047) (lf 7748515298953851863062) (lf 122609439695047) (lf 122609439695047)) (node (lf 66528440393833) (lf 8781713137456840015942) (lf 66528440393833) (lf 66528440393833)) (lf 6198817663272125448220)) (node (node (lf 10920940896786378440712) (lf 115456640434188) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 999917878962077846) (lf 8707755000186771390490) (lf 999917878962077846) (lf 999917878962077846)) (lf 3277077) (lf 7822230229749414133804)) (node (node (lf 1974441) (lf 8560054940210190172174) (lf 1974441) (lf 1974441)) (node (lf 14967038111) (lf 1071946879053185060) (lf 14967038111) (lf 14967038111)) (lf 3162463) (lf 945863679390810145))))) (node (node (node (node (node (lf 13020250244) (lf 1062958370958917665) (lf 13020250244) (lf 13020250244)) (node (lf 1523894) (lf 9224137726864941989902) (lf 1523894) (lf 1523894)) (node (lf 761889) (lf 1125990074984349732) (lf 761889) (lf 761889)) (lf 3408225)) (node (node (lf 927837190414786698) (lf 738665113598590984) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8486466157489772093634) (lf 7453367392674450538516) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1639371844329504812) (lf 8707809052178392956970) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 8855121781696298680336)) (node (node (lf 120409073868939) (lf 765694402843820044) (lf 120409073868939) (lf 120409073868939)) (node (lf 131405532717199) (lf 882787998256103446) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712007896) (lf 1071965570885075014) (lf 16712007896) (lf 16712007896)) (lf 7379409283991684235292)) (node (node (lf 11342766217) (lf 127551268519948) (lf 11342766217) (lf 11342766217)) (node (lf 14564384981) (lf 909811795043631130) (lf 14564384981) (lf 14564384981)) (lf 3162395) (lf 7822347323339725979692))) (node (node (node (lf 581655) (lf 765686706262343688) (lf 581655) (lf 581655)) (node (lf 1531963) (lf 909805197973864462) (lf 1531963) (lf 1531963)) (node (lf 15638241477) (lf 9224254833649393369126) (lf 15638241477) (lf 15638241477)) (lf 3441009)) (node (node (lf 99516339658901) (lf 8707745983091911983112) (lf 99516339658901) (lf 99516339658901)) (node (lf 110514274869385) (lf 945837293527777300) (lf 110514274869385) (lf 110514274869385)) (node (lf 1648386740367253582) (lf 1125993373519233066) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 6420178585559972954128)) (node (node (lf 14765236372) (lf 765702099425329164) (lf 14765236372) (lf 14765236372)) (node (lf 50033618231379) (lf 9224281846451064619030) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144052860663316666) (lf 1062960570519355466) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 7600833263271384809500)) (node (node (lf 102816082649227) (lf 7231799294908138962958) (lf 102816082649227) (lf 102816082649227)) (node (lf 67626072629275) (lf 1125984577426194458) (lf 67626072629275) (lf 67626072629275)) (lf 3227943) (lf 93461307203596))) (node (node (node (lf 900803498022609028) (lf 7231763262812585050120) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 4228341807) (lf 78073245368334) (lf 4228341807) (lf 4228341807)) (node (lf 66527500509225) (lf 1062940779310055462) (lf 66527500509225) (lf 66527500509225)) (lf 3441021)) (node (node (lf 118208171548823) (lf 8560235080896750436360) (lf 118208171548823) (lf 118208171548823)) (node (lf 181425459019851) (lf 7453223278585886048278) (lf 181425459019851) (lf 181425459019851)) (node (lf 1974385) (lf 8781596042767016542276) (lf 1974385) (lf 1974385)) (lf 6862891440528599253016)) (node (node (lf 1351717) (lf 1044928579017981964) (lf 1351717) (lf 1351717)) (node (lf 102762974726248130400518164) (lf 82471291879446) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204511707358) (lf 9224444009022999085138) (lf 140204511707358) (lf 140204511707358)) (lf 6346436652957855711262)) (node (node (lf 1433647) (lf 693632415725469710) (lf 1433647) (lf 1433647)) (node (lf 138003407790235) (lf 765702104525652004) (lf 138003407790235) (lf 138003407790235)) (lf 3506491) (lf 882786895388745748))) (node (node (node (lf 1207006484530069517) (lf 7305586267904576503816) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 117111747322053) (lf 7748371182666264117268) (lf 117111747322053) (lf 117111747322053)) (node (lf 16846266603) (lf 9224254835848416624682) (lf 16846266603) (lf 16846266603)) (lf 954870333855924252)) (node (node (lf 118757524668552) (lf 693632409685573644) (lf 118757524668552) (lf 118757524668552)) (node (lf 120960038027460) (lf 7305676347593705472022) (lf 120960038027460) (lf 120960038027460)) (node (lf 8389599349) (lf 909835984165224518) (lf 8389599349) (lf 8389599349)) (lf 7822131139562495524888)) (node (node (lf 100617059377319) (lf 108859436351500) (lf 100617059377319) (lf 100617059377319)) (node (lf 65426781003799) (lf 8781415875692177211418) (lf 65426781003799) (lf 65426781003799)) (node (lf 3293453) (lf 1126030756914577518) (lf 3293453) (lf 3293453)) (lf 7379508364282998194206)) (node (node (lf 131403384971407) (lf 7305658328797149446158) (lf 131403384971407) (lf 131403384971407)) (node (lf 16980353181) (lf 8707809048879858073636) (lf 16980353181) (lf 16980353181)) (lf 3260747) (lf 1071946878649925665)))) (node (node (node (node (lf 11074183301) (lf 1062960569982205985) (lf 11074183301) (lf 11074183301)) (node (lf 11363464596172608667668) (lf 8781532962685419290638) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1827037) (lf 7748398214159633039398) (lf 1827037) (lf 1827037)) (lf 3211625)) (node (node (lf 9346855575561) (lf 747672312719130632) (lf 9346855575561) (lf 9346855575561)) (node (lf 1035945575865442498) (lf 8560181044298291658772) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 132507057627309) (lf 8707908131370195288106) (lf 132507057627309) (lf 132507057627309)) (lf 6420169578360718196752)) (node (node (lf 981886983818403978) (lf 945838390622994444) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 131406606491791) (lf 8560181045397803286550) (lf 131406606491791) (lf 131406606491791)) (node (lf 69827377979451) (lf 1126008766682021958) (lf 69827377979451) (lf 69827377979451)) (lf 8855148809891132719132)) (node (node (lf 15637749925) (lf 130849803452428) (lf 15637749925) (lf 15637749925)) (node (lf 14564368585) (lf 945840591928442906) (lf 14564368585) (lf 14564368585)) (lf 3293467) (lf 9298086850338686091310))) (node (node (node (lf 4899086345) (lf 945830694041518088) (lf 4899086345) (lf 4899086345)) (node (lf 11585104751533025091610) (lf 8781596013080202592270) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 15369543845) (lf 891803993469665318) (lf 15369543845) (lf 15369543845)) (lf 3539313)) (node (node (lf 117110136316053) (lf 9224254817156718952456) (lf 117110136316053) (lf 117110136316053)) (node (lf 128107668906181) (lf 1071938083094380564) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507192090799) (lf 8707755023276515573828) (lf 132507192090799) (lf 132507192090799)) (lf 7526983229984559317008)) (node (node (lf 86441664369572614550765582) (lf 90167738400780) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117661972979906) (lf 945838392905187350) (lf 117661972979906) (lf 117661972979906)) (node (lf 68727732084845) (lf 111058594201674) (lf 68727732084845) (lf 68727732084845)) (lf 7379481341585722294300)) (node (node (lf 1053944578930204810) (lf 8707538820807587446798) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 138003542139091) (lf 7305658340891777351716) (lf 138003542139091) (lf 138003542139091)) (lf 3162411) (lf 127550328414220))) (node (node (node (lf 10403045515) (lf 8781289765007005958152) (lf 10403045515) (lf 10403045515)) (node (lf 466977) (lf 7305586274501646270484) (lf 466977) (lf 466977)) (node (lf 128108608430249) (lf 1071947978699030566) (lf 128108608430249) (lf 128108608430249)) (lf 3473791)) (node (node (lf 117658348617879) (lf 945830696458010632) (lf 117658348617879) (lf 117658348617879)) (node (lf 8634004080183119200394) (lf 738672810045767702) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13577380161132188991568) (lf 1044942873474957380) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 7895909108658213191704)) (node (node (lf 160532187643941) (lf 1125993373518610444) (lf 160532187643941) (lf 160532187643941)) (node (lf 121510330785941) (lf 7748371185964799000602) (lf 121510330785941) (lf 121510330785941)) (node (lf 1056893) (lf 1062977063193772136) (lf 1056893) (lf 1056893)) (lf 8043537107742221467678)) (node (node (lf 61027123585067) (lf 7231862345302922264590) (lf 61027123585067) (lf 61027123585067)) (node (lf 8389369941) (lf 882795694703280164) (lf 8389369941) (lf 8389369941)) (lf 3440961) (lf 738672804677034006))) (node (node (node (lf 43432789811215) (lf 8707538817509052563464) (lf 43432789811215) (lf 43432789811215)) (node (lf 8412634141899923931268) (lf 7748380189865518874644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943819) (lf 8707755008982864412714) (lf 16040943819) (lf 16040943819)) (lf 900827138461597726)) (node (node (lf 1270046982769180699) (lf 882783596853706764) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1695823) (lf 8707628897198181531670) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 8707809067571555745862) (lf 68727597867093) (lf 68727597867093)) (lf 9297870665461944008728)) (node (node (lf 126455515512999) (lf 1044946171204288524) (lf 126455515512999) (lf 126455515512999)) (node (lf 119311441649815) (lf 7453367395972985421850) (lf 119311441649815) (lf 119311441649815)) (lf 3440913) (lf 7379535385880762466334)) (node (node (lf 1433769) (lf 747675611254013966) (lf 1433769) (lf 1433769)) (node (lf 105785658223678075989245982) (lf 9224317882944665042980) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3490127) (lf 1044926381672955942)))) (node (node (node (node (lf 122889) (lf 115456506216481) (lf 122889) (lf 122889)) (node (lf 1499191) (lf 7748524301755060109326) (lf 1499191) (lf 1499191)) (node (lf 1892581) (lf 765703204037279782) (lf 1892581) (lf 1892581)) (lf 3244397)) (node (node (lf 1220629) (lf 7748398197666958622728) (lf 1220629) (lf 1220629)) (node (lf 57729259987013) (lf 891794097999233044) (lf 57729259987013) (lf 57729259987013)) (node (lf 8855504637150434525356) (lf 1062942978333311018) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 7822122127965194256400)) (node (node (lf 33537051025421) (lf 82471156891660) (lf 33537051025421) (lf 33537051025421)) (node (lf 1071978770998018190) (lf 891795197510860822) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8523833403) (lf 945866980207509578) (lf 8523833403) (lf 8523833403)) (lf 6420223628153316507676)) (node (node (lf 1400875) (lf 5682263785514463297550) (lf 1400875) (lf 1400875)) (node (lf 14564270233) (lf 9224416956638909235226) (lf 14564270233) (lf 14564270233)) (lf 3178789) (lf 9298077849736501100602))) (node (node (node (lf 110510650499205) (lf 74774709633032) (lf 110510650499205) (lf 110510650499205)) (node (lf 138001260044443) (lf 8707908115977032499214) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638257831) (lf 909818392113397798) (lf 15638257831) (lf 15638257831)) (lf 3424633)) (node (node (lf 810733705035423876) (lf 8781541966586139164680) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 972888033719779464) (lf 6272586621870053474326) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140203773452495) (lf 9224263857341322543172) (lf 140203773452495) (lf 140203773452495)) (lf 9297870661063897497616)) (node (node (lf 87421510402190) (lf 945847186716147724) (lf 87421510402190) (lf 87421510402190)) (node (lf 64327135158341) (lf 1044917584841736214) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980590828) (lf 8781695129655400267858) (lf 16980590828) (lf 16980590828)) (lf 9371729701549977747484)) (node (node (lf 59926403964965) (lf 9224047654872394416142) (lf 59926403964965) (lf 59926403964965)) (node (lf 122610245066955) (lf 8707610890496253411364) (lf 122610245066955) (lf 122610245066955)) (lf 3326251) (lf 765690004797399054))) (node (node (node (lf 13624369291) (lf 5534689829625983565832) (lf 13624369291) (lf 13624369291)) (node (lf 1663171) (lf 675621315885056020) (lf 1663171) (lf 1663171)) (node (lf 132506789159081) (lf 7305793452179133595690) (lf 132506789159081) (lf 132506789159081)) (lf 878287699444989976)) (node (node (lf 13745439023113) (lf 9224416946743304585224) (lf 13745439023113) (lf 13745439023113)) (node (lf 59928551710789) (lf 7231871356900223533078) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175177961) (lf 1071964471373447236) (lf 16175177961) (lf 16175177961)) (lf 9371648634557661675544)) (node (node (lf 810742502202318980) (lf 107759924707340) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 990910679573217476) (lf 7231871359099246788634) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3350935) (lf 1126027458379694184) (lf 3350935) (lf 3350935)) (lf 7527046288075924013086)) (node (node (lf 11745452199) (lf 8560027918612425900046) (lf 11745452199) (lf 11745452199)) (node (lf 14832853197) (lf 8707755005684329529380) (lf 14832853197) (lf 14832853197)) (lf 3293509) (lf 1062931982679547926))) (node (node (node (lf 96217938927759) (lf 9224047651573859532808) (lf 96217938927759) (lf 96217938927759)) (node (lf 47834058006599) (lf 747678909923115028) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772246187) (lf 9224263843047671382058) (lf 15772246187) (lf 15772246187)) (lf 5756068777307456864272)) (node (node (lf 102815008792731) (lf 78073110315020) (lf 102815008792731) (lf 102815008792731)) (node (lf 61029271330887) (lf 9224137731262988501014) (lf 61029271330887) (lf 61029271330887)) (node (lf 8523817079) (lf 1044943972986585158) (lf 8523817079) (lf 8523817079)) (lf 7822194189957278826520)) (node (node (lf 22542605918217) (lf 1062964968028782604) (lf 22542605918217) (lf 22542605918217)) (node (lf 122609976533143) (lf 9224254827052323602458) (lf 122609976533143) (lf 122609976533143)) (lf 3178773) (lf 8043681222930297585694)) (node (node (lf 1417361) (lf 7305676343195658960910) (lf 1417361) (lf 1417361)) (node (lf 14967070879) (lf 8781713118765142343716) (lf 14967070879) (lf 14967070879)) (lf 3539285) (lf 945849385739436065)))) (node (node (node (node (lf 188431) (lf 1126030756914511905) (lf 188431) (lf 188431)) (node (lf 3825655833) (lf 891790799330131982) (lf 3825655833) (lf 3825655833)) (node (lf 1892547) (lf 7748515307749944885286) (lf 1892547) (lf 1892547)) (lf 3285391)) (node (node (lf 46732801187861) (lf 765686711362863112) (lf 46732801187861) (lf 46732801187861)) (node (lf 57729259970569) (lf 8560235087493820203028) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 1071950177722286122) (lf 1957999) (lf 1957999)) (lf 9150287701274697891856)) (node (node (lf 10537353364) (lf 1062934181702746124) (lf 10537353364) (lf 10537353364)) (node (lf 7583965257) (lf 8707773012386257649686) (lf 7583965257) (lf 7583965257)) (node (lf 140204578660539) (lf 8781695125257353756746) (lf 140204578660539) (lf 140204578660539)) (lf 9371702679952213475356)) (node (node (lf 163831125213227) (lf 5682272792713718054926) (lf 163831125213227) (lf 163831125213227)) (node (lf 52232909905947) (lf 9224434971037418749978) (lf 52232909905947) (lf 52232909905947)) (lf 3309861) (lf 891787501667663880))) (node (node (node (lf 110511187435657) (lf 5682236760618164142088) (lf 110511187435657) (lf 110511187435657)) (node (lf 8389107771) (lf 1062927585170522126) (lf 8389107771) (lf 8389107771)) (node (lf 1071984270166769830) (lf 945847189132427302) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3219847)) (node (node (lf 1237015) (lf 7748542312855034740744) (lf 1237015) (lf 1237015)) (node (lf 1663051) (lf 693636813771980822) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 909834884653596740) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 6198808653873847435288)) (node (node (lf 270367) (lf 91267384262668) (lf 270367) (lf 270367)) (node (lf 48933972254741) (lf 9224434968838395494422) (lf 48933972254741) (lf 48933972254741)) (node (lf 69827243729007) (lf 1062964968565866578) (lf 69827243729007) (lf 69827243729007)) (lf 8855274910680699322396)) (node (node (lf 15906218155) (lf 7305604285601620901902) (lf 15906218155) (lf 15906218155)) (node (lf 138003676356763) (lf 7231889378995314442276) (lf 138003676356763) (lf 138003676356763)) (lf 3424565) (lf 1062927584633036814))) (node (node (node (lf 42334217707533) (lf 6051207670890045292552) (lf 42334217707533) (lf 42334217707533)) (node (lf 1459212463857270853) (lf 8781343814799604269076) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 9150634525732254580904) (lf 8707746001783609655338) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 878304192119652376)) (node (node (lf 119307280490633) (lf 74774710485000) (lf 119307280490633) (lf 119307280490633)) (node (lf 59928551661581) (lf 747680009300525078) (lf 59928551661581) (lf 59928551661581)) (node (lf 958547) (lf 7748542346939895201862) (lf 958547) (lf 958547)) (lf 6862900447727854010392)) (node (node (lf 1026919682631049348) (lf 945864778902454284) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 990910679573102740) (lf 747682208457998362) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3547567) (lf 1126029657402933356) (lf 3547567) (lf 3547567)) (lf 8855211861385427648542)) (node (node (lf 16040452263) (lf 738668412133474318) (lf 16040452263) (lf 16040452263)) (node (lf 16980353237) (lf 7748542328248197529636) (lf 16980353237) (lf 16980353237)) (lf 3457353) (lf 84671053348890))) (node (node (node (lf 113810124955787) (lf 6125057697579801018376) (lf 113810124955787) (lf 113810124955787)) (node (lf 118211393167559) (lf 7748398204264028389396) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930605) (lf 8781559999676346351658) (lf 68727060930605) (lf 68727060930605)) (lf 6862873421732043227152)) (node (node (lf 120409073885339) (lf 945837291111350284) (lf 120409073885339) (lf 120409073885339)) (node (lf 131405532717255) (lf 8560172038198548529174) (lf 131405532717255) (lf 131405532717255)) (node (lf 113643749955257345633878072) (lf 1062958371496099910) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 6346391615862070296604)) (node (node (lf 10920940896786378424328) (lf 1126015363751493644) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 999917328870719638) (lf 8781541976481743814682) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293461) (lf 7527109346167288709164)) (node (node (lf 1974417) (lf 8707628892800135020558) (lf 1974417) (lf 1974417)) (node (lf 17114587343) (lf 1071946879187402788) (lf 17114587343) (lf 17114587343)) (lf 3293535) (lf 1062957271447273505))))))
set_option maxRecDepth 524288 in
private def p23470 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38942924e998a7a148a74bc16708c13a562cd8d71033d3a4e1a783308c630a443184e91875e0ee420a4e8f87be14a2242c52d0909112e264844a9d1b10dc0ef8e8b831205ba744c017134d3a1e064804a9d0b141422d4e8385663722740c5690bb139fe147828d05de0a4473ecd7f058539ee2ab819c9cf3003415386369cef10d4152828a9ceb07440ce4e73801a3722737c4351cdd39c6178827c9cdf0a941464e6d88b239ae1c585049cd3363c0ce4e6784a6109c2114e659af20b0a731c11d002939861ce82c49cbf060c0ab4e5d87ce049a72dc54509753966113819e9caf10ec0ef8e55830205ba729c08f00cd39360db8e4c8c6318c41454e5185ae393e19c82649c9b05ec0a64e4b833e0544305c2270c1539261ce85289c8f159c2da4e4583d205ba71dc17302e2071c0ba85550339389e1138e1f8432081a705c2191bd519362ea860f091118fe0ce8175038e05ba31ec0db017118ce0dc82db091118c617782c28c5708d4102461f854e011a30bc2db0585182e104820484e3094c13843838aa20e0a300c0571c7517ee0068e0a89ff154427f411b8282046a267c553099d03660a180d88a63153c29845338a9e14ca2f7c60b0bf5172630585ee8b2317242c845818b9216022b4c5c90ad117fe30085fe8b1f18042c7457f8c0215fa2b3c6010acd16ee31585ba8bf319342fc458d8c3e16322bec61f0af9183e31986168ac718cc2b1460d8c7e183a304c63d0c611036306840c8c0f182420646038c0e10321f7c60307dd17f62fe83ee8bff17fc1f7412d827e04b2048c145012104be09f812e863f0c7c7134e018026380270ac00b1c2937e61298e1e8b7f094c2df4dd384a6374a6e4c2531b9109be129826e859f095c167426d84a609b2139c25304e50cbe12c832e865b09641964d6d8aa635b2135c25304d50a3612a828c85130954144428b84aa0a2a198c25906610cce12c83328597095c16542d384ae0b4a166c25705990b4612b82d09b4b094c6fc463980b236922d4c6390b51172e26382ef097d0946128822f0b86172a721c439061a0a3a6f4c1311bd138c60278e309c83074c0e88c0a8b7319342dc4e3f80aa08c40d84e3d83c605ca71dc3c305a502b600380ad019d38e61d382c69c6f002410a4e358262034a719c53f095538c6098808a8c3b18fc30e4e2f85b606e42db4e2d852e0982715c18302b516de2db819e9c5308cc2924e278aa6111426746218826049a254c4a9058617a43104e2587ea152a711c009024138861eb8414899b154c2664df9801a109c6fc4e178192385a70fc42b04e5387620782ea9c370e2470cc3f9082915c62068571025d37560078dd49c2f0e340714e15812606340244e138026001a708c011000d09c6136827108560baa707c2190405127624e82628c5b086406945df8866116a2b9c62d0887182c2b94383863e110c1c185de815702ac003464b84aa0034153826e8b27192c30585929c1b10d415e4e0b854e012a6b7c2551add3826116819e9c0f10e425d4e058012001a701c32b06f1380621782708b5718ac2d545cf84a203642e785858c7216122b7c5850c7215ba6ffc053000d37f617384628c0b032407245718b2a18122adc55b0ae1165632685949bdb040c00345f39bda17ca6fdc059000d16fe0088272842316fc1084d999b32098a6fcc2b304dd37de132863b9b32053a2bac051000d157e2af85748c53098424ecd99029912662ad862888c7127420c849888c3118c20b84608bbf13fc150863b0c56177a6fac00b000d16b62af85ac8c8b06440ad46438c8a190a6f9c2651be317646f7cd9302a136662cf85d78c02175a2d0c5a11b3209922dfc5bf1bdb18e432344c3842a080a260c4c3083a13026f5c235040d37a602781109bcf08d40844de588720a3a6f1c131021537861ba828e9bbf013c0034ddd841a05426edc3db01fa04926ecc10102750a3e12a828e9baf03ec0034dd58852057222ac38f06b1113e22784550845374e1ea83d704e517362e682509ba31324254463784a609c22aec593045e15742e345598ab218da2f8c6450be1373e1f081249b9b0f9409245898b12160e31f85829b972fbc1d18be48b1718cc2c54dc9884e09c26e3c43d0845371637784f10dd9370e23384969b8311d42114dbf886e108a6dec425084536ee23384229b7311b46d34db789be2a026dacbe317c3136c5f04db389aa12fa6d8c39301c936be10086de9b5b0b0c6be819e9b570f741af4da9872e03926d3c4390845369612b847705a5368e23a8da28b8719342e14d9f84b2367a6d1c233036115362368422850f095414345438a9a150a6d0c54f0aa612126cfc3510661189620685f90c9a18122f6c6250c9a17b26cec4851b3716bc309c63d0c2516de6be82c48aaf155c2db4d998aae17626cbc2c71afa06826cac00b02b5179600680068b6718cc2f245558b6605342aa859a9b27155c2d04d9182a2363e2cb85ae9b1b045407980a50b0e15de31e85769b1704540794d89839a06726c3c1150149165e31e85968ac318f42b04d8580220d4405e4d838bd20b1a6c0c2d7058a35fe6bc82609afb16d42f4c6010bd135ee16282651af317842e8c63d0ba135de0dd82db1aeb04540344d7385ae09922edc63f0bb535c631985b29adf0dd419945a58c7e16926b6c31f088a13326b5c27f0569) (q (ReplayFast.packedGroup 6 0x266a80ac4172029405e7ce8f928a3b147429c501586d63e7c19750139c320b4a808c40f08220d7a807c419082e134c0ef84bea01b0834521500b865e402c199500784fe401a805c3d506bd40261b582a91fcd401e0f98460a00b0e8c162500383ca05ba800c2ff05a63f141674fff839a27ea7fec2a906de0a327fdc3d507ba0b42280c3910a013fe61b6832e9fef08cc1024f3587823cd47facf3905a53fce1ea84149fe30ab4146435d846208121adc35d08260d6a7f7cf5105a5266e4cd8343146136a60728da9071a0a1a6d8c0b71b6202f27f6c60f0ba93e5619b8339133908960a182249d3f10d474f423b88723e5210ec23b04393dbe02c8f6e9eef094c7bb4f2d80b23cb2772c2e31dc917360fb85cc9fc311ac7f04fe388563f8a7d5c3d31f553f1e2348fc6848b0fc41224f3588e63cd27f5c1b903393cfe0288f3e9e8310a47a04f1584623c52753c4351d4d180612c860083cf01440f34fe9887a0a3a7d3c4351f4d3f9e21e828c9c03094c7004f1b80aa3c6a3cbc4770f2d3b7e2178ede9fcb0f9c29d4dc784aa371a7f1c2e30c95173e1ec8538870b157c0484225870a08942e74fe1838206aa7efc4331ccd3b062328ec09fbb170c1174fdb85ea074473d4fd988ea14a2534c473084529965328a6906722f3a532c337067629927ebc1b502991c1e0a08145027e1a2c01f87069fab05040a280629fa702bc7e8c39301cd3f3e0f1816e9f9b03e47e5c3db02493f2606583fd02713f1e17182d083cf11c40f381b09f8b37947a88eb89b2336440cf4fc3801a09b27e0c60d0b3116fe21783510b7d3efe153828c9f7b08c47624fbb866a02f26f1c0011bc500b601680a29f730f0c1994e0d88220a3c70682889f6f11cc74c4fb5854618da79ccf2106663ce41984fb388de0b4a2cec1b51b0e05442be859c9dcb3b941f982d09f6306ec0a64faf82ee18a27d6c51309113eae1218530889b0a7c27e82630c2211326eac2131ba9042602781311bd204247d4c3db024d3e9e156828a9f4b07dc0224ec1884a3b022b7c32309990dfe112838501b215bc048437b86fe10441bd4fa3880604f27d0c13702760dcc1fb83329f3f0e3c1c3828c879b10f41e683cb07e60dc41474f9d881e0c527cdc3fb0a953e66797828e8c23175c3084f9780a60c041674f95851e12fc260846d1e613e4e21e8f3d051e3e461c482bc9c8b10ec7224f8f85b60b127c6c46f060e0b3a7c5c5810bb13e262148eaf1f0f07b47154f858a6e14f420783d90a9614aa7c1c2bd05193e06201813a82a7054c0b74f7f835a00047becf7d02dd3cde21d8f369efb105c0ad451f87ea147c2a44e01872a0e447004f7b87fe15227bcc4bb03e613127bbc3f1082a0e241c38e009ebf11dc7af863905160a3c7a8c3f11ea13dd626484869ee70b641304ef39de614c27b8c2d91ccb39941324f6f88ee3db60f781ac9ed70f940934f6987c2049a7b3c29f04c13d961998331070e0df22c8c5910bd53d8e21d81e902e53d861ee84149ebf01641674f5d9c56060c20b81709cbf002c72f4f5b853209827acc43d02e53d5e1f983f906653d561e083329ea7062c0b74f51871238827a7c2f5058d3d3623883149e970f5c17342e185c20a8c20a4f4980b211dc7a3c43d02de3d160fa81ac9e87032c1fe813c9e0711dc7814f41830a10dc22f4f3f83c6020a24ac495092e0f8c29c4f3d887a0a2a79dc3f11c413ce61c38e189e6f12f40fe816e9e6b0f041684f0985ae0b0a701c3f7020a04e22e6c09503e23c221c5c38b0a0d09161c38e02843b091410e85cc9e6703140714f3187f61522797c089010e0ff4065804f02713cb623b81f703593b961718ee4805b00b40324f2b8012049a794c3fd1bb13c9e0dc8ea91c8e06721ccc3990a0d3c961e083309e470f841984f2187ae0f741984f1f869e039405c4f1d89a2125a6dec4671b7918ee31d82628f2b0c04169447f88fe1e526d6c1b91b593c6e23a8237035d3c66009815a9e2f08b40d04e1384a6384a778c4751de13c5602a81109e27086c2614f11874e08b46cb4f0f8c261782786c41b1bbd3c2e02d80069e1301440d64f07866e098a782c60f090d3c0e02c81ae8f2f01640d8447f890211fc3cb4f0182de086a715c00b1c553bfe13085d10b5d3bf612c8ee69df711942114e7b9cf60b0a77cc46b08453bde01b80849be337c41304ef58aaa067a779c6430c05360e6c185b49de3015411b81b09ddf06d42cb814c9ddb060c0b74eeb820e001a774cd7103413b9e21684229dcb11a41674ee380020254025c1fb00953b861ea83ca9dbf004c1374edd871e0e1c1434edb878a0cc276cc08b1daf07c40424ed5803622ca769c01b11453b4617882c29d9f15a42f54ecd871a039a765c2d704ca3b261628ec7866a0e741984ec39d363b0c29e4ec5842608122f7c22f075217bc2e34ec3881e152a760c43308453afe1e283329d7b09646ef4ebb8272022a75cc43905153ade295852507b214f22f6c2fb0bda133275ac4fd08993ace19b8a749d630b6c16b89349d5f10dc75746258c4a0ea2757c18502dd3ab62d982c49d57044c0344ea98372019a753c42903220ab422e4e7b9cf617aa752c4170515188e2ab86229ce70acc7394ea3873a0cca74fc3751d3d3a86132833506613a7e146833305523a4274ec331065e0dac7484e9b8a52) (ReplayFast.packedGroup 6 0x1f1407f8209211a15ec2c58143028204fc3ec80f1073a0ccc1988fc91c2e3dfc35e40ff828204fc102822701fe1f6407785870aee041c791c12307b63c8a083c7c501fe42fc7e48106a17f1f140a18141027e1af470b8107865e0cd487740ff840a096431587fb01fe42fc08381050daa001a85fc143028204fc19983311e62385c1c386bd0a1a0ff481fc3df082903fe10280ff1ed20cc236ac1430282051409f86bd00661a2a286c14302821b4436a850d0dad3bae0048eea9cab077472a4dcba07e07b46d14bdfa17e06725bbc0b71b9e02ea5b8c22704092dbe21a84228c0b0e343024b55815e038a1d2c4750a550e861d08b5507460e946604b55999a0e9c65c43a196ee2dc41d08b6e969b2f7c5aa8b4f07422d325efcdcb074e0e945ef512f843204e2896c43d06f5404e80d83309ff73fec809512b80b211dc0d6415383ae054a894c5e31c6718747194eb38436081a537ca6f183e308c19d8a6c94df44a47598a6ea2530d0c19c8c3ca24f0dec1bc83890515054e0c08152a103020c84080869eff0f840914153837a3dfc20e841902a5449610c816ca24708c402a81a8a24308cc2a44f7f837a075c7bf511f83da3aba72dc4390612396a88ec41d1feb3fd41685013870e404a88dc3d5070e0fc420a5117a22e18da88cc2d90589445e1398f51066144561f98414a22718dc13783871ec144460e581d1187542ce19b90b2a21f138c4a6510d89ca264a885c4df148537560c88dd4a21302c47b5505380a2414a874c43d21d129a612b8a689fdf014c7f74f3588e63cd2001c4290005441e12c8dc0a07f11d481f4ee588d23b9230fc00d0c3d428e02b90a2a0bb015c82e4ffd886a3ff27f8c4351fe144160e68a429bf7095c6fd5103887605ba7c8c43d1f213d1e0288f46a20300146e050ff85fe37920a9c15902a6056a86ac42921a9401e21b9006a0a711d421b9052a1fb095470250fb81ca104c09250f9832243de005815ca0ab014482a40038006435286fc0530602437a874c2ad0316002487450f584ae37fa879c301051d43c601089a88963124c2588522a14711cc851505d88e6417280cc209203143be0a081430145117e0fe845ea1db10dc0c58fcea1d7137c2718ba4a1d305bc873c1f10091425e1fd85469f230c3472190971f220a2a268c4d108b943960e58a2ea1c70b6449c45b785b206d42db491385b2244a870c54b0a453e567ca814c82c705340b1819c8c6317642f58630a1bf0a2c7f7828ea1bb138c26f8c02890b132424250db88e60b4a7f7c3011fde3e5a86cc3a705893e1e7c38eeca1af0c347d3463185ae18c286aceaf030a07b40ad50d3802e218a7a3c1e31e8d400623790009cff0b5c73f4b31987e136c61e4b2f9662136c59750d1991a136c64550cf92fa40b626d897aa05340a46a34d4da05a3532866caa709b62a92813cb8f09b62e426a5d02709b613846a54d459a8a136c6a150cb9a32432626d8d169a37346c26e8d1699df33b42128ceea18f0ce4862c3a31af5430e1d182d71af515461f38462844b154411250c1a0ae0fec1bc50bf9b36121a85ec2d912ed42ee26d88cea17342bc82c50b7841a0d0c7c550b5836e06727c5c2d91f1518fe31f8fd6a1670d0c53f50b1992e10946484fc1947e109451c444b9f82112a857c2d7214942b60e881a0a157421c0a850a986161052853c59f214b175c2f486318c620982851c3c705a1428626f8b80a13f06ec84d509d8032210284dc2df022a3a0413250999e0a09924cec4df133912a617a84a8a00f401c7f84f639c860c340f48f631c8a07ec79750979c860c340f48f631c8a3cbc020828a909b0064426509589b6332a6a0c4db1a813b3e16d8d771d9e0b12849c4df1a41353e26f8b92999f137c6684bf1999e109c2158d4e95572aac216842517e142466bc8e2ca11f2cec2128b34a11b05040a180a097f3311c2128c4095572fe42148d4e955332142128c868fdf2aac2128aa88fdb34842128d26881b1fb40be87ef0b5a1032845c29718f5422616f8f8b9b0e3e2c13250878ace167a842c1b9033d3a067408068a10710944c24def837637ba840c401027141fe66484271a7141f65c98425173541ee69c84251a7d41e616f81bb00d141de0bc8fd6a0eb06e46ba5073836a3772838c20d0b3941be26f89169203137c4804f3783d23cda832c33920c941b619c8337155541ae2d6862ea0d30b7c7165067982206ec4995065866e2a02831c01d004e2192830c01d004e21ca82fc027158541761e382d2a0b706dc6c85059836e167c2da863f02992796011802913c9333e6688425199d415e20c84171ef1415620c841720a7078c7a28fcea0a3137c5dc4f959f2a121a827c3370939413626f8b14a09733dc2128cfea093137c45c504789be339a822c4df1645410e26f8b50a0830d0c69f503f846606ba81ec4df153940ee26f8b04a073137c43d503789be230a81ac4df159d40ce0b39031a0460112782cf050ba940be26e8cc8a05740ac69e502d89b6352a813d0271a9940ae2708d3aa05313746a1502789ba35227c2c4df19653ab67c28e9a9ca30e8c72882d71d5a1752812c0251351408e07080e3072e0122810c3f31dc1401e7d3818b02de39ac8034db38832105c6d9501f871a039280ec29f02f618ea80dc38706bd40660ba814e9f2b183c2cd499b9f2a))) (q (ReplayFast.packedGroup 6 0x69405a8f43035e001c0068037034605040a181450cee04140fb81b103e23cb47a681ac836305040a186c90d9e1b3431c828904ee0ba43d5880710060b6c36541af8286050420783f70806100408786cd0c7208dc29d850d0f86205417a82f3103e37944054079834a3f240a08143028a00e407c86770cae048c05a80791f0204ec0ff86d708021b4c0fb81f1000e1b3425086c10982002c40d87b303761f9a03cc14102861b3c0a286770cae01dc03c85751e5a1b34006803705d21b2414486cb04ee1eac40382db100503e60d780f9034a04942078093027506be0d280f9016a03dc0d140f98246069401c80b50286051432881af090603e434283830aea00340d84383834a00e40a181450ca203e47e48579001a002471183e1070515e601c8143028a194400340f981f20f6c7118006890702d401c81a5035e050c0a286510246001c006848301f206c434244838276103c71141b18286051433d8f1b01ee3f9433f8f030d120ba428a8681090620720d7c123034a00e405a84f1028605147e6868500123cac0f6811f1ed60f9c77881f901ee1a0434486870cc219fa091c0b508d6048c0d781b087070cb43828682824702d40df8122841f373c00480ba824702d423581a5007206b40a18141028a07c40ec86510cee03dc09d8e05081e048a0d2c039016a050c0a2813f0cf2069423585aa834b050c01c8141027e1af41078039027e050c0a28679034a06a60fb86d8834b00e40d4813f028606940a28679016a06cc2c341a5807204fc0a186ef02821af432c80b5083211dc0d286d907061b8c241880f0f620b643ff800d04e615466eb8dce87070f9417541a383e2068a0d4c143027e00e405a81450cf206a40d1420f87ce14f20d4c145027e050c0f88678834707dc0d44039816a00e41c18141028a04fc2bc820f0d16029c2a881a30409198623e85151039154601c8145070604fc0a0820f0d16029c0288055001215442e0c18d02ad15460a2813f00720e0c35281410d16029c35480db0b82173c2a88661003e1efc0dd87a08cc31e8c0dd87d68aa304940fe83e50aa1170609f81450d460e860a485ce841f083c0ff803f007a00e41c18141027e081405382130e0e1bf438781f703e2111437f81ab083a1064235845d0fc61ebc0dd8818841f01440ff803f007a015402c80390706036c0048097049e09340a0813f0056068c11983a104021c1c37e870f0dfe083c38143a1827e029c05481571bb604941f2826d066217042e786610daa05243a6874b07421d3a36ac76b0eda0e843b446618eb21d5c3ae83a184ba0e822e7c7cf003e1ed22e0c7670eaa1d242e787768af302d401c8383028a04fc2bc84210caa16ae0fb858783e206b22bcc0b51c0a00e2107c149088a083c0bf85ab0b81103605382048707036c1c18137027a0fdc02a8231040a029c087438381b601441c1809303b2021c200857902710e0e00484210ae900e61c18f33018a104409e81390af2108420680390ae915e60288577846238fc0d7c1ed035d103620e8fcf04350e0e70b8141027e0e0c19a86d51bf615e401e803f1ed2198438687070dfa15d4003805503ee1c2436e822703fe1c3c222857708161024203824f080a00ac7f88fe70f7a0084206457784f6050409f87c90fb603bc2c3857721dd1c260a0813f0dfa1c3420e841908e20a340ff83130e1e1174384844504ee201236ec1f1035515e60a08145027e1954345800707c215e236ac6d507c23caa1c1ce17028a04fc1c1800d00661bb43584583828a04fc1f283db0d5e1ad4277c25d064e1ff21c1c141028a04fc27786b10e1619cc01f800700b2015436e838289df13bc70b832f0e0a18dc139803f0b051bb619787048dbb385c09083db065913be70b832f0dba016402a83830522047c3834383849e050409f802b0dda1c1412d8e831f8609c41cc858307ca0f8c0ff87070e221c4c38784ef07051c1638287fd0f960d0c40b47058e0a1f1c19d88008e0b0cdc19c87cc8ddb050409f811f0e151b7620d80068b9f05245a64589837a06340ad45838282051409f86550d16001c1f2857980aa0482287c5630af513c60fa8fa4820f07dc0ad40cb83ee07ec0ab40c3887a3e1a05ac0b50fee137c3fc40b5842e032c08387d909e2030c28780b51f960cc2287c1430282051409f86bd0cee024c7d040c38286050409f80af01b60cbc19887d106c20e74061858901e113c608380cb001213c41988fcb017913c6065810709e200240a08145027e373c5bb868b01b61f44049801f0f6d13c610280091f920ccc1978e031b9e036c05b41078196002412c8107040a18ac775833306623a4c3fc8e6b0a7213c4080800689e3050409f850f01521c0c38984f10e21143e0a1813f1b8a1b72083c0cb04b2050c09f82010ff203fc1e285cf0ff6041c28780b5014e0cbc37386ef1cd613bc376450f8286050409f86bd0e0a1c4c057850f065e3cc438a4107801237b207fc20106660cc405a810d021e013c7a140cb81fe08243e28143028204fc10b908d0af2160c08387a7065e0cc41b08e170762030c09387d101961af23d3c7c501fe082484681070f4e15ec2b18141028a3dfc1e183bb07621fd403282d90fe642fe1a484149eff041c3e280ff041242342bc85830402050c09f821706660d8406187d10196162e7b4810c820f) (q (ReplayFast.packedGroup 6 0x3d0c09e8fa3026e10441fb80e91e66002401f8035018a04dc09e84111e6600247a18401016a3e8c03c803902820514021803d03fe07dc07b81f10982032c05486650e621c9c003819902021cea054c2770151032e334872b0e66001c0cc81010e7902a60a087bb1012032c250873680870a440218035018a04f42088f3300123d0c20080b500f205040a286990d2a09dc40280490f7601e401c8141028a07bc0c580a90d1d010e01a80c5027a3d0c20080b51f4601e40a0814501f200f402181ef0d321a5435086930d1e09dc252880903fa130207cc035018a04dc09e84111e6600247a180e907ee3e8c03c8039080e093412584050282051407c803f807e194c34c86a10d36001c08086910a321a441028b550bde0c9c34b403f807e07dc33181f10e4a001c397819902021ce207ccf43006a031409e8401016a01e401c8141028a03e4346871b0e3209dc0f887bb01961c5a07cc441006a031409b813d08223ccc0048079007205040a28445088e03dc0ff83990d3d03de34e866b03ee001c0f8872d02021cd40cc873e81eb07c426040cb838e072c0e887eb2206202205ac03500f20a247f482910e0e031410d40a983961faa020c42d02b500d603c81410286051433b80b50286050403c8657027e1af401c80a9006a001c0a2867701ea010435f81ff0da607c436181990d8e3764201840104021b5c26086cd0d8a032c25081490fcd03d60a1814100f200e40548035028a012c33b40358282050c0a28677032e093c015800b006a00dc0ff86bf0d921b4c22281f70d82068c07d8211063e06d431787a10f5e16b4212817d08ba05840e5843303d61b0a05ac1f70d8102a603c814102860514049867680f303f40548039028601e410080f703ee024c09180f5016a02a403c80f703fe024c0f881f701fa00e40a1800b00123cac7b5840f07ce04f4231821901f103de0d280fd0286051401c820101ee13c408241a5801638da03cc0fd015201e410240f981f61bc437a86fb034a1be205ac0b501f207c407bc1ef008901e607b807881f303e400341058cfa19ec0cc867e81fb02a408280fd01ee0812082c0a70c423cca07ec0a9018a041409c40fb83461f940da87b081f3196c0cc865c816b197c00340a9828604fc05481450cf206a407d800b027e050c054865901f200e407e8dd70dbe07bc05a40fd836603ec0058039028a04fc0a180a90cf2055c0f886db033236ba07dc145027e050c0548679007207dc0f886d90db6066436f80fb001a002401b8f2b046e3dac37083e10dc6097437340fb81f204fc0a180a90cb2375a054c0f9007203f4004811d014e02a415081f70362081407d820e854303f409f81450caa03e40048dd7081a03f2108c24f088a0c7c835817e841f0e0c003825704a60b9a0d8c03f007a02a4053811d012e102c2048407027e00ac107805703fe1d1c3aa87590ea61d7c22281b1054217742f884ed068d06c612d825d05ce1d5a07ecf69036203f401f82111ed63f0a108c1271c2e0f941ed832d03ee04fc3ad87550eae1d742778758834b11f40d241b181fa00fc01e80331c2e03e401c813f03660b040938f6b1f520f847e1832d0362056c20d8dd70e0a07c410841b1827e08dc10081b0858303f401e80330366055c01f80f9007204fc0938f6b07c23f0c11b838301f606c60f882c10362097410843a19fba190207ece1701f2051409f83a10d5a00ec07e43a1824e0f847b582911f8604fc0a286b3024e3ea41f086b1065a160a07ec13f028a385c359865501d2101c12684051bae1aac1d0805701fa3dac35a81270d5e0f841f386b1065a1adc19385150f5a20341d482db0bf21904299420f827e002410781f70743051409f8655000d0e0e0d9813f006600f401f815704da08dc1c183a104ba19c400343a18ce6001a1c1c66f000d0b063b781990ec108de3d481b50fc108463b981990ec906c63b181990ee1068e0db81b90f4903e601c8143028a04fc07c81a30cf103e604980f8835f10bc0ad40f9807204fc07c81af036200cc01e803f023e036c05380a902ae08443aa87591b9a09b43ab825d0f72007c3e942118b9e06d43d0801f0f45083e33680068363047c0a2813f035e03e401c800901b6029c054820f03de1a9c09281b107ca1aba107c13f028a1aa435286a302ae0e820d8c145027e1ac416a8043030e1ab4136825d0f72072c3f441af81f200e40fb81a2834b1fc40e587be8347065c203824f049a051409f811f1f96049404b80a701521ad41f386a90d621adc27981a50d5608e428481a2834b13cc203824f049a14540d1c2110a6103e60a18145027e19e40fb8145027e050c33c80390db203e436f819903e21b6a07cc20100f102d60cc86da80f3083c08f40398286051409f80b5007201e4000805900aa014407c81a30cf206940f881f7023e04945bb8f9d08e208040d541a5827e050c0a2867900021b94771813f0286051433c81ff0dd601047d286d91f96049437483e507ce1b8c23182c10902203a0d1c0f9016a01e40288055024704ec082c40f024903e605a807900a2015402c8039028605040a2813f0d7a19dc7c0813b03fe1b5c20783f708021b4c77186d10d9a12840f884c10f82204417982c110121b2c15382e680f300e40a18141028a03e433b809300f205040a18145007203e433b86570246) (ReplayFast.packedGroup 6 0x1bd61818f788de705dc0bc88988b932f0c5e28337177d01b62e785c9191500be017806d01211bc610c80ca8ddf17542d98ed08ddb00041f983f701151bae165911b051d196632c85a88707015c1db840f0c020e0c16646e9887a032a373c4270b51193616f81bb0c9a0992372ce6b083a106422f86208dc7014c79a46e186ea14dc19746df86660cc436ec3710db30d3420a46d7802210bc36ac21302bd1b4e03c85228da30cbc1b88331202a1b3e1d684148d9b225c365c4df11390526146814905151b2606d80cc8d8f0e2419746c5824e195a184c30908291b0e10986bf0406057c20b86af02ae07b40b746c1910e136c44246bf8426383a35ec4e3106d10860208421000d1ade26d84e111c11ad60c7815a8d67136c42e46b184b20932357c18104351ab627284e31ad11aae3558cdb09ca3322355c4dd09be3332354c4df1a551a9e26d8b8e8d4b411c66f46a395f2007c50446a189be31ca347c18b0d1d1a7e02987948d3b0ccc34dc32f051e0fcc1ea8f9f08291a661cb8393082609c417345f38a6217cc1a24395872a141234ac4271fe239cc3258fa7070e0f7470c40038852000c6df469384aa2dba348c4e319310bf61bb82fd05111a3e21b816f05660034873468d85b239f2345c1dd02d91a2645684db11551a1e16f81b9091119ee119867a8cef39bc73b82a507f219da342c34b1ff10ff61fe8fb88d070b7c7ad468188720bfc7af467f861a18bc0ff823a8cfb0bd416c82c28cf71e5c0f68f028cf3080474d4171887a05c2210c4211ed919de008817f0c6d19ce1f280b88ce3016479a466f85ae244a085c13d021519b61ce8ea08cd70b7c0dd8df08cd305e40a7465987861964199466586ea1182331c3b11d2519861a88eda8cbf2c941ba8ce88cbb049405c465ba03e02e232cc4190786015c32c446188c20cca32ccffb066117b602a8dca86370c6c2f645738c960a9c752456f87e60c5227fc34d06610b4e1a68349082a0dc487f42af85fe0b4c165800505ca122c6f28eb91cb6088e1c48414843f15bc2b9865481eb07fc07a40d9855e372204fc22309fd026e15b830b1c19026604c86f301361df204cc09f01321bda060c0c1043e036232bcde31bbd195619180908ca7194c3288c6f0376250a329cbd7125606e45e04651836e06d44b1464f93d64444607415f82be07d40ae464583760b6c31fc4c91f2918be1868f2f1c8506be009843d02de07b40d74627a0ae09ca310c419083a39b2225c17b08963932268c433084a13421b1cad915c20d8c56d456d8c8615b22f7cd9902a117765328bc917d60d0c53345938b26046a2e7d0b318b60cec53c45c9a0ca318a079c5b50b1e03ca2deca8920da2a822d6c1b5127116ae63e82d918bd16a600883510901161e1e28deb01fe18aa2c1c5d91b2617546b88579836a18fa2a1c3f31c1914ee88a8fe8800b00146dc45379fa2033a299c131019d146621a8de11ade0dd474f8ffd07e6133c1d884148a2b0fdc1fe83328a1b0bd489482c689e3036c06744ef87f2444a267c32f20420cca252c2591b791286156804888ff0b5c23f877e892727ec2718a04891f2f1c2718bc2890711cc86f4481a22e0cba23ec3b3082911c65e284db178d118620b828f07e60cbc80a8ff288ab0b8c2158df904d600041518ee51f8e10541ec849303f2126a1c8c013035e10a476f8637091e11841c88504888f070c0fe81ae8267013c0998ed8888b039c0674281801a0a9c1ba8289051a105c14086371ade3c841a49114883f421c729440d88aa09ca140c417050209ba205c42f1e3110262158efa880f003487a440585e60b0a1f3c4351b790ea621a8e6687330bc471c438d85c611a4249438b85ea0b0a1c1c46905d900e6005803886ab014c7c64347801243d2193c4651b4d0c7e2da86191f5a067a17dc1b503390b061138d908543109477c4277a0e606d474a40418382010212ec351065d093e1198206849b10cc2a641e58856126a04ec7230d82027439441a788ea069c0f28e9a849713245ef42118876084211bc2551b7108462328ee6841f119c77341b189fa1e320d4cd83033906966b88b71033d068e19b8df6833309546d3417f86a60d5420a417d885243e20b9c3dd06b105261fc8378828b05a41014143858a16cc2bd4107885e004c0c68107009904de16c8d7a824701dc071410583e20132080c3f5066503f61998331070e0fe41be40fb8a6e14f41d783df066103e6283838b01ef0e4419740cb82e207bc0b940c588ce3a6a05ac18703ba05ba054c1df02de07f411d407f87be148a03ec4bd0612152203cc54b1c4a0fec1994077871a0e4c197407387262d5201fc1f71ef900f61c48d6a807310a43224035870e40fa019c03f006a031410d8145028201e401a8039007e00f40b080c500e6001c00680090066385c79983930dda1a5a039c06b0816092c2028141028a01f403f804f00e61a3c7e481390d321a541fb840306661a8425281d50b7a16ec2e4864f05f6150c1b183690fa900f620f8653007a01dc0b7403f827e050403c8039028a024c3454039806a01e401c840b0282051409f802b007e1a2c383803d03fe1bf4387844503e207dc38086ff015216a43138d6d099e07440dc87a08153093c0be817f039606d43d040438192086a01fc03500f200e4203824d049610140a08145018a)))) (q (q (ReplayFast.packedGroup 6 0x7e425f469785fe39da31bc2d7091106961328df30baa08240d240318b6a16bc2b385d70b2e019c130803102990f4e0a88df30b3e0cd42f48e61066105ce4a5892f036e2622030c14107a63bca02fc63702e609ba02ec05d0d2e017c3a0405d80ba018435d47eb88323ada3f4c4db09c633223a9c75317e51f9e58284db160d1f9628a81388fc7138c4b945c1801606f42e047e189ba25ea3edc6af02ad1f664a684db1295052e0db814a8faf24c43eac4db125d1f4e0db8ef48fa323e426d88f68f871f4448c47c1929a13844a747b1836e39a40a843678f62136c1b347b18f862642337c9090cde24323d5c76d082e1ec4776818300161eac3e0821303e2408a3e0c1ed1cbd1b0e00786c28f33164c31dc2450836105c20c8ee71262136c122841b0832105c4c48ee7125d0916082824509c62642122c4df020b433c3cc87c1020a0914198836b0c751f46270891a8f8f136c48b47c589b624f231dce91069f136c3e1424586620dc41b5841513220ebc3e341058b261e643e08665066a1f1412289190f9e3c841a783df0246240c0828025127d04164c8820d0856256408282910c7617bc0ba81b30e4a118a082c187020a1bf23e7c37106d61052122c4db04891f360fa8462848b1e643e08665048a0dc420c8917004a24f401a801f11ee3d8c87087c28f973c8417347c58f3219943e287c99232006441b47c789ba26523e2c7990cca136c48b801910691f0e27089928f8311843cc444d82f611323dfc3b7075a42fc197458b878a162a3ccc7990f7e259c3b68027122d1efe3cc84db12d21db401389188f331eec01487b4806700cc3cc47bd80b23fd23bbc5930af210943bb47bb927a1ee626d893e8f6f081c10182270412053c774859a8f6b259c3d9c4db12d11bee06d804b0df51ec620d8df48f573bb40c187aa8f5f0a4439547ad89be26223d5c00103e201123d4c5290a4e11b47cd47a7800208d431590a3078e442408747a5830e1a2a054cf310f4901f620c84170152077c0b781fd00f91e967bd828e8b17106411a87a5009e162a07fc331040e081408780ff1ed11e962c38235078a14a472e810e8aa3015c79a40bb89be15e205bc0010836084c05d82050aa202da2c5c3310666081c1028f4301fe162a3cac1bf03551dfe26e85788eef136c4c3413f827e050407845798af23f043bb802117f11dde2bc8fc10eda007c84742f38eee1fb45f882d90af23f045558417036a0bec73d85b505e6429482545798f2a2fe482a90b10eee1fb45558bf10efe0b643d2904b0af2175c2f4826104f20b0a2bcc4170b3e16d42bc47a585b2105c3d1c7a30f2f42940ba85b502de071c17d47958eee1fb45f884170052412c3bf82d90f2a42c485287a48f2b1ddc3f68bf100361e5c3bf82d90052412c012908f0cca41ec02890fd0fde431c3ca47a58b6a167c3b88aaa8f47105c3bec2d9214e3f5a3bbc419082e1ddc5fc80211f82437c014904a8eef1df420c8417003e009c3bb47a182ea071c37e479791a6109446c47958ee641f23bfd08313111df6847876d84321db23bbcfc121be412a3b9c4190aed1dc60da8e4a8edf1764765476d882e032a016c581022a00b220fc2df0376107c7d8476b88ca109478e4769830e05ba3b3c41922421d960fa81aa8ec70bd40e88d968ec30d44218475f83722f7a3aec2db20e91d6e168875785ca10523aac01d005221fa182c30508291d4e2708bf48e9f08b4381474d85460dac146474b89be2ff23a4c4e31a150c0e18184148e8f21ec26d887c8e7f006446f473d83f6420239cc41304e11cde39c80250e6d1ce639c89a3003620f239cc021003e1ce239dc84d13591ce600b88608e6f007c00c88428e6b2a0426d8a828e67137c66c4731882e0a2c147838921811cbe26f8cbe8c470bd4311445f89be138c66c445988be11622efc4d50bbd14ee1eb8e1d07950d9647981b513a9026e394826701350abe1ea8f9f0a75027623982ae8133026404e424984860d920ccc473033102a621d80a8825f0924097402f864200ba356c4df0d5919de213867688ab11a422a438d88560e32223c013088d1cb62368e5a8b13002c2c4472b861a3ae2394c38f1ec114761ec851c8e4f10dc7a944038806152a392c1f30df9034610c80d084a3094c7084221840602bc066420b836e167c2da814d02a2067c0ce82210416091c128472388720a32383c707036a06dc47a44c587f20fec2624299836a06ec4ff421f85320a5c10f44bb85be3c9a1f6c3f907f612ea097c3ed025d1c664f381cd13ed1c5e42884db10a5164e4c584db13110da626f899086cf137c4be43659f560f4c2c9436386c60d9c6188365187d0d9e1b3836918511c5674883328a4b0efc20a43f58a520fd429245f3879e17ca389c3f308f90eee36f83bb08291c462f585570bc2165c0db8e4a8e1f0fc41be8413079515de02a85768e1b086402781310d160774385c1fb0105196e32d832e8e1311cc1e082ca8e0f23a40dc89d88e0b014c8004703a15a074471985b081e7382411680f28e032b8c26e8ade865b3a4419646ff95be136c570408f8c2e0b6c04785e10ac23aa237ac46f0de91bf621e816e8723064415983908df7036c37b408582720212311c1d11cea188c6e841138ac21744034826502263eea221c44301211be616582cf00ae0f2237bc001008d) (q (ReplayFast.packedGroup 6 0x3e5c1eb869e85fb0c0417e828906de10521d9c34d075e0cc219dc4151d220dcc19942ff8bd61dba157c43d065e0abc19942a9886a0aa414642d380ae0f0c88e417782ee107a036c06f00da1ab2134c01f003221120b9cda90171052e26f8a48817f005c43b406f82e60bfc134863902961c1403789fb003e2baa037c25708720bfc134846f059643fc05f814b04b601bc77382ed081e0f8a037c2ff087209a414590ff071211bc16580bf04ae0b4c0378757098a07cc1f6406f84b601ba169c2ff02e60b4c3828fa70e6d05ce17f843921fe11bc036817285a70bfc21c90ff08de01b40b982ff087209a47d9828b21fe0e2423782cb05220b5402b80bf0296096c036870505a60af419d80c31e62415a19dc2610baa35c419d83b30792160c5a743c9803e28d41b28e088767160c564433b91e6007c48742d385fe10e4134828b052211bc16582d5017e052c3fa87050fe2435419d82610bae160c82c897684d30b4c03690ff07e20bfc21c87f508de09a40fe83b30a92415a1d9c6bb02b5088e16f822285a701b41698057017e052c87f83f107920f541ed82ff08720a2c14880590fea11541d984c704d10ece1d984bf190e25141bb84f2897f12fc6a681b509e62e2c69f822d1c1209dc2d78aa10b2e02f4104815087672f9c4968bc3076606e41b444f385be0da225fc97f12f625dc48e852f06ee3674704447d89b6323222ac4d304d10f8e21c912687672f9c16f892c86ef06ec0db894485a70bfc23782cf07ae02fc12d82d305d90da6782826086772b2400f89d485e7234426e88cc85a70bfc23782cf04ae09a4245832684d301b417f843908de381c3f78548817f02fc0a5c26902960cc20ccc3b70d9d052e1db83ad05a502fe17f846f017e0b2c03690ff07e21be41ea814b05fe11bc16590ff07e201b43fa85490c4d02fe87f80bf05fe0bcc57e81991d710bce03682ff087211bc0b9c37702e502fe38280bf06760da417182f286d302fc19d806d05fe11bc16590ff07e21be41ea84550d550cee17f843908de0a2c87f838906e21d5c36782ca85a710541b5832e84d30bfc21c846f051643fc1b8832b0e520b2a05fc0bf04d20b4c3fa82ff08720a2c87f86d1033209ca134c2ff087211bc19d82cb075a0a2c87f838904d10cee87f82ff1d720dc47a88729066102fe17f84390e0a02fc14590ff03320bce00f8a0a833310e417083fb0de905ce2a48f78829740bc66640bf85fe11bc16590ff07e210e405f91268177433404ec4e30d7101be218842280db1c1423782ff20ba052c87f8681013a1a5c3f887f71e4a10e4145838904d20ecc16582d507c606647d38439051602542208291093e09d422884290a4614a425f81c51f02089c0e380bb06d201b4130817303421fec03785b50b5e17742b385970c26054424484f312ae284472988aa80df1fec037406d8baa35c40d0806d09c60b944a240bb88820a443cc831b0af202ec13085d50bb2158c26f88c9171600b455040bb888202ec6624269882a0bb41f882ca813b0bfc21c828b21fe0e242378199013a09a47bc82cb0a8a11f204ec2ff08720a2c87f8389029602747928dab0e11027617f843904ae0274107868102964174179833b08720a2c148836909c619ca2dece8104c10da62e483690e6616f435cc4df156116f619c84df174a16f465145c9991a25f46658aa7172217246a44673a05a19cc26d8cc88ce709842ea856309b6322c5529075171d17261a185bd8372426a179c43905fe0a2c87f838908de0b5417982ca87d7138c1b443e589be22aa19dc33b06af350469f433b89be138c6ae431b8b7a0c6c662833b19a10c6e19c9040813b066417f8439051643fc1c48431013a0bce1de847c85cb316c6438bc316c6427c53f42239dfe3faa0a5c2ff087211bc0a582cb077a0ecc145822321fd0a3e26d8a3084cf137c0cdc4e31945052e0a5872d05fe41743fa90ff04ce407c339865c82971cb416a835705fe1fd421c846f0e0a0a2c147837706de1bac3408fc504ce0b8417283e507c602e421c828b051e0324063836f057a052c294417393ea005c449414b888210e4145809505223784104849f04ea089c37486bb0d2613541098db3038e05cc0a582610baa17646b88d930342303c44b8bc302ee053a0a5cc1f18b6228c5e4814b198905ce18d817305e637c41f590ab03350fae3bb8935128220a40a5c1770295066e0a8859b1ae2066c4fa8e5311250bce2e4819b0b6a159c2eb83eb04c2220472989ce82e705cc2e482f307d724bc19b892885e706e41798337179505ce0b981bb036a15e419b8c5e82e71ddc0b981b7066e250218dc0bb00de0a6418d81bb036e443a18dc31b0042249218dc1b900422eaa14cc70711da0a644e6406f8eb21ae43c5878707d601bc18d472d85fe1fd421c828b21fe0e2415382671e4a1cb420a83e50172036c1bc472d881e1cb426982ec8dd70a3c1bb841484cf10e414582670ff10d5e21c87f50fe60bfc237828b06ae099c375435788721fd43f982ff1dba43fc23787f90e120b2c1ea83568ff706e40db89288ff310e41458edd0e520f741b883568fef0bfc21c846f0d2e1fc437583dd05d91fd600090008fe70bfc82e846f017a04947e583e50595052e0db8e6902950aa615484148fe3109412b83268fdf11bc1f690fe8e833bbc2d746bb83da) (ReplayFast.packedGroup 6 0x1d9e01089bc8e8f00843b34629882e2022277c43b08722d6218cc3190e46012c20b86290fea00a440d86a70b5200743a3800d09020d24011876709de06d416081690432038c43dc093008918a618c87231006012c3ac887b052e1fd431486a708760fd4178868d09dd18a614b817909de06d416c8628902306d416c81a486330c64025843d10221a9a43ec17b0c8921ee5ca84db1725204602588030e4610e443d84db0fea2e8c5ca881107d121ee02588030e4610e43fa8b9317420fa40da84ee90bb008c4dc48098b52201e10a8ff69007012c21a84370632202421b8803086a1f7601483188ecf272426d89c689df248426d892287eb1d9c5d1404ba1d613bc02586f107ea009c56043f589b61f72025c04b06332e0c26d8b80809713bc18c86f1204e0fd4023804b09b62172025c01910f5011e3a6800d07c60a9c071804b008d201636e8e9c87eb0fd456047f58fea2daa3fec1dd1d151f7e0dd8df2863343ac18c46ef8dde38b218cd02706321f7c42647f99e7e07ec7e747df903a0c66277831916a62dd43ac87df173a11bc0d38b6a8fbf2dd43ac876516d62e9449182d90f4706d41e984ed034915561d78e9286330c643d188050f461d6427786f10fbe1c8c3fc855510fa11bc3fbc02715791f7e39187f909b61fd485c8b9a8f4713bc3d1876588ce08cc0eb876502dd1e8e3fc84ef0f461bc426d8b810fbb009c55f47a389de1d6412c846708461c8c23d87f50c760b643d1476789b62e821fac4db157d0c6618c884d103a0c6681388070a121c8c2778759094a0fd43ee87df16ea2e745d28b8306322dac829802313910fd639187f9094a13bc3ac87f7034f441c23a80fb1b9608cc40087fd034e0fd43b3487d804e2ada403c72309de1d648138e9f200e201c560885d803221f2403c7f9094a201c883846106e22066883847501f6372c40087fd034e1d9e3b39002900f201c2528e8d173211bc5b348078ff2127c25287f7100311d407d8ff70cf2093a3fbc4a50fed1ffe26f89208c4b2e5c26e8b928aab2df42378b6087d305e42aa8d88867b35cc2eb820a86330b5c10585d70bd235cc1308f09058a0cf41a0831907d218923fec0fb1c5113be27786a790062d7a277c6a709de21321edc7fd07b518f614886fa89df1a9c40e43e382e613bc7df901506e23cec1f143db80220d446cf832f0e1e0db41b983cb1e420f6c136863d05751ff60b983511b3e3c8419783710795102612984088d4f20043ac87230ffa1a9c5ca8ba50ffe137c5c847ff90a2094c5ce80fb0ffe2dac40c8dc08fff05e40db89230c8a0b6c3888ef517460b14113846d1c911a9e27186a689df00347df82a709de0a2a353c8070d4e1a6c3ff47fd8e46200442e88930ffa2e42449c42704a612942d4854d220e2e745308ba316d607340db90b50b5e165c6ee8ba490bb200442e880690ff363c6c4485d8d2a136c00d887a90a3094c2158dba84e30ac4138482985b24292400c801105221365d484dd174920a6400881c903f06cc0a8481d89b613845d348019002206e3fc8b74900320043fe84e310031d644008b5316be2e4440d8b6b1032441a40dcb5f04b211bc5ce8467084620660148025170619945604811836a248a400c8030eb220046e580511022205e01089c09023372c02888110052203601089be90031c8c400880309b620345c7846f16d1200640184671002201a3ffc4db0ffd205630581a0901b2e2c012880d0d362af2408c2330d363aca407d1011b951fde3fa87f708df0b5c38881b708dd20360148b7c88df3b240d2428d88de0a32405c2331d6520260148b5e900f136c0148b808583080c10382090581201621891069007136c5ae480189b609545c784230cca1ffe0128abe8ffb137c5d247fb8aae36223fcc4db16e51fde26d8b9a8feb136c5b447f3854e1fc2250c00b03223a9c0ff84a08fe343f43f7c0090df5184678386111d691b5600786d48f17060c7ae81ed02d91e1e1b6833a8eef01446e5446f88de0a2a3b7d0a905111a6e1ba869b1add1d665c284db170d1ce610d82028e5b3a4436f4449894e13dc22442b185621052394c1b51b211c8e5a984db16a11c6607180468e0f0e4c1c780468313062410d446f86d642a21fbc13b019d053616d81b9029a167c77a85670bd201a407682c486070dd46b783f70db20cba0f2c46903c90a8e2378303059505ce008835104ba09b4153801105460d441b8837504da09fc14186df082a0f6c0b941d38e0e074c0e88c0c8e0f27a40e689f88c9f127c32781d31ffd1be602980591c821c62363c38f0d8d0d66207841106b113fe1d684fe8a6f14dc1fb8d6e850f0d3436e87150776133c14342a386920a8c80a826a8d731ae47cb46f589b628922b7c7230ade35ba375c3dd217d1b460068ebc8d9f0d240cc46bb8d3e1ae620e90f281e704540794697870e1b62340c4c912c119ce1b586dd03320cc2313c62712ee06d45f3462783720ddc49642cd80a6066420a8f21059917760fa8f6e871300341c483870e71035e59188c301ae2a722e4c00d054e09b479082708b073e6c74c42fd88e6014c34f83011fde0fc41e382fd010915266ba8a8c898f01bc7cd44c58b6a159c6ba4085810a07c475d424b839a092a25fc435094911560fd81ff1d09107e1f883f905950f8e27f841487af013c76b8e308793))) (q (q (ReplayFast.packedGroup 6 0xffe2718ba2878f095c0298e05003640e21d4ca5b14ba1c141f48a5e85a311cc40e90a0822300a43b381110fa211cc850806d05a2008447389c5036a0fa41d489c285a31f44389411185a221fc02b83c720ba11cc11a811107fe14aa088c235027a0442449c5ed15cd21fe16887d1004200944cf48798fa2228a41fc01b10f11d9e02b876685a30b443e8887f00ae20fa43fc7d10ece20fe010801b107d1d9e12b87a7000d1c4e010889285a31f4416884df00ae00844e342d18fa2095c3b3800711a61e9c12b8e0510fe0ce440682d105aa09942ea85d91ae2364c010877111cd0b4623982d1059e0fcc0bb871291a71f443d388a389be19ec5b4476784ae001c3d38766912719ec4dd487f8042265a155c2ab1c41207621a90de903700c43e888038f0e2faa3e8c03121b91e1e26d8bec8ea3277c26d89dc8e431fa466546d38782367a14cc4730782193414c46119422136c50944b787823d5434b836f87f63eda14cc0fb0da500c6014867b006105de1b780dd07ed00c60bb8299090600c41e4c4df0042138c52342fd9f36148a14cc177006210d414c82fd00da0f2400d86bd036a0fa427188dc8793006c27188d485fb006c36542e188e61a7c1de83c906023e5c17e82e105110a660bb847305320c041e4869f077a105415582fd05110a660bb841700da00c4308864b1fc60b543c3817900420a6425b83e9221512de4768a01096e27fa308c177086a01b43088751004227d44778721141d1d460108a0c8c2305dc03680310c221d4419c88030042206c3e881b50b3a0fa4806481b940a136c5014803806205dc21a863d89be138c6a94611a1fa00243c38179004a0084401863d036a23e447b861111c918f60bc800907d2290c4d8863d209d200e0048a05134a280c308c63d0c211e1e21a80210ef3137c51c4751804226723a4ca950e47136c54b46fb8036212237cc4df003622e2312c0ed00d10d9626f8966850b25a463a81b51b1105de01880eb89be1d22018c17701d60a1421c84350062014c02c83650b4100c621c84730cf600c43128f9706cb0d9440d462582f2095c16a862512f232247eb81b50b3e159c6ba8aa31c0a193e00d88ca8c4b0d94312863f07d206d400d882e8c7f006c44b462588e61a7c1de83c906021054155828906de173c01283e9036a243a2e7c02515d50d96010836513f500c621a843904ae25d469b8c85036a362401882d51f2e16860108a2a806316d42b38d75153e381412888c70062330a263cd3b09b634e225bc1bb0c7d0a16075874680ff0f042398709054612dc03f40eb878205dc239833306620e1c0758439050903ae0bb84c707820ccc1988387066a11cc7fa87bd0dc6105c0758c7113ee31cc35886fb0c9e31d4636835f18ae007c2268ae70df22252075c4c707820ccc1988387066a1b8c2e786250df60a8c16a864f01d628644788a090b4241da327c6fb07820ccc19883870db219342a28fb681d7072c23983c10dc6131c2e7833306620e1c0748fa10f7a058421f864f06e61bec15187571f6e049425c80ea8df70f0419884731e420f7c38484b70a451be600082b50df5193e0b0843f07820ccc1988387066a11cc7fa800101d20df407e840f083e15148088dcf1f6e0ad4291848d098207c40f780491b6208240128b0f15f2407443345cf88661892263c3c106660cc42398ff500021b8c0748fa10f7a058424f81eb098e1be403c852b0a46373c1ef80eb0c9a173c4fb801f0f0e2b9a2e7c38706be089c0748fa1034216d42eb85cf04062ddc01080c92049173e10482010b9d19361e0833306620e1c23982e3083e1b622e7c387066a0d7c110837d083e0b54132884d12a103ae0e280ea898f11cc1e0849f06660cc41c38285850a0dc416590e10eae03ea0bbc47304ae108c26387510e4605dc4af87230ea21104263817719de109c6558cf310060b96326884c82ef120c40e80e90cf610942138441093e05843278c5b155207ac4fd8c8b128a071416f83770ef221fc17290fd02ee225a172c5cf05c921fe164828b1f4e0a447d78896903b109421381970c4e20740108a31145a282c479864d89da13ac32644c788e6131c3a8c7230ea221fc676880307d206d44af487f890621fc010867b13f521fe241802114560d961b283e890bb25d4426c1b5103b21fc0a84751893e1d443bdcf5506e20f047928473006a43823a8c6710dc61d4401089f68ea3008450c88f10e4306d41f440eb8ca61c843bd80eb0ea1131e1e084a51cce3d54792881d00da160c1ef84c70a45207679283350ce21b8c329802111e227dc5048a1b10130b7c0d247238e4601b42418809103700845174809890601b434d8021004a26c2391c7230e8d200e33d8c6a8e8f33d426d8cf28e471b8c38cc7190042288238cc4db0c53008450f462580422872245c4db18e50fb63ab848b07d917ee87581e7204d13be1408e79054e00341a481230e3207ec2fd41e783ce21340f3881c8633200c31281e79006012c3ac83190e461d1c0f384ef087618a45ab44ef8eb2012c40183190e461d1c0f3824f0466107420b84ef0feb05ac0d581bf100113be4048b5683cf1fd421d84ef0466079c42e47f58fea10fc20e8233049e3fdc0b5820900f206ac29581b3073a05440df859f1b2617a417f9119123d1fd621e86a68e8f0c646e580510e8d) (ReplayFast.packedGroup 6 0x1ac41528e73066a193c33b899d12ca41c468246779b4a0b5414381cd004a19dc26289671216083449787b112c513160da84c505f519de143898909b6265a327ce73066a109c2d4828704b6250c47c8c73022a083405280250af62b9c2b1892f1aee189a152c42704b631a44cf898b0549152601485488c4b06d4312819e8a9300c42fd8719050a058c33b8549084e094c126864f003622cc44b882f1cee0f9c0e681b505de232416d8e7a8a93109c12986951b4a31ac16a895f036a257c1268cf11b1200942da8b0d0ace064c2a4467799be1a5415244ed8b6a167c3b842e5931a136c4c74163805213b433b816300621af4172468980361a2235ec01b097e0584012886e8cef058c1428637803623a2276c16309d9189e26d8d0089db006c244c8b90703136c45d435598e6136c63a416385ca0a1438c816306aa435c7d382ad1fe20bbc146877707010a3621a828d1d3a0ebc1ef86e505f90e0621a825518b6331c4a981b5039a39ec16d8dbd19890d5647781638e321ddc172871906aa10d486b8fa7055a3fc41858163051a0dac74e83af07be090628290e1083211620b1cfa705de10d401885fb050a09041f3862702c617ac31890bd0585090621a8509128a0f9c16c868d190e429431883770b3e18647b8856902a218dc27683811aee09021aac0310bf60b941428719004a0d542198747094a194c244816305fe19444b141639b26155c0b1435580621c6414282e5004a0d5433b86510f6919de2fd84899286122485b8c7286ab1c6401885fb050a31ac6788b0d039a064c546895f06aa0b640da84c48ca3204476389b889132b9c0c9897a85cb00c414282e5054b006c01282a487cb390c32f8d18854b0a9445f42e58e321ddc14280310e321af433b82e50866435c66f84a519c6071432882e919ce257407d82df0f0a13a40d242e5806217ec14288b705ca3454012891685cb095421a8dbd0a12073448181b51b1200942da85af07ca159c2eb861305ca0b7c1119079091209946ba8381022f045c2f9490392da009474f890c916f00c43fdcce90e5f136c67346bd98f231a474f802515d119de65c8ca91d3e25021f2cd1319c63a7c58f428593461c6414286bd0052006c01283e5209a19dc81d43e58326412433b83e48df30094450819315f11af601885fb0e321be41d189b9004a41bc1d189b90326006c35e46f98036009482290370327002406d819310f50a160148284878f006c45b42858e5e0f1c4d182850df211b47ef89bc8df3268c1e3872f13760a1401885fb07461be44de8e7705de138c1638903003617ac0db87fb11b926f6271801b115926ee1f386f98df20a1638c828521ae11b47ef8f84850b00c42fd83a3032e117c34a8da505aa0b142f584e30aae0a146834941804a2bec34a8b0a8e5f0f1c01885fb134600a4397801b206d1cbe4a0898b0d2a1cba4c5cca904a6109c6d2824d12ba0b5467281b51aea391c6c443c7806217ec4d183c700520e8c4dc89bb0672430c271836507ce262a4ddc3a3120226e688c85e10bd6165c4d9c5570ee10f1e01480310bf60f1c3f149ad8062411a1e3c9ad07ce40f419c909f078d26b654583390b3a083467349a38e321ddc133499f99be16a4545499d99e21b9c549499799ea1b9c54b498999e61b9c54a47418e820bea425c01b109525f64fb89fb1d3e26924bdca7b14fe146452647ff8fa21ffa3bcc779145521762f68c850c56082442e433d866e0cf22f2c2530bc91c6601080310e3217ec4ac83c90ffd25ce3898c6292b318ac2c3821492af33b411b8d3692832a2c34a8a8692631bd4513492f801a10ac1d98481102f0d2419d47198052006c38c48079ade0dd41dc832f1fa20fda38cc0210e2e201c40b802101d21c6409d892e900f201c40b8931001a096407480311e1524c6010881701d224840bb892f804a24a2496ca3b09b628e2494c9b509b626ca491ca4109b628fa490ca1f123f136c51041779ade0dd41d783b9065e05dc1af491d885616a248bcce50a322c82437c519101621bc432846f10c5244e45b851910e10a96458851910d10a1e21a82a51d3a0d2414349038036236a47cca7b0d2a29e2473c8e7190523d61a88e9c91e3335426d8cd691df32d426d8cb2800b001480a88ef000904ee6b784f1077204ea278c37509e123be2308371082923b602d90fc91d342ec46648e789b63202469c4df11bd228e018887890ff10ac325487989c6137c697483f82f234d240ec46d1fbd09ae215826a903708dc68f48178792203601087ff851e28ca3e8c4e309be291a3d3c1db03551c4e26d8c648e0b008447943ff8fc625b2120c2410be50f9e12a83e6878f137c69343a98fda1a4c690435585f6257a018c3550dc600c2088cbcf09b62f42018c02900620d54088806e806300c401089d086ab00c4088881b0ece2d3a018c3a906aa0ea4371803102220ea433d8b63123a11cc1e381b50e0a20745c683e917110f1e0148b7887531d9c1d48031022200a41e38021137e01be037877a878f009455d43a980521d9c0188111102e0f046b7880c85a33d54384836d06e61d5a088c7670fa2410c08883550052044416887d1080e0b8441f42d182220b441aac2570f4e377a168c7d10ffe00a408887d110f206d416883c7075206d46a7907707d2167c2eb83ff06aa1c1416a8e4f16d9)) (q (ReplayFast.packedGroup 6 0x6d427685990b363bd42b3857f00360b042d28d71044e085c0b28205038e082416e872101aa43343f9867f1195035608a80630142023406a862f0c3e232a16ec9b905b218920d4cd3712ae34ec21c897509da136c2bc90af20fd053e04b8746824300c409085fb12b200c409085fb012e00cc14e81cd0c5637ac104821710ba05e40b285a30b2e053a090c1a902f20b7409041959ade0ebc40b412185f606a40028719073e0f5c1d481210eee1f62090c01b0e320f5c3bb817901d2191408a812115de218c0ca8ae5085613ba0cad0b715e5048638c877702f2127c019816106ea35bc197839d075e0cd42808121026e0f9c0ca86e1113e1c7438d840309f21c7a1f3c28112e50f5e3bb87d90eee0f5c1f2caf309b62bd21ebc77706ea19946b7832f0b520e7419a813712e50ea63bb8734873f1ddc1aa42fb835205e416e829d8e32025c3bb90d08353001404b80330e321ddc14e82fb06ca073401981a9073e294c00d886d122219442628aff05b613bc2158b32873f244432888f515fd06a6019828d1ade0ebc1ce8375039a06d40d482ef05121b1c19d428d851a261a1b2ccf909b633da17dc7190066025c0028777053a07346768b2905f62a7c00d88c712ea131416a82d905b6330c43f8d3485f733b40e6897505f616d42eb801b118e1fcc3f88cc305223dca14ecc8515da31b41ba8d6f065e0e7419a801b128e2264140813718b9001604b871900620a741b28777073e00142fd804f0036256458d8cdf117e43f41524005812e1c64018800519d20f94696400580360ea401883d7000a0f9c4b884390d3624321f3d0770b3e163c1e38375067b136c591400587ce2c84528833d0aaa00121f3c69b06ea35bc21c832f075e2a6c1a5833a87af00c439743c786660cbc1ce83351b16182c2ce43a9812e1c640188cdf1a2a43241f2439f98f231a45748c7f08721a6a1b2c29d00621c643bb88e702f20b760e687b7042e05942d185a70b2e35c440a814e853b025c01880330e322c746708d110eee1a6c1ba8c7b083a348c1978335003625bc46081b5050232ec0d282df09b60ea2122c4e311a5025e0128096839325844c082451306043e12a8326812f00a438c8777012e043c13380eb03920a6e26f84e3168d072638c803107ce07241f581b520ee13b41f4859b09c6006c16085e91ae20b1c16282fb05de0b540e385730cfe2372146c4db13090726019863c8347105c73c41639926136c648410f812e0f1c38c89ad006200cc849801b0fc606d41f49037054e1cac354409788be043c1eb8365012e068c1f5409787ae025c01887e281df091411b4097806200cc19c80970e3206d414680ef0bf618ac152820916421ebc2f740ef836a0ce40358115213e1674104820d0406081410b822702c605e483b849d0b32167c148829b053a16942b3858f0e5605947ea8d751b1603bc40981c905ba0e7c2b841638fda058a1b2c3d7135a068c1b243e7873a0e8c2fd82351bd10f5e1e3910f0672025c019871900620b641328d7b0bb20e8c6c985fb0c560a94104866915d90f1e01888e6821f043c22f41a385b213b44dc85d70651043e00d88a3078e0fac019871905b20f5c027862b021e082435090fd0de6068c44e43d789be00c42fd83a31372066a1e3c8a312021c6401883c70bf6013c152810f14990f1e1d189b91b6d0cf643490fd16150a361f4909282c7206c670403382c617b40b18959006502ce6ef80b30cad0a1632b83e10d89093686b82ad051900ce019824d02c61c640278250849b00cc1268284866f0094435424d8e32058c02785e5084e094c315824d054a082400d8337004a208219bc84d004a21c2142c71902c6013c01985e50c7e006c019871902c6013c2f286ca80670a1401989bd1da500ce14281630e3200c4019801b009e225c45f810f105d00ce00d8032841704c41eb4033878e00a40b18719066e013c07485091bd6043c1f3833d086a00cc3cd8831106a42bc105433d8f3a22e43cf833d11690f9e1f3882a866f22541f3862b1136209c10482d70376227419b8df2878f00c481b432986520992087c1b5046a0b64087428580520a140b18719009e0f1c87e819307fe009448543ff809e43f411a84d1195631ac16c83fe89a318ac0c9804f21fa082401586f905b213440da89b9065237ca268c02515cd0f1e14281630e320f1c268871902c60a94012890e89a31c640b182a509a2009448444d18e32058c152803109a20ce4012890b1f4e0f9c177866f1cc9134638c8163054a009447d43c7854a0f1c268802515f913461528235009e0b642e783ff836a043e4dc84ed073a159c755810e878f0f1c152862b0412009457c8ae521ae213458143c7854a18ac10482d9078e0ce46f98025036a06ec57783e711250f1e0128a4f149a435c4268a54850b00c438c816300520a12152c23502110a16027828521fa1a92142c62b04120a141ff8209054a435c1f383c718f2213468a43c7878e13444268cbc89a306d419c8df3109a0b7c69243c798b231f419c82df0fbd0a961048ca919be31a419c81b5109a37cc2f78ce505aa0b7c1488ce30ed607d4268428594fa2a2c47e90d7109a2a6a0b1c7190eee00a40b184270a921ac42d48031050e0a142fd82a50c9e0f1c0e6801b10b220ac17d85af0b2e41cc45c464f80362252152c287084e) (ReplayFast.packedGroup 6 0x12fc1f0824307ce136c2378c2287cf136c62343e190160f821f2c01f13950f8600f89e28487007c4f84061848601821ecc3490db10f5e1ba856e80ff01fc79243cd887a42e21e3c3750a6d0eee0f7873c806b103c01a43b586921b721c5c4690eb5026e1c7809a85c70fc42a141e585c6079218cc2590a99098e12c8006847711ec31d421788ee1ef20b3c147000902961068343014904162708c4880fb01f411d843d0de20f84082801f09c228ea082c4e1166d02a626d8c5280fb01f40548104817f138460b40a9857e10d40548167042e02fa085c10b04c60a7627089de84c7007c0d4c4e115a1059e21a80cb20120eec15740bf857e14640b38319017e0c9c0d49007076906a62709007035102fe21a82bf0a32096400f80bf1e7a0bbc7ce83cd06620cd414e8af704c62c241508b3f05ae35cc6bc838a853b38e42f085d1053a35cc1e340bf886a007c15f851904b20a4415680bf074e0a746c083c789c22cf41508af4853b13845834167886a032c1578f4306e240240b3841507623c5450384e11409059e00f82af06e20afc28c829d02ce0c9e4db84e113690a7618a8f3c82cf0abc21a80cb1e860dc480482bf0a320a4420a83b11e2a241c5788ae505ea1a3203ec07d02ce08ee62284e1188507265de84e11775059e03e8105857e1464380801f053900ce7588032811f309c2708c2480fb0afc21e86f100fa0c6404781051596007c4eb4105887a1bc4157810b015204141778f11038e08ec1578371057e0c52082c43d019602a4157837106d60a2c73b84151e4200d4082850502cd04161b583a7087a096408285050391042e4f0801f15a50416082810a8393135c212846303ea116a082c22d074e10f40cb82bf08f21a4c227845102de071c0f68f17047216d423f85e917ee3d3c4ec408f857e01f418c843d0de209d40478105093e0f8419382ef1c7217ac38885571c1206d40e4432780fa0afc18c8105087a1bc404783e104b20a2c1eb82a7078e0f6485c877f064d0f8659c801f14790f6621e83c7217228dc00f8b3287af10f4082828b00fa0afc18c808f055e0dac37883d908121b7c1eb839d045a0f8400f873a87c324447178b3287b3023c157836b05790f1e506801f15fd041603e82bf0632023c0cb81051e7a3e741e68331087a0abc1b586f1078e011c476835e820b01f415f8319011e0f8421e82af06e20dac0cb82bf078e0a9c082841507b23c8401a8462878f10f437883c687c307f439243d983da1da201ac3d9006a0cc2047c43d019602a4157836b011e0eee282816704fe08ec25a8e96847709fc21e86fd0476114c2568dc68477188425e4167887a0a2c0b3845108ae371c257816e82cf10f411d8e0702ce106422d408f855e0dc415f8315011d0e7e77a81b7036a1e62047c43d04ea3e9c378808f073e007c1dac01910a90e7e5a484db1695098e5a2801f1489023e378822d074e023c3b184e1136a06a600c8852811f023c4d88019109d023e15f801f002e244a03ec07d0ea60e7c73b808e8343138426d8c04823b2b4400c88868217273c5e68bd103a21432047c43d01960abc7a1837106d61bc41458fa7052210541d88331066a0f840868227031205bc0e381a10b6a175c1318ac50032220203ec43d0de2023c08e807d008e0f1a03ec2af04fe10f41b8836b0de20afc12c81a906120ec4749833102460cd41f0810b1dc61bdc03e83bb064e42e44088980835306a4157411d811e10f4157836b051604741da82bc878f0f1c27083d79672006446b43c7966e006446a43bb95fe006445243b5855e0ea61b582fb87760ec436f411d887a032c157837106d61bc420a83b11d260cc41f0810b00021da40f89032820b10c423c8dc6811f10f406582af1e860dc41b586f1064a0e7c1458e771f4e0a4408e841507623c841988505066a00d41f0810d044e0624746816f038e07cc0f681a108b6118c2da85d704c60bec0828a1505ea023a082c10505ea138450942fb96060064454410585f60ea4082827715110ea60db852f0f110e7e1578371057e3a3418a408f915e256c0478cd285f7284466a870319b10b9600f909c850b21d400b89b4823b096420a83b1023a000414242dd9d12219214ec9f309c227c208ec11d1e3d0a160038e630215085e7378e7703530dc418a41659fd62b320a7c4db179d0486002880281df1c1c03a828881ab1b1c15d4005804a0012059c0b30509025e59a84db166d00ce38882c4800b00a40028121012e1c6401980d502ca03bc48a872b1c861b1c402890881df059438c814f08de03bc48a41658e32053c0b081b504360b020a7c77707c9049e26d8af281ab00cc34d84390e320dd4197819501aa0b9432888f081ab0dd41978195066a1a6c21c8d6f0eee31844a4839d026d00ce01980b1962e018e26d8b14806702c401987b502f2256401885fb0e32194483b81b5029a13b42cc82c11dea006c2b3858f0b4a085c1138165040a071c104848900c61554342833a80c706d406a8115078e16740318fc901920cd404683311e5e020c1d78e1b0ded0356542892f152100ce019836481630e7c38c40978242025c38c8031029e095406a85fb1bbe06a43158235009e04c46f48de7076a02c409340d58e320014090829d029e025c06a81a9965a0c34398823681ab025c01981a9219e05e438c809720ee))))) (q (q (q (ReplayFast.packedGroup 6 0x24c409d8047015e0c0c1c7813b015e10bc1818013008e057c240807307ae035c00c88c481af011c226813b015e10bc00983030902057c03983d7035e16a40238255046e202c0f581770eb23e8409484db1a56035c0e986da815f02bc023826984d2138428c4269889a34ca057c13b015e0b742508268815f0084057417788c2107425740af82ee10e405780470d361aa20bbc0af02ee011c3054177815e011c61b843d0d3605da057c0af08721a6c33b40af8d26011c057863d02ef04ec0238255087a0abc065820f1f36054c35786fd038e07b40bb800b003e21a44868afb163a2c7c574829f044505de0ad815704021faa057c13b06ea02bc75f8177100d04ee09d866907fa011c51383fd008e1bd21fec13b0cd20ff40238be3008e2f841fec13b0cd20ff4023854702ce182a2a3c04707fa059c22643fd8276011c33483fd17c2151a1fec13b0cd2011c13a83fd186e197c15746698ce61efc19943fd8cd2011c1fe868d0cd3011c3344693808e1132334c43d0de219a22a3c04717c50ff62708c388277151c09d858e827b3e841fe83c31ade04f2317c4db17f9151e010862f0276113a080d0970202151a342c3c300ae3fd2317c13b087a1bc4317801f0b4518be21e86f10c5d19fe0eb8f48827704ec037c32500dd182e699851989ba34ba226c4e10d490e3e19e8b24827719fc09d804706ea0abc5d8802113a504ee33f8375055e011c305867f06ea0abc023813b12b21a4c270838e827719fc1ba82af008e04ec1c7c021186d04ee33f8375055e011c35080470cfe14641ba82af0d0a0cbc19a8167186604ec0b380471116113461a413b82760e3a35ecbe509c22f8a352c4db1a6119fe023867f13a6007c563467f808e19fc35286a90c17182c51484dd14491aa600f8b248d4b19fc02386a50c16138451446a58cfe011c34686a189c21a4e0108c388d1b011c0b3863c8d0b30740b384e1198119fe0238275055e19fc513865f803e197a33fc0470dea19de0238669803e0cf2330d1070eca08cc3f5465b872a116a32bc3df05f9193e61b863d89b630d2305c71913d106be0c081ae8adf15bc10340c38f56030a2b7cf4302190fde36a8213082e080c30586af03da3c021f1cbff09c23002154c0730e710a1e33083511b3e3f2c32d41a386a2068c1f140478c7a15bc02383751d7e0a1a023c047055224a2057c3751d7e35bc1dc83f7065e1994057463f885e16a2023c025008d182e109800f0fb6080a143cfa106ea19941438d6f019e0cbc36a83af06bf01dc1af40af801e02bc0af43d784aa0a9c30f8ee3000d0e3e1ba832f20160e3c1eb82888a87150c305450d89b61432181c66506ea004c1408303090118f62b7804702ce0aa43a8463b95a2136c56745798412207a2b7c2a90af20aa42b744f186ea35bc067832f00ee3b8480584f105c518be00f85368c4b009429b46218342300c26e8c068c23137466e460b99ba17be26e8cd88b9f318c26e8c668b4f140465284db194d140627084dd194513e66af84db1ac10f9627084f8855300840234243882610441b582a883bf138443b40978032227a03ec01911b5011e121843d01961a6c2d38047030205bc0f8807d0016025c81940478b4e077c12182af06e20dac02384671d22105401a90e0812f0abc1b8836b0aaa105203ec243087a1a6c04b8500808f169c121843d03be0abc1b8869b103201f41f285cf003e025c02386110bde136c502846f13bd17be21e89dd2172280a2e7c9290b9e136c5688b430ae62bd22e7cb41159e2bcc2b9c1b70c45025e00f857280fb090c21e869b00fa24b400f8096884b0064456430989ba2ad20efc243087a01f412a85a70a9a109472b8431087a0abc1b5900f09a6077c184816f006a3c843e645a7848610f434d858f003e169629b85a3969613745a3458f8ade15e652584dd148d15ce00c8716850b14dc14245718032214c2b7c4db09c229222a4c1df0ed10f9621e869b1246007c1f2454389b6138466d453789b613845a4450d89c22aca280c929050a005c1ff44f989ba3572244cc9b09c23262121c44f0912090c14384ef984a135e26d8c2289a3136c62744bf89b6309225acc17093b136c60a4489893a113c12a848904860dd420e84af1f42033c03b832f04b60afc80580ad015e3fdc02d44af878a3afc11a8f9b0a5512b64f784db13e1127621c84898d36090e37f8243003e136c4f7447f87ce3122230c9591d7e083c172445789b6223a1e3c375065e35bc77083db05020f1a229c4e118a5114626e84db18a9113e0548c5509ba3142054c4e1015111061188eb2860716a41a483030889109618c8461076a3a721ffc4db10e50a1e1ba866505023afc2d4880680fb01f416e828687c33afc172c3c5046a03ec3d442dd885210d40c2900902de14140f9845a850f01f425084350d361cda05fc0bf183109a674f8736834f0b6486c407d888201f41f090071d3e069c13489a1002e217a134c1a7200e0b920d3d007057e0a1c74f826907fe069c1e682dc834f09a425f90071d3e10d41928275034e434c4be43ff897e3a7c1f2cb3d09b62cea134d007057e0a1c1ff83e5055e0dc425f9007086a206413443ff897e007c49143e5879a006400f884687c3110403e84bf057e0a1c74f83e115ae2b74561880b08de2b521f0c3e5057e110403e82871d3e) (q (ReplayFast.packedGroup 6 0x9da03ec09700fa1c447c740a9865e0d2417d407b80f6023e00a8f1280f700cc002843d055e1d341b886df082a0ebc0e940359bf209ac000827f010900ce02380050cd21724153834d069242a41da8288802b011c00286690b5209440d181731b3e10ac02782850a7500160238005086a090c34e8371002a0144019829f085211041204033800a10d434e87cf06e200d400a80ed00f600cc026c127055500d600282870066013401a808f186d00d6002828709420054026844103ce095421a82a1006600d405480c3004a2b4452b8919027a2cf2061cbbb127e29dc09e8c4881532c1c0128c24806b09540028435002a011c028869d0f9e0dc412186631c0a1414042827f08b210640ec85cd210100560028015006a011c019843501c6395418182aa806b077c01a4015815200540b08f12802b038c002828700660b7407180330556011c07180a9002a00141438ebd03ce00cc15687c9023a062c0618af483170b6404b87a30e7d053e26e88e281c702a400284a1009a3c4a054c005008e10d434e87cf0aaa053c126408f804a2c92002c033008e00143bb808f015204a4181844e800b00cc0718005024f009400d8874800b001407180470066062c15540e381c6001205ec30915610016019800505060c0a002c0bd000a00cc19e812705990cf605e800500660c9c08e87c90ca20b72193c89f00322bd216ec8c500322c9205ec033000a02f416682dd060700942d142dd80660a0e0b38282859b011c5dd8c17127e31443288c370dc61142002c033055a00cc66c8bd1017a309400286108187030c52b42ad884a2c1a155cae100322242141c02515a100ce01982830556006c1ff42ab804a00ca154c777089d0a7e0c5804680670a0c023803303161bfc00c84568507038c0194241810a09fc2828458806b011c21a869d0f9e00d41b88429048608dc1d7845504821f9413f8085011200040f686b481c7011c005826307ee038c141832f01df402c36380ee8507011c1418e1481c7011c00583f70d3a0dac071818d10f5077e12a858b046e05da0c5c43d1ca904f66bb85690c6103b61ae8663042901ee21a804700a2078c3748fcf225e1c2a019c033011e01ec054c04700a2098c3bb8333065e1a741ea841d0aee133c1e582890a2a3bdc171407b806602a403d80470eee03b203dc033011e011c3bb80a902c211040f3807b027a13840128ad2827b011c0478777027a1384155413d89c2011c12a80511c0a1ddc0128a59123642dc5a440a98066011c3bb81290151023e0238051060211dc31c8577027901ee019807b008e1ddc0c5407b808e00cc3bb807b0cfe113a03dc04700661ddc047807b06660cbc34e82e31dc210742bb407b808e00cc3bb807b0253011c21e81e30dd23f3c3fc8fc903ea448a047c04700661ddc0478047087a061c7e740ed803600940ef4033806603b4312816702510936331821b034308e410340ed806603b40d081d38d6e006429b41a1808e10d434e87cf0aaa3c4c0a7c435019606240ee86fc81db03b4019812989b62b3c00c888481db00cc02380ed0dc6049c22740c3887a030a076c0ed006604a40a787c70ca20cf20a7c03301da04a426d80191186194441a41298fce136c00c88aa824f011c1808f9281db049c01984db00322272019c03301da053c09484db03a504a609481670342138412681b50556204416c833507a60cc4104839d040a089c2db424d804a246a0d0c167053d04a6094804681db00cc076814f049a0a7c0d081b505520b7c23781a509c20cd4197833106d60664155c025164d0aa62708025167d0a7e270802515ed093626d816703a70094567414f8066053c0c5c4e1004a2c220a7c167029d03b6019834f02ce1f52019c04700663fc4126844f009b0ab47d38ff1086a011c065818b0e4e43a470b804c8067011c01980ed0253014c23481d281db02f431e80bd01da135c0948651038b136c5dc4129817a1272076c0bd0f8900ce0238033017a18f405fc6e3089d01ee2708c268067095415f80bd0066381403d82ab05b204a417f829f0ad2155c0768d7503ce25647598227033e02fa076ca6b08de298a03dc2bf0552079c4ac808e80670afc05e8047009e079c01981c50e560a4415482ab05b209842ea85d70ac635c4166829f00f635d42de80ed033e29aa166cc1109da2eda154cc0918422eb449a8a6d0eba159c27641c5857e079c17481c509b2135c15582d902520bfc2b4829f1aea1e0c53884c914e50a7e0dc81bb175504a66088651176d02f6023843d016900ce15f804708620a7c05e872b08720a440948e93073a00cc03d82aa806730246108033175902f615f8431053e135c15583e7089e011c02780010aaa03ec05e8129083a19e4103822700f2148c1ce8e2f093902f62aa8125017a0aa45bb42ab926624e42378924853f011c21e8dc71f2204a42aa847883a7011c180860103a50a1e0238243086a0c04879837105990a16008828683a71a7c09ec3b7010904ee0c68d9482531f3c34e40d788d2437a061c2d90efa1e84262407b85b235fc88c404d80f60132023c047027a19a409d80c306ea19946b780cf065e1b541d6835e8187035c2c7801f0186008437f40d780de011a061c04700da04ec3bd80c301ae15c419340d78276011c03680c30ef6007c14240af85120edc1554047808e) (ReplayFast.packedGroup 6 0x78c21e8f630906011c11886f10506138c0258c9f1926253444f887d1931012e12180ef087a120c37882830096236c00c8b3c80971f2412180ef087a120c0f2808100960bbc099428389c60b720f1c0ef1ec603743a540ef81de078c0288da3048503be155829d21a20a743a38027053a2cbc14e80ef1c3e383c113820905061ca400e882e85570a74155843b0de2009c59742ad9a86132469c42ab853a1d1a01dc2f1007613b214ec29d01d50a8623681fd09790a7614e8266853f383c80c9124853b4374271829d1c3e383c113820909be1ca44c8429d89be009c5a3428985ae1bba143cf751e1e3b420f2c2db20b217a48024131877a04c20e2c1e503f20e320d6c0dd17d1062e21d840881df03bc5e9416580a2078c0e28165050e10740c581ac850f05940e2805107763f3a079c1b501e5090e3568d4a846310dc3fe41c98cb611720d4c43b00a60c1c0f4808703f605ba0c3c42d0386125a0b9c005027b04f45ee40dd823a001424f80dd17ba001409ec4db17b504d61188e1e826710f47f48133224d04a61d391190b22362a085c0dd00ae042c3bb802313b5049e37383da82170f8c06ec05701ba1ddc0b9805701ba1ddc085824e81bb03740b980dd00ae04f414381870269042e10c813c81bb037415f81a901de015c08582430252079c1cc85e10ba2009c562801d10be241416c8e2d024e43b4565412980ae0714093410b80ae05940e440dd81ba04a435e80570bba042c143c1d7224904a602b81290d7905960288164838b078c2bb9123083a07d47e741a980ae06a43bb813d00ae08cc3bb8e1f02e506a60d481c50279074e10a835c838b06a407781a302e506a602b80510bca1d5402b805102ca06a20c9c2591bfd04a623b80590252078c8958e3f031707dc840412983c644ac0fa912481df015c077818b049e04a40138ac882530864094418b81de015c01387770316138c5dd802113bd062e1198e1f2069059610c81e31c7a449420e8f44825304845d9405783a6015c2384111886e1bc202bc05700461d4202bc057023a07140888127025206a40b2802715890596013890505b23b442f085eb0ba2155c7168acb0e4e10dc25281c702c9044602b82bf023a0714088818b050607244ac81e70052249416c8ed10bc2179c2b085d10b1a38b45da819314c61d745db826b073a362c1138285842a0812141c2190f4909fe188808884d7119c199833105fa09461ef901a8223071408840579b6a094402b817284a3015c08e86e30353090c01381a88487009c56941df87860cc4199838706fa0fe41c140579b6a090c08e826b00ae3e84128827f03bd094612882818432383c364821483bf008c4f0405780ae0b4c79a86f103be09fe011829c84d7090c08e86e3039209640298e050499090e121801d1105094601880231395090e08e82430eaa1bc410c8e0f05a63e840668fd31e4a0682126c2190985090e371824103421d520e4c0290391068610c81a0848309641e180b30661077e0148bbc83b300043768eba83a718bc5ff41c5838a00a405641c5823a068c013863a8347383c3b681958b5208520c5c01d0d8105ce0118027134104f60118029139504d6011801d108104c6029830521b504a600e802710bd049e014905e823b437440140ef81de13842718bee81df301c2728bec81db0d2438a40dd9b6a037405640e389b62eea06ec03101ba038c26d8c0681c700c460240dd89ba138460140c388d2014c1828757059d02be8288bb2815b07145dd40a99076007c42b409b8fc225fa04bc4751e8d023e0028953079a25da040c03b20b101f600288cc80670b6421e803280eb06d416c8fda80df0bd47b8404d977210b46234047801a0a9c00282551fce3cf41fc8389000e0de404080751eb2032430f403b8bd2185a01ac4c90ebd00ce3cb877c800b011c0028375065e00cc18086b900fa026c1444033800a0dd4197804704aa00ec01a803b000a1a6c21a8375065e0ccc019806e807700141ba8333065e0f540198047050200ec026407d800a0dd402383010d7602bc35c406f878e0b8c770403b800a0dd402382551bbe14cc06e803b0edd0136770813509e100d6098804f015a1b82019c0470eee01bc019803502ce36d4026807d0036231203ec06f006600d40b38db5009a136c00d88c2806b00141ba806f00660abc3274033806600d4026807d000a0dd4197833506660e7409b808f09b6006c41b408f803620d203ec00506ea0cbc19a8333073a0abc09b87ba806b00cc01a807d000a059c1ba832f066a0ccc1ce81370fad01f60028375065e0abc19a8333073a01f409b87b880fb2ee403dc651127900d601a816708e100d60028375055e12d2019c00506ea0cbc0ca82af006600d4344804d808e00141ba832f032a199412a800b000e1b540774035800a0dd4157832f032a13ba019c4ef02ce044200aceb121c5001600280470eee00cc00a85a28067011c00287770a6e00560238005002a1ddc01a401582520aba002c005002a06bc019804d002a01f403d853680fb0014217801309020d24396407b800a00542178013090206bc1a486df1d2200d6012844e802b00cc002866900f60b740028015075202a200ac08f000a19a40f3807b008e00cc00a843d055e1d341b886df076a3cec3e4811d073a3a4401a807d15ea295c5a58b47045a))) (q (ReplayFast.packedGroup 6 0x2f628680bc832f00147b240fd800a03f2052c027014905de12c8176832b042c5ec4059828e0162019c03300e105fe0dc831e82e7137c6aa40ab81561d42080c2351d6d03667f58d9b0d0d02c60bf80d9082902b61a5865c815701c401080ac811f042c047407180b21d44038802300b205ca038c11d00b3090402c810100b2163c0ca805900e210ec378892880e3090412c8059032a3e840388197016202ac49440b180e206541208fa10346016400283c11e4a11cc05880fd05960cd447281a5134d01c61208059032a068c7d081e7037e08840eb801d00e206c44d28281108901c60eb81df049e01c410c8d9305fe26ba0d8c46700f206c20efc9a50222077a0dfc9ab037e27e2110c9a7037e27d20f3c3c10cf602c44d241d7800a27dc4d481bf8432093a0d8c24f046619840b58794834701640ca8241034624a20cac24100b2009c09ac005124104064ac858e81f305d41cf40ab8432383c066821500b602aa058c6f1083a06fc31640758a2e08ba02cc02300b101c603c82cc80b3090402c843b0de2001400f80b080c70abc101405980c601c407c805904820014683800518ea01d44b4406380e2018c02c8241000a007c09a810105ea341a09ac005026a2c5a080c24103620afc00281e71c7217842cb8b1703ae0a7a038c063048201c400f8005020101c60318241000a068402c801f00c603e412080050556075c14f859f0bd2138433e896a80c703e4120805912b23e84031801f000a2c5c10c8e0f002e085436488ba80c700140ca801f00c631c4328896480c7096c03186f11c3e18b420e822700e21d8c1ce81bf8662088417e4071832a01c2031c00500c5065603c8005049e08cc23a82cd0cc20e942cf8d9302d60e742f482ff03563d3c0df8cfc81f3090400f80f90329040608082191c1e081c104822709c231dc394896a8203001415540f981f2090400282e3048203e400f81008507001465a41b1800a343a0d0c4e11a1103e6120801f01f2065600282dd196903e61208005003e03e465881a3162503e602c8241000a0afc4ac8fa10626007c0ca81a1002e03e43518281114103e600b81d105ea0afc07c8203040e032c1048227083a1d8c856839d0b6216bc199833105fa187430483350a5a12ac0d884f709e906c600281a3162903e6002821910ce1a3c587828301f22c540b581b08343001457381a318ad065603c8005049e3fdc3308219082e065457c4071800a122a02cc241000a0a6400f805905de33a202cc00500e2016416986f1162d01660388059053a00146878b171706383c116896904121ca2038c00500e20b4c37882aa80e30b3c14781a100e10a3e167828e853b001463a4299853209044ac8fa1003e0c14181829c860b007c002872f0607096c00283c11e4a11cc33d8f5505fa0cd41108f6512162b9c20f81a5836a0b540d2422187be0864110901a859b093c7fb8661046611d40b582cc85330904002801f053232d4120800505bb068c58b4059800a016458b42998532007c120800505c60904080c00503460aaa038c00516262c640808fa1157208b43a7807105b90b3e00280590557138458c4299803e090400282cf053232a40d18b0a8533001414c8c5712a22be40da82aa85f7137463942ef89c233aa171c4e1196d0b7629f82390ee90a3e002828e859f01e41278661046611d43fa42cd8af206aa163c43b0de10a76674843d0de22c9202cc477043201640eb8f4502d90a3e2708c768483090414e80231466008c14742af840e0824113905a853b0a7412042ab84320b0214ec0230fa10a6e27184e511c5090612087fe85131c843f4873285071bc44288b0b16262c3c2b98b108483079421e86f10482007c5974241803e0a6a0f2c0eb0e8d078e16d8dac83bf27f4500828913fd06b61a684b683371a0c7f686868267007441e40ef89c2340206ec2df03a200d205acdef05fd029600f80191091025e1d380f2811f03745ec404b822a0292023c24103bd00ce12180ef087a120c04b804708f6119c02588511b8e432c0478787212a1e64019847c811f03bc121843d0906025c023804b08ce371c865885108f62fac645808f1991012e121804708ce03bc23d8097087a21446e3804b08be437426f819b011f00cc3cc408185b21e62023c047048603bc21e8483012e020405a8133190e344c6628033011d04ce0408047016a090c0778f63012e04cc6448c5b012e10f42418c7905ae0ddc4a288290c323dd41188c84826702d40408047048603bc21e848321960f3439040b5810203bc7b181ac810302040778243012e1a44077804b03c6011c0408ccf00661eb2040c0ef087a02d404080ef087a090c04b86f109c60c9a040c0ef03c6011c02584e3079a1cca025c24301de10f42418878808f012c0778243012e4344077804b048608c421e8483008e0794099808111921bc400c8b2a810306dc12180ef087a120c0238f6320b238ec2b38283118e20bc46582db0102019c01a82ef011a071c7978fe88507090c0778f63087a41642f481b71c76131c0bd8e4d0fa6166c1138d710c1e42d40e386fd03f63e64177830b01020b1c2a58979073a121429341e58266012c12180ef1ec610f42418d131a2a025c63c80471a3222fc1188d110992112c0bd8e4d0522166479e860d0c3a0bbc22441339006012e12180ef012e) (q (ReplayFast.packedGroup 6 0x3fc3158f0d02aa1c841748081055e00844cd42af8f02433c0dc802114590ab60128636854b099c868426f90f2432a11bc23704de0aba143c01b048909be005815e84970b6c1434237846e21e41258237055e138c01a80eb04de027426f8ba51aba394466c424b846e0abc00580eb04aa377c1e440eb805203aa11bc237054a0abc0128035023e092c53f8c79190e32144a28b6319120b6c08a84c9005231ac13784d905d21d0a125c035054a047c11b8025055e08241258035058a32e4137802919bd092e012803504960b4c867826f059a136417482cf022a0b647c5874306860ab418d424b95422a7c551824b11fd08de07f823705bb0094169c0290e8d0a9607f8deb004a00d40b0821b054a2032157c01b048a0aba166cb891716092c5c642af855e03fc11b802500360b32167ccc3198a254c663824b18b50b3644b88c9117e231c417824b11950b163ac8d171a262a64162896c855f00940a142838ee61622140c42d0b1109be3258e7907ba0baa10bc40d04dd07067008506834b43d40d2419980360cda0abc2571bfe055a083c5132109017e005842f054e39e402f8393020d050e0148ed4826f137c88640ff804a090a07bc3591c3a09ca027cf691ed609ca012c035004a0b2c020c2351db60f1475f80ff1ed2013c2b7402b8a0a39ac07b4025806a0584015842f002612041a48137008200ac009842f026e06b4014815f0412120419a8005006a050c5c08c73152a259c6738d87003600942bd88b9162a158c497875d19fd050e0028029005604dc01a801b09b6070445d4137805200ac009842f02be08242408335000a00d410b8199026e0a045c08d0d152a259c6738cff1b0e0e9c16d8142842f00a40158013085e057c1048481066a001401a82cf170231cc6868a9512ce08b46c68021074e287c87a8ce68333066424041e789b62daa020c2330eee01047d080fb1fb20cac2c484451d6503d620a8515061e151407a41db802610bc0f341c1802610bc2408349069a070419d81228383004c217818d039506663678216826f10bc0e0846b088e1252015c02b033211d46e58233000204da0ccc005005200ac12c8199001615d43148259001615d4002802109ba288a0ccc029033104de02081bd0356076c40040419fc207bc020402b80560014014835480cb13744a7402b800a1f74166800b000a00d4014802b19662a544b380651a1a04dc67386e30c5104de0028035152a259c094813b19fd04a617f80a38ad21d72032c22d0252339c87a8628805700d40028029059a0b3c79187490056001401080650dc6247a032c00509b633a2015c283068600d401582d3022a0b6409b802104ca3994012839d0baa176419982af0ac616047358f2100ca028c3a2831d06fd0b4e00287b2859f00a4140413b885a070c09d42cd80520b34014801b000a0e020ccc199059b006c00288b88333001426e8198859700a414f4281800a0a02162c34321110aee68484dd1a0903d60f080f501110a0e26d828285670cc48088196855f404c19942ab91c2138446f414f89b6053a14fc005053b0a0468684e11a150a0626d84dd1a1d092e0dc82db0495082e00581910072072c0fb902283f3002c0c88039056607dc02441df85aa35d20d6c64d035a3c92086c52b0806043206fc0011e69010e186820a806b084c02185c10069010e021800504b2003c01a8575034900d601a80431d8a003c11c82591bbe077a056c0df082602b20e5cfa502b5068e234868482af00a40fc411383462dda021c243006b05840ab80351eaa010c79a403582ae19ec007815721ea003c36a842d0852055c1098281004200a414e8ec5044e1de401a84df11e628b416f8112806b287c47b8a3f00da0b7c0e5803514850a060ab801b0d9a0d1c0108492834743ec6d8415784e2055c01486d5085a003c0b082131d8a161c1018b77044e006c1408005116220ac45a88950c0a3a8c7174157853e00a436a842d0836105c00782131d8a080c3158b77044e006c0d18081004a001c02d82ab01b6063470a8157052206cc13085d51ae216cc0cf82c515d60e8c55b42ab8c0a0aac26f88d91cfe22e2155c8c9112e20bc089c1b9210a044c2d7429f8052048414e800511dd068e0d18d1709c634ba0d1c16109be136c10982030c56006c0d188ce853b04843f4873302421c82147c5d70bd20a3a05bc4730b05010e36a8213016e010c10141cb8396441214ccfeb0aae0bfa147c2d90cda4462140c2130c56068c101427184663b12136c1c10841068e00781a316ed0976010884a81030b5c04041f98042285a09ec1c302b5049e0fc845a8243049c0b381210b5210bc002824f0d82007409e424f9b3e0ee42aa83510da60044138424180220d4c7da4131881e04c2110c1cd21c9048609381670dae43740904131882204c20f3c1c30d69075e2df8dcd1b09066600d88bc824f077c12185a9085606642138011024e075c1298dde83bf00842c741278332090c1a8832f06620fc40088127076209c20ccc2430cb213fc1a883310022197403b819883af09741a880050022075c1b68d9f0a760aec13641d7800a367c387825c838b00a401290f082e713940b941a5804206920dfc539038906c60da809a81630044058414b829628d20d2c0290df5068e06d821a802b096c00a40618a9e01820a4c0050291) (ReplayFast.packedGroup 6 0xa9a028c051127a0a6c141888e85370a8c327829b16ba17b462982ab05490a6e61182d905360aae002801d185d0a6e6118c3d14de4312141c93d00a229d41418b5d022a0a6c12c811f14de0d6c333429b85062d74005805105360a04623429b98460a8c3278575095a008c6178005187a29bc861405180a2098e61780f7800a035a028c01301ee008c1318051095903de07b826d804612b207bcc3d00260a8c028826d01ee0a6a151cc5108a60a8c3388c3c854f30bc00282a589ca30f2151c67b05371394629428b835a113a0dfc4ff037d0a1e83381b70b590546106815084df00340a8425d83723dd20d5c25904a609540d541f185e239f201fc1f1007d08de3d5823684af08643c541c9887a06140e48eae82930af40a44251a02e10f47c98315082238647c141f380e61ffa0e4c1f3039106967948206826b04d4715818303da449209ac183046e38ac10981a480ff01cc3e88a3080e7001c2c7405b9eaa0dcc2398239000a11ec168807f062d001e003807104a1001e12880070aa209740038257000a04cc0c18e2b046e037c7d280731e49001e0038135004e24a2003c25704de38ac0a982590016001c0c18fa500b63afc064878a84df0014490801d0e2d09767d080d284af001449080270eda24a2099c0a5026626a2089c6d50f56044a069c6bf04321e2c0694251895a08e60128718846f060c87b4233835201c209ec42d030204f2110c42d0da905ce0b98c0a83f30cec1b680ec81a7033476680d283bf1c3403841cd829e15320dec6e3000601c2089c00f0426044a02cc14700b21b8c0194031804a00c20ddc02313ca27a44758999216e27ba0d8c33104a20cca0d5c35b06f629bc1b18674834b07dc8184199885a070c71540ed81da0cba03fc25b04ae3c9406f86e31e6a3d541e0838700fe105c0cc8ec107da1c24151803d0a6a148c259846303ee07d402480231085066637181a480ff0c6403f82c90332069601189ec83331ac4036825b063201fc15a83c101be1d5c16885450a46123426081f103de0124013886082cb05940384179883a105c2584151836a05442ce859f066a159c0ef827282e700945e0816718ed0586011801d13de223c004857482af2cc40aac4df006d053e21d8155004a053a0aac155021204720aac43b029f035c21d84df0297136c61f41379862136c617412189b629da06bcc5109c630f204dc3c1000a0ccc792838706fa103c1b7407d8046007c56c40438376092a01bc4e318a1006e0aa81030296040c0aa801b029e00dc0b384e509c6010c03683011f4e01f40da8d6707d2355a021c4e309ca059c03e84ed0bae17a469982d90652446201bc10302aa006c0a7810302aa001402183011f4e026c0da812101ae0a2c148805321ea13b401b85d7010e09840e382df107e1d0204dc167000a026a021c10302aa010c0da812102ce001427688291a3504860b38005086a10e481583e92051010e081800502aa059c1b3401b8206055400d814f0086059c0b040438086052a03ec167026d010e153872b02ce04dc0da869509be13940b3817307d2359200dc10302aa006c0b380050d56010c002869500fa168411081790e821c1203ec0050242003434a816704aa00942038ddf0bf6066403e81571a7a2a7c04b8d10833300140d8407d82f2059c1f48ef5045a351a00dc10302aa006c0b3800511a2137403e4161800a1aaa021c0430295055e00289530d2a25d20a5c167000a052a0a7c01b02ce00140a74043800a059c3958043054e1aaa021c00502ce010c09086aa80870014036801b117e00140368167004a20bc42d88d1012e17ec021819882ab040c01280050239053e14d82f28297053c010814a829f008426e84e51461050e1038e35047104260b382428187014c06183ad0715040e081802502ce042426d802917b50426012816700522f72081c029053903fe0a782aa81d735d42878d86813b119c77e408189a6061a012c1550276009202fc013085a374c129800702063ddc0674035846a0424137402581fe020433d802504ce08dc012c157006a02740ab815501d612840a1800b09b2017c01a802506b602040b084e309be117c6b18d531aba0ce40e684c921ea07ac3c8415782aa03ac250850302860094005803500be0d6c0408161004235140e6872121ea07ac3bc8a311466266c27e879281d703ac012808102ae055614382ac80bf050c04080ff004a00d40b0842f14d205540fc805f087d055604080ff02aa0b841e480ff01020554170802504b9055604080130349050e0d5800b0286055404041ab850e050e040806d004a050c0abc00b02ad050e012808100da050a0aac02104ae37fc3e8408181fe020423a82331d6e3b0c23a82330356203c10281550f4d03de23a82331d6e094c217801301ee37042a581ab88ea08cc75b84b9037a06aa11bc02521a1020611b8081054a1284075420b8852082a152c287046d09be10d8dea846f020415684a105b904062198429031e177c26a839508b9020601282a5004a020413740a3846a3b0c0804081846e00d404080a3055e138c26f809d174a39446ae42af850e002c78683c8814708dc040842f08bd020611b842f082e009401a82ad01021c8486682af06360d0c5c782d3219e028c31842afa04e0d5c6b985d50ac61d748674081801600d4012842f06b6)))) (q (q (ReplayFast.packedGroup 6 0x74444405b8042009423382591dce10ec27740218266027401081530042016c0998005003600a45e0405b82720084055809d000a2ebc05f828f0161008609c809d0266059c0a2805b0042193c02484db0ca2305a010c0050dc6008202dc09d027205140b380490266001426d8c31182e194400e864f017e016a0a2c09d02ce13ba09cc145027204cc00d892683570014053414582ce04e63dd809d80e204e403c843b03d21da404e413980e21b8c09c8417036e06ac0a281f5042a07f46e1855505cd06de37181ff03ee1f2c6e141ab806a01c40ee91250fca04e421d86e3000a022407e83f30621069e36382b4827301c40ee86f1006a01c4371800502de0a840fd81a7027209fa0d3c5151eae022204ec43b1c8a07a4150809d0a8a069c163823300e2065c72283af0a3607d40fe8dfc834f04cc0d38167003611c20d3c0050092136c618801d1121064e0998193089d050e061836d0dc604cc0a18219089e1b8c16541938036169a0bbcd510d0623520b2c82d1e6a20e20abc62719fd030e1db80c2817f02fc3274021804207142564153975a006c5df414f803619442378938826f001438780fc826703d401480f501ee059c14f40f781ea009405587770c4103be0778d0281eb03dc0a980f4821f01dc805410d92c61a044b240f782ca03d60aa8b31000a04dc01182a90959036e84882c2815b10a40e440a3806a028a040c4650101002600480ac80fb11cc0de4021804201f2067c03507c100b62b4802c818b00940b3810a814b04cc035c06b0046029400b88668163012426d80b1003a04ec44840b189b624fc5dd802309da12b43bb8c1680ab137c02a40a789b630c2020c4db112100d601a8851008210ec0bb803300df004c09e40358bda08d401a8ec50b0e01bc01a8587046a3b14019815680df006c0b3848e80bf136c60b40358c5600d42168214806b18ac01a8214809f3d2c24d403588ce013c1ad823500be00d472b80031b8e0314281813b06f614d472e80e1057204341cd8524806b017c0128467009e1d9c327804914de06ac01a81cd095a137c60f893700de30ea02fc467009e0094705815680a30ae41cd404f846a0f140d88528808310ac02785a90081013e428842b04a618ac6f5823508ce073433c8535009e014421f80b1077e017a028c04f0022119c3158deb046a10ac12981cd0cf214d41208051082a017e295810d08060fec10d80a7019d013e3158deb08ce08d42158253039a19e43b382150026036c0278491021a01440ad869900be1aba06dc21704e60f5474740d7804a055205bca7709b600e2046c41d1ca901ee00e882480a3374c292404d89b6012606b8039809a00e4626804900f63102024c005185e01546118297009a014460a808d16ba01245dc8023003a12b4447800b127a43d43278f730baa158c36a813b14ea1d74623404d800a30bc02a8c2300922ee401c8c4d00a2305420b8419009a10a4620829700460074256888f001624f40c981b904460b7c3278369038e172c73e408d800a30bc0248bb90556223c0058ebd04d9015606b80550556223a03dc6b1089d015606b8005185e01545ae86d104d9015602a864f0516035a02ac0d700922ee431f8a75085e0154623801300a230540af848104120cd40d3405580922ee4009842f04a600e4626846500aa30bc773814f089e0ecc2408349004603d42564055807231340248bb9085e043a024c00d00a230540aa844f187a0014617801d111e009c0118adf095a24bc3718c2300f6193a006c051182a311c0db80f7185e055461e844f07c203ec5ae800d0c9e0a2c7928c23127a0cd4404400d80a2305401c8c4d089e11b40db846f1846009c56f801d111e003402a8373009214a41988227069a3bd415882c102ea3a1a024c39d075e012202ac051182a11bc611832f06660d341ce83b90093179415887ef14ea3b3c49e403b836a0b0201cc0d7006f0014617801d127a223c2278039184600146178051182a00dc5dc849f00762b7c328864f00f20f0423986e30a46016c07d403b800a009c6174039800a30bc01b8bb900a20a2c01c864f182a009c56f893d036a0124629892f0076311a024c3991afa382201cc44f16ba00dc4ac80d6806f00e432781d7111e002c01b8c3d0092064c2564049889e00e43278037187a0f040eb80f7185e11cc02a8c23093e01ac00f8adf00b63d547928657016d00e61388055184600e416c893c807303dc61782f100160154611844f0586178c2f085db0ac217447168c41032200e40d9893d00ce02340228049072e0a44738825f004e0d8419a8adf065a036c537405584c600744478275002610bc227849f00a2305436b8a75006e30f40d6815f02ee1204327820916ba0cd402a8c47034f24f40b0c1b905b603aa02ac09d072210fa028c16116ba17b462982a702c22d742f68c53054a01440b08b5d00aa096400e888f1c0a074a0b0c0f7185e058461e8023095a13943bb8c5282c3069c15180f7185e01445dc825902c20aa40dd41a7834e09c644781d78556035a0d3c0d7001a094c0028c2f0aea09b2028c0511f7a084c1388c53034e075c15241a780a224f41388c531f7a2d74151864f1846069c16c85e10ba20a0444786d51ece10a4620428180a23ef45ae893d04e2314c151864f1846069c2f085d11baa0a046208c4720d2) (q (ReplayFast.packedGroup 6 0xd665284e1194500be00782df005e0cd413285d50b6604cc0038b69006a0964202807f0166019a01ac133073a0f0c88c8c80805f003c00381330a0204cc6528edb16d1003e16f80070372003c01780690ace186434383cf0b6a3fac8428247047e05fc1d08530805f003c19a82df000e0c940a083d1005e066c06c86870c2a186430d861d0ace175c2ab8ea904c2421414a8293047a091c01380230052024413c827b0ad6156c2ca85b90b8604b40ea8331073a00d403a84a6806b154c25185ff0c0d00be1e881b905be00d41248fab067e192400e855b005e098427985d50046158c32a8ea8805f3eac32484990ab619042fc859505be00740dc8293052e018401784bb1d52159c2b085b50c321784011802704f209ec84284870c2e091c26683ab025a128c2fe402f837200bc2d780230c261954243402f805e3faa01ac1b905be013c7548035090e186c2ab8106809f159c2da8106806b153c1e8814105be0c8c01a868304c20a5428990850b62155c30e8027004609e413d8091043e15ac2ad85110a16165430384ab07de073c09640358baa35c4083400f83720b7c13290990baa158c6b8860f1d5201a484286870646144c7d586490ab6008c00e8090800f003c027800700fa06e416f801d09b6027c13290990baa158c3078ea900d21a1c1918fab004600d4324409f809e001c03e84db003a0b7c0dc800f064a0cd4198832f073a0d8404f85bd04c2174c2ea85db0ac6183c13e8ea90d0e008c18e80910ada3eaa04fc4db003a0b7c0dc829505260a5c052861b0c6a1a1c6d083cf016a15942b3857d0b1a16d4842822b045217cc29881150c82191c32180f1027e008c01385950ab2161409780c109f6027c11280a08183087406080a0816b35d408b8068814b06e42b48ea91aea01a408c834500460e142fb407d809e001c00d804d00fa0294003409b8012026a052c4db0012009c59d407d809e03a401dc2190de210ec055803b0215001e05285b500fa030c0048023000e0a3c3718d28814b01f405280b5009e03a400480d3036a02ac5fd40d39c4e067a03ec0a5016a013c05e804f003a0b7c06180a5016a002406985b50bae0a3c716817700fa2312069ce272109030e00780c3003a238a061c04f001e002405280b51ac202f609986f10432095c21d806300ad02d600780b5004e2d2a05ac0a5009e03a40048027167a008c03986e3164a19440948ad10226295a052c04f0012006c052864f0ca231245dd81b902520bfc53b85571cb23b12052c04f003601be058844e809f00a409984b500b6096c004813300de013c64780b118fa16ac05280db05e20b1c64a404f80b6013c058c6e3012f008c003404f8266013c04b84db00cd013e037802901d204cc70782090156013c33580b5211502ae06981811f420774892406f822201ba052c0090266009c577406f812e136c03740978266009c57a406f8266019e0138af2809f042c1638baa801f003c0998500801f003c00483e4801f08b419281b905be42142da85af0aae159c2eb86131faa019c0348d7520d21a0c13082650d0e3684243832107a20a5419a852f065e0cc41a28361073a17dc2fa85f10abe12643018655099a0bdc095854107dd0026007800900de006c227804f0332007407f4009801e01bc00d844f009e01c4004846900a63fd40a18085804e1692004c085009e04cc02b800909c2003c26d899300de006c22782690ca2150c48e804b804e09342d24009810a013c0998057001e01bc00d844f00e200242a1891d037e02f4134804b09ba264404b85fb0da2077c830404b801e01bc00d844f009e35a44ca8277044e009c10382190b490026042804f0266015c007806f0036113c03880a51ad2265432884ed04d215fc23481a300a62ea47fa801d0096030c00480fe814b0214027813300ae003c037801b089e01c426e89910ca209a423481a300a62e947fa801d073a030c07f80f30013002405e4085801e01bc00d844f04b211940c58085087608442118543035208ec13486510c41027609b84ce80ef01dc072408f89b62d7a042c21100e102060998c9e80df003c02dc1330b4d013e007829e806b156c048402d8266001417d81728043001406a400f801e10ac2d48021035a00d42fd88510266001410a8203009e3f24016818b00e2383c0b5808f00b60fe4044808b01260004037906101020074013882102a2218a040c01d0d6501be2d4800500de2c5400c88b880df001439187b3026600140a8889500322b9a02dc0050d2e065c18881d90901013e076800e805b003c21585a9004208541d981f90e71008601081db001d00860078013085612041a48715001e21440108005087e004c21584810656070c040840b0dd6111c79c81ef07f61302010c06f001f119c01a800504b20084110805b001e0844135813d03860f041dc802d0002147470f8084805b10b4027400f80420884007805b08ce09647738025006a02740248121005a0b5416c864f078209ac0d88178805b01241a1826509b61a9c2ec802d1121027601080250092008401287b880b704ec010400f801e008404e80050156016c01a8221056604f41e083b90002021618880850149003e2338021013a016c21680b101be003c1358e1f0386147402740b1813a04f401040ab813a0664010409d804200940028c1b0276) (ReplayFast.packedGroup 6 0x1c008801b002a00bc0068013085e001c002802100e60a7406780ab026a01aa010c02f00420032017c005000e0d940178011003600d401b80110036001c0d54035807600d40ba8011001a001c0048133000a194c14e81ad00f21ed402185af0c263dd416d87fa8087067c0ce8227038e3adc20e816e80770024002800702ad00d60048005000e055c003800d005e001414e81ad006a136c5ed89670c8a339a01acbdd12d21914674402f800e001468284db1a0d00360178011000e0024002803500e601c40068cad195e32c465a8951037213843118cb700ce32a2006c005005e0044003803500e601c4004803b12ca04344b1896903a213844b58067001a257201dc005005e001c01a807300e200ec15d8005019e02ac00f8b1280770014017803500e2001c0398011001200ec02180cf0156007c588404380120014077403b83a2001406e829919f23384270806719f500d60178011000e001401a8cb11a0e25940d08009000a33f437180cf19ca2dfc3288129032a2a4c0558112806b001c00288ef007600bc0088007000a010c01a80470dc60a72023c007000a1fea01ac009000a0a3c16c85b50c3200d467d825d1a0500d63288009000a033c0238bd7006a02ac45a80191621011e06782d90ca200140dc82ff210a3dd42b4822717aa2dec3ae8ec5151d010e004800512c625ac37180cf12ba11bc4958035015620ac00c890a8077001c284829e805f00440038027800a006c00acc2d035600da008c133000a001c1aa400d85ae12a2003c007001a025a003c02f001a01c400380110c7e150a008c0070a8600bc0068071002610bc2408349026a039c008821901a203340d28e128023169400c80fe801b00bc00680150042012c12c80111bbe43d41ed4021802600d487a842f002612041a6800900420bac76f4015805e003400a800900f2009c085803b082e1fac11381dd01f205ba01dc02f001a06b4067802702160054002803b04321f94021800103ba022c07e83b90621010e0178015001a009c08580090076086403c80fb04b2120402181ef02d2108c02382010a4e0ee41ec4047819e1f94102852103f603f40444043801a00bc0048481069201e407d81dd02de10747488522807700241038203044e082403187290b25009e00480fb002610bc046815f030219e4345400d800e00342f784e1001b00bc0068015000e014c0858047001200ec6698027017a2c2201dc0590076002402180271601010e013890915f6010c57f4047a0c6002410c8e0f040e0824113905b008d00ee10c8207044e383c104870d0012416c01d895480a700bc01a80530e1a02aa029c00720c5011e00e88a6806b002c0c1823704ae1eac0e58213024500be0298047005e001c0048035002a136c22780bf184a312431f8013085e057c05b820909020cd40678b5f02c21eea029c047005e001c01a800d002a12b40e882f909b63094227813303d600240028013085e06b42408313069a14f43c781c109ce1e32023c02f006a011c027c00909b63122023c02f008e193c01a84db001a00bc0858c43008624fa023c02f00dd00e60128048806b0124017c01b0029003600a800d1ac613746b3801b189e033c4c7803b004e2d0a006c007002a00bc085800909b6138400d8d65019e00344c6803b004e2d02017c8f10012004c217863f09020cd401784db09c235645568d6502be033c0d6820907ea34ac0b0898c805f004c2178481066a18fc0048d5b1ac62abc26e8d67035a057c0678d2d04122e8c0b0898e802b04cc00a802f00ae00d401c8c9d09b6327a01cc0250266011c02f8038808f002409985a7035a060420581b3008e136c64b8c810496252a023c00902663264641824b129900d6003813318c604cc389402f800e0054099802f006a051c038800909b6169c040894d19321b8c0218c82806b00240998c9d192e318c4a58043190206b42d3402f805e00e40b38133006900be099802f008e00a4136402f9826059c0174047801204cc02380291822010c05f40479266059c03240158266058a003c015000e0a3200ac047000e018400e8023004e01cc0348015057e1b8c029804f0f860afc05e883709c20592027c061003602fa00ac01b052e002403a804f0c9e00540f8407584b6243433781f0809f02f4386804f0156208a034c01b127620cc05e891480cf033c055809a80c304cc3ec404f8432018a023c0070012164a003c25b001204cc003800f009e0184038810b008e17ec38680671a3a19446474067801e096c004813300ce32542d586ef18f9019e00780090ca2009c58f404780120014371804700ce2e7a030c04f001e001c004806101561fda033c4e117390186067800f00120f9400484f8809f00a400780070012013c03080cf1895018600780090209013e004813316ca006c5ad400f800e0b7c007804f0372019c26e806104ca42642ea84cb0ac635c475480691fd6421473a823d039e08bc00e84430b8d019e027801b0372003c16f800709ba018413285d50ac635c40348feb210a08f4123822f0b8a16ec01181d480c306e416f84e906820d0c06c86870c32186c2b3855700d2421411e82470aba046a027c04f00c20f1402d4061801e001c09981e6809f003c003813303ce0024099833305ca169a017c4dd1941003e0038133001e2da40178c810aa2))) (q (q (ReplayFast.packedGroup 5 0x21c200912e805300141444027802a035c0028021804a052c01c4015800a0472009c01b0023004400280f5021203da008c267000a4342007c155000a2cc2006c00503c9002e006810302aa00340058244801b040c006800511d100360028b310017001401980078016060c0038257007e40c2003c0050066084c11b4005801a001c002823900b5003600d8005801a001c002804909b609b461840098a060142003c009000e00940998471000e059c02d80098036001e0068007009e0122003c133001a12d400680490022038c00680bf001a113c00882bf002617ec006800f0092001c26d881d001224fc4488c4302f60532004c00f001a012400884db057e004c2fd813300120a1c49f824f05b6005453b84e909d603aa009c00d00250056319861b1b2626ca009c0cf089d00460038101001a00440058013085e1b54240834d0126063481881f9089d004e00380110026084c0f0800b0126063470a80452062043c01e80c70111004e008800b000a05f400981a71c29004e217815e80230044009842f02be04cc0048011002610bc0068049000a082400a85a9017e12043dd8335016e033c020808f1b0e15ec00e856318161d746154015801a113a008c00d001200140078c2b003a2232007c00d009212fc0068049001a0014053800d001e1ee2006c00d000e10ec37880cf010a0034067829e801b001c21d86f10fca004411980711c8a07a4006809d03f60222006c007002201c40f48e45001a10ec37887e5001209642a680150a92155403b870b03120494000876101710056003846d0876004403886f11e6e15140cb851f0509004672b8006801b001c21d80ca800f001c0088015001a04cc0c980c50092017c0068193018a002423f8021001a064c062864f004e0bc40088207044e078c49f800d032603140264027801a064c06284d10091008601080310595008622780b1001900460138009005604cc008801b001a042c0b385cf0f82003c244401180420afc008800d017e008c0394021801a00a4015800d00220084008802b09de0044327800d004e042c004814e80570034013810b026600ac00d81670b4d00ae0068027021600440248007084e16a4099844f035a033c2fd8121096a083400e84db112209bc49f40278022001c00480250852009c07d801302be063c015815b024e107433c844e804f0044012800708521b5427780270322002c10581cb0192043a013c00d0012007403d800f111900860048133182230240078932802300440034015886e032a006c007001a0046008823100e1004600380051f120614015911f1e82102c36382b6801b009c0164007800a) (ReplayFast.packedGroup 3 0x9c01480050486001436180070032008c239800300da095421e820f06b607cc10c876701763ab407081490302047c10084130dfa0bb404a81ed0132005c02e40239cae02b41284019800e08641f58005105e0064487401f800200540118026802f001400f801701520ce44354023830205c4004c00d004607ca000c015004e00040ee818102d90006002802d00561b0c003835b0402086407081dd030239140b786fd083a44b400482431d5a028c33c813d0a6a000484081ff030e105409882e6805b0774757402b805600b40c08158805b105c72a402b800a00ac3158242805707740fb81f51caa105c0ae80010106)) (q (ReplayFast.packedGroup 1 0x140194001828e004400280010006001c00d80ae800f000c0128055000a0084001c003001a00740054003800a06bc01940018002002400f8001002a) (ReplayFast.packedGroup 0 0x9800f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23470 : (runProg 6 (evenMask 217) (s23470,get4 s23470 0) p23470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6653 := (m.poolC false [51, 53] [15] 0 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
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
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h70 h73 h88 h89 h104 h122 h123
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u24 := (R u88 Z1201 88)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u95 := (R u96 (R u88 Z1645 88) 96)
  have u94 := (R u96 (R u88 Z1649 88) 96)
  have u92 := (R u96 (R u88 Z1652 88) 96)
  have u80 := (R u96 (R u88 Z1655 88) 96)
  have u128 := (R u96 (R u88 Z1656 88) 96)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s23470 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6557 u122 122),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u89 Z1281 89),Z7114,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2436 112),Z7563,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3756⟩,⟨⟨Z342,Z6796,Z342,Z342⟩,⟨Z1797,(R Z7235 u122 122),Z1797,Z1797⟩,⟨Z2750,(R Z7664 u122 122),Z2750,Z2750⟩,Z4742⟩,⟨⟨Z658,(R (R Z6914 u70 70) u122 122),Z658,Z658⟩,⟨Z2016,Z7357,Z2016,Z2016⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z7789 u123 123),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,Z5059⟩,⟨⟨(R u88 Z1016 88),(R Z7022 u70 70),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u48 Z2253 48),(R Z7458 u122 122),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3420,Z5474⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R Z6715 u70 70),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1424 32),(R Z7143 u123 123),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u113 Z2516 113),Z7592,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3824⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z6839,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1844,Z7273,Z1844,Z1844⟩,⟨Z2795,Z7684,Z2795,Z2795⟩,Z4767⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R (R Z6943 u70 70) u122 122),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R u48 Z2048 48),Z7373,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3151,(R Z7805 u122 122),Z3151,Z3151⟩,Z5088⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z7054,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2312,(R Z7483 u122 122),Z2312,Z2312⟩,Z3496,(R Z6029 u70 70)⟩⟩,⟨⟨⟨Z186,Z6734,Z186,Z186⟩,⟨(R u32 Z1532 32),(R Z7165 u123 123),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2628,(R Z7620 u122 122),Z2628,Z2628⟩,Z3873⟩,⟨⟨Z518,Z6857,Z518,Z518⟩,⟨Z1873,(R Z7305 u123 123),Z1873,Z1873⟩,⟨Z2837,Z7747,Z2837,Z2837⟩,Z4906⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6972 u70 70),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2153,(R Z7392 u122 122),Z2153,Z2153⟩,⟨Z3225,(R Z7825 u123 123),Z3225,Z3225⟩,Z5158⟩,⟨⟨Z1128,Z7075,Z1128,Z1128⟩,⟨Z2338,Z7503,Z2338,Z2338⟩,Z3568,Z6153⟩⟩,⟨⟨⟨Z267,Z6766,Z267,Z267⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7200 u123 123),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2679,Z7648,Z2679,Z2679⟩,Z4124⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z6882 u122 122),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1955,(R Z7330 u123 123),Z1955,Z1955⟩,⟨(R u57 (R u49 Z2904 49) 57),Z7770,(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩,Z4927⟩,⟨⟨Z936,(R Z7003 u70 70),Z936,Z936⟩,⟨Z2189,Z7425,Z2189,Z2189⟩,⟨Z3372,(R Z7848 u123 123),Z3372,Z3372⟩,Z5225⟩,⟨⟨(R u88 Z1184 88),Z7094,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u112 Z2387 112),(R Z7543 u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3661,Z6361⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z6585,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1307,Z7128,Z1307,Z1307⟩,⟨(R u48 Z2467 48),Z7568,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3761⟩,⟨⟨(R Z351 u67 67),Z6808,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R Z1813 u67 67),Z7252,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7669,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z4749⟩,⟨⟨(R Z665 u73 73),(R Z6922 u70 70),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z2020,Z7361,Z2020,Z2020⟩,⟨Z3105,Z7793,Z3105,Z3105⟩,Z5065⟩,⟨⟨(R u88 Z1022 88),(R (R Z7028 u70 70) u122 122),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u112 Z2273 112),Z7468,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3443,Z5486⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R Z6721 u70 70),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1474,Z7151,Z1474,Z1474⟩,⟨(R u113 Z2552 113),Z7598,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3829⟩,⟨⟨Z498,Z6844,Z498,Z498⟩,⟨Z1852,(R Z7280 u122 122),Z1852,Z1852⟩,⟨(R (R Z2810 u51 51) u53 53),Z7733,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4771⟩,⟨⟨Z735,(R Z6949 u70 70),Z735,Z735⟩,⟨(R u57 Z2089 57),Z7377,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3156 u121 121),(R Z7810 u123 123),(R Z3156 u121 121),(R Z3156 u121 121)⟩,Z5095⟩,⟨⟨(R Z1089 u81 81),Z7059,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z2318,(R Z7488 u123 123),Z2318,Z2318⟩,Z3510,(R Z6061 u70 70)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z6739,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1582 32),(R Z7171 u122 122),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7625 u123 123),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3877⟩,⟨⟨Z548,Z6864,Z548,Z548⟩,⟨Z1901,Z7313,Z1901,Z1901⟩,⟨Z2841,(R Z7751 u122 122),Z2841,Z2841⟩,Z4911⟩,⟨⟨Z894,(R Z6978 u70 70),Z894,Z894⟩,⟨Z2164,(R Z7396 u122 122),Z2164,Z2164⟩,⟨(R (R (R Z3260 u95 95) u123 123) u128 128),(R (R Z7830 u122 122) u123 123),(R (R (R Z3260 u95 95) u123 123) u128 128),(R (R (R Z3260 u95 95) u123 123) u128 128)⟩,Z5198⟩,⟨⟨Z1159,(R Z7080 u123 123),Z1159,Z1159⟩,⟨Z2344,Z7524,Z2344,Z2344⟩,Z3613,Z6197⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z6771,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1750,(R Z7212 u122 122),Z1750,Z1750⟩,⟨(R u113 Z2713 113),Z7652,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4168⟩,⟨⟨Z618,(R Z6887 u70 70),Z618,Z618⟩,⟨(R (R Z1973 u70 70) u104 104),Z7335,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u57 Z2952 57),(R Z7774 u123 123),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4932⟩,⟨⟨Z971,(R (R Z7007 u70 70) u123 123),Z971,Z971⟩,⟨Z2209,(R Z7431 u122 122),Z2209,Z2209⟩,⟨Z3380,(R (R Z7852 u122 122) u123 123),Z3380,Z3380⟩,Z5238⟩,⟨⟨Z1193,Z7099,Z1193,Z1193⟩,⟨(R u48 Z2403 48),Z7548,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3668,Z6409⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z6613,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1330 u25 25),(R Z7134 u122 122),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2473 112),Z7573,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3799⟩,⟨⟨(R Z378 u24 24),(R Z6816 u123 123),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1818,Z7260,Z1818,Z1818⟩,⟨Z2780,(R Z7675 u122 122),Z2780,Z2780⟩,Z4757⟩,⟨⟨(R Z670 u73 73),(R Z6926 u70 70),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R Z2024 u104 104),Z7365,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3111 57),Z7797,(R u57 Z3111 57),(R u57 Z3111 57)⟩,Z5070⟩,⟨⟨Z1031,(R (R (R Z7034 u70 70) u122 122) u123 123),Z1031,Z1031⟩,⟨(R u112 Z2280 112),(R Z7472 u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3449,Z5568⟩⟩,⟨⟨⟨Z160,(R Z6726 u70 70),Z160,Z160⟩,⟨(R u89 Z1509 89),(R Z7155 u122 122),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R Z2574 u122 122),(R Z7603 u123 123),(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3842⟩,⟨⟨Z502,Z6848,Z502,Z502⟩,⟨Z1859,(R (R Z7290 u122 122) u123 123),Z1859,Z1859⟩,⟨Z2818,Z7737,Z2818,Z2818⟩,Z4777⟩,⟨⟨Z761,(R (R Z6957 u70 70) u123 123),Z761,Z761⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z7381 u123 123),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3181,(R Z7816 u122 122),Z3181,Z3181⟩,Z5107⟩,⟨⟨(R Z1094 u81 81),Z7064,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z2328,Z7493,Z2328,Z2328⟩,Z3519,(R Z6081 u70 70)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6745 u122 122),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 (R Z1642 u24 24) 32),Z7180,(R u32 (R Z1642 u24 24) 32),(R u32 (R Z1642 u24 24) 32)⟩,⟨Z2666,(R (R Z7630 u122 122) u123 123),Z2666,Z2666⟩,Z3976⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z6868,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1922,(R Z7318 u123 123),Z1922,Z1922⟩,⟨Z2867,(R Z7760 u122 122),Z2867,Z2867⟩,Z4916⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6992 u70 70),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z2171,(R Z7408 u122 122),Z2171,Z2171⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7835 u123 123),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5208⟩,⟨⟨Z1164,Z7086,Z1164,Z1164⟩,⟨(R u48 Z2361 48),(R Z7529 u123 123),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3632,Z6245⟩⟩,⟨⟨⟨(R u3 Z318 3),Z6775,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨Z1762,Z7221,Z1762,Z1762⟩,⟨(R u113 Z2720 113),Z7656,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4220⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z6892 u70 70),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1989,Z7339,Z1989,Z1989⟩,⟨Z2959,Z7778,Z2959,Z2959⟩,Z4952⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z7012 u70 70),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z2226,Z7446,Z2226,Z2226⟩,Z3395,Z5259⟩,⟨⟨(R u96 (R u88 Z1235 88) 96),(R Z7105 u123 123),(R u96 (R u88 Z1235 88) 96),(R u96 (R u88 Z1235 88) 96)⟩,⟨(R u112 Z2428 112),(R Z7554 u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3708,Z6429⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z6653,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R u89 Z1400 89),Z7139,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u113 Z2507 113),Z7577,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3816⟩,⟨⟨Z471,Z6823,Z471,Z471⟩,⟨Z1822,Z7265,Z1822,Z1822⟩,⟨Z2784,(R Z7680 u123 123),Z2784,Z2784⟩,Z4762⟩,⟨⟨Z680,(R (R Z6930 u70 70) u123 123),Z680,Z680⟩,⟨(R u48 Z2035 48),Z7369,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3121,(R Z7801 u123 123),Z3121,Z3121⟩,Z5080⟩,⟨⟨Z1044,Z7040,Z1044,Z1044⟩,⟨(R u112 Z2287 112),Z7479,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3489,(R Z5953 u70 70)⟩⟩,⟨⟨⟨Z181,(R Z6730 u70 70),Z181,Z181⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z7160 u122 122),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u113 Z2613 113),Z7611,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3861⟩,⟨⟨(R Z507 u73 73),(R Z6853 u122 122),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R Z1867 u104 104),Z7298,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2831,Z7741,Z2831,Z2831⟩,Z4806⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R Z6966 u70 70),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z2145,Z7387,Z2145,Z2145⟩,⟨(R (R (R Z3207 u94 94) u122 122) u128 128),(R Z7820 u122 122),(R (R (R Z3207 u94 94) u122 122) u128 128),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,Z5138⟩,⟨⟨Z1105,Z7069,Z1105,Z1105⟩,⟨Z2333,(R Z7498 u122 122),Z2333,Z2333⟩,Z3536,Z6129⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6755,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7187,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2675,Z7644,Z2675,Z2675⟩,Z4056⟩,⟨⟨Z590,(R Z6875 u122 122),Z590,Z590⟩,⟨Z1931,Z7323,Z1931,Z1931⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z7766 u122 122) u123 123),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩,Z4922⟩,⟨⟨(R Z931 u81 81),(R (R Z6999 u70 70) u123 123),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z2185 u122 122),Z7414,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3333,(R Z7843 u122 122),Z3333,Z3333⟩,Z5215⟩,⟨⟨(R u88 Z1177 88),Z7090,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u112 Z2377 112),Z7535,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3641,Z6301⟩⟩,⟨⟨⟨Z335,Z6784,Z335,Z335⟩,⟨(R u3 Z1772 3),Z7228,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨Z2731,Z7660,Z2731,Z2731⟩,Z4734⟩,⟨⟨Z648,(R (R Z6899 u70 70) u123 123),Z648,Z648⟩,⟨Z1996,Z7353,Z1996,Z1996⟩,⟨Z3005,(R Z7785 u123 123),Z3005,Z3005⟩,Z4962⟩,⟨⟨Z993,(R Z7018 u70 70),Z993,Z993⟩,⟨(R Z2238 u123 123),Z7454,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3413,Z5422⟩,⟨⟨(R u96 (R u88 Z1242 88) 96),Z7110,(R u96 (R u88 Z1242 88) 96),(R u96 (R u88 Z1242 88) 96)⟩,⟨(R u112 Z2432 112),(R Z7558 u122 122),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3733,(R Z6481 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z6569,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z7115 u122 122),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2437 112),(R (R Z7564 u122 122) u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3757⟩,⟨⟨(R Z347 u67 67),Z6798,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1799,(R Z7236 u123 123),Z1799,Z1799⟩,⟨Z2754,(R Z7665 u123 123),Z2754,Z2754⟩,Z4744⟩,⟨⟨Z659,(R (R Z6915 u70 70) u123 123),Z659,Z659⟩,⟨Z2017,Z7358,Z2017,Z2017⟩,⟨(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z7790,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,Z5060⟩,⟨⟨Z1018,(R Z7023 u70 70),Z1018,Z1018⟩,⟨(R u48 Z2259 48),(R Z7459 u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3424,Z5477⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R Z6717 u70 70),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u32 Z1426 32),Z7144,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z7594 u122 122),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3825⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z6841,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1846,Z7274,Z1846,Z1846⟩,⟨Z2796,(R (R Z7685 u122 122) u123 123),Z2796,Z2796⟩,Z4768⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R (R Z6944 u70 70) u123 123),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u48 Z2050 48),(R Z7374 u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3152 u121 121),(R Z7806 u123 123),(R Z3152 u121 121),(R Z3152 u121 121)⟩,Z5089⟩,⟨⟨Z1076,Z7055,Z1076,Z1076⟩,⟨Z2313,(R Z7484 u123 123),Z2313,Z2313⟩,Z3498,(R Z6037 u70 70)⟩⟩,⟨⟨⟨Z187,Z6735,Z187,Z187⟩,⟨(R u32 Z1535 32),(R Z7167 u122 122),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2645,(R Z7621 u123 123),Z2645,Z2645⟩,Z3874⟩,⟨⟨(R Z535 u9 9),(R Z6860 u122 122),(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7307,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2838,Z7748,Z2838,Z2838⟩,Z4907⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6973 u70 70),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2156,(R Z7393 u123 123),Z2156,Z2156⟩,⟨Z3236,(R Z7827 u122 122),Z3236,Z3236⟩,Z5161⟩,⟨⟨(R u88 Z1134 88),Z7076,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2339,Z7505,Z2339,Z2339⟩,Z3589,Z6165⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z6767,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7202,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2680,(R Z7649 u122 122),Z2680,Z2680⟩,Z4152⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z6883 u123 123),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1956,Z7331,Z1956,Z1956⟩,⟨(R u57 (R u49 Z2907 49) 57),Z7771,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩,Z4928⟩,⟨⟨(R u3 Z942 3),(R Z7004 u70 70),(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z2203,Z7427,Z2203,Z2203⟩,⟨Z3375,(R (R Z7849 u122 122) u123 123),Z3375,Z3375⟩,Z5226⟩,⟨⟨Z1186,Z7095,Z1186,Z1186⟩,⟨(R u112 Z2388 112),(R Z7544 u123 123),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3663,Z6377⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z6597,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1325,Z7130,Z1325,Z1325⟩,⟨(R u48 Z2469 48),Z7569,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3763⟩,⟨⟨(R Z352 u67 67),Z6810,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R Z1814 u67 67),Z7257,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2772,(R Z7670 u122 122),Z2772,Z2772⟩,Z4751⟩,⟨⟨(R Z666 u73 73),(R Z6923 u70 70),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z2021,Z7362,Z2021,Z2021⟩,⟨(R u57 Z3106 57),(R (R Z7794 u122 122) u123 123),(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z5066⟩,⟨⟨Z1025,(R (R Z7029 u70 70) u123 123),Z1025,Z1025⟩,⟨(R u112 Z2274 112),Z7469,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3445,Z5490⟩⟩,⟨⟨⟨Z141,(R Z6722 u70 70),Z141,Z141⟩,⟨Z1480,Z7152,Z1480,Z1480⟩,⟨(R u113 Z2554 113),Z7600,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3830⟩,⟨⟨Z499,(R Z6845 u122 122),Z499,Z499⟩,⟨Z1853,(R Z7284 u122 122),Z1853,Z1853⟩,⟨(R (R Z2813 u51 51) u53 53),Z7734,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4773⟩,⟨⟨Z739,(R Z6950 u70 70),Z739,Z739⟩,⟨Z2110,Z7378,Z2110,Z2110⟩,⟨(R Z3157 u121 121),(R Z7812 u122 122),(R Z3157 u121 121),(R Z3157 u121 121)⟩,Z5096⟩,⟨⟨(R Z1090 u81 81),Z7060,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z2320,Z7489,Z2320,Z2320⟩,Z3512,(R Z6065 u70 70)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z6741,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1630 32),(R Z7172 u123 123),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7626,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3878⟩,⟨⟨Z557,Z6865,Z557,Z557⟩,⟨Z1918,Z7314,Z1918,Z1918⟩,⟨Z2843,(R Z7752 u123 123),Z2843,Z2843⟩,Z4912⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6979 u70 70) u122 122),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z2166,(R Z7397 u123 123),Z2166,Z2166⟩,⟨(R (R (R Z3262 u95 95) u123 123) u128 128),(R Z7831 u122 122),(R (R (R Z3262 u95 95) u123 123) u128 128),(R (R (R Z3262 u95 95) u123 123) u128 128)⟩,Z5199⟩,⟨⟨Z1160,Z7082,Z1160,Z1160⟩,⟨Z2345,Z7526,Z2345,Z2345⟩,Z3614,Z6205⟩⟩,⟨⟨⟨Z300,Z6772,Z300,Z300⟩,⟨Z1759,Z7215,Z1759,Z1759⟩,⟨(R u113 Z2714 113),Z7653,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4176⟩,⟨⟨Z622,(R Z6888 u70 70),Z622,Z622⟩,⟨(R (R Z1974 u70 70) u104 104),Z7336,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u57 Z2953 57),Z7775,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4933⟩,⟨⟨Z980,(R Z7008 u70 70),Z980,Z980⟩,⟨Z2217,(R Z7432 u123 123),Z2217,Z2217⟩,Z3392,Z5240⟩,⟨⟨(R Z1200 u95 95),Z7100,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u48 Z2410 48),(R Z7549 u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3670,Z6413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z6615,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u89 Z1341 89),(R Z7135 u123 123),(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u112 Z2477 112),Z7574,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3810⟩,⟨⟨(R u88 Z385 88),Z6819,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1819,Z7261,Z1819,Z1819⟩,⟨Z2781,(R Z7676 u123 123),Z2781,Z2781⟩,Z4758⟩,⟨⟨Z671,(R Z6927 u70 70),Z671,Z671⟩,⟨(R Z2026 u104 104),Z7366,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z3112 57),Z7798,(R u57 Z3112 57),(R u57 Z3112 57)⟩,Z5071⟩,⟨⟨(R u88 Z1034 88),(R (R Z7035 u70 70) u122 122),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u112 Z2281 112),(R Z7476 u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3456,Z5569⟩⟩,⟨⟨⟨Z178,(R Z6727 u70 70),Z178,Z178⟩,⟨(R u89 Z1510 89),(R Z7156 u123 123),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u113 Z2602 113),Z7606,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3854⟩,⟨⟨Z503,Z6849,Z503,Z503⟩,⟨Z1860,(R Z7291 u122 122),Z1860,Z1860⟩,⟨Z2821,(R Z7738 u122 122),Z2821,Z2821⟩,Z4778⟩,⟨⟨Z765,(R Z6959 u70 70),Z765,Z765⟩,⟨(R (R Z2135 u73 73) u121 121),Z7383,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3182,(R Z7817 u123 123),Z3182,Z3182⟩,Z5109⟩,⟨⟨Z1095,(R Z7065 u122 122),Z1095,Z1095⟩,⟨Z2329,Z7494,Z2329,Z2329⟩,Z3521,(R Z6085 u70 70)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6746 u123 123),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7182,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2667,(R Z7631 u122 122),Z2667,Z2667⟩,Z3980⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z6871 u122 122),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1923,Z7319,Z1923,Z1923⟩,⟨(R u88 Z2870 88),Z7762,(R u88 Z2870 88),(R u88 Z2870 88)⟩,Z4917⟩,⟨⟨Z923,(R Z6994 u70 70),Z923,Z923⟩,⟨Z2177,(R Z7409 u123 123),Z2177,Z2177⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7840 u122 122) u123 123),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5209⟩,⟨⟨Z1167,Z7087,Z1167,Z1167⟩,⟨(R u48 Z2364 48),Z7532,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3633,Z6253⟩⟩,⟨⟨⟨Z328,(R Z6776 u122 122),Z328,Z328⟩,⟨Z1763,Z7223,Z1763,Z1763⟩,⟨(R u113 Z2724 113),(R Z7657 u122 122),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4228⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z6894 u70 70),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1990,(R Z7340 u122 122),Z1990,Z1990⟩,⟨Z2965,(R Z7779 u122 122),Z2965,Z2965⟩,Z4953⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R (R Z7014 u70 70) u123 123),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z2228,(R Z7450 u122 122),Z2228,Z2228⟩,Z3397,Z5261⟩,⟨⟨(R u96 (R u88 Z1236 88) 96),Z7106,(R u96 (R u88 Z1236 88) 96),(R u96 (R u88 Z1236 88) 96)⟩,⟨(R u112 Z2429 112),(R Z7555 u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3710,Z6453⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z6673,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R (R (R Z1411 u92 92) u95 95) u123 123),Z7140,(R (R (R Z1411 u92 92) u95 95) u123 123),(R (R (R Z1411 u92 92) u95 95) u123 123)⟩,⟨(R u113 Z2509 113),Z7588,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3817⟩,⟨⟨Z472,Z6824,Z472,Z472⟩,⟨Z1830,Z7268,Z1830,Z1830⟩,⟨Z2785,Z7681,Z2785,Z2785⟩,Z4763⟩,⟨⟨Z694,(R Z6931 u70 70),Z694,Z694⟩,⟨(R u48 Z2038 48),Z7370,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3134,Z7802,Z3134,Z3134⟩,Z5082⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z7046,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z2292,(R Z7480 u122 122),Z2292,Z2292⟩,Z3491,(R Z5955 u70 70)⟩⟩,⟨⟨⟨Z182,Z6731,Z182,Z182⟩,⟨(R u32 Z1520 32),(R Z7161 u123 123),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u113 Z2614 113),Z7614,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3862⟩,⟨⟨(R Z509 u73 73),(R Z6854 u123 123),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R Z1869 u104 104),Z7300,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2834,Z7742,Z2834,Z2834⟩,Z4869⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R Z6967 u70 70),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z2146,(R Z7389 u122 122),Z2146,Z2146⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7821 u123 123),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩,Z5140⟩,⟨⟨Z1114,Z7070,Z1114,Z1114⟩,⟨Z2334,(R Z7499 u123 123),Z2334,Z2334⟩,Z3540,Z6133⟩⟩,⟨⟨⟨(R Z244 u70 70),Z6757,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1712,Z7193,Z1712,Z1712⟩,⟨Z2676,Z7645,Z2676,Z2676⟩,Z4064⟩,⟨⟨Z593,(R Z6876 u123 123),Z593,Z593⟩,⟨Z1934,Z7325,Z1934,Z1934⟩,⟨(R u57 (R u49 Z2895 49) 57),(R Z7767 u122 122),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩,Z4923⟩,⟨⟨(R Z932 u81 81),(R Z7000 u70 70),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z2186 u122 122),Z7418,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3335,(R Z7844 u123 123),Z3335,Z3335⟩,Z5216⟩,⟨⟨(R u88 Z1178 88),Z7091,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u112 Z2378 112),(R Z7536 u122 122),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3644,Z6313⟩⟩,⟨⟨⟨Z336,(R Z6790 u122 122),Z336,Z336⟩,⟨(R u3 Z1774 3),Z7229,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨Z2734,Z7661,Z2734,Z2734⟩,Z4736⟩,⟨⟨Z652,(R Z6901 u70 70),Z652,Z652⟩,⟨Z2002,Z7354,Z2002,Z2002⟩,⟨(R Z3024 u51 51),Z7786,(R Z3024 u51 51),(R Z3024 u51 51)⟩,Z4964⟩,⟨⟨Z1005,(R (R Z7019 u70 70) u122 122),Z1005,Z1005⟩,⟨(R Z2239 u123 123),Z7455,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3415,Z5426⟩,⟨⟨(R u96 (R u88 Z1244 88) 96),Z7111,(R u96 (R u88 Z1244 88) 96),(R u96 (R u88 Z1244 88) 96)⟩,⟨(R u112 Z2433 112),(R Z7559 u123 123),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3739,Z6489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z6577,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z7116 u123 123),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2460 48),(R Z7565 u122 122),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3758⟩,⟨⟨(R Z348 u67 67),(R Z6803 u122 122),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1808,Z7248,Z1808,Z1808⟩,⟨(R (R Z2756 u50 50) u53 53),Z7667,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z4746⟩,⟨⟨Z660,(R Z6918 u70 70),Z660,Z660⟩,⟨Z2018,(R Z7359 u122 122),Z2018,Z2018⟩,⟨(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R Z7791 u122 122),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,Z5062⟩,⟨⟨Z1019,(R (R Z7024 u70 70) u122 122),Z1019,Z1019⟩,⟨(R u48 Z2261 48),(R Z7465 u122 122),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3434,Z5479⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R Z6718 u70 70),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u32 Z1432 32),(R Z7149 u122 122),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u113 Z2549 113),(R Z7595 u123 123),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3826⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z6842,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1847,(R Z7275 u122 122),Z1847,Z1847⟩,⟨Z2807,(R Z7686 u122 122),Z2807,Z2807⟩,Z4769⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u94 94),(R Z6946 u70 70),(R (R (R Z721 u70 70) u80 80) u94 94),(R (R (R Z721 u70 70) u80 80) u94 94)⟩,⟨Z2083,(R Z7375 u123 123),Z2083,Z2083⟩,⟨(R Z3153 u121 121),Z7808,(R Z3153 u121 121),(R Z3153 u121 121)⟩,Z5092⟩,⟨⟨Z1077,Z7056,Z1077,Z1077⟩,⟨Z2314,(R (R Z7486 u122 122) u123 123),Z2314,Z2314⟩,Z3500,(R Z6045 u70 70)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z6736,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1573 32),Z7169,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2647,Z7622,Z2647,Z2647⟩,Z3875⟩,⟨⟨Z544,(R Z6861 u123 123),Z544,Z544⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7310,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2839,Z7749,Z2839,Z2839⟩,Z4908⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6975 u70 70),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2159,Z7394,Z2159,Z2159⟩,⟨Z3251,(R Z7828 u123 123),Z3251,Z3251⟩,Z5162⟩,⟨⟨(R (R Z1146 u70 70) u94 94),Z7078,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2340,(R Z7509 u122 122),Z2340,Z2340⟩,Z3594,Z6185⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z6769,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7205,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2708 113),(R Z7650 u123 123),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4160⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z6885 u70 70),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1958,Z7333,Z1958,Z1958⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7772,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩,Z4929⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z7005 u70 70),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z2204,Z7429,Z2204,Z2204⟩,⟨Z3376,(R Z7850 u122 122),Z3376,Z3376⟩,Z5228⟩,⟨⟨Z1187,Z7097,Z1187,Z1187⟩,⟨(R u112 Z2389 112),Z7545,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3665,Z6381⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z6601,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1327,Z7131,Z1327,Z1327⟩,⟨(R u48 Z2471 48),Z7570,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3764⟩,⟨⟨Z353,Z6813,Z353,Z353⟩,⟨(R Z1815 u67 67),Z7258,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2774,(R Z7671 u123 123),Z2774,Z2774⟩,Z4752⟩,⟨⟨(R Z667 u73 73),(R Z6924 u70 70),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z2022,Z7363,Z2022,Z2022⟩,⟨Z3108,(R Z7795 u122 122),Z3108,Z3108⟩,Z5067⟩,⟨⟨(R u88 Z1027 88),(R (R Z7031 u70 70) u122 122),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u112 Z2275 112),Z7470,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3446,Z5563⟩⟩,⟨⟨⟨(R u3 Z146 3),(R Z6723 u70 70),(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1486,Z7153,Z1486,Z1486⟩,⟨(R u113 Z2555 113),Z7601,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3831⟩,⟨⟨Z500,(R Z6846 u123 123),Z500,Z500⟩,⟨Z1854,(R Z7287 u122 122),Z1854,Z1854⟩,⟨Z2816,Z7735,Z2816,Z2816⟩,Z4774⟩,⟨⟨Z745,(R Z6952 u70 70),Z745,Z745⟩,⟨(R Z2130 u121 121),Z7379,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3158,(R Z7813 u123 123),Z3158,Z3158⟩,Z5098⟩,⟨⟨(R Z1091 u81 81),Z7062,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2326,Z7491,Z2326,Z2326⟩,Z3515,(R Z6073 u70 70)⟩⟩,⟨⟨⟨(R Z192 u67 67),Z6742,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1634 32),Z7176,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7627 u122 122),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3881⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z6866 u122 122),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1919,Z7315,Z1919,Z1919⟩,⟨(R Z2865 u24 24),Z7753,(R Z2865 u24 24),(R Z2865 u24 24)⟩,Z4913⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6980 u70 70) u123 123),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z2167,Z7403,Z2167,Z2167⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7832 u123 123),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5201⟩,⟨⟨Z1161,Z7083,Z1161,Z1161⟩,⟨Z2346,Z7527,Z2346,Z2346⟩,Z3615,(R Z6221 u122 122)⟩⟩,⟨⟨⟨(R u3 Z306 3),Z6773,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨Z1760,Z7217,Z1760,Z1760⟩,⟨(R u113 Z2718 113),Z7654,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4196⟩,⟨⟨Z628,(R Z6889 u70 70),Z628,Z628⟩,⟨(R (R Z1976 u70 70) u104 104),Z7337,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u57 Z2956 57),Z7776,(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4934⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R Z7009 u70 70),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z2219,Z7444,Z2219,Z2219⟩,Z3393,Z5242⟩,⟨⟨(R u96 (R u88 Z1229 88) 96),Z7102,(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,⟨(R u48 Z2411 48),(R Z7550 u123 123),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3680,Z6425⟩⟩⟩,⟨⟨⟨⟨(R Z87 u70 70),Z6625,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R (R (R Z1359 u92 92) u94 94) u122 122),Z7136,(R (R (R Z1359 u92 92) u94 94) u122 122),(R (R (R Z1359 u92 92) u94 94) u122 122)⟩,⟨(R (R u112 (R (R Z2487 u80 80) u104 104) 112) u128 128),(R Z7575 u122 122),(R (R u112 (R (R Z2487 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2487 u80 80) u104 104) 112) u128 128)⟩,Z3811⟩,⟨⟨(R (R (R Z401 u70 70) u80 80) u104 104),Z6820,(R (R (R Z401 u70 70) u80 80) u104 104),(R (R (R Z401 u70 70) u80 80) u104 104)⟩,⟨Z1820,(R Z7262 u122 122),Z1820,Z1820⟩,⟨Z2782,Z7678,Z2782,Z2782⟩,Z4760⟩,⟨⟨Z676,(R Z6928 u70 70),Z676,Z676⟩,⟨(R Z2027 u104 104),(R Z7367 u122 122),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3115,Z7799,Z3115,Z3115⟩,Z5072⟩,⟨⟨(R Z1039 u92 92),(R (R Z7036 u70 70) u123 123),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u112 Z2285 112),(R Z7477 u123 123),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3460,Z5721⟩⟩,⟨⟨⟨Z179,(R (R Z6728 u70 70) u122 122),Z179,Z179⟩,⟨(R u89 Z1511 89),Z7157,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u113 Z2604 113),(R Z7609 u122 122),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3857⟩,⟨⟨Z504,Z6851,Z504,Z504⟩,⟨(R Z1865 u104 104),(R Z7292 u123 123),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2823,(R Z7739 u123 123),Z2823,Z2823⟩,Z4779⟩,⟨⟨Z768,(R Z6961 u70 70),Z768,Z768⟩,⟨Z2136,(R Z7385 u122 122),Z2136,Z2136⟩,⟨Z3192,Z7818,Z3192,Z3192⟩,Z5111⟩,⟨⟨Z1101,(R Z7066 u123 123),Z1101,Z1101⟩,⟨Z2331,Z7495,Z2331,Z2331⟩,Z3524,Z6113⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6747,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7184,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2670,(R Z7632 u123 123),Z2670,Z2670⟩,Z3984⟩,⟨⟨Z565,(R Z6872 u123 123),Z565,Z565⟩,⟨Z1924,Z7320,Z1924,Z1924⟩,⟨(R u88 Z2873 88),(R Z7763 u122 122),(R u88 Z2873 88),(R u88 Z2873 88)⟩,Z4919⟩,⟨⟨Z927,(R Z6996 u70 70),Z927,Z927⟩,⟨Z2180,Z7410,Z2180,Z2180⟩,⟨Z3322,(R Z7841 u122 122),Z3322,Z3322⟩,Z5212⟩,⟨⟨(R Z1173 u24 24),Z7088,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u112 Z2375 112),Z7533,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3635,Z6265⟩⟩,⟨⟨⟨Z330,(R Z6777 u123 123),Z330,Z330⟩,⟨Z1765,(R Z7224 u122 122),Z1765,Z1765⟩,⟨(R u113 Z2725 113),(R Z7658 u123 123),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4652⟩,⟨⟨Z646,(R Z6896 u70 70),Z646,Z646⟩,⟨Z1993,(R Z7341 u123 123),Z1993,Z1993⟩,⟨(R Z2972 u50 50),(R Z7780 u123 123),(R Z2972 u50 50),(R Z2972 u50 50)⟩,Z4957⟩,⟨⟨Z989,(R Z7016 u70 70),Z989,Z989⟩,⟨Z2230,(R Z7451 u123 123),Z2230,Z2230⟩,Z3399,Z5267⟩,⟨⟨(R u96 (R u88 Z1238 88) 96),Z7108,(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,⟨(R u112 Z2430 112),Z7556,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3712,Z6461⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z6685,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u32 Z1414 32),Z7141,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u113 Z2511 113),Z7589,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3820⟩,⟨⟨Z475,(R Z6826 u122 122),Z475,Z475⟩,⟨Z1832,(R Z7269 u122 122),Z1832,Z1832⟩,⟨Z2786,(R Z7682 u122 122),Z2786,Z2786⟩,Z4764⟩,⟨⟨Z704,(R Z6939 u70 70),Z704,Z704⟩,⟨(R u48 Z2039 48),Z7371,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3141,Z7803,Z3141,Z3141⟩,Z5085⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z7050 u122 122),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2295,(R Z7481 u123 123),Z2295,Z2295⟩,Z3493,Z5993⟩⟩,⟨⟨⟨Z184,Z6732,Z184,Z184⟩,⟨(R u32 Z1522 32),Z7162,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u113 Z2617 113),(R Z7615 u122 122),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3866⟩,⟨⟨(R Z510 u73 73),Z6855,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R Z1870 u104 104),Z7302,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2835,Z7744,Z2835,Z2835⟩,Z4904⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R (R Z6968 u70 70) u122 122),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z2150,(R Z7390 u123 123),Z2150,Z2150⟩,⟨(R (R (R Z3210 u94 94) u122 122) u128 128),Z7822,(R (R (R Z3210 u94 94) u122 122) u128 128),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,Z5142⟩,⟨⟨(R u88 Z1122 88),Z7072,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2335,Z7500,Z2335,Z2335⟩,Z3542,Z6145⟩⟩,⟨⟨⟨Z261,(R Z6762 u123 123),Z261,Z261⟩,⟨Z1723,Z7196,Z1723,Z1723⟩,⟨Z2677,Z7646,Z2677,Z2677⟩,Z4068⟩,⟨⟨Z600,(R Z6879 u123 123),Z600,Z600⟩,⟨Z1942,Z7327,Z1942,Z1942⟩,⟨(R u57 (R u49 Z2898 49) 57),(R Z7768 u123 123),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩,Z4924⟩,⟨⟨(R Z933 u81 81),(R Z7001 u70 70),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z2187 u122 122),(R Z7420 u122 122),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3337,(R (R Z7846 u122 122) u123 123),Z3337,Z3337⟩,Z5217⟩,⟨⟨(R u88 Z1180 88),(R Z7092 u122 122),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u112 Z2385 112),(R Z7537 u123 123),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3653,(R Z6341 u123 123)⟩⟩,⟨⟨⟨Z340,(R Z6791 u123 123),Z340,Z340⟩,⟨(R (R Z1786 u33 33) u51 51),Z7230,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2748,Z7662,Z2748,Z2748⟩,Z4737⟩,⟨⟨Z653,(R Z6909 u70 70),Z653,Z653⟩,⟨Z2014,Z7355,Z2014,Z2014⟩,⟨Z3054,Z7787,Z3054,Z3054⟩,Z5057⟩,⟨⟨(R Z1014 u24 24),(R (R Z7020 u70 70) u123 123),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z2240 u123 123),Z7456,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3417,Z5436⟩,⟨⟨(R u96 (R u88 Z1245 88) 96),Z7112,(R u96 (R u88 Z1245 88) 96),(R u96 (R u88 Z1245 88) 96)⟩,⟨(R u112 Z2434 112),(R Z7561 u122 122),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3750,Z6541⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z6581,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z7117,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2464 48),(R Z7566 u123 123),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3759⟩,⟨⟨(R Z349 u67 67),(R Z6804 u123 123),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1812,Z7249,Z1812,Z1812⟩,⟨(R (R Z2757 u50 50) u53 53),Z7668,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z4747⟩,⟨⟨Z664,(R Z6920 u70 70),Z664,Z664⟩,⟨Z2019,(R Z7360 u123 123),Z2019,Z2019⟩,⟨(R (R (R Z3103 u92 92) u123 123) u128 128),(R Z7792 u123 123),(R (R (R Z3103 u92 92) u123 123) u128 128),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,Z5063⟩,⟨⟨(R u88 Z1021 88),(R (R Z7025 u70 70) u123 123),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u112 Z2269 112),(R Z7466 u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3441,Z5481⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),(R Z6719 u70 70),(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1466,(R Z7150 u123 123),Z1466,Z1466⟩,⟨(R u113 Z2551 113),Z7596,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3828⟩,⟨⟨Z497,Z6843,Z497,Z497⟩,⟨Z1848,(R Z7276 u123 123),Z1848,Z1848⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7687 u123 123),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z4770⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u94 94),(R Z6947 u70 70),(R (R (R Z723 u70 70) u80 80) u94 94),(R (R (R Z723 u70 70) u80 80) u94 94)⟩,⟨Z2084,Z7376,Z2084,Z2084⟩,⟨(R Z3154 u121 121),(R Z7809 u122 122),(R Z3154 u121 121),(R Z3154 u121 121)⟩,Z5094⟩,⟨⟨Z1082,Z7058,Z1082,Z1082⟩,⟨Z2315,(R Z7487 u122 122),Z2315,Z2315⟩,Z3501,(R Z6053 u70 70)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z6738,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1574 32),(R (R Z7170 u122 122) u123 123),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2648,(R Z7624 u122 122),Z2648,Z2648⟩,Z3876⟩,⟨⟨Z545,Z6863,Z545,Z545⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7312,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2840,Z7750,Z2840,Z2840⟩,Z4910⟩,⟨⟨Z883,(R Z6976 u70 70),Z883,Z883⟩,⟨Z2162,(R (R Z7395 u122 122) u123 123),Z2162,Z2162⟩,⟨(R (R Z3258 u123 123) u128 128),Z7829,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩,Z5193⟩,⟨⟨Z1148,(R Z7079 u122 122),Z1148,Z1148⟩,⟨Z2341,(R Z7510 u123 123),Z2341,Z2341⟩,Z3595,Z6193⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z6770,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1749,Z7208,Z1749,Z1749⟩,⟨(R u113 Z2712 113),Z7651,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4164⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z6886 u70 70),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R (R Z1972 u70 70) u104 104),Z7334,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u57 Z2947 57),(R Z7773 u122 122),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4930⟩,⟨⟨Z967,(R (R Z7006 u70 70) u122 122),Z967,Z967⟩,⟨Z2205,Z7430,Z2205,Z2205⟩,⟨Z3378,(R Z7851 u123 123),Z3378,Z3378⟩,Z5237⟩,⟨⟨Z1190,Z7098,Z1190,Z1190⟩,⟨(R u112 Z2390 112),Z7547,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3666,Z6385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z6609,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1328 u25 25),Z7133,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u112 Z2472 112),Z7571,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3794⟩,⟨⟨Z354,(R Z6815 u122 122),Z354,Z354⟩,⟨(R Z1817 u67 67),Z7259,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2776,Z7673,Z2776,Z2776⟩,Z4754⟩,⟨⟨(R Z669 u73 73),(R Z6925 u70 70),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z2023,Z7364,Z2023,Z2023⟩,⟨Z3109,(R Z7796 u123 123),Z3109,Z3109⟩,Z5069⟩,⟨⟨(R u88 Z1028 88),(R (R Z7032 u70 70) u123 123),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u112 Z2279 112),(R Z7471 u122 122),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3447,Z5564⟩⟩,⟨⟨⟨(R u3 Z148 3),(R Z6724 u70 70),(R u3 Z148 3),(R u3 Z148 3)⟩,⟨(R Z1489 u25 25),Z7154,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u113 Z2558 113),(R Z7602 u122 122),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3832⟩,⟨⟨Z501,Z6847,Z501,Z501⟩,⟨Z1858,(R Z7288 u123 123),Z1858,Z1858⟩,⟨Z2817,Z7736,Z2817,Z2817⟩,Z4775⟩,⟨⟨Z749,(R (R Z6956 u70 70) u122 122),Z749,Z749⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7380 u122 122),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3163,(R (R Z7815 u122 122) u123 123),Z3163,Z3163⟩,Z5105⟩,⟨⟨(R Z1093 u81 81),Z7063,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2327,Z7492,Z2327,Z2327⟩,Z3517,(R Z6077 u70 70)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6744,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1637 32),Z7179,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2664,(R Z7628 u123 123),Z2664,Z2664⟩,Z3884⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z6867 u123 123),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1920,(R Z7317 u122 122),Z1920,Z1920⟩,⟨(R Z2866 u24 24),(R Z7756 u122 122),(R Z2866 u24 24),(R Z2866 u24 24)⟩,Z4915⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6981 u70 70),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z2169,Z7404,Z2169,Z2169⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7834 u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5203⟩,⟨⟨Z1163,Z7085,Z1163,Z1163⟩,⟨(R u48 Z2360 48),(R Z7528 u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3616,Z6237⟩⟩,⟨⟨⟨Z309,Z6774,Z309,Z309⟩,⟨Z1761,Z7220,Z1761,Z1761⟩,⟨(R u113 Z2719 113),Z7655,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4216⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z6891 u70 70),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1977,Z7338,Z1977,Z1977⟩,⟨Z2958,Z7777,Z2958,Z2958⟩,Z4935⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z7010 u70 70),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z2224,Z7445,Z2224,Z2224⟩,Z3394,Z5258⟩,⟨⟨(R u96 (R u88 Z1232 88) 96),(R Z7104 u122 122),(R u96 (R u88 Z1232 88) 96),(R u96 (R u88 Z1232 88) 96)⟩,⟨Z2427,Z7551,Z2427,Z2427⟩,Z3686,Z6427⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R Z6641 u122 122),(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1360,Z7138,Z1360,Z1360⟩,⟨(R u113 Z2506 113),(R Z7576 u123 123),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3813⟩,⟨⟨Z459,Z6822,Z459,Z459⟩,⟨Z1821,(R Z7263 u123 123),Z1821,Z1821⟩,⟨Z2783,(R Z7679 u122 122),Z2783,Z2783⟩,Z4761⟩,⟨⟨Z679,(R (R Z6929 u70 70) u122 122),Z679,Z679⟩,⟨(R Z2028 u104 104),(R Z7368 u123 123),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u57 Z3118 57),(R Z7800 u122 122),(R u57 Z3118 57),(R u57 Z3118 57)⟩,Z5074⟩,⟨⟨Z1042,Z7038,Z1042,Z1042⟩,⟨(R u112 Z2286 112),Z7478,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3488,Z5723⟩⟩,⟨⟨⟨Z180,(R (R Z6729 u70 70) u123 123),Z180,Z180⟩,⟨Z1512,Z7158,Z1512,Z1512⟩,⟨(R u113 Z2605 113),(R Z7610 u123 123),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3860⟩,⟨⟨(R Z506 u73 73),Z6852,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R Z1866 u104 104),Z7295,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2830,Z7740,Z2830,Z2830⟩,Z4782⟩,⟨⟨(R (R Z771 u80 80) u95 95),(R Z6964 u70 70),(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨Z2144,(R Z7386 u123 123),Z2144,Z2144⟩,⟨(R (R (R Z3206 u94 94) u122 122) u128 128),Z7819,(R (R (R Z3206 u94 94) u122 122) u128 128),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,Z5114⟩,⟨⟨Z1102,Z7067,Z1102,Z1102⟩,⟨Z2332,Z7496,Z2332,Z2332⟩,Z3525,Z6121⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6748,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7186 u123 123),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2673,Z7643,Z2673,Z2673⟩,Z4052⟩,⟨⟨Z567,Z6873,Z567,Z567⟩,⟨Z1930,Z7322,Z1930,Z1930⟩,⟨(R u88 Z2879 88),(R Z7764 u123 123),(R u88 Z2879 88),(R u88 Z2879 88)⟩,Z4920⟩,⟨⟨(R Z930 u81 81),(R (R Z6998 u70 70) u122 122),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z2183 u122 122),Z7413,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3328,(R Z7842 u123 123),Z3328,Z3328⟩,Z5213⟩,⟨⟨(R u88 Z1175 88),Z7089,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u112 Z2376 112),Z7534,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3639,Z6273⟩⟩,⟨⟨⟨Z334,Z6778,Z334,Z334⟩,⟨Z1770,(R Z7225 u123 123),Z1770,Z1770⟩,⟨(R u113 Z2726 113),Z7659,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4733⟩,⟨⟨Z647,(R (R Z6898 u70 70) u122 122),Z647,Z647⟩,⟨Z1994,Z7342,Z1994,Z1994⟩,⟨(R u57 Z3000 57),(R Z7784 u122 122),(R u57 Z3000 57),(R u57 Z3000 57)⟩,Z4959⟩,⟨⟨Z992,(R Z7017 u70 70),Z992,Z992⟩,⟨Z2233,Z7452,Z2233,Z2233⟩,Z3412,Z5272⟩,⟨⟨(R u96 (R u88 Z1241 88) 96),Z7109,(R u96 (R u88 Z1241 88) 96),(R u96 (R u88 Z1241 88) 96)⟩,⟨(R u112 Z2431 112),Z7557,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3715,Z6465⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z6697,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u32 Z1419 32),(R Z7142 u122 122),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u113 Z2513 113),Z7590,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3823⟩,⟨⟨Z478,(R Z6827 u123 123),Z478,Z478⟩,⟨Z1834,Z7272,Z1834,Z1834⟩,⟨Z2787,(R Z7683 u123 123),Z2787,Z2787⟩,Z4765⟩,⟨⟨(R (R (R Z718 u70 70) u80 80) u94 94),(R Z6941 u70 70),(R (R (R Z718 u70 70) u80 80) u94 94),(R (R (R Z718 u70 70) u80 80) u94 94)⟩,⟨(R u48 Z2047 48),Z7372,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3147,Z7804,Z3147,Z3147⟩,Z5087⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z7053,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2308,Z7482,Z2308,Z2308⟩,Z3495,Z5995⟩⟩,⟨⟨⟨Z185,Z6733,Z185,Z185⟩,⟨(R u32 Z1523 32),(R Z7164 u122 122),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2626 u123 123),(R Z7616 u123 123),(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3868⟩,⟨⟨Z512,Z6856,Z512,Z512⟩,⟨Z1871,(R Z7304 u122 122),Z1871,Z1871⟩,⟨Z2836,(R Z7745 u122 122),Z2836,Z2836⟩,Z4905⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6969 u70 70) u123 123),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2151,Z7391,Z2151,Z2151⟩,⟨Z3222,(R Z7824 u122 122),Z3222,Z3222⟩,Z5144⟩,⟨⟨(R u88 Z1125 88),Z7073,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2337,Z7502,Z2337,Z2337⟩,Z3566,Z6149⟩⟩,⟨⟨⟨Z263,Z6765,Z263,Z263⟩,⟨(R (R Z1734 u2 2) u33 33),Z7198,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2678,Z7647,Z2678,Z2678⟩,Z4080⟩,⟨⟨Z606,(R (R Z6881 u122 122) u123 123),Z606,Z606⟩,⟨Z1943,(R Z7329 u122 122),Z1943,Z1943⟩,⟨(R u57 (R u49 Z2901 49) 57),Z7769,(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩,Z4926⟩,⟨⟨(R Z934 u81 81),(R Z7002 u70 70),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z2188 u122 122),(R Z7421 u123 123),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3339,(R Z7847 u122 122),Z3339,Z3339⟩,Z5218⟩,⟨⟨(R u88 Z1181 88),(R Z7093 u123 123),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u112 Z2386 112),Z7539,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3656,(R Z6343 u123 123)⟩⟩,⟨⟨⟨Z341,Z6793,Z341,Z341⟩,⟨Z1796,Z7231,Z1796,Z1796⟩,⟨Z2749,Z7663,Z2749,Z2749⟩,Z4740⟩,⟨⟨Z654,(R Z6910 u70 70),Z654,Z654⟩,⟨Z2015,Z7356,Z2015,Z2015⟩,⟨Z3078,(R Z7788 u122 122),Z3078,Z3078⟩,Z5058⟩,⟨⟨(R Z1015 u24 24),(R Z7021 u70 70),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z2241 u123 123),Z7457,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3418,Z5455⟩,⟨⟨(R u96 (R u88 Z1247 88) 96),Z7113,(R u96 (R u88 Z1247 88) 96),(R u96 (R u88 Z1247 88) 96)⟩,⟨(R u112 Z2435 112),(R Z7562 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3755,Z6549⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23470 ok23470)
