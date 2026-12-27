import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s43572 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9445872513899808129212) (lf 8707601870102859120652) (lf 1138821)) (node (lf 86441664369572614550765582) (lf 7600842263873569800208) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16980091061) (lf 6862972516317008347180) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139091) (lf 1157552656979132428) (lf 138003542139091) (lf 138003542139091))) (node (node (lf 1207006483456327693) (lf 3408159) (lf 6272640663966070390804) (lf 1207006483456327693)) (node (lf 101716168319113) (lf 918817894384107544) (lf 101716168319113) (lf 101716168319113)) (node (lf 125908377182341) (lf 981880383795314734) (lf 125908377182341) (lf 125908377182341)) (node (lf 106390194915959185433296928) (lf 1062938032812687382) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 97316511015049) (lf 3391821) (lf 765696606833295386) (lf 97316511015049)) (node (lf 61026184060967) (lf 7822338307344378200092) (lf 61026184060967) (lf 61026184060967)) (node (lf 121509793849541) (lf 9372062984415078187066) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941613) (lf 1125991177113255974) (lf 1941613) (lf 1941613))) (node (node (lf 101715094446217) (lf 3506559) (lf 945847188998209574) (lf 101715094446217)) (node (lf 12416639143) (lf 9371873817837565493278) (lf 12416639143) (lf 12416639143)) (node (lf 64327135158341) (lf 1135043453861691504) (lf 64327135158341) (lf 64327135158341)) (node (lf 17114800359) (lf 1126029660020228204) (lf 17114800359) (lf 17114800359)))) (node (node (node (lf 319497) (lf 1056889) (lf 7748515293456293724172) (lf 319497)) (node (lf 1319071) (lf 9371846788543219826704) (lf 1319071) (lf 1319071)) (node (lf 12819292335) (lf 7527172396562072010796) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956382669815962) (lf 882794047180668942) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 112710479093893) (lf 3522857) (lf 1071938082557181972) (lf 112710479093893)) (node (lf 163831125229611) (lf 7600770212876601507868) (lf 163831125229611) (lf 163831125229611)) (node (lf 57729259970569) (lf 954862084565925940) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 909815645750247450) (lf 1892581) (lf 1892581))) (node (node (lf 1243039680132513813) (lf 3162463) (lf 9224119724561060380708) (lf 1243039680132513813)) (node (lf 131403384971407) (lf 9298275991627431346204) (lf 131403384971407) (lf 131403384971407)) (node (lf 1695823) (lf 9371909869724328706120) (lf 1695823) (lf 1695823)) (node (lf 1135037413930598604) (lf 141298653626410) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 102814874558603) (lf 1135014320159031342) (lf 945849385739665450) (lf 102814874558603)) (node (lf 3825541145) (lf 7895990182247599030312) (lf 3825541145) (lf 3825541145)) (node (lf 8117540287063797563540) (lf 725160912994074632) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13872528070710125199416) (lf 639585921662042120) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 675618017215954958) (lf 40134926082057)) (node (lf 125905424130181) (lf 6641530511643681980440) (lf 125905424130181) (lf 125905424130181)) (node (lf 1564857) (lf 1144008871808729132) (lf 1564857) (lf 1564857)) (node (lf 16980353237) (lf 1157562552718147598) (lf 16980353237) (lf 16980353237))) (node (node (lf 43433863667727) (lf 3359035) (lf 8781397859094644441110) (lf 43433863667727)) (node (lf 24741897609229) (lf 8043555121041219354652) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 981884781841825846) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 765702107411333156) (lf 15638257831) (lf 15638257831))) (node (node (lf 7822230220957885309060) (lf 3309933) (lf 1125990074983956516) (lf 7822230220957885309060)) (node (lf 7583703081) (lf 8043564129339985739806) (lf 7583703081) (lf 7583703081)) (node (lf 131406606491791) (lf 1117004865827897420) (lf 131406606491791) (lf 131406606491791)) (node (lf 131407411798191) (lf 141300800766022) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 33537051025421) (lf 1144052856904466556) (lf 1125993373519216682) (lf 33537051025421)) (node (lf 67624193450027) (lf 9150422822457658785832) (lf 67624193450027) (lf 67624193450027)) (node (lf 5973401673) (lf 1157536164036034568) (lf 5973401673) (lf 5973401673)) (node (lf 8523833403) (lf 8781397851398063046664) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 10403029131) (lf 3408153) (lf 9224137726864941989902) (lf 10403029131)) (node (lf 126456052383911) (lf 7379508360984463310872) (lf 126456052383911) (lf 126456052383911)) (node (lf 1663171) (lf 9150485876150976970798) (lf 1663171) (lf 1663171)) (node (lf 17114587355) (lf 141297177231380) (lf 17114587355) (lf 17114587355))) (node (node (lf 9346855575561) (lf 3293509) (lf 7748542320551616135190) (lf 9346855575561)) (node (lf 130303739125901) (lf 7379517370382741323804) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 927843785336537146) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 765703206922960934) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 963870386419859607) (lf 3449251) (lf 9224254833649393369126) (lf 963870386419859607)) (node (lf 64324987297813) (lf 7822257243650597011486) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965201) (lf 9372062995410194464846) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991999184944) (lf 141300801110090) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 8117414157133615939724) (lf 9297861653864642740240) (lf 111058459639878) (lf 8117414157133615939724)) (node (lf 9224227824150619963546) (lf 9150512894450206359592) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711884953) (lf 1157507577001721868) (lf 16711884953) (lf 16711884953)) (node (lf 68727732084845) (lf 1125974681821167624) (lf 68727732084845) (lf 68727732084845))))) (node (node (node (node (lf 9463472261) (lf 14093889002893577404510) (lf 747674508655378444) (lf 9463472261)) (node (lf 105014032031887) (lf 7822230214356251344912) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341807) (lf 783720900679024684) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356819) (lf 1157562552583929868) (lf 138003676356819) (lf 138003676356819))) (node (node (lf 95117487743115) (lf 3178789) (lf 8560036929110215540756) (lf 95117487743115)) (node (lf 128105521160329) (lf 9150539907251877609496) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670170696942895236) (lf 1144009971320356910) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2105567) (lf 141297311449110) (lf 2105567) (lf 2105567))) (node (node (lf 114908697043081) (lf 3457359) (lf 909811792090808346) (lf 114908697043081)) (node (lf 61027123585067) (lf 8043708243428550230044) (lf 61027123585067) (lf 61027123585067)) (node (lf 121509793849485) (lf 9150503904843137646664) (lf 121509793849485) (lf 121509793849485)) (node (lf 68726792233005) (lf 93469293461546) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7969822190145161576596) (lf 878288799225069596) (lf 8781713119864653971494) (lf 7969822190145161576596)) (node (lf 12819292311) (lf 981871587702292510) (lf 12819292311) (lf 12819292311)) (node (lf 64327672045637) (lf 141296371245064) (lf 64327672045637) (lf 64327672045637)) (node (lf 16711868599) (lf 1157562559160598638) (lf 16711868599) (lf 16711868599)))) (node (node (node (lf 581647) (lf 2105593) (lf 1044912086343794700) (lf 581647)) (node (lf 1351717) (lf 9298077826646756917264) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 918828889500385324) (lf 17114325167) (lf 17114325167)) (node (lf 8389369947) (lf 909815644944941070) (lf 8389369947) (lf 8389369947))) (node (node (lf 7526974222789667537028) (lf 3260715) (lf 6272586621870053474326) (lf 7526974222789667537028)) (node (lf 129204227498123) (lf 711654510547943452) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912455598217) (lf 1116991671688364084) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892547) (lf 1044923634571608090) (lf 1892547) (lf 1892547))) (node (node (lf 99516071190661) (lf 3375457) (lf 765702104391434276) (lf 99516071190661)) (node (lf 8781505959783715651750) (lf 8043537107742221467678) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 43435743043599) (lf 1144024264971518024) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298226494919463764140) (lf 141300398080068) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 120407194820747) (lf 927851487487967304) (lf 93466273562666) (lf 120407194820747)) (node (lf 12416639145) (lf 9297942731852075089960) (lf 12416639145) (lf 12416639145)) (node (lf 990910679573102740) (lf 1157509775756574728) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16712016089) (lf 7748308125674411048968) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 92919001325701) (lf 3326221) (lf 7748371179367729233934) (lf 92919001325701)) (node (lf 1026915284316102788) (lf 8043483061248158040088) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1548473) (lf 7600869301964008489006) (lf 1548473) (lf 1548473)) (node (lf 6376087639) (lf 1157516373631746068) (lf 6376087639) (lf 6376087639))) (node (node (lf 113810124972175) (lf 3522875) (lf 7748398205363540017174) (lf 113810124972175)) (node (lf 59926403964941) (lf 6862972507520915324956) (lf 59926403964941) (lf 59926403964941)) (node (lf 181425459019851) (lf 1144014369366868022) (lf 181425459019851) (lf 181425459019851)) (node (lf 1908841) (lf 90170758578212) (lf 1908841) (lf 1908841))) (node (node (lf 47830836387863) (lf 3285391) (lf 7748398214159633039398) (lf 47830836387863)) (node (lf 11879702673) (lf 6862999530218191224862) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125297806) (lf 9372062994310682837068) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773255855) (lf 141302814277702) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 85837127537679366701088780) (lf 7600743184681767469072) (lf 1071964470836248644) (lf 85837127537679366701088780)) (node (lf 11585104751533025091610) (lf 7600959370658021179432) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973385241) (lf 1157554855733985288) (lf 5973385241) (lf 5973385241)) (node (lf 140204713140411) (lf 7748398197666958622728) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 11476787339) (lf 3522841) (lf 882783600075374606) (lf 11476787339)) (node (lf 57727112241189) (lf 7379517368183718068248) (lf 57727112241189) (lf 57727112241189)) (node (lf 1459212463857270853) (lf 9371864819434403758126) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038111) (lf 738678859641421846) (lf 14967038111) (lf 14967038111))) (node (node (lf 44531361898505) (lf 3375433) (lf 1044917584707518486) (lf 44531361898505)) (node (lf 103915460010125) (lf 7379535384781250838556) (lf 103915460010125) (lf 103915460010125)) (node (lf 59929625469003) (lf 8043744288718243676218) (lf 59929625469003) (lf 59929625469003)) (node (lf 1117020815994978472) (lf 91270270205990) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 13745439023113) (lf 3187075) (lf 1062940778772873254) (lf 13745439023113)) (node (lf 12416622757) (lf 9150422816960100646942) (lf 12416622757) (lf 12416622757)) (node (lf 14027432137) (lf 9372081013107238862932) (lf 14027432137) (lf 14027432137)) (node (lf 1007733) (lf 1157554860700041298) (lf 1007733) (lf 1007733))) (node (node (lf 34636696870935) (lf 7379409277394614468624) (lf 1071972167417741382) (lf 34636696870935)) (node (lf 8389107771) (lf 9150539916047970631720) (lf 8389107771) (lf 8389107771)) (node (lf 67626341195851) (lf 1157515273583230988) (lf 67626341195851) (lf 67626341195851)) (node (lf 68727329366109) (lf 8781695088973470040072) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 10000375941) (lf 17114816751) (lf 8707610877302113878028) (lf 10000375941)) (node (lf 8191210140627843104918) (lf 7822257235954015617040) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228309023) (lf 9297969755648862617644) (lf 4228309023) (lf 4228309023)) (node (lf 120410684874907) (lf 725164211931660302) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 112711552835723) (lf 3309861) (lf 9224119715764967358484) (lf 112711552835723)) (node (lf 8560118005452542083208) (lf 6198817663272125448220) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5839069255) (lf 8043618184630142189620) (lf 5839069255) (lf 5839069255)) (node (lf 2105565) (lf 747686059164614682) (lf 2105565) (lf 2105565))) (node (node (lf 7674638256168252833928) (lf 3359063) (lf 1125984577425817626) (lf 7674638256168252833928)) (node (lf 91277957943850287122137102) (lf 9150539909450900865052) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323533) (lf 9150512912042392404040) (lf 130306155323533) (lf 130306155323533)) (node (lf 1639378441399271468) (lf 945849391041364010) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 32437673631771) (lf 900827138461597726) (lf 9224443984833743274022) (lf 32437673631771)) (node (lf 1499287) (lf 1134993975838375966) (lf 1499287) (lf 1499287)) (node (lf 102762974726248130400518164) (lf 141303082745889) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 15503909047) (lf 6124949611188743929864) (lf 15503909047) (lf 15503909047)))) (node (node (node (lf 9666409167489918418952) (lf 3318163) (lf 1125976880844423180) (lf 9666409167489918418952)) (node (lf 160531650773029) (lf 9371873810140984098832) (lf 160531650773029) (lf 160531650773029)) (node (lf 516153) (lf 8043708252224643252268) (lf 516153) (lf 516153)) (node (lf 8389369933) (lf 1044923633766301710) (lf 8389369933) (lf 8389369933))) (node (node (lf 7527046286980976582788) (lf 3506477) (lf 738672806958759958) (lf 7527046286980976582788)) (node (lf 1053944579064430763) (lf 6641584557038233780252) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 128107132035209) (lf 8043618185729653817398) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241477) (lf 1071945232335880218) (lf 15638241477) (lf 15638241477))) (node (node (lf 117108525670533) (lf 3490145) (lf 8560172045895129923620) (lf 117108525670533)) (node (lf 8781505959233624260750) (lf 8043555122140730982430) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61029271330831) (lf 927853680941187148) (lf 61029271330831) (lf 61029271330831)) (node (lf 69826572574767) (lf 1157552660737228868) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 981871590655615114) (lf 1144026468625399884) (lf 9224281857446180896810) (lf 981871590655615114)) (node (lf 12416622745) (lf 7379517376979811090472) (lf 12416622745) (lf 12416622745)) (node (lf 12617996333166656798742) (lf 1157516372826439688) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 2056315) (lf 738665110377365512) (lf 2056315) (lf 2056315)))) (node (node (node (lf 110512261177481) (lf 3457297) (lf 7748380186566983991310) (lf 110512261177481)) (node (lf 30239724216359) (lf 6641584554839210524696) (lf 30239724216359) (lf 30239724216359)) (node (lf 1515697) (lf 8043618181331607306286) (lf 1515697) (lf 1515697)) (node (lf 6376054863) (lf 1157532866306408468) (lf 6376054863) (lf 6376054863))) (node (node (lf 113811198697611) (lf 3440961) (lf 7748515298953851863062) (lf 113811198697611)) (node (lf 90673421238059478307602444) (lf 8043564128240474112028) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 120410282221707) (lf 900822187572265018) (lf 120410282221707) (lf 120410282221707)) (node (lf 66527500509225) (lf 1044925284308811812) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5838725143) (lf 3441009) (lf 765703203903062054) (lf 5838725143)) (node (lf 12550856885) (lf 9371756724247253647390) (lf 12550856885) (lf 12550856885)) (node (lf 5436465229) (lf 9371909873022863589454) (lf 5436465229) (lf 5436465229)) (node (lf 1144045712696787118) (lf 17247928390) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 86322065875085) (lf 6346382602065745772560) (lf 909834884653596740) (lf 86322065875085)) (node (lf 138001394393243) (lf 9150485872852442087464) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384981) (lf 141296371925000) (lf 14564384981) (lf 14564384981)) (node (lf 138004481663163) (lf 7748515291257270468616) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 13624500363) (lf 3326235) (lf 1071934784022298638) (lf 13624500363)) (node (lf 89464347826477860678582280) (lf 837753101091291160) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 117111747322053) (lf 9150512897748741242926) (lf 117111747322053) (lf 117111747322053)) (node (lf 778333) (lf 765700457405693974) (lf 778333) (lf 778333))) (node (node (lf 82208726765350394861289480) (lf 3490121) (lf 6272640667264605274138) (lf 82208726765350394861289480)) (node (lf 6936768500368374268044) (lf 7896044218846057807900) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 981886980865081402) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 945847192018108454) (lf 15906726059) (lf 15906726059))) (node (node (lf 84626873552489231146975240) (lf 3416479) (lf 7748542329347709157414) (lf 84626873552489231146975240)) (node (lf 12148056213) (lf 7822320294045380313118) (lf 12148056213) (lf 12148056213)) (node (lf 6107603027) (lf 1117010363386036310) (lf 6107603027) (lf 6107603027)) (node (lf 8121131061) (lf 1157554862176436328) (lf 8121131061) (lf 8121131061))) (node (node (lf 52231030431771) (lf 9371657637358869921808) (lf 1071984262045827142) (lf 52231030431771)) (node (lf 8389107757) (lf 9150566937645734903848) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 1157518572118163468) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672658288700) (lf 666609715362562060) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 13221666949) (lf 9445881521099197104318) (lf 765688907164893196) (lf 13221666949)) (node (lf 270367) (lf 7600959357463881646096) (lf 270367) (lf 270367)) (node (lf 12819325111) (lf 7600896322462261133356) (lf 12819325111) (lf 12819325111)) (node (lf 8191345281055680184474) (lf 747686058359308302) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 95118293082253) (lf 3408169) (lf 909808493555925012) (lf 95118293082253)) (node (lf 32438747504683) (lf 6715326497336932417564) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933166964805) (lf 9371864822732938641460) (lf 48933166964805) (lf 48933166964805)) (node (lf 1777825) (lf 882794047985975322) (lf 1777825) (lf 1777825))) (node (node (lf 46732801155093) (lf 3359067) (lf 7453232293481722200100) (lf 46732801155093)) (node (lf 96218744414351) (lf 9150566931048665137180) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132676) (lf 9150539933640156676168) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590605) (lf 1157554858015686698) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1270064574955225115) (lf 981891932425502760) (lf 8781532978078582079530) (lf 1270064574955225115)) (node (lf 3825655833) (lf 7527046293573482151976) (lf 3825655833) (lf 3825655833)) (node (lf 121510330785941) (lf 725156514947497992) (lf 121510330785941) (lf 121510330785941)) (node (lf 136354878636214) (lf 5534662808028219293704) (lf 136354878636214) (lf 136354878636214)))) (node (node (node (lf 4899151881) (lf 3482023) (lf 6124994650483552600078) (lf 4899151881)) (node (lf 95119098552453) (lf 9372062961325334003728) (lf 95119098552453) (lf 95119098552453)) (node (lf 499761) (lf 9371873825534146887724) (lf 499761) (lf 499761)) (node (lf 14832853197) (lf 1157555955648282638) (lf 14832853197) (lf 14832853197))) (node (node (lf 25840603766799) (lf 3391797) (lf 7453232285785140805654) (lf 25840603766799)) (node (lf 1417261) (lf 6641602571436743295004) (lf 1417261) (lf 1417261)) (node (lf 1044949476249731208) (lf 9371846809433940754486) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15369543845) (lf 1125988427864424474) (lf 15369543845) (lf 15369543845))) (node (node (lf 954848893111279748) (lf 3309929) (lf 1044925280483328036) (lf 954848893111279748)) (node (lf 3288703017) (lf 6862972508620426952734) (lf 3288703017) (lf 3288703017)) (node (lf 131405666967695) (lf 9371900864724097204300) (lf 131405666967695) (lf 131405666967695)) (node (lf 1648379043718479918) (lf 141300398456900) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1286173) (lf 1144031966183538774) (lf 9224416965435002257450) (lf 1286173)) (node (lf 16711622809) (lf 9371765736944066543656) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631447) (lf 1157532865501102088) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389615707) (lf 747672309632122888) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 900812294115631236) (lf 3227925) (lf 765690006676520974) (lf 900812294115631236)) (node (lf 100617059377319) (lf 7527046284777389129752) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105521) (lf 9371783754641110941742) (lf 2105521) (lf 2105521)) (node (lf 8523603999) (lf 1044923634168954900) (lf 8523603999) (lf 8523603999))) (node (node (lf 927837190414786698) (lf 3547567) (lf 1062931982679851030) (lf 927837190414786698)) (node (lf 103915460059301) (lf 7822230220953321111580) (lf 103915460059301) (lf 103915460059301)) (node (lf 8043708269824413548682) (lf 918836586081779770) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835899593) (lf 1157555957124677668) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 118209782161559) (lf 3539313) (lf 7748515307749944885286) (lf 118209782161559)) (node (lf 1523892) (lf 9371765731446508404766) (lf 1523892) (lf 1523892)) (node (lf 7583965261) (lf 1117005965339525198) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946257) (lf 1044946175029739594) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 103914386137229) (lf 7526974222785304559632) (lf 1126007667170377796) (lf 103914386137229)) (node (lf 138001528610971) (lf 9298077839840896450600) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564368585) (lf 1157503178955145228) (lf 14564368585) (lf 14564368585)) (node (lf 9372081034554964132026) (lf 1044909887320539144) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 42333143965709) (lf 3473693) (lf 6124994653782087483412) (lf 42333143965709)) (node (lf 128104984289447) (lf 9298059816646293913624) (lf 128104984289447) (lf 128104984289447)) (node (lf 117111478853765) (lf 8043744282121173909550) (lf 117111478853765) (lf 117111478853765)) (node (lf 761937) (lf 909815645481811990) (lf 761937) (lf 761937))) (node (node (lf 82209907429036952849055752) (lf 3244363) (lf 8707610884998695272474) (lf 82209907429036952849055752)) (node (lf 8707709974640019669132) (lf 9297996768450533867548) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 1116994970223247418) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846250187) (lf 1157554857747251238) (lf 16846250187) (lf 16846250187))) (node (node (lf 84122774184073) (lf 3539325) (lf 9224281855247157641254) (lf 84122774184073)) (node (lf 1499191) (lf 9371864810638310735902) (lf 1499191) (lf 1499191)) (node (lf 117661972979906) (lf 1144034160576168026) (lf 117661972979906) (lf 117661972979906)) (node (lf 68727597867093) (lf 1126027460996972648) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 52231030431759) (lf 8043555114444149587984) (lf 1126029657402867782) (lf 52231030431759)) (node (lf 12685107357) (lf 1144006672785473576) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357961242) (lf 141296639983628) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067180221) (lf 8707538819708075819020) (lf 139105067180221) (lf 139105067180221)))))) (node (node (node (node (node (lf 1597573) (lf 1153060608667254972) (lf 738667312487628812) (lf 1597573)) (node (lf 87421577519247) (lf 7895990169053459496976) (lf 87421577519247) (lf 87421577519247)) (node (lf 12684992669) (lf 7527055302971760164908) (lf 12684992669) (lf 12684992669)) (node (lf 121510733439131) (lf 1157554856002420748) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 1207006484530069517) (lf 3440927) (lf 7231871355800711905300) (lf 1207006484530069517)) (node (lf 128105521160357) (lf 9298077831044803428376) (lf 128105521160357) (lf 128105521160357)) (node (lf 8412670172896167502018) (lf 9371927869829187059758) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1827037) (lf 1157554856673509398) (lf 1827037) (lf 1827037))) (node (node (lf 114908697059465) (lf 3457357) (lf 9224137733462011756570) (lf 114908697059465)) (node (lf 34637770743847) (lf 8043699236229295472668) (lf 34637770743847) (lf 34637770743847)) (node (lf 130305886871749) (lf 9372080998813587701818) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 1157562554328760358) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 119307280490633) (lf 3539327) (lf 9224317884044176670758) (lf 119307280490633)) (node (lf 12416639127) (lf 8043735266125826129950) (lf 12416639127) (lf 12416639127)) (node (lf 46734814781461) (lf 1144050653250650224) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114800343) (lf 1157562559026380908) (lf 17114800343) (lf 17114800343)))) (node (node (node (lf 581641) (lf 1056881) (lf 882782500563746828) (lf 581641)) (node (lf 1319069) (lf 7600977371862391160848) (lf 1319069) (lf 1319069)) (node (lf 12819292319) (lf 8043681230626878980140) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 1157532865903755278) (lf 1810525) (lf 1810525))) (node (node (lf 112711552835717) (lf 3162411) (lf 81371645657108) (lf 112711552835717)) (node (lf 102816082665643) (lf 7822131141761518780444) (lf 102816082665643) (lf 102816082665643)) (node (lf 99135754527527676485877768) (lf 9150539922645040398388) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925349) (lf 1157536165243994138) (lf 1925349) (lf 1925349))) (node (node (lf 86321931657349) (lf 3293535) (lf 7231889378995314442276) (lf 86321931657349)) (node (lf 131403384938639) (lf 9372080982320913285148) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523139655) (lf 981894677446475848) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135037413930598572) (lf 1125993376136511530) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 120407060603019) (lf 1144021519950659638) (lf 1044928579018211370) (lf 120407060603019)) (node (lf 8120639529) (lf 8043564134837543878696) (lf 8120639529) (lf 8120639529)) (node (lf 990910679573217428) (lf 1157506477221642248) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13872528070710125068344) (lf 666607516339306504) (lf 13872528070710125068344) (lf 13872528070710125068344)))) (node (node (node (lf 84122371432581) (lf 3178765) (lf 693632412638461966) (lf 84122371432581)) (node (lf 99517413499013) (lf 6862891440528599253016) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564849) (lf 9372062976718496792620) (lf 1564849) (lf 1564849)) (node (lf 14832803997) (lf 725162013311025172) (lf 14832803997) (lf 14832803997))) (node (node (lf 87420906365067) (lf 3391803) (lf 747680009300525078) (lf 87420906365067)) (node (lf 59926403964965) (lf 774704905331245084) (lf 59926403964965) (lf 59926403964965)) (node (lf 50033081294923) (lf 9150566945342316298294) (lf 50033081294923) (lf 50033081294923)) (node (lf 1958119) (lf 1157518573728776228) (lf 1958119) (lf 1958119))) (node (node (lf 1237015) (lf 3342701) (lf 1062939679798427684) (lf 1237015)) (node (lf 7583703057) (lf 783713204097630238) (lf 7583703057) (lf 7583703057)) (node (lf 1071978771065200842) (lf 1135019264605814860) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 140203773452495) (lf 115459526115398) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 51129237069837) (lf 6346364587667236257808) (lf 945863679390826564) (lf 51129237069837)) (node (lf 67624193450011) (lf 9297996775047603634216) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901719) (lf 1157540562082611208) (lf 8120901719) (lf 8120901719)) (node (lf 69827243499579) (lf 747672312719130632) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 11476770955) (lf 3424537) (lf 882783596988366862) (lf 11476770955)) (node (lf 126456052433063) (lf 7822230218754297856024) (lf 126456052433063) (lf 126456052433063)) (node (lf 1728707) (lf 9371846805035894243374) (lf 1728707) (lf 1728707)) (node (lf 14967070879) (lf 1125988427461771284) (lf 14967070879) (lf 14967070879))) (node (node (lf 26939175854093) (lf 3342661) (lf 909809595886157846) (lf 26939175854093)) (node (lf 97318390243469) (lf 7822239228152575868956) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921925) (lf 9298086856935755857978) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117020816129425576) (lf 1157518573862993958) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 117659959230615) (lf 3473785) (lf 909818389160575014) (lf 117659959230615)) (node (lf 11363716799950966136868) (lf 7896044219945569435678) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027448525) (lf 9372081009808703979598) (lf 14027448525) (lf 14027448525)) (node (lf 111225898279995991998988336) (lf 1126010968322555978) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 8117414157133615890572) (lf 9371648630159615164432) (lf 1126010965704917062) (lf 8117414157133615890572)) (node (lf 4094124085) (lf 9298086847040151207976) (lf 4094124085) (lf 4094124085)) (node (lf 9150562459341049888920) (lf 725164211797442572) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 68727732084829) (lf 7748542312855034740744) (lf 68727732084829) (lf 68727732084829))))) (node (node (node (node (lf 10000343173) (lf 14093889002893577404478) (lf 7453232280287582666764) (lf 10000343173)) (node (lf 122606218076303) (lf 9371765723749927010320) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341791) (lf 9297942734051098345516) (lf 4228341791) (lf 4228341791)) (node (lf 122610245066907) (lf 725160913396727822) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 112709673787531) (lf 3195173) (lf 8707610881700160389140) (lf 112709673787531)) (node (lf 6789194545579406164104) (lf 9298113859841822457880) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670172895966150788) (lf 9372062977818008420398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1826977) (lf 1125988427595989014) (lf 1826977) (lf 1826977))) (node (node (lf 114910844559497) (lf 3293523) (lf 945840589646643226) (lf 114910844559497)) (node (lf 61026049810447) (lf 927827292662120476) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886871693) (lf 9298077857433082495048) (lf 130305886871693) (lf 130305886871693)) (node (lf 1639378441600868428) (lf 141298653249578) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 7969822190145161576584) (lf 878304192388087836) (lf 1062940779310055462) (lf 7969822190145161576584)) (node (lf 1564855) (lf 9150566932148176764958) (lf 1564855) (lf 1564855)) (node (lf 64327672045589) (lf 88520216551438) (lf 64327672045589) (lf 64327672045589)) (node (lf 17114652887) (lf 137449758998644) (lf 17114652887) (lf 17114652887)))) (node (node (node (lf 319511) (lf 3187075) (lf 1062926485121712140) (lf 319511)) (node (lf 29140078370853) (lf 9371864802941729341456) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325151) (lf 9150503889449974857772) (lf 17114325151) (lf 17114325151)) (node (lf 6241869853) (lf 1157536164438687758) (lf 6241869853) (lf 6241869853))) (node (node (lf 7527046280383705464964) (lf 3309867) (lf 693636810684973078) (lf 7527046280383705464964)) (node (lf 102816082649227) (lf 9150296715071022415900) (lf 102816082649227) (lf 102816082649227)) (node (lf 128107668906181) (lf 1135006070466281524) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925315) (lf 1157552657918656538) (lf 1925315) (lf 1925315))) (node (node (lf 117108257235077) (lf 3408225) (lf 9224137738959569895460) (lf 117108257235077)) (node (lf 8781442908838841073806) (lf 6420241643651337650206) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232104534031) (lf 9372062992111659581512) (lf 52232104534031) (lf 52232104534031)) (node (lf 1135037413527748780) (lf 909834887673495620) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 120409073901723) (lf 109964249923656) (lf 1125993373518839850) (lf 120409073901723)) (node (lf 12416639129) (lf 9371729708147047514152) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 738678858701897736) (lf 1761367) (lf 1761367)) (node (lf 16712016057) (lf 8781325793804024987656) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 110512261111941) (lf 3375377) (lf 738668411999256590) (lf 110512261111941)) (node (lf 1026919682362613892) (lf 6862900447727854010392) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1548465) (lf 9371765740242601426990) (lf 1548465) (lf 1548465)) (node (lf 6376087631) (lf 765700457271476244) (lf 6376087631) (lf 6376087631))) (node (node (lf 113811198713999) (lf 3350935) (lf 8560054944608236683286) (lf 113811198713999)) (node (lf 59926403915789) (lf 7379481341585722294300) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410416455883) (lf 9372062982216054931510) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642313) (lf 141298250596388) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3691192343) (lf 3309935) (lf 8560054953404329705510) (lf 3691192343)) (node (lf 11879686313) (lf 7379508364282998194206) (lf 11879686313) (lf 11879686313)) (node (lf 1071978771065200782) (lf 9372081008709192351820) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 1144045712696983758) (lf 141303082745926) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 85837127663781805736280084) (lf 7822104113566684741648) (lf 107759924723780) (lf 85837127663781805736280084)) (node (lf 12685107371) (lf 7822320299542938452008) (lf 12685107371) (lf 12685107371)) (node (lf 8120901705) (lf 1071945231127920648) (lf 8120901705) (lf 8120901705)) (node (lf 139105067032763) (lf 8560054936911655288840) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 13624270987) (lf 3162395) (lf 945833992576876558) (lf 13624270987)) (node (lf 57727112241161) (lf 9371765728147973521432) (lf 57727112241161) (lf 57727112241161)) (node (lf 178125984563269) (lf 7896134300734210031662) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587343) (lf 1157515274254319638) (lf 17114587343) (lf 17114587343))) (node (node (lf 26939175837705) (lf 3408201) (lf 1062931983217033238) (lf 26939175837705)) (node (lf 130304812884133) (lf 7527109337371195686940) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551710733) (lf 963872582355566650) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 141298384814118) (lf 16040960235) (lf 16040960235))) (node (node (lf 48929945346069) (lf 3219847) (lf 1071947978161831974) (lf 48929945346069)) (node (lf 12416622741) (lf 9297996769550045495326) (lf 12416622741) (lf 12416622741)) (node (lf 14027432081) (lf 981902374027870294) (lf 14027432081) (lf 14027432081)) (node (lf 958547) (lf 1157555960211685458) (lf 958547) (lf 958547))) (node (node (lf 52228882915351) (lf 8043492064049366286352) (lf 115456506216518) (lf 52228882915351)) (node (lf 4094074909) (lf 8043744278822639026216) (lf 4094074909) (lf 4094074909)) (node (lf 52232909840411) (lf 747686058225090572) (lf 52232909840411) (lf 52232909840411)) (node (lf 68727329366077) (lf 639588117598289932) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 11074117765) (lf 17114816703) (lf 8781397853597086302220) (lf 11074117765)) (node (lf 8191210140627843104910) (lf 8043618164838932889616) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341879) (lf 9371765739143089799212) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855771) (lf 1157509776159227918) (lf 138003407855771) (lf 138003407855771))) (node (node (lf 86321394720901) (lf 3326245) (lf 765693305211404308) (lf 86321394720901)) (node (lf 8560118009301034123400) (lf 6346391615862070296604) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1468220762757857351) (lf 7527172400960118521908) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810593) (lf 1157516374034399258) (lf 1810593) (lf 1810593))) (node (node (lf 1220629) (lf 3424599) (lf 6272640672762163413028) (lf 1220629)) (node (lf 97318524510351) (lf 9298113862040845713436) (lf 97318524510351) (lf 97318524510351)) (node (lf 121509793800333) (lf 9298086864632337252424) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639757) (lf 1157540564364312618) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 50029859676187) (lf 981891931754414110) (lf 1125991174495961126) (lf 50029859676187)) (node (lf 12819292311) (lf 1144001175227334686) (lf 12819292311) (lf 12819292311)) (node (lf 119311307530437) (lf 141303216980001) (lf 119311307530437) (lf 119311307530437)) (node (lf 139654621610198) (lf 630578719320277000) (lf 139654621610198) (lf 139654621610198)))) (node (node (node (lf 1122313) (lf 3350935) (lf 8560235083095773691916) (lf 1122313)) (node (lf 160532187643941) (lf 9298113855443775946768) (lf 160532187643941) (lf 160532187643941)) (node (lf 516145) (lf 927836088755142700) (lf 516145) (lf 516145)) (node (lf 6241755165) (lf 1157552657113350158) (lf 6241755165) (lf 6241755165))) (node (node (lf 1171471) (lf 3522861) (lf 6272640665065582018582) (lf 1171471)) (node (lf 1053937981860438154) (lf 6862945485923151052828) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128107668906121) (lf 9371783759039157452854) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241445) (lf 1157555956453589018) (lf 15638241445) (lf 15638241445))) (node (node (lf 117110136348821) (lf 3514795) (lf 882795694703280164) (lf 117110136348821)) (node (lf 3288719401) (lf 774706004842872862) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929432590) (lf 9150512914241415659596) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856700463) (lf 1157554859760517188) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 981886983952629915) (lf 1135020368882270286) (lf 945849388021465130) (lf 981886983952629915)) (node (lf 16711622837) (lf 8043600163634562908200) (lf 16711622837) (lf 16711622837)) (node (lf 14564384979) (lf 765700456466169864) (lf 14564384979) (lf 14564384979)) (node (lf 8523849851) (lf 8560027915313891016712) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 110512261243017) (lf 3490065) (lf 747675611254013966) (lf 110512261243017)) (node (lf 3154452519) (lf 7379454317788934766616) (lf 3154452519) (lf 3154452519)) (node (lf 1515681) (lf 837765195719196718) (lf 1515681) (lf 1515681)) (node (lf 8523604055) (lf 88520618721300) (lf 8523604055) (lf 8523604055))) (node (node (lf 113811198828687) (lf 3473729) (lf 909809593067552790) (lf 113811198828687)) (node (lf 97318390292645) (lf 783712104586002460) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314800843) (lf 9150485882748046737466) (lf 129207314800843) (lf 129207314800843)) (node (lf 1621357445551554600) (lf 1157552658589745188) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 47832447049751) (lf 3457393) (lf 9224137740059081523238) (lf 47832447049751)) (node (lf 12483739828) (lf 6863008537417445982238) (lf 12483739828) (lf 12483739828)) (node (lf 5436465225) (lf 981897975981359182) (lf 5436465225) (lf 5436465225)) (node (lf 1144045712428351662) (lf 137449758998598) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 121506572230805) (lf 6641530507245635469328) (lf 945863681672626244) (lf 121506572230805)) (node (lf 12819325099) (lf 9298059825442386935848) (lf 12819325099) (lf 12819325099)) (node (lf 14564384969) (lf 1125988426656464904) (lf 14564384969) (lf 14564384969)) (node (lf 1144052860663447770) (lf 882780301540491272) (lf 1144052860663447770) (lf 1144052860663447770)))) (node (node (node (lf 7453250302387237781643) (lf 3375389) (lf 78073110773774) (lf 7453250302387237781643)) (node (lf 89464347826477860678565896) (lf 7822320290746845429784) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 125907840344261) (lf 9298086850338686091310) (lf 125907840344261) (lf 125907840344261)) (node (lf 778329) (lf 882794047717539862) (lf 778329) (lf 778329))) (node (node (lf 82209907356971112272592904) (lf 3539273) (lf 747682205236772890) (lf 82209907356971112272592904)) (node (lf 8707709976289488486564) (lf 8043618171436002656284) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 9150566947541339553850) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846282987) (lf 1157540564095877158) (lf 16846282987) (lf 16846282987))) (node (node (lf 84628054252200188107210772) (lf 3441021) (lf 8560199068592405823526) (lf 84628054252200188107210772)) (node (lf 101716973625493) (lf 8043681222930297585694) (lf 101716973625493) (lf 101716973625493)) (node (lf 1522266157846528083) (lf 1144031961552912470) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 8389566549) (lf 1157555961688080488) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636696838159) (lf 7379454313390888255504) (lf 127551134302278) (lf 34636696838159)) (node (lf 8389107741) (lf 9298140890235679752232) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694811) (lf 882794047046451212) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672121417788) (lf 6124994649384040972300) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 13221798021) (lf 2105473) (lf 765688910251900940) (lf 13221798021)) (node (lf 270365) (lf 7822320286348798918672) (lf 270365) (lf 270365)) (node (lf 12819325103) (lf 8043618180232095678508) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675162) (lf 1157516373229092878) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 112710479126669) (lf 3424553) (lf 945837291111759892) (lf 112710479126669)) (node (lf 1342104577880981547) (lf 6862900449926877265948) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 57729259987013) (lf 927840486801653812) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105553) (lf 1157532866709061658) (lf 2105553) (lf 2105553))) (node (node (lf 46732801187861) (lf 3391835) (lf 7748380198661611896868) (lf 46732801187861)) (node (lf 131403384971431) (lf 9298140883638609985564) (lf 131403384971431) (lf 131403384971431)) (node (lf 8117504253868195217548) (lf 8043744296414825070664) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590573) (lf 1071950180607967274) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1270064576834273307) (lf 1135014319756378152) (lf 882798993238163498) (lf 1270064576834273307)) (node (lf 8120639543) (lf 6862972514117985091624) (lf 8120639543) (lf 8120639543)) (node (lf 117112149942421) (lf 1157502079175065608) (lf 117112149942421) (lf 117112149942421)) (node (lf 139653413519542) (lf 6124958618387998687240) (lf 139653413519542) (lf 139653413519542)))) (node (node (node (lf 22541666230281) (lf 3514795) (lf 675618014128947214) (lf 22541666230281)) (node (lf 125905692598437) (lf 9372080975723843518480) (lf 125905692598437) (lf 125905692598437)) (node (lf 466993) (lf 9298140892434703007788) (lf 466993) (lf 466993)) (node (lf 16980353243) (lf 88520216444942) (lf 16980353243) (lf 16980353243))) (node (node (lf 43432789811215) (lf 3424565) (lf 7748380190965030502422) (lf 43432789811215)) (node (lf 26941055131685) (lf 6862963500321660567580) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044953874296242312) (lf 9371864823832450269238) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1062977070777794724) (lf 1157562553523453978) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 954862087519273109) (lf 3178861) (lf 1062939679261245476) (lf 954862087519273109)) (node (lf 3288702993) (lf 7379481342685233922078) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491851) (lf 981896876469731404) (lf 131406606491851) (lf 131406606491851)) (node (lf 13503584177088541343790) (lf 1126007669787672644) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 15944730714125) (lf 138551552344176) (lf 1062942978333311018) (lf 15944730714125)) (node (lf 1531963) (lf 7379535391378320605224) (lf 1531963) (lf 1531963)) (node (lf 14430134423) (lf 88519813414920) (lf 14430134423) (lf 14430134423)) (node (lf 8389615675) (lf 7748380183268449107976) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 900812294652502148) (lf 3277077) (lf 7748398200965493506062) (lf 900812294652502148)) (node (lf 127005875314855) (lf 8043555118842196099096) (lf 127005875314855) (lf 127005875314855)) (node (lf 2105505) (lf 7600959373956556062766) (lf 2105505) (lf 2105505)) (node (lf 105785658223678075989245982) (lf 1157552657516003348) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 927837191354318991) (lf 3178821) (lf 1071939182068809750) (lf 927837191354318991)) (node (lf 95119232770189) (lf 9150395794262824747036) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634004080183119200394) (lf 9298077849736501100602) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835899561) (lf 141298250973220) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 118209782210711) (lf 3252619) (lf 8707745999584586399782) (lf 118209782210711)) (node (lf 1523894) (lf 7379535385880762466334) (lf 1523894) (lf 1523894)) (node (lf 5436448785) (lf 1135020364117442638) (lf 5436448785) (lf 5436448785)) (node (lf 62129856946225) (lf 1157552661139882058) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 121506572181645) (lf 7600761199080276983824) (lf 945866977925742662) (lf 121506572181645)) (node (lf 12550758555) (lf 9371864816135868874792) (lf 12550758555) (lf 12550758555)) (node (lf 16711885013) (lf 725160913262510092) (lf 16711885013) (lf 16711885013)) (node (lf 1135045110511911098) (lf 1062924286098456584) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 42334217707533) (lf 3490077) (lf 675621312663830548) (lf 42334217707533)) (node (lf 128104447402121) (lf 9371846792941266337816) (lf 128104447402121) (lf 128104447402121)) (node (lf 125908377247941) (lf 963865985285799982) (lf 125908377247941) (lf 125908377247941)) (node (lf 729169) (lf 945844442500841494) (lf 729169) (lf 729169))) (node (node (lf 79724190736521) (lf 3260747) (lf 747682208323780634) (lf 79724190736521)) (node (lf 8707709976289488437388) (lf 9371783744745506291740) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 1135009369001164858) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846250155) (lf 1071947981584711718) (lf 16846250155) (lf 16846250155))) (node (node (lf 119307280507029) (lf 3359103) (lf 8560235097389424853030) (lf 119307280507029)) (node (lf 11437260579666835849238) (lf 8043708244528061857822) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 119860996235458) (lf 9298276025712291807322) (lf 119860996235458) (lf 119860996235458)) (node (lf 68727597867061) (lf 1157562558757945448) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86440483642843358226989070) (lf 9297933711458680799248) (lf 130849669234758) (lf 86440483642843358226989070)) (node (lf 16980091067) (lf 9298275998224501112872) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357895706) (lf 909815644810723340) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606910172) (lf 693631313126834188) (lf 1153060609606910172) (lf 1153060609606910172)))))) (node (node (node (node (node (lf 1597579) (lf 2089087) (lf 6272640659568023879692) (lf 1597579)) (node (lf 105014032031895) (lf 783705507516235792) (lf 105014032031895) (lf 105014032031895)) (node (lf 16980091053) (lf 7600842279266732589100) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139035) (lf 1157555955514064908) (lf 138003542139035) (lf 138003542139035))) (node (node (lf 1207006484530167821) (lf 3473695) (lf 747678906701889556) (lf 1207006484530167821)) (node (lf 128104447385737) (lf 9371864807339775852568) (lf 128104447385737) (lf 128104447385737)) (node (lf 7822338331541218279556) (lf 1116988373153480750) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1827033) (lf 1157555956185153558) (lf 1827033) (lf 1827033))) (node (node (lf 114910844559503) (lf 3490125) (lf 882790194058133530) (lf 114910844559503)) (node (lf 25841409253391) (lf 9150503880653881835548) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 7600977402648716738632) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930605) (lf 882798996258062378) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 119309428007049) (lf 900827137522073616) (lf 8781695105466144456742) (lf 119309428007049)) (node (lf 1515703) (lf 9371900839435329765406) (lf 1515703) (lf 1515703)) (node (lf 64327135158293) (lf 1144052852273938544) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114800311) (lf 141303217029230) (lf 17114800311) (lf 17114800311)))) (node (node (node (lf 188431) (lf 2105599) (lf 909804095509413900) (lf 188431)) (node (lf 1319065) (lf 8043699229632225706000) (lf 1319065) (lf 1319065)) (node (lf 17114325175) (lf 7600977387255553949740) (lf 17114325175) (lf 17114325175)) (node (lf 6241869909) (lf 88520216068110) (lf 6241869909) (lf 6241869909))) (node (node (lf 112711552966797) (lf 3195179) (lf 1125981278890934292) (lf 112711552966797)) (node (lf 96218878664843) (lf 7895918118056491204636) (lf 96218878664843) (lf 96218878664843)) (node (lf 99135754527527676485861384) (lf 9298113875234985246772) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876163) (lf 945844442769276954) (lf 1876163) (lf 1876163))) (node (node (lf 99516339658901) (lf 3318163) (lf 765702101304426532) (lf 99516339658901)) (node (lf 131404458745999) (lf 6862945487022662680606) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232104534087) (lf 1117002666804641864) (lf 52232104534087) (lf 52232104534087)) (node (lf 1067481769849749676) (lf 1157562554597195818) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 120409073885339) (lf 900827140340645946) (lf 1062942977796128810) (lf 120409073885339)) (node (lf 8120639513) (lf 783718701655769128) (lf 8120639513) (lf 8120639513)) (node (lf 972894631594852500) (lf 725162012505718792) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13872528070709319761976) (lf 6124994647185017716744) (lf 13872528070709319761976) (lf 13872528070709319761976)))) (node (node (node (lf 92918464454789) (lf 3244301) (lf 6125057700878335901710) (lf 92918464454789)) (node (lf 125906229502117) (lf 7379400274593406222360) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564833) (lf 9372080991117006307372) (lf 1564833) (lf 1564833)) (node (lf 16980353229) (lf 1157507577538592788) (lf 16980353229) (lf 16980353229))) (node (node (lf 96216999387275) (lf 3473723) (lf 9224119716864478986262) (lf 96216999387275)) (node (lf 33538124898317) (lf 9297933718055750565916) (lf 33538124898317) (lf 33538124898317)) (node (lf 181424653697099) (lf 9371927874227233570870) (lf 181424653697099) (lf 181424653697099)) (node (lf 16040911015) (lf 882795697723179044) (lf 16040911015) (lf 16040911015))) (node (node (lf 2080579607) (lf 3162479) (lf 7231889380094826070054) (lf 2080579607)) (node (lf 11879702701) (lf 9297942726354516951070) (lf 11879702701) (lf 11879702701)) (node (lf 999913480378728590) (lf 1144026463994773580) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 140203773452463) (lf 141301337702470) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 51131384569877) (lf 6862873421732043227152) (lf 1044942872669372484) (lf 51131384569877)) (node (lf 67623924883483) (lf 9371783751342576058408) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973401625) (lf 1044923633363648520) (lf 5973401625) (lf 5973401625)) (node (lf 8255135803) (lf 9224119709167897591816) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 13624254603) (lf 3473689) (lf 7748515294555805351950) (lf 13624254603)) (node (lf 1384489) (lf 9150395792063801491480) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 918829989012013102) (lf 1613893) (lf 1613893)) (node (lf 14967038159) (lf 1157562553120800788) (lf 14967038159) (lf 14967038159))) (node (node (lf 44531361898509) (lf 3211591) (lf 945838392905187350) (lf 44531361898509)) (node (lf 130304007577765) (lf 8043600157037493141532) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710789) (lf 9371873833230728282170) (lf 59928551710789) (lf 59928551710789)) (node (lf 1049465172316979368) (lf 882796797234806822) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117659959279767) (lf 3506553) (lf 945847186716409894) (lf 117659959279767)) (node (lf 11363716799950966136852) (lf 8043618172535514284062) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14027448521) (lf 1117009263874408532) (lf 14027448521) (lf 14027448521)) (node (lf 111225898279995991730552880) (lf 1157562556744679498) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1302559) (lf 6346391609265000529936) (lf 1044950569250865222) (lf 1302559)) (node (lf 4094124077) (lf 9371873823335123632168) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 1157509776025010188) (lf 1794139) (lf 1794139)) (node (lf 68727732084797) (lf 909801899304763400) (lf 68727732084797) (lf 68727732084797))))) (node (node (node (node (lf 11074084997) (lf 14093889002893577273406) (lf 7748380185467472363532) (lf 11074084997)) (node (lf 105014031999119) (lf 7527109330774125920272) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341883) (lf 9371729710346070769708) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356763) (lf 1157506477624295438) (lf 138003676356763) (lf 138003676356763))) (node (node (lf 95118293049483) (lf 3227941) (lf 8781397857995132813332) (lf 95118293049483)) (node (lf 8560118009301034123428) (lf 1143997876692451352) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 47834058006599) (lf 9372080992216517935150) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810649) (lf 1157562553255018518) (lf 1810649) (lf 1810649))) (node (node (lf 7674638256168252850316) (lf 3391829) (lf 1071941381092065306) (lf 7674638256168252850316)) (node (lf 61026049777679) (lf 9371873816738053865500) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323589) (lf 9371864833728054919240) (lf 130306155323589) (lf 130306155323589)) (node (lf 1639378441600868396) (lf 909820594022334506) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 7969822190145161560200) (lf 981891931620196380) (lf 9224434977634488516646) (lf 7969822190145161560200)) (node (lf 12282290327) (lf 9298140884738121613342) (lf 12282290327) (lf 12282290327)) (node (lf 64327135043605) (lf 88521021857818) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114652855) (lf 141304022384756) (lf 17114652855) (lf 17114652855)))) (node (node (node (lf 581655) (lf 3219847) (lf 1071933684510670860) (lf 581655)) (node (lf 1315079681447624741) (lf 8043708236831480463376) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 9371806279240076607646) (lf 9298077842039919706156) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369941) (lf 945844441963970574) (lf 8389369941) (lf 8389369941))) (node (node (lf 7527046286980976582794) (lf 3326251) (lf 693636813771980822) (lf 7527046286980976582794)) (node (lf 129204361715851) (lf 9297870667660967264284) (lf 129204361715851) (lf 129204361715851)) (node (lf 119310502109321) (lf 1144013269855240244) (lf 119310502109321) (lf 119310502109321)) (node (lf 128658297356482) (lf 1062938033081122842) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 117110136316053) (lf 3440993) (lf 882795691616272420) (lf 117110136316053)) (node (lf 8781505959783715651726) (lf 6862963501421172195358) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028197556239) (lf 9372081006510169096264) (lf 61028197556239) (lf 61028197556239)) (node (lf 1957999) (lf 1157536168062566468) (lf 1957999) (lf 1957999))) (node (node (lf 120409073868939) (lf 1135017070347386952) (lf 7748542331546732412970) (lf 120409073868939)) (node (lf 16711622839) (lf 7379508369780556333096) (lf 16711622839) (lf 16711622839)) (node (lf 47834326425623) (lf 1157515273314795528) (lf 47834326425623) (lf 47834326425623)) (node (lf 16711884985) (lf 675614718681071624) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 92919001391241) (lf 3408145) (lf 7231871352502177021966) (lf 92919001391241)) (node (lf 1026919682631049348) (lf 7379409281792660979736) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1548449) (lf 7527109347266800336942) (lf 1548449) (lf 1548449)) (node (lf 8523604059) (lf 1157518572655034388) (lf 8523604059) (lf 8523604059))) (node (node (lf 96217938911371) (lf 3375425) (lf 765694407810039830) (lf 96217938911371)) (node (lf 90671650296583557193433100) (lf 7600842270470639566876) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 129206509478091) (lf 9372080996614564446262) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642281) (lf 909817295487451172) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 47832447000599) (lf 3342703) (lf 8707628905994274553894) (lf 47832447000599)) (node (lf 11879686289) (lf 7822230222052832739358) (lf 11879686289) (lf 11879686289)) (node (lf 1071978770998050958) (lf 8043744299713359953998) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1144045712696983726) (lf 141303216980038) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 85837127663781805736280076) (lf 9297843639466133225488) (lf 1126007667170000964) (lf 85837127663781805736280076)) (node (lf 12685107355) (lf 8043681228427855724584) (lf 12685107355) (lf 12685107355)) (node (lf 5973286937) (lf 1157555955245629448) (lf 5973286937) (lf 5973286937)) (node (lf 140204578791611) (lf 765686711228645384) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 11476885643) (lf 3277083) (lf 1044913185855422478) (lf 11476885643)) (node (lf 57727112224777) (lf 7379535382582227583000) (lf 57727112224777) (lf 57727112224777)) (node (lf 178126521434181) (lf 8043708253324154880046) (lf 178126521434181) (lf 178126521434181)) (node (lf 14966972575) (lf 747686058896179222) (lf 14966972575) (lf 14966972575))) (node (node (lf 44531361882121) (lf 3424585) (lf 1125982378402938902) (lf 44531361882121)) (node (lf 130303739076749) (lf 7600896313666168111132) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 9298122885732774887482) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846266603) (lf 909818394999078950) (lf 16846266603) (lf 16846266603))) (node (node (lf 48929945329673) (lf 3375485) (lf 91267250307110) (lf 48929945329673)) (node (lf 12685058213) (lf 9371783745845017919518) (lf 12685058213) (lf 12685058213)) (node (lf 14027399313) (lf 9298140915524447191126) (lf 14027399313) (lf 14027399313)) (node (lf 1007699) (lf 141301337981010) (lf 1007699) (lf 1007699))) (node (node (lf 34636696870927) (lf 711647913478176784) (lf 1126015363751493702) (lf 34636696870927)) (node (lf 8389107765) (lf 963862686750916648) (lf 8389107765) (lf 8389107765)) (node (lf 67626341195803) (lf 1157516373094875148) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727329235005) (lf 7748272099076415275020) (lf 68727329235005) (lf 68727329235005))))) (node (node (node (node (lf 13221601413) (lf 140204578824383) (lf 747674511742386188) (lf 13221601413)) (node (lf 8191210140627843072142) (lf 9297996761853464100880) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228243487) (lf 7379535393577343860780) (lf 4228243487) (lf 4228243487)) (node (lf 138003407790235) (lf 738678859104550926) (lf 138003407790235) (lf 138003407790235))) (node (node (lf 95117487743109) (lf 3162407) (lf 9224137730163476873236) (lf 95117487743109)) (node (lf 8560118009301034107016) (lf 6420178592157042720796) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1646665) (lf 7822338320538517733428) (lf 1646665) (lf 1646665)) (node (lf 1777873) (lf 765700457674129434) (lf 1777873) (lf 1777873))) (node (node (lf 29139004497941) (lf 3473751) (lf 7231871364596804927524) (lf 29139004497941)) (node (lf 131403519221931) (lf 8043744272225569259548) (lf 131403519221931) (lf 131403519221931)) (node (lf 130305886822541) (lf 9371873840927309676616) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639725) (lf 1044928582843695146) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 50031738724379) (lf 900827139132686376) (lf 882798990151155754) (lf 50031738724379)) (node (lf 12282290327) (lf 9372062969021915398174) (lf 12282290327) (lf 12282290327)) (node (lf 119311307530389) (lf 17247928353) (lf 119311307530389) (lf 119311307530389)) (node (lf 139654621610166) (lf 7748263089678137262088) (lf 139654621610166) (lf 139654621610166)))) (node (node (node (lf 1677860873) (lf 3416479) (lf 8707809035685718540300) (lf 1677860873)) (node (lf 160532187676709) (lf 9298140877041540218896) (lf 160532187676709) (lf 160532187676709)) (node (lf 1056831) (lf 9150512896649229615148) (lf 1056831) (lf 1056831)) (node (lf 8389369885) (lf 1157554856136638478) (lf 8389369885) (lf 8389369885))) (node (node (lf 2080514063) (lf 3359023) (lf 7231871356900223533078) (lf 2080514063)) (node (lf 1053944578930204810) (lf 7379454319987958022172) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1044953874766045380) (lf 900819988549009462) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 15906676933) (lf 88521021751322) (lf 15906676933) (lf 15906676933))) (node (node (lf 117110136283269) (lf 3539297) (lf 909817289648947236) (lf 117110136283269)) (node (lf 3288719377) (lf 9297933719155262193694) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967755) (lf 9298086866831360507980) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826438094895) (lf 1157555959272161348) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 981886983818403978) (lf 981901280086278228) (lf 9224317886243199926314) (lf 981886983818403978)) (node (lf 12416524441) (lf 819747498674798632) (lf 12416524441) (lf 12416524441)) (node (lf 119311441748119) (lf 1157518571849728008) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827377979483) (lf 6272640657369000624136) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 756688309946753156) (lf 3522833) (lf 9224119712466432475150) (lf 756688309946753156)) (node (lf 3691372583) (lf 6862963498122637312024) (lf 3691372583) (lf 3691372583)) (node (lf 2105529) (lf 9150422825756193669166) (lf 2105529) (lf 2105529)) (node (lf 6376054815) (lf 141297176854548) (lf 6376054815) (lf 6376054815))) (node (node (lf 783713206245908618) (lf 3506497) (lf 945838390623387670) (lf 783713206245908618)) (node (lf 97318390292621) (lf 9371729701549977747484) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410416439435) (lf 9371846811632964010042) (lf 120410416439435) (lf 120410416439435)) (node (lf 1621361843598065704) (lf 1157554857613033508) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 100615985504407) (lf 3482023) (lf 882796791127900198) (lf 100615985504407)) (node (lf 12483739828) (lf 7379517371482252951582) (lf 12483739828) (lf 12483739828)) (node (lf 7583965263) (lf 9298140911126400680014) (lf 7583965263) (lf 7583965263)) (node (lf 9372022478413690945710) (lf 141304022384710) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 103914386186381) (lf 6862891436130552741904) (lf 9224317900536851087428) (lf 103914386186381)) (node (lf 12819325083) (lf 9371846801737359360040) (lf 12819325083) (lf 12819325083)) (node (lf 16711885015) (lf 1157562552315494408) (lf 16711885015) (lf 16711885015)) (node (lf 1144052860663447738) (lf 909801896486158344) (lf 1144052860663447738) (lf 1144052860663447738)))) (node (node (node (lf 1155085) (lf 3391773) (lf 1125977980356050958) (lf 1155085)) (node (lf 92919941079177) (lf 7896107267041817853976) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713432342661) (lf 9371873826633658515502) (lf 112713432342661) (lf 112713432342661)) (node (lf 778321) (lf 88520752939030) (lf 778321) (lf 778321))) (node (node (lf 82209907429036952849072140) (lf 3162443) (lf 7453232287984164061210) (lf 82209907429036952849072140)) (node (lf 8707655931444491223180) (lf 837755300114546716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344237589254090412032012) (lf 9298140900131284402234) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 1044926383820439590) (lf 16040943819) (lf 16040943819))) (node (node (lf 84628054252200188107210760) (lf 3473789) (lf 8781559997477323096102) (lf 84628054252200188107210760)) (node (lf 103915996881045) (lf 8043699237328807100446) (lf 103915996881045) (lf 103915996881045)) (node (lf 120410953392339) (lf 1117012562409291866) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389566517) (lf 127554154299496) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882882575) (lf 6862963493724590800912) (lf 1071986461069115462) (lf 52228882882575)) (node (lf 12685107381) (lf 9371927866530652176424) (lf 12685107381) (lf 12685107381)) (node (lf 67626072629275) (lf 1157532865769537548) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792886373586534460) (lf 675616914617319436) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 122889) (lf 1056895) (lf 9224137725765430362124) (lf 122889)) (node (lf 270361) (lf 7896107262643771342864) (lf 270361) (lf 270361)) (node (lf 12819325087) (lf 9297996777246626889772) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029609626) (lf 765700456868823054) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 112711552868493) (lf 3457321) (lf 1044916484390305812) (lf 112711552868493)) (node (lf 163830319906859) (lf 7379409283991684235292) (lf 163830319906859) (lf 163830319906859)) (node (lf 40136939708425) (lf 9298086853637220974644) (lf 40136939708425) (lf 40136939708425)) (node (lf 1712289) (lf 88521021374490) (lf 1712289) (lf 1712289))) (node (node (lf 1243039678521868309) (lf 3473755) (lf 8781397866791225835556) (lf 1243039678521868309)) (node (lf 105015105904783) (lf 9371927859933582409756) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898132620) (lf 963880278936961096) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 1157555957527330858) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1270064576834289691) (lf 927848737299611694) (lf 9224254835848416624682) (lf 1270064576834289691)) (node (lf 3825639449) (lf 7379481348182792060968) (lf 3825639449) (lf 3825639449)) (node (lf 119311307415701) (lf 725157614459142152) (lf 119311307415701) (lf 119311307415701)) (node (lf 66528306077785) (lf 639585918575034376) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 40133852274697) (lf 3547567) (lf 7453160223793056235534) (lf 40133852274697)) (node (lf 99517145063557) (lf 5829873772398985314328) (lf 99517145063557) (lf 99517145063557)) (node (lf 96718788214909369626001440) (lf 1116987273641852972) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853149) (lf 141296774578190) (lf 14832853149) (lf 14832853149))) (node (node (lf 43433863553039) (lf 3359031) (lf 8560036930209727168534) (lf 43433863553039)) (node (lf 26941055131661) (lf 7527046286976412385308) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044953874766045320) (lf 9371873831031705026614) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16040927463) (lf 747687708901818404) (lf 16040927463) (lf 16040927463))) (node (node (lf 954862087250813060) (lf 3195245) (lf 1071946878650204196) (lf 954862087250813060)) (node (lf 7583703085) (lf 7600842271570151194654) (lf 7583703085) (lf 7583703085)) (node (lf 122609439694991) (lf 9298140910026889052236) (lf 122609439694991) (lf 122609439694991)) (node (lf 1648386740299874350) (lf 1157562556342026308) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 33537051025429) (lf 139651063988336) (lf 1071950177588068394) (lf 33537051025429)) (node (lf 67624059232283) (lf 8043618178033072422952) (lf 67624059232283) (lf 67624059232283)) (node (lf 14967038103) (lf 141296371548168) (lf 14967038103) (lf 14967038103)) (node (lf 68727731871803) (lf 8560036922513145774088) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 900812294652559497) (lf 3293461) (lf 8560054940210190172174) (lf 900812294652559497)) (node (lf 100067236446375) (lf 7379481339386699038744) (lf 100067236446375) (lf 100067236446375)) (node (lf 9445588753034933305504) (lf 7896107279136445759534) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070935) (lf 1157554856539291668) (lf 14967070935) (lf 14967070935))) (node (node (lf 927837191354310794) (lf 3195205) (lf 82471157284886) (lf 927837191354310794)) (node (lf 130303739125925) (lf 9297969746852769595420) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634058123378647646346) (lf 9371864826031473524794) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 128108474212521) (lf 1125990077601628196) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 100066162573463) (lf 3408249) (lf 8781532975879558823974) (lf 100066162573463)) (node (lf 1482805) (lf 7527109338470707314718) (lf 1482805) (lf 1482805)) (node (lf 7583965257) (lf 1144027563506401358) (lf 7583965257) (lf 7583965257)) (node (lf 62129856913457) (lf 1157554860163170378) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 8117288054694580748428) (lf 7822122127965194256400) (lf 1044946171204288582) (lf 8117288054694580748428)) (node (lf 16845856939) (lf 8043708250025619996712) (lf 16845856939) (lf 16845856939)) (node (lf 14564368537) (lf 1157506477490077708) (lf 14564368537) (lf 14564368537)) (node (lf 1144052309766652090) (lf 1071931485487415304) (lf 1144052309766652090) (lf 1144052309766652090)))) (node (node (node (lf 42334217805837) (lf 3522845) (lf 693635711173345300) (lf 42334217805837)) (node (lf 97318121808009) (lf 7822338305145354944536) (lf 97318121808009) (lf 97318121808009)) (node (lf 117111747289221) (lf 9150548926545760272430) (lf 117111747289221) (lf 117111747289221)) (node (lf 1056857) (lf 1044923634303172630) (lf 1056857) (lf 1056857))) (node (node (lf 97316511015053) (lf 3293515) (lf 9224119719063502241818) (lf 97316511015053)) (node (lf 1433647) (lf 8043681221830785957916) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 1144016568390123578) (lf 130306155323595) (lf 130306155323595)) (node (lf 15772246187) (lf 1157555957258895398) (lf 15772246187) (lf 15772246187))) (node (node (lf 101715094462601) (lf 3383707) (lf 8707809049979369701414) (lf 101715094462601)) (node (lf 1396149973103861782) (lf 927828392173748254) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 119861130453186) (lf 9372063002007264231514) (lf 119861130453186) (lf 119861130453186)) (node (lf 66528305913909) (lf 1157555961956515948) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 86441664369572614550798358) (lf 9371720687753653223440) (lf 137447141703750) (lf 86441664369572614550798358)) (node (lf 12685058221) (lf 9372062974519473537064) (lf 12685058221) (lf 12685058221)) (node (lf 104576584816600607743361050) (lf 1157536164304470028) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1153060609606910140) (lf 6125057699778824273932) (lf 1153060609606910140) (lf 1153060609606910140)))))) (node (node (node (node (node (lf 13020250244) (lf 69827243663423) (lf 7231871351402665394188) (lf 13020250244)) (node (lf 122606218076311) (lf 9371729694952907980816) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228341815) (lf 8043564137036567134252) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066955) (lf 141296640360460) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 86321394720907) (lf 3490079) (lf 7748380189865518874644) (lf 86321394720907)) (node (lf 128104984289417) (lf 9371873814539030609944) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412634141899923931268) (lf 1135002771931398190) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827025) (lf 88520753315862) (lf 1827025) (lf 1827025))) (node (node (lf 97316510998665) (lf 3539277) (lf 882790197145141274) (lf 97316510998665)) (node (lf 61026049810471) (lf 9371864809538799108124) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629963) (lf 918844282663174216) (lf 130306960629963) (lf 130306960629963)) (node (lf 62129722466349) (lf 1157532867782803498) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 6789122479188201341064) (lf 954870333587488792) (lf 1044926380800540710) (lf 6789122479188201341064)) (node (lf 12416639127) (lf 8043744273325080887326) (lf 12416639127) (lf 12416639127)) (node (lf 48933972254741) (lf 9372081032898448162936) (lf 48933972254741) (lf 48933972254741)) (node (lf 16711999671) (lf 1126030759531855982) (lf 16711999671) (lf 16711999671)))) (node (node (node (lf 319503) (lf 2105597) (lf 945832893065248780) (lf 319503)) (node (lf 1319057) (lf 918813496337596432) (lf 1319057) (lf 1319057)) (node (lf 12819226783) (lf 8043699245025388494892) (lf 12819226783) (lf 12819226783)) (node (lf 6241869901) (lf 141296774201358) (lf 6241869901) (lf 6241869901))) (node (node (lf 6346382602072256233604) (lf 3244331) (lf 6125012669280108625942) (lf 6346382602072256233604)) (node (lf 102815948431499) (lf 8043492070646436053020) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107132035269) (lf 9371900851529957670964) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925351) (lf 1157540563290570778) (lf 1925351) (lf 1925351))) (node (node (lf 117108525703317) (lf 3342687) (lf 7748398213060121411620) (lf 117108525703317)) (node (lf 7010555477762724118670) (lf 7379454321087469649950) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028197556295) (lf 1135017065582559304) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135037413930401964) (lf 107762944622660) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 102815008776331) (lf 981891933633462330) (lf 1071950177185087530) (lf 102815008776331)) (node (lf 12416639157) (lf 9150368779262130241576) (lf 12416639157) (lf 12416639157)) (node (lf 990909030104334484) (lf 725164211529007112) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 113643749955257345633878072) (lf 675614715594063880) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 110510650499205) (lf 3293453) (lf 738668408912248846) (lf 110510650499205)) (node (lf 810742502202318980) (lf 7822122132363240767512) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 2105535) (lf 7379508373079091216430) (lf 2105535) (lf 2105535)) (node (lf 14832738461) (lf 725164212334313492) (lf 14832738461) (lf 14832738461))) (node (node (lf 96217938927759) (lf 3506491) (lf 765694404723032086) (lf 96217938927759)) (node (lf 59927477723179) (lf 9371720694350722990108) (lf 59927477723179) (lf 59927477723179)) (node (lf 181425459003467) (lf 1116992771199991862) (lf 181425459003467) (lf 181425459003467)) (node (lf 1892519) (lf 1157532867380150308) (lf 1892519) (lf 1892519))) (node (node (lf 30238650343447) (lf 3211631) (lf 765703200816054310) (lf 30238650343447)) (node (lf 11879702697) (lf 9371729702649489375262) (lf 11879702697) (lf 11879702697)) (node (lf 1071971074416656526) (lf 9298276018015710412876) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 131407143362735) (lf 127554154201158) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 85835946946058649289785356) (lf 7379382255796850196496) (lf 1062957271447289924) (lf 85835946946058649289785356)) (node (lf 11585104751533025091626) (lf 7527172394363048755240) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 8120901717) (lf 1157552656710696968) (lf 8120901717) (lf 8120901717)) (node (lf 140204713140459) (lf 765686708141637640) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 10403045515) (lf 3490073) (lf 8781532962685419290638) (lf 10403045515)) (node (lf 22542605918217) (lf 9297969744653746339864) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 9298077843139431333934) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587351) (lf 725164212468531222) (lf 17114587351) (lf 17114587351))) (node (node (lf 26939175854089) (lf 3227975) (lf 9224317875248083648534) (lf 26939175854089)) (node (lf 130304007577741) (lf 9371765730346996776988) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 8043735281518988918842) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117020816129196200) (lf 1157532867514368038) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1253401) (lf 3539321) (lf 1044926379994955814) (lf 1253401)) (node (lf 93091568025198314593222676) (lf 837756399626174494) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027448465) (lf 1144030862041284692) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279994892218925104) (lf 1157552661676752978) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 17044242358287) (lf 6862900443329807499280) (lf 1062964968028782662) (lf 17044242358287)) (node (lf 4094124061) (lf 954855487496159272) (lf 4094124061) (lf 4094124061)) (node (lf 67626206978075) (lf 738678858970333196) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727732019261) (lf 8707809033486695284744) (lf 68727732019261) (lf 68727732019261))))) (node (node (node (node (lf 13221568645) (lf 115457138711704186097745982) (lf 8560036924712169029644) (lf 13221568645)) (node (lf 7010483411371519295630) (lf 7600896307069098344464) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228309039) (lf 7822230229749414133804) (lf 4228309039) (lf 4228309039)) (node (lf 138003407855819) (lf 725162012908371982) (lf 138003407855819) (lf 138003407855819))) (node (node (lf 112710479093899) (lf 3260709) (lf 747678909788897300) (lf 112710479093899)) (node (lf 8560081976655523119240) (lf 9372080980121890029592) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5302198343) (lf 9371765743541136310324) (lf 5302198343) (lf 5302198343)) (node (lf 1810641) (lf 738678859909857306) (lf 1810641) (lf 1810641))) (node (node (lf 7674638256168252850312) (lf 3424597) (lf 84670180540442) (lf 7674638256168252850312)) (node (lf 61027123585039) (lf 8043735265026314502172) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912724033677) (lf 927851481917931592) (lf 114912724033677) (lf 114912724033677)) (node (lf 1639371844329504812) (lf 1157536166317735978) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 1269787) (lf 878304192522305566) (lf 1071947978564812838) (lf 1269787)) (node (lf 1499303) (lf 9371927861033094037534) (lf 1499303) (lf 1499303)) (node (lf 102762974726248130400632852) (lf 141302814277665) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114521783) (lf 5534653800828964536328) (lf 17114521783) (lf 17114521783)))) (node (node (node (lf 581671) (lf 3252619) (lf 76973599145996) (lf 581671)) (node (lf 1315079681447624741) (lf 9298086833846011674640) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 516157) (lf 9371864818334892130348) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 1157540562485264398) (lf 6241820701) (lf 6241820701))) (node (node (lf 7527046286980775231620) (lf 3391789) (lf 6125057705276382412822) (lf 7527046286980775231620)) (node (lf 837765199746654346) (lf 9371657643955939688476) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 128106595131529) (lf 9372080995515052818484) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906709733) (lf 1157554856941944858) (lf 15906709733) (lf 15906709733))) (node (node (lf 99516339626117) (lf 3473761) (lf 7748515306650433257508) (lf 99516339626117)) (node (lf 8781505959783715618958) (lf 7527046288075924013086) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197523471) (lf 8043708269816829296716) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574799) (lf 1044942876494856260) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 837756402579759242) (lf 1144024269602144328) (lf 909820591002435626) (lf 837756402579759242)) (node (lf 12416622761) (lf 7822230227550390878248) (lf 12416622761) (lf 12416622761)) (node (lf 12617996333166656897046) (lf 747686057956655112) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1153058409375531192) (lf 7231862342004387381256) (lf 1153058409375531192) (lf 1153058409375531192)))) (node (node (node (lf 110511187435657) (lf 3440913) (lf 747675608167006222) (lf 110511187435657)) (node (lf 1368103) (lf 8043492068447412797464) (lf 1368103) (lf 1368103)) (node (lf 2105533) (lf 7600896323561772761134) (lf 2105533) (lf 2105533)) (node (lf 6376087583) (lf 882794047583322132) (lf 6376087583) (lf 6376087583))) (node (node (lf 113810124955787) (lf 3408193) (lf 882787995034877974) (lf 113810124955787)) (node (lf 90673421238059478307651596) (lf 7822203199355556839452) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 113813212455051) (lf 8043681238323460374586) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129453998121) (lf 1157536165915082788) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3691241495) (lf 3408241) (lf 8781415882289246978086) (lf 3691241495)) (node (lf 11879653521) (lf 8043591150937750011934) (lf 11879653521) (lf 11879653521)) (node (lf 1712209) (lf 963883577471844430) (lf 1712209) (lf 1712209)) (node (lf 1076488969238724782) (lf 10805477446) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 85837127663781805736230924) (lf 5829873768000938803216) (lf 7748542345840383574084) (lf 85837127663781805736230924)) (node (lf 16845873339) (lf 900812291967615016) (lf 16845873339) (lf 16845873339)) (node (lf 8120901657) (lf 88519813791752) (lf 8120901657) (lf 8120901657)) (node (lf 140204578660539) (lf 882780298453483528) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 13624369291) (lf 3293467) (lf 1062927584633339918) (lf 13624369291)) (node (lf 89462576903014139050622984) (lf 8043618169236979400728) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 178126521466949) (lf 927837188266770478) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587295) (lf 1157516373765963798) (lf 17114587295) (lf 17114587295))) (node (node (lf 44533509398537) (lf 3457353) (lf 7748371185964799000602) (lf 44533509398537)) (node (lf 130304812884109) (lf 7822257242551085383708) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132458639373) (lf 9371909862027747311674) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726091) (lf 1157536166049300518) (lf 15906726091) (lf 15906726091))) (node (node (lf 48932092846101) (lf 3391869) (lf 1125991174495584294) (lf 48932092846101)) (node (lf 12685058197) (lf 7600959365160463040542) (lf 12685058197) (lf 12685058197)) (node (lf 1728595) (lf 9371927891819419615318) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 1157562557281550418) (lf 8389599349) (lf 8389599349))) (node (node (lf 52228882915343) (lf 9297870661063897497616) (lf 1062977062656868422) (lf 52228882915343)) (node (lf 4094009373) (lf 981877085260431400) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694859) (lf 765700456734605324) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658419772) (lf 6124985642184786214924) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 11074183301) (lf 17114718399) (lf 9224119711366920847372) (lf 11074183301)) (node (lf 1318945) (lf 9371783738148436525072) (lf 1318945) (lf 1318945)) (node (lf 8523341855) (lf 7527109346167288709164) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029675210) (lf 1157515273717448718) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 112709673787525) (lf 3227943) (lf 882786895523250196) (lf 112709673787525)) (node (lf 1400875) (lf 6641539521041959993372) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 918833287546896436) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105561) (lf 1157518573057687578) (lf 2105561) (lf 2105561))) (node (node (lf 46731190542357) (lf 3539287) (lf 747687702794911780) (lf 46731190542357)) (node (lf 131403519221903) (lf 981870488190664732) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306960629901) (lf 954873079682203720) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307900154029) (lf 1157552658992398378) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 50031738740763) (lf 954870334661230632) (lf 7748515309948968140842) (lf 50031738740763)) (node (lf 1515577) (lf 9372080983420424912926) (lf 1515577) (lf 1515577)) (node (lf 121510330785989) (lf 141304022384673) (lf 121510330785989) (lf 121510330785989)) (node (lf 139654621479094) (lf 8707493781512778776584) (lf 139654621479094) (lf 139654621479094)))) (node (node (node (lf 4899086345) (lf 3449251) (lf 1062926485658894348) (lf 4899086345)) (node (lf 99517413531813) (lf 1143993478645940240) (lf 99517413531813) (lf 99517413531813)) (node (lf 499769) (lf 9298086849239174463532) (lf 499769) (lf 499769)) (node (lf 14832853205) (lf 1071945231530573838) (lf 14832853205) (lf 14832853205))) (node (node (lf 3154255887) (lf 3457327) (lf 747680006213517334) (lf 3154255887)) (node (lf 1053944579064422538) (lf 8043537106642709839900) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 972891882211803272) (lf 9150485880549023481910) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15906676901) (lf 141297579884570) (lf 15906676901) (lf 15906676901))) (node (node (lf 810733705035423876) (lf 3211625) (lf 945846087204782116) (lf 810733705035423876)) (node (lf 7583703087) (lf 9371720695450234617886) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300559) (lf 9371873843126332932172) (lf 114912858300559) (lf 114912858300559)) (node (lf 1648386740367253582) (lf 107762944999492) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 981886983952621706) (lf 1117009268907638868) (lf 1044928579823796266) (lf 981886983952621706)) (node (lf 16711622825) (lf 9150404808059149271080) (lf 16711622825) (lf 16711622825)) (node (lf 14967038163) (lf 882794046778015752) (lf 14967038163) (lf 14967038163)) (node (lf 69827377979451) (lf 7231871349203642138632) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 900803498022609028) (lf 3178773) (lf 7231889366900686536718) (lf 900803498022609028)) (node (lf 1324087980348211239) (lf 7379472332187444281368) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1450145) (lf 9297996778346138517550) (lf 1450145) (lf 1450145)) (node (lf 6375989279) (lf 945844442366623764) (lf 6375989279) (lf 6375989279))) (node (node (lf 927828394321764490) (lf 3522881) (lf 1044917583901933590) (lf 927828394321764490)) (node (lf 130304007577771) (lf 6862999529118679597084) (lf 130304007577771) (lf 130304007577771)) (node (lf 8634058124478226456770) (lf 8043699252721969889338) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 128108608430249) (lf 1071946882073083940) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 118208171548823) (lf 3506545) (lf 7453367402570055188518) (lf 118208171548823)) (node (lf 1491124) (lf 8043600158137004769310) (lf 1491124) (lf 1491124)) (node (lf 5436465169) (lf 9371927887421373104206) (lf 5436465169) (lf 5436465169)) (node (lf 62129856946281) (lf 1157540566511796298) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 121506572230797) (lf 7379400270195359711248) (lf 1062957271984472132) (lf 121506572230797)) (node (lf 16845889723) (lf 918826690477129768) (lf 16845889723) (lf 16845889723)) (node (lf 14564384921) (lf 725157614727577612) (lf 14564384921) (lf 14564384921)) (node (lf 1144052860663316666) (lf 945830694041993224) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 24740957921293) (lf 3440925) (lf 8707809036785230168078) (lf 24740957921293)) (node (lf 128104447402149) (lf 8043681219631762702360) (lf 128104447402149) (lf 128104447402149)) (node (lf 125908377215173) (lf 954858786031042606) (lf 125908377215173) (lf 125908377215173)) (node (lf 761945) (lf 141297311072278) (lf 761945) (lf 761945))) (node (node (lf 82209907429036952849072136) (lf 3195211) (lf 7748380193164053757978) (lf 82209907429036952849072136)) (node (lf 8707709976289488486540) (lf 9150422815860589019164) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947084) (lf 9371927876426256826426) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 1157552658723962918) (lf 16040943787) (lf 16040943787))) (node (node (lf 84628054252200188107194376) (lf 3506557) (lf 909818391979180070) (lf 84628054252200188107194376)) (node (lf 846777897163456660) (lf 918821192918990878) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 981902380739748034) (lf 1135026961187209306) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 7852433461) (lf 141302814376040) (lf 7852433461) (lf 7852433461))) (node (node (lf 52231030431767) (lf 7527046280379342618640) (lf 129750157590598) (lf 52231030431767)) (node (lf 12685107373) (lf 1134999473396514856) (lf 12685107373) (lf 12685107373)) (node (lf 104575551798932480008470554) (lf 88520081850380) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067180253) (lf 8559964867118130970636) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 188425) (lf 1056893) (lf 882782497476739084) (lf 188425)) (node (lf 270353) (lf 8043681215233716191248) (lf 270353) (lf 270353)) (node (lf 17114325179) (lf 9371783753541599313964) (lf 17114325179) (lf 17114325179)) (node (lf 9224362949183415074970) (lf 1157518572252381198) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 95118293049477) (lf 3506473) (lf 1062930883168223252) (lf 95118293049477)) (node (lf 163831125213227) (lf 7526983236581629083676) (lf 163831125213227) (lf 163831125213227)) (node (lf 57729259986953) (lf 9371873829932193398836) (lf 57729259986953) (lf 57729259986953)) (node (lf 9445732885817342951584) (lf 141297579507738) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1243039680132481045) (lf 3539291) (lf 747687705881919524) (lf 1243039680132481045)) (node (lf 131404458746027) (lf 1144000075715706908) (lf 131404458746027) (lf 131404458746027)) (node (lf 8707854109071898083468) (lf 9298122893429356281928) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127393965) (lf 93469293838378) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 102815008792731) (lf 954870335063883822) (lf 909820588183830570) (lf 102815008792731)) (node (lf 8120639541) (lf 7600842277067709333544) (lf 8120639541) (lf 8120639541)) (node (lf 990910679573217476) (lf 1157503178686709768) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 66528306077753) (lf 7748272096877392019464) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 40134926016521) (lf 3358983) (lf 7748308128972945932302) (lf 40134926016521)) (node (lf 125906229469349) (lf 6346382606463792283672) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564861) (lf 1135001672419770412) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 1125988427059118094) (lf 14832804045) (lf 14832804045))) (node (node (lf 5301985295) (lf 3522871) (lf 8707610882799672016918) (lf 5301985295)) (node (lf 59926672416811) (lf 7822194192156302082076) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443753096) (lf 9371900852629469298742) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908967) (lf 1157516374705487908) (lf 1908967) (lf 1908967))) (node (node (lf 954862087519248516) (lf 3244397) (lf 90167738679332) (lf 954862087519248516)) (node (lf 3288670225) (lf 7895990176750040891422) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717199) (lf 9371927886321861476428) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773485263) (lf 111061479538758) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 51129237069845) (lf 1144050657881211000) (lf 9224443987032766529578) (lf 51129237069845)) (node (lf 34638576050203) (lf 837761897184313384) (lf 34638576050203) (lf 34638576050203)) (node (lf 999917878962176150) (lf 909815644542287880) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8523833435) (lf 8707610875103090622472) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 9597722763) (lf 3326229) (lf 765690009763528718) (lf 9597722763)) (node (lf 126455515512999) (lf 7600842268271616311320) (lf 126455515512999) (lf 126455515512999)) (node (lf 1614019) (lf 900815590502498350) (lf 1614019) (lf 1614019)) (node (lf 14967070927) (lf 1157555956050935828) (lf 14967070927) (lf 14967070927))) (node (node (lf 1187857) (lf 3227973) (lf 1125982378402562070) (lf 1187857)) (node (lf 130304812884139) (lf 6863008536317934354460) (lf 130304812884139) (lf 130304812884139)) (node (lf 8634058124478159274122) (lf 8043708259921224646714) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835670185) (lf 1157562554194542628) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117658348617879) (lf 3424633) (lf 882796794214907942) (lf 117658348617879)) (node (lf 33538661720085) (lf 7600896314765679738910) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436416017) (lf 9298276019115222040654) (lf 5436416017) (lf 5436416017)) (node (lf 62129722695729) (lf 1157555959674814538) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 8117414157133615939732) (lf 8043483056850111528976) (lf 1071967769371164742) (lf 8117414157133615939732)) (node (lf 16845856923) (lf 927833889731887144) (lf 16845856923) (lf 16845856923)) (node (lf 14564270233) (lf 725162012774154252) (lf 14564270233) (lf 14564270233)) (node (lf 2072701) (lf 74774575890440) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1206988891270283277) (lf 3359007) (lf 738671707447132180) (lf 1206988891270283277)) (node (lf 128104984289445) (lf 8043699234030272217112) (lf 128104984289445) (lf 128104984289445)) (node (lf 125907840311429) (lf 9371909855430677545006) (lf 125907840311429) (lf 125907840311429)) (node (lf 663585) (lf 1157552657650221078) (lf 663585) (lf 663585))) (node (node (lf 114908697059469) (lf 3342667) (lf 8707628899397204787226) (lf 114908697059469)) (node (lf 61026184060971) (lf 7600977378459460927516) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912724082829) (lf 9298276008120105762874) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023324234301610) (lf 141298385190950) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 119307280507017) (lf 3473791) (lf 8781596026274342125606) (lf 119307280507017)) (node (lf 1396149973036613654) (lf 9298086841542593069086) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 1744981) (lf 9372081016405773746266) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 141303082811500) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86441664369572614550798350) (lf 7379481334988652527632) (lf 1126010965705261130) (lf 86441664369572614550798350)) (node (lf 12685058205) (lf 9372080988917983051816) (lf 12685058205) (lf 12685058205)) (node (lf 121510733439179) (lf 1044923633632083980) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606779068) (lf 738667309400621068) (lf 1153060609606779068) (lf 1153060609606779068)))))))
set_option maxRecDepth 524288 in
private def p43572 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3be29a5cf550a4e3e229a4c067036d4d1e41386eb0e414d16361874aa6870f7c0d75341840606c25ccc6cd17314cfe34d8697002a002425f533d904e20943e98613114d4cee7c493398ed23e1299bc067000d4cd61b08234a6671db47b55331904e1bc4390532f8c7a068c0f0532d883a069c109532b869608dc1455329a6520fa41f28ac4a6532aec1f88af8a64f20842e186490d014c362b4930ca5e31a2441292f0a64b1594003845f096d4c8e2238689042506860d08006a6430ec41ab47198e321ab298fc06101554c7611b8376a63707441bb53198d0220344bd89289beb088c31e8df4a62f22e41b352cb90524b2a98ac22307f2106422e531387620eac1ab53118d66092a987c34505ed4c3623884b6a61701840034df58cbe1a7a6f9cdf31bea1172984c6890d161172983c4710c7e146a982c6d70dba1ab2981c8cf08794c06210835aa5ff1d5c39c52fd85d209325b7cb6f017a02ec59d4b6f96de02e462d52fb85160a543608262a5f3117c24452d7901a4b5c21e52f7884610741ad52f5846e0a52979c87b079220ec46352f18a8a152c37a874ca5df018405352ed907a24d2975c7a525d320dc4af52e792e222ba972c3af25c70ea41ab52e18dea1ab296fc2230c8e02940f052dd92e22432498c83b12621a0296dc4710b514b66318870905a213e445889059266241296bc8cd12f725f44bd52d592e222e2969c95d0f454b467638ec508b94b3e3588488a59b0db412652cb8dbe1eba964c6ed0e49379e6f48de708b94b1e1a583fd046e0bc2962c3f706b14b0e37c85189dbb3b7476f845ca5830894957869708b94afe238859ea57b073c1b3887712c222ea95dc6fb0d594ae635786aca56f0ff41a5845ca56b1adc35c8518830f08940c352b388e212fa945c6ed0d593b867708ee308b920b6416928aa56317749574e4d86e204da725ce4b1c9a1172922c4c5248a0a7a957c2250315083e110841d041d4ab637992aaa53f0fcc94f52ab8d861ab2954c4610dfa137a953c8110d861e6a951c6fb25454a961f08358918325f4460529588c64a52951c3dd056d4a8637986aca53f207c31a843d039e233c94ec97110e94a6e4118765253310f44a9895511a54a5e176824ca52b166c2bd529392e2253a948c06305b6029a488c97d12214a3e451893b92d224ea946d245098d4a2e452829c90570a74451882b12761c42944c82b12761c2a943c827104a358c3988d5aa50b0c1c1868e1ea507209c4128c8d19121c0c63452818d361a44003800f24ff002428f4bc188b2113c00d801505f52efe4148bc117761b2c5df527d860a0a826b8d23b112922b64148d70906720cc45652799066238a453c8a70d8649e293dc007001a0bc293cc02f114e1bcc41388250faa0f741dd87d30bca093c22c84470e961d3429082fd064e14fc7a08f0b24ef132493ad245054149ce34d86890c1e1512938c00d049148b635e86e0a413003c0034cc790521b3c3688cc69ae31b3c3688d7091f3256c47c48a7904e209491692090fa520be4538231105e223290cc833112531de3ab8c76a413482490c9270a4bf209c92f5271805e3d12444c82b111208d2937c82708b2113c03280150a0a1c8417980aea4db08d4935d23b114548663b59218a4c7209c93152698376066c090885790d625a442b52678376066a932c135000d242e492890aa4c70b743915261860e0a7292fc5030e4149762d58792a41348b441388250c1e1f541ee9208a4b7046473052598d361a5c25b86e8a4af1a5c3488017003616a292ac1bb0241493e013802f1c4d48ee4b48888a46325a442152098776118c2f2824f104e1a6c34b8459089e111c19492310d42482478e8f5f24761c847be924f05720bcc17b829f002622ac41888fd098e132427285210d7e3cd47a684870a5212f471c925381f6494602f80d8a49f118c348845b089e493c14f88ab106223f426384eb09ca302c7028f35060a00542458e390b36017c0ef80aea49f1a4422d844f05920b0c7028ed9002609341b881df015e017c0138e38a4773d7c35088270d361a4427084c711fa20c4455829f05420ae418287231c7248ec28e524d802a001a904d2310d420eec2f2882724121c841dd92490bca138490688ab106223f4263924b805e3d02924c02f1e154826127844708b20ca441488270d361a2435f854324123c3c78c8f0b1e423c5c29387571ab248a63b78d5aa4130c1c90688ab106223f492492091e923d2c9148f50a4933d747b08f5b24531d5c914522fa4861322605c827245e302a923d23508d549164559243924a23f2920cecf04d23d6a914c829104e48a291fcd43247b1dbc6a0523b8a3248e600a9222a46f131c237923591ea236e4b488daa467389c6de92251bf148c641488250f2616ec908522f904e1c1c3848c869817302c3818c08a45b1a9c414922b904a486c3ca5229990a1dbc643522783760212912c0090d56488e02f8006a4431394237521b8056486a472c96b11c9487e4ad88a6a43b3acc7af85f11ed5486e01783911ced31264148827189231c43bd8c72a43300bc7a85217859213ac61352159aae1cc46a95213872216fa908c02b005e39da907c82506361d32906c3070541482e78b83071ee5482629384c8a40f0e3c3638794a40b3dac1838ef2a40715741a086cf0ec9480634d86970969) (ReplayFast.packedGroup 6 0x282a9acc301104a33244138ccd08e232ec3818dc9095e3dc296ec6970d224afe08985a8998b158407c4301904a20a418086a10f290c069ab88251052332c41386970d221c841808cc50b8e172c65f92bf19713316180882726ae1c849b58701104a20a46658ccd10361a5c348868925ba044c9ac87790ef632fc647859f025a04cc2818a6b15ce087431a83f326e220d443a896f03961fcc0c78619198a17cc9bbc5f51ead4dc6412882919960e9440d895d0f494d6696e811326d61c044128829199633244138ccd10361a6c22d845926b22b9c10d863507e64b6c3fa843b07460e944b78977177229ac41a883b129e21ec3b381cf0aba158403a8cb91416014c0885359a5ba044c41393570e421c8c9b58701104a20a46658cc910364d643d3895d12be259441a8837107625bc4a8886726e229ac10e817700664db45059375868615843b35371904e2094666881b024e049465f8c8f0c5a4dbe1f687f4a6b30e941cf8a6b024a323a96ec301104e4d5c3908723104a1a4422d844f25ba4d649b2cae7014a078a9acd36b0e0220944148ccb1992209c666881b0d2e116c22a863507e61fd496d896f08760e8c1d28835177229ac4a7818d0ece014c2ae8cb8a5bb20944148ccb104e333434b86910ef2168c65f52db87e618d43d387f524b3257433fc97112dd0c0641393570e421c8c9b58701104a20a46658cc9199a206c348845b089e0c045dc83a3068219fc089925925b61e9c4ae895f106a20dc4b789510ece19e42b087f514160fcc04e9364a5b719fc089882726ae1c84412882919961a5c34885c70b9632fc96d8cb8a4b3209c412882919961dbc666467f904a20a4665830117720e8c2b7882726ae1c84391936b199a206c34b845b08aa4b7465f935926de4dc43d3877b191e19fc92c936d141600ec5359373825a06329b6c69b08b611649b652599052368c6e3859b24b119fe4128cc9068220a466583a326d61c0440d803304e6226c44e88371072254443287670cfe15742b081771972282c0278a6aa6e3206c4138825199a20a4665936b0ade0c045dc83a325ba4d6465f8cc906824d5c39087010d361a5c33d85cb0ece32e44a88471106e226c1398033096d4dbe4128cc9068220a466583a3104e4d5c390872326d61c0440d869b08b611644af8963106e20e44a8889d0ece09cc2b0803314164db604e8110a5bb1de42e3862d0f4e163c96e895ca6b30c0441393570e42138439182b926d620944148ccb199a32fc9ac8e5b0b363ddc798877b26d34cac237535990521afc37153539e721da479e532b91c649e690c823499672244625c92511c10c06412882919964da465c85cb19921574132882726ae1c84270872305724dac66689a308aa113c1808c8f046e0ddc356835b0226312c3bc8cbf0b3604b40998a6b15ce32cc7698f31045e224e449927908dd32ce4138825199a0fcc31a882919960e9410e93570e4608dc9b587011992206c22a86c1265600cc0bb886110c620d441b887512a2073c3b38075066e4d649a94c4b8d7e3dda180c8251052332c65c85cb1992157441393570e421c8c9b58701199a206c22c84470ef60fb41cf8f770f4e1b8436086bd12ba257c77f8f85106a20dc4b789510fea1d9c31a830115ce312c0528cb306514da69ab882513464da436b86aca6d320944d19357104e4dac4148ccb199a3ddc3bd8c8f26d20d6a9b5c825199220a466586cb19721b345dc86c926ae1c044d1881b0d361a5c22c8455089e111c1ad835726d21a8435a86b7097e0a341bb803300a2012c02982630226282c0038a6b043e0d0c2b082ab074a173c0bb8863106e213c4a880f70ec602cc396832ca6d3209c22c84550e461c8411b82950096001c1538091258d4d9e4138825199a20a46658cbf0ef233243658cb90d9a2ee40298cb3258e04f492b4869907a21a29b2c1e315cd4d8e11b828ca6c3012c003535f8dde1a9c3518829104e1a6c37186e1046e4c1c3955357904a20a49ab535d832a1ef475d535b8c6a073a9abc6a70f294d4e41288291996209c666869b0d22116422782f10e461cac35386ef0dc2146c2388cbf0ef24d4a9a8cf191c060b0476a4753904e1a6c34886b700361c8c39586ef0a351d463a986a70ea1495e412844f0d22116c0f18ae713461a6c3448e071cc206ec75b935126a6495c0038f5100ce01bc71e85451ec214a465e5351904a113c348845b03c62b9c7038e6103763adc97dc3db06b532ce41289a30d22116c22a844f196601b400392fb1cc2078c573925706ee4d5a97dcf51104a1a6c34b92fa99673d44703882513461a6c34b869108b6113c75b81e115ce06ec7308cb3264601a400392fb801600646e88f39096e127465c4cb39d6e381c4128691089e116c0f08ae70376398497d869b08b22d640ae819102f232cc0889351141601a403b80d50546304a97dceb7104a268c344845b08b2115422784471d1208445ac81e71c7a01a4003800b25f64b0453553598546312a9abc3db06a5495e412869708b6115492b800d197e063408b8a6aa6a73c84703882508b2113c9a98edaa6ab01b400352fb9c0e209434d845b08b21154227800b002e374408893511db6282c01d8bb905164bec18c8f2126a70bc41608c12a6a338f4412869b08b611646e8810f01c2282a9a7c3df06b54d3678c8f7d060e)) (q (ReplayFast.packedGroup 6 0x2d645fc4bb98d92117c414882508b211546c186cf17fa2d660038ae7803629ae00782949417116422a89a3851a0a4c3b0c00d000d0c060598399043a209440d884f11a203dc21e8a37081e031c64441f79052209c412881b0d2e1a446668cc919961d8465c855d0b961b2c65f8b5914d608741d289a318260cf4382876712a220dc43188ed03ee05dc5e084a483ef07dc03a882516b229ac3b08cb90d36116c22c8033007a044450541f7904a33243b08cb90aba20a466586cb104e33344d18c130e0a206c19e876712a620e449788d312a220dc431894f106a22bc43a83011efe1dec64783f116b229ac1d2821d197e172c22a844f05a208a41bb8113026605cc0fb8ae69347209465f8cc91052332c3b08cb90d960c044138ccd1346116422a844f24ae1dec6478bb919761c0c7b88cc506ee0bcc17d8135257f018c0034cc59052091411b86e89783119495f4bb9904a20a46658b5914d60e9410e87611972172c664855d17822ee403a80a5013a2b9c5058343198a21344278851106a20dc41c887510c6234c49781f702e92ee65e088251052332c4138ccd24ae1dec6478b5914d60e94664876119721b2c2e5855d06021a6c3488459089e147c17d8465045208dc2528bb911e60d0413992dd907a228292bc8251052332c5ac8a6b074a33243b08cb90d96172c2ae8301104e333440d869b0d223dfc3d3870312c632ec41c88ef1782129496e84650a3d2f064128b5914d61d8465c8033007a4db45054b59997e2094664882919961d8465c86cb0b960c044138ccd10361164227938127062f04089812d024e323c57383ed073e1e9c5ac895d05f620d41149316978320946648827199a0c049c18f7f0e0632ec9c08cbf13461a5c34885a91782001c0489256a7074e0465f8761060220944148ccb104e33344d186970d22116422a844f0ef6323c09685a906ee2f0435c800706b6121c04882a705ed4e0665f8825199220a4665876119721b2c1808827199a1a5c348845b08aa113c60987051ee23dfc3bd8c8f025a16a41bb818d0d62003c9bfc28504914b7603a8825199220a4665876119721b2c2e5855d10360e943d3895f106e2d6410e884f15ce0264505834301f12d6603a8825199220a4665876119721b2c2e58827199a206c96d8b590e06282c04e8cba997f2094664882919961d8465c86cb104e33344d18cbf0ef24b749be80150032495a9bed2cf1eed4b764138825199a20a46658cbf0ef233243b08cb90602268c34d869125ba32ec28c851f00ca3dfc382936518254b7638184671e651d8618088251052332c6648827199a4b7465d87030ec232fc9bdc7791efd4d663998f7c8ec31a6c3b080330d2e12f4364937b08f211944128cc925ba32ec2ac8827199a1c0c31889a31036116c22c935900ea13e44808835129e1d9c1a18a0b2472043a9acc82525ba32ec3b080330d36116c22c811126b2282a9bdc76100664de634b869b096d4dae0088006a5bb0c0496e8f7f060220944148ccb104e33344d1869b0d2e1a443bc8cbf08e216a428c851f00224d9e0328006a5bb0c044128cc9104e33344d1869b0d221c1460992dd0a32147c03293658146001a5acc827104a33341f98635199215841a1821f1052332c40d845b0f4e25744af8835106e21d4427892d039a03d4340818f03de02cc9918b58a5bb20946648827199a1c14609937b0ec200cc4148ccb10361a5c348845b08aa113c2328471197e1de42e3862d25ba1b243d3895d106a24342c88113031a29ac08b9364a5bb1d8401992018d361a5c25e4761860220944148ccb1992209c666845908aa1d8436486cd177248046e482950e0a304c11b8c8f0ef63742900c825199220a466587610d9a2ee43648827199a4dac0298051009629ac505821d0ac24b7465d86310e064d6403a80f9109a20d448084f908ca48029acc8251992209c66687030602268c348845b08b2113c701807900f62b9c60981e126aa0bda96ec825199220a466587610d9a2ee40288a0b00a629ac025937926d60c044d1869b0d22116c22792dd0a3e1474238935926ce304c03b8ae703c24dc60378006a6b3209c4128ccd1052332c65f87791c0d4b764128cc90ac220a466585cf043a268c03a80f9109a213c4288835106e20e443a886311a624bc0ba81f715ce023c00341f78286209c4128ccd10361a2422d84470c6a0fcc34081cd087a07dc0c7821116b11d8618088251992209c666869b0d221d843828703182632ec9bd937126b2147c03a809d014a282c573821f068618d41f98cc5109a20d443a92dd039d4dee4128cc9104e33343818cbb0e0a304c18088291996268c34b845b08b2115422783a3074a0e7c9bc8bb914d6323c11b818d02520bec0488006a6e320944148ccb197e209c66687791ba220944148ccb197e171c4138ccd0ef2206c3d3895f106e213c66487610e0632ec3828c1306021a6c348936b198a147c2578f76998b01d404e8a0b043e33123b0c8251052332c1808dc926f23dc42578cc926d61d844a8883711363d2c9b885cf14d6014c5dc802f04e14de61d183a51772014c5355371860237247b884af104a33249b5876112a220dc4af8829199632f640d87a48ec30c044128cc910361a6c34886890ece1d842ac85550ac21cb465d8cbd1416147c07d854aa6d70d041a18bb900a2) (q (ReplayFast.packedGroup 6 0x1e8464c822906e220944138d4b089e1a4422d81e3160e0fcc31a821b0d2e11546658a2b061e00cc01d8cdd831a2a12187c8251a8a15841a088271a96206c22c844704e6226444d8835106e25bc42788d112a21fd407b843d0eca02cc187832f2505332e4128d45068220a46a4881b0d36116c22c81110066013c1398a85113a173c41c8cc992c61e9a662c8250f42326463483c1104e352c6a2869b08b6116411b823d050a30bc0888b51145532f635988290d8209dc37147a1904a209c6a588291a920e7c1f6877b0452206c1b188b9106a25743d04c69904a209c6a588291a921cae3b78f7687831cac1ae83c1104e1c9c15c8825105235246a58d450d361a5c22c844f197a1de463482f126621abc35a8cc50d9612d46864cc59da64da47984c69904a20a46a488271a961de469c872b07821c9c3808d45103611642238229046e0b741228bdb0e424d1c1d183410d9a1bb49af8f171b1e3dcc7bd87e5198a00cc139889b106e23444a8843d0ece0c242aa856118d234dc51580cb065933161e0872b104e1c9c122872126be20a44128d491a8a08dc5ed86cd0d361a5c22d845908aa04446e38a2b00764dcc5424cbd8e560f044138727104a20a46a48d45197a08dc1228bdb0e421b3435386e31eed1cae1e0872b104e1c9c41289b1105235246a58d450d36116c22c8c990ef6381c65e82dd0d6e1c849a3824b0dda1bbc7c688ed197e09d40888dd11456038499b8e3c997f3e14790882508b2111c1948eff060e31a265ec8270e4e0ae422c844f05e23b6c99886af0d6a3ddc79c86cb0d9a323e2358bb9996608c21e0c72b104e1c9c3808825136220a46a48d4b1a8a206c348845b089e01d417682e1177200cc65d8c8f197a32641f6839f1e423ddc6ca86cb0d9a34345ed805100a628ac54283430ac2173c07c884d109e214441a8837107225bc43188d30fea1fbc0bb843d0c6a044c1e08b0703be068466e4cbd80ea209c39382ed177200cc65d8c8f0e5620944d888291a92352c6a2845b08aa113c7bb8d9506ee1b2c36681131a1a2f6c0288053000e28ac542806100be02341a183a526463adc71e8b07253e07b45bc4cbb905220946a488271a961154227877b0ef2326469c8377022604cc0968b07150a086c31a83f3039e173c1d28177197321d44b88860977320a44128d49104e352c65c877b1772326265cc8270e4e0bb441488251a92351422c8455191e0a545ed86cd1eed323e413872705c201d438088251a8a206c34d868908b2111c36486af0e424d1c37686ef191e2c1c04c8a2b043e0d0c2b0876712ae20ec42980f501660cb42a48c69017a34da647c825104e352c40d86910d12113c223821b0c6a0fcc3fa8977107621ec0e6818f07c2187466e81951a7d304e41c89529773209c39382ed00ea1cac41289b1105235246a58455089e1de41bb8d39022604cc0968b07150a086c31a83f3039e173c1d28875106a21840bb8bb917b600ec5158bc18112001a5dcc825104e352c4148d490ef234e422a872705da113c1bb8133160e0fcc38086351036086c0898075039e21ec41d89770fe60b8439589b108b20a5435787210dde4c2c476c7b1104a209c6a586910d12113c22383e10c3a33743de8d3e8e57209c393882508aa113c47680110e5600245dc8c9900260dda395c829104a35246a286c90d964cfc68647278e561a8c3934bb9905220946a4839f104e352c3bd870110361a5c22d845511da027c0088b07031a4b6c2e78a8491db1c0441488251a92209c6a58d4510361a5c348845b08aa113c476800d048608e400b8c9917b606340f1877b073e1b345428b070b9e4b6a476c701105220946a488271a96351434d869708b2113c17893310d5e1ad44768c990ef63ddc36586cd1a1a2f6c02584be91db20a44128d49104e352c6a2881b0d361a5c22a844f06ee04a409a800b025e2a1469c84bf160e173c1d2877911da34325cac00905f52e1622c844f05f6018c1794b5183720ae438280770162380a59bc8290dc6014c37046e990523ddc76d82850dcf1ba435086e693e336f46dc849b1b8d26e63d384a512c6255447748ed8d964b6a3a9c2ed0e45031e0a181f7028e0c040a681130d12116c22380c711da1d4c10a48ed892a044c4148827104a11542278b9717262e545c286cb0ef204647bf8dd11eee2d4435786e9050a0dda3a9c4470d12050c22d821100ce07dc089814d11da1154227835706ee1d4c00348ed904a1a5c34484630b7e26e23a9c013048600343a98dc886032094344845b088e15742af8553172628dc6ae80c90429031e34b86910b52117c2d18399104a1a6c344845b08b2111c18080c7042a2e4c19e8343166e27c4087810d011223a60048006818f1a5c34885a908be209434d845b08b2031c5c9833706862d1c4f880c5000e48e40078110818f1a5c34885a908ca20a4412868908b6111c108806716b21294477883912c632f46c183370686322c0638a3886031194344845b088e23a4180821491d320a4412881b17262e5436584a50ece23b44b08950860302cc2b78465073208744148827104a206c344845b088e08440c7806716b2129447488ed11de210441b88391232213c4a8896301ee1d9c51b8d851b0635cc18080c90f4e15d43f287ed1aba35e432585f896b3117c412845908aa1b245dc86cb0da2) (ReplayFast.packedGroup 6 0xf0641486e7104a360c5468bf91a521b440208dc6867b1c0c3848c40861f20a434d869708b2115414584b70d821b82022c30f078220946a288271a960cf43828c2f170a0114665483d8ef6496a19ec3c1061e0fc403a883d067928ae2578486936311bc476ccb304651fb641486c104f61b8a19ec3f1008a0c3c1e0882513621a4422d844f0fda0cf41c68007170a018402f8cdd03be4c8c0ae812506ad0cf61f88045104a26c4911833c8fdb0f046e4830f1daa209422c845511d90cf619e86c9104a351434d845908b6043c5158343103615843b38953107224bc4698951106e257c1e08e351b2220a46a488271a961a2422a844f088e3a0c9608215150a2de42e783a503ea07cc3d386810fda10f241ec03319763dfa1f8c045061e0f0441289b1104e352c6a2869108b6116422782fb185e1c149a8883d14562d441f88b0691db0a2c77c826717b520f618783c1104a35144138d4b089e116417d8c2f0e0a4d4402289b10d36116c418c10d012701a40034045867a0c3c1e08825104e352c6a288290d22116c22c844f012620c417d8c2f0e0a380c6e4800b03c62c1c03b8a2b008a011c373483181260cf4364830f078220a44128d49104e352c6a2881b0d2e116c22a80750012004465d8dc91b1206343828a85185e173c1d280950f4e28ac4b383430ac203e4168c83d10a9024e18783c1104a209c6a58d450d2e116c22a844f006631a4008818d150a0b445158095012630bc58387051cba04541bb8c9885a320a44128d4908b61154019869718d200440c68a85074a173c00a8075067a23b436483c1104e352c6a283430ac200f41688c2f013e2c1c4188c990ef604547304831889e0c3c22a837685a3206c38282d10ece3ccc4a8846b106e23844af88310f4e22443bd823298d300cc22a8459061e20944768bdb051600041e088271a96351434d869108b6113c17d8111185e28ac38293511c0601dc0708b071c6a078418c82af033e0352476c033061e0f0441288271a96351434d869708b6116422a844f11da0bec0888c2f14561c1401d8ed51c062a141158077031a32640978b0691db20a44128d49074600cc19e86c9061e209c6a58d4510361a5c22d8455089e00440c68a850b9e00ec5158377012a024c64c8c2f160e1dec38292da867b0c3c1e08829104a35246a28459089e0cf417d88ed17b61b34634933f001202546868dc7007e28aa634c825061e0f0419e8b85199523b61878459067a115414a83c1089e116418782fb00122e1469f433d861e0f0441289b1105235244138d4b1a8a1a4422d845908aa113c61787051ee21b2c3668d0d17b60a540198051009628ac5a88b07067a4d441f8d35503c10cf64128d45145615841e088271a9630bc3828d9107e20cf4187881b00ea02ac65d80f900c60194030884d11da20d44b787ee861f0f0441288291a92209c6a58d45061e004c6348bdb0d9a32fc61782490e0a1acc7b84cbf905220946a488271a961dbc6628245061e0b6c41488251a9235146348bdb0d9a3ddc65e86e30d7a32fa662c829104a35246a28c6917b61b341878013104e352c64c824b0ef61acc7bb4c69861e01d41148825105235244138d4b1a8a206c6348d0d0b96157436582d1185e08dc64c877b07da0e7c3d38d8f12b90b4619e870507e20b443b39293115d31a61878075045220944138d4b1a8a331401980511456087c1a1856101f2213441a88af18d2326411b8c2f0e0a0fc41684c69904a33140298a8500a228ac4148d49104e352c3bd8c68998b0c3c0098825136220a46a488271a961a4422d844f198a1dec3bc8c991a7208dc66e81331b2b4c2c0ef4cdd8d36116c22c80b1015e017c0874cc5861e004c03a8229105220946a488271a961a6c34b845b08b211546ca8a2b021e017c6628b07015e18d41f9823719320e7c9008113022a3372900c21b2579331618783c1104a209c6a58d45013233126cac3c1104a209c6a58d451b2a08dc6624d95904a35142b08343043e0c3c03a8229105235244138d4b10361a5c22d845519320fb41cf8c69150a06340898367117222ec41a8837109a233c43b80f5087a36549ad8b069b2b02cc412845b03a24c8c5bc81ed1d6d31a6412830f00261a4422d844f18d2044c08a8b0703be018469f4d8f906a22e41b14d3f904a332e4d8800698d320a44128d490b9e0e7c4138d4b07da35142b08343043e0c3c03a822910361a2422d844706ce22e441a884d10c2233c07a8173087a02cc0a181f3042a2de2187c229105220946a488271a96351434d86970d22116c227830f0d921b2c3668d0d17b61e845158c69043e332c11b8c9907da34fc0f18b07097a0e7c0198053150a173c08a817706ce4b544304d3f905220946a4839f104e352c1f68d450d9a2f6c3658d0d02260d9c45c883510c234fc0198053150a173c0bb4d3f8d92480269bc6f7241d332e63488251a8a0f044138d4b198b30bc3828f7e98d320944148d491a8a0c3c3658d0d0d9a2f6c3d08a2b0782209c6a5869108b6113c3bd8779193234e411b823d185e2d44583813303c51e8634d845b08b20144088430f878220a44128d49104e352c6a2869108b6113c3d08c99061e08dc6628c2f160e1c140f18f7f02661de469c430f904a20a46a488271a961dbc63486b310521b8c35e88251a922f6c1d186e7197a)))) (q (q (ReplayFast.packedGroup 6 0x22f43d14cdd86a233f2207c8cf0436209c4128d8507e6206c4ae88291b06170c969843d12561a5c22d8455089e0634207800d06ed103e41289bd000e20944148d830b86209c6c28635043603cc40d869b0d12103c5c98655082a1a04644855b0aae0fc46ae80d1099e1512207c8250d12116c0aa81f7080e103c67e8c89019a4cb2024c45b08aa1a5c0c68033104a20a46c185c3125621344138d850c6a086c4de881b00a60124694855f0d024c9c07b86551af202cc5c98cdd26454b4e0798825137a1a5c22d845508760cfc19d833517f2310464492c7054a4b4c0c68049000d4b4e41288291b06206c45e817925a61e9a6f0c82501ce32b44ae88cf104e36141f9821b01e620a46c1881b0d36116c22c815702b22e4c0fb839b082210f46f088bd02f204b40888d67146e171c19f833b0f4e2fe462092d38d92363a6f0c82501ce32b4440821b01e620a46c1869b0d2e116c22c8455031a37849698a37009a04349c486e70166396c70081bb03f54b4e0798825137a0cfc19d833517f231046448049258e0a940034de1904a013c0298a37067e2fe2073c8cf1102218441388251b0a0fcc10d80f31052360c40d869b08b611643bd839f270a2a3496986730b86172c6b98d291d12055c0ac8b9303ee104421e82010166043451b80e7104a1a5c22a8433067e038c5fc820100a62e4c0ab92ae81cf20944148d8325a6172c69485c31ae619cc4309385151a0e7c4678881104e36141f9821b01e6206c6f0815702b22e4c0fb8411087a080419f80e717f2014c6cd5389809a013c5ea52d3904a20a46c1839f104e36143bd881b25a54e1e41289bd008a121c03c804f146d4e161cf821b0b9e04540b95383843a18d408a920e81e703cc903c829104a481a44ec955113932fe10e8cbea7032584431537b8d36116c22c80cb021d20f641388251b0a20a46c186970d221154227883ca53f4a7c7a848d191a210f265dc45b00be32ea079c82501e626f40038827104a116c22c844700c6017c030937b064e4c8c6448b93017228dc0458089008a1c9c19e8f1926da3be2079c82501e62a344138d851052360c34b869108aa113c0098011002a20f62d483771ace20f4656537b904e20946c286910d12113c223806300be01840328e1b114e0f8430e8e4126e733f49b7c7bd1af14db64128459088e02cc182832719114d7e0098006a6b70d4465652f1904a1a6c9788750a6ab08740bb80f9267f218c4b0884e8673359c0998cac84571a6c34b845908aa0a4c25e83c0824f17d46bc40f381e607e441289bd000e08ac02f806100ca049c58f8339117b209c4128d851052360c3bc877b1ace04b4656422b83f203cc41289bd000e017c0308065024e2c7c115833891330c2c77e437b92fa22f219cc827104a36141f9863508b64c8c5c981431052360c40d86910d123adc71e819303da35e430e87b1114e1fc477f896d071a21040fb88bd07360dea115c82508b64c8c5c988271b0a26f44148d830d2e1a4434487790ef6359c65685a3045605942be838d06a2187467e88a703223a4a115c82508b64c8c5c9869b0d1215d46bc8545032635747098ea30a523a7a0fcc69708b611540088009031903ce22c8455089e111c07992c0824f209c4128d851052360c348845b089e0184047808d03be01143938c41024e1c249bd8d6681e7002441289bd000e116c22a86970312044c41388251b0a20a46c18689088e017c10a8b9301e62c7c093808f011a359c022872718821de43848f7e81e7086402f8063006601d441388251b0a20a46c1881b08b2111c31a83f3241e21d441a8899119e03cc62081f917f20e8c19c843d082a10442058c8903ee33f4193824f06a209bc1158cac83f320944148d8300a601346948a37067607e2079c827104a361431a821900ea483c43a8835109a019402f80330d361a240448091146e01142ad80f3017615146ae41f9904a209c6c286350abe206c2e5821b12561a0432a8d73119e21341f9869708aa03e407a8033007a07e4546843d255e0e6c0ac81f6a62f209434d869108b61164227851b09a201ac03784cf1af204340f093231aba28dc58f8b930176064c70952f59266219a975d2bd25aa126c905d20b1ded4b567758f0b060e3d3295ecf071e6a0c1c773529f9ba2127479c529380d6001a01fc6cf007d4a0e41286c506461d3292dcf491eb6149c7b9525782b24aba907c3f3039d154641285590aa23572542c77b26dd27c654289f11e52127c7984c2f9052099436686e71eed2f564128bd50d9630ba5eac82517aa34a2900c8290d7e1b826c7c45908aa4bd26c4c829104e1abc37086a70e45352668689289a8b1a0469fc86312c224b269cc83910a134364be887e99bb06a40034ccb80e2001a662c827104a20a46c38d690b8e156440d869b0d2e3ccc2338d2d096a12dc3648cc50dba2ffc1a083a30ece4bac4a84cc59e961fb40178ef8997f05dc65c81ce997701849914b85970a001a5bcc17902c52a164f884a115090cf64138825067a2de46c24cb388b2113c17d833d160d326603882f698d3044451b4c2f8da22fe25eac6cd17a900fe01f8dc697b7209c41288291b0e361434d8697097e34b4365803d1b8d2de63838c44960f209c4128d850d36116c22c844f02220bec51d8c4500f61c1c701433d904a0cf2542c49d1e91) (q (ReplayFast.packedGroup 6 0x113c1f987f506ee044c90787791ace04d415480f3137a1a6c22d8459057201dc51b810d000e3db423d9316881f0aa40738049106a21d40798825137a1a6c348845908aa113c22382fb0a3e147462084f31062379c1618df100e24a0427a840f1ace11c4694483189e62094079844f08b2039c17d8c410d221a6c154851d137a116c03b82c9059628dc761811100e24a02279c82501e6113c22c80e705f63104348869b055214744de845b1c064d4403b8071146e4a0408842a981ce03cc4128459089e011415482fb18820cf4166c07d1c050aa602280e7009220d44b78875104e20946c283f30c6a086c07989bd1052360c40d869b08b6116422a844f0e021c9c54287f505e232b43bc83771ace044c09a920f00f220c451b40e7809220d44b78901104e20946c283f30c6a03cc4de88291b06206c34d86970d221a2422d845901ce003415487010d6e2a143fa87f3195a1de43d88d67059a011439093470dde0dc42d484650a8635742a884f309f2130c03c8d79146e22bc30e446799fa18749b742cd904a209c6c288291b060fcc024883512de18d440d82a90e021fd43bc8d67150a32b416686970d2211c41b885a885530b34073800d009220d44868827104a361431a80f3137a20a46c1869b0d22116422782a90a3e147423284710d72359c3bc85c70b22045c54680532502326412442a981ce003402284770552039c022800d104a03cc4de845908aa113c2238df31c06139419e8dfd19960bda154c0e7008a00340798825104e36144de8459089e119c23b8e030fc20cf40038e0905ee0aa415387d488ef03cc41289bd0d36116c22c844f00f201f451b8c41021a024c17b446781ce0b34024883508ce11dc00688251052360c9939387151a173c96c532781e6381a96cc82510360b3423b80e7001a00cc10d88291b064e1c54683a502ea219c41d89650f45119e022800d12de209c4128d8507e618d407989bd1052360c40d8459089e359c3bc85c70fea0cf417b92d908ce1ae424552d9921a21d431a821b241e13c42c8446781e620944de845908aa113c2238117151a013c0038a3700e201e46fe84e51be50b36073800d009220d44b78827104a36141f9863501e626f44148d8310361a6c3488d29059a359c3bc87f50e024b4c28f804508ce3ce2969c6b909113786380869b0d221164227806d00de0bdc1b1c51d067a0112166c229009220d445c8827104a36141f988291b06378496982cd195a1dec1cf8362a5a7039c00680f3104a26f44148d830d36116c22c8bd50dce38040dd80591d5622be99b810c859b378408980e7001a08a4024883512de22bc412823f046e09d41428c41059a20944de86970d2216a42438f6d14150b3641388251b0a0fcc079869b08b611640868a3700ee0cec6f682cd1bb20a5c9b64f6d904e20946c283f30c6a03cc40d869b0d221a24227844700d2019c035851d0e021c8c3f986ed0c3a0f849b94de18452012441a88b9104e20946c283f31052360c1b38cad06e220a441286970d2239142d186558b760e443cb455b904a037c03b855b18810d9e3bd839f06cd156e006823700b1039e024883510ea209c4128d850c6a086c07988291b061a6c22d8459022228dc27a8d670caa1dec656855b241e01dc620823701ce34a41e0812d0b85039e07988250d36116422d8111146e209c6c286350436012441a88750caa20a46c1877b195a156c907807907e213d46b3869701ce4aca2adc82509ea359c34d845908b603cc0888a37120221d44138d850c6a1a5c3488455022637840c685a9151a1194238804500f2156c7b684f88cab2094024883509ea359c34d845908b603cc0888a3712de21d44138d8507e618d440d869708aa1fc43fa87010caa044c0c68a8d022a32b46f080e7097e11c402280791edb0cf46cd823700762fe26f0c82508b6115434b8113031a2a3408a8cad0d3611640798111146e34a41e0840f046e01dc62046558f62209434d845908b603cc0888a37104e36141f9863504361a44344920f039601e40c783f10a3e11c469485c30b36186c7b685f31af1170e412869b08b2116c0798111146e1a5c22a818d1b4600f454644f5904a1a6c22c845b01e6044451b896f121a21d44138d8507e618d410d88291b06206c34887790b8e1fd43808127241e164403c84650a3e0fc2093c8250d2e116c22a8113022e049a207c8250d36116422d80f3022228dc4138d8507e618d410d869708aa073c6cd8113007a049e0c68a8c81cf32f4412869b08b2116c0798111146e012441a890110ea209c6c283f30c6a086c348868926f21194238804500f2156c0e68ded09ea063c45384c11c1218740934049904e20946c283f3043603cc4148d830d361a5c348845b08b221840738cad00922a342e783a502ea05cc0198113022e04446b38a37007600f45fc8d29081e08a411b8c4100ee16a419d846508e201142ad92d8881f1154074c44f06ed012634b845b08aa01240c488bd1d1101264ae80f3104a20a46c1881b0d36116c22c8de11ae6170c0248a3702224e240268bf907461e92024c8251052360c6f08d730b86039c656895d125622044138d850c6a086c079881b25a6103c21883a307362fe40fb804902aa05e45c986550d02080407480e51b35103e4ae882501ce32b44148d831bc235cc2e1881b081e) (ReplayFast.packedGroup 6 0x1f8419e836708ee0bdc70486fb07b6184c3ec44f390ea20d44ae8825006603b46b3822b151a20a46c185cf074a206c3d143679d4613ac6f24363843620c2115c1f701d601240a18827104a36141f98635043603cc4148d8310361a6c34b869108b6116422a844f031222f40968113195a072c43b887b106e20ec45d897706ce1fd4114870105f60d8a0fbc0eb0092050c07988250d361a5c348868908b61154223818f04222e4c0c8819319fa35e430c84f3151a062445e859b1c0e3ce47b0851b09ce0112076c0eb0092050c41388251b0a0fcc31a88291b06206c34b86910d12116c22a84470ef2171c076818f04222e4c0c98d790c3a18643d8856f0fe225cc41b890f0b1e044c08b81f681db20944148d830b8e209c6c2877901d601240a183f30c6a086c079881b0d361a5c348845b08aa20f454681890226072c43b887b106e20ec48789770b221fd4232851b008a13c470340eb8092050c41388251b0a0fcc31a88291b061a5c22d845501d6063c115803301da359c41e8a8d09ea062241ec5c704360e9408b883182ee32e40e544f5904a08ac075806f137a119e005800681db08ac075882501da35e4308806f0d2e1a442cf8825137a48221b2c0bb1c6908ae41280eb031e0d941158d6686cb20944148d8308b2111c22784550092050c9608a8d074a173c34d845b01e6044451b88271b0a0fcc31a821b10361a5c3bc811709ea072c41a887710c2257441b81770f4e243c01e86c90b2234a423284be84572094075806f137a001c4128459088e113c22a804902864b04546869b08b603cc0888a3701d603b46bc86110c2a08ac694803d1baa1db46e1422b8d2e1a4423c859e81db03ac03780490286209c4128d8507e606e44de88291b06206c34b868908b2115422784470bca03b433986491ae616fc0da80070af6481c23392c1151a08ac1d286c90d7e1e943ca895d06a220d465688b90ef604541b244678d2e1a44005800f0b5103b62f280eb00de06e40da85e501d601bc0c78049028620944de86970d22116c22a8467031203b45468115022e32b46b3835126ae137441885030b5117de178872288cf1794075806f07b6063c2608827104a36141f98635043603cc4de869b0d2211642278113039621cc43d8841107624644bb85f70ade119c17b8c41000e005c00c851f055120c6075806f01e620944de869b0d22137428f840f000d119e075806f104e20946c283f30c6a26f44148d8310361a5c34887010dde1fd426e87790a06167c6b340ed8092050c07988250d2e116c22a81891bba03b454641f783122a32075c049028603cc41388250d12116c2238211172603ac6bc81930c9e37942338a8d028e07dc0768115195a20c475d86f90fa520c641388251b0a1ef466e40ed904a20a46c183a50b9e209c6c283f30c6a086c079881b0d36116c22c81cb10ea20d4430892b02ee1a0401980ed18d1119e41284470d1201240a1845b04222e4c0c9869708aa20c2075c0490286209434b845b08aa03ac2338a8d1063062445e8eb688cf03ac41284470d1201240a1845b04222e4c4138d851052360c34881491ae620c42338d670aea186c37c87d4906320944148d8301d6209c6c284f31ace119e3bc8eb681d7209422386890092050c22d8211172626f422781eb032233f441e8d6710622a3408b84670f620f8403880eb000d20c6412883d1ace111c34480490286116c1088b93032233f40f5869708aa113c95781890016044c418846700e21ec41f0483d904a111c34480490286116c1088b93032233f434b845509e62a340c48825088e1a24024814308b608445c9819119fa13cc54681e7117a04ac418806b1c7920c641285c3937a001a279c825088e1a24024814308b608445c988271b0a20a46c1881b0d22173c1d28149028e35cc0fb85750c361ec423e877b26b511f61f986350fe249643d14467904e20946c283f30c6a086c07988291b06206c34d845b08b21de42e387f112de25cc4bb8835106e20ec430892b121e21ec3408591241e13b41f884cb1aba155c2a98a371a5204443d0804f00662fe454683a302ed03ae41284470d1201240a1845b04222e4c0f581e90d2e1154233847d1ace13cc0c480eb151a003c41e44f3904a20a46c185c70092050c4138d8507e618d410d80f310361a6c22d845908aa113c22381130016044496084f5146e2a3441a83a510c2233c4958177087a03bc340447d904a111c344814308b608445c986970d2211f40958019151a05246b985750b3d11f641284470d12050c22d821117261a5c348845503122a340a48d730aea168a233c0490286209434b869108b6115400b800d0036062454681491ae603ac6b381278aea1682075c8251052360c22d84550092050c34b8189151a0e9434d845901e6044451b88271b0a0fcc10d881b09ea049c41a8ddd1b46233c075843c881f209400c800f08ea11f46948d67024e170a154c44f08b20bc441380450e4e0cf49a841358d66039e35f86ac8093209c4128d8507e618d410d80f3137a20a46c1881b08b211542278049106a21d44b780e7081e1c0454287f50fe632b43bc83771ace044c09a81cb031e0aa462082f1000e1ec441388251b0a1a443448071054e119a154c827104a361431a821b009220d443a845501ce206c4148d8312de103c3808a85195a))) (q (ReplayFast.packedGroup 6 0x5e445e8f771c663d2472d887b094a23c4499895711d61d94901834317fe013451d48eb904e209434d86890e5a14bc2a58d6290f7209c41286970d2211942c6887a917b162c41288270dd22a3c0bc88291b0e34b42e580490aba206c22a844f0dce09ec142804d06ee28ec6578343073e21d439686bd0eca1b844a986b112aa22bc66448758d361a2422c844710e922be41388251052361c34b869108aa113c1bb85a90fb332bc3be8d688dd3209c41288291b0e206c1d28d2d0b9600cc2c58143043a05d4433893312ca1e922c5c827104a34b4019845b0d12111c10a8b97115e2a3c3748f771c66162c73f46e9904a209c4578a8f1a5a00cc4e088290dce09ec14286e90fb2002c02b88bd000d1f6641388251052361c1d2804910361a5c3488455089e0ddc65788eb0fb23984232811910f51ba64128827115e2a3c344844708b608545cb8d2d00661ba4735858b1c2d23ae41388250d12111c22d8215172e0d847228e0d0b1707d42c548cf9efe3b541b08e5c917b1a6c22c845b021a209c4128689088e022c044806500c6352c6c48545064e0cf46468751269922be41388250d12111c22d8215172e08640248d2d0aba00cc4e0882910361a5c22a818900162184373827b050a013451d8343000e22bc07b88531266255c45c88bb8e024dd245cce17104e20944e08007170a311471a82cb058637640318e1e915f209c412869b0d12116422380bb0172358c646854500e20c9a430c827104a1a24223845b042a2e5c4e0869b1c663d2473f81e71d56001c03788608b17086441388251052361c2e580490d96157440d86970d220e943d2895f12c625944b08955126624b447788670d0212940bb858b08ca21fe089887b8b5235a243ac54b065e2102430cf5b0a8a14a46b14841904e20946b18049191a1ccc41388251ac632343a880bd1c7120f64ab883b9266214a41cc3430ac203d241bc4f10a3e352a41ac5f11afd20c61d183a517fe014c54747d98aba1b2c2e589b88b8704a400341c7843e02ec32b80f5109621444be895510fe21e40ff842f038d00fe0248827104a1a6c34b845908aa0a5425e8bff007e34b22c8c2c31da503b641380ed0089156e0248827104a1c1403b8b228aa325dc27ac93310f513ce37e86ac845708ac58e8afb032e2aba115c22b16da064c67b44779d661d5c755440f9c023aac0dd8e5a87e311c428f43c1832e3aea1b1c827104a1a44344861d0dda1f52063c827008a1c9c19e80c686734a643b34301809220a44128d010d9a2f12115c19503222e3a079c82501e62b520fbcf031d263b8c0a0c3c5053d03ce4138825191a320c9ae8c5881d7065475d40c7904a11642278e0305ee030e06189e300fa27f2061c07900f62b1a024c44f01e61a4422d882500922c7c0f180c70016030c0f088271b0a26f400381a11bc24cbc67e8f7f1af21ef47c686ed0fb1031e06180f31c0e209434d845908b603cc0888a3701861a442278049163e07840f186971ba2038471e8067018e2a3401e8d2901d6006425b40eb904a116c0798691089e012458f81e100ce170a063c0f3104a012458f844f0d22116c0f189bd0246001a061c44f01e61a4422d882500922c7c0f188271b0a20a46c187790ef60ce2024c0f3104e20946c288291b061a6c22d845908aa113c22380490286030c08892c1146e2a34063804500f2366c01e803b1a522fe4703877b195a03ac076c727067a380a075c459089e363c11b92c70dba4cc417d40c7904a20a46c18459088e113c22a80490286030c9608a8d074a173c34d845b01e6044451b80eb104e36141f98635018e1de43bd8d67195a07dc9838d29078200f46cd836300ee044c98e8c40818f1a6c07980eb0d22146c207851d0e0220944148d8308b2111c22784550092050c06192c1151a0e942e7845b022228dc0dc88271b0a206c6e892db1c0e05a401e803b0d9201dc7308d2917f231049838d8f0281030e10d8827104a361431a83f3006603b46b381f7018607341158a8d1052360c2e783a506c60454656811301d603cc4de869b0d2e1a44344845b08b2115422785a906ee003c35c80c7008a01e423b8a37268e04342a180071aba019c7518e9f0a4e3aca063c827104a361431a83f3006603b46b381f704562a344148d830b9e0e941b181130d2e1a4408a8cad08aa113c2d4800f06ee086c06181cd01d6012407989bd0d36116c22c84710a3a34a42ad8701018e28dc1a8810d19fa001c02d806700d2031411b8e9719120a6462040c3904a00cc0768d6704562a344138d850c6a0fcc0fb88291b06173c1d28363022a32b408980eb0092050c079881b0d361a5c348868910ea21ec41a883b11d625dc2d185a908ca030c1f884710a3a34a438080c70fe60d443d88cfd0f7a35e430e85751ae605245c9830103522d6425240c3904e20946c2863507e600cc0768d6703ee08ac54688291b06173c1d2836302261a5c34884f3022a32b422a844f06ee16a435c800f08ca21e441c890310ea20d449580eb043603cc4de881b0d361a2422d845909c213d42c8807908ee28dc9a3810d0a86001c6ae855101861a0432b8b928b23138434d868909f2380c2a893470a8513d641288271b0a18d41f9803301da359c0fb822b151a20a46c185cf074a0d8c08986970d2216a4227800f0b4603ac07984590e02) (q (ReplayFast.packedGroup 6 0x1c9a156c011261507d600892be8233209c412845b0d2e1a4422a844f06ee063445785a9195e2a3c73081191ad1071e7bb8ed3104e209422a844f0b15026e1ca816481171adc931408980ea209c41289c10d361a44380809b0a3e2c8c03c8d4a808f0e8c139403f83ea2094413869b08b2116c023810f147620a40e3803f0d621294360808b01121b82045c1c708b2111c41288270d36116c023810f14761a242a58841065a358c0fa803f0d62022c4e08007054a01b415682130e462e5c05d88b881132094413869b08b2116c023810f1476071c01f81f50d6220a425286c10dc61b2404480490ac20d0c6c3881b0d2e113c39692f11a6e1d9412c82f112a63334622895507360aa44b1930d1ad2171c3d244a583ea2094413869b08b2116c023810f147600fc358882908aa21d414583658d7a1b8a0e3c08b104a209c34d845908b6011c0878a3b13821a5c3448447038e12f465e88750d7a4bc419386f70e96332c2a241c781122094413869b08b2116c023810f147620a46c380491a5a1b2c0e38e331b8e038470041c783ea1ae441288270d36116422d8047021e28ec4148cbd038d07d60448825104e1a6c22c845b008e043c51d88290d2e12dc04f8d2d13e232f435981c7a45a21d2045c089104a209c34d845908b6011c0878a3b011600640e2c017013f1a5c34d84b71052209c4128691007e1b9c18786af0a3e2c1c6a5408b81122094413869b08b2116c023810f14761a5c3488455089e06340f18a8f1646027c00d804d1bba368c0708e0c8113011c41388251382116c344844701122e5c1098cbb26164dac0454089904e20944e081c500224d9c0e28113104e20940448b2300ea012434d845908b6011c0878a3b0ac20d0c34886890a8a358c05d81c71c56063c0c981911afe340c30e8e270a4e229c3e88e391c361b143a541f38a0a019405441c5904e20940448b2300ea1a6c22c845b008e043c51d88291b0e012434b868908aa0634547808b013e11940e28d2d097a1ac40fa803b17fe1b5c0f98e0d1caa02e405d88eb191a358c0178e5f0a8a1d047248d37197a49ba0fac047104a209c34d845908b6043c51d80891646027c34b80491052361c03a8455031a2a3c23281c51a5a12f4358808b1b3e36f46d180b9017623ac0f98c8d1ac637343a386e2838b173c2b08343043e1b2c01e80f9094a215446c88f2813f2094413845b08aa1a5c0c68a8f0d361a4425b85a91a5a35a401e81171b45022e41388250d361a5c00a8013096e22bc94f8d2c8113209c41289c10d2e1a4404f8b970116001c00a80110111027e41388251382116c34b86910d12111c1098cbb26164dac00a80898142027c2d480891889022e41288270d36116422d8047021e28ec024868900ca02340478545188a1c9c6a58d630e0e0d92023c827104a20a46c389c10092116c34d86970d22113c01980470d921b2c3668d2d17fe0d0425a805300a2012c5478a3b043a0e942e78561011603e49aa885310aa2144089893311b2255446a893510ca05d40e28d9503e7044c413882508aa113c5918117022a35a4657847106ee08dc05841c5904e2094344844708b6050c10a8b970226206c348844f1bb2078c0f981f5164610f40e286808117209441380491052361c02386cb1a5a1b345ff80511476014c547804b0d361a5c36484b5068200cc22d8691089e01d4045827510ea1cb42aa811303c62c8c03b8115188a08dc657455580ea01242b08827104a20a46c38a8f0b9e0e9410e89c1103605dc433893312ae1d8c04d8b230ab601e46228d4b046e11c4657813d1ad21df4730409b88b61a4422781e11bc2001a045c049104a209c4148d87008e1b345ff86c9010f116422a920705190136413882508b61a4422a844f0226078c1bb8b23022a32ba023c827104a20a46c3804d106201341a08555095e026c4128827008e28ec10f8033010e24cc42980f701f215744ac88d91142254c4aa896310ce20a46c3881b01162ffc0298285151e173c0bb87a7022622ba2aec0750092209c412881b0d361a443b2876711d61c0441b8f288117099403a8829104e209434d869108b2113c1388273049e08a443a86bd0dc61abc28f82fb1a9601ec6224087904a209c0238a3b009a1554257809b068200cc4148d870092206c44f89570eca1cb443a824f04f62ffc1d18270808f01342aa84af0066209c41288291b0e270422d869b08b2011c0868051009e2ffc54783a30116021c0448bc11889022641288271a96012415c87070e4e3312043c825104e022c6a588291b0e173c03a89c10d2e1a442d48113000e021c0448b23188a18cc1f78cbe8117209c41289c10116001a04dc033104e20944148d870092116c34d86970d22116433d86790ac2156451d8d4b021a0144027809d013601d45ff8a8f188a2c8c1d183ef197e045c43f4555809a0d040248827104a206c22d869b0d2e1a2422c8e33096a3d24475855d0eca15842aa85591476358c6a5810d0a0a15122aec69b0d2e013425a800f1eee0d040198827104a20a46c38455089e254c4ac895511b222842ae8a8f00a62ffc1d18273045221840bc858b9cb60ddc1b08cae8abb258c41388251052361c40d83a50b9e1e921a0c049104e20941a0834317fe014451d404d8066209c41288291b0e012440d8d2d0aba172c2c586e9151e) (ReplayFast.packedGroup 6 0x1a242a28830906f316c68a87311a1d20d65b78a189063209422c84470ea21d2c36283268fb300f419d807726a91d9639c84c52486252a3a0c181027912ee1c4835b083a057225cc4b90d2a12ea374c5690c721a7a36bc8230ec917de11281570429170e2b6810c8abb19043ff41e38446078a2adc2a3261d11e61a682f6881f0fcc3f94303801e1ac4515408982b20eac04442398d6a121a0e3c6b5091507162e986650aca1a7a0d3c6811a9208020c5c00b0d261a0c20e8211034e001a095c12b140e0cdc51b412b86860cd46444123802e4c4208cc21b07de01dc0e740ed874a173c3408d3f02e5027e03284d88113175c0c4404d820209f402c403f889e1154348869708b6209441389c1007e013404f80690112048c2d480ed023235a40f18b23023632bc3b0837682472094413803f0112027c03489c108cd046601f8089013e01a40268827104a27047308007001a22ba044c04d104e20944148d8708b61a6c34b869108b2113c07681111476087c08c814302462a3c1d285cf011225844318173022616a40f1855a82471a6c34b804d031612fc364803f104a209c22c845b01da044451d809f00d220a46c389c10092206c3488455031a170c6578007073e048c0958b231ad2171c3be8e070f4e01e44af8d4b12c2147c4a888ba831700fc41288270d36116422d80ed022228ec04f8069009a270434b84551a5a062c547818d038a001a0c5c827104a20a46c385cb0232050c34d845908b603b40888a3b043e0e94044803d12c2218c0ba4119904a209c34d845908b603b40888a3b043e01344148d8710361a5c22a818b151e0e942e78bdb0d9202244b0895f10c61e9c08c8d2d007a36e40bb811310f5046634b869b009a12da044c825104e1a6c22c845b01da044451d804d17b61b2402485610686087c01f80b310361a44427895101ee20e49ba803b0e022ffc28f8d4b08f232cc11c8088813f027c076c825104e03b401f805f038d03b602680090026004408c409f809a209c4128459089e027c076800d00160bc44578c451db6381c1608f2081db1a4434d804d01da146c01f806b081d03b601f809f104e20944e0845b0d2211642278d4b06060bdc62280ed055201f40068b23266e0782181c049104a209c6a58559013e20a46c38459089e111c380872705e21adc39093470d4e1bbc1818a3b0aba014414282751a5a0ca4365920b1919162e7b983071ded15760268827104a20a46c3804917fe1b8c366855c8607027c019803f0166209c41288291b0e012440d845b0d22113c10f834301ee214c428893312aa255c43293750d961b346968bff00a64b1c5478caf074a173c0bb8113022a078c591409f809a209c41288291b0e012422d869b0d2e116422781111476027c6a5847905ee0bc418186b7097e1c8469686ef0d9615767ad8f3109ce380223cc825104e352c622807b01d90c0e3648825104e027c6a5869b08b2116c0888a3b043e013401f80b30092206c22784470e021c9c357937505e21c849a38957197a1bbc499832910a6323441c92bd09ce3c3c77783071ebd027e34d804d0d22147c3808049104a209c34d845908b6044451d85610686087c026803f016620a46c3881b0d2e111c25b809f1a5a1adc36589f10dc24dd465e86bd12ae0ca44998c8d10a64af496a849d01ed013601f80b3104e20944e080491052206c22d869b0d2e1a4422c8455089e01343648479081e017c033806900d60784591821b0b16044451d83430ac20e8c380937512ae24cc42980f7107201e46a583030aba0634547803d022e34b49868d68860720944138691007e11e42078067089e116c02f81e116461a6c22c882913820134034806b0b16044451d8049043602cc40d86c907461c049ba89571266214c41c8077188a01e46a586b10d2e17dc18186e3261a4b1c09f43a38d361a4422c844f05ee1474063430380922094413869b08b2116c01f8479081e017c227869110522704026806900d6162c0888a3b0ac20d0c03381e11646086c3648d870d12111c36086bd0dae0ca42a18bff191a358c1d187331c0a3acc77e8f1d03820c0c94d45f7809a1ac4900458b8d6212bc37384870dc20a1428e86a70bed157601f8479081e017c6ee8e61104e20943488067089e116c0f08b2300d220a46c3869b0d2e116422a8111031a368c51d8a8f007600f403c807717fe34b46a58c45261a4b1c3ec4479904e20944148d8708b61a6c34b869108b21154227800f002a006c00c81e302220ddc0c68b23147632bc54781151cc2368c3be803d1ad211e4696440f904e20940e3c9c1000d013641388251052361c4e080490d361a5c02681c70d961b346968bff26c212f20e3c04d104e20944e0840f038e129600d8006881f0134413882513820d0600c8006809b00fc0598827104a20a46c3804908b61a6c34b8691089e017c033806903c22c8c10d840f0d961b346968bff097a0144019834100a628ec5478561074a173c07b885112aa21940bb8117022a01346b48caf08e208dc063440f904e2094348803f00be113c22d806703c22c8c034800108b2380478b840f0aba166c09f83711da60bc4252455d807e01ac7ad80671d56209c41286910d123d9c30c88348913121424486b50a39156e6b48117164515561c68356894b0b04622439b977211b21cac2f10a36))))) (q (q (q (ReplayFast.packedGroup 6 0x22ac150830b140f1b1c77e49e388b202cc223832d09821a44344844f07c218744f18a07189e337c185896e940f130434886890c3a116c05993230a5a25bc5b280c118a1278e26086910d12187422d80b32646209c412895f061614b443d8c7518e631b41e0c7b70781238634d86890d8a150a03ec9e300d61a6c03e868911c1278e03e89530556218c35386a1104e209422d869b0d22116422784471c56019403784cf09aa04346ec81e11c261c843e982f71c6a39041f080c7059227061e2890d0f6a30724a9c69b0d121304470c6c30a85210e27582c912d10d9e2608691089e116c0f083a30d3614744138689088e0f8430e88e11086254c1b38a0d15d633645a88cda86cf13041b385f51175254e41389529087238434d84c10d22147441382991086319c3db89c091c3130434886890c3a209c4708367117617d448648e189821a44344861d0d3614744f189c0908713041b383c511750cf634d86891082152203ec07d067a01ac033884311c2229c3638eee91c301ac7af80670d22113c22d805f03c20aac4318459088e0f844b1887f9d463d941e286910d121874413887f0d8e3bbc18388a198a21ed462b487f904a0124079873319c9210e3628735a4963bba19ec07d0556218c35386a1104e209422d869b0d221164227844710620cb471c8e2b00ca01bc0868dd903c20cf43918e350592210c39a87d309a2031c4298c288e6b384c412844f088e39041f083c51802307c39a8c18908720940618c0b0e6a1cc4619433d80de384c22780650556218c35386a1104e209422c82b905ee1c8428184e109a2388c3e98e41078a0a7c45589250d7e23847198e27059b126c235407d8556218c35386a1104e209434d86910982210c39188a100be019c28e86c310fe229c3ea87d30776179403e8045098e23f449288ab053e0a8415487350e6234c2154ce0505923df203ec691089e116c0f086a10d4e209c39182ab10c628ac03e82fd24ee149c6fc84eb1e9501f635086a7104e1c8c51584c10556218c50382a9059a49dc605872f1c0601f456942cd8e6a1cc49438b0b0e120b32154c6a10d4e209c391869b0d221474155800108b611641d1833d0552044477c8a3784ea0922503c29f1156249447e84c9140e1cbc39a8c08945738142758f7c940f2094024833d26b2303243fc6c30d22113c22d805f00ce078435086a7104e1c8c34d84c10a3a0aac431868908b2111c1f0861d140e28ac4b7887f12c603aa43fc6a10d4e209c391869b09821a4428e804510fe22ba515c0451a76335c697872f12bd281e26086910d121874227845b03c2209445d8367078a17d466f8cf115e633dc60d872f00fa38124fed28d0541278e60b87c3184d270626086910d12187434d851d1c123aec7c192170592305c0cb8b2e92a733c45798cf516a2284a1b3c3671d5d243660d87b7187522ee70484eb1f05228642184c10556218c22c844710820cb471c88a100c224341558863108611642608841088e0cb471c88a100c2384c3488689089e22ea450c6a10d4e209c3918e3509821a6c34888a10a3a376418382c909d6300a421c84300be01844a9890d914e24324a9c84300be018470986c309820aac43186910d12113c22388bb87c2187472088bb078a17d466f48438d860ae415588630d4e1a84413882508b2113c17b872109c2254c42187d50fa60eec2f28969a51a0a7a421c45905561b0c223884312c71b1c19448438d22019c344844f0556111c1f0845b03c21a8441386a708b20bdc39084e10d860ae443189bd11fa23d449289691156210c14f89630422036c06f80831bca0f1470449bd89821a44344861d098e13144b780eb81d626e639a8733009103ae079872f18a62b4c3e180ea92df3acc2fa8f8892c7113c155844707c2218c14e829f06b60e340fb830712bf3acc1e28f8892a738e44a988b90989254e155886311fa2494455829d250a24363638e1a855720943538827055623ce1ee87d491df3bf413a8dcc91431a6c34886a10d4e209c391851d0d1237647158e1b1c6a1b1427585491c72389c293885485571b0c038869100da1a2430e845b00d24c8c227806303c2116434d810d088e15241558ea31c563d7c45088eb8d8e0cba450c82511421b1c777830d140a28043978a069143209445080bb017a2d0c3978b46855701a415588bb117b14b42948f4c917738e445cc5271c4d0aae038868900d21a6c2a4869100da187422d9323089e018c0f08459021a209c41282ab1d66381471c8f890bea35545848d57145a2dec3db80770172337c61882a318d90aae038869100da1a2430e845b00d24c8c227806303c2116434d810d0556390475d88af054a0a9c43d88a1141e06444ed48af9c121a9c35088270d361a44391851d1f0613ac42a48a190f602e4566819318d921ee4128b8116fa1cc459e42ab80c601c403686a90d4e20a44128455089e21ec2fa85ef1d4e22842bd859b1d6e0aac01f8d610fc21dec7578c9f01160dda155c8270f861ed49438ce3055631ca450c5f51bca209c34d86910a363a6c273804510ff1ed469a487b904e20946a98d551aae1cc43db8c6d0556337a43acf250ed23c82433c6a7104e20943ea81ad0fa5218e92486c71dc5218669e8d3b0e0a309a42ac045104e34c4429c72f184a1c1469a48518a2a1c82420c6a70d36) (q (ReplayFast.packedGroup 6 0x20a44168cc7196a1b3465b487f805e3d22416c829176a2edc3658bb083ef07dc36186c71e3a3c3c03e86a910521a6c3448459088e0ca435f8f171e16150c2938a0b1062251c4a940438d5201f4003845b0d2e11541ab815d0252010c0c641f783ee1b1c3618f5f00fa1aa44148459088e0ca477783070d7e3d6c505883110fe2e745d286cb174d07de0fb86c300fa1a6c3448459088e1afc36383290a8620b44708a8d1062258c5578ad50a4e48447754ad58d8e2b4e7a68ac7805e3bf2557c827104a31d46398a8f8f6e1ed493b4a8d8d7e1b1c03e86a91052162c4de8a0b10624ce44dc8947928e2a163988bdf1ab21b446874a0797be2f843658bc8940b20a44128bd517f9270622d869708aa09a41358ed91b9a0dc4006818900b526f67c483071e0520b622c84470652209c4128e411c7238cc70d8e27250a149c63a8c7318de1edc3ab882d1c69258e7bd934b12a720a46388c6f0d96316a4a3c829104a2f546b048fd9aa21cc46a748e18406037245ec8fd124a22ac15482a0915f25ac4a348a19ada1edc6b7487f9eb601f4354924104d61d846e048679b022fdc3688d26906301f4354869b0d2e12d490484bc905b1a9c35088270e421c8c27082b924891ce63e187bd007d11de009824885531f043dd803e83ef1a44344844f088e0f8430e81f705523c947878e970bea1b0c78e8f0f104e209434d86891e16150c29383a39082355c3db8d5485531a44344861d089e111c1f088270d860e8c7b28ea3078a11dc45082a888ef1164223896287471b0c35386a1104e1ce41d187210e46138415c829d1156249447e84c5098e25bc2fa85271d3d0e8e39c86c30d221a2430e844f088e0f8434d8543074611da3a3cf7d0a4e3d2a23bc82508b2111c363832918a21efc62c43a392be0f147578e9f0a4e0e8c35f84768e731b0c35386a1104e1ce47c187210e46138415c829d1156249447e934b09891ce63618f890d361a242a1934b07461d5c35f8f7a8747209c39c87651ab6251c384882c83ef1a44344861d089e111c1f081f71e4a3c3c74b85f50d863c744dc87470746337a3a3c69b0d12150a1d1c9b9104a4a1c3db8d5683ef0bf4227844707c21a9c35088270d861d1c1d187210e46138496f82b9137a23f449288ab053e257c18386c703ed1d1e34886890c3a3d947518f5f078a0c1c4dc8eef11c221021d1c6c30d221a2430e844f088e0f8434d83a30e8e20c443389b90a862102433c8271efa25bc60d8cf10e0a33d2420c827104a337c67287b519c520c64af8299078a0c1c7578e930d82238423b8e9f0a4e30ca3a3c6c31f120c1c3638f028747113c22c82f705e6004c19ec07d0d52001a155c5f519ee03ce3d98cf4818f209c0228cdb0f6a335a046c4e51d3501f635386a1104e209422d869b0d221a2422c844f088e0004155886300fa02cc3a3832d011a1f543e98867265a03cc03284d509a204340f0872105ee031c418808d10ce229c3a38a0681e701f41d180291e8102361d180f301190aa6412803f19061ef462c40f380de03ae7b2808f8ed23d82046c07d0556218c3a386890d3602cc04686a10d4e209c391808f0a961a44227845b00ca078405984590d36043422383e126460cb40008827067a1344154830b01d603cc1e08a01159a313c56980771c110aa6348844f08b60784759895f05522aec596819318350cf6348844f08b6078405984590d36043422383e126460cb441380c7067a20c618583c1106231bc6398a0116a22b32418c72f140a02ec5a143c198121cbc602433d8d22113c22d81e112be38141548c17157601e44fa408f8d421a9c413808d0e46113c155844707c2116403e80b30e8e0cb41d188631d460cf47af8f6500e63d74185887f078a302c0478c4c811b01f405982ab0d4e1a844138459089e023419e8065099e20c2046c841089e0aac22383e108b601f4059932308b21d1c1968863104e1a44046806503c222bc07988bd01d621ec6398c6d0782313a45ec8271f12257c45040eb81e603ac3978c80915f0aac3a3807d151a218a046c44f0556111c1f0845900fa02cc3a3832d0746218c7af8073011a21fa420c2ab0d4e1a8441386910d121164227861d09a20194418c72105ed1d1e03e82ab10c61b14059884100ca1a8441386a71062133c390874700de135441287d308b2113c17b844707c2116c34d810d0d22078406388af004e37b41648ef8915f116c0599323115e0c146018c071656300460581971d5d22be4138f0313823a4a1d1c07d01660aac43186a70d42209c4128459088e13044a98841065a2a14030886707462a3c39188bd155e0aa418588af18ea31cc3da8c6c955f20945638c38951f2a1403082ab00fa02cc260884110c61a9c350882708b2113c15c82f70e42138445e8a8f09890e8e03e80b308b2116c34d8a8500c20434433844705561304420832d12a6218c35386a1104e113c99781ad155e1c8c1d188bd158e0aa44578ad30616313a569c2990f6e31ca563c69b09821a4428e8c25186630143988a2a917b130403e80b30556210445e4aaf89822a142f28061055601f4059884110c61a9c350882708b2113c15c82f70e4213842638a8f91fa2494455829d151b0c2c1828a06950b01f405982ab098221044a988630d4e209c41289e3114e1f543e983bb0bca22f426488fd124a) (ReplayFast.packedGroup 6 0x20a46378c7118da2e7c4de86cd1ef5094634486910c361a6c059854b104a09447758efd1de63c0c29788fd24290946344869b0166152c1868f4d1ee648747af88630a5209445ee41438d121a6c059854b105220943cb839117262d640a14b9388b602cc9918eb3243a3a140f38b86915322a45c98ba70d962e725d0cbf10d962f325cdc82718de1c14639489991320c141868f1c913322647714a0b80fa1aa45054b598a5a14bc7a04b478d4e23ce413882511e52c7e3f08f50963b14a47af4a71808a1cc468340438d8e010a502ccf30d9a2ef24dec8fd26ee3a9a47ec5f30bde3a8a431c829198633043668bb281bb20a441280491afa1b345fa408b904e01246bb87b719e1010e02186a7104e2094479804300fa1aa435388270d361a2447e86c30d7e03741ed82b7141620c44de8f4d1eaa3d244a38863163a1edc3978a710a86034c04581b6937b20b402188fd01ba1afc4de8b8507b60d6c3c886bf10621aa403e8a0b0d4e0adc36188270d361a244a38863163a1edc3978a710a86034c50281b694e32f8c3678d1281bb037445fc1291ea9022e41886a900fa282c7a489471dd61a9c350882710c62c743db872f0eae3d2c390808b09963b2c1348be282531da47a840dd905a010c47e81290d7e116c3488689088e22fc30e89bd14e21e442dd835b0422037445688310d5201f45058b1f128d037603e86a70d42209c390872309960a8c06e4a719052209422d8689088e1e5c1c88211140a1afc4564a058d7e20c4354807d1416251c5a38a0516b22c743978a7096b31a9c350882705463bfc3918ef90eae1f844334a7190621aa403e8a0b128e1a9c350882710c62c743db87571df21c8492f84cb1dce126c6894a058d7e20c4354807d1416251c35386a1104e3bfc50288a90e5e1d5c4a98a711df1281641886a900fa282c4a386a70d42209c39888670fc23be45028720963f2c7c3ab8b518ed23dfa5a3c82510522e8258fc7b310cd28162658bb0937b1b0c99c48bf82521aa42be85bb005e2d42456c7691eed04a609488a197363d52094c6890d22186c094882d805e3c0a094c6bf10621aa403e8a0b0d861a9c35088270d2e1a2445087910b7e0d6c1ab882d05461c8c09488ad24b6251c99985270e5e3d5c75185f3117d04a6354807d000e1a9c22d869708aa4aa426e80d325020574094818c915b1a6c3448543170a209c4a387bf0f663552416c829158e2e144168b59172622a2416c947105a1cc450288bf1de617cc74948a18d7e20c4354807d141620a44128797072222b45a388a0915b2094414879707222d1c35f86c30d4e1a844138bab115a2c7c1518723005e3bdc77c875713792c7e4128b1f1d563d9c2f98c791ade1cc46b548ad9ed63acc7b985f3115a2faa41bc825106d2ec603e80dc9757209c4128d211a361ed468f48a1904e2094450873919de1ed46764b979ed616b47424b2b8bea132247ec8fd1c812a163688d5891fb1da471e48a1904e20944508ce8917f20a46918d750da22fba454c8291655218e03e86a91052282c4188bbf163a1b3c209c6cd19a50dfe6b08c710e6235620a1c82511fa31aa021c04302861b1c41286a7104e1f5422c8455089e111c4318ee08287010c22c84470d861b1c19486c30d7e1b1c54288250d4e209c3ea83df114e3bf47758ef71d26050c1c8879116462e5a0a1c6bf10621b1c77b86a900fa282c4a38eeb104a1a9c41387d30bca1f541dd87b11052206c34b86890f2e20b42df841302860dfc00388bf11b2260c4068659033a008c4368db11292003400488a91d7e37b4160829e950b209435388270faa0f7c4538efd1dd63bdc3e985e5077601f435488290d361a2430785431dde282c4188527128e2a1493b4b1f928e2c7c4e04ba99eb6496c93b4ba59dfa218e1ef88a68087010c4314ba3805e3b825d0d21b0f2d2e5e03e86a91062282c5cb8947163f1cc44de4b1d928e20a443387b7177e33e43688cd090cf20a44138866940b209c128873117ee1ed45f740438d8e010a4decbed115a34724a3c829104a01245ea8a050d9e34aa0fbc00b06ed010e22c84470d860ca44a381f700fa1aa435f8b1f1416010c1c88791163a26f45838963172e2e6e3b68f44972f27045a3d211164739bc2d68ef2938320a44e049bd937a1db490240438d7e20c4354807d1416116422383291052209434b86890f2e010c2df8611160e2d1c5ac896317262c8c6424b938d9a1b3c6304b85805e3bda5acc827104a2eac5d487b517452d1e96a8b47060e2d460168e6e968f2b1c96a4b2b990a2e94591c6d118bd2c7e03e86a90d4e1a6c3448e410a96137c308876d1c5d2c7635486110af9010e03e82030086035256ac20302c929c62658720928f1b1c4a349c198fa2e843668c7a928f2b54364844f088e0f84361807d0d5220a422c845506522c1c154894718aa314c36689a31735251e3618ad5160e113c22383e106b60aa4344845b072208443c881f70d521a5c22a92d513820c1c4a38e6f0e6233ac5b385ad02923bcc5388579031204b41ac49c19dfa1b2403e86a9141620c41ac89c1177d251e3648829104a1a6c34b80491a02251c3ab86cb269a335428184b4961726e44128ce10e623392583cf0315f700bc7aa4ad58d8e2a3635f896390fe3bda4a3c049007e1a9c35088270e420114381934c905b))) (q (ReplayFast.packedGroup 6 0x11ba5fbc26d04612fd614f823512ab0eec4aa4bf182f20dda5f7c84711552fb6030924c97d7098c13082fd04ca20bc14e4be5871a098a5f0c8df125a1c425eec061002a1d7e22f8006857f1d7c15f870e97b724c44c049e38d72122a4d1c6b90036122a4bec2c909d61c424b8c3df06b125ae00d824c92c301840e881b492b713ac262495586ba0d624a4c763127f304c4944367852e0d9a3ecc55f0fb124de14b89e28913117c244447d903e11f2076c21d01d924d659e92ea92671cb44d1492f88be4df222dcb3d08b51d060058740881f207c2074925967a4b52478c21b241d23661d792b68f4f20843d347a590421e920e6c21b0399072e10d81ca8393086c0e441cf8436073a406c81d1019203e40e880e90132074404480b903a202a078c21f01e11e8e41087a28fdf207c3f740f9843e03e207ac21f01e91d9e411876682ef08740bb4173843a05ca0b8c21d02e105d610e81748fe3207c3f847f5903e1fd23f9c81f0fe51d8e41187629193236446448b391b222ca43ec8d910f9232e49988f0910f24cc4434871919621c242fc8cb10bd2126465884891a72494469486f924a21ba42ec92510b9211e492884692132554484490392aa240a45bc955116d244e4b08912921f2584487491b92e2246a480c9711201230e4b888c2806325f4018491992fa2462436c94910d9216e4a4885a925b256c49f484592b62112495c96b126d1a0649a8680925324bc3404927925a1a02491c92b0d01248649486808cb7249c32d48d59242196a469c9230cb510f646a843c907f234c21e4031907e00c25eac043104a1d2a10cc45f247107f610c81fc83ff08640ff41fb843207ea07bc21f01ed080610c82008bef19a42fb455d904e15722e1c2270b8507ce00a81f2979b006c969423988be08e204fc461013d156e1fb855a809b003402641c788be071a41cc21f10712f164119374966f010c59b4bc180864bc25dfc5d926192ee6111932e976f004c9484bb588be4b3a5d9c9b9250d04461138110821f089c08741df8446077a243c45f090d077611181dc83c3088c0f044db88c2136a10ac221042908461108210890b117c242448b88be122a2bcc4630af115de23185768907117c241457b88c615ea2bec4630af9135e23084d689bf118426f418d844a06320c4c2250311136623084d889bb118426e4bb18dde497a401c82710051ebe41487ae842708841094819904a2062400c82710011ffe41387fe8ffb209c3fe47fb904e1fea503c063140d0c0e22f8302811308940444bab80e24aa25d3cb3d1e152e5e3628d369137258444d4b938fbe1f6a5c0c5210e9d235e21e868125da235a466c8cd08792d1e21e88d911ad2cfe10180d691c3017c07d80aa8a9b080c9a4454780ce2382198c54d0d0e151a195c32b08860cc259ec8f307450c3e65e804310521b8c3f6830e963f1abc58f8f4a9647079c59e48b592fa22d2546c4e51e510e8e1d19207151a3c0a58ec06d07b60ada546c3a30ed23bfa542c043105220943c948f38df623ca505c829104a01246b086cb1a29281e37882e10569268e47e85271c5508be134822e922b1dbc3ba8ca8915320a441280430f261e5434b8689242513ce23084f290f7209c41287d49083210439c833c8cab1dbc7c6425b8092209c12d43a39052010c915433d904e20941d1425b99c21edc6ad423d80861ab20fbc009261501f63e98f028087010c03e86a908b21154227833d0d82096c0038357047a07dc14a445b9e163c5c24d8f06867b1164021807d0d52115454686c91345050e5c080b91461010e3638a8d02861164223833d008602cc193807d0d521a9c34d868908b61b0c2a58899140e270222dc6c908b2111c19e804301660c9c36188990ca9043622d869b08b2043c004810c90c73d343ab8f4a867b1b1c02180b3088e116419e86c3065d20c648489551229104e20988310da21b346874831905235643678d10867b1a9c19e807d056e0f6c36186bf0cab1a2434d80430166152c22d9323028620a4412883111423dcc4548eab10f6079c32a8e7e867b010c34d869714161b0c35f8863096a12f4007833c94171b0c021830d02861a9c99e933a940f23f430884de9407209c412860f0fa527064148b9f18e21b346374963809235843668be4915b22b47bd41438d8e050a454cf490a5e3dca450c8291151218e059844708b20cbc344869b0a9620a477e8ef712c620dc4a384130e622a12209c829140d09464148413177d050e02186c30d7e050c128879106b6282c4318963137a0f7c45049639dd614bc77e48a19142010c2978f6b0eda3e22431c043113202cc2238459065e1a2434d854b105231bc6388b9f0d9a258a128c0430d86050c44c80b3088e116419786890d36152c35f8829104a116c3cb8391042a09440138862937b113c22388a707c1218e5918eea84a302cc414882508b61a6c22c8c6b18f631fc63e8b3f0e5e02ec7b98a0313821b2c087805118b9050e02180b3088e1164361832f0d121a6c2a586bf00fa1a9c3488b47056e0f6c30d92a911fa050c3c88a0b04a2218a0a1c0430d861a2434d80b30a9601f43488b470d4e111c22c832f056e0f6c30d92a911fa20a4412879702860e441a88b1d18da31244de8f8c963b2c747a6830d1dd52c76591830d172d23f65ac8b1d1e99218e34486910c36) (q (ReplayFast.packedGroup 6 0x11642278f251baa0c2c1838e411e06494c13a8e0905e23b7c1608c32981b1ad422f80432515251e24a83950d6a1a6c2ac868900fa150c7a4894712a6481c4924947974e209c4dc872b0d96012464388bf0f663d5249ad21f054122fe41386ed0e421c8c27082b91a520a72395c9b910522094642872f19150e5634d85590d1201f42a18697096a0e54403872b11433d6c7a0849b1e591cae1ca86970d3612d42ac868900fa150c40389f11052209c45089470a4e22fc79884e718c6494c6918c730e5631c245fc6970d3612d42ac868900fa150c1ca880713e22cf441b8953126a22fc69149478d2e1a6c25a85590d1201f42a18395100e27c47a48f29128e254c273852d18c6494c71348a18d2e1a6c25a85590d1201f42a18395100e116c4f88827104a228445686ed181a494c6918d2905420eec3ea4d29904e20944559243098e17943e94d238d2e1a6c25a85590d1201f42a18395100e116c348830b128e33f424d8e32981b0e5434d85590d1201f42a188270d22146c6068a718d6e1c82456cf551e7a126c7bd48a18d2e1a6c25a85590d1201f42a18395100e116c4f88691115a22844a38aaf0a5a389c929851b008a1cbc63249478d2e1a6c25a85590d1201f42a183951e9220dc403845b13e22cf418589351c4e22fe13a88be91431a5c34d84b50ab21a2403e8543072a201c22d89f1167a149c24d8aaf0b16228418582751c6622fe9298094915b1a5c34d84b51e523cc4293895314161ecc5d9439580fa156479a8f5f1e9a3dcc24d83951db222b42358827104a237c47c84c70bca1efc7c486ed0fa51efe3dc87bf007d22b641384e109ce1c9c1768e04872b156479a8f4d09362cf478e807d1ebe08a404a83951f0a010c3b587691ed63e24231928a872b209c35186a51f0a0e542708727057222b4236858d1cbe004401492231c7122b6413882511be487c14f876907761f547c44395904e209423588df11f2131c3b485e50fa63e2204ac8270d361a4422c844f072901f659e85590086209c22c844f128e025403e8a710d6e22b4178872709c230347b98ed9117e09a4132825f1df930362278b3d08b20bc434b869b096a2094403845b18c6348c16083c198be0f046064d2388b2115422784471da64b4424d8eca98c7116422a844f088e38046fc849b1be5317e4dc882518661cc461c48bf967a3c7479a8f4d1ee63b6470282c10936323a456c6ef00ca142c26d48a18086097c49a4837914226e42094807904a20dc4dc8c5f0e5e318a04ac9470dde2cf40218829104e1a6c34b8459089e1abc37087230e421b8c25b850b050a0bc203ec6890d3615642a58521128e1bbc59e8827104a1164227809500fa29c435b880705e21c9c26587d3115a22fa5d8c7691ea922b64568bb126a5201e0358461100d2ec624d80431052209423588dd15a7239492e849294e31184377823c928f1ad45d8407d8ab2010c12f8a7115a601f443f86970d3612d44508947126a1cc45e74a718086097c2ac8ad300fa21fc34b869b096a094c450407d8086097c34b869b096a02543778827104a3b9c77b8eeb1142251c24d8a710e62132c69188670f6a01f2693c6b70d5934866e68f7304d63bf204ac6890d3615642a5806b0dde118459e88270d2e116422784e10e4e1c8435b86b505e212d404a88071a52010c12f8d2d1a42349a696cebf1da63b647618307114134a602180fb04be349c6d68ebf04d63b4a693cd271b8e09a46d84d2784ce09b477b455980862094375874c812b2cf441384e10e4e1c0422c844f08c2130403586ef0e421adc17888070ab20254003455980ea1a5c34d84b5016615644f88d2180120162403c45908aa23a414a4559904e2f3c5e989f30ab218c441c84f7120221322f4c6eb0e95172e318881b0f6a17a4024855909f224c42e585c708d91fd61a1856107e618d410d897712ae1fcc3fa87630ece1e7c403843c8877087c49489271a724e0407b843b02ed07760ee81e107fe04f268fc64307f2078268ec6370c39346e00d84869a2b100c17b4d03802a4be267ece211c461a7a67cc6130af533de0108fd699df00840158fa699db149c2624ceb8cd6150a672ce7f1cfa1172671c4e519c311bc66ec4c719b715fc2f2857a99b30dc41ac4cd58d7a1ab2669c6130af93346231930a999b118c99b4ccb87fa0d1422e4c838fba1f5431d8c8299933a9c752845c998f16048474cc589d613948034cc386da0f62660c7eb0c52235a5ffc4a117fd32ee1b9824a996f06e40424cb58026488a659c58d244132be164808298b3316447f4cad853a20cc4a64c4d895e313264fc5e50af93266237857f0af5323617e82a0816302c400080ac99131f743e983fb1005320e20088029903223490f829e98ff16642bd4c7d8c02182434f4c7b802a121a63cc0fd014d31ae0ea81ae98d3211c0424c6787be2582630c1b10446075c34f4c5d9092238a62dd24709893166419829c98af0e9446b4c5584ce08c2629c30b053931360078bb4988b008c7d24c418a4e124a443c887087930ee3588015176a121c2e8863f0d3d30c6935829c983f117c35886ac983b002c02d4c19a46a1312605c3050539302613a8246980f080c06a43d9879e0d621e8c3d107b211724aec95d0cfe1fc2602c51309153006211821497ff13942354bfd81c2020a5fcc4e50b06) (ReplayFast.packedGroup 6 0x1d2a428d32b08d521369038ee0906f20bc14f425184622244128888c8fdb490c263458b8572162a395c67f1245156691788aa86ff1cac414882506fd0bfe3b48f7a84b71cbc6434251a486487c2648739053d06b634d869108b211545e68a6b091101f6790830b1c79014e0d685591e9a2b1c2ac807d035a3d7c59e8f1d1052010c02986af0dc61b8434d86890a86209c3488459089e111c65e8ed904a223f471c825b1c0a1e8417882c101b21c8c03386ed12de257c30e83e11835096e0d6855900fa094447e8e3900a61abc10c830e84a315640d68053197a3b64357830f00fa3d7c41480430dc6099434d86890a862cf44138459089e096c1788515002a1c8424582190dda094212dcb3d1e3a209c39384e10a2a131470288f5058248ec11841ad80a61abc02188290dc201f434d85590d12150c59e882708b2113c12d82ff095e06b465e82f10e4604ac37687ed174e3b2c1608df88fdb21d40118d9b058236b20d6c0530d5e010c41486e100fa096c17f84af035a1d76017833d804636c20d6c55900a61abc02188290dc21b8c0d6825b00fa0bfc257875d0d361a242a1892512a60cf23aec52709f33bac0108dbc887714b445c43c1967a116422a844f088e0cf45d18395155e20b21cac30b060e386a19ecba7124a2abc7aa42ff9052010c35786e30dc22cf434d8697096e0a1404a425b9052010c02986af0dc61b8403e869b0ab21a242a1825b05fe494c92780530d5e010c41486e10dc6096c17f869b0ab21a2403e854324a606b459e845908aa113c2238eeb1dc2149c70d830b155e22fc78142ff904e1a6c34b845908aa12dc145851505da1c9a12dc1ad00a61abc34d85590d1201f42a18827061e145400a872109161bb410c825b174e389c7aa8b5906162aba12dc69b0d12150c59e852704a32f74344844f088e34741f088411e4a24dc72041ad80fa014c7a086af005e3bbc3f680231b8104ae41283c081d700bc777405380860e5422f86b50d5a01f402986ed01d5014e2ac812b1ee62cf478e839508be1a6c344807d0a86010c0d6800100a638e447e825b04a22fb417f825f1132270217fc5591c0a01f447e8b3d1e3a1a6c3448543104e209422c844f181a3e24557889904ea3b6417882c1186e1ecc61c42518d6a209c49b80730dda2142029c1ad000215640958f731e9a2cf478e83950d6a1a6c344807d0a8620a4413881b0d22113c059821900ce38140f08eb304a200cc27c875d04ca014402982ff11de229c4de8f8912de257c30e833d15e633cc67a8a6f1426149429186350376173c21d475d9e3a010c41486910d12097c77e88a7137a25bc4af861d140a33c217fc82708b2113c17882ff0b17138439344f98d6a01f459e8559008608e427084f91dfa097c13a826505fd13e678e88290d221a2445389bd12de257c30e8cf119e61b2c66742ff9c0a3c744138459089e3b6417882c104621c8c44886ed24860bfa128c5590256019c59e8f731e9a1a6c344807d0a86010c34b845908aa111c25e8dcd0222127c06d821104a22f9414942ff92de131a128cf731e3a010c12f8efd1a42229c4de8bcf12be094212dce391ee63d3434d869708b212f46e6810f0472127c28a8a1901c238120d6c55902563dcc1ca845f0d361a2403e85430d2e116422a81ad1c7223f4003800f003612f414a8412835b15641ca86b50d361a2403e85430d2e06b492980150a2a12f424341ad8d361564344807d0a86036422f845924120442095c39508be01f434d85590d12150c34b8837100e12f4007812b0a5a26e42938e27000e2e9c03e8b3d0ab21a44344844f088e019c74f81ad269618741f085f5078a31420d6cba70d6a22fa095c3950d6a117c021928b0255050e13a825e82571d741ca869b0d2e1564344807d0a8620dc40384bd001e117c59e8829104a0bfc78b8f25025606b44b1412b9e4a201c02188250d12111c0288053035a04ac05988990286098c1c68214825720940958bb30066113c2238e1f24a60364500806708120f8458541ad9766113c22387310f6a096c0d68d5285ff1d74183869b0ab21a2403e854317661a5c41b8807097a0e540218829104a0bfc12f858b1e061ecc4b142ff86160bfc184869b0ab21a2403e8543176600cc2328b3d0e0220940288053128e1ecc0248a311402158403a851501ee01144268631120213e2500c829104a206c348844f009235845188a87043e158407b83a50b9e213c41d9381087a05dc1f9811303c62c324a3c307061600cc4128459089e318c7208f030e62494c13a8e0905e23b7c1608c388ebb0e5434d86970ab21a2403e8543106e201c25e800f08be2cf43808829104e209440d8c7518de31cc638894713821d7402880531402297c10f83a512a631245668c4f07d210345a389790ede1fba566cf2508be113c22383bb07c20a840d088ab159a2fb49218e0900f21312624c82718e6209463a844f088e1edc3da8c4f18da06b61f081ad000d254e34d85590d1201f42a186b5167a209c37688bf0e421c8c7908515258e31224a3c69b0ab21a2403e8543072a1ad459e8d22906f0e5435a807d0d3615643448543167a12544a38527106e254c691cf17155e22fc7bd48378ab22cf441b8f17240e162a41bc69b0ab21a2403e85431766251c2938495072a2cf441b849f14161cc460687b318c7)))) (q (q (ReplayFast.packedGroup 6 0x1bcc2a18b3d0da21b2c24a86c900a61a4422c84470936127c1b18f0f1ebe37040d6851d244a38ac19689330ebb0c2c637436380a6209c22c844f115a0d8c2618d5b17be1dec3848c9b08b630ca1b1cbd71a620d8c3ae48ad80a61a6c348851d0a3200a445085270ca9228610c8e388cab209c914408f8d92023c24a805300861a6c34888ad1eaa117c24f8dd5001e121c28e86ad0052489472041ad892a22840d68dc089071b24365808f092a010c4148827104a1e4c45c88ad0906254c32a8d769173010c41288290f261b2c41388a9240e0c3c3eb8d7707be1dbc4538efe861f023c24a85750c26120c453830f09363baa43dc00d146d21063b78d428b17116414b844706523ce477f8f8509ca0c1c632408980a6125434d86970d221a247a5849b093e162c7998dc90a3a120c00a80291c6a03ec02b808902b2166c2df475d8a4e3cd22f4cf6509ca3cf2047c08f00921ecc2f4448380a61a6c34892f90906005428e408d811a3a8a2f4c08f0f62209c34886890eba185c2f4475d811e1b2424a8867104e1ec43ae82a919f51d764148043104a1e5459e805308b21154227844707c2481c1a8828d052600341268cd105ed17a63df8d76812b1ecc024408f80a6023c59e809516a1162e24a80530936127c7998dc9035b003c24340958d961c1438187b100a620a44128459089e111c15487b31a0226fc621804507c20bdc051930a811f023c3658495012a06b40298b50835b20a441387b10d92014c02188250d361a442c58d470a3206b43df8d7b12a61e4a2c5c4e109ca13e41b1c363090d13e63b48f3888b708dc179436388b2115457341ad88be340c0d64053967a014c45c83631eca1bb44b7887a86c722e4029808e861f3b9c4538f3c8137209c412809a825334e444240cd871a057204dc7d30faa17941dd9276812b1254414882710ce1b3c3658bfa80a7033404d805308b2111c59e81290d461a9435b86b513e20254004830f0bd2488c196430f819a026c24a88b900a61a6c344845908aa15140658363051a0162094c05305fa0c3c5d38129117e3d52094c129061f0c3c1b185e9019a026c45c845b24b6149c24d8f3508be08f437693392695116e02982fd104e116c27c872314e21c8227cc45b061e014c22c8447167a0d8c2f4832d019a026c24a82fd089e1aac37684f905721c5c14e8937115627c445692430992179442083e1244a019c93d44f98dda116c18783631172014c17e80431052209c412869b0d221c9c27080dd098a23fc41982a10eba146c2c582c109f2006c4e082488ebb014c22c8447167a17a419680cd0136145491289f08b17033404d84951c0238243e08a0a89f3033404d849500a6010c41488251da62704209445b861e0d8c2f48b3d019a026c24a805305fa20a44138459089e116c78b89370a2a127c2708db50826282c78e82750eca0bc436587231abe1bb43d98f2486c722e434d86890a8615143759282861f2cf4066809b00a60bf44138459089e111c19483270dd617a49a387230a42034427082b901ba116c22f8515094a0bc2066c09b092a010c41486af0dc1026e0218829104e1164227830f0d6a026c3708b3d095e033439187210a2a0bc465e875d09f10a961b08232819b20a40218825061e1ad404d86e300a6116459e84470dd6280204dc30f0d6a0d8c02988271eee29ac04d86f1054a1c8a04dc3631e2e3ddc53588b91eb6014c22c8455089e111c7a48a310b16239c54385e9065a0ca406684930b5600b404d8ce4950f22e4029869b0d1203442a24a6b91720d8c7ad830f08be2cf45188f170b162234535800694e3138415c80dc94d7006c00a80191da6380472d8a5f85824cd22c5c05305fa209c90f88f9053a162c262430f86c60c3c45c80530d361a247a48a5f0a8615141918b8494bf0d8c1878a311eee1a5c34d84b51052209c688876f1a2528c645c85210bd2496a187cb3d00a6010c41488270d361a5c22c84470d5e1b8c3708265061e12dc19482850dd64d1c39184e1057228c46478ebf005e3b2a518c30f1e5200bc7734a1988d6236c4514a05991e3b0a4b1c2e10a350d8e59e83628e6b1b3468b436392c622e402982fd00861a5c3488459089e111c1b183bb12de0f8490388a90652118c2f486ad0a421ad404a82ad0b5215ec2f2873524ee21d24b7c3bb1172014c17e8827104a116422a844f088e1f4c2f2920711520ca499e85e91dde3b843a9c52124ed0d8e4b18053008620a44128459088e21ec4b783630ea6280619489c184b21e523a9c5e912c621ec4b783630d9222e402980430d361a2422c84550a8a0c8c1468753012a117c693496fa40e2c1a1b1c87b1172014c021869b0d221a2422a844f0116185c1b184631a4e25bc2f4854500ce034c1ac81af06ee04bc666496f80a61164223895e92c7014c22c84470dd6257e903832892a71a4434485750c2d17a602188250bd1251e1ae835686031f543e983df0c31037662c84c48117022c180873901b9022e414882701161ce43da8cfb19fe1b345e1408b904e022c4a386cd17e61edc5de49479052209c6bd87b719e51d4e41386b70ea5025645c88270d361a4428d8a71012924de35a882708b2113c3938d1b0472005417849258de21ab2480c6f11a4d23be7b9849b1e9922e602986ef167a481c021882508b2111c19483270a7e) (q (ReplayFast.packedGroup 6 0x257c095403f904e00fa04ac245089e11640298b3d05e61d4c4fe8827109a149c9a58ba71d960b0c04a803f807e1cbc61f409589061d4c4fe8b1f012a496a426c245089e11640298b3d05e6120c34d86890a861d4c4fe8691109a317c5d988410e121f8442a851908fe11cc23d8413125d2136122844f08b2014c59e82f309061a6c34485430ea6209c42688411e4a30dc619870301b9213659e845908aa113c22387bf055249dc5d3802f10991d4e02984830d461a6c3448459088e3d7459e85430e8e3c643a9809b1f06257c557475380a6010c17e825f26990d8e17e8752848b120c35c86b3048a014c7b88f5d0d361a5c3448543096a1d1c20942458d36120c34892b50d661ae44fe882906c63d847ad87571456219c384876f0eea30f41228ca890cf3d6c34d8697096a219a515c829247a280a1b1c6b30d7227f41b18a0b9e62139434d84830d224ad43598f771052209c344854324b634d43b78d3286c71ae450584e506c63ce2505c7570d36120c34892b50d661ae441486971a822f5c36884b51a0d280e41488271a862f643668d46940301840e880ae93fb1a8c7c2876b0ed23dac7c49207267a3bf24e0c77b1111164602985911ee1096e01f882704b631ca4dfc01103a204fa49bc92d0e1d24ce0248703007d120e4148043104a1e4c24186970d1216fc0218829104a0e443ca465596a23e0a241c6550d46280c4998769090524ce7aa802d1d1902563ab809491cf1a9400348a196c62d4c0a68a4a91331ed45b6486380e20ad2416c01300220dda3cec071056d1d76032850509b519562dd8a848a47014c7a58f33093a37221b1c7570e5a1a6c34884c10a460d8c2938525256a1ae45468a008a4b2e9c59e80531052209c22c844f05e63b2c1618c3f0ede30f21b1c72d09821a6c34485430eae1952187c829104e30d43b78c3680fb1a6c27086890a92131447b88af061e1d5c97f865500f90c3e34d8459088e0cb43448549061e2e6c1858029174d0c3e34d805309c21164223832d0d12152422a844f02560bcc18780dd1e2e32f45d18ba6861f22641858cbd1e2d02261b18523061e022441280430e961bcc29280290ed23902292c82500861d2c379875106461da441640898112270434d868914d50c3e291836300862094187874b0de62ec2187c52306c60dfc2908bb100862094379874d05fa0c3a044c52306c626fc1bf8b3d0112014c02188250d361a4428e875d0a421e745d38df90a4a13ac16486f3126603723cec8e7008620942758df10ed224dc704476585fa026a3aec053008620943a586f30eba1da445d475d967a1d743b48e088ebb1164227805305ee20a43ae87e11e4a0b243b78c2a8ebb1164227805305ee209c61682c90ed23c92292cb3d08b2113c02982f7104e2e9c6fc8f55059213ac3f08c2c8a470d8c4df837f0112014c34d86910d12150c3ae851d0a4628042758df88a472cf43b28459089e014c17b8829104e206c7028a2b1e3a364c47382c9008a148c2928c2d0f3a30aa3aec69b0d12150c1b189c106fe26fc044875c8f3b1f843f4879d17b620223aecb3d00a6116422389fd11422e9c4318f4d0432389c196852d0eb922863b288a100a620a44138459089e19543838703186e357c17986cd17c608dc3b88c9c9403014c414882710c648fa4fec05313fa218c7a686550a5a08647134655905219524fec76511ce228629488a091cf010c414882514011d9641487570a4e195632a8d5886c70dfc4df8b3d01121b24029869b0d2e1a443448f51141612f447389fd0a863e143ab85271a620d8c3b248e78d921a6c34b8a0b097a0dfc59e8f211ea227044df88270d1213ac7038a310a863e143ab85271ab61c244738cad25fd28c634d8689146229ae10c854494632cf44128459088e1d449038219064d282e4e0837f137e022450589fd09c213ac24380151c0d282e7a8869b0d12150c7c287570a4e343a4fecb3d1e423d440218829104a27f42908a01898a2b4c47b49fd808620943a8874b05fa1bcc7c682a90f7e27f24e0c089137e1a6c34880530a321a5c36484b506fe2cf44548463138222fc2728b3d00861a6c3448459088e1da435685e90de6481c2a18329100e3cd245fc0531052209c22c844f1a0e342c68489530ef61b3461088bf1925270623186970d361b2425a8b3d00a611642278f511e7213944a98029184238f41798cb505ed26fe45480531e96010c41488250f2616ec0168e8292df13944a9c8271a0e1c1468549378de6026c499c2fd0e99239e029804308b2113c17e8c5f05e60bdc0a19253072922fe22d8bc686ff3d0490380ea86034cf4180430f81362e9a047c709053902260478b3d0112010c4148827104a1a6c3448459088e22a423186ad0de6150c9038793061e0ca43eb837f17490c0641388250d221a24180447785b611da45cc8991c7122b6029882908b2111c194934d19092106029845908aa113c2238f831dba0b0c79241ada6a206b476182c91bd106b616182cb1be102264548829008620943ca8793011216ec0d684839ea200b4744436385fa01f4929851c835b010c4128829011e1e4c2dd869b0d12209c24185e50fa61bcc2a186cb035a3d0473b83630caa209c261884086c71a6c344854300a61a4428e865500ea23f400f9232835b1a6c344808f104a209c24185e50fa6) (ReplayFast.packedGroup 6 0x11542278459088e1a941568e4b00a63c6441386b9002a032c76182f31e420ddc668847b06c23c4c2c28ca1194a1c146074241848221d2063c827008a34f43db80c685ff014c78c80870906209c348868908b2113c22384e109ca24cc78386b9002a0bcc79082ff1e4a1f84065861d07c23a5c2fa8d770e0e2432065c44f08b2014c35c82f3002a1a8c4128043007e1d343a584830d361a2498f80cb0a890bfe3518827104a1f4c3ea824100c2069405740878d462094021803f0e9614843a682fd010e026c41387d507be090641288270d461f4c021803f0e96120c348868908b211542278447114e18644798ee1250649ca043c0530caa090434886890906021c30e80530d36147427182ff0f7e0c3a17fc241167a0bfa271c0530d462094021803f0e9a113c59e930e861f209c430424180a60902043c053010e090645d87691efe13ac703408780a6113c22c808705f6120c34d86910a3a20943518043007e1d2c2908829104e115422382410ed23e0c76e8e09059613146168c2b138223d2120c48300a61a6c348851d008a113c22c808705f6209c1208f8d061e3dc47698e0105961ecc616430f80a6113c22c82fb09061a6c348851d104a1a8c021803f0e96148441486b11efe3b6c79c8e07059613146148c2b11ea48ec46d823108d61254617424180a6113c22c808705f6120c34d86910a3a00fc4148455088e1b2418782411f063b7470482ff05962e5c6148c2b051a2e62187c6c900a6113c22c82fb104e11545018c2d051a2e5c0d642418906014c34d86910a3a1ecc02240878906014c34d86910a3a1ae43598049008a021c1208f771f1a1ecc5014241861e0902239c93b11e90c3e043848300a61a6c348851d0d72012402286a3104a010c01f874d05fa1d2c2908a03167a0bfc3f08a8f1e310bfe3518825008600fc3a682fd0e9614840298f831e4a382416480dc84831acc17f40878d720124359848300a61a6c348851d007e209c11d82411ee23ddc7008f7b0fc2021c6168b9705923c5a120c23f04761ae4359848300a61a6c348851d007e1a5c1878087172e09d425f876908e5012622c8455089e111c02484eb048237ca239c05311763e0c2c588bf0d961d4a120c4e50091021e12086a5266e116411d86a3104a010c01f874d088e021c193430f8d721a8c4128043007e1d2c29080531efe3ce427284c511ea236c235849b1ea1021e03683db056901260298f3309ce380a01fc049007e021c34b869b0dba1ae425a4087809200fc36e808685771394647412b80c602aa024c03f00a61164227804904760aea024cb3d0906014c0248f5d1ebe00fc09586b3047e3d847ad87570a4904ae241804902563c3a12dc00911c104ae029848300923d7476782c3007e0994118888d243e120c7af86a3104e209434d86890a86317c14d83bb05521f547b24049807e099424180530d361a4402486b10d66146412d8b3d0256113c22c805305e620a44138f851db23cd478e84e5058630b44268c2a82570124359844f08b2014c59e82f304b61a6c24186910d62146418784e50255104e921889082570114413869b0d12150c42a8853082604ac239430f80921acc227845900a62cf4179825b0d36120c358868908aa111c9688f391e0e0b0c2a18f290a4e0c3a12dc0490d66014c22c844f04b60aee59e82f284b72cf401f804909c6014c7be86b10906209c34d868908b2111c15d85431a262ecc291825b04f60ca2271c0530e8d0aee24180531efa3c6401f826500921acc34d86910d6214647bf8f330e1222b44338ed5122a01d43648829104a0aec9a6827b0ede148c69542bb80a63df478c886709c6364401f82650d46026c7c1825105761d9c4ab883b120a24bc3bd82331122312c92185cb099124be414882508b2111c6458d61065a02cc06588391471219e35180530e621cbc5478866915b00fc02980490d623dfc414876f1a4a22b413d8522922b20a44138045122a350c4268d40922b1a8c02987310e5e1da4433c09b1f0521363bd877913611c260298ed51052209c0d68e030462139c4488c2d1856312c3bc846e8093014c38486b90092282c7b847539052209c6a387051855162e41488271a8635043bd8c96809300fc384823f0d36120c34892b50d721a8c029882713fa481c3a98f7f1e721d5c2c584e500923c846a187b311e63e323a9c0530ed21dac29287571f063da499e8ef88a4b20a4413852519561dc46c04709810e00fa292c8291229091610c8e0082570b0c6144095a5d2249a01fc753048a014c24189fd0d46209c4128459089e2cf417980950fa61f542f283bb025626e42098473058600fc14d88ab1146490c91d8525046a1dd47b04525889e11640298b3d05e6120c2098473058600fc29384c70e0614947a84473967a3c3c2938ba688273b3c2938eca82570914227845900a62cf417984830d361a242a1875313fa209c348812b186e356c3ab87071a6a1464358884c82570914227845900a62cf417984830d361a242a1875313fa1a44095870910aa146423986b1082621362c88f168257209441386a3012a1f541dd87d30bca0914227845900a62cf417984830d361a242a1875313fa1a4462f8c330eae1c0c42a85190d622ea478b4095848a113c22c8053167a0bcc241869b0d12150c3a989fd088e02547678f0f0586))) (q (ReplayFast.packedGroup 6 0x22403e887f008601f40868afa80870dfc03e810d00920114046803f008620a407586910d1218743718285167a26f4413882500960f14155404b804236a2024c10d00fa093c59e837f104a1a6c3448459088e15141938751019e032c1e08f1c808b2cf4227845900a60bcc03e824f007e02241bf804310521a6c34884550166012c06386e30dc201441458033095e146412d8049035a300c4fb804518520cdc39885610dae20f407b40c780962cf401f8089104a3c5c2c880c70a421d4492d40c7807e02240868f7b167a3c5c1bf82a9018e4912025c10d00fa00fc044837f009621fc01f8053008620a4371802f04ca3d2c5d38ecb1eaa0b0c128404b91522cf417e810d007e02241bf804b1e2e16447bd80c7053a22ac3df87ec8097043403e824f167a00fc02188290d221a2422c84550dc61b84145804b199a26f430e8b3d089e116402982f300fa093c1bf803f008620a4413881b0d361a4422a86e30dc201441458b37095e146412d8049035a27dc52c8c27008a305c6158c2d1852087c2ab83430b9e0e943258629081a0fa446b410d80fa04343798300821b043403e88a7049e2cf434d868908b2111c2a183290a8e4842028c03f008620a422c84550dc61b84028828a821b01f41bf869b0d12151415f80cf019603ae0178ba681972cf41278459088e0c9c0298827019600bc6378c731e961c1407540cf86fe10ec47e8e38811b019c01f804310521a6c34b86e30dc20a1425b845f094901f659e837f0086209434d868908b21154227844700fa14842a18545011a1bcc941874d0eca3b82046d207007e010c41481f90dc21b8c34d868900fa151459e837f00a61a5c22c8455089e111c770810d050a023425b845f0432006c00382f7019e0344033836683f300fc04492071ded031e0298f7106fe139427582451e6101f601f808903f23bdc12080c700fa0aea15fc6f317a90aee029803f01123dc459e8f1706fe1a6c34b869108b2113c28c84b51e6213940228c2501ba34c468282f705fa1cc447789f124a62f0203ec0c70482014c01f80891ee22cf478b837f104e1a6c3488459089e01f41798c3718661c0c61280dd0a3a0bf462f821917823dca063c03f01123d241bf882524b614a43a883231c6501f622f8241007e02247a48b3d1e2e0dfc029804308b2113c223801b00fa28dc0a182f705fa08645f68e33065a3aac29480c680fb006c01f80891e922cf478b837f00a61a6c34b8691097a121c270851d043238cc03e852905fa0372120c053007e02247b88f49167a3c5c1bf8459088e0ae42c882c91c02004c51b824108be08645f68e3300fa3aac29482fd065a031e0638bd50de63dea120c69b0d2e12f4029803f01123dc41bf86910a323cc44f8896e83f3481c7758829008600fc371837f088e11542278459167a3b840868285067904360298ef9007e010c41486e1092a1b8c132845908aa3afc14582c3095e0aec77340eb81ba1c0c637407d807e02247a4837f1c6614a40298f710d361a5c25e86890a8a2f047b9880700fa346c4f840cb852e0e5445c409b80ce2cfa046c69b0d2e01443d08219096d022e67a81911635021e03681b6807f120c04386a3104a010c01f874b0d361a242a28f41250603aa043c0870116004c046408b8d462094021803f0e9a022c190808d021a021c008809b03f2032c1ac41f98d22113c15183db01d3077c05840cb88aa021c046801101d10236043808d0115026e045869b09061a44029851908fe021c046c06311cd022e3518825008600fc3a682fd0e961484241869b0d2207e404d808b09c24ad4065408b83f21a8c4128043007e1d2c290874d05fa026c045808d0197037426288bd1081023604581f90d462094021803f0e9614843a682fd0136021c241845908aa113c223808d1dba210415f829d002a032c45588a31f1a090475d92432476132499a85f11cca4a547b7408d904a1a8c021803f0e9614843a682fd03f2031c04580870d4a014c41386970d22115422782ff0d6202347998f7f1d5e0ab446785a91cba0ddc2c68ca5151e329a046c8250d46010c01f874b0a421d3417e81f9018e113c22c805305e6021c24186a5104e11542728933011a3b1c79c8a8f055a0b0c728837706c2304217fc8250d46010c01f874b0a421d3417e81f9018e014c04580870d76032c3b48eb6818f17d41e29276811707e43518825008600fc3a585210e9a0bf404d80870906014c35c86b30026090406382bf05fe022c93b85f50bde3abc6688f688117014c3598f710776022c11f835885ff120c3518825008600fc3a585210e9a0bf40fc809b057e139427c42bf80a617a47c140c78d462094021803f0e9614843a682fd01361cb40298829103603742628045057223d447f893b10660a841f2840d018e3e0c6cb8f7b1f1a0afc187864d101e260c5a3879f0ea63502063c3bb0e72031a120c4830d4a1a44344930b0c3907e604381f90026148a0fcc0870482138c783869b09061a44029851905fe3c643518825008600fc3a6874b0d2e148c00481f926f636d429285cb0e0a2a04513803d0076254c2c58bd68b9720943518043007e1d2c3a6937b0d36120c34880530a32209c34b8a83145200f401d895317b2162e36e84be8a4b36d4227845900a60bcc4fb8a59007a00ec5024523810e090403088e689c7) (q (ReplayFast.packedGroup 6 0x29e246ec22514ee08845268223148a1a2c349861d0f621f3c3e58a7b14f2196420b88f110e607264bd880c82a308941118a450296004401886910002088472381b102a218bc0e44151844a08845268a73024e057c53a81511c85072611082230002052c00880311c8e06c446e86130026114c2268693044a07241bb87ff14c21dfc53c41c9806208941118a45039221e469c8877121e21cc68688dd0ade0884526858f0ce619ec4af81ff086603d24afc221044a02d452648dd8002088c110814b002200c472381af0362089452286911c9e1a6434586931cae1684539862f0b02072427a897712a6237430b49538f621f2c53c892f87e61fc246ec0310446052c0088e570002088472381b10c2a1db4731403180621a440a58013002208941118a450d321a4c46e811b0b5229ca46ec453089a08941bb8a608063052c0048691006236dc0b48e73019a124e772802f1e4d00c6000814b002600244978953022e11b446e88e512de0894110803b029600246d2815f000200c401380cd1b5d00c62d5803b067e089c1108d9d01e2035c425852112be124c018496f829600444a981170d221a641108693028a16a45b849538002052c0098009125e00ec1108223153a254c0668daf12bf00bc6dd4953828a3692497c92f08a608841118457044a254c54e8ab50516257c12c815d15c2051c01a8da492bf088c1108a9d044e035456580b91b3a05a40668e0e925f114c11382210446115c1128dab02d200ec734815d125e2a7455a828b04b203544af8aca925f08941108dab02d239a40ae803b08a6089c22b8115125e2eb45a5828b04b20354623895f81723852497c22504420574229822308ae03341a8828b035e2eec59381911d1d052e1138221137227a4497814b16aa257c4b78b2704b22cec00080d5016e375a4dcc95f028a377c066892e92df089c1128265007601746cc495f925e052c112838f14d1052e110822506f205740a58dde829f1b1c130414b844208940a7814b1499254e08b81150219049e34c8693024d24ce2d48a1a925f37ac0178df68d23003c00a8d99088a115c229844d0036379c348826504ce24bc6f54691801e00546cc80191bb624cc0b48015001e366401086909267003c00a8d990036114c22b822514a60a2c066801f1bbd24be00a844508ae114c226801b1bce0064127892f04da37fc360838f04c124be6ed822514a605a434849158942126c6dd490d879e1f5247ec3af074e098201cc85d1896047c01c846c91e7004c94b412386e2048a16cc6a70d420a0402182d90ea60ad2477c06704061534476c1af0c7a078a17cc35707ea0d6a17ac2f508960be2473c6af19a923862288449074e092c12386b705ed236602d80550ba615b411e48cf800a0d3c1a380d8917f0d0c2b086d6917b0e942e78175267e03da45dc45f0d1a1a3c25a48b98172105410048ad88be1a1c34284b491530ea41a3825905250bae1d287a2842719bc10a420f91520d6c107841d042616e417548a988461b8c10982eb8cc615f2172c2eb05ca010a171c2e305d2010a2aec4010ab9229e36086e490ff1b1c356487b8dea14fc26d487590be238a23bc2db08ed21c635986bf257511de15982b5074611da433c2db05ba147a431c6fd0852107c3ce48618dfa108420c879c90ab006c35c89e309ba346c2ec865f0c6e159411e42bb8cba0aea420c7570e1d1fb6273846a88ef004c16d84770fda2104126472b8e561fc2420c3f51081214e60c846e909b1bf436e82b3083621061a380429053191c0f148278c86078a412c24d075e092240dc00d05020922403c00d0502092a3f6c2db002611dc1d7824c8f7f19a410947a190e223fa3cfc6c50646098a3c3c24907fa092a3b2c07109b51d4e1fa824c8e8f21ec13a86a104c11ce60068c088e131e543cd85d50f5d19ae33588188e0f127423546e98c1e15f215dc5d305750eb61d687ae825718e428d40ad85c2281c056812b07f2069400881de8dc7108c0ad866904291b7637e88628d3f0d2c1fb80428d37163423646979cd2369432ac227044a1952348cdeb019a377a32ac00d0ca90336110822501991a26110822307b606ba32ac27500a9191600b8223044a393218cc31901a917a600c81388bc319143ff45cb8ba21646332823c8b171b0c40887928a8f183c26e452589ca1312291c05f01f6002412d80a909f3100c0ef44e380d61be426e44a5875a1ebc3c3833c890716ec2bc447f876e4b2a1cfc39f0ef61e8a22ec035010106362f083b903191166008813688ab32e40b9444f859232bc5f7829c888f17843d7443b94a22ebc08b8ab087a3183c2bd43c18a2a31ea1d1c0630566106c15a43958d7a1d3a1bfc6390c7e15ea087c0af01520d340874367827e04e41d892ae867b1bb495c403f807e332a187c03f18750c0601f8c6085ff00fc63e42bf807e0f4215dc03f0dd1071601f81c4855700fc6fa42a9807e2362128c03f262908f601f869e8087117401fc04307461be4230803f0479091602581cc8483022c5c641f9994a299c08b8adc835b064c57c410d91da11b2075c659082e4c62067cb0316ea064466b40cb982e2af40c88b2e818f2a4c59881951659023605d80b901b9022607d805680fb1c0c56140538c6a073a028c1cd1072012e69c88788093148447c84c4808b006c1244043807e) (ReplayFast.packedGroup 6 0xcc25e40f38442088c553840b149e0fa40798b19074a173c1be881f0446089c4ef8217162e0d0c5a389670f4a25e4111869d162e1f7c07782210d261b2c57e82eb0fde1fcc3bc8631161e033c23892c30fb50bae4bc896701de0bac3b787f085d7173c3f482ea86fb207c111822713be085c1be86c90f4a259c5a38343162d0df60778f81103e088c11389df0d32088410b86931ef22c5c3ab83430d961c0c5a38afd019e260c4b3880b0b8e08ac58784710b3e0dee1ad878f0af903ce3ef8a4f0d32114c07987d70f5e03bc7c08223044e277c1108b170e061c140678ac102a6374c01e803b15fa1b7c55b4153844e1a74349822502a61b7c257927f00a9054e113844d08ae089402e8057050a2e520a6c6f30fb503ce1f4881f0442088c553840b044e277c52782170f0a2b940a38399162e0d0c466837b06f903be1108223089a1a4c11287b1100203cc1de87850f06058407785e7149e05340c8808b162a054c572414d844208940b08693089a1ec44008b8d16ae2e1c0a685ae8bcf088411281610d2611343d8880116ca33d46748cb102a7054c2d7ce810fc23a1a077c7b10d2611344008221042e08942f385f30bda10d452181ad103e03bc0c98ac311422d8c2e28927122616ba077c81f044208940b08227042e088c54d89d515be2bc40a38399082217142d78e81122e24443f38869119a24840778174886b088411187e4877b03cc349844d0f6220041108223077a10d43f2c197032a1ef45564435844e088c56984351596290c2e783a50d2611343d88801035a207c2f685e7044e085c111893112ca1e8c3f288d7159a064c4ea834315e92b36113822113ce0d0c5b344358d2611343d88801035a290c345844510321cb4566843495a708841118b6903262bda0d6c221044606b2566c22704462b2e561819313aa2b1e2b08af49587089c11089e7151f15845b34a438442088c1128a430326292a21ac433086210d42f685e70442085c11185cf126225944ab87a30fc21d8c5b3819315e90ef63d8868b088a03cc40c872d0d26113440082270442085c1128ab1077a2d945098cf514de33cc678881f07e60e942e783430ac22a3c1688869168e07b40f48aaf907206ec0b943bd844e088410b83bd0786293c0c88b8b171a27ac5578b889563089c10b8223044a2bcc58d8b1913be292458b83bd07862abe40f83a50b9e0d0c2b08b47151f259c4ac87a30fc21d8a546cb1903222e2a543c1910c6a2e32527c2210446089452781911491025641083a50b9e02543d240f38442088c1158693089a1ec44008a85150603ca443c1470732221c1004a858442088c3e187b704812a0e11082230f6a06b60d68b6a8f3f1a2c34e806900e2152236dc01501510d567508de309d63ab213cc38f06ae0e3c40886c50f2a0ecc13c86c504c109e6362838f10221e5495385d50f5e1bcc53d83d706aa1e7c36d82790d5a4d14021930908c22a0634e854494f70e3c1ad4355879e2434200835491d710a43a288ea94f318f40ef44f98c7a13e253bc3cd06b129d61e5835894e70b041184a71805600bc0108fa694db1bdc3a745c78b8e1de43d147658dfa1d92535c3b30f5d04461a6811094d317742cf4a678a061372530d26d053d297637687dc94af13742b184de94a31ffc1fd8a4d86da0d62522c4a104da2fdc369892b111528e61ed8cd8946f15fc09f4a3180024d0222ec45d023928ae0068092944f18442be4a21863a0c4c0214a1f802a301242ac359074e0d6a26ac6f91911134e26984cb09aa21522e5c56306fe15f42e5857a943b164c5da4a1b8dea137a505c3d7140b0e2c1ad4a038582495411a89fd90b6223a4f8c0092445278e35f8c1e93af02c417989c7844e088c00980a8938320449a249bd8d261a74345869919fa01d400484bf1b3a128401849b9844e0894004805692df1a743498c1f0d5a1abc28f495f844e088406b49538d32089c34e822500aa017400784b4926738fc3b48e3a921f3ae43b48eb491bb1f8475a469184ce323a30dc7bb0e21163e74e849d1b4d115624e803082a336941338e6882973c2424e8db2824f089c11080d4815b1a64345869d0d2633f42c18e2c80631a6411382230d260894348814b002200c44eb89c7015a045c49940ad844e08840188225138e088c4eb814b0012004434880011b4202b42c7812702a2286c721862f0b92057422a861b044e08844f4878f1442196400e82008cf74e04468461b9102220c94e9381039e10dc0b94455885e10c422a81ce8b1f089c11089e90446275c0d88a1f0326391a0a8c031044e08844f48225028a271a056c227044227a411289c702be28740a48e428063052c00880090062368401a814b00221a4401880091b4208841118225148a29340a8819314ee163c31780ac8b1f08841128a73024e057c00f8e42815b052c00880310d22393c0a8818f044a08845268223148a064c0c88a6d11ba29dc009895f015a1f2c4a98a7912ee13d447840ad8296004c00880310d22393c1128223148a08845268151032629dc0c7819114da23744af800112de1134222868b0d26186c1f0856f015a200453c88f110ee21e44878d390b1e19ec1518a57067602d407a496f844a0884526822701aa297405c8e0a815b089c349850b0159257e229844d0d2608942c083771cae2984307877f0ffe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c40c8ceb03e31be4076c8030fb5014e364808b159a08845b380471486054c56985cf074a088c54d862b044e279c077872d0d7a1fa445f81ad12ae253c1f9883b09ea19fc076840f0ef21dec381870516c22d245ae8053018d054e04a82210116011c1118ac303e2054c324864d16c61e0c11540958442022c2268693103e02520f8c2210116088c0238a4301de1a6422985c90b8a17345b08b6316b61e0c11581f10f5e2b341108b670f062b0c11389e70d16113434e8457088a089436486df164a00ec1d080f9109e20ec44d895704e209cc36b824f04521cb4398872f16722d7c194879f0a861bf436e87dd09ba0bec6e980a300a907c6110822713ce088c54d869d0d2601d403c83f116b9054e02382210446022c54d862b042e24c4491868112ee227c94e82d110d22d9c02382210446022c54d862b044e279c52180ef0d32114c226869d0d260d0c0a988030f5e06b436486bf081e1c0c3828b5d018e07c45b0805316920e749c185ed00ea0fc45ad40538442088c54d83f3044e279c229844d07da01d402980f9022600ec1bb823716490fb6226869d0d26115c17d851f0d6608dc23886e483e3088411389e704462a6c2268457022e1dfc4788b4900ea0bec1148237164a00ec1d0827282a708841118a9b089a1a4c497809590062daa045c44d0d26200c0f882270446011c0c989d515ea15841a18221012a08ac40e808b0c9e290c0778217035a1f5c3148f811f0e1c14381875715762bac7bc815315a60e942e788d712621fac4b287a682a7089c11189d502a6374c01e803b15d21b7c55941f1844e088c023819313aa2bd42b0834304420254115881d0116193c52180ef0d32114c10b844d0d261cb4407897f1302304c36b86c9034e20040d686291262173c3d78ad2834f1bcc3ee40958446011c0c98af50446011c0c98a4301de088411281a7012a07c456987850f062b7c0b0814710223a2a0f8c2270446064c4ea8ac90ac2208c3278a43042e173c2e389211a1a051445c4095808e064c111808b0d16113434984450129069e045804703261a2c111844d0d2611140d38095903207c45698411008e290c2e783a5044e088c0c989d50ac20d0c411808b0c9e085c226869308ae025446b86cd1566200c0d687db26520fb437d845b15ad07c61138223032627542b083431046193c5218221042e113434982250f0a1e0c56f816115e2051c1cc8e810b8a200c7438cc10359069e1138223032627542b088230c9e290c10b872d0e922bb405d85c703e22b4c3c2878315be2bc40a385c5034d07c62e781f08b8f088c2268693082318a44018af883e3089c11189d50ac20d0c4118699042e1a74498868112ae0b4436b80f70d921b2c01984bd15d1022e1138223008e064c4ea8a43044210cc20b81ed03d210441158adf0f0a2bd45698561006a22f2023c047011633c2076c95d0f4d022e112804714de022c67987ef04462bcc1138a1304422d9410b844d0d26202c075c3430b9e0e941f980eb03e207bc0f5843d10764bd455740eb87e618d42b083430b9e0e9446b868103da07a41688839037603b2045c7ef008e0894537822315e6089c509822116ca03bc34c8217089a1a4c2e383a107322ef4658878519e208ac2b0880308fe022c66786350b9a03aa3f7c04704422d94111844d0d26207c40545c7808e227443285c7044a29bc1118af3044e284c1108b6501de1a642298217089a1a4c22b843d2606234441d867f11361fbc5de803b10061ebc04586c90c6a103c1398cf10452158438280f9183601d417d47ef808e227443285c70fdd22761108b650446105c208822b0f0a32c2432c223008e2bcc1108b65089a1a4c1f9880b9006022a3f7c22514de088c579822714261a6410b843d0cf611fc667467ba5ea20ec2e685ec8b8f089c50980f3868633c2023c0ef044e088410b8223149e03cc0c883e713d6011c339867d0b8a17342e78b8716e62e2c1e38783045611f42d7867b168d16be34c8221074211fc594447d930620321e3c2210446101c2068b5706fb1e141154047844203cc0c8822713d60f9c5278453042e088c22683c7165200ec19f83a108fa08ac5c488230ac20df42038b570f0a2e2c36685af26aa03e40898115109e2d3c44d804704520dda2d7c3a1067e00ec1108223089a115c03a80770376031c0bb82fb10ca08a444e804686fb0e8419f803b087a0df441d85c688fb293c1d08227044206444f5833f00760f9c10b881d081a0df421e81bb107603e42b08b88878f08840798191044e27ac52780ef042e088c22686930b5e0f1c2188399074a2d5c5c58b890ac21e141158789170e194c40689811262200c54343c781e6064411080ef04460f1c203840d16ae08ac3f48b8d04421e145c5876f08f91f9e3458457088a1f9a3f4c44d0d26200a3f3c81906521f9637d87da878f03cc0c88227044227ac1e3867b86862e221e3c0f3032216bc113822113d60f9c5278699042e234421e9381107617b45b983c708fe2e2a1e3c0f30322088410b85af07ce2e2446688c1168e25e42268693100603cc1f3819101de0884111844d08ae2a1c5c6840f0fe21dec3828b4f018e08dc1798297078d17b601e855f0bcf05dc2e3c1bb01f116be110882317110ef637c86ac81e7088c226869301e6200c58d437d80760cfc33d817685d7) (ReplayFast.packedGroup 6 0x38c37c8eb881c7088411181b317263ae2045c0470442088c0d980bd1d2a014c7568d8d042e113422b822502a6378c17b8abd14b2309c60b862b0c9e102c1f3808b1d4205b43d884e30bf6384448f891b01c6039443e8b47124605bc0e5416d889a1a4c4008eb90f7a30b2045cd8d042e02340ff8881110a343494e8d39039607c42ab808b12420a740b688a301ee24ec1a1870e83e3131406e88f5066a24ec38780350ac203da0a9ce95044e088c226845701620bcc4e3805f00ca38440468ea0829b089c22686930f621ef44008a28817b088c34982210366011c22688031d6a1f943b48eb880a71a4c226880300a5023e294830501b9014e029815307ce02f40478221044606cc0238ead044e053475887db0df21bec7508e9503e20a64381839f1c220fc4208c05f12be148404a80dc87e30884226869d0d26115c28e82f7165d0e7e296830b01b90a6634582270442113434e8457171a27bc59a862b05ee01d402880b30a5a15245bf41f187ce089c1108457088a1c1414c82c9171a27bc5a2862b00a202cc196414d829a02f20a9c44d0d26200c05e814d00a608845b2862b044e279c0a980bd011e088c0d980471d5a1a743498eb101da1be437d87c71d423a545b583f30e061c145ae92450a3a14b403a805082a702f43f487d681a303443de87b7171d034644c8b64817b088411181b3008e3ae475688dd0442088c0d980471d721a4c2268801171a1f145b5408b85fa089c11085210115023e0238221044606cc2268693011e200475c8b6717121ef45c8408f80a6088411181b3008e3ab40a980d1100a02f417e8b7d0e923ac41f887df0e761f6c4a5894d0df21bec92188331d423a5404784c4817b08845a18221089a1a4c1cf80bd03e10e7e068815300a6011c110822303661a2c113844d0d3a115c5b38b7d07e21f7c3ed86f90df615241cf8e9487e33ab47588221044e27b440282230e6e251449d870b0e1a138403c82b90162378a068c153008e088411181b30d16089c226869d08ae069c3ee87d70df21bec3ef8b6716fa3a542a480d116860e7e06a829900be0bdc59940d19d423ab4113822301a20e7c27084e506aa1b6c74c439f898a4a2447a415382a60e7a045c0db01150e7e349844d044207c64018b9082a714840238221044606cc34e86930fbe02f47588b890fb61be475084c30a5a2ddc708851d01df017c4af40bd8fbe0532029c22104462aa41108223154e2a6c0d980471d5a1a7434980531d621fa455687bd0e061c1475c8a9f15261f6c37c86fb1d42147474a8091017a1484296895f1c2102f634582270442088c34e8aa101ba152404ac2fd01a9014e111822100a61fa4556408b817a3842029c22104462a9c54d81b3008e1f7c3de814d1d71011e34c8453044e088410b8223089a1a4c11280ef008e014c0cb8195147a273c55488230686158404581530e5a025411581a7081a20044078aad12fe25ec3148c1312421b5c2e786c90f5e2aaa04ac1530e5a022c111804700a6065c1138221032a273c55485611046085c226869303e20e7c45f8957012a24c21cfc04700a6065c0ca81f102a6022c11182270442273c55485610686208c1128a3d01de1a642298217089a1a4c22b86c9102220047c08aad0c520fa438289271262031c97487af15560e94366839f087a2a4454b8407046e2a641c7828c812b18a404a415382a61a9c111804700a6065c1108195155203bc226869310061f6c7c08f870eae1afc7bc41538116088c0238053032e089c1108195139e2aa42b088231312089451e80ef089a1a743498803155a18a40a9822b0fae10347c08f870e061cbc3ab8a9f15423de41ce85c90b9a173c5518a9d155611c436c8519099a1ab21cec2172631054e111804700a6065c110819502a62a5c349844d10062ab41f486290116089c4e78aa90ac20d0c4118225147a03bc34582170d3a115c222881903e21f6c49189290df21bec33f8d390fe61c0c3828a9f018e14741798075046e03e401d8a9082a7014c1108047032e06541118693089a200c55683e90c52022c11389cf155215841a18823044a28f410b839d02a607c449388d725d2101c1cf8a990f0a2aaa0f8c2230442089451e85c50b9e2a943c18aaa82a7011c02981970442088c0ca8693089a200c55680ef0fae1dd47c5408b808e014c0cb822304420654345844d0d261114326864b04562a8404581f0812b200c556408b80a6011c0cb81950442088c326822b0c962a843a487430e7e192455280ef01da1e3c7a98263005e3c02029c2270442022c4f38a8f008e290c0a98ad30b9e085c110822301162a6c315809500a608ac326893112ca26041d280ef0f4a0fc4396880887e30884113808b13ce011c52182231536054c56985cf012a18ac10b8053045619345b3893101de113434988030442088c11581ad0fae1fd43ab8f8680a7011c521815315a6173c1d280950442088c0458a9b0c56085c226869300a624c44b287a310061dbc0d6423b90d20b442f34053808e054c56982210446022c4c780ef089a1a4c22b85eb0c962d7c5b3805307e21cfc3a4874301da20047c08f631ef206b4382879d0d9a031c3568b2504760bca076c44d0d2603b21f8c68b089a1a4c22281f1903207c41f6c68b0d3a150a029c08b0442011c3258b5f0d16113434e8693088a)) (q (ReplayFast.packedGroup 6 0x15a0d3c0470dda1f6c363816d8dda1c620a9c6bd183d02f611082230366011c05e8eb50dda114c2268457088a1dac3ee837b1991053647387ae81db1bac47340e38a7e286a05ec221044606cc487408d88ae111419386c50659022e1a1876280a70d0c2b0894880a3173c62b404b8dde019428584dc808f088411181b3044e113434980471d5a02f474a804b00a20b0c74780ed0d3a1a4c111808d044e014415c80b1044206cc0238ead017a3a541618e8f0026029c03292b500be0914345808b02a6088c028808d044e08840d980471d5a02f474a82c700ea012c0298225145a283c4ed89c90c9e102c31581cd10e634340a281fc8117088411181b3008e023402882b9044e3ab405e8e9505863a3c00980a700be384403281a71d410146046804b017a088411181b3008e089c226845700a20bcc04584e1138e019402f8ea11c220534071816d145a069e2948e9c829b022c27080bd089a115c02882f3008e088411181b31d5a02344e380651d42139474c86b9000a012c34582270d261114261814d0f62200414d88191d6a1b0c3f086ad0e7e28ba0a6c0470442088c0d9808d017a113422b805105e6022c27089c700ca3a842618ead09d201d40258053044e3ae40b689db029a283a0b6c0bd089a115c02882f3008e088411181b301163ab404684e1138e019475084e51d321ae402f80050d161a740a9c5490de60a640d3414d8816054a045c04b008e088411181b3044e022c5068a25029a27640b68eb8811702f4226845700a20bcc02580470442088c0d982270d26022c076c8011d72038c076829b85361ef43da8a16853728543e18a3a81db011c110822303663ae4349844d100203b2122c69d0d26118422f851881db012c0238221044606cc7568699044e1a4c1128eb50fc227844e6864506f6391c2d181171465038e0238221044606cc75c8693089a20040258ead044e237451a408b81161be4076408b811601440468091017a088411181b3008e3a5475084c711fe20cc14e80e3048a3ac214cc7430d59091637980ec81c70bf41138221073e0354708408b80a2023405e844d08ae0bcc03a804b0442088c0d980471d2a014c0458227044627543d88ead053e228c49d80e307e61c42071c227044627543158225138a193c34c8693039a21cc48c85f90ade191472381170b462842045c0530c9e1ec404680750096011c071808b0c560f9c0e685fb123221ca045c40b0c9e1ec414c808b044e088c22686930489038e025816d0532038a122c62904890a661138223089a1a4c1f4824590062782071c0530c9e014c20587b1008e038c44088c30791038e0238221044606cc05e8e9500a6038c0ff416d80a6102c3d8808d00ea011c315815387ce4bcc0e640e591820f22028c08d00ea012c0238221044606cc05e8e9500a6089c05889f513f22744270840b0c9e014431583e7039a1ec44398d0d123207fc2fd80e3873e3ac4061c811034d023602580470442088c0d980bd1d2a3ab4113844d0d3a1a4c22b8de305ee0b24046851d06aa27da046c221044606cc023804b017a115c22682f71d5a3a546f182c9044e27d44fc80510f6227441f3862b00a6193c20584c1011717ec48f88c907910146113844d0d26200475c87bd13f5012e0238221044606cc05e805300960144750808b00d60a62045c4e1044e088c226869308ae111426e84d90df21bd44008eb90cd6275c74a8ead044e088c22684571bc60bdc03c82c901862b043da8ac480a3138475682270446130427283551d32005402880a88097088411181b3008e3ab405e8e9500a6089c02582b905860b247478de30026029c028c05f0531012e0238221044606cc05e8e9500a6089c34e86930116012c750851d011a1044708404b8442088c0d980471d5a02f474a8053044e113422b80e505ee01d40f98e990096369c028864f05321304059816d1d3a1c1c46f921f125a0a6c388870f02a620e4168891e80a3011c11082230366012c6d38ead044e02f422b844d01ca0bdc0f98e9900ea014c34c869d016a3a742c784b70e0e2bf446f892d0e221c3c31a805107ce333a025c221044606cc0238ead017a115c22680e505ee022c03a80a305e63a54029844500661954748845b1c220c9c05c8c0b114624ec388870f0686158407c804b15a231441f486350489012e11082230366011c75680bd1d2a115c22680e505ee0bcc32a8e910116028c22d8e111816228c49d8711006601d402980e30095116e111822703e61a6434e822501120fc602a82850969012e7488e950446115c2228e11064e02e493e8ac9114618ac49d87110e1e0fcc1a18561039a012c07c40e58116088411181b3008e3ab405e8e9500a61a7434983f10a3e1334072847505320a7c451893b044a116c52a4475844a295400784751b4e00f460a44cd9d2a089452d829902da0a74451893b099a003c23a8da7007a308a266c22514b6116e22d80351b4d116e0358227044a257c02b853f0e1e12bc75887571d510fc6113822300ea07cc03280a7001207c214cc0b51c2107c674c86990d3a163c0b7c4b700610396029864f0816130411082230366011c75680bd1d2a039470881ff1102246c0a9882b02db01ac11382210129054e31487bd0bf503960238221044606cc05e8e9500a63ab405c829d114624ec38880e38f7a) (q (ReplayFast.packedGroup 6 0x2924067822713be03ac01d8ab7007a2bf4019898d008e1a6434e80f10dda4c1425e40f1889a1a4c3ff40eb8446089c06889df01d603dc425897b10762bcc1108aa70816089452480bd01e20a6445e8147029207ac5728b15101a1e3c11540f1819e088c0688af304422a9c205898d008e085c078814d087a0f9456087150e3604640b9414d8446034457981c1017904663c086ac81e3089411180d114920e64572878502e5033e075822301a22bcc05e8221154e102c11389df01e219c408c80cf045605340c880f70392212a0c8c22504462924113803513bd053611180d104422a9c11389df01722b4405980bd019e08ac07881190ce22bcc12083e9103e102c1128a49131a011c34c8453042e115c222880d13062d1c1d08399074a2adc572829904b21ebc076832e819f088c11080bd048203c431880cf01a22a9c11389df131a1a2c22281911612053405c8ad10e921f9c0d38818829b0344111824101e218b45878221017a18c4067867115e60fa440f80eb154e102c1128a49044e277c10b814c8323088c068824101e218b45878221017a18c4067867115e60fa440f80eb154e102c1128a49044e277c10b80bb029b221c572878505320e9441f8d3901ee00cc01e8bbf15f90466120822104460344553822713be2bcc05e868b088a1ec41e287b70fc604641158b09103202ec71d8f1f0642036a078c22301a22bcc12083e9103e03ac1108aa708160894524822713be02f410b80f10f6e08ac08c8b090176195c443805115ca1e1414c41198f621a2c2228221044602f412080d115e61edc11588190e5a2634023869908a61cfc0a68ab081e3088c0688af307d2207c1108aa70816089452480bd008e1c0410b87f312da25e44bd8b4707320e9457282990f0a08ac32c880c81d7088c0688af3044e277c08c80bc81a302f40238701044e08840758a4f032227ac0df81c301a210c41e183c70532173c0e78241150e103c4b98975270234e41bd817702ea06ec01280f086f702f407581910442089c4f58a4f037e070c06880470e020f0c0e78a870482103c4ba8c1308122d042038b57006600ec59488a90d922f1422d41cf817a03ac5278191037e070c06883c70532173c1108223081a08ac2048b41080e2d5c1df822713d60f9c02387010d16085c34e845b0ac2073c063871f0e362dd403c863306f6255c41d8905126203d427b852b016613045bd87490a910dee113822113d615844c9868b08ae11143b3808b0d9a1cb459481e9903209643c692bb0651073e2b08077059e22c4973883b129e03e43b3803300761b244548b28838702f407581c19046116a0dfc227044202f4075819113d606f61a1845a81a3088405e80eb03220f9c52782170446113434980d10ce617142e785cd170e0a645b987830b5e08ac5a3847d0f621ffc54240d1844202f40758191149e011c380822301a20e641d28b5705321e14115817304822a1c542840f12da25ec40686530f122e1a0b9c047089a1a4c079ca5d0ffd03461138221017a03ac0c889eb07ce293c02387010d32085c111869d107e10f460992f50cf62dcc0b980d101e6235c31981bf0c5e033c0bb8b83006611c422d84bf0d920ce2079c0bd01d6011c38080f30ec6116a079c0b3044202f407581910d161a7439685310a962dea068c21701d60f9c0b98b4712f220fc6098d39044e088405e819113d6011c380868b0446111407980f50ce201dc03c80c7019e1c7c120845b0fe6022c3d880d10e5a20620b9c227044202f4075819113d604662b0845a81e720fc46b8d39038603d2075c22514de269c0238699089a1a4c0758cf50ffe03cc1cc83a503fa129414c40f3808e113434980eb19ea1ffc376822514de269c34c80f30226045c67385a90b461ad41ad857d0f221ab2079c227142603cc60d833b037a089453780bd042e05cc33e86770b9e046414c84f5113a10f20b9c047089a1a4c0758cf50ffe1bb41138a1301e6306c03b833b044a29bc4d380bd0d320884111869d0fb2333c0b986790c6618bc9aa80cf19ce00cc01d8471177a4c1425f4173844e284c1128a6f01e6306c3ec8ccf00ee0cec0de822116ca02f434c8217023232fc43b84f500764e045de817308fe07a414c8821087903ae1138a1301e6306c19d80ea81e7089c50980f303820904075ccf10c6a207c0de822714260894537822116ca02f402387010d32114c10b822301d6158414c87af113a1b245e2895712b2304c41d8b4708220e645de81fd08fe1e14667822b0b9a196449441c1837a089c509822514de011c22686930e2a1c7c3ff8cf119ae01e431981c110f2073c089811719ce1a4c34c85a306f61f720e0c227142615841a180470e021a2c34e8d391206304c41c84f70ec602cc29684c10e5a152466f41bd817a10dc21c83ef03820fac0de83f3192233d467884c3044e284c2b0822514de011c380869901f24d5441d85cf12ae0a643b386c914d5130e60d80470e2a32441138a13044a29bc4d3845308ae00cc01d803d177a333c11b930505290ce61a18561067111d62b0893f1789116e1108223162e06445c4441180760e8407c81c1168d0d5637592aa853302f414c8cf2848302f4110822304810b1e22b8445056a0ac4034832e85370b7415842998442088c54641fd817a08841118cb116a6064c56f41cd896a) (ReplayFast.packedGroup 6 0x65c0ca804701d6014c3248aa50f1617ac33a867101a2089451e83a5044e273c4c488210e02085c07886ed02da1ab454f871b018e02c403d8dfb09ee1b744838def077e05ca075c44d0d261ec43ff843480a7088411180bd023208ac06880cf007a06541128197147a173c11389cf1042011c380821701d610bc203840915322a540c98053029a2ab2029c04701a2208405e80cf007a06540cb8221044a088c51e85cf01d610bc08c822b080e2a642048a950326064445983bf0866089c4e789890e021a2c10b8457088a03cc4948c1302e22a7c0d380c70e362aa402980f90e5a07a454841a780f60b3a0b8c0f30e02088411187130e3e05c455441938442088c4c4844d0d2618a43138aad153e064c3a2816d0ffd064e345844510321e340b641718446089c11089cf08ae111407c876315221cb412c82c7065103ae1108223017a0344067803d032a08940cb8a3d074a173c11389cf1042011c3808699042e1a740b880eb018e0f940c886270c4a2a7c5518aa906721b243658a9d08e212d20c8c21701e61a02075c223044e08844e78217032203ac34041918442088c0c8417181a202f4067803d032a08841128223032e28f41d28227139e2084023821702e6031c0b881918c52189c556871f153d05c605e82230442033c01e8197042e03444108195044e273c1128a3d074a05cc06385cf1312011c380845308ae05c455680f31252304c38a871b15520d0c23a80f911ae1b2454883e3152e08dc35681778d8e0a320b9c3e506762d1a0b8c0d1017a033c01e8195044208941118197147a0e9411389cf1042085c1f48b4706862aa208cc0d1017a033c01e8195044208941118197147a173c11389cf1042011c38082170f86193408c8aad0c520fa40a6c7f312ee03ac4984119807a1034067864d0f86034405e8195044208941118197147a0e9411389cf1042011c10b81190c4e2a7c38f8aa9018e0d0c1f292d6823302f4067803d032a065c079840d0c9a1f0c0688221044a088c51e85cf10420e72079c223044e08844e780eb8ac22aa201ec2270446033c05e80f303262754521804701d618a43138625035a2bac5778713023200ec01e8ab28233011c05e80cf01d618a40d680f30326088c3138aeb0e26113434987ff0c4a2bbc11389d515ea262c0688a430e0205c405980b901762b2457681190fb900f61118aeb1316089c4ea803d029a4c145744171844e088c4ea856106860e942e786990d2603dc427883b2702255c0bb8bc502261b2c2d4847115d10536113822313aa1a6434e8033007a4acc57440eb844e088c06780bd01e6064c4ea8af50ac20d0c32780d114860e942e78821008e1c0434c82170d3a11d434086c90d960b4457482eb01d603da0a4c68105a203da079c22101e62c9411389e701a2033c05e8047151e290c110822713ce00ec19f822315360e942e78701047625645b380f98d9a2f12079cacd0442089c4f380f9151e02f40678221044608ac0a4864d153618ac0688a430b9e20840238701042e1134349893112ee103c07981ac8293113434987b10ffe2a0a07cc0cf0442088c54d862b044e279c06880bd14860e942e78821008e1c0410b80f902921b2423a8b66829308844c782231536089c4f38b670e021a2c229821708ae11142b080530d021cb411d881900661bb414982950d8e349a07cc221131e02f40678a4301a2011c380868b08a6115c22286750c9619245af8b6301f22d9c0a4881907da1e3c3c586ed0fb6349c0b6828d09c6046413141498442088c54d822713ce0e942e786990d3a1cb4045895712b219ec11d82eb16b503e611086750e021b240a486c914860e942e7895125d21e92068c0cf017a011c380869908a6089c11082170446089406881930c5606544f38a4b16d203e423f87af16b61b245478b67159a17344118bc512ae19ec49883990c9a0df40fe40f9819e02f406881930442065459280bd019e03440ca82250442064c525822713ce00ec19f8b69131e011c380869908a6088c3d786bf151e053407c807500ee01e40638b5d0e2e25ba0a6c221044e279c22986990f5e2a3c364833f1076255c0a4c76716cd034606780bd008e1c04113822301a205240a68a4313aa05c4563822704462754559803b067e05cc07b4171844e088c4ea8ab300760cfc1d082211536114c34c87af0d921c0410b844d03ce07b457a8823178a0ce44ab895925ea4b740b88273022608a41af837715ad05ce113822313aa2acc19f84530d321ebc364883b12ae1d9c57a414d88a61a6406787af0d9202f41108223032e2a445548221044a088c05e80cf032e28f411389cf00760cfc1d080470e0215845e2895712b220ec96e80f7004e09c20a4c0bd019e034422986990f5e1b24023870108fe052411382210446290c4ea8a9b15ea2ba41a18561178a00f44ab883b016a03da0a4c4530d32033c3d786c9017a011c38082270442088c1128197139e28f45548a9d068615845e285cd007a255c41d88cb01ee00a425140d18442088c56981971555033e05e82270446034457989df037a033a075c1e703de35140ba40cf808e088c068898d019e03ac0598221154e089c4ef80b915a202ec584817302331a2c34e8457088a1d244758819065a15240b686ed0f3e1372075c0cf089a1a4c07587b10ffd03ae112822301a2)))) (q (q (ReplayFast.packedGroup 6 0x1234299489986921d42443c6b7049122161a3805491031a8435387208957108425540e581ca25b242bc1a11a3d066642b819890fb211442c4879869a0922099c3510afa15ec09981b3036a019c371486587fe209a163c3ab10c9076e0328407047a0b1c0ed43e3874e0f8a1f2c3a70a2e0f9495144118d46018c2088a7490ef0e141b5835690eb0d5c1ac83a904a11446288829c83c304dc09e864303c121ce1dd835890d31dac8ff455b85ca156a432c5d724ad213e35884a70dc90c7e0968188862b0c7c18a484d880615ea3b1c5b70af917ce2f9918321ee17d48b845f38ec617cc2f790f48ec71d8c87e43c186720f02269c84d09a634744d1484d8c72132c30e483f80e21bf4159483986d220ae1c2835690531adc391482187221e6a40ec5bb101f0e440b2480d871e1b1c3cd4585901a45648af8585210520364068cc7210d20362c685832301202e1c183b102b920260d7842306b518c606a863101b1201632181de855f0f6c03682ae85b31a9c16c84dc878317441e043a18de60e82400c52701151fa63f492f88feb139c26347ef83a202a23f5c1d103611fa624582bb0af51f9e8cc830d22891f96182830b22fd1f8e35783bc8fbf0a14091412f814204bc414429184fa0a4210fc823043d0ef623083bc85d71be417542738d9209ca1b9c01706e5145e37d851686cb1abc1b2421d80c6087236dc06f0db50cde37a83368fb3002407d80588f9f07440d74315862a010a3e3c00525751f1628f84d88f871f0c83f800d1f451f0e00b800b1f611ef635083210a7e29b223bc06308ed1ede957868d03c11ed6142800d04951e9e03482b48f4b118494947a3804e40ea394c2b90e511b6e37c86da8f3f312c5fc479d8ba21e623c1c6bf09e51e0614280ce8edf17c4264427789ce40420f3c277049106760f3819c8ecf0bb412d47638be245e21f6c3ed04611d26118825305391d163b591ae8e87199c40c473f85b6093239dc8fd007d1cbe8da876923651c6e873876921c91c668f286af23cd1c5689f86b323e51c4e2f8870d89ca48da385c76b21851b4e49586d28e0b01e456c47038d0e1462288d28f0e1d10ce28884328de30d842c684e989ce13a236fc2c114c11b6e30a84dc8db31dac8874649859613c40dd864908dd1b5e261846e8d9b10143ea468981f602a2340c565096919fe34686950a32148a33ec79b075a1e4a33dc4e104b519e607d84de8cef43ac35790e88ceb462c35791868ce713c4274c4e924a919c642388908cd7450c35a91328ca70b24042464d85920a7a324cc5d010918ce16592788c6319b4108462b84d229ca314c3611405189e16593348c4b403c35790108c4313c4166461fa29a0b2c80245fb8526091a2f6c02d215d17ae01785e780463eea2e6c2c314c1172e07d80a686e70a041b982468b93059c08f45c789363eca2e2c26500a916be3b5911e8b4f015c02a849504ca323a1f6c3ed0e1d11c62b784708b4b1dac85145a18ed643722c8d1f30d5e47da2c7c76b1fbd151e3b5913e8a631dac8f0452b8ed6438a28bc3dd056914263b58fac89ff1dac894414d829a016227bc6830d1e150a27ac3610b1a047c274c87508dd137e2238054899b47b43b491ea898724dc46f44ab8692010a252c38f0f31128e3b591ca88ff16042c190a288fb109c1084475a0d21dac8324471a0961dac824445ba0a21dac8294447830e06242ef8058887b17442d044398d061a342df4437814e02ac32381de886b010c98486990b7d10ce28b823c8863074409c442f8d460f4c1ad8421056d10461e583fd0569103e1fe82f2881b0ec42eb92ae880f088c11380a6880717442d443fb87fa0dda1f7c2350e220fb6496888c87d70e449a743e5884200fa1e3c8111905076e0ed80ae834b06941e343e38832010a163c4ff058d0f1e1fc81de87871f2c1fd87fe8783137c52b8590877f1a0c34285a887731a3c34a85a8874320443e9439d875606221ccc0a9080602aa1afc57906be15f21cac42704290df6008859903b604fa1bdc225044604da1afc6370b510cfe31d87fa85df0bbc173804286770e3c1ab43398c6e18fc26e433780ca14d427f84da86330f741ac43018d4a23a2175c60f03860b662e584de85a30f6c1ac42cf8b4e1a342d242c78a1208f214dc137256204fa14cc92d11bd087616a83150565014610e80508523003416c421f843e0ce2147c061060109ce00a89bc84e301c4426408b8686022a120c3a911c108ee032812681130024044422b8de20a6a109c635125d07f63778a6683df0a44228828e83db1bcc4e041e9895628720e7c01114010726375839483871be42a341c185920a720dfc0690631021e1ed808682331bf408c40cf8d6e033a029c41f00a506f62ed8a6a835b1adc47941a78856084a0c9c06d0d1106461dc844682e71ad41e041718dfa1e720b6c4a108d905361da8188823301c426e40f987962882045c56101ea20f404540f38c421a0c30f40f187220d5a075c63b0ffd03461a28326819f004c1768248818f0cdc36b40bd8d4e1a8427d84870aca136a029c7cf0cc22062023c6c70f3100f63458221044611140238701017a033c01e8195032e046411580eb00a619c433a80c7155a0fa43f989751826034440c86ed0fb5034611182270442273c396808b1551031e1108223017a046411580cf007a) (q (ReplayFast.packedGroup 6 0x11b2196cf750d32114c1138221089a1a4c2d483771cb20c361b0858d169a02d4504428f8572115c22682f1045a0bcc357800100be033434c8453044e088c34e8225051e15fc09c8377061a0cb425f805504ca08c4446839ba43e21cc14f432d88a611341bb86990f5e089c22b822500ae0a54191801d1b9d0c8e2c68da104da12845d6877d17a10c3671d858d1c150a3e15c8457089a0bc411682f30d5e000402f80cd044e08941808057051e367413684a107350a3e00082b9045a115c22682f30d5e0bc402f828f01990c0634c82270d3a089424a84bf0b8a0e6a147c699044e1a7411284b500ae049c1cd826d0659033670a8027051e033475e428f804a39a2116c09108ae1134178822d00be0a3c71042938d321a4c11a82930b510a3e0138ee5004a0334739422d844e088c05480091b6e008c79340a38d161a4c30e80c08123115c22682f105e60ae427080510146024428a8ec5060236dc1478ee504ce3cac18683bb007a0d642f2835d098e104c116430d9e4e3c14795822704424914290852901ae3882147c05108ae113417982f10a2a028c1808db7019a0a3a180c699044e1a74112849300ae09ee02a827b09690a3e028844d08ae0bcc1788515003e39ca121c027004a39b210fd3350b1a224a028c21f00a20a3c37e846104861ab210fc4650d3a1a4c0288867043e0a3c038844d08ae1c7418082fa8487090c10f84650d3a1a4c028886708a6115c35f828d12a5090e232869d0d260144433844d08ae087c147846100e2001c00482fb0e3a113422b846100e2001c00482fb0d8e249210fc051051e1184232869d0d26219c15c84e1044e08842268457061a0bec38e821f048606fc1918227044206fc49286c1024e323c235826d11be21141f842438486008475e42438572090c3c180211de9090e2508243191d0fc66ff8bfd1c61087e147821f099601441478071044e08841f881bf065a36721f8c227044236bc01380d71b390cb60148dba8647007470a430d851e0144038846126c90a9e71280251ce90a4e1ae837a851f0144232869d0d26258c28c421f80a200f4153846126ca014401e82a70546119434e869310ce113422b82fb0e3a087a122c6bf0dc9090e136826b1d79087e5d5846104421a2c113869d01aa0d542a541c98d161a7435e854a80a311941108223089a1a743498457088a022c17b82f10a361c5c38e871f08c2014426584cf007a06c400383e104860d5c1de878d0fa5014622b844d01160bc417b87170d261a74232851b00a21b1c122405188ae113404582f10d261a74232851b08c20bdc38b8d27043e0004113822101ae111406881c9089a115c04582f70e3e1c04349869d08ca146c34c84530d7e12fc3d78050843f0724349869d08ca022c28d846108ae113417b871f0e3a1c5c380869908a61114003889d09a201ac01e83e1077a023435f84bf0f5e21fc028c12708a6115c149821f00a109162308d26843f1114068808f1c3238c41358d9c811f089c110808e80a3089c1108223044a2f3c5298b27156a2f4c5e889f3173a208c1a183a50c6a0fcc2b0841500a2087c32786571742132c5e441c981161a642328457089a0bc400682270d3a08941f8800d044e089402b40c1807a1a643458221089a1a7422280c082973bc40158e7a8117022c04882ed048a4d92093c9151b8a12747a340c1851e0f82047cb6f011e27fc06089e8811f089c11088348117028c04584e1089a115c179850b0e3a229a045c46505721384345869d0d26130428c851b0e020bb417087170e3a028c048808f01163b0476480bb0a9238542a2852901ba0bf4362874e81771a2c11382210d3a035406b83230a85022e03a8227044221fc35485a7024e022c19180d481171cb434e84650d3212dc35484c10d16089c11085450e9e0bf40e486e5029626444c289ab135202ec045414b8296245406e8e310a523d1a0e4c26504b2323c5f5814a824f1304345869d08ae11142a1895f065a097c1328231191e2244446814b2486487c263829f0bca0eec01e408f8d261a7423284c10a360244051851905c20bb415c84e10d161114186812701a2151423286990d3a072425a89b9011e1a44473829f077600f42f284c7246e23d491d88db046a238423548e79156228c625923b08d611bc11a88e18eee24547ba408f9d7a3b0470a808f1d91049e349869d08ca130428d8091044e088406b84e10d3a1a4c23284c10a32146c17682e10146024415c8521024e0bf406e8ec111c21a42186c2270442115c222832901aa0ae422984570a922384145830c8a933b0476b839f1c290c36345869d0982152422b84450652114c22688e71e3636cc7708e1d0a5a0c341338b9e91cf239c1cf8dcb1df631549358c0a91cf38dc6ce8e19060e30c462a469188a6113422b84451b663b840a5869091c30ae42d348a785723b342d38ecd11c236fc23286990d3a12dc79f849d191e099413688a71eb1169e11382250b4d23866df8ecd1dda1a4424e8f3e8f6b1acc3da48dd883e0f822d1c63f0b45235e1b4835690f31ae400d827d10f20172468c4e7246d062646481888ffb1ff440186010c8215ea466c5db0af1232e130834704c523262eb85dd0af10c7e2ee831e9187175453548b98ba612d2459c6b326fd22c62e886410479228603080650c39227623093709137) (ReplayFast.packedGroup 6 0x45e08b8e0e80770a4c03d8e0f0076045e1bd800b106900ee09d8293006a39cc34c8693044a390c2d48783022a11bc02888e32432045c6ef8065080e02440048e691b4a0d84152803b14c5045e1498e4302761a6434980350b521e0c03d8e0f0442038412180b50b4e1a5a03dc13b052600d434c869d0d26045c03a81f91c8616a403d81150a3639d4100841707dd04561118225192a2c0408a8a7c87df0a4c1d2c76b1cf5080614980351ce604ec08b807b08de238c42f88df108a07e47218e6724aa06ec017836108ba1de203dc293006a39cc09d811703f2390c34c86930b521e0c111844d088a139c278807900f639e47408ad9157e0d8473482dd0ed639ec20b83d1254907e6149837b0016369414980231ce904ee14980351ce6088c112857f0b1a04ec7214117852600d473982270446377c02f8e75022e07ce054811b80a2101a08bc2931bbe39cc00484551b490246113822300262edc04540358526089c111871d1c861ffc70780351bbe07cc00a805f023602a42038e6909c2145404882b906c23a0417d8e8b0fc20fba01ac35900ea07e41dd8293074a39e403a82010e3a390c08b857f044e088c1128e6724aa06ec934885b13a629042fa888f1d1600d418c8e7114be08b43bcc6971cd90e9603a820105261c7472187ff1c1e1dac73d845f044e088c112806b082e399c0dd89d3148200d41d28006882f1844196420185261ffc707876b1cf61c74721844d08ae11141b08e6906b207e435c801b049a08041f0808d05ee183c28184e28403117c04941f98526377c3b58e7b06b20eec38e8e43089a115c0c98e7102ee39a435c801b049a023417b861100de07f20bbca5f0582320208dc0150446089c0f986b9049a2edc046411785261dac73d871d1c860804111835906ae15e42bd878902ee045c3be811b0efe2c8208bc223044a07e43bc8116874b003c6d242fb80d20bea100c2930e3a390c3bd822514c608845a687ff0f061dac73d83570af21e3c3c48ca71946196420b83a50b9e08044419381006a05d23bdc2930ed639ec38e8e4304461a4c11283611cd20d641ab85790af61e244338873022a2a243bd8a8a90e72c443bd8b1290cf1f2c5284835803a3692400c61100de06c23ffc293005239d23c1c2270446089450489dd022a272a38fc1f301191c7600c837a8e2f1a5c12145e980220dea2d3c3611699145e16e8886845b0a4c11642fb85f617a41138221037e114c22b8953051a145c3548a2a8a2f0bec2f48227044206fc34c84530d3a115c11289530b4e0a3495d800d0d72073217dc5e90df6113422b85a70d7e21c419e816d00120bec28b416d844e05b22f4c227044217a40df82930e2e007c7364717804217a22d3c4610b4d1b162cd85788d230a4c34c868b0d2616fc2ba878b09a9195e1ee835a8c9f0a4c00f8e748b4f1a2c11382210d3a035c2d380d48bd30a4c6d28227044206fc0158dae82df01d434c869d002a05ba2e2c2270446002405445a78642150a196c22104460cb22acc5830c91152672981bb1bed134635e92a0899f138491b44558d321a7422a408b844e088c203808b0151115625b845483cf1acc0f344bf811a02c213dc699044e1a74112827b096d127e11182250b3617a2249c6c1183d045e56d811714c901f603e8ac48527088411282928877185c0d8408d851e1b1c046838f04c208dc19d44158eae1442196c0670361049e19681271e4d0fc62708968865b049c797849f1b6d0c8e1ef861300790c3600f8dba860300bc70c428f84420894147829387220572147c22d1dd200b4736422d805e00ac73a4177889a1a4c3e587fe819b1a2c2268693088a03320b9c06701a903361f0861d0079023e3768d26811b089c111844d08ae0bcc1788091006200540b980a900c2028c04686b50dda117c34c869d01ce12f2046c22704460054054845f00c2028c37686b50d5a05cc2298457044a12bc0bb8054806308b40488457089a0bc403a82f305721a6411382230d3a0894066803101520014030805f01461bb4356828f039a023438086990d16114c113869d08ae0a5425f81270a8a023c70a8d9d1c5238c47128a4504da27cc4008bc8851f115c22682f10122089c111803101520014179806101461bb406680e68517149c2968e2482db089402b930500a901062ac829c8063033422b844d05e2002401880110d32114c34e83770d7e0cec25b828b0dc900c622b844d05e20044004822d00ea0ae434c869d097e00c40b68041094236ac6df8da1051e0d846e7428f8002089c110823511222234921921f053e0a741dd82fd007a03542f28273017e1322020c45308ae0a546e28e591da21a642298223089a1a4c11285a906ee01047ba40cd845a024422b844d05e201d4179869908a6089c111869d0d26089435787af019a02a40048011052a12fc2d4837700620a3c7688f751b8a3964020c3610b1a298c020843a851f114c2268377044608942508dab1b9e3684191836119461b4421d416d9e2a12846d940cd88ae1134179822d05e20ae422982270442088c22282250002017c066828f1e3e38740b681391c960ddc186416d8d5e3c5411382250afe0a4c180889100ae312c0b68db2851f0ae422b844d05e208b417986af0002017c0668227044608941478e31065a04e42bf82930602224402b8c4b024e))) (q (ReplayFast.packedGroup 6 0x1a2c34e8693015a147c03a8065009200ec2038091005a394c6dd807b1d9102b605681f900620c3404a807700a21a64113869d044a032c00681cc815b025401c80770a1607e46fb80c100a2114c1138223089a115c1128ec901c203bc08b80ad051a015c066800b1e12394c2a48f4f06ee0b041b08ab8822f114c22b80ad052903be07081f90062089c112805d0619038634c869d015a12d2066c293044e08840df82a68197003445940c1818200c2056c03900ee142c37784610d7e25ba03dc09500ee1384018816908aa13d47a740498022076a01cc095015a00e4349869d00ee146c270803100f61634237801f0146237c6df804901dd01ee03d80390062007c6d040ad807200c400f8dce80f700e4349869d00ee146c04a801100f6017c051c193006100e634e8699044e1a4c03b851b0012089404a803b00ae018c03080510072146405186ed02da12d203bc095029e01da03cc445089a114c22b8cc90ed63ad203bc07700f21b6c01880ad018300b474e40ad8196030403b80790062089c11082170446115c2228225019a00040358d8b01c202b408d8139022e382c19381bb13ba291c5518b01159e05ac0b481eb09da13bc19a814882371a64349859e822f00c41108223044a04e470581bb148e2a8c0a3838f15c502b611182250afe02b409c8e0a81c31be4345869d0c1e135c07082790a95038614e8030819b00c403b8079038603340168f42819b00c4016876b1e9d032e03b80790d161a74038876505f6053c951854b1c4a0c6c18040c18182080401840c180f201dc03285c50182053c22b80650122089c11180b1089a0bcc03b86f909b601ec2e28445019608ec152832902de049c36087e2819709cc71886af03920ef2060c03105f6064a05dc6c7011d01e603b817305f602ec1138223011a02c4018801f005608947868dfb1b7e3bb432a8ecd058201e40a280c081770a3c0b980bb0062007c01680cb0caa36ea065c227044601dc0b982fb011a02c4018801f019636646d98dab09ce0b0412140cb8002089c112827b00ad01de018868b044e0884111869300ee032c0668117031e0cb4070861d007a046c058806300760a8c06a8193803e00946ce411b8062089c11080251bae06fc0158dea822f01dc08b8323019a032c03b8de31d2a018c03d803b03e1045e06680cb00ee00c407081931bc6018c01d801f1b4d03861138223097e37ba066c32d022e033406580e1044e08840df828e81c300c407084e702350386018811b0d161a4c30e803104420894070814f1c2217d45ba814514fd03860708030822f0cb408b806701760a3a08bc0770326045a196c07705ba0c8e0c980351e461db478842dd82e60a3c1138221089a11140df83e114f50a96035887a845b002c3d24173806200940168e2481973cec3b48f36818308b44e14079844e08841118b2f152601e44f2407780ee0256018802d1e4d01de06580c1012a053c03b8031005a3cfa03bc297019a02342738243054a131403b88ff02e620cc64642a5844e088429082a5065a036c2f282fd24ea1fd2152c2c10062385400f8d9d0caa0a760158e18848700c4110822514b205145974077844e088c5118c2500ee2bfa0b9c297019a089c11081730d162a02116c223044a28fc03c8a58812b00c401289330182032c113822100d6025401882a1114648ec0fc801f051e36ec32a8ec9058208d41c78946818300c40608201805a37da0fcc02d00610306345829701821a4c450803b03e700c4016864f1b7505460058138829f0094018413b911223d208dc0251c51045e01880251c3903860128e3e81970eec05cca7b051d02d645589410c360a7a045c2c1053901ee113822303e500ee004811b0b8900c614980311d0d00e60028003080d00c61498453044e088c22680310076377c05c803900c62edc054840706ee014403d8e72807300c4149803b1bbe02e41ae82270446089404580651cf2023405884e1016a04e42bf876b1cf6127c73986451cd226c491b82650bca015401e815106a200e205ac2930076377c01880b90116017c7078453089a0ddc11480b48173114c226882c81170a4c11382230116101c38f8e7280770a4c01d8e7901721ffc707807500620d741108223089a1a7434984570ed21dac7458e7b05f6191424f83231ce20bc47348e730a36399c16084e7022a032a01dc2930ffe383c018835d01c239a43b4876b1d1639ec17d860f1ce200ec01e411587762982070c645017300c4229844d06ee08a41498e75045a008c3bc40b58526007438b407b893e0e9201dc3bb0dbd00e60a78e6c806b0884111880080630a4c34c822104461a4c22b8445006a39cc09d807b1c1e00ec0188ddf09e23a0401c82290d6e02d412682dd06f616a408a807901c22a8c34b80b9064e2b3a08ac2930d321a4c72185a90f0502d614986990d26005c0068e430b523694070878280730a4c734803900f6045a01cc2930062377c01d813b006a1a6411186931c8616a41b087050f0500c601a803b00621384149813b1ce6089c11185e900ca02c472180910b8a0ae47348da506c24cd401c8890806313841498e73044e088c73c84e709ca377c74080b1035a0b84018403b852601ec707813b006a1a64110869d0d2600ec0fc8e430b521e0c08a85190a3606b47348361016a2d320fcc07b0526) (q (ReplayFast.packedGroup 6 0x1de602181490e8709f4123470b88c61c2c85d473b87b61032022c32100d20acc02280d88e43017c07d86308e3f0d1c2108259065100d614284af00691c760e892ee8e2f05e4139447d81ae11f406c4711a462236c042846f037228da250c83b01ed09ce000805681931184064854484d71e143e4835a825f117c097826b04e6128424e913884d73ebc898826b222909e6211804284cf099c1348fca825f04bc13c8fc0825f099c1348fe8816f0ffc0974037806e0cd405b80f68e0f0e3434947058d0e1a542df469f91be23e4676469d8df2135a071c01501c51a6627d80ac8b5b16b466c43ad88c6162c1aa83ad254d1a5e1ad87990f2e1b0c029469384c60d5a348c1c304411a2e30386870d060c6c2be86ef0cca1f121d6c6af0f1223341d646558f321e5420f87428c9f1ac4110464586de0f6222cc1d108b1186e27882cb17c211ba048c527012117a6035814e8b8f165c05645c580321ae42d6c37108a7114c1ab44f9815213e405545a7871e4d3a2adcfc90aa31dac7e643958cda034c1ca444d8f32113453545498b6a05fc0b144f582f20572277c5d30af113b6153854d07f2078a0c6c4cb02c606343cc44e387fe0f62269c78705ed132e1b880f0897f106421181ae8957017c63c44a58086052424fc27f0491124e23184d088ef11dc8ec876d23a511de3b4876b23a911b68e68769239511768d083818ed646a20ffc38111ad04a61b4803e819b017c101812900860334635412980be0c5c07e80d481eb03d409481fe82db0fd40b644578cbe158c056445580ca053a229c419049a092c1d480ee889b176c3ce4445831217741ce9320886b10fc225832686031b0c180443389e20b24388441787ba10361ac83ef06b5102e2bd85790bfe16cc056440789e21c1a1f7c3a702e21b74430803e87cb01c40a743e380b601542b684b4857706c415d81b487831a842dd8798876f179491b43a58bca32621c3c26904650dee24d84a11fad070e30881c30af90cb607f80a883bb077409c4323881a04e20e1c6a30c2201bc0e1431b8afa070e0e1857a862b06ac107881c861f0d6442a803e85a301b49a7819305a10aa621582a8861b055410a430190221bcc3a6429d8aa60a7217fc3d70fba10941ad42fb8f42066a177c5970af50bae20c80ee85cb118c23086610c2d0b8e45f883d04450b760028b3e85b31a9435486e50dc20d1c1db804283ff102c0ff42bf8022488a15dc41d04290aa63378210854f28c499b42a38c7e15a405640458ad6011214ec6511135088e2b0822285270a7414991a50596406214ed13b1ffe0b248924295a34646943ab91a685270b0c160902a852341443f2914884c7098c46588fd06b60a3e1fa841b00850a2e2c980ac84f715940564279a30a09b488e42739f62171c7d740dd85860372138c563015509163b59126848715440e5423da3a217c4883423b915621bc0cd422785824042112d0230ed64082111c34301ed061e1d88186844300642cd8030842f184c9a7813312e106ae40e85bb00f606ac2be4201858208d20fcc6630cd215f20f9c6fb0dee20620f8c17902bd07ae253848683cf118c19e40e38d62121c28780e2806315e401887e883b700c439d41cd806212aa0e4c0310629071601888b0838700c41e041bf80620b620c9c03107c905ce01884d282df00c42ad416d80620f8a0b5c031086505a60188476829f00c4175414b80620bba07cc03101f1052601882e2828f00c4148414580620b92093c03111b1046e0188a20822f00c415d4111806209c2077c0310d3d00fe018803e81c700c418740e180620bfa066c031057d030601881c4817300c415440ad806208f2021c0310085028e6418358812b1da48944091893611b491a84c8811b176c0c887af070e058a03dc39106b501e603580e2808b027408840358d660912018c031005a00d201cc6b9008900d60188025007200d422f81f31c4a003c99b4047801e1e9201ec529098900e616e8047006a127c229844d00f600e41bb803d0fa202e201ec047006a15ec03d82dd007a1f3403c86fb011a1a8c353801b12d60d443ca81bd03ce0a3a03dc047006a127c22f8453089a00e41bb86b910fe0a3a03cc68b0d3a183c37c86e90af6025403c84d709c6152a03cc03508f6140c34883bc808f01e416e82930d321a2c349807b0122186401e80470295024603d82dd006a1be422f8293012221fc0a540918526115c2298445089a10d401a86f913c600c434c86a10f5e12940158ef080f70b7404886f9006a278c34c84530f5e01ec149844d08ae111421a84a5051d024616e868b0d2618640488095806a117c2268693255a0e8435a8802812300f401882930d321a2c048802b008e3bb2048c68b0d3a150c01e83dd05261a6434582270442115c222809101b60ca4023c5bf071e00d434c8453008e20343e684930f5d024601885f1004a0a4c229844d08ae111471b8435051638942d68d4c80f71b1c14740778a4e2caa028c6c325c1012628186ef0e4100ee2f784c680730d5c1c7828e806b1a4c01c8221044600ec03781b1006a1a6411280510b3e04e4005804880a300e401d889d007201dc1108223007601bc0d884cb0062114c113844d01ae012400683770056009419d8e18809301dc01c84cb044e00ec037822101ae028a01dc03900ee025402880310d32) (ReplayFast.packedGroup 6 0x7e468e42ef8ff60cfc1774537868a0ca421f82f28817102c303857a8a6b106c3f183e089af107c40c41fd8dea135c29a853a81d70064362859b01821212024c6b50dde01240fe80eb0e49101629b853c81d7101407544ef8bb213ba46cc5ff05dd137637a84db09ba14d4283428b8afa15e4305828a919b003c66648c38b26141a458c019027d229e0dd823a8ebf003c3af45c78ba2171a088c1110819223e05683390815044697283cb07a603bc088480d815a1e9c28986b10979144e00a85970a2503a6225834b01d11e9e2cb8a1e8ee3489c84d4501895202b213dc5010b2e1dfc13d84868e87152c3bf46999156211c9134415860e10521f6c26907d9140628086988ccb197433284d684731434254800f04711ce625484868e57165c300857a8dab02b407085b90af90ede24185bb0afe0edc2be46bb91fe223a349c76d20c118d63b5876d238118963b6919c8b8713c42e144c389e2130c23545078c0e203227ec50709fa02b22e1ca190381076e0ed80d08b47416c3b5905e893f127c0214365a61e1d3a144c7ab05120d922c0d0dd0b0243521cdc46f26d2237c1ae839a8b23086c31a872a865f4be42d18486828f0ea4454834708421c7c146832f00d2051a226c3d300850eb635183d706b60d642128c82873b1fdc35d431d86260c7401f828f0f4d0d2600682d30e8509860aa80d482df0f2c0214143858630c411a405b889a02441a490110d263fe480083ad0ed640d402d801f1f2d016e0ff86930d42170c0a1827500b60984464839d06e233640b78738889b1a9435086a31a4e024422682631ff9031624185bb011a0312226c6a50d421a8c6938091005e3ffa1d6c0910d4a1a8c35090371a4e400a0a8c17902a109563b886d48123098c22682552022402480a876b201a1da480b80910b760ade0168ff281231ad480385790afa0eb4374857f0bca404c048900a84ab113412a802f0b2240bc13486c90d4600ac12b88c31fea0bf40788625203223340348351056d18961838769205a224c818459184d2225491d823306ba03c4139c02b1fe9042e1398c1d02160a32226c62506921abc4589028878301c418d425584aa18941a4837906ae1a8435783c10b2211342bc45918d5e16ec0158ff687831644453425586f209541ab90150782235e3b5900c878340240118f91005a3fcc364854914d60f0212ac37904aa00bc466d02f06b60f74465c769206109561348379005e095480c876186b60d5c1dd835d046624d444645c38d4a1d8202dc14304ea016a1a4c02f205503161c883c080b7000402d8055018a0d242e148c3804e00bc7f546db86b61e3c3eb43d98ffa10041ec461581860e841e787fc816f00041ef89710db6185405b81b490cb0dbc53b41338af60d6c1ac81b50266219245fc1c300a116463b5859090af00043528371027a0d6442b813691731a9499b48b387763362458c02f005a403c3498ff6914f40cc3579034913b123c26246778776103233ac009110d16462c88677005e19d233bc5910d2600b433b4693871a1a4a217c6a300da10bc3ce489b85822fd2449c6a110e703c41c88872911f238c67146c7802a143c24246938d421a4a2ebc5d70d8d22261d7828e8ba70ec401f45bf8ba616fa41ec44310791f3e03087ce910f11849b343f1814e02a415c83f091070f4c43b80428a230b24288487b8d463222439c811254e21be46187948ca713ac0dd865290cf1914021836b07060d5a431ca5709ba141c056453d8a7a02b229dc53b015921863b590fa907b0d3c318483b907a00ac41d483d907a40e40108f98907b009c012883c90b700ac013903c907b00747d2483b804a007c7cd45138a26121241ac76b22b120b68ac876b22bd19ae33586b723ad1f9e8e7876b23a1107620e80d48fcb218c40c4099869a026468a4305860a1f9482643058fce0c14185915c86470c8c09f480d8bfe02b2404c6650a891c761a28349086d114e229835885d7005c359837119b2048c1ab82eb04991bde1368232808b1bdc022424387e6090a32fc34b26c5157e1ea880882e7197c0b9416f883605ba0d6c6b9035901962308064819319b406440378abe00da382c0110e390c36211830c80931ad4024405188c20142334c565117115761e58a4c85d70ea417544578c72115a151c5d905450f0e31d83c2843b1bdc10e41c78f32199c3ca41ad8a2a0bb40d692c90036071c2ae87268a3b010c0a4827f00710d0622f834088731e6c3ca84390e0a19a42ea80ac893b15ac28e8519012e4be2171c49d09360b8a227c4f1089d200633286670e951ffe40887088fd319942a147e5a0ce0c1c82b451b81ae150428d47e388960ca2121c2130c6a090a3e8c0e10af9146e29c80ac896f1f6c33087d48857106c01f425f8d1a1a5428d423788be15a425b40a587fa02e411b80050886107c21582f1014a06ba097c6a904be26b44dd89b31342266c399812e8d8f18e432e80ac871f23fc41988f524760b0c5fa433b872201ec2dd80530f91098e19d838f0d8e098a3e4c3570afa15e434b879b0d7e06f23e2c6570327064c18c479d80da0f6c58e830f05690c8e19185788f07002c666477f8df2183c26b423b82820f1411d409d8606313425780cb0f6a0a1404e805d063f0ec418f477d8e1627c481c8029216d15de070857680cb01949af477b9072))))) (q (q (q (ReplayFast.packedGroup 6 0x244298490388e217040178380911b47a432790a088e30244238826d07be20bc013802b111a0244238826d07be1dac03d9040911b01ec81f483184d208cc6b882568d9b1bcc40886cd01850f1e37983df078e25c2417ccd30c2625c49a783df042e1b6c1d383770ff20f623fec5270edd162e290876e88e300bc2384239801e1ad411c872b0062164c36a4471804e11c4048818f00560cfc81d408d8b76120c046858a8f97024419f40c390221bcc06186d98faa18ec40146658ed647ea06ec52109ca03720a9c6f302a511c60178470822b03c408a807a88e3009c835876b20e502de0459026812302dc2f4809081cf183c30a4091805e024433240b788e2024436c80e7016e43ba238c0910db211c438b90ee81231f2c05b87cb0bd2024436c88308fa7183c3e6c5bb0af91f2e017871701221f32050d33701420a9a36cc7170db11c56235846f092a15fc2f146d9805e1c5436c40b788c202dc99b47c385a2431a38bc06f08c202dc00347158ade039a022c53f008a0a92073c02f08e20244073912d0122011c36440e781ce024423089f10d9300847d840e7812244dc07380910d92118489e802b0cce42c2364c0910d9200ac85846c981221b240358461000e3ffc03d80f107760d7490688ab004221743e1858324a91b2620b912481cf024489b80910df21b2423080e70ed61c52333c89325591996013904688e302442388027209111c6048802708e1060e2598183011118ae1eb835a8ab3183c94a44d58e2e119a19ec66709a902460178417012107f60108f9c821700444434091921e0cf4048810b052624143b591a903fa1564023883a8ab3471441787ca83fb23cc230806b004207f42ac86651fb91566035882f205a1ff48fa41fda05247bc2ac87d281232414085809108c2240a048c1fd120a0cf40858701077a024435a876b23e646a48e582c10c560084448888d1fbe312c90f822d24c211fc8fd846f09c20a92482c90502150cf619e890f88c2042c48189058ed61712481c9f111fb1dac41dc0211fbd0cf623081fd02161dac19e902f23ee0b2c20b91a90e720e44394c02b21b91716013907283fb07f439484170d7e1b0c8d3902d23e20b04134802b106e171486d47fd88c2011c23391c90ab242823e5c06b0f96407a3e9cfd908ce42723e5c461239246548e282a5058218ac270802111223f3c4238467244e425a3c5c02b219d1dfe3b5902e873b00ac1ce474380423f3a394c41703fa042c35f876b005646a4817839d90320b041ae882f01e2435a0fec1fd073a11844f886c30e3300847ee439d873a07f608586bf0df207f420b86a108c227c41c0802b00423e9c7ec866500f620bc025850b0f961ca2332cfdb11d23f620fec021004e19d47ce410b821607f438c90270cca1afc8f2841723420b04013862b20d62234152921f24c247a2332c10b0e32409c23084e10e864794332841723420b043158891108e489c84d846719ed1d0e35f81fc8e33042c2308cf713e21902332c06b0c83009c835461b8f161f4a1f2c37f0e85042e08581fc873b1b0c1ce410b8d7e042a18fc60f0afa15ec2e886f906360004281866504f5042e127860f0df20c6c2f4857d0af6174400086a10ec61e443c5831504f60d5c17c87d3063e19040e287fd0b5213f443b877f0aca042c41d41fd8df21184356890508c2009c83588fd03fa0f9436489050e321ac48e191eb120620643bb87750c35241637c890507c9241e30d877526d10f960fe83e523ca240c2308027105e41ac16088fd920e409a40cc2c1103208d21f2c3e508aa17a447e802720b123f6013906d1fd60b0441741fd83fa23f2483c9f119ed07f637c81fd120b079c60f83d10afe0f9422a85e90526009c7f5905920c641bc278839a83fb07f447ec8fd23d1240e20b91a091fb009c83588f38a7e07b20fec5e903fa0e76013907083fb183c1de83d10dd2174447983a10ec60e741ec84fd03f923ce23d859703f923c6013906c91d710041bb48618582139c1cd46f789c226c234fc69f059909b6131886084ab09b4448893904aa1bda470c60118fd218647088eb10c243da475c8e1067e429c01690f29017202c1bb46c58032166c94a84830af20c8c2db86c48cfb198433e45758aea15e2474c2c3105d028e1ee80a2890f143c24341c781e201ec1c882f9038d239e8888769221d20be134882f24c12386470876b005e443a470c8e1106121be078839110de2082470c33f11bb00ac01790aa867f16ec19f4831805e442a40ec6db0af9206693592608ff7117c35a928a8fc7018c47447cd804e410a3a3c2c309ca1d1a3e3c9550541064e3e381928e8f0e3c66e839a8e730d5c1ad811586ba04522e2c3bb00f507ce2e28cd8838f278c35f8739038e07ca39cc7ab06ed16b600b85ac80a715f42bc835b0f92198402988111a390cfe2be857906760e4440e92a7067d09d633181f084bb09d43a3842b04b9194613186508d8b18f430e441f88c6107c3564651a21200bc87a45c180d21f1220fc2f906b607ce3ca841f0f9a07cc46e4501877e3472256c4ad0a0116c639c85c68aeb1b0c408858b0bb619f20a6c14d00ad10f62ba843c853b170414e448d8cc21e6a122c2452251082e10580d6853b1944246829d106216c229ec4eb059208c44488837108e490c0428195098d14ee3b691b0867f) (q (ReplayFast.packedGroup 6 0x476a12bc26d021a024441791da84630c1c3b0837904ae225444b923b243e1f1c119410d805604320c1c06706820c0a086c02f08e2170408641679fea27c47d3410d821a0e042d0845f011611c410c807b0722199c1dd816704d21d8441b8307058240b20b3c08b20520e748f8411f80ce1d7a086c4a3030608c408f81670b06022c2388091021a3fd486b826900423e9c14e897106ba172214ec583022609b42f8891a821b047c0b385830226022c23880b301220fac1c880f1054e09b41ae9237004213842768269070e1d840868891060e490c485876f053a15ca276d02909f23f6208fc583011611c404891dd21a609a41f580f104da0d740108a03021a3f5408f9024846302448cf82310b06022c23890c723464064078826900420d742e48fc6854f17942f8826d07be1532118c5830226022c238809100ea139c237923711c617c490c826d12e208c41ae83872195047e24a811e8307128c15384ed070200840b3856f011611c4298897107d60d747fa8fa721ae16040c182690ded14c60b388770c8a282c021856f011611c4048826d0be214c47fa8fa721ae1c8400880fb13e209a41a38059133222ec45686188a63059c43b86451416010c1c880f106ba14c413483870ec21dac44882fd1fbe40bc921858b24a514c67ec9029001604040bc8b7900be4dac04480550cd2233a276d093004211c483d83eb02ce3fc47d1907b00be03ec004839109c60ae439c416789ce037447f8c4b02cd0a9e0458091233e477486982a704d20e441838760854f434c8ef86c310e503367f2876b1fc5022e04582d1011620bc0664131a66e04c415342dd854e190c27642aba55a436a066c0cd0556022c238806706810aae06682dd055512ce0158fa88607086411842dd81162f74238808b00ce1d7c358845f12e21344118835d00420b740158f8e85bb20640158faa855711c40458067019a1d7c15580211f910aae01080cd08e2022c033875f0aa109ce2af814b0956010a132c02f19ed071e81390d5038e47a211cc02f0e85033601780cd01164d3c010802b07223e9a0c1c00b00ce074434441678ae211ba08fc0890fb2059c132811f13fa08ca0a1c2c107be139c25940cd805e050c0458471019a244c11c8273001625c40338c6703a2060c07d86050c1a157c97780a9015a02e4155423980ce0f7c11c91c32342139c298423992e2244c1ae8033122a139c29b82c111fe15c49b440cd8286022c23882dd047211c404580cd0056435211cc471011603343c58471011603344b8835d0606160c0158ff503ee08e413285c984660434448849510ba172404445378056431a181c47101162444066d34f12e20e9c0338203071208c406681f701f608e438f80d485bb01d411882dd060600ac868430380ea08c41ef806709ce0c0c298c2c1096723fc06e85e5108e32dc0da43038056432216ec2dd00ea08c43c542dd80ea08c44b8835d09ce24442c1936900560b043e14143811602440178142855715a43ec423981f600249a78971074e0f7c03387d909be12cc25882030a9a0b74155934284630f7c4b88067040623bc1ff93428287050c9a741c7a69e25c41d383890199050e1c88904816f27c4813408b88e2170401780b70d6208c424982210122071c13684710286079c38c8307004208647d18f930116228c91d8a5f1fbd050e358849308be31344f8857f0a62050c446902d0c5247ea0a1c30309c2117c4f88307005614dc338902f1fea0d8411c8143205519c61608699011514de3588221067e41ea298c02b04a70cfc8634231805e02441368471038e02dc67b86b108be0c0c4f891a109c2409c16089f1204e13448f49261005622ac86a884712261dc206ec8ab1122226a05bc02f016e024406e833f19dd079e0108fc681bb02dc0e38cf6816f02dc49081c708e2470c06e85c123290376238846313e2407c019846308e203748e480ed238e13ac1c784c70bca185206ec2c10056498447e88a3212e48ec99a91ca816f11c42e0809104da24840e384710056037435e80b708c6079c4f882930a6e08c435d8861205502de01591a121aa244c84d80b700be03ec0048530846348644198748816f409c05b84e70582094c9138671046103760488471124200ac06e86f108c627c4430833f1fe91bc623189f104da14de80c89230de246a206ec471012209b40e3824f234247a486a83071226426c05b805f01f6002427182b90e720e241c1814b0a6e479c06e925289c7029c2718436816f409c05b84e705821a62430c86119b623fa491d0c71226424a490c091038e476c015891f867e434a48dd23709c213e248bc317008514c640886bd01e201ec1c883d7079e1e5421b87ab007e0c020e3c4710a62071a48ac02b11fb3f3c48990ce8a6300bc29888fd1227002c0bc84bb10ce0a1c0808054838f00bc0e38531805616820e3c531038d240e1618114838f071c251477f80423f52298c9030a6200bc3bf88fc921f00ac86c477f812209b448785f111fe11c43bf8911805641ea487c02f0122241601590d28a630244136890308e214c401788fd0be223fc482877f8b0648dc270877f09f3017c00480fb13e2148c27c80a90c8626d2482c5f111fe3fc402f800901f627c4232856f00f60eec1e782cf08fe0fc453c89b491ff1fd447a88ff247620cc44d4531805e) (ReplayFast.packedGroup 6 0x206436f83c5027300ac86f411783ea02c60178770809f03ac3e582210d62166c2bc857b0cba00640d180b109de045c02784bd0d1e15b430e88a10fdd013e3e5859b0af615e407581a3009e02c632e859b0032121436385130bae10c430e404f834612bc3e582210d6a07d4075859b0af21ac4350857b0cba1d2400c8495038e045c256863d06fa04e41ae836f009e02c415c82f3068a1d3c0ee8027005e41bc83688e920e107761198269045e00bc44582950da5068e07587cb03ea0774362859b0af206ac2d981a283bb03ac3e5859b0af215ec32e81f50032117c0ee8603095a1214244856b09aa1e8a119d05d0052468a0eec59b0af215ec32e861d0d1e10ba075c7cb03ba23643a480ea83bb1f2c34888d90b3615ec00c81dd1192141c119832281d71414075875c8347166c00c8367068201cc0d1857a885f166c2bc92950b6616dc056860300e60d02191c69111b2166c00c848308164a5419186950682221c0ee84e3177108ce25484fb090907d600c845f01261f2c2cd857b0af21974110842f0d621ad42f284af0c76187431e88b106ba07d4017880911e209a440c82331122490c26384eb1063009c8374819a0621da48174809862a216a3d1c02f00561e8a38dc02b0e35200e3b6876b005643b23ebc76d10d107f601381fc8f9700bc3e3c4cd0e0f1db438347c38eda1dac01791fc8e5f18d439747518ea21bfa0fec02f03f9028e37d80a284ef119413b433f903e0cfa0dec1bd06ad1a2602f86888f830244136450b8a16095a2d0c0090b41023e231808e82871a3c0a14431802210c23d4c263223502d616480b4895f1ea413184af208d13760e0928f086511ee23186f50d861ab423d840b0d2a13ec26e447b8b2611ec26e47a984c600a40139116887b1fec21e47a1a0ea1da483941bd8af206f4153479d8f820f223afc75f06ad1e4e18a90de8ee346ac3b7c76923511d860838704880301844b881d508024d0c0d3890c8ebf0d6c1ae83bb0b990cf6214870884f7165c30786e9067a09ea14cc407053210ca3a4c6a3044107d623181f48e8714a4595451189e20c2c28841d983b2010a319c6330d751b862fa86e0835f080c0d7473f89c2316a07ec0fd086d1c762d7912488e721042398cec8e33149c4ad47078ed647f233dc67b098d1bde31c86168de303ec00484de8dc703ec00480548dc30b0445346c18d6e051439246bd900a15ea33fc67f0b5e1a5c131911701221a66015825721611a5e2d786048d03098c889467f8b5e151e2a391368ce317d43fa87a124cd197e2ed8792894f118c94941eb8a1e07aa071c5b7094e038a31dc071068102863608706813f118c949809f01410ab623182ac813f118c308809f146102862318611011615ea04fc0a103ae289c04f85b5080918661ea9300894f129c2e3428b8b6e0a2a2d7c5af0c32098c12b85ec8c5316dc05645af8b5e098c017911a8b5f098c01785ae895f00a40179044865f1afc358800f095e1b843d4832e8bdb00bc2f646198982098c27e45018a020d6a306c5930fa10b861708a068a17118418a848301e201ac93242e18a16012c17083c30e4d16562ca840a812b025489545c98eda450227ec5c909fa00bc89a44fd8b9213f40488605a2821da489f44fd805e172226dc6ef00d6101427e84da8b9344642e4860d0bd2181219dc5bb067615f2306c5af223518168908769223d172688b80292089074e00581d3027d16c688f86b7231514463ab85108b43017c31c863d0d1109de66282768b230ee42bd458b8bea0f14421458185920b2c889447d820611f22b9c0130e7d15c613e9270870f1fd42739246811f023c35383868aa31844037831a8a7b46c43b491ae8a630dfc056450386b61b8c0d9450186ae0be427cc37708820f82276c57d0a0215e2271c449255d10f640187d687e71ae411043c185b607821ced19b0ed24672043c3db00da28e4043855d11d90e1e3098cd307be4d3c3c787dc811f20bc669808f06f50e06669837b8c260f7c1ec86da86f3003c2d8433f87e6164213dc59304f503a61a780e88093140c024431f8796220a181c34710790bbe225871c82871a0c0a142dd8d6a0c7a12cc3d905dd051e12c814685571bbc43142a78d2e15f214ec6370879095e0d5833e8463118c00341ef8dfa0f020e3c565101106961a388888193159c064418d8c7a069201fc229007d060e1c8818c82cf4bec3ce84211639050e31d81c50af504c6015802f2161043614e8042807f00ac01f408b82620b7201fc02f04ae08c401f8091105e09b423885c108c6022c08690d7218e09a40a1802102cd050e23188610a7a433c86c86b50555043641787ca807f08c412b82a7021a11c404890d523d200fc13680670306071c0a191c2807f043404591e504d211c4048824f007e094c8138219057e470c18181ef09720dec4ca430382f212ec433829d862e0c0201fc18f23ca09a412780211fae094c813805f0432002407d84e3057220dc1dd835906b60e9c1c4865f029600fc3ec867f0d02494a129c2c1022908c6048823104da20bc048823104da043404582a7060e25c49a7835d06f220c48f24231853a09a4118830308e202440c785c104a50c0e14e826904620a9e08684710b82468214ec08b01220a740c7833f21ad0a76045810d23c9095e0488257031e024448f810d0122))) (q (ReplayFast.packedGroup 6 0x4742f480632075047603190d281030e242c6805b0066121c0dd84e709d22344013846f10a600ac1ae85e511be238c1ab857d0702211442f878906fe489c040811d160a0af42ab88bc890f003401c802b00c63fd21d6c02f00b60eb4242c76921490eb6027802f07120eb4013800d090a1e943d044858ed2478a1d6c58d001a0eb446885f50056018c86f43ad8072232a1c4c00d0056018c86743798d6e114c1b48373808605142b8412785b61adc1d68cc3001a20e404685750b6e185402181890c0209f409342db88c64ab20decfdb108a194a027c04f005e00840de42c7867641ea0dec463037a060c231866719dd06f6015833b1f4d060e35984d0821300bc0f3404f805e20ec3b4804e80cb0cec2dd86c30305018e12b84a7062900e60098cd1002600e435c845306d20db40188463058e27c41a4820f00ca018a04ec3d7103901961c481650b720de2031c039058e1ae4009845306da0da41a48031013a06f201cc0650026016c163803906e60b6c031836d0f8a10dc20a84ed021202bc2d985b70a6100e612b8039005e14da11fc3890c5500e60098887007108b620d834880730b1c01c805b1072095c0c4822d1072004c6618a0b0ef20d24021843d047e041c24284ef00b912160098779069208fc1f1422d88c608b4163443d80261acc22983690949105653c86bc853b0a7432f85a885d300ac1744381909a15f20d1c3d5140903f602f8013029203f402140e384ae0ba201cc0130d7200c43d384530b260db41b480e300720d241eb835b084a038417f86a7087903863d3860901c212b4243403981c6282c071801303460e0435c845306da0da401885930f4e016c0218149007203a428780e10ec62032071c0130d72114c1b4836d0062038c1638349037b0e2c0de85b706f30de428785c68693010c0a4857086471b0c1c588170e110ba686f876921b90b1e23182c681c706b400986b908a60da41b68031052e14744f180e30dfd0b768f1876923c1038e071838b102e1f22163ccb503f90afe006828509a6032a14dc2c909d6105213dc00d0f4909d6006828501961ed43c3847508f20ec422341a189c2489a0b7c2dd04f60f420a7c325122d0336000814e80b733641b883570832033402d8a3906920c8c0b7405b819a0ba402d8463034208b64f8802f03e3009c3d041a1819a0ba42d686b700b6118c01788190ee2009c3d0822d08ce1e0c42b88e702f204e43b491e10b1647da066ccd906e20d5c00b81a114720dcc06641a199b20dc41ab84190b5a1acc02d824f03420afc16341a180b60ba42d68cd906e20d5c20c824f002e1acc12081f107c2118c07881a1053507c622583f70bf501ce27380728353118c23387cd0b7609d40d481f088eb09243c3847900a909d63e684830b7609d468e441188c64aaa1e0c76923610e96272902a8747139c1db437d8a5214b48e441e1805e1902066c3cb03c20eac1c880cc86e715cc16d806308221a8c359824707460acc1ab83a90ef222a2066c0cd03c10c8e00b844903020f041b942ed8d0a197433e42e980b6132c401805b09961c6a163c13707c10afe00b844b08920dd417485fa847b00bc3bf41378d4a005c9854099802e0dd497e4073878a17d44b4405b80b601cc30783a50dd101ce02d841700b600bc04c8137045a33dc0108072826f02640138cd907ae191401081368133005c02d87a5002e16b435b8371057e009c017809919b20eec839876b1fda41dc278823c857f016c010855b045a089601385a2826f0dc400b813705da3e7a09bc371002e1dac1768fa0819b1edc14d409980b616b435280170032009c003806b08e9016e191802f0b5a1adc00b805b06e219141d680210ef616b401386a5057e3e7202dc05b044a00bc2d686b7002e0dc43228cd9042e0eb41ab81e1077609040218021013205e413e82470572241429b829f1156312c921837c81333f547c98fdb1f8e0b1c64f884280b700bc2d686b7002e006402d83710c8a33641eb802100e63f5c3bc837326260a043a081370c8602642cf85d900b901ce1b88cd907ae191400b876b05da3f7a02dc225005e16b435b86a5002e0dc43228cd906ae25c40f083bb07ae09040218021019a016c015800700e612140bc827d009a091c24a82b908d6237c90f88f9053e131c86485f1215112162c78fe71f923e5411ec2c90c9a1c4445140cd802e0dc44b880210c8a07840668179005614ac8704225805e006411282570f15089600b801906e2191466c83d7044a008411e876b05da3f4211ec371002e0bb47e94225803216b43f38cd907760dc44b8802f045208948e1876b047a466c421866a865b312c921832c885f18a43e843a591c216b41b886b710f61e3c1ab437d80b63382117c815045d0cb627383a50fe90c8e1ee8cd885db21dc3bc405b89ca139c02d426982920922119c6c30ffd08be36c87dc83eb0c9410680d4827f20443798c830d9a093200cc019027e088435c855903e907762d981dc83eb00fc2d7869883bb038429c81ec827f006401f813f03e6151a0d1c6b90a2a0bb4964413f803200fc0f985ae822f017c287832c81d7051424f40198f960fcc00c404f80423f8200cc45f009e0afc02787cb01d6006408b86c508be4cda08bc69700321f2c2cd80eb0af6013c3c185790cba187431e813f06ba095c1368117005e) (q (ReplayFast.packedGroup 6 0x105c0008003001a049c010400382120006119830703120084230804f0df204d40de805b00020b3c141800d0006093c3d2832b005e009c09f818308fe31dc83642338312000c0178664837b0a0c0c48027004200bc3b5804720e506260108283001a00040c44183805e20c2093c02f024d04fe01787a520c5000e02780030042118433388f30f450086027802107ba01ec2e087a28043008400081bc8237004c13440b7850a1acc37882748043046c18c805b009e02dc010813f0006000419780cb05721ed41b686b301020a14006811b030601ec11f83bb06920a7c23c88ab00b2211c24a802f04660c1c3b591cb205e170c8fb4233a05a4434850865323e9060e3598081050a003402d87a30cf209d209fc7b506da1acc04083eb14160d2413a40218042046a001c6b30306000c14d823300de04fc065411b809e282c08d80b701961acc040805b00020cbc15c82850d7e05243728495047a01ec1dd829f1156312c01791eb21361a6c8e1423d8d66016c13a413f8d6604fc215830084671afc35981830de6204400280030536320c0378cc307ae0d4402192a70f2a09fc2ea86e5264a1d2a0f0c745235902de00080b7037b00bc22e40b7816e0c6405b805b037a00bc2d241bd84ca06f414180b703c21ae4017802b0cca0c1c251823300f60eec150876b11561e7c8fb42338b061dac856871321d50786006804f07d622e43d140b780020ac414181bd04ca1a94000802f03c20a2c05b4021804209e20dec04f1986030c1eb823306ae0e1402181bd04fa00341238345060106f602782650d4a199c11e804f04ca1a943338001037908be1eb822e84cb0994141800d08a508f6010823c8537000c2294265809e0db41b4828305b60992117c6f3045d099614d8265055e0a0c1b4836d009e0b14021857105721d143b5901b237a46ec8db91a906e713ac239429b84ca0abc14d83198ed600bc8f0429b8ed600bc81791fb23e60a6c8fb423386d208ca157c28306d20db402782af05b70d24162c3d70716204c38486a719050abe00082af005e4682157c26500020abc158c02f23b50abe000802f204e0a2e8f491e705364792141c021023609e6017858e84cb0da41b6804f0467030c1a88232847b00ac28441718aba20fc0b882d3089907f61ed92fb10aa09e2036c3db00da06d209cc02f02710726017802720e906f601084b28313118494981e082671eec326411b80020992051c625232d021e017878a809f1f0c027408186d2201a037c6b306d20a0c125404f8002013c01791ec809f00043b4802f23d500e629d91ac8003016c01c80010102019402783db010e215497b81f900860b4c157811b03560852032c3df19f2184c6698133104e0622027c0010072016c01781bd009e1544308806f0dde15ec34580a3039233ba027c02f009e000403286b70102003422983690346073635b8372809f00040d5805b007200bc0de846d05ba013c2bd85e5039a1ca42c68484809f016c01c802f037a013c23682dd000215fc0e685e5039302040d18839008609f4222800d03921acc13a41cda46e23441d241c98afa17441f141bd8d72006c000805b006200bc0d5844519de020435c801b08a60da40d180430062165c43c84a9051612b20c4c0670a05028e308857b0aa21bd4037809f07020ee41bf854b09b102061b68a768003118c00086b90036114c1b683690102028c000801b0d7202040b7802f031200ac12b90aa8313000404080bd0072000400d86b9010205bc017805b039207340c490931fe2427484c909f053642820c4c02f0002006c01c86b9010205bc229835d006215fc02d81bd00361ae4229836906da00c42cb8a0b04ae010c0c48879095a18243b141cd80021ae416d8080839300e4000801b0d7202040b7802f08a60d74018857f00b600d40de802b04ae41ea0dec1c924aa008411e8859037a3f1a040c02f0002006c35c81cd0102051a0e6c02f0002006c35c845306ba00c42bf803900b6073488791a923fa428c81783c524d2009c2fa90730f4a47820e6c02f00021ae40c98051067600ac3b490de832700bc0a3c25705d10206040803081470f7432b8193058a051c3c680a2817b006c35c845306d200c42c9859714160514964850d085d020603881ef09e602f446140018102118c02d837919861bec3e283dd0cae170418c800106d20b140a380a3084a010c16982b1068e073403184df03f90de6017808108c6013c00680930b8a118c0068093004e1da483a422b8bea0e1a032c06519dd07260108f92828f240428b822b0392051a162c46310e1050e3b4910281030204027800d005e018c29b4127804e1e9482c411d8ed24072040c04f001a118c02d8081005e047432887a511ce183c1e8838107720efc1bf869d0a96060c093411da20a443c02d907d0b1a00e47fd856f09ce234423788530bca192c46f857d0af60e0490f83b90ba2188c0a1837f11ce1ec436d85f90776247448c829f0c9a49f4150890912da0ae416283070a66032c3f98553096a342a040c04f001a00e402d802f0102472c851902f023a47f41bc91e10bd217121bcc00d00b6428c01c902f023a47f4661802b21ba08fc15e837923ed0af635d88490ca504761e2867123c21e942e2408180b600bc02783ad19861054040800d00b600ac031907a810302040158027001a) (ReplayFast.packedGroup 6 0x140048357064e02e41578303119e0a1c1c68b790cd20222193c4510896110c00286e3071a10ac5f88720830b069412884510896110c052846304c6117c002846122b245c43d481850dc61f64193849506ae0d741c682b9029621441cac4e522f90e3607d8009009e049421b418588c6098c230917108be4564228844301de233c143825b0a42061439f432788c6098c230917122ca117c8ac84430dc61f6424a8261068a0c5c12d917f09c2149c62d426181f60014130872084a30a3c1ab825107560ea4371425188320024128804307ee013a147c0fb000a0fd4187828f083a010a187c3b1075e1b8a11ac3ff009d074e2318263005245920d2c1d30349075600281d483a7098c0e941d78b5e445a0eac421084603520e9c07b005a1c2a079c02922a90296231826301e602940be41a588c6067e131817c82cf118c230833105222672052c0a504c603cc09dc0290711040e1c28042807707c4183803a81e702940f883070d56059c01dc4630e5d00e618381f1057200e4081846301e614a48d58235082600ea079c1f1060e03cc01c4103860e118c349905a8073118c230803881e70ae409d84c4814b0294355816704c6117c0028461001203ec603925301aa1484336820901e6114408183bb033e1a2425584e10ac60ae41a5814b0a8601643788519092a0a8c0e9835d00d20694922914510a21a020d2d11910a2455a081c0f308a2112c052800501f60354104925306b24c6c0814185a2b2459424d917a8307456462d91708207114422f800508c200240da8689095618e42b1814b0a3103ce052800501f60354104800901e60d6442a804303aa0ff402740f3814a001407d80d50412494c3368c070d56059c23186a900120f340cf80430d12013c179816b030a02241c287ad0b7e1e62052c6ab02ce118c131800508c21aa40048619061e11442248855064e0ca41ef818301e6069417981030d1206c40b58203072a06143a586e3014a4b8a081c61904c61aac0b38451064e0ca40c18855000a075c08141a58c32098c355816708a20c9c194818301f62154002800901564bbc3238103833e040c0c286e3034a21d2187c6190d56059c1318009071a0c9c02183cd03aa0c3c027438d8d56059c13180050d5200241a38107068a015402c80ab0e0a4bbc22385df0ad2191c0568207071a0cac400880e871b15a4056820701360304407425d804a00ac1c441ff83fe0e342aa825d06b50e1e3d0838720d50e261c4845a84d309a4131838884d30e1c134439d8ee64da21c4c38720aa1da48294387860e098c827802d20721f4c12b4381859211ca1bfc757059213c436b416f8c1e0f443748763038a0ee420183a107c90336066816e860f000423842a78d6e16b2145c307228d08ee36a85b5064105f611d916482c70ec41da824a802f005c65d4127819a049a0aec441070605f40b187bf02b9044618d850705161eb41c282a680bb044427788c900b905862da838302c10de61c1854886e720fc07c86dc867b462c165901481230004048432f805a0b7482741c58b2207120afc5b502bd07162bd857d077e0712190c60d0af100ee01d803d23410c663b5917683430b0411a8a03112215fc42381a109150c1e0009125007e46aa005c0290046414c7e1800b01250ba63b587a885bb00a401290b685b7102c2ca8599015a0b16283876285631aa4220842106790abe225834b086d0aae22883470de10a7e1658372852f119c7e2423b8ed645b2058c23b016108e611c80b1816200bc01f84cd00a21ef4118428b8b66223a141c03f05b902c601f802f05b901a6034803f03e202c213cc03f073908ee017823a828f01a4260803f005e051c3e340a3807e028a127c03f0c6904c600084fe80d307c40988001095e093c1908069254600bc2e4424f800200bc89241318002093c27e84c1000200bc0988257226d06f607d800900be17d41e281bc83e300bc0f8827584ea00fc3e342758002151a0f8c02f03e209d2118c3150f4507c601f81f1007e0ba4285803f052e00041184275805e0004302809104ae04c211ec18103a200440e780a9020e09020c0c23d06d6060422c410d8c8a21dc505810c846708cc8f34269805e1e8211ec86503a2157c021814b0ec1021e043802f004e0004257803f0f4108ee01f8706847300fc3eb41bd87e206e40cd823b10da0ae447d867a810f021c0de823d0471099617c835b02ca2b5410683e084830bcc20792c481e703cc2d081830c2d08f601f8476847306f40438001225e1dac0009132837b06f402380010122006414b8a71046303c403d8231047908ce3b691f8837b086400c8297000208cc0de803f047203c403d823d87ea13e211cc03f003200bc01588dd0272434c7fa86e120f508ce00c8001023e29c4118c0f100f6080c1fa880a832701ac26d85ff0555040e05681030a3504c60008130810f064c118823304720cec0434239800201ac231846701220a5c45f85010722021a119c193047208c60358233001e08c2119c06b08f60cec53841938326082e01f81bd800219fa08cc765023217fc2024189829215c4194418380c203ec2a0820a827f489c43e9254824f1ae40b7410988c632d2027c05f0b950006027800100060a0a02dc6b7010208fc66181cc80430da4120835680071adc0408cc314160732000c04f0042)))) (q (q (ReplayFast.packedGroup 6 0x462c272800d001601bc3ef80b7047e316c0218495009903be8b680231f86006c35c8045001645440f9908f01de46040938453011e00c4044835d21f615fc001918b04b2027480a80e1859213ac09f409d80361ae4018859319860204070809d069103be0118fc301de43ec08f813a81df1ae40118fc301020114005915101de02242f8802d2186016c03d823f23160eec1e7834910864052077c01b00ef00a43d28388808b464c0228389019246048b680ef0d7201fc0059151008e02248b688cd21f601dc1e285f511f621b4110908f24ce06f480a40ef808a0e248af80ef01121e94079916c81df45b407780f3801a01fa077c4c1019246048b680450712464c077908f00463f0c01681a9218503be005915122da008c7e18ccd21f60f140de86712029002e00580c1a186024e016916c801745b4005918100520e243b685c12325002e049915f0016022406083a3202903068b680290181024e04980d581a23f0a049c00f08be024a068c02322d9024e049805d87120116014916c801745b4005911f107210340b880f90275002e8b6805d008a430c012800b01830e24027807e80bb03448c040458016011419d400b8dfa154487d80c1202a0cf4005805d211d011620683cb07a61bf4038831b0aa211843f18337043a01142838043041e23240b040d38eda4602068c41701931db48c940c185c2405403886fd0016154418d840d22da423c87d860700ba0ae40148023005a20fc1c48fc3218603e41bc819280ff008c7e1400ba2da1184005405d8cee01c437e916d03760c6c2f2926710d600a4011923107123f0c913807f09c2037c02e8118808f45b401480230712011c7e140b38c3e0b0c11340af86c2068204dc00503ed02268bb876b011245c204cc01300c207441b881370496116412683b502920f5425f83528113458c01682572171015e00a81eb0f4e07a4217404f800a27c2020c04117d22f9c3658bca808301046b286cf1a31010636887348077459c00bc02d217900261ca9170800b002401986a90d561a9422f846304c600ec114800102d2001422083970502058c00b881b100e1b8c16785850766076c4cf8987132e26dc19985cf04de227c97a825d02e9001602b8041000a022407d809901aa08240274099811203ec02b81d500761184354832508520ac404c879b050a13dc06087d88113098c01d8001008209743be40578d4a00ec0048149259a0d22020c00500ae03ec02081f500761a940048149069208d4126404180ae03ec01d86a5000a026402080d501de0834044404188c2015c04c84f70a4203ec05986a50d5600ec0b4800104c6117c004807505fa032404d81d50852106c0b284f50fd203042a785630fb2148c12d8285031e153415c85e5015e0344069849b22ae01048a240d3a2c601048a340d1a2e601048a540af935626144d789a513220d0c32c80f481371a94355803b02d2098c0c4409981f61a94355803b02d2001492980d70136109c044c0990691015e35286ab007605a4000826308c20e24069805706620cac0538167133a1db48a9830b2321015e069803b08c61a9400284610d52002406880f3023605241a48089050a09341ff805705da1bdc05740f38d561aa440b874c811300ec352800902921d4c1a4405781a2034c01d800108c6098c352800508c2002402b8149069209341ba83ff0111015e35586a90726205c3cd842d0eaa081402b40d181a201ea069c03b0d4a330c11f834881a31a94355803b02d2098c21a822c811302240da85f280af001423080090b7a071c2a2868f0ace158c02b80a9073205e40ef40c9800a118421380c901a619b406882710a8903be230833101f613dc002800901aa19b42a186950ac615942918c070299026e1318005001203ec92980d7084e0ca4177809b055502e600287ea814f029c8b1852d22d5029e297852922e90296195846106620e2422f9157060a0df44ce408988c6117c2c282cf1369013e23180050d5203ec39080d503aa0aa421c403b800a029402781f1011202e401d87a301f6075431880a700d21c7401f80fb03aa098c002871f065214d4371844b068a0e341ac40a78d560c7407c8358807702e4044804f014a029c01d835b05f20d5c00282510606110c37187210ba60e32053c35b05f20d5c00286ab00120f4c021810705aa10dc05382b3024a221205cc04f014a20ac18783b3074e0dac183850106b612bc23086a90caa051c11c4089814a02240ae8383061e0d5a044c07b009e07c40528463011202e489391a1007e0e4407882f907c2110c147802920b502e60528089009e07c438e804f03e2093a044c0050d5600241e983cb0086041c16a8437056605e4442404f88c2098c027838903a60c6423080a504da06940278263071202240ae845f01e6074c2f883bb04c60014004802901de13842729169017242142c1813d015e052c11f876d22dd04f61fc818d100a26d205cc005001205e425d80b881df17c413184c7246e23ec2bf858310da42140cd81b902a102e60a580ab015e041c0ec408985ba0e22027c1a507761184052826d04c600241288443030a02e41a880890dc609841a2825b009e13840dc83190be20bec263408988a2110c07d800500120abc181834701de233c0bc80d504b619b404482a3027902e60d282510896110c07d80a508be) (q (ReplayFast.packedGroup 6 0x1e3c0c384b90bc5019e1ef81b50366019c03d81a681530f7c30981c50fb5019635a80a9044220bc66181ad00c902a610580a8818b00fc33f40a987be01ec02280a900b602e601690ba81531dac8b240a58f1a1f52051c00100b5026e8428051013300b483c406d89d60e02025c01b03d2278c35f86b906da00c402180eb0b2e09fc124812905a6213c05682c50ec61984304860b02e61d4201cca71005a311200ec08903e2467a00cc0231f21004603f9146800b0ab4002810b00d900160028263021602240f881e0800b0044002845903a20184432855f06ae0eac021401180223344260806d000a26fc054863f09c2114422184590bba15fc4b8801904c60744030801106824dac06280b90bca115c30b82e50d0e14640a587050956226491b80a4800b0744030836b06de157c02180a908860ab400e84c103a2018400880050d1a1a54342817b0072085425582e717ba146201cc6850d1a4d0c21d4005803a04b40e88061002200e40d88005009e080c1b3400584c6006400e812d055a1304036803918ce01840e881b112c20d445ee836f0bc2110c0228099002217dc002809b040e4dac35486ab046e012c34785450146032416c874e8193135c41040a383221e62025c2370d4a1aac354816b095e110c270835d015a12742b192ef0572174c1a5874f0dca02941ce812e800b01840e881b112c200441b382bb000a062c0c0870280732f74260801d055a00e433187cf06a219743438639025a074403080110a3206040b28366807318e4056861702d6143c069934e803b0ab421884c10072026c00e403980da0dbc1b5809903a2018431f81cf0152157c0a582f2803b10c41b7836b098207440308011003a2f74139836f06d60744030859f0abe1a54021851901510076218801d17ba167a00ec26300320e24260843103a2018400886950b3a043c27085190e0200e400e8fb6807310c42ed85d10032098c1c4857f00ea1c5491b88df11f200f402591648033130404c81d100c200440f88019055a01b405188650abe03241ae836b008602a42708039086215fc31f859f0d2a176c2ec85190302052c38284ab069e12bc3738267136100e615681f1098201b4064801103a22194030855f06d6010c01c84ab044900e6096801910ca01840e8855f06d6010c05484e106ba01b404c82e701a64d3c06886830d1a18e401c40d189c201840e880190abe01b404c85190d0e1a5430b80398362034410184af00724daa068c01101a20852069c12d03a200441a889610f9e18e433181550a32300434a80d1809e0d9a054c1d100c20044054834d039d032603081d1003201b406281b1137e18dc5348458818b0d5c22c83ab137e17741ac809900c205549578005009e062c11e81810e060c32036c1d105a20f6c03687cf0cc6185c31b8639137e073c1b782d503f9028e156801903e2026405191228183016c8a4850b00ff00b485940738ed20112028c4830676018c12b848100a101763b5914880b71dac022405980860b541b9404b8bca40248b48c67009645bc2f78088808b002c8c080c922da017488f8cc3008a463c37986c31022282c02c86ad05360da4021802907120c5c3a6405980ba447c022918f0d66224c02c400b818201fc87d916d008e457c02e911f008a463c005915100b6461c24991930052008c1c48fc30212003406590150f4a0ae4039808880b745b402c916d008e457c24d80c10016454403f90fb00ba447c014802307123f0c084800d202a1e94044822b0fda464c46f88450b5a016c8478653231503068b6804722be017488f8045231e002c8a886a10d4616c43599187093600a401183891f8604240069015094e170c278808905fa2e0462d407fa2da017488f80d11f860034666813a808f45b403f80c522da011c87d88cd0275011e06080470111030606080c5a302017488f86b908be01148c7876d255a464a060c4c10182462c0059151018a464c1e285f50b16405406988fb10da03541c4819d04ae430a06ac05d0212447a069c05d223e002c8a880c1231603148c9858b202a45b43a181090711031602e911f07e6423c8b686b9008a463c0c780c12316006c005915108a600c4661835d06d215fc11780e1202a03f409d40c180ba447c35c845f008a0d548c7405d80ba03048c0876d232645b4022918f10221b0c02e8229005a00a401190c307123f0c078807b10de043414483cf06ed0306022918f0dd6118c20880ed22da00b406290c280bb45b400591512316240c02c4045a2da020c8c0805d008a447c005915100463f0c06080890ffa00a49218389009e037480a40c188c2020c0608045223e1194005915100ba00a41c4804f00d64054233908f0b0a280c1ae80f100b103068af845f00164544022911f005a00a401190c307123f0c00792230722405416087388127013c09d40838e5a024c19d90c280ef0e3c38c405d818201748c9872d0676034a02ec3eb21f5016601690c2808b03447e1916d001a011403b8088808b035402e80ef22be03cc02284e109ce1d9c80a404581e645b4293800d01de457c02284c511ee23d4472923111b60b348c3828501961e0415c90150106037c02a80590bbe12542588c4108d200b42d5857f218615dc0bc858481e745b4293805d01de457c022918b09ca149447a88db059a461c06587b507fa) (ReplayFast.packedGroup 6 0xeec43f820b070a19fc02980a9027616dc2d980bd0159021e232802b224a021c88b40bd8d6a143407c82f10e4902a601f808d0d6a08843d8802b008a0a2c84280a902ee4022052c6ed079e1fe405282f88177023435a822101321fec1bb835906ae1e4404687fb0afa0c841e1850d1101026605e808d88c6023405d808d0002011404688391986282c0a286ed08c6349c361833b054e05340a88001000a05740af85e50c02026441483c306b61e442bc857f019e3e4400f8ff2819f010c06784cf01d1057e2be81c50c3505763d88089025e05ba0a8c00301190266468858d013242120a6c08d029a118c05d414d811a000c000915501db008c7db408d811a098c07687b1005616bc0f8828a81db0544046c08d007e098c06485e901c5030601580c1228d03260a58088811b023401f814d04c6120c3e687d30afe17944688088811b118c064815d01da02320aec33b0193098c01f80c882ab00b485a414d829a055425785af1ffe013c3644155829a054613181d6829b098c0a685e90fa6038a0a6c03f04c6022412b814b81c601640384149808a04f63b4812e827304ec097c0890bd2001a088c02b232a07c48aa410783e21d1c09e80b0820b403c02780231f79040e01c80e3001a333207dc1f1216a1d1c85f40e3820e1e8c1c4401180560042068c1f10193034485a40b183e221843a39010812307e410840718056445c8a3806722aa21848044059805600bc2f68039005a013c85990b510c23fca024c02f011100ae03d802f005601ec02c803f009213040714065805209a2015c02b00f5016603d800102a212bc2e08604809301ec017804900f600041419134809301940388059009101c6048850b00e243740128268812301c4134807b012200943b4879280e3103418f810505b5019603d80910002181202cc0b100f5012602c807b00e20244024805901f601ec04887cb00f601c437e809108c20c6c30387e503261a542d98065081624942ed812f0f2e0b5c16f80c9020503ee03d823100f602443e5405982a2016403d80910f8d01660a4815100f6000433f80fb029a055403d8091067601643b4813880b307bc30385ff031e01c403d80590d2a052c538405983de181c20680710dfa102c088857f1186472c02c8649205d055603d81550676243a0aac07b012208ca0a6c14d02a21da439d910e829b01ec0a880910e76444207dc07b01f601ec0a880910ed21db41c387c70676009486e405987960f4c02c41058d2a07bc2ff810502990546017807a829b01c4189840501b1052e202847c829301ec000867f007e00bc01582c7214a1db484d41478ec616dc246412591920d7a03dc263028e049402d8045018a0f7403d8137804a42ea092c1370712041c0928256828f0e2409bc137008904fe10f8044827b013c7df41378b8204aa081c40d07a6040c1ab412f80e21bf415a81bf07861c8a032c5ff0d421a542ca806482571da4003412584c6105c077c073000d037e80484f122d1001e0758007024a095c8624007a2de04ac096901722de001c06f9160800f04bc8b78461004603bc003412fa2de01ac09d412da2de008c33a8fc48257448401180291f8a09ec1c4412989ce312c921889d0fd9037e06f8044824b00b48b7411b8d660afa08cc0130ef1045e3d1832e821f00141e3410d887e08ba085c4410645041e01382dc81f70c1c0e440f9802a045a07ac0010f8103ce000808881df003c7e240eb80b6460a06fc0df231a03ac04486ef08c200b401180290ed643147e283892306120c3e6806b013e15fc19c85e50c0e119c87e84db212206ec0bf815f06c204840f2819881d7139c3b59183076e03aa06fc4f10596087c84880df00461dac7e29183035203ae01690c481bf13c4165821f212211840118029071201ac14b40dd88a2112417b882481ab000401f85ae81a700fc39740d1805a4552064c16d07dd03163b58769230502a60be8067209e009402890b680cf019c2f4806080cf019c0444097803e3ee2033c04f1f72130400f8257216d019614e840a80c345bc3b4916c808301047dc81ab00bb007c85b4041919a010482740478ed245ba020c1ab05b900ee3b58046800b00141318064800b0b441ef803b19b2085c030803b042e098c0228835008200ec10b8263008a1c5c044800509ce235a020c03b042e0f7c66c8263000a0114376826305a21c5c044897106ba0f7c02085e50fba019c0dc876b0f520174806406183e200fc122405d8ed645241608c6901b9010613184c711ea48ec02e82e90402235a01dc971269e0e9c38b83df0dda02a406986a50d6e0ddc13188eb07fe0ff448680c9096e179401d80610e4e13840b58041035e0c1c044858501a20112020c4e112e24d3c1d38377089610fc0548263059e0b4438b840110221e3c3c2804f0652061c2f18495266e025c9288521018a098c022876b030500ee37680a901a61adc13180c90d5e25c49a783a706ee112c14688eb07fa0b3c38b83df0e4e04ac12f85690f5e098c03d867f007e1614020803a81a71bb44b8934f074e034c47583fb0e45034e00086ed015225c49a783a70e2e068c2d38089019201142c285e500021b0427080d1a46e20d2064c6ed015225c49a783a707be1f743ed82ff059e1fdc3fc83770d6e073403381e300c2004c0db80eb0cde1b040b5807b04d6))) (q (ReplayFast.packedGroup 6 0x7c804809d1f71012601f81f1002e012413191668093012402c803f03e21d5c13180830ed2009c19d8061007e07c400b8027000e023c879833b216e282c04880870586001412c802b20120bd41c78117025e30fc59984eb0eea131c0cb85cc80b300fc0f88005002e098c8b44049807e07c400b826322d500fe00b802b2352098c3b4828a804f098c01381f1002e0014015811122ce45ac8b48757007a402406f851105920dfc38782690afe25044a1857b065a20cc00e812f02821844879403d83e2019c0f8916b04d20c2c041802b06561da48b7808f08aa0cec10790f30662029c59190b6804f005c015803d04d2098c0139146807b005c015803d2032013c01f8263228d00fe01581e6807b005c0159195234600148d2829500ea13c413191470002449414983ec802f098c02c801700fe00f40028085007e1da4003812f00fa01241f9801b0d72026c018857f00a2114c1b4835d1986023c01690a701c2282c07e8ff280fb0cec0aa405980fe04ea00bc03d007e001403f813b0b5e00ac00b82c3016608648ad401780fe023401f803d000a021409d85af002e456c0118fbf009e047c808826d00fa422c2cd802d00b101f60028361140600b42bf8059890642fa00bc05900fe02340448527007e001404285af0ed2001c047826d07b2005c089838f19da132403e83610b9901f61dd835910aa0ddc1ff83fd032a01f200bc03d007e016403f85af012a42242858016812b0a7c19d80d100c20ada046c08500fe04ec260813c810b011403fc1f1007d016601f81f104c60cec01690c0807f00fc2d780010056098c19d807e807f016401e8263007e00bc005403f805600fc042802f027500fe8a7803f01310216015808504f24512042c00500560864042802f229a0a7c09e4085a00a00fc08e4059805646dc04285af00561da48dc803f00b10216015800100b3098c8a5403d8056016401e8263005e452a01ec1f100b2098c01e8029020a09a202cc059007a00b4131808503e20cec7f94085805600bc131900480b30164131802f0089016602c808d0b5e0254131802f010a022204ac49b09ca00a4166869f189609540178095009e098c7e0409584c60e22046c2630212022e000813a810b11543b4812c80c7008c7df405984c600bc0028049805a0cec85f403d84c600dc031803d00920cec0814049806e0014017802b229a018c01e85af10c200a4016804904d2027c85f403d800a00ac87f81f121f100de03184f1006e00f4164808b0ed2016423786d711be1d6c3ac8845243e32bc04281c10c9a314c1f383090792008c25088c6811700f40f882c9006e13c4031876900b211bc46f8845243e32bc04281c10c9a0cd41f384090792231445b80290621016616484f10ee616242c684dd086625044a188471066021432683e708124bcc0e5403d807a016430986110bca00dc131812b000200ac29e80950e1a1ddc3194059806e018c0158058807b00dc031802b007a016613190f101ea050a01ec57b00ea118c278857f08de237c47c808d007a09a40458263020613c423788df11f200f4134846500b10236046803709e215fc002802b0afa0dec1e081c30b5a16bc165890681331da48df408d89e215fc23788e3243200dc2be800506f6098c3b4802b22a6425400086270cfd00de2788063005600dc04c857f08de237c47c910101421f3404640a18056179430887f5235d026601b802b0906023601690cc806f13c403182c9011a00dc0428847128210cc31688ab0382193420483e9016a03943f84037811a15fc27880630ade086c317803705321374219893d1282250c4578847189620cc657846b0c9a0cd424c849707ce10240168029005e03dc2478491109634e468688b5118207ec188857b0bca02643ce87368133208c39888d3125100de31782c909e2026412182130b0e25d40118d39006e11ac26188df005221141118cae806f084c4ba8c131a7225b448c8d0d09e2008c164849709360cfc01b844f195e211c91888ab128223d4014802d091e1244326870f12b6102406385fd03f61cc446a4037859200dc45180291276088c3874037806e070204cc2c909e2028465780990e1e250c41981328143211c45581328133207c317821b09e20d0c2b08099080e11ac24c87bb0c9a229441988af005a00a4247849101ee0b8c4258d390f721ecc68689290e7a196c18481fa8133237c90f8132811b0b24278846f0dae237c422921f125a32bc042864d08660d0c2b087bb042625d469c8029004603da031c2630142026403181f108ca023401680e3025e016409482bd115641e4459864c811b023403140a184ae026403181f10fa6001a031c02f04c600440158263005e030484080231f6a018c8a58005229a13c405085af0b0204fa050c7b501420d743394063800a00bc0158263229a13c431088df018221148408023244e00b47da85812166003403140a1805602a405081ff1f9502a601580c1008a163484040998f620264052c02b062a0e442dd82648133098c04c802b005e01fa04cc3c503e2023432688a3127610cc3f08044811b07c4002802d217d018610c80e2800b0184002826301dd01860178061005607c4002877080c3098c002806080a700ac3b7828a800b026404686b5019a1cac3fd82210dda00140158463014a105405d845110aa) (q (ReplayFast.packedGroup 6 0x1433f800904c6000401a80108003001433f80010012098c001917d001e45ec00680f30d72117c0228019201a004c3b480068033001433f80010012098c02286b908be006495680c480330014131867f0002003c2f38005003219fc0008263000645f48bd917f0eae0034079800f0a4e013c198832b052231ba009c06d0025000e002867f0002098c00780450ed203ac00185ea800f001c8bf400d8cfe0004131800f0276002433f801b0f49002613180090cfe0014000882c801319fc00f80a3000a0004075800d0012000c008c5eb001d00260028001011201145058cc322fa002400e900d0042237c471921f11f2217c26384c500221614011835d06d20094087917f0a4e003a012c0050026000484390f701fa0e2409080bf032a0a82011c0050002330c505801112e20d5c0788385217603f412e4011800a00041b88877099604640084021800a0004659908706e20bac43b917b02322ffc7dd401d800a004c000917d008a007446d893b24421dcc4be401d80260014000917d0592330c45188f50382193426283bb19b2030c2c2801d22fd00360098005000203ac37c8461004200343d283890cea4034001813522fa45ec288917f0cce04da010c00500023eec011800e803f19fc00080728027004c00cc07b002f00bc0074013802e004c098826300b6005e0028013224e00041319148802b000401d4013800a098c069800b80b6003c00280b9000a003c005800500f6094c8a4400b80164032008d0bb003e3eea007c00504ea00140cf400b800a024c2f54007a55a03aa002c01304c600441c4802904c600148b480070056451c1618011022a038a003c011095e00041318007002a002c0ae80ee800f098c00884af000201143b48007001e098c008808a801f0044257800104c6003c0228015001600148b49155210a163430a85e50e19005600884af0002009a005c011095e003c0008263008a005c66c83bb0032022400a800b000e0c041b181ec8017000400540158002098c0078045000a179400a4019801e098c00280e70255005e000802b04c6451c008813a8017098c3b4800a8023004c1318005002245a400c84c1005a095c85f401184c601140958011001e054c00b40118022009401080310982098c12b80d08063098c0088021004a02242f480a501a10086018802104c600dc03881488063004401282630042003c002802b200e40247fe80b10166022403c82a500d614fc2ff84e10a3e15ac3af839b005a15fc7f9857902b6035a012c263005600f48a34021804a00343d28011000a00ac01086b302360a1406e81010246095c26f40218066098c012800d008a0044002802b00421ae406e85ad06da00c42cb80390086040413e804d09be12a411d812a8073098c022800f000a04340954021801e00940068033002200ac010837106da053c01c810b008500e6006810104fa013402a84df024a19a40ab80da8067098c0078025001a0114008800500561ed401980390042114c0868cc30de61a84021827d009a091c27783650a7212d201cc263025500ce35c8452804f1ae41318045001e118c956812a804b098c0a482630982095c01c84c104ae098c02e8fb88023003c00884c1005601a400cc263029100462318cb50021005630a812a802300441318013008a005434385b7064204aa00ac019009e005440640198b66164c2bc4015802a017c0078005005614e407f850f0156090418b80d8802f003c002861503ba15d2009c00f005601a2008c26304ae00440f880c88023098c007802b00d20042007c2630026005c35f814706b6009c1eb934f05f20d5c00786b10442107c3d5804b06ed003e19d800f00260d5c00b80050056006401286b30b5a0da405b8064804b0094007802701aa022419d814a80330014007802701aa0094044801306b60f5c17c80170082006421e85af005a03ea00cc00f004e035400c803e804f00cc0774025806603bc00785e900c9004e007802f04c601cc00984c104c604e40074013804a003c1318027006603b413180330112009c002800f002616bc020874700c50106007802b00463ed2019c02f001d009e007802f004a003c131802704c6009401f8263011200cc00780130b5e00140838064804f024c01e4025801e00bc0288263002e1ac40128007019a0224047826d008a088402b800f002616bc1318005005602cc0139335112200b442390b31fe6194c85f402784c6003c00985af000a00ac840908d211601dc7f7402584c601ca009c0170d66004c00d806f08a60e2c0254013802e1acc012801308a60db41c5843c804b098c0128001001e005c04486b30b5a00140158027007a00fc13b8019050a032c006808105720e7c1c480b708ea0564092403f80fa003a00cc00f000a008c00c80371f7d00f6002802b229a451401b9004804f003c002918922ba00dc8094025802e1acc00082630d7e0ef4077400f84c6003c029401d8e661b5a007c1f1008a07c419d90b7000a005c015803d001e445c1758839004a09a405b8096801f00140f8916920120b24015800f022202c406f801d073615fc1e88046801f07c4358864f00824214879801f015e003c7dc4017800a00ac00b802704b200fc0f8804900361ae40f9845300620d742bf826322d645a404190850ed2001c0478127067643cc00e90b701c2) (ReplayFast.packedGroup 0 0x2e098c00580010cfe002413180148003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43572 : (runProg 6 (evenMask 217) (s43572,get4 s43572 0) p43572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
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
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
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
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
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
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h73 h89 h99 h120 h122 h123
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s43572 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3208,Z6954,(R u65 Z20 65)⟩,⟨Z749,Z4818,Z749,Z749⟩,⟨(R u96 Z1558 96),Z5420,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2327,Z6080,Z2327,Z2327⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3462,Z7215,(R (R Z269 u2 2) u5 5)⟩,⟨Z1029,(R Z5025 u120 120),Z1029,Z1029⟩,⟨Z1758,(R Z5577 u120 120),Z1758,Z1758⟩,⟨(R u48 Z2471 48),Z6274,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z385,Z3672,(R Z7431 u122 122),Z385⟩,⟨Z1155,Z5158,Z1155,Z1155⟩,⟨Z1955,Z5751,Z1955,Z1955⟩,⟨Z2734,Z6446,Z2734,Z2734⟩⟩,⟨⟨Z605,Z3885,(R Z7615 u122 122),Z605⟩,⟨(R u89 Z1388 89),Z5291,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2144,(R Z5869 u120 120),Z2144,Z2144⟩,⟨(R u123 Z3030 123),Z6686,(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R u48 (R u32 Z3283 32) 48),Z6994,(R u3 (R u1 Z91 1) 3)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4867,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1603 96),Z5464,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2347,Z6130,Z2347,Z2347⟩⟩,⟨⟨Z291,Z3515,(R Z7261 u99 99),Z291⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5065,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1834,(R Z5634 u120 120),Z1834,Z1834⟩,⟨(R u113 Z2506 113),Z6318,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3750,Z7500,(R (R Z484 u2 2) u9 9)⟩,⟨Z1190,Z5190,Z1190,Z1190⟩,⟨Z1977,Z5778,Z1977,Z1977⟩,⟨(R Z2781 u120 120),(R Z6484 u122 122),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z652,Z4416,(R Z7653 u99 99),Z652⟩,⟨(R u32 Z1430 32),Z5334,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2184,Z5962,Z2184,Z2184⟩,⟨(R Z3074 u59 59),(R Z6745 u122 122),(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩⟩,⟨⟨⟨Z161,Z3341,(R Z7065 u122 122),Z161⟩,⟨Z925,Z4908,Z925,Z925⟩,⟨(R u96 Z1644 96),(R Z5505 u120 120),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2386 112),Z6168,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z320,Z3589,Z7328,Z320⟩,⟨Z1101,Z5097,Z1101,Z1101⟩,⟨Z1871,(R Z5698 u120 120),Z1871,Z1871⟩,⟨(R u113 Z2605 113),Z6354,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z511,Z3816,(R Z7538 u99 99),Z511⟩,⟨(R u32 Z1219 32),Z5230,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2023,(R Z5811 u120 120),Z2023,Z2023⟩,⟨Z2829,(R Z6572 u99 99),Z2829,Z2829⟩⟩,⟨⟨Z679,Z4732,(R Z7686 u122 122),Z679⟩,⟨Z1481,Z5370,Z1481,Z1481⟩,⟨(R u48 Z2247 48),Z6000,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u57 Z3118 57),Z6814,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3433,Z7117,(R u65 Z225 65)⟩,⟨(R (R Z986 u67 67) u81 81),Z4981,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5548,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2430 112),(R Z6224 u122 122),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z354,Z3639,Z7370,Z354⟩,⟨Z1131,Z5128,Z1131,Z1131⟩,⟨Z1924,(R Z5728 u120 120),Z1924,Z1924⟩,⟨(R Z2675 u120 120),Z6402,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z561 u73 73),Z3861,Z7596,(R Z561 u73 73)⟩,⟨Z1327,Z5261,Z1327,Z1327⟩,⟨(R u48 Z2050 48),Z5836,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2862,(R Z6620 u122 122),Z2862,Z2862⟩⟩,⟨⟨Z721,Z4766,(R (R Z7773 u99 99) u122 122),Z721⟩,⟨Z1516,Z5394,Z1516,Z1516⟩,⟨(R u112 Z2287 112),Z6040,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3163,(R Z6855 u99 99),Z3163,Z3163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z3232 u59 59),(R Z6962 u99 99),(R u65 Z62 65)⟩,⟨Z764,Z4831,Z764,Z764⟩,⟨(R u32 Z1574 32),(R Z5427 u120 120),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2333,Z6100,Z2333,Z2333⟩⟩,⟨⟨Z276,Z3488,Z7221,Z276⟩,⟨Z1035,Z5039,Z1035,Z1035⟩,⟨Z1762,(R Z5583 u120 120),Z1762,Z1762⟩,⟨(R u112 Z2475 112),(R Z6284 u122 122),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z392,Z3684,(R Z7453 u99 99),Z392⟩,⟨Z1163,Z5167,Z1163,Z1163⟩,⟨Z1959,Z5758,Z1959,Z1959⟩,⟨Z2754,(R Z6458 u99 99),Z2754,Z2754⟩⟩,⟨⟨Z614,Z4124,Z7623,Z614⟩,⟨(R u89 Z1398 89),(R Z5303 u120 120),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2153,Z5874,Z2153,Z2153⟩,⟨(R u123 Z3035 123),Z6700,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R u112 (R u96 Z3309 96) 112),(R Z7003 u99 99),(R u3 (R u1 Z101 1) 3)⟩,⟨Z883,Z4874,Z883,Z883⟩,⟨(R u96 Z1607 96),(R Z5477 u120 120),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2351 48),Z6138,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z295,Z3522,Z7295,Z295⟩,⟨Z1078,(R Z5069 u120 120),Z1078,Z1078⟩,⟨Z1857,(R Z5647 u120 120),Z1857,Z1857⟩,⟨(R u113 Z2513 113),Z6326,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z499,Z3758,(R Z7509 u122 122),Z499⟩,⟨Z1196,Z5203,Z1196,Z1196⟩,⟨Z1990,(R Z5785 u120 120),Z1990,Z1990⟩,⟨Z2785,(R Z6536 u99 99),Z2785,Z2785⟩⟩,⟨⟨Z659,Z4560,(R (R Z7657 u99 99) u122 122),Z659⟩,⟨(R u96 Z1444 96),Z5338,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2188 u122 122),Z5972,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u123 Z3086 123),Z6772,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩⟩,⟨⟨⟨Z181,Z3380,Z7088,Z181⟩,⟨(R Z932 u81 81),Z4916,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1648 96),Z5513,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2402 48),Z6184,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z335,Z3596,Z7336,Z335⟩,⟨Z1105,Z5104,Z1105,Z1105⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z5704 u120 120),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2628,(R Z6366 u99 99),Z2628,Z2628⟩⟩,⟨⟨Z519,Z3823,Z7571,Z519⟩,⟨(R u96 Z1235 96),Z5236,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2027,Z5815,Z2027,Z2027⟩,⟨Z2833,(R Z6580 u99 99),Z2833,Z2833⟩⟩,⟨⟨Z693,Z4743,(R Z7737 u99 99),Z693⟩,⟨(R Z1489 u25 25),Z5374,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2255 48),Z6012,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3135,Z6822,Z3135,Z3135⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3439,(R Z7134 u122 122),(R u65 Z232 65)⟩,⟨Z993,Z4992,Z993,Z993⟩,⟨(R (R Z1734 u2 2) u33 33),Z5558,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2434 112),Z6238,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z360,Z3652,(R Z7385 u122 122),Z360⟩,⟨Z1138,Z5138,Z1138,Z1138⟩,⟨Z1932,Z5738,Z1932,Z1932⟩,⟨(R Z2680 u120 120),(R Z6414 u99 99),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z567,Z3866,(R Z7600 u99 99),Z567⟩,⟨(R u89 Z1335 89),Z5265,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2067 112),Z5852,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 (R u49 Z2898 49) 57),Z6636,(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨Z736,Z4774,(R Z7778 u99 99),Z736⟩,⟨(R u32 Z1523 32),Z5400,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2309,Z6048,Z2309,Z2309⟩,⟨Z3175,Z6870,Z3175,Z3175⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R u123 Z3248 123),Z6966,(R u65 Z66 65)⟩,⟨Z773,Z4852,Z773,Z773⟩,⟨(R u32 Z1578 32),Z5441,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2339,Z6110,Z2339,Z2339⟩⟩,⟨⟨Z283,Z3495,Z7226,Z283⟩,⟨Z1039,Z5057,Z1039,Z1039⟩,⟨(R u3 Z1774 3),Z5603,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2479 112),Z6298,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z405,Z3716,(R Z7460 u99 99),Z405⟩,⟨Z1173,Z5175,Z1173,Z1173⟩,⟨Z1966,Z5765,Z1966,Z1966⟩,⟨(R (R Z2759 u50 50) u53 53),Z6466,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z621,Z4216,Z7629,Z621⟩,⟨(R u123 (R u89 Z1402 89) 123),(R Z5308 u120 120),(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨Z2162,Z5934,Z2162,Z2162⟩,⟨(R u123 Z3045 123),Z6718,(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩⟩,⟨⟨⟨(R u3 Z113 3),Z3326,(R Z7008 u99 99),(R u3 Z113 3)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4882,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1628 32),Z5483,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2362 48),Z6146,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z299,Z3533,(R Z7311 u99 99),Z299⟩,⟨(R Z1090 u81 81),Z5075,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1863,Z5658,Z1863,Z1863⟩,⟨(R u113 Z2551 113),Z6334,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z503,Z3762,Z7525,Z503⟩,⟨Z1200,Z5217,Z1200,Z1200⟩,⟨Z1997,(R Z5792 u120 120),Z1997,Z1997⟩,⟨Z2796,Z6548,Z2796,Z2796⟩⟩,⟨⟨(R Z666 u73 73),Z4620,Z7666,(R Z666 u73 73)⟩,⟨(R u96 Z1451 96),Z5353,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2214 u59 59),Z5980,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3105,(R Z6797 u99 99),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z186,Z3395,Z7100,Z186⟩,⟨Z941,Z4939,Z941,Z941⟩,⟨(R u96 Z1652 96),Z5537,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2406 48),Z6196,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z342,Z3616,Z7355,Z342⟩,⟨Z1121,Z5110,Z1121,Z1121⟩,⟨Z1906,(R Z5713 u120 120),Z1906,Z1906⟩,⟨Z2648,Z6378,Z2648,Z2648⟩⟩,⟨⟨(R u3 Z530 3),Z3828,(R Z7575 u122 122),(R u3 Z530 3)⟩,⟨(R u89 Z1281 89),Z5246,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2032 48),Z5827,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2837 u120 120),(R (R Z6592 u99 99) u122 122),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z702,Z4753,(R Z7745 u122 122),Z702⟩,⟨Z1502,Z5379,Z1502,Z1502⟩,⟨(R u112 Z2269 112),(R Z6020 u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3151,Z6841,Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3449,(R Z7141 u99 99),(R u65 Z239 65)⟩,⟨Z1014,(R Z5008 u120 120),Z1014,Z1014⟩,⟨Z1749,Z5563,Z1749,Z1749⟩,⟨(R u48 Z2456 48),Z6246,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z374,Z3658,Z7411,Z374⟩,⟨Z1142,Z5142,Z1142,Z1142⟩,⟨Z1943,(R Z5743 u120 120),Z1943,Z1943⟩,⟨(R u113 Z2714 113),Z6422,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z586,Z3875,Z7605,Z586⟩,⟨(R u89 Z1341 89),Z5270,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u57 Z2089 57),(R Z5857 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2950 57),Z6656,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z740,Z4783,(R Z7783 u99 99),Z740⟩,⟨(R u32 Z1534 32),Z5409,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2313,Z6056,Z2313,Z2313⟩,⟨Z3181,(R Z6908 u99 99),Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3261,(R Z6973 u99 99),(R u65 Z70 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4860,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1599 96),Z5456,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2343,Z6118,Z2343,Z2343⟩⟩,⟨⟨Z287,Z3509,(R Z7257 u99 99),Z287⟩,⟨Z1044,Z5061,Z1044,Z1044⟩,⟨Z1820,Z5624,Z1820,Z1820⟩,⟨(R u112 Z2483 112),Z6310,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z475,Z3733,Z7493,Z475⟩,⟨Z1186,Z5184,Z1186,Z1186⟩,⟨Z1971,Z5771,Z1971,Z1971⟩,⟨Z2777,Z6476,Z2777,Z2777⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4296,Z7648,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1419 32),Z5318,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2169,Z5954,Z2169,Z2169⟩,⟨(R u123 (R Z3049 u121 121) 123),Z6732,(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3335,Z7055,(R u3 Z150 3)⟩,⟨Z921,Z4902,Z921,Z921⟩,⟨(R u32 Z1633 32),Z5487,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2376 112),Z6156,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z308,Z3564,Z7324,Z308⟩,⟨Z1095,Z5089,Z1095,Z1095⟩,⟨(R Z1867 u99 99),Z5671,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u113 Z2558 113),Z6346,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z507 u73 73),Z3799,(R Z7533 u99 99),(R Z507 u73 73)⟩,⟨(R u32 Z1212 32),Z5224,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2013,Z5801,Z2013,Z2013⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6560 u122 122),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z671,Z4692,Z7677,Z671⟩,⟨(R u96 Z1458 96),Z5362,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2228,Z5992,Z2228,Z2228⟩,⟨(R u57 Z3111 57),(R Z6809 u99 99),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3415,(R Z7109 u99 99),(R Z190 u67 67)⟩,⟨Z967,Z4957,Z967,Z967⟩,⟨(R u96 Z1656 96),Z5541,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2411 48),Z6210,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R Z349 u67 67),Z3620,(R Z7365 u99 99),(R Z349 u67 67)⟩,⟨Z1126,Z5120,Z1126,Z1126⟩,⟨Z1919,(R Z5721 u120 120),Z1919,Z1919⟩,⟨Z2668,Z6388,Z2668,Z2668⟩⟩,⟨⟨Z548,Z3832,Z7590,Z548⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5257,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2044 48),(R Z5832 u120 120),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2843,Z6606,Z2843,Z2843⟩⟩,⟨⟨Z714,Z4759,(R Z7767 u122 122),Z714⟩,⟨Z1508,Z5388,Z1508,Z1508⟩,⟨(R u112 Z2279 112),Z6032,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3155,(R Z6850 u99 99),Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z262,Z3455,Z7175,Z262⟩,⟨Z1022,Z5019,Z1022,Z1022⟩,⟨Z1753,Z5572,Z1753,Z1753⟩,⟨(R u48 Z2462 48),Z6262,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z379,Z3665,Z7418,Z379⟩,⟨Z1146,Z5146,Z1146,Z1146⟩,⟨Z1950,(R Z5747 u120 120),Z1950,Z1950⟩,⟨(R u113 Z2724 113),Z6432,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z593,Z3879,Z7611,Z593⟩,⟨Z1360,Z5284,Z1360,Z1360⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z5865 u120 120),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2958,Z6670,Z2958,Z2958⟩⟩,⟨⟨Z744,Z4808,(R Z7790 u99 99),Z744⟩,⟨(R u96 Z1548 96),(R Z5414 u120 120),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2318,(R Z6068 u99 99),Z2318,Z2318⟩,⟨Z3193,Z6927,Z3193,Z3193⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z3210 u122 122),(R Z6956 u122 122),(R u65 Z23 65)⟩,⟨Z761,Z4820,Z761,Z761⟩,⟨(R u96 Z1559 96),Z5422,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2328,Z6084,Z2328,Z2328⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3463,Z7217,(R (R Z270 u2 2) u5 5)⟩,⟨Z1030,Z5027,Z1030,Z1030⟩,⟨Z1759,Z5580,Z1759,Z1759⟩,⟨(R u112 Z2472 112),Z6276,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z386,Z3675,Z7433,Z386⟩,⟨Z1159,Z5160,Z1159,Z1159⟩,⟨Z1956,Z5752,Z1956,Z1956⟩,⟨Z2748,Z6448,Z2748,Z2748⟩⟩,⟨⟨Z606,Z3886,Z7617,Z606⟩,⟨(R u89 Z1389 89),Z5293,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2145,(R Z5870 u120 120),Z2145,Z2145⟩,⟨(R u123 Z3031 123),Z6688,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R u48 (R u32 Z3284 32) 48),(R Z6998 u122 122),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4868,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1604 96),Z5468,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2348,Z6132,Z2348,Z2348⟩⟩,⟨⟨Z292,Z3517,(R (R Z7262 u99 99) u122 122),Z292⟩,⟨Z1070,Z5066,Z1070,Z1070⟩,⟨Z1843,Z5635,Z1843,Z1843⟩,⟨(R u113 Z2507 113),Z6320,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z496,Z3755,Z7502,Z496⟩,⟨Z1193,Z5192,Z1193,Z1193⟩,⟨Z1978,(R Z5779 u120 120),Z1978,Z1978⟩,⟨(R Z2782 u120 120),Z6490,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z653,Z4512,(R Z7654 u99 99),Z653⟩,⟨(R u32 Z1431 32),Z5335,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2185 u122 122),Z5964,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z3075 u59 59),(R Z6755 u99 99),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩⟩,⟨⟨⟨Z178,Z3372,(R Z7073 u99 99),Z178⟩,⟨Z926,Z4910,Z926,Z926⟩,⟨(R u96 Z1645 96),Z5507,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2387 112),Z6170,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z328,Z3591,(R Z7329 u122 122),Z328⟩,⟨Z1102,(R Z5098 u120 120),Z1102,Z1102⟩,⟨Z1873,Z5699,Z1873,Z1873⟩,⟨(R u123 (R u113 Z2612 113) 123),Z6356,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨Z512,Z3817,(R Z7558 u122 122),Z512⟩,⟨(R u32 Z1221 32),(R Z5231 u120 120),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2024 u99 99),(R Z5812 u120 120),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2830,(R Z6574 u99 99),Z2830,Z2830⟩⟩,⟨⟨Z680,Z4736,(R Z7734 u99 99),Z680⟩,⟨Z1482,Z5371,Z1482,Z1482⟩,⟨(R u48 Z2248 48),Z6004,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3121,(R Z6815 u122 122),Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3434,(R Z7128 u99 99),(R u65 Z226 65)⟩,⟨(R (R Z988 u67 67) u81 81),Z4984,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5550,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2431 112),Z6230,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z356,Z3641,(R Z7374 u122 122),Z356⟩,⟨Z1133,Z5131,Z1133,Z1133⟩,⟨Z1925,Z5730,Z1925,Z1925⟩,⟨(R Z2676 u120 120),Z6404,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3862,(R Z7597 u99 99),(R (R Z562 u67 67) u73 73)⟩,⟨(R Z1329 u25 25),Z5262,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2058 112),Z5837,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2864,Z6626,Z2864,Z2864⟩⟩,⟨⟨Z723,Z4767,(R Z7775 u99 99),Z723⟩,⟨(R u32 Z1520 32),Z5395,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2292,Z6042,Z2292,Z2292⟩,⟨Z3164,Z6856,Z3164,Z3164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z3233 u59 59),Z6963,(R u65 Z63 65)⟩,⟨Z765,Z4848,Z765,Z765⟩,⟨(R u32 Z1575 32),Z5429,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2334,Z6102,Z2334,Z2334⟩⟩,⟨⟨Z277,Z3489,Z7222,Z277⟩,⟨Z1036,Z5040,Z1036,Z1036⟩,⟨Z1763,Z5585,Z1763,Z1763⟩,⟨(R u112 Z2476 112),Z6290,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z398,Z3704,(R Z7454 u99 99),Z398⟩,⟨Z1164,(R Z5168 u120 120),Z1164,Z1164⟩,⟨Z1960,Z5759,Z1960,Z1960⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6460 u99 99),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z616,Z4148,(R Z7624 u122 122),Z616⟩,⟨(R u123 (R u89 Z1399 89) 123),Z5304,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨Z2155,Z5883,Z2155,Z2155⟩,⟨(R u123 Z3042 123),(R Z6706 u122 122),(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3318,(R Z7004 u99 99),(R u3 (R u1 Z102 1) 3)⟩,⟨Z894,Z4875,Z894,Z894⟩,⟨(R u96 Z1608 96),Z5478,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2352 48),Z6140,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z296,Z3524,(R Z7298 u99 99),Z296⟩,⟨Z1082,Z5070,Z1082,Z1082⟩,⟨Z1858,(R Z5648 u120 120),Z1858,Z1858⟩,⟨(R u113 Z2516 113),Z6328,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z500,Z3759,Z7511,Z500⟩,⟨Z1197,Z5208,Z1197,Z1197⟩,⟨Z1992,Z5787,Z1992,Z1992⟩,⟨(R Z2786 u120 120),Z6538,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z660,(R Z4576 u120 120),(R Z7659 u99 99),Z660⟩,⟨(R u96 Z1445 96),Z5339,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2189,Z5974,Z2189,Z2189⟩,⟨(R u123 Z3087 123),Z6775,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩⟩,⟨⟨⟨Z183,Z3392,(R Z7092 u122 122),Z183⟩,⟨(R Z933 u81 81),Z4926,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1649 96),Z5531,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2403 48),Z6186,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z336,Z3613,Z7337,Z336⟩,⟨Z1114,Z5105,Z1114,Z1114⟩,⟨Z1899,Z5706,Z1899,Z1899⟩,⟨Z2645,(R Z6368 u99 99),Z2645,Z2645⟩⟩,⟨⟨(R u3 Z520 3),Z3824,Z7572,(R u3 Z520 3)⟩,⟨(R u96 Z1238 96),Z5237,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2028 u99 99),Z5816,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨(R Z2834 u120 120),(R Z6584 u99 99),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z694,Z4744,(R (R Z7738 u99 99) u122 122),Z694⟩,⟨(R u89 Z1497 89),Z5375,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2259 48),Z6014,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3141,Z6823,Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3441,(R Z7138 u99 99),(R u65 Z233 65)⟩,⟨Z999,Z5001,Z999,Z999⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5560,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2435 112),Z6240,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z365,Z3653,(R Z7389 u122 122),Z365⟩,⟨Z1139,Z5139,Z1139,Z1139⟩,⟨Z1934,(R Z5739 u120 120),Z1934,Z1934⟩,⟨(R u113 Z2708 113),(R Z6416 u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z569,Z3868,(R Z7601 u99 99),Z569⟩,⟨(R u89 Z1336 89),Z5266,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u112 Z2071 112),(R Z5853 u120 120),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 (R u49 Z2901 49) 57),Z6640,(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨Z737,Z4779,(R (R Z7779 u99 99) u122 122),Z737⟩,⟨(R u32 Z1531 32),Z5403,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2310,Z6050,Z2310,Z2310⟩,⟨Z3176,(R Z6892 u99 99),Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R u123 Z3250 123),Z6967,(R u65 Z67 65)⟩,⟨Z774,Z4854,Z774,Z774⟩,⟨(R u32 Z1579 32),Z5453,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2340,Z6112,Z2340,Z2340⟩⟩,⟨⟨Z284,Z3496,(R Z7229 u99 99),Z284⟩,⟨Z1040,Z5058,Z1040,Z1040⟩,⟨(R (R Z1786 u33 33) u51 51),Z5608,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2480 112),Z6300,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z459,Z3719,Z7489,Z459⟩,⟨Z1177,Z5176,Z1177,Z1177⟩,⟨Z1968,Z5766,Z1968,Z1968⟩,⟨Z2768,Z6468,Z2768,Z2768⟩⟩,⟨⟨Z622,Z4236,(R Z7631 u122 122),Z622⟩,⟨(R u123 Z1405 123),(R Z5309 u120 120),(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨Z2164,Z5938,Z2164,Z2164⟩,⟨(R u123 (R Z3046 u121 121) 123),(R Z6722 u99 99),(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩⟩,⟨⟨⟨Z141,Z3328,Z7016,Z141⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4887,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1629 32),(R Z5484 u120 120),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2363 48),Z6148,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z300,Z3534,Z7320,Z300⟩,⟨(R Z1091 u81 81),Z5077,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1864,Z5662,Z1864,Z1864⟩,⟨(R u113 Z2552 113),Z6336,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z504,Z3763,(R Z7528 u122 122),Z504⟩,⟨(R u32 Z1206 32),(R Z5218 u120 120),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2002,Z5793,Z2002,Z2002⟩,⟨Z2797,Z6552,Z2797,Z2797⟩⟩,⟨⟨(R Z667 u73 73),Z4644,(R Z7670 u122 122),(R Z667 u73 73)⟩,⟨(R u96 Z1452 96),Z5358,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u123 Z2218 123),Z5982,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u57 Z3106 57),Z6800,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨Z187,Z3397,(R Z7104 u122 122),Z187⟩,⟨(R u3 Z942 3),Z4942,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u96 Z1653 96),(R Z5538 u120 120),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2407 48),(R Z6198 u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z346,Z3617,(R Z7362 u99 99),Z346⟩,⟨Z1122,(R Z5111 u120 120),Z1122,Z1122⟩,⟨Z1911,Z5714,Z1911,Z1911⟩,⟨(R (R Z2651 u50 50) u51 51),Z6380,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z531,Z3829,Z7577,Z531⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5247,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2035 48),(R Z5828 u120 120),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2838 u120 120),(R Z6598 u99 99),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z704,Z4755,(R Z7751 u122 122),Z704⟩,⟨(R u89 Z1503 89),Z5380,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2273 112),Z6026,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3152 u121 121),(R Z6845 u122 122),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩⟩,⟨⟨⟨Z244,Z3451,(R (R Z7142 u99 99) u122 122),Z244⟩,⟨Z1015,Z5014,Z1015,Z1015⟩,⟨Z1750,Z5564,Z1750,Z1750⟩,⟨(R u48 Z2457 48),Z6254,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z375,Z3660,(R Z7414 u99 99),Z375⟩,⟨Z1143,Z5143,Z1143,Z1143⟩,⟨Z1945,Z5744,Z1945,Z1945⟩,⟨(R u113 Z2718 113),Z6424,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z588,Z3876,Z7606,Z588⟩,⟨Z1347,Z5272,Z1347,Z1347⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z5859 u120 120),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u57 Z2952 57),Z6660,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z741,Z4789,(R (R Z7784 u99 99) u122 122),Z741⟩,⟨(R u32 Z1535 32),Z5410,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2314,Z6062,Z2314,Z2314⟩,⟨Z3182,Z6919,Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3264,(R Z6979 u122 122),(R u65 Z71 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4861,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1600 96),Z5459,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2344,Z6120,Z2344,Z2344⟩⟩,⟨⟨Z288,Z3510,(R Z7258 u99 99),Z288⟩,⟨(R (R Z1064 u17 17) u53 53),Z5062,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1821,(R Z5628 u120 120),Z1821,Z1821⟩,⟨(R u112 Z2484 112),Z6312,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z478,Z3735,Z7494,Z478⟩,⟨Z1187,Z5185,Z1187,Z1187⟩,⟨Z1972,Z5774,Z1972,Z1972⟩,⟨Z2778,Z6478,Z2778,Z2778⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4308,(R Z7649 u122 122),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1420 32),Z5329,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2171,Z5956,Z2171,Z2171⟩,⟨(R u123 (R Z3051 u121 121) 123),Z6735,(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩⟩,⟨⟨⟨Z158,Z3337,(R Z7059 u99 99),Z158⟩,⟨Z922,Z4903,Z922,Z922⟩,⟨(R u32 Z1636 32),Z5501,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2377 112),(R Z6158 u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z309,Z3566,Z7325,Z309⟩,⟨Z1096,Z5091,Z1096,Z1096⟩,⟨(R Z1868 u99 99),Z5679,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R Z2574 u122 122),Z6348,(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨(R Z508 u73 73),Z3810,(R Z7534 u99 99),(R Z508 u73 73)⟩,⟨(R u32 Z1215 32),Z5225,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2017,(R Z5807 u120 120),Z2017,Z2017⟩,⟨(R Z2811 u53 53),Z6566,(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z676,(R Z4716 u120 120),(R Z7679 u122 122),Z676⟩,⟨Z1466,Z5363,Z1466,Z1466⟩,⟨(R u123 Z2231 123),(R Z5994 u99 99),(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u57 Z3112 57),Z6811,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3417,Z7111,(R Z191 u67 67)⟩,⟨Z971,Z4961,Z971,Z971⟩,⟨(R u96 Z1657 96),Z5543,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2427,Z6212,Z2427,Z2427⟩⟩,⟨⟨(R Z351 u67 67),Z3632,(R Z7366 u99 99),(R Z351 u67 67)⟩,⟨Z1127,Z5124,Z1127,Z1127⟩,⟨Z1920,Z5723,Z1920,Z1920⟩,⟨Z2669,(R Z6392 u122 122),Z2669,Z2669⟩⟩,⟨⟨Z557,Z3854,Z7592,Z557⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5258,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2045 48),(R Z5833 u120 120),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2844,Z6608,Z2844,Z2844⟩⟩,⟨⟨Z715,Z4760,(R Z7769 u99 99),Z715⟩,⟨(R u89 Z1509 89),Z5389,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2280 112),Z6034,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3156 u121 121),(R Z6851 u99 99),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩⟩,⟨⟨⟨Z263,Z3456,(R Z7179 u99 99),Z263⟩,⟨Z1025,Z5020,Z1025,Z1025⟩,⟨Z1755,(R Z5573 u120 120),Z1755,Z1755⟩,⟨(R u48 Z2465 48),Z6266,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z380,Z3666,(R Z7420 u122 122),Z380⟩,⟨Z1147,Z5147,Z1147,Z1147⟩,⟨Z1951,(R Z5748 u120 120),Z1951,Z1951⟩,⟨(R u113 Z2725 113),Z6434,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z595,Z3880,Z7612,Z595⟩,⟨(R Z1381 u25 25),Z5287,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R (R Z2134 u73 73) u121 121),Z5866,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2959,Z6672,Z2959,Z2959⟩⟩,⟨⟨Z745,Z4811,(R (R Z7791 u99 99) u122 122),Z745⟩,⟨(R u96 Z1549 96),Z5415,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2319,Z6070,Z2319,Z2319⟩,⟨(R Z3205 u122 122),(R Z6937 u99 99),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3211,Z6959,(R u65 Z30 65)⟩,⟨Z762,(R Z4822 u120 120),Z762,Z762⟩,⟨(R u96 Z1560 96),Z5423,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2331,Z6088,Z2331,Z2331⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3464,(R Z7218 u99 99),(R (R Z272 u2 2) u5 5)⟩,⟨Z1031,Z5028,Z1031,Z1031⟩,⟨Z1760,(R Z5581 u120 120),Z1760,Z1760⟩,⟨(R u112 Z2473 112),Z6280,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z389,Z3677,(R Z7444 u99 99),Z389⟩,⟨Z1160,Z5162,Z1160,Z1160⟩,⟨Z1957,Z5753,Z1957,Z1957⟩,⟨Z2749,Z6454,Z2749,Z2749⟩⟩,⟨⟨Z611,Z4012,Z7619,Z611⟩,⟨(R u123 (R u89 Z1390 89) 123),Z5297,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨Z2146,(R Z5871 u120 120),Z2146,Z2146⟩,⟨(R u123 Z3032 123),(R Z6692 u122 122),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R u112 (R u96 Z3300 96) 112),(R Z7001 u99 99),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4871,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1605 96),Z5473,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2349 48),(R Z6134 u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z293,Z3519,(R Z7264 u99 99),Z293⟩,⟨Z1071,Z5067,Z1071,Z1071⟩,⟨Z1844,Z5636,Z1844,Z1844⟩,⟨(R u113 Z2509 113),Z6322,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z497,Z3756,(R Z7503 u99 99),Z497⟩,⟨Z1194,Z5197,Z1194,Z1194⟩,⟨Z1988,(R Z5783 u120 120),Z1988,Z1988⟩,⟨(R Z2783 u120 120),Z6492,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z654,Z4516,(R Z7655 u99 99),Z654⟩,⟨(R u32 Z1432 32),(R Z5336 u120 120),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2186 u122 122),Z5966,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z3077 u59 59),Z6766,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩⟩,⟨⟨⟨Z179,Z3375,Z7082,Z179⟩,⟨Z927,Z4911,Z927,Z927⟩,⟨(R u96 Z1646 96),Z5508,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2388 112),Z6172,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z329,Z3594,Z7331,Z329⟩,⟨Z1103,Z5100,Z1103,Z1103⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5701,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2614 113),Z6362,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u3 Z517 3),Z3818,Z7568,(R u3 Z517 3)⟩,⟨(R u96 Z1229 96),Z5233,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2025 u99 99),(R Z5813 u120 120),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2831,(R Z6576 u99 99),Z2831,Z2831⟩⟩,⟨⟨Z690,Z4740,(R Z7735 u99 99),Z690⟩,⟨Z1486,Z5372,Z1486,Z1486⟩,⟨(R u48 Z2249 48),Z6006,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u57 Z3124 57),Z6817,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3436,Z7130,(R u65 Z227 65)⟩,⟨Z989,Z4988,Z989,Z989⟩,⟨Z1712,(R Z5555 u120 120),Z1712,Z1712⟩,⟨(R u112 Z2432 112),Z6232,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z357,Z3644,(R Z7380 u122 122),Z357⟩,⟨Z1134,Z5133,Z1134,Z1134⟩,⟨Z1930,Z5731,Z1930,Z1930⟩,⟨(R Z2677 u120 120),Z6410,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3863,(R Z7598 u99 99),(R (R Z564 u67 67) u73 73)⟩,⟨(R Z1330 u25 25),Z5263,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2061 112),(R Z5847 u120 120),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2865,Z6628,Z2865,Z2865⟩⟩,⟨⟨Z724,Z4769,(R Z7776 u99 99),Z724⟩,⟨(R u32 Z1521 32),Z5396,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2295,Z6044,Z2295,Z2295⟩,⟨Z3165,(R Z6860 u122 122),Z3165,Z3165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z3234 u59 59),Z6964,(R u65 Z64 65)⟩,⟨Z767,Z4850,Z767,Z767⟩,⟨(R u32 Z1576 32),Z5430,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2337,Z6104,Z2337,Z2337⟩⟩,⟨⟨Z281,Z3491,Z7223,Z281⟩,⟨Z1037,(R Z5053 u120 120),Z1037,Z1037⟩,⟨Z1770,Z5586,Z1770,Z1770⟩,⟨(R u112 Z2477 112),Z6292,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z403,Z3708,(R Z7457 u99 99),Z403⟩,⟨Z1167,Z5171,Z1167,Z1167⟩,⟨Z1962,Z5760,Z1962,Z1962⟩,⟨(R (R Z2756 u50 50) u53 53),Z6462,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z617,Z4172,Z7626,Z617⟩,⟨(R u89 Z1400 89),Z5305,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2156,Z5895,Z2156,Z2156⟩,⟨(R u123 Z3043 123),(R Z6708 u122 122),(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3320,(R Z7005 u99 99),(R u3 (R u1 Z103 1) 3)⟩,⟨(R (R Z904 u2 2) u17 17),Z4878,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1624,Z5479,Z1624,Z1624⟩,⟨(R u48 Z2360 48),Z6142,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z297,Z3525,(R Z7304 u122 122),Z297⟩,⟨Z1084,Z5071,Z1084,Z1084⟩,⟨Z1859,(R Z5649 u120 120),Z1859,Z1859⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6330,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z501,Z3760,(R Z7522 u99 99),Z501⟩,⟨Z1198,Z5211,Z1198,Z1198⟩,⟨Z1993,Z5788,Z1993,Z1993⟩,⟨Z2787,Z6540,Z2787,Z2787⟩⟩,⟨⟨Z664,Z4584,Z7660,Z664⟩,⟨(R u96 Z1446 96),Z5342,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2204,Z5976,Z2204,Z2204⟩,⟨(R u123 Z3088 123),(R Z6776 u122 122),(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩⟩,⟨⟨⟨Z184,Z3393,Z7097,Z184⟩,⟨(R Z934 u81 81),Z4927,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1650 96),Z5533,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2404 48),Z6188,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z340,Z3614,(R Z7340 u122 122),Z340⟩,⟨Z1116,Z5107,Z1116,Z1116⟩,⟨Z1900,Z5707,Z1900,Z1900⟩,⟨Z2646,Z6370,Z2646,Z2646⟩⟩,⟨⟨Z522,Z3825,Z7573,Z522⟩,⟨(R u96 Z1241 96),Z5240,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2029 u99 99),Z5823,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R Z2835 u120 120),(R Z6588 u99 99),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z695,Z4749,(R Z7740 u99 99),Z695⟩,⟨(R u89 Z1498 89),Z5377,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2260 48),Z6016,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3146,(R Z6826 u122 122),Z3146,Z3146⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3446,(R Z7139 u99 99),(R u65 Z237 65)⟩,⟨Z1005,Z5002,Z1005,Z1005⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5561,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2436 112),Z6242,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z366,Z3654,(R Z7396 u122 122),Z366⟩,⟨Z1140,Z5140,Z1140,Z1140⟩,⟨Z1937,Z5741,Z1937,Z1937⟩,⟨(R u113 Z2712 113),Z6418,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z580,Z3873,(R (R Z7602 u99 99) u122 122),Z580⟩,⟨(R u89 Z1338 89),Z5267,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2074 112),Z5855,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z6644 u122 122),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z738,(R Z4780 u120 120),(R Z7781 u99 99),Z738⟩,⟨(R u32 Z1532 32),(R Z5404 u120 120),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2311,Z6052,Z2311,Z2311⟩,⟨Z3177,Z6894,Z3177,Z3177⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3252,(R Z6968 u122 122),(R u65 Z68 65)⟩,⟨Z775,Z4857,Z775,Z775⟩,⟨(R u32 Z1580 32),Z5454,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2341,Z6114,Z2341,Z2341⟩⟩,⟨⟨Z285,Z3498,Z7237,Z285⟩,⟨Z1041,Z5059,Z1041,Z1041⟩,⟨Z1818,Z5618,Z1818,Z1818⟩,⟨(R u112 Z2481 112),Z6302,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z471,Z3721,Z7491,Z471⟩,⟨Z1178,Z5178,Z1178,Z1178⟩,⟨Z1969,Z5767,Z1969,Z1969⟩,⟨Z2769,Z6470,Z2769,Z2769⟩⟩,⟨⟨Z628,Z4276,(R Z7643 u99 99),Z628⟩,⟨(R u123 Z1406 123),Z5311,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2166,(R Z5942 u122 122),Z2166,Z2166⟩,⟨(R u123 (R Z3047 u121 121) 123),Z6724,(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3331,Z7017,(R u3 Z146 3)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4896,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1631 32),Z5485,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2364 48),Z6152,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨(R u3 Z305 3),Z3536,Z7322,(R u3 Z305 3)⟩,⟨(R Z1093 u81 81),Z5078,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1865 u99 99),(R Z5668 u120 120),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u113 Z2554 113),(R Z6338 u122 122),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z505,Z3764,(R Z7531 u99 99),Z505⟩,⟨(R u32 Z1209 32),Z5220,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2006,Z5794,Z2006,Z2006⟩,⟨Z2807,Z6556,Z2807,Z2807⟩⟩,⟨⟨(R Z669 u73 73),Z4656,Z7672,(R Z669 u73 73)⟩,⟨(R u96 Z1456 96),(R Z5359 u120 120),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2219,Z5984,Z2219,Z2219⟩,⟨Z3108,Z6806,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3399,Z7106,(R Z188 u67 67)⟩,⟨(R u3 Z953 3),Z4955,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u96 Z1654 96),Z5539,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2408 48),(R Z6200 u99 99),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R Z347 u67 67),Z3618,(R Z7363 u99 99),(R Z347 u67 67)⟩,⟨Z1124,Z5114,Z1124,Z1124⟩,⟨Z1912,Z5716,Z1912,Z1912⟩,⟨(R (R Z2652 u50 50) u51 51),Z6384,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z544,Z3830,(R Z7588 u99 99),Z544⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5248,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u48 Z2038 48),Z5830,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2839,(R Z6600 u99 99),Z2839,Z2839⟩⟩,⟨⟨Z705,Z4757,Z7753,Z705⟩,⟨(R u89 Z1504 89),Z5381,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2274 112),Z6028,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3153 u121 121),(R Z6848 u99 99),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩⟩,⟨⟨⟨Z247,Z3452,(R Z7144 u99 99),Z247⟩,⟨Z1018,Z5015,Z1018,Z1018⟩,⟨Z1751,Z5565,Z1751,Z1751⟩,⟨(R u48 Z2458 48),(R Z6258 u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z377,Z3661,Z7415,Z377⟩,⟨Z1144,(R Z5144 u120 120),Z1144,Z1144⟩,⟨Z1946,Z5745,Z1946,Z1946⟩,⟨(R u113 Z2719 113),Z6426,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z590,Z3877,Z7608,Z590⟩,⟨Z1350,Z5280,Z1350,Z1350⟩,⟨Z2110,(R Z5863 u120 120),Z2110,Z2110⟩,⟨(R u57 Z2953 57),(R Z6662 u122 122),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z742,Z4802,(R Z7787 u99 99),Z742⟩,⟨(R u96 Z1546 96),Z5411,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2315,Z6064,Z2315,Z2315⟩,⟨Z3184,(R Z6923 u99 99),Z3184,Z3184⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R u48 (R u32 Z3274 32) 48),Z6981,(R u3 (R u1 Z89 1) 3)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4862,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1601 96),Z5462,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2345,Z6122,Z2345,Z2345⟩⟩,⟨⟨Z289,Z3512,(R Z7259 u99 99),Z289⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5063,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1822,Z5630,Z1822,Z1822⟩,⟨(R u112 Z2485 112),(R Z6314 u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3738,Z7497,(R (R Z481 u2 2) u9 9)⟩,⟨Z1188,Z5186,Z1188,Z1188⟩,⟨Z1974,(R Z5775 u120 120),Z1974,Z1974⟩,⟨Z2779,Z6480,Z2779,Z2779⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4392,Z7651,(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1425 32),Z5330,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2177,Z5958,Z2177,Z2177⟩,⟨Z3066,(R Z6739 u99 99),Z3066,Z3066⟩⟩⟩,⟨⟨⟨Z159,Z3339,Z7060,Z159⟩,⟨Z923,Z4904,Z923,Z923⟩,⟨(R u32 Z1642 32),(R Z5503 u120 120),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2378 112),(R Z6160 u122 122),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z310,Z3572,Z7326,Z310⟩,⟨Z1098,Z5093,Z1098,Z1098⟩,⟨(R Z1869 u99 99),Z5686,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u113 Z2602 113),Z6350,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z509 u73 73),Z3811,(R Z7535 u99 99),(R Z509 u73 73)⟩,⟨(R u32 Z1216 32),Z5227,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2018,Z5809,Z2018,Z2018⟩,⟨(R (R Z2813 u51 51) u53 53),Z6568,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z677,(R Z4720 u120 120),(R Z7682 u122 122),Z677⟩,⟨Z1476,Z5368,Z1476,Z1476⟩,⟨(R u123 Z2234 123),(R Z5996 u99 99),(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3115,Z6812,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3418,Z7112,(R Z192 u67 67)⟩,⟨(R (R Z983 u67 67) u81 81),Z4969,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1658 96),Z5545,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2428 112),Z6216,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3633,(R (R Z7367 u99 99) u122 122),(R Z352 u67 67)⟩,⟨Z1128,Z5125,Z1128,Z1128⟩,⟨Z1922,Z5724,Z1922,Z1922⟩,⟨Z2670,Z6398,Z2670,Z2670⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3859,Z7593,(R (R Z559 u67 67) u73 73)⟩,⟨Z1307,Z5259,Z1307,Z1307⟩,⟨(R u48 Z2047 48),(R Z5834 u120 120),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2847,Z6612,Z2847,Z2847⟩⟩,⟨⟨Z719,Z4761,(R Z7770 u99 99),Z719⟩,⟨(R u89 Z1510 89),Z5392,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2281 112),Z6036,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3157 u121 121),(R Z6852 u99 99),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩⟩,⟨⟨⟨Z267,Z3458,(R Z7193 u99 99),Z267⟩,⟨Z1027,Z5022,Z1027,Z1027⟩,⟨Z1756,Z5574,Z1756,Z1756⟩,⟨(R u48 Z2466 48),Z6270,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z382,Z3668,Z7422,Z382⟩,⟨Z1148,Z5152,Z1148,Z1148⟩,⟨Z1953,(R Z5749 u120 120),Z1953,Z1953⟩,⟨(R u113 Z2726 113),Z6436,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z599,Z3881,Z7613,Z599⟩,⟨(R (R Z1383 u25 25) u59 59),(R Z5288 u120 120),(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R (R Z2135 u73 73) u121 121),Z5867,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2962,Z6676,Z2962,Z2962⟩⟩,⟨⟨Z747,Z4812,(R (R Z7795 u99 99) u122 122),Z747⟩,⟨(R u96 Z1556 96),Z5416,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2320,Z6072,Z2320,Z2320⟩,⟨(R Z3206 u122 122),Z6946,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3226,Z6961,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨Z763,Z4825,Z763,Z763⟩,⟨(R u32 Z1573 32),Z5426,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2332,(R Z6092 u122 122),Z2332,Z2332⟩⟩,⟨⟨Z275,Z3465,Z7220,Z275⟩,⟨Z1034,Z5035,Z1034,Z1034⟩,⟨Z1761,(R Z5582 u120 120),Z1761,Z1761⟩,⟨(R u112 Z2474 112),(R Z6282 u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z391,Z3679,(R Z7450 u122 122),Z391⟩,⟨Z1161,Z5164,Z1161,Z1161⟩,⟨Z1958,(R Z5757 u120 120),Z1958,Z1958⟩,⟨Z2750,Z6456,Z2750,Z2750⟩⟩,⟨⟨Z612,Z4096,(R Z7620 u122 122),Z612⟩,⟨(R u123 Z1396 123),Z5298,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨Z2151,Z5872,Z2151,Z2151⟩,⟨(R u123 Z3034 123),Z6698,(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R u112 (R u96 Z3306 96) 112),(R Z7002 u99 99),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u112 (R u96 Z823 96) 112),(R Z4872 u120 120),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1606 96),Z5476,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2350 48),(R Z6136 u99 99),(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z294,Z3521,Z7294,Z294⟩,⟨Z1076,Z5068,Z1076,Z1076⟩,⟨Z1856,Z5637,Z1856,Z1856⟩,⟨(R u113 Z2511 113),Z6324,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z498,Z3757,Z7505,Z498⟩,⟨Z1195,Z5198,Z1195,Z1195⟩,⟨Z1989,(R Z5784 u120 120),Z1989,Z1989⟩,⟨(R Z2784 u120 120),(R Z6534 u99 99),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z658,Z4536,(R Z7656 u99 99),Z658⟩,⟨(R u96 Z1440 96),Z5337,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2187 u122 122),Z5970,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3078,(R Z6770 u99 99),Z3078,Z3078⟩⟩⟩,⟨⟨⟨Z180,Z3378,(R Z7086 u99 99),Z180⟩,⟨(R Z930 u81 81),Z4914,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1647 96),Z5511,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2389 112),Z6174,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z334,Z3595,(R Z7334 u99 99),Z334⟩,⟨Z1104,Z5101,Z1104,Z1104⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z5702 u120 120),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u123 (R u113 Z2616 113) 123),Z6364,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨Z518,Z3820,(R Z7569 u99 99),Z518⟩,⟨(R u96 Z1232 96),Z5234,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2026 u99 99),Z5814,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨Z2832,(R Z6578 u99 99),Z2832,Z2832⟩⟩,⟨⟨Z692,Z4741,(R Z7736 u99 99),Z692⟩,⟨(R Z1488 u25 25),Z5373,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u48 Z2254 48),Z6008,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3133,(R Z6820 u99 99),Z3133,Z3133⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3437,Z7133,(R u65 Z231 65)⟩,⟨Z992,Z4989,Z992,Z992⟩,⟨Z1723,Z5557,Z1723,Z1723⟩,⟨(R u112 Z2433 112),Z6234,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z359,Z3645,Z7382,Z359⟩,⟨Z1137,Z5137,Z1137,Z1137⟩,⟨Z1931,Z5733,Z1931,Z1931⟩,⟨(R Z2679 u120 120),Z6412,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z565,Z3864,(R Z7599 u99 99),Z565⟩,⟨Z1333,(R Z5264 u120 120),Z1333,Z1333⟩,⟨(R u112 Z2065 112),(R Z5849 u120 120),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2866,Z6632,Z2866,Z2866⟩⟩,⟨⟨Z735,Z4773,(R Z7777 u99 99),Z735⟩,⟨(R u32 Z1522 32),(R Z5399 u120 120),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2305,Z6046,Z2305,Z2305⟩,⟨Z3167,Z6864,Z3167,Z3167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3235,Z6965,(R u65 Z65 65)⟩,⟨Z771,Z4851,Z771,Z771⟩,⟨(R u32 Z1577 32),Z5436,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2338,Z6106,Z2338,Z2338⟩⟩,⟨⟨Z282,Z3493,(R Z7224 u122 122),Z282⟩,⟨Z1038,Z5056,Z1038,Z1038⟩,⟨(R u3 Z1772 3),Z5597,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2478 112),Z6294,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z404,Z3710,(R (R Z7458 u99 99) u122 122),Z404⟩,⟨Z1168,Z5173,Z1168,Z1168⟩,⟨Z1963,(R Z5764 u120 120),Z1963,Z1963⟩,⟨(R (R Z2757 u50 50) u53 53),Z6464,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z618,Z4212,(R Z7627 u122 122),Z618⟩,⟨(R u123 (R u89 Z1401 89) 123),Z5306,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨Z2159,Z5930,Z2159,Z2159⟩,⟨(R u123 Z3044 123),Z6715,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3322,(R (R Z7006 u99 99) u122 122),(R u3 (R u1 Z104 1) 3)⟩,⟨(R (R Z905 u17 17) u50 50),Z4881,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1627 32),Z5480,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2361 48),Z6144,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z298,Z3528,Z7307,Z298⟩,⟨(R Z1089 u81 81),Z5072,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1860,Z5652,Z1860,Z1860⟩,⟨(R u113 Z2549 113),Z6332,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z502,Z3761,Z7524,Z502⟩,⟨Z1199,Z5213,Z1199,Z1199⟩,⟨Z1996,Z5791,Z1996,Z1996⟩,⟨Z2795,Z6546,Z2795,Z2795⟩⟩,⟨⟨(R Z665 u73 73),Z4588,(R Z7664 u122 122),(R Z665 u73 73)⟩,⟨(R u96 Z1450 96),Z5345,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2212 u59 59),Z5978,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R Z3104 u122 122),Z6796,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨Z185,Z3394,(R Z7098 u99 99),Z185⟩,⟨Z936,Z4932,Z936,Z936⟩,⟨(R u96 Z1651 96),Z5534,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2405 48),Z6194,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z341,Z3615,(R Z7353 u99 99),Z341⟩,⟨Z1119,Z5108,Z1119,Z1119⟩,⟨Z1901,Z5712,Z1901,Z1901⟩,⟨Z2647,Z6372,Z2647,Z2647⟩⟩,⟨⟨(R u3 Z529 3),Z3827,Z7574,(R u3 Z529 3)⟩,⟨(R u96 Z1244 96),Z5242,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2030,(R Z5824 u120 120),Z2030,Z2030⟩,⟨(R Z2836 u120 120),(R (R Z6590 u99 99) u122 122),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z697,Z4751,Z7741,Z697⟩,⟨(R u89 Z1499 89),(R Z5378 u120 120),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2261 48),(R Z6018 u122 122),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3147,(R Z6839 u99 99),Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3447,(R Z7140 u99 99),(R u65 Z238 65)⟩,⟨Z1010,Z5007,Z1010,Z1010⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z5562 u120 120),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2437 112),Z6244,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z372,Z3656,Z7404,Z372⟩,⟨Z1141,Z5141,Z1141,Z1141⟩,⟨Z1942,Z5742,Z1942,Z1942⟩,⟨(R u113 Z2713 113),Z6420,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z581,Z3874,(R Z7604 u99 99),Z581⟩,⟨(R u89 Z1339 89),Z5269,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2083,Z5856,Z2083,Z2083⟩,⟨(R u57 Z2947 57),Z6652,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z739,Z4782,(R Z7782 u99 99),Z739⟩,⟨(R u32 Z1533 32),(R Z5408 u120 120),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2312,Z6054,Z2312,Z2312⟩,⟨Z3180,Z6904,Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R u123 Z3255 123),Z6970,(R u65 Z69 65)⟩,⟨Z777,Z4858,Z777,Z777⟩,⟨(R u32 Z1582 32),Z5455,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2342,Z6116,Z2342,Z2342⟩⟩,⟨⟨Z286,Z3501,(R Z7248 u99 99),Z286⟩,⟨Z1042,Z5060,Z1042,Z1042⟩,⟨Z1819,(R Z5621 u120 120),Z1819,Z1819⟩,⟨(R u112 Z2482 112),Z6304,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z472,Z3724,(R Z7492 u99 99),Z472⟩,⟨Z1184,(R Z5183 u120 120),Z1184,Z1184⟩,⟨Z1970,(R Z5770 u120 120),Z1970,Z1970⟩,⟨Z2770,Z6472,Z2770,Z2770⟩⟩,⟨⟨Z634,Z4288,Z7645,Z634⟩,⟨Z1413,Z5312,Z1413,Z1413⟩,⟨Z2167,Z5950,Z2167,Z2167⟩,⟨(R u123 (R Z3048 u121 121) 123),Z6726,(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z3333,(R Z7028 u122 122),(R u3 Z148 3)⟩,⟨Z920,(R Z4900 u120 120),Z920,Z920⟩,⟨(R u32 Z1632 32),Z5486,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2375 112),Z6154,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R u3 Z306 3),Z3540,(R Z7323 u99 99),(R u3 Z306 3)⟩,⟨(R Z1094 u81 81),Z5083,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R Z1866 u99 99),Z5669,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u113 Z2555 113),(R Z6340 u122 122),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z506 u73 73),Z3794,(R Z7532 u99 99),(R Z506 u73 73)⟩,⟨(R u32 Z1210 32),Z5221,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2007,Z5795,Z2007,Z2007⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6558 u122 122),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R Z670 u73 73),Z4664,(R Z7675 u122 122),(R Z670 u73 73)⟩,⟨(R u96 Z1457 96),Z5360,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u123 Z2227 123),Z5990,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨Z3109,Z6808,Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3412,Z7108,(R Z189 u67 67)⟩,⟨(R (R Z958 u17 17) u51 51),Z4956,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1655 96),Z5540,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2410 48),Z6206,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R Z348 u67 67),Z3619,(R Z7364 u99 99),(R Z348 u67 67)⟩,⟨Z1125,Z5116,Z1125,Z1125⟩,⟨Z1918,Z5720,Z1918,Z1918⟩,⟨Z2664,Z6386,Z2664,Z2664⟩⟩,⟨⟨Z545,Z3831,Z7589,Z545⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5253,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2039 48),Z5831,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2841,Z6604,Z2841,Z2841⟩⟩,⟨⟨Z706,Z4758,(R Z7760 u122 122),Z706⟩,⟨(R u89 Z1505 89),(R Z5386 u120 120),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2275 112),Z6030,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3154 u121 121),(R Z6849 u99 99),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨Z261,Z3454,Z7153,Z261⟩,⟨Z1019,Z5016,Z1019,Z1019⟩,⟨Z1752,(R Z5568 u120 120),Z1752,Z1752⟩,⟨(R u48 Z2461 48),(R Z6260 u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z378,Z3663,Z7416,Z378⟩,⟨Z1145,Z5145,Z1145,Z1145⟩,⟨Z1948,Z5746,Z1948,Z1948⟩,⟨(R u113 Z2720 113),Z6428,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z591,Z3878,(R Z7609 u122 122),Z591⟩,⟨(R Z1359 u122 122),(R Z5281 u120 120),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R Z2130 u121 121),(R Z5864 u120 120),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u57 Z2956 57),(R Z6664 u122 122),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z743,Z4804,(R (R Z7788 u99 99) u122 122),Z743⟩,⟨(R u96 Z1547 96),(R Z5413 u120 120),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2317,(R Z6066 u99 99),Z2317,Z2317⟩,⟨Z3192,Z6926,Z3192,Z3192⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),(R u48 (R u32 Z3280 32) 48),(R Z6992 u99 99),(R u3 (R u1 Z90 1) 3)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4863,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1602 96),Z5463,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2346,Z6124,Z2346,Z2346⟩⟩,⟨⟨Z290,Z3514,(R Z7260 u99 99),Z290⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5064,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1828,Z5631,Z1828,Z1828⟩,⟨(R u112 Z2487 112),(R Z6316 u99 99),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3741,(R Z7498 u122 122),(R (R Z483 u2 2) u9 9)⟩,⟨Z1189,(R Z5189 u120 120),Z1189,Z1189⟩,⟨Z1976,Z5777,Z1976,Z1976⟩,⟨Z2780,(R Z6482 u122 122),Z2780,Z2780⟩⟩,⟨⟨Z647,Z4396,(R Z7652 u99 99),Z647⟩,⟨(R u32 Z1426 32),Z5332,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2183 u122 122),Z5960,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3067,Z6741,Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z160,Z3340,Z7061,Z160⟩,⟨Z924,Z4906,Z924,Z924⟩,⟨(R u96 Z1643 96),(R Z5504 u120 120),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2385 112),Z6166,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R u3 Z319 3),Z3579,Z7327,(R u3 Z319 3)⟩,⟨Z1099,Z5095,Z1099,Z1099⟩,⟨Z1870,Z5692,Z1870,Z1870⟩,⟨(R u123 (R u113 Z2603 113) 123),Z6352,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨(R Z510 u73 73),Z3813,(R (R Z7536 u99 99) u122 122),(R Z510 u73 73)⟩,⟨(R u32 Z1218 32),Z5229,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2019,Z5810,Z2019,Z2019⟩,⟨Z2827,(R Z6570 u99 99),Z2827,Z2827⟩⟩,⟨⟨Z678,Z4728,Z7684,Z678⟩,⟨Z1480,(R Z5369 u120 120),Z1480,Z1480⟩,⟨(R Z2237 u99 99),Z5998,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u57 Z3117 57),Z6813,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3420,(R Z7115 u122 122),(R u65 Z221 65)⟩,⟨(R (R Z985 u67 67) u81 81),Z4971,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5547 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2429 112),Z6220,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z353,Z3635,(R Z7369 u99 99),Z353⟩,⟨Z1130,Z5127,Z1130,Z1130⟩,⟨Z1923,Z5727,Z1923,Z1923⟩,⟨Z2674,Z6400,Z2674,Z2674⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3860,(R Z7594 u122 122),(R (R Z560 u67 67) u73 73)⟩,⟨Z1324,Z5260,Z1324,Z1324⟩,⟨(R u48 Z2048 48),Z5835,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2853,Z6616,Z2853,Z2853⟩⟩,⟨⟨Z720,Z4763,(R Z7772 u99 99),Z720⟩,⟨(R u89 Z1511 89),(R Z5393 u120 120),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2286 112),Z6038,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3158,(R (R Z6853 u99 99) u122 122),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3460,(R Z7206 u99 99),(R (R Z268 u2 2) u5 5)⟩,⟨Z1028,Z5024,Z1028,Z1028⟩,⟨Z1757,Z5576,Z1757,Z1757⟩,⟨(R u48 Z2469 48),Z6272,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z383,Z3670,Z7429,Z383⟩,⟨Z1152,Z5157,Z1152,Z1152⟩,⟨Z1954,Z5750,Z1954,Z1954⟩,⟨Z2731,(R Z6440 u122 122),Z2731,Z2731⟩⟩,⟨⟨Z600,Z3884,Z7614,Z600⟩,⟨(R (R Z1386 u25 25) u59 59),Z5290,(R (R Z1386 u25 25) u59 59),(R (R Z1386 u25 25) u59 59)⟩,⟨Z2136,Z5868,Z2136,Z2136⟩,⟨Z2965,(R Z6680 u122 122),Z2965,Z2965⟩⟩,⟨⟨Z748,Z4816,(R Z7816 u122 122),Z748⟩,⟨(R u96 Z1557 96),Z5417,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2326,Z6078,Z2326,Z2326⟩,⟨(R Z3207 u122 122),(R Z6950 u99 99),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43572 ok43572)
