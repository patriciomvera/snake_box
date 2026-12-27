import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s12957 : Store4 := (node (node (node (node (node (lf 155653) (lf 12685058221) (lf 3473729) (lf 1071946880663797772)) (node (lf 7674638256168252850312) (lf 1974481) (lf 7895909108658213191704) (lf 1125993376337838122)) (node (lf 1368103) (lf 1153043565163184288) (lf 9150422816960100646942) (lf 1368103)) (node (lf 8781505959783715618958) (lf 1711438235534573660) (lf 108862456250388) (lf 8781505959783715618958))) (node (node (lf 13355901063) (lf 1564861) (lf 3342675) (lf 891802895702867982)) (node (lf 47830836387863) (lf 122609976631495) (lf 9150404799263056248856) (lf 7305676356389798494246)) (node (lf 92919941079177) (lf 1966252) (lf 8043618184630142189620) (lf 92919941079177)) (node (lf 16308986037) (lf 1056893) (lf 765703206922960934) (lf 16308986037))) (node (node (lf 1155211) (lf 15503909063) (lf 3309947) (lf 16375906324)) (node (lf 2080612371) (lf 14967070931) (lf 8043555121041219354652) (lf 1126034060549767238)) (node (lf 102266259726474) (lf 16846348531) (lf 765700456466169864) (lf 102266259726474)) (node (lf 65424633159703) (lf 3449251) (lf 1126008769299300422) (lf 65424633159703))) (node (node (lf 1171471) (lf 1695823) (lf 8043483056850111528976) (lf 1125990076863430678)) (node (lf 6375596055) (lf 8523603999) (lf 7895963155152276619294) (lf 6375596055)) (node (lf 61026049810471) (lf 13872528070710259286072) (lf 1125988426924900364) (lf 61026049810471)) (node (lf 12416524441) (lf 3277083) (lf 1125990075923906568) (lf 12416524441)))) (node (node (node (lf 1204363) (lf 16980091037) (lf 3162439) (lf 6272640659568023879692)) (node (lf 172051) (lf 185823505571858) (lf 6641539518842936737816) (lf 1107994370991112262)) (node (lf 161631833489447) (lf 16040911047) (lf 981871586225782814) (lf 161631833489447)) (node (lf 7583703057) (lf 16980599029) (lf 135250735710228) (lf 7583703057))) (node (node (lf 11342585993) (lf 1548465) (lf 3514795) (lf 1107975677817045006)) (node (lf 10256777044239291965458) (lf 135804116066455) (lf 6346391615862070296604) (lf 7748524314949199642662)) (node (lf 101716168319113) (lf 1648379043718479918) (lf 981886979388571706) (lf 101716168319113)) (node (lf 133053390700724) (lf 2105593) (lf 134151559979046) (lf 133053390700724))) (node (node (lf 15944059559941) (lf 1712327) (lf 3416479) (lf 891803990382395412)) (node (lf 6107389981) (lf 6241869901) (lf 837755297698627612) (lf 6107389981)) (node (lf 97318390292645) (lf 2056435) (lf 1125988426656464904) (lf 97318390292645)) (node (lf 16577454263) (lf 3211529) (lf 135256306098294) (lf 16577454263))) (node (node (lf 43433863667727) (lf 14966972615) (lf 711647911062257680) (lf 765703207124287526)) (node (lf 999903581619609742) (lf 14967070879) (lf 6862972508620426952734) (lf 999903581619609742)) (node (lf 131403519221931) (lf 69827377979483) (lf 747686058359308302) (lf 131403519221931)) (node (lf 16845873339) (lf 3309863) (lf 9076545756577952743432) (lf 16845873339)))) (node (node (node (lf 1409392645) (lf 8523341855) (lf 3293511) (lf 9076563773175485513740)) (node (lf 679955) (lf 2007251) (lf 8855148807692109463576) (lf 1108000968060878930)) (node (lf 819750800968704134) (lf 15503777959) (lf 8855419026968287068190) (lf 819750800968704134)) (node (lf 16174686383) (lf 69827243729007) (lf 134151224344598) (lf 16174686383))) (node (node (lf 1006739467) (lf 1450145) (lf 3482023) (lf 1099009160492466190)) (node (lf 7896026205551489900690) (lf 1108007568553853078) (lf 7600770212876601507868) (lf 1098993768940060710)) (node (lf 828759099802157192) (lf 132507191861423) (lf 9298140900131284402234) (lf 828759099802157192)) (node (lf 1482805) (lf 3219847) (lf 945849391041364010) (lf 1482805))) (node (node (lf 42334217707533) (lf 14698537099) (lf 3539325) (lf 1107978974740693012)) (node (lf 10404369013426366857226) (lf 8389369885) (lf 9297996768450533867548) (lf 10404369013426366857226)) (node (lf 12684992683) (lf 2023543) (lf 90170759151628) (lf 12684992683)) (node (lf 9076653869361651826838) (lf 3293455) (lf 738668413341253640) (lf 9076653869361651826838))) (node (node (lf 6420178585566483398790) (lf 14966972559) (lf 7600833256674315042832) (lf 134151560003622)) (node (lf 1319071) (lf 17114587343) (lf 8855256897381701435422) (lf 1319071)) (node (lf 131403384971431) (lf 1702428837122097210) (lf 1071945231530573838) (lf 131403384971431)) (node (lf 1126004373065261226) (lf 3260715) (lf 9224011624975863758860) (lf 1126004373065261226)))) (node (node (node (lf 10134610055) (lf 17114325175) (lf 3195219) (lf 90169483100174)) (node (lf 15944596496389) (lf 65426781003847) (lf 7895990173451506008088) (lf 1126030759733182574)) (node (lf 1035927981531652230) (lf 8121098281) (lf 7896026211044618059816) (lf 1035927981531652230)) (node (lf 11879653521) (lf 9445881521099733975230) (lf 16375906465) (lf 11879653521))) (node (node (lf 2885804043) (lf 21878194247) (lf 3424633) (lf 93469494558740)) (node (lf 13745439023113) (lf 8255168603) (lf 9150296715071022415900) (lf 1126034058402283558)) (node (lf 102816082665643) (lf 1153054011731607728) (lf 88519813005320) (lf 102816082665643)) (node (lf 16443220149) (lf 3318163) (lf 945864784204152902) (lf 16443220149))) (node (node (lf 774704907479523466) (lf 1785994) (lf 5829873768000938803216) (lf 891802896239738902)) (node (lf 6241361933) (lf 16980353181) (lf 9150566931048665137180) (lf 6241361933)) (node (lf 11611185293) (lf 9372063017957968363702) (lf 945844441829752844) (lf 11611185293)) (node (lf 12416639129) (lf 3326231) (lf 765702105733611528) (lf 12416639129))) (node (node (lf 82209907429036952849072140) (lf 5436448785) (lf 7896044212248988041232) (lf 945849391242690602)) (node (lf 99517413531813) (lf 1826977) (lf 7600896314765679738910) (lf 99517413531813)) (node (lf 7010555477762724118670) (lf 1144052860663513274) (lf 11007172628) (lf 7010555477762724118670)) (node (lf 4094074909) (lf 3457325) (lf 747687707492532236) (lf 4094074909))))) (node (node (node (node (lf 141838208024580) (lf 16980091061) (lf 3506497) (lf 134151425589260)) (node (lf 7674638256168252833928) (lf 1712273) (lf 8043483061248158040088) (lf 945864784405479494)) (node (lf 30239724216359) (lf 1990887) (lf 9297996769550045495326) (lf 30239724216359)) (node (lf 8781505959233624260750) (lf 1711438235534573628) (lf 115459526115348) (lf 8781505959233624260750))) (node (node (lf 13356032135) (lf 1564857) (lf 3318163) (lf 945846091231412238)) (node (lf 47832447000599) (lf 135804116164807) (lf 8043618169236979400728) (lf 7748398214159633039398)) (node (lf 97318121824393) (lf 2064556) (lf 8855401025763917086774) (lf 97318121824393)) (node (lf 16308986039) (lf 1056889) (lf 891803996489564198) (lf 16308986039))) (node (node (lf 11476787339) (lf 15503777927) (lf 3342715) (lf 135250937036820)) (node (lf 3959676957) (lf 16846151899) (lf 783712102170083356) (lf 1126034061355073618)) (node (lf 1417261) (lf 16577880275) (lf 891801246032773128) (lf 1417261)) (node (lf 12416639143) (lf 3514795) (lf 1071972170840522834) (lf 12416639143))) (node (node (lf 25840603766799) (lf 61028197523471) (lf 6346391609265000529936) (lf 7305658333195195957270)) (node (lf 6375596047) (lf 14967070935) (lf 6862963501421172195358) (lf 6375596047)) (node (lf 61026049810447) (lf 140754200477880) (lf 88520215658510) (lf 61026049810447)) (node (lf 1531963) (lf 3293467) (lf 6272640657369000624136) (lf 1531963)))) (node (node (node (lf 9799024774) (lf 4228341791) (lf 3211591) (lf 7305658327697637818380)) (node (lf 5570207763) (lf 1522266157846519826) (lf 6862900447727854010392) (lf 1126008769500627014)) (node (lf 161631833538599) (lf 16040911015) (lf 8043708244528061857822) (lf 161631833538599)) (node (lf 11879702701) (lf 16980599005) (lf 90170759233558) (lf 11879702701))) (node (node (lf 11342651529) (lf 1548449) (lf 3539297) (lf 1125990076326559758)) (node (lf 118209782145159) (lf 1108007568553951430) (lf 6420178592157042720796) (lf 1098987171870195750)) (node (lf 6789194545579406164104) (lf 132507192058063) (lf 1135009369000869946) (lf 6789194545579406164104)) (node (lf 133053122248850) (lf 2105585) (lf 1107976778603741222) (lf 133053122248850))) (node (node (lf 42332338626565) (lf 1630345) (lf 3441021) (lf 945847186716147732)) (node (lf 6107389983) (lf 8389369947) (lf 8043618171436002656284) (lf 6107389983)) (node (lf 103915460059301) (lf 1990867) (lf 725157614727577612) (lf 103915460059301)) (node (lf 12282290327) (lf 3293449) (lf 137455329353850) (lf 12282290327))) (node (node (lf 9961448981879765196810) (lf 16040714439) (lf 7895918111459421437968) (lf 891803996690890790)) (node (lf 1318945) (lf 14967038159) (lf 7895990176750040891422) (lf 1318945)) (node (lf 97318524477583) (lf 69827377979451) (lf 765700456868823054) (lf 97318524477583)) (node (lf 12819325099) (lf 3326247) (lf 738668413609689100) (lf 12819325099)))) (node (node (node (lf 9597689991) (lf 12819325111) (lf 3342663) (lf 1098987170125365260)) (node (lf 1237139) (lf 2007261) (lf 9371657641756916432920) (lf 1126015366570393682)) (node (lf 1035927981531660455) (lf 1108016365720617126) (lf 9150566932148176764958) (lf 1035927981531660455)) (node (lf 11879686313) (lf 115457138711704186097745982) (lf 91270472278054) (lf 11879686313))) (node (node (lf 106507) (lf 9445588753034933305504) (lf 3252619) (lf 1108019658282156046)) (node (lf 7896026202252887867526) (lf 8120901657) (lf 7895918118056491204636) (lf 9076743931454231822374)) (node (lf 1342097980676988938) (lf 131407143362735) (lf 9371927876426256826426) (lf 1342097980676988938)) (node (lf 12416622757) (lf 3227907) (lf 1071950180607967274) (lf 12416622757))) (node (node (lf 42333143932933) (lf 1786062) (lf 3359103) (lf 137455329034260)) (node (lf 10404369013426501074954) (lf 1810651) (lf 9371783744745506291740) (lf 10404369013426501074954)) (node (lf 11611234445) (lf 69827109511255) (lf 747686058225090572) (lf 11611234445)) (node (lf 8120639513) (lf 3490065) (lf 90169080446984) (lf 8120639513))) (node (node (lf 7600770206283894702214) (lf 16040714383) (lf 783705505100316688) (lf 1107976778805067814)) (node (lf 1319069) (lf 14966972575) (lf 9150404802561591132190) (lf 1319069)) (node (lf 131404458746027) (lf 1702429936633724986) (lf 1107974028549603342) (lf 131404458746027)) (node (lf 4094124077) (lf 3309867) (lf 90169348882444) (lf 4094124077)))) (node (node (node (lf 11208351879) (lf 12819226783) (lf 3227987) (lf 738672811790483470)) (node (lf 29139004465157) (lf 47834326425623) (lf 7896017195049270280216) (lf 135256306122870)) (node (lf 1384489) (lf 16980517037) (lf 783720898263105580) (lf 1384489)) (node (lf 16174686377) (lf 9445881521099197104318) (lf 135250937389174) (lf 16174686377))) (node (node (lf 352267) (lf 179226167328839) (lf 3187075) (lf 108862657576980)) (node (lf 84628054252200188107210772) (lf 8255135827) (lf 9297870667660967264284) (lf 1098987172138631210)) (node (lf 102266259734699) (lf 16577896691) (lf 725162012505718792) (lf 102266259734699)) (node (lf 16443154597) (lf 3326211) (lf 1071965573770756166) (lf 16443154597))) (node (node (lf 85771571798154) (lf 14631420042) (lf 6420169578360718196752) (lf 1071946881334886422)) (node (lf 120958896832669) (lf 8523604059) (lf 9298140883638609985564) (lf 120958896832669)) (node (lf 6936768500368374268044) (lf 9372063017957968232630) (lf 1157540562351046668) (lf 6936768500368374268044)) (node (lf 12416622761) (lf 3490073) (lf 891802895300214792) (lf 12416622761))) (node (node (lf 79724190736521) (lf 7583965201) (lf 8043618164838932889616) (lf 1071950180809293866)) (node (lf 11544101029) (lf 1810641) (lf 7896044219945569435678) (lf 11544101029)) (node (lf 8781505959783715651750) (lf 1135045111048782010) (lf 91270269943828) (lf 8781505959783715651750)) (node (lf 8389107741) (lf 3350935) (lf 765702106002046988) (lf 8389107741))))) (node (node (node (node (lf 1138823) (lf 12684992669) (lf 3522881) (lf 1107975677682827276)) (node (lf 1204243) (lf 1728595) (lf 6198817661073102192664) (lf 1071965573972082758)) (node (lf 1324087980348211239) (lf 1982694) (lf 9371783745845017919518) (lf 1324087980348211239)) (node (lf 3288719377) (lf 14020102025499227422780) (lf 130852689133588) (lf 3288719377))) (node (node (lf 1122313) (lf 1564849) (lf 3408225) (lf 1071946880798015502)) (node (lf 47832447049751) (lf 118211661586583) (lf 8855401009271242670104) (lf 1098971778707177510)) (node (lf 101716168335497) (lf 1957999) (lf 9150548930943806783542) (lf 101716168335497)) (node (lf 16308953235) (lf 2105599) (lf 945847192018108454) (lf 16308953235))) (node (node (lf 1171595) (lf 127008023044231) (lf 3375485) (lf 137449960325140)) (node (lf 6107160605) (lf 16846119123) (lf 7600842270470639566876) (lf 1126035163148402806)) (node (lf 11068316686594672508940) (lf 2023667) (lf 945844441561317384) (lf 11068316686594672508940)) (node (lf 12416639127) (lf 3547567) (lf 1108000967859552338) (lf 12416639127))) (node (node (lf 43432789811215) (lf 16040730831) (lf 6420178585559972954128) (lf 7748380190965030502422)) (node (lf 6375858207) (lf 14967070927) (lf 8043555122140730982430) (lf 6375858207)) (node (lf 61026049777679) (lf 140754200461496) (lf 725162012908371982) (lf 61026049777679)) (node (lf 8254873643) (lf 3211559) (lf 7305658325498614562824) (lf 8254873643)))) (node (node (node (lf 872488965) (lf 8523341883) (lf 3227975) (lf 7748380185467472363532)) (node (lf 188435) (lf 1089990970954113170) (lf 7895918115857467949080) (lf 1071972171041849426)) (node (lf 100617059360903) (lf 16577781959) (lf 8855401012569777553438) (lf 100617059360903)) (node (lf 11879702697) (lf 9445872513900345000124) (lf 747686058896179222) (lf 11879702697))) (node (node (lf 756688309946753158) (lf 1515697) (lf 3244399) (lf 6272640660667535507470)) (node (lf 6715326495144419672198) (lf 999917328870719638) (lf 6862900449926877265948) (lf 9076689888258703278118)) (node (lf 828759099802173604) (lf 140203907735759) (lf 8855419042361449857082) (lf 828759099802173604)) (node (lf 133053390684306) (lf 3162371) (lf 1125991177113255974) (lf 133053390684306))) (node (node (lf 24740957921293) (lf 1712265) (lf 3473789) (lf 891806189405683732)) (node (lf 10404224882845128212490) (lf 6241869853) (lf 8855274910680699322396) (lf 10404224882845128212490)) (node (lf 95119232770189) (lf 16712114357) (lf 88520081440780) (lf 95119232770189)) (node (lf 16577388711) (lf 3178765) (lf 1126035157578367094) (lf 16577388711))) (node (node (lf 9961593105863934074890) (lf 13893165199) (lf 8043492064049366286352) (lf 945847192219435046)) (node (lf 270361) (lf 17114587351) (lf 8043564129339985739806) (lf 270361)) (node (lf 105015105904807) (lf 68727731871803) (lf 891801246435426318) (lf 105015105904807)) (node (lf 16845889723) (lf 3195179) (lf 6272532573176966791180) (lf 16845889723)))) (node (node (node (lf 10134560903) (lf 12819325103) (lf 3391821) (lf 1099009160358248460)) (node (lf 14161207443) (lf 16376365266) (lf 6715371531134182948888) (lf 134156391841902)) (node (lf 1035923583082487942) (lf 991345) (lf 9298140884738121613342) (lf 1035923583082487942)) (node (lf 11879686289) (lf 140204578889967) (lf 108862658322502) (lf 11879686289))) (node (node (lf 2885787659) (lf 1630279) (lf 3277175) (lf 90170019987476)) (node (lf 7896026205551489900678) (lf 1794139) (lf 8043492070646436053020) (lf 1099009162103078950)) (node (lf 1342104577746755594) (lf 1144045712428351662) (lf 725156514947497992) (lf 1342104577746755594)) (node (lf 16443187381) (lf 3260675) (lf 134151828414506) (lf 16443187381))) (node (node (lf 42334217805837) (lf 14631420042) (lf 3383707) (lf 747687708163620886)) (node (lf 1946329101) (lf 14832853149) (lf 981870486714155036) (lf 1946329101)) (node (lf 11879686309) (lf 1684415537855774774) (lf 765700456734605324) (lf 11879686309)) (node (lf 12416639157) (lf 3178773) (lf 747672307484491784) (lf 12416639157))) (node (node (lf 7600842271574514024582) (lf 8781650092566125265038) (lf 7895990169053459496976) (lf 1125991177314582566)) (node (lf 1319065) (lf 106390194915959185433296928) (lf 9371765731446508404766) (lf 1319065)) (node (lf 131403384971407) (lf 139105067032763) (lf 1125988427059118094) (lf 131403384971407)) (node (lf 4094124061) (lf 3326251) (lf 747674506507747340) (lf 4094124061)))) (node (node (node (lf 13355835527) (lf 17114325167) (lf 3277139) (lf 747687707626749966)) (node (lf 10182836931262867980292) (lf 65426781003799) (lf 7896026202248525037592) (lf 137455329378426)) (node (lf 2751782921) (lf 2064624) (lf 8043618180232095678508) (lf 2751782921)) (node (lf 12550856885) (lf 9445881518900173848766) (lf 137449960644730) (lf 12550856885))) (node (node (lf 9597722763) (lf 14430101703) (lf 3219847) (lf 115459727441940)) (node (lf 101165808427158) (lf 14832853203) (lf 9371657643955939688476) (lf 1098993769208496170)) (node (lf 95669055742090) (lf 16846332147) (lf 90170759118856) (lf 95669055742090)) (node (lf 1098981675520925860) (lf 3350935) (lf 134153707462726) (lf 1098981675520925860))) (node (node (lf 94567664820362) (lf 182525104881741) (lf 6862891436130552741904) (lf 134151425671190)) (node (lf 1302559) (lf 6376087583) (lf 9371927859933582409756) (lf 1302559)) (node (lf 1433647) (lf 9150697582724241866934) (lf 134151224262668) (lf 1433647)) (node (lf 12416622745) (lf 3162395) (lf 945846090828759048) (lf 12416622745))) (node (node (lf 7674566190327676371080) (lf 1712335) (lf 927820693310636048) (lf 134151828439082)) (node (lf 12080971941) (lf 1810593) (lf 8043618172535514284062) (lf 12080971941)) (node (lf 8781442908838841073806) (lf 1144052310303523002) (lf 141298384551956) (lf 8781442908838841073806)) (node (lf 12685107381) (lf 3375425) (lf 891802895568650252) (lf 12685107381))))) (node (node (node (node (lf 1204359) (lf 16980091053) (lf 3547567) (lf 1125990076192342028)) (node (lf 1543675923) (lf 185823237136402) (lf 6420178589958019465240) (lf 134153707487302)) (node (lf 161631296618535) (lf 16577847527) (lf 927828389892030494) (lf 161631296618535)) (node (lf 3288702993) (lf 1711438235534327868) (lf 16375881748) (lf 3288702993))) (node (node (lf 1188972292932182020) (lf 1564833) (lf 3490145) (lf 134151425605646)) (node (lf 10256777044238889312274) (lf 135804116164759) (lf 9371909843336049639448) (lf 9076563787469136674854)) (node (lf 97318121808009) (lf 69826572574767) (lf 9371909859828724056118) (lf 97318121808009)) (node (lf 102266796671122) (lf 2105597) (lf 1071947981584711718) (lf 102266796671122))) (node (node (lf 1400971) (lf 1035945575865442438) (lf 3391869) (lf 765703198936973332)) (node (lf 3959660563) (lf 1126021967399051474) (lf 7896026204447548293148) (lf 3959660563)) (node (lf 1351112876781576204) (lf 16846315731) (lf 1107974028146950152) (lf 1351112876781576204)) (node (lf 12819292327) (lf 3178761) (lf 1108016361022341230) (lf 12819292327))) (node (node (lf 43433863553039) (lf 14027448463) (lf 6862900443329807499280) (lf 9076545764274534137878)) (node (lf 999887088878010510) (lf 17114587355) (lf 6715398556030482104350) (lf 999887088878010510)) (node (lf 97318524510375) (lf 2056315) (lf 90170759168014) (lf 97318524510375)) (node (lf 12685107371) (lf 3227943) (lf 1098969577670623240) (lf 12685107371)))) (node (node (node (lf 1409359877) (lf 8523341871) (lf 3260743) (lf 9076545758776975998988)) (node (lf 5570224147) (lf 1810643) (lf 8043492068447412797464) (lf 134154512793682)) (node (lf 127005875364007) (lf 16577781927) (lf 9371909846634584522782) (lf 127005875364007)) (node (lf 11879702673) (lf 2089087) (lf 891801246972297238) (lf 11879702673))) (node (node (lf 1138699) (lf 1515681) (lf 3285391) (lf 1098987170259582990)) (node (lf 7895918115861830975622) (lf 1108007568553951382) (lf 711654508132024348) (lf 9224263840848648126502)) (node (lf 828759099802173576) (lf 140203907735727) (lf 9150566947541339553850) (lf 828759099802173576)) (node (lf 133053390700690) (lf 3195139) (lf 891806195512819754) (lf 133053390700690))) (node (node (lf 42333143965709) (lf 13960265864) (lf 3506557) (lf 1071950177184858132)) (node (lf 10404368998033204068362) (lf 8389369933) (lf 9150422815860589019164) (lf 10404368998033204068362)) (node (lf 11611234469) (lf 16980549813) (lf 725162012774154252) (lf 11611234469)) (node (lf 16577388695) (lf 3244303) (lf 738667313829609480) (lf 16577388695))) (node (node (lf 9961593105864873598986) (lf 16040845519) (lf 6420241635954756255760) (lf 1071947981786038310)) (node (lf 270353) (lf 14967038111) (lf 7896017198347805163550) (lf 270353)) (node (lf 96218744414351) (lf 69827243499579) (lf 945844441963970574) (lf 96218744414351)) (node (lf 16845856939) (lf 3244331) (lf 1098956383799328780) (lf 16845856939)))) (node (node (node (lf 11208302727) (lf 12819292335) (lf 3457357) (lf 1108019658147938316)) (node (lf 1728659) (lf 1761367) (lf 7895963151853741735960) (lf 1108016361223667822)) (node (lf 1035927981128999046) (lf 991273) (lf 9371927861033094037534) (lf 1035927981128999046)) (node (lf 16174686381) (lf 9445881521099734106334) (lf 115459728089170) (lf 16174686381))) (node (node (lf 122891) (lf 21878128711) (lf 3309943) (lf 91270471270420)) (node (lf 7896026205551422750854) (lf 8255152219) (lf 8855148809891132719132) (lf 1108019659892768806)) (node (lf 1342104577880973322) (lf 1974385) (lf 725157614459142152) (lf 1342104577880973322)) (node (lf 12685058213) (lf 3293443) (lf 1107978977626996778) (lf 12685058213))) (node (node (lf 80999653353768227677749252) (lf 1687690) (lf 7895891089861657165840) (lf 765702106673135638)) (node (lf 6241361941) (lf 2072797) (lf 8855419025868775440412) (lf 6241361941)) (node (lf 12684992677) (lf 135805189939383) (lf 891801246301208588) (lf 12684992677)) (node (lf 12416639145) (lf 3277079) (lf 747687707224096776) (lf 12416639145))) (node (node (lf 9346855575561) (lf 5436465169) (lf 7896026197850478526480) (lf 891806195714146346)) (node (lf 1319057) (lf 1827025) (lf 837756397210255390) (lf 1319057)) (node (lf 131403384938639) (lf 140204578660539) (lf 88520752545812) (lf 131403384938639)) (node (lf 8389107771) (lf 3391789) (lf 738672811656265740) (lf 8389107771)))) (node (node (node (lf 11208417415) (lf 96718788214909369626001440) (lf 3293523) (lf 765702106136264718)) (node (lf 30238650343447) (lf 65426780905495) (lf 8855256894083166552088) (lf 1126035157779693686)) (node (lf 101716168335525) (lf 16913399980) (lf 7896044228741662457902) (lf 101716168335525)) (node (lf 12550840467) (lf 1056895) (lf 141304022728826) (lf 12550840467))) (node (node (lf 11476770955) (lf 15503843527) (lf 3244411) (lf 130852890460180)) (node (lf 101165808427144) (lf 16846135515) (lf 8043537106642709839900) (lf 1098993771087544390)) (node (lf 102266125508746) (lf 2007283) (lf 747686057956655112) (lf 102266125508746)) (node (lf 1499191) (lf 3416479) (lf 1107994370789785670) (lf 1499191))) (node (node (lf 94568470151309) (lf 1495245659191222284) (lf 7600761199080276983824) (lf 1107975678353915926)) (node (lf 2080563215) (lf 8523604047) (lf 6715371534432717832222) (lf 2080563215)) (node (lf 25841409253391) (lf 9372063017957162926262) (lf 1107974028415385612) (lf 25841409253391)) (node (lf 16711622837) (lf 3244315) (lf 1071946880395362312) (lf 16711622837))) (node (node (lf 7674638256168252850316) (lf 16174948559) (lf 6862891440528599253016) (lf 1107978977828323370)) (node (lf 12081004709) (lf 1712289) (lf 8855274911780210950174) (lf 12081004709)) (node (lf 8781505959783715651726) (lf 2072701) (lf 93469293232148) (lf 8781505959783715651726)) (node (lf 12685107373) (lf 3408193) (lf 945846091097194508) (lf 12685107373))))))
set_option maxRecDepth 524288 in
private def p12957 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1d223b8c0470ec21dbe1af82588edb053c191418f85de063a3b5c0050ed304fc09e80fb01fe1d9c0fe8215031a08ca3b3c0ff03b603ea094c12901f91d96140833882ef006c185817702310aa615480b28ec7008c123471782961c5a3b0c04704ad112618884488ebf0b141a3475d808e0c440118749022a04f410981ff83ae064e0c981ff04651d6e140824e82df006c0b7453b8b1614ec1d3c0f701ea005c1d3475981aa15ea3a7c0f101ea1d3a1d3c121005905be0b780708663080c1d3419184fe0cc40c883388eaf0bbc0734755869206b2102c20501b502d60228258816302c400380b48dbf0d0438142018dbe0802299c6df0a650d7e36f835e86031b7c18042338dbe08ca3a9c2b504c2096a3a8c7510a29134606284d0890312cc04f848089cb135428480c30a51138e25484e50192138a28cc1e5026d137e26f8519014212523a8c5310186136a3a7c1cb01591d3601181168a0b0da4282474b808e04fa3a4c04702811d1e09080fa8e8b103411b473584c214aa399c0df00dd0fd61fa81368e63059408344f1888e0bd224fc49f014213c22adc04104ad1566022800a8893008c08c421b82fa05fc011818d022d063e10d80e88107102c11b407580ea01cc0c78082814f0a7405340b9828602e2067c3b5075e033a100c201031608ca21ec55b0ab208ca1d8c349036e0ec2218c1bb01f90fee04483fa8153023c14e81c1015110be14c8238884b076c0974423837606aa20bc097035d029e04380a685cf0dec1bc821905cd105604b81ac868f0d1c1464407883a0a1a201c15f021510060f1873487f700441dc43f986921c2a1ebc15f026502e608d80fa814f02e400780a707ae0ed21d8c1e903590e861a48093039606ba1cfc3b107490e4e04981ae85170d54145838f056a0df21c2c3a107090e0e1cf839286c30e8c1b040ed87420e0a05dc0ed01750e1e1d0838687030e841c043a987f60ea21ecc3fb07b10f8e21183e28797108c1e543e18862105a1e4c43107f10eee2248414875f10bc1f043ad887a0f2217ac42505e9087e201821e8757100410f4003875a000a1d4c3bb00050e961d7800285cf0e9417343a7874e1cc203fc0f700fd03be07b873280f303bc03c408381ee020a03ec0f700f9020607b808086730eac19c40bf81ea02fa05ec0f501790d961d48364873b0e941ce436387520d8a074c0f101d10e6e1d2839a87330e941cc4397874a0e5a1c6c3a707191016023825a878b087c17a83c508090ff61fe821e8307087c203840480f70074123403d807a01ec02e417d82fa08940c14195806e06523a1c3470609110e00f84428e83098c37643b5876a000a036c07700d91cfe15d82888e7b0aec14543d188460f4239dc2bb0d8d0ece1d980028e7304740844435885e10d239bc06700d211aa219c15f00721b521f6c23b0d9a0fb2216c43308590dce1c883728dcb00cc37243b780060edc1f44443839602da21fc373087e0a2a1fac3f506e60fec2214735837e06ba379c23b0817000c205843d075d1b6628c83190a4914ae379810a88fb06fc085447386d20dbc29543cf88e611f40348468832b023406f806f00061b641e7407f832a01fa173c2e707391cce141807e8e630d3c16b838c8def025c146438583f60e12299c2eb04fa0c0226ec31106120602269c01900e110a600186f701990956020825487d70fac08443d388520f4a03cc18904f601e2152c2a5015d12f629984dd09a6032c25e45338e62141406285328e6303240618516826b079409a472180261c82397c09700151cb6023800a8e57010400543db88520f6a392c0450e491ca6009824e8e4f048407e47258036002a391c09300151b8e04986e2888f112422347218086002a378c28b083b000c20e842f07691156184824688770fbc20d43c788760f1a1f5c3eb0de208e221cc15901f5036e07980da88570d240d54427867a0c121dfc15f077d0d7e13e82e505a60c02073c0f101cd0d6e1ad830306bd0f161e2842a87830f0421c43c38786109c17a445388aa114a38fc0d30e3b106c1efc43307bd1c6e0f681c70e330d240d74717836e03fa07cc193040203e40ad459f8b3a167c119471586820c12389c311060915f62bd857d0465121607880f509090fc61f0842f07e11c4618586e68e1f0f8c21184408e1b01bc384840c8deb0a6c37a470b86120c12384c433079d1c1e0ae87008e0b0d14381c30706091c060f781408daf056407f443f883610cc21f414d807e053402c43ff868a0c121fbc04100b50efe37e86d707d9051e10f83ff077e0fdc0a3435d860e0d721ebc42f07ad1bfe15d86ea8ddf1bbc11b44118846104237ec03902be04da37dc08900221be637280030def1b641ef46e581121b9237ac28b083310641d8c3b1081608e21dcc003076f0ee41db43bd877a0faa379c3eb04761bc61de84128ddf104421183e88ddb0a2c374c6e904751bae14c823b0d8e1ba6205843d08311b9e1a4830487bb0f741eac43b07a91b9606a80d08dc70054005441f8846107a370c42f08391b7e1d583a706391b760b2810a8db7022404ec0d5002202721e6c43b07991b6621983b28daf0f9408346d5828604ca369c0930032002a368c03d00151b3e1f981368d9b10f420543ef88660fba365c3ed07cb10f41f246c98076058409b46c781220a2a1acc30f06b1) (ReplayFast.packedGroup 6 0x8ea12fc29b047109760b8811883bf077c1b2421f811e0a6c3764113839a044a109c2130465084610982150891083e10784ef013e126a107c0a501461222106c097039a06aa105c6c70ea608ea0fdc097035507e60f286c883ef0b4c12c41f5858e01e20f9c41d0511075e020878a81df048407741d381220dea0c8c76f04ad018619280608313075c3bc41878eba11220c2c34b0ded060e0a7876a82df024c3a74147808605ba062c093018902560108094828b01143bf40ed86221d8a075c34b082d03961a5841481c7053c07f40e1808e0962064c26302ca14aa062c345039e06aa05dc27d04ad018608080f101e608c4113806102ca0604255407981c602ec06480ed00f207e40fd8521069e14c203cc0bb01e203b427e80f301c60cf406284bd0422038407280f50946074c07b847b01920e8c07580790a3a061c026814680f302ec07680eb01e213f407b847b019203d425180e101ca0e8c0e980f301c60cf406284bd04220acc03c852d05c20c6c10f852905a20e1c13c84f081db032407080bb01ca0e8c071833d01ee03c407580f305fe08c424780c303ea074c23680c5097a083418a827b01da087c2728503070a1114228833908a6060c1928185070613b416f81910a1503b605d80eb01c2039406481f5091e074c07b80f1018611b407980e3067a031425e820d062a09ec1d1831b0a12138c02f804f030e15841d581e507920512064c0e10176039407984cb019207cc0fb84c109b60c6c18a827a8193032407880f3017612d4071833d018a12f417084cb0416038407280f50906074c15980f708c20e8c075820f0312087c07684d5088e09e416782f4841f0e8c07582ff04620ff42298383062a0c9410740c981e6038c05d84cb01c2039417f8231067e032418a820f867209ea0c4c0f301ee118426581870312130418d827a819302ec07984cb01e2038c19e80c5097a139407080e5045e08c4182830b062e0c5425f827b041e04b2062c2f9044e032205dc0e3067a0be407880f3044e02ec062836f097a03261cd839906761c0a062c0bb019203c407980cb01c212e407b845901c60cf42578279018a12ec11780f101e608ac1188227062a167c10784b6818b0b2413b844d07c2097205dc0e101c60cf405d80c504bd09de165838084bf03cc26784c901e203cc25682dd01ee117423f82b3074608bc075822b0462089c13c82c90786113c1c083150916167c10784cc818b03c407980bb095a0b7407b845d08fe038426782b3074603ac15b84c904f20bd41dd825c817711fc07084cf05660e8c07b80f101d6031416684670176122c13b82b909ee09e402782f50776097a13bc0e3067a08bc078822b0462089c18a859f09fe083e18d833101fd02ee07880f7018a119c166847f01c2133c0e982b30746038c19e82f901d603cc17f8231044e07ec1c384450896113c18a8453078213fc1b0833906a20c941cc84bd01760b6c1c183c3041e09dc274819109f109ee07880f309ae030c28840e1845e0d8c071833b0e060382072c0e50a5d087e07880f30ea1038e11582fd01c60e3417c80f101e6089c2e5859904f6087c1b484bd0736094c196831c84f7172c11582fd071a0be407880f3044e079427285b5097a053c09d839b065e0c7a10fc599045e0d9407185cb04560bf41c682f901ee03c4079822701ea132c251847b0a6214bc0fd82d10566074c1c3844b07820d8429383510aba0e6402784730979038e07182fd0529038e17c80e3044e0d241be839d071e172420b8097060a06fc1a38309052e16f41aa8437082208e20bfc14f0275027604e83d50005039607880f309b1038e36b839506820386182830d05f20bfc06cc259008a09d412940d78462089c0bc830b02fd02ee05d836d06d6145a05dc50509f901e6070827b03120f1410f80d701b20f4c1ed807901be02ea070c18901ca038c070821f07a60f6c28944cf81e203cc28080c5099d122e07880f309a111fe07880f301ea11fc062848a8a2701e406a80ba89b3136406185128a07030c1688514891f03c407980f5091e030c24144e581e203cc1b7836b0ea10da607880f306d21346268850288e703c4079847309c91e2e3b7855a88d70224048863c85ab11ac31a420585aa081239ec1e7035a002409f43d780720f5a0eec1dd017d0ca60b18328869b077c1a683648e3f0a4c18046d786820df21bdc73d05761c7a19ec33d07120dea13fc32b04fe0ce2293c1590dae148e198832283ff084c07f81ff01f90cce3b083330e910b9612b82e504b1068e0d183048a1b00dc019854a894b03c407a85230a1a027c25244a781e203d4293850f013e129a3c4c297015d1e0605680b100420aaa3bec2a50e531df407b80f1005e00dc019854b0efe05bc2ab85530f020984394807102ba1e0c3c2811b0dde041a3c3c411046d1e1607b80f500591e0e17f824e8e530bfc394478181ee03c417f872900e51dfe07b80f1003a09b4039477d80761df202cc0f701e601623bec0330aaa0a9607b80f307ed025607880f5012a0a923bdc33f035507660ec811683b7076c0ea811680ff00b4141807e88d7037c30c445788d6027c22b477983aa03f205bc015016d1cfe048873e82af055c0aa82328eef011413682568e2b0c3c38a477584e6095a077c01701de077407e40ef81de00b23b9c2170426)) (q (ReplayFast.packedGroup 6 0x13e049816f009a01e407880f5015a06743918041009e0194118822b02b601e411381f104a61b9c13f832080cb08bc1188414809f013403c825301e203d404980ad037e02bc14b805502de013c0f182f901ee00b411e82ab0522019404a84230b5d02561f585a880cb15a40b2856c809f03dc0788231044e006402284d300e609cc0b7817a809b03dc0788231044e05bc0268019008a134c1eb8072809b024c0b7804f01ca01340028015013901360b7804f012a0b14049834b044e08ac0f881af037e030c07280650efa0ad4026856b0aea079422680f701e6158c00780c701121be2026c04f01260394032816f012a0b141a58227045607c40d781bf018608c40bc877d01f2002c02082510362057c20183e707de04dc219804c836315042aa857f001a02241cf40f981ca0194027816f012a0b14049834b044e08ac0f881af037e10dc06140e580ca013c0b782c501260d2c113822b03e206bc072823102f21df415a85690b4216b40f281b10156077429f86e301ee03d40208251005a154c07c804c83bb0794005857b0082003c04486f90aa506c607b80f10a3e13ec031847880cb05bc02780f1058a024c113822b03e2039415a80f5052e02bc0028015013a0192061c5af0ada17040f28422813b089c11582c503e203940d8823102f21df407b80f3018615041fb85550afe0034044809c81870d2c113822b058a07c40d781bf01ca06c415a80f701e6030c2ba81e50ac60774063c3f70a95030e162877d01ee03cc0af840307d20f9c1f780c30dfa04dc0f2854900ee003422d80c7077104de16282db0ac1019607b80f30b4216b40f2806507ee154a032c1b103ba15ea027c09302de03c407a804f052e02c405781cf004201942d285ab0532168a032c0f501e2024c0278297015e005401080b1039e06fc0b78065054a090c09b85b7053216ba121c573053215b209bc77d01ea03c40498297015e005401080b1039e06fc09b85470abe100c1f4800d078104de14c84030aae150c1f4800d01220ae2061c6d500b10196118822702f21df407b80f30b6215bc2a2815f08060f9c1f7813707ee08bc07b80f101e608ac11882270ade10f40af807708b6030c232404f81ea0be40788093009e06fc0328780809f024c07880f5009e073c032c2a9078a1e0a027c0f701e60fdc118822702de05e43be82b5009e15bc2a5844f0ac5013e04982f901e203d40278065015e0aac12183da809f03d417c80f101261e040b782b504c2094400586e3004202ac027844b0a56057c1e785b0889703dc22585ae879f14ac376815f011615fa027c22f045608c411385a50afa168c04586ec809b03dc07880f3009e0f3c228851b009a130a228c06300ce141a227c08b00221bc220ec01901ee03c4269841d00e5113621b85368847168c21186fc8897155c2a1815f00ee11d2223c539001a15320b2c0f701e203d400a83c5015e00b40df829707d50196002825680c3168c2dd82f901ee03cc17f8231044e15b413a818102ca018422d8065098910de07b80f507d600b220bc015015d0a9e2a382a70a8901a600780110a69015607880f5086d013e07b80f1082e013c028805508c601a4237405181ee03c4079845b00d21162027c0f101e60144032804f0951105e223804f082d111e07b80f308e2015422f444585360a7c2e2444386160c121d6c3ad074910de0e780ac87d7046c1f544238d96100a20ec15d0e69106605180a5090d105e07880f3098a018c2584415825e03f2121c0f101ea09041218093015d102e07b80f30012016a1fec089011a15da1f0c22f046204b43c243dd823a164a1edc2f905fa0c14373834b058d0f5e139817a810f023c043858287ab0ad40f180788553008415443d3868a06aa1e4c0130ab10e6619f8422823f047c0d980fc86b30bec1274113861e044a0c6c117031a04620efc34503be0d621c6c217042a088c11081bd067e06ba101c20307190d761cd835d07310f1600a80ac83d307a43aa43c38292049e09380fa82130ae408441ff867e06ec0ff421383aa084a1e0c09107710eee0b0810681a700dc04680d282d305cc0b443ab833603ea0eec6e507ba1b6a09ec0470279031604b82a7039e031405b81dd01610e8e0498442872b0b4c14a438784c2095a1c2c2d3058d07ee1a581fa87070d140d74381808e1c020ffc1ff03590dee190831d040f081c1b7c2d707190d0e16982e306010c7e018831e80db1c2403640ef845a03ba12ec30b04b908361a1820c82df007c0b7436d82be189200ec01d0ab10dae0b8830b022905a60b4823286d309ac22a436584c2094a1b0c14f064101ee136807a86ab0e24191427b84c209ea1a7c419050d04d601d8134868f0e2418e4341837603fa0ccc0df03a502060cc808085db0bb41cb433b87220fd2198c15d05b50cbe15a86e4865b050c190431f876e1b7218dc71d0dc90c5e01a85f085c30b841f94315829e03ea17ac2fd058d034e06f80d285c3107c39f42df82c604da16ec009029e1da216dc03b0a310b460f286fc856700e415942cf82c20ee41f483f3026602e408342cd83b60802165c0930c6904261f4810885670ee415942c9823a041a12fc40b04bd0ae601883b8856f1c3411b419584c605940ca42b387e60f5a13dc6e9050d09e601b83a88417104c210820a827f07bc09f42778536) (ReplayFast.packedGroup 6 0xaec3764051845e03dc079822b0462089c1fb843c8093004c02483a50d9a101413082368093014422085b90b820aec1b8837f0eda1652016c34505f208bc11582ff044e025c0248079030a07c414882a30e0a0e6c02983ff06ae06ac0de802d0e4209d4202402d844e08ac03c802d03e1014e0e681df041901261a28049061e0c12024c34500920c14186878280a3004c1dc40498e0a03cc07b83f70efa002c1fe8097002608ac11383c9009207c407581bf07720ed41f483af00a2042c0098063080605842b8405181e603dc1fb877d056a002c1fe85530eb201ac06840498496025c1e482f905fe1c140238048809701140388782809309d412b401381e603dc1fb804b00a2012400980688097012c02440518092004414885868093157414880690092092c028854d0006002c17c822f045608c4113843d018e0ab414d805280d315440088578809301a422340138022003429c83a70af6092c2c0800300160be411782270b060ab414d8099009210dc0e880130e0a158c0648584809303dc07984c7009211da04cc00301ee03c407980f5014a1204024845680a7003c29a83a70132000c17c80f101e60bf411380f5019a06fc240809b041e0d140dd834d052a0d6c0c2805301d503360078535074e154c00184370026037c2a540998aa608d4001800b05f208bc079822701ea07442af82b1053e070426380990939031e113822f045608c421e800300160be415685570536031a029c37706b9012e07b80f101e6014c22c804b095d014e07b80f100a6012423440c781e203cc07a84b3091a02642a6407181ee03c40098070818b13ac04f84988183000c1da83af0181030e23e81ae8183037c06683d500d902c60228774815f0a7437840ab83e2016204ac3b90d9d01b606f80ce80d716840f285ac80cf098437940638aaa15ac18f85b280b301e417c82f480af01b41d9400380b2002c2c882f904560bf41138291000607c40fa40038016000c205854f00ce021400480948007002c0018565028a015a001c00b054a01ac0558591037603fc0a181ab037e06b40f184310236018c2bb854f0efa000a055c00b0b15027617c822b05fa089c163807901c207c204ac77d00161b9c12b8261047e020c2c7406b80160cfc2c84067801600442bb406380160ff202cc00b0b16002c2c8814f0681015e1e4878280870ad40f9400381aa004400583fb000610a41f483cd00ae01dc031853b020a163201fc043007d015625080a10a49013601f8231044e1c0426e86e6807f03dc078803f002601c40ba82ff04620ce40a3822f0f0a0d84096403f828a1e0a016c231045e04bc18a402180660fea00cc3ad004d002e010800b004a1e0a005c0190016006401f809302de013407b80f101ea00842ab85a30a8600541e281bf0e4200b42c0856d02360224084402181260084396804c807f01542ca80590a79002e049804d007e002c37180210a850166010816f07c10156049804d01ee03cc0a6805100421cb2028c5570022160200cc093009a03dc07880f301ea01440df83c500aa006429e814d018d006602a801901e203d40498051037e02c414b823908260f1413c80890a71015600c803702de03c407a8051037e02c414b8239082610343848409079a0f1c026822f045608c4113805904f202242be80550af201dc013811b020601ac06080fb0286015a02cc04d001a003c02ac0f701e615340a68578803303c407a809300a206fc0568019078a14dc2b1800f01e203d40498051037e02b400c8563011205bc2b480b1052e013407b80f3015605342b3405180a2009411a878280a3025402a8235012603c417f80f500b2019c02883c5049d019e049816f01e203d403385370a7e00643c4809c81570274286839e80cf03d40788093002a02bc14b816f009a1c8421b856880b3024c17c80f101ea0aac20b854480a3024c07880f501560a5c0578005002a14e40b7853f006e022402c853507f6004406a83e90106042c033815d00a1016602c804c815705bc02680f701e608e4206841307be0ef40618005002a02ac29f818502160ad40ae814103c614e437283f70a69030e049804d018a002c01f80c3018f14d40088538818705bc21b85530022030a062c239082609e40448539018705bc21b857a813b024c02680f101ea0064021841d037e02b204ac0f501e2024c11a82f900aa0a1415580af00321e040df816f009a024404a809d0532090c2d5803701860e941f28738818703dc079800d0abe05342cd409d812a024407a80f1012608d417c8055050a0aac0578019000a1e040df816f009a08e420784130dc210d41de809d069207bc380828b02ba042c2d5409581ea03c4049823505f2015414282ab015e00540028781037e05bc026853f0a8e0a64217840f08261b841de873b02161c1c2a440558126013407880f506a2073c1a280b1078a06bc14b81ef012a103c3708055054e1cec2a4405581e203140268093012a104c02a8019045e03dc079822b0462089c061856f018e003421e814d0b2d031e13c80890b05030e07880f5039e02c414b804d01260d140d781ef012a103c370841300aa006404ec0f701e6024439d857504f200342b0814d0b39025607881cf01ea02c414b823880cb0edc083405982a60162030c061009f160406a8556809b013c002804d04b1))) (q (q (ReplayFast.packedGroup 6 0x3fa03ac34901e101ce046809e809b024c0264029850600a40404007800e00240398074819f033c09b86ad05361aca09bc29d053e1aa2099c21d042a0de2034c21500d1034606885d2825b065c19c412b868a0c341824125836a06e402c4123858a094a057c08f015d046e15d831b0e7d033609a81e5019903e6023824904b20b9407c403f84c600bc01f8744809f0e241aa804f0639045614c86ec82170b1c129409d8ab609f4085402d805a011404e826704ad03960c6811903b6039207ec28f00c1017601986fa80b7016c102805c80e709f4141807281f70a6414340ab8606045c07e8115015603ea02fc05f01820c8a086c097000501b6018806c820f0d2408340a183fa0282085c09d05860962084c03905bd041e0f780f7835a03dc0d74105801201aa081c03701be0a6c0e940f985a6018207bc1d50e921d2c3b980688157043408780aa81eb0c443a640f383961122078c1ed06fa08640d740eb84d60924147825700c2001415083688007000c1cc40e985d203a2072c1fd042a0162055c2170155018e031825881b70a643a040d981221bc206bc27d00c1034608e8636819f198c33382990cc903361f983e301a101b6044801101aa01b2064c3910191027e04f872c819307940b083f4818f09ec2ad40c58246049402c40c185b2082406d40b78cee19fc37586788007000c0ff40ab80060b32052c00302d1028e00183428143000c109409f80060b7204ec0030e3d026e00181d68133000c0ab408d8006060a043c003032501e6001877080e3000c0c3406b80060642034c0030401019e001853280c7000c1af406180060c0202cc00304650156001826904d60c0416b8053863a0c8c027c1970ec901360e78382809705541d5403f885a0fbc1318163065204cc19b832c805b011417240138126073c05b400b861e0ffa001c04f005a004c00180f701e608ac11383f7009617342af808d00660ecc1ef8589001607c42db807903ca0cba005c02d01e603dc1fb804b0abe014c2c480d500060234019803f009a004c1d983df00160be4158822f01e2089c0a381d1030a03ac15a81e301a1014e027809c809700fc07980f707ee014c2ab80330006023402a804b008a013c17c82fd04b20a441634055807e16f4029c003011a004c14f877d073d013e07980f707ee1ca4016800b05f200fc158801300060234027805300aa17142df829b00ce011412b4055805a002c17c803f0562013c02980450006023407980f707ee1ca40098059088a015202cc02d00160be401f82b1009e014c02280f301ee0fdc39480030b720a742dc8003011a004c37882b504b1014e04b875e809f03cc07b83f70e52013c029805900060234025405980060234009829f00ab0e1c37940538006023407980f707ee1ca4016804c809f000c04680f301ee0fdc394802d009a000c04680f301ee0fdc394804b005a002c17c803f0562011c001804f01be023407980f707ee1ca400980f1053e1bcc39b84eb01ae1b9a027c003011a03cc07b83f70e5200b400582f9007e0ac4009856d0ae60a7c1da86f30dc2098402782870add013e3af82c50012096a026c0130abe15cc2c480d50181012e01f8013009e03042b6403f807e0c1417e833f06960a5201fc04b049600b400582f9045e0bfc118822706220c240e8812f067200fc0758145055e0604029403f807e08bc1258311046204bc07e819f05fe0c2419c8227005a002c0e8804b028a0604026872d048a014e02a8062809b08bc1258311046204bc184802d048201c2025c02d00160be402582af06960904182404b837e00fc115822700960c44224804d0dce07c409c80ff03420c12026c0eb0dce0162025c03f049608bc118812f01fa012c1fc804d03420d2c02c404d8e16012e11881bf005a0be417f8227073a0ce4034806b00c60c9c0308145030100fe125802d00160be41178231007e0abc025812b0132014c04380028097012c01f824b045e08c418880230262045c023804d0346016204cc2f900160abc125822f0462089c0e8812b0132014e1ee853c80970be4005802d007e0abc125822f0462012c029812b07f201c204cc00301e203d426f4087810e02940518484810f000c07880f5092e027c2704071845e089c00581d105f208c41ce817b00e2018c02a806b00d20c9c0304055845e0d8c36c822f06c6089c17c839d01e2015427384f509e60c9c1a985c680ab08bc1b1800301ea028402a83190929018e00180f101ea018c24f84a480e30bfc118833880c3000c07880f500c20312034c00300d2169a035c00301e203d425380a50146124a034c1c10b8d018e00180f101ea129405280a30921018600180f101ea1062029c03f009601461a48712809708ac11380aa807f0d2c016800b045e08ac1138291037a07ec38981d0805b00b401f809705f20bfc162875f0dbe0a8c06c403f805a00fc024c30d0dcd00fe024802d0dbe170c00180130462089c2dc8715007e16940bd8195009615ba024c02d01ee03cc1fb87290dbe00b411882270e2a00fc0bd8049028a012a024c02d0e2a000c04380f301ee0fdc373830d0026000c12f8060807f08c4113803f03de011c0c08140805b0ffc0168059061a089c11581f103c60be417e82c70006021c07b80f3009200cc02883f70aae000c14d80f701e60fdc202856104c2) (ReplayFast.packedGroup 6 0x17e2020c021020a0104382819301620a6430c808b018e04542f5802f02e9064e0588628832300c40ba40d9812202a2020c7050082011c06c80910229051e045811584b2045412b40d9808e1c1434d8643067e026c12c80f7004e1812020c01300d600bc02080d9023a0a640a381750c8a190419f873b083e064a0bac08b0022101a0a3c0410026181c168843b0e750476321869f0c0a023408d40d9808200bc00986810cfe068c15d80d8811b079434f404d80220ae2013c1e3056a0172010c19100f2013401380d1011a004c34981e50dfa0fcc04d80210bfd03461a580b7849a0182013c079009a004c01386930bba079408e83bf011b00b43114027804e02c40464027812e0d2c01c81930796026c03783b90112174c06880270be502361488626809b19e400cc2910cf9005600a801302ea0134342869901220aec03c867b003202dc009869903ca0104300805d0c7d00662ef808d0cb6051c02280410c4a00643004147828e1b4c1b640b785761b8c046865a809b00540098175009a1a2c03c80b70ced013600a8175009a0a140168013016e055c31540b785c207e2026c01502ea0a14016807900260a14035861f0d020aec0208263016e087c2fd8657009a078c02e8638828f0e1c0a3417582ea1a0c0cdc2910d0d05d60a2868d005a188c0358047007e19e20a2c14505221a520a2c097028a05d4397872d05220636313803f0cf905d60a28174802b00540c6802c82eb01143974015802a0516002806a802b19ac337861d04c600dc0ba819b0cda02440ce85d7002a195414d8277081a103c38486e1028a1cec0ae81630cea0e0433440158c3a024c02680150c6e1cb40f185f9002203c4334419d8106003c31b419b8cd6187404b872d0e5e00fc33441758cd619bc13183130ce605d40c8c66d031b0a4433841758dfe19d4213867082cf0bb40c8824682a700c401c86088273079404a40f5831a03d409c821a817317d400685d480cb0acc05c8064827f053c0718315084a066c190401980620062087c167021d039618780e480ab09f402a413381261962098c08f04bd004e06b80128033003403b811d003103c601c80f082131884075862481bb17f4075860081b719dc075867a819700cc01b85ea81871804008863e80df05d42e7800f0be5004e016809b020204fc00986230bfe04c403780110c7901be33c803708d60194041811d04c2177412982bf0586048a010c0210c79004e09f80130bd601bc008861880df0404098861f02660d241e081a90c521b7c31281050185004e080813102660d24048813f03420674009806f0c02067c054c299069d01be09f8349020204c409981a1033a004c008806f0012024c16580cb05aa02a4321406f834206740088349020204c4099801300de190c065c6df0c7d01be0d08091030a0d240c9401382be098c0a380cb01b618142e7810504c6057c0a980c30bee10441e8823b00de0a5c06e801281b7098c0af801101b6030c04982d5056d036e13187868197098c0af80910532036c08480cb056d0676080813102660f040ce41a1820204c409981a3034219ec0d486df0cfd06a6048816d875205b20d0c1a304c60244041419f8dbe181209fc101026204fc31186790bfe18f4010819d87d20fcc0ce413f833e068430f85eb0c3200440758625027e047412585d0834306840d485f3001e092c2e741a9849605d20d1c5fb002218e20d0c13307820fa41f981a1033b0d240ce41a181d619ec09b824b0bb1067e1a486210cee17f431d802107d20fcc0cec10502b506562fe80110c75064e1f483f302b5063e130808282a7057c061826307a2051208ac261056a0452054c15307b202a2042c085020d062e1d4842104b20ad414440c387e60fa40b080c30d91061620f80fa82631b9c0f783330261060e16180668303061c144402780ee009a0b6c421012203ea0abc03f00d5054e14c820a81b30a6406c413f80760f041f483ba826700cc01d80370bd904c61a4804703de04fc380818b030208841118773026606a41c481bc817701042ad80bb02a5035e16281850306035a00ac0150e55043e181810f02da04940d44113802e07c41118225042a04c408940c383c6030a059c33f060902b6056818f0165054638d815681cb0d140e680e48277054409d40698242005c3a38069022106461788396828f1bbc16440f182c60252033c25304ca051a02dc04100ce03c4141805a80cf0a3c0c2806704a9018614780f100c209640c18009051903f6124819104d203f20c8c24901e2094a091c24d00c1035e14780d70245061e15a836481a7079416d83f101a5028e12480a3047a094a0c1c2e305d6094a0bdc31d06560c120bcc1e501220aec21f4175802200342e9416f857602440f2873b087e106c1c783ef06620cd2085c1af03fa06aa078c2c101e103ae07583f904d6095c129800506d20b8c169810a82d30b8c1c2402d808a0964169802d052905960f5805882af04940ab415b8dfa1004201410984c60fb408440e581ca06aa032c03902be01920abc1e90856070c02c415383ee09c4030414d8126196a0a3c26f00c1051601b873281cf1d5c07382f3048d05060f081d88273088c0984137823a1cc2078c2bd00c1039607281ae813b010404e40cd80760332064c03b0191027e0e681de811b023c37a40818a46)) (q (ReplayFast.packedGroup 6 0x1360268059820a000a026c02b049600fc361803f01021afc1ca814304a6098411b840d07de04d2015c02b007e00ca025c1b30251012635e803f81ae0d2c0868060806f016404c8126801f0c94007403386b20a52018c02f00d5008e32680eb0c9d008619c82fb04061db200fc15908721d9c190804b025d00560808014803b03bc005401b8cda001e003800a8027002c00a8013046a001408440138042004c011801b01d61a0a009c00b0026008c335800501d619ba009c00b002a004c075801f004600c419f8005003a18fc15d803301360372019c05d00da078c0a680f6806303ac002801d0c7e19ec04580050062026c061403182be00e409c401f80461a1c01b83f9003e00ae075837b0eca014c114836e8047002c01f402181fa007e00a800b8042002c00f402181fa01f4013401f803e008c0378626803f008c00f830b0065007e01580310d12008c388869f004219fc04681030cbe007c026811c8057008c024805b002e0c2c037865d0126072c08b8119005602b2024c0310046012402d80770012032c03180010261018e33b80630d15016e024803100e2008a024c711004500ce059868e806303ac011c023000a1892013c08f0065008e04780330e26023c19f802304961a1a011c33f011e1a1c181809b0046032c02481bf000a006c01385df0cb6029c34b40238606026c0118049000a006c02d86010062177a03ec34b088501ee06b834b052201861bd828100c1018e0f28062800300040544071861602cc03840498396007c049804880ef005c12e836b02e2071c06281e7027501c63ad837a80df0cfc2214063853a066202fc6ff053209840b740578306048a004c009010d011e1d48421008d003e126800e808f0604041400f801e011c1c5829480a3108407d404d80121caa024c119015a050405f40298052017a018c07100621d82023c24d0712003a011c023062203d422440098012018c2ad4027800a18fa003c00700a2009a01bc0050d29009e0038027000a1c443424033800a1a12013c08f06161b9c003400f864604b418e40078e4a001c007401d800a1a62007c725001e0c2c0bb81a50609006639f843b0269003e00c800e80370014346400f804e1a12002c325000a023c07e819a800b0c9400280f9064a0014007877708d6092404d8013003619a431b817d0bf203541258049020a17e431b80110c3a058c19283490bae01f403b80f108b6078c06082e7035d006e19280550009003e00d86790d260014007862302c60072007c01b0cf21a4c002800f0cda058400ec24b0065006e023801b0d02007404d81a2803b187c01b86390116031a00dc04d000a006c02380570256007404d811c809b001400d80470c8a022c3158057049601342f04057807619d430e81e50576058c19d812b0ce5011e3bb8004803b0aec064401b820a006c00280230622039400e816701ce011c340861f0cfe195c1c8829d0576037c28781690a2d011e002801b003a008c072805b0136092c0378047023a00ec14e8406808f198430d81e501e1007618881cb01e6086c108838d034d006e002800f803a001e049831100f6002c15782ef04da092c04d8006800b027c04780130cd60014373804703de1c040878686800b0414047809f002619ac00d86210cee1a0c31d808b0e3600140078057056a0b0c0748687013a17f4036865905560e8a007c00f032a021e00b872a80af18840b1803b012a078c19e86868037023c04f86830176065408280130cd6006c33b803b0e36039434480b5056a02bc343865902a2015c0e583a102d604441ba80870645027e00a8027811e01e434586830cee028c31081630072009c0f282bb0676034c3448133013d009e3108163001e009a051c6770d0618ec082801b0d16039436886890bfa079415d80b680ab028c02a80ec818f0ea4210873e816f1b943878372809b026c3038137009a0fa2018c15d04c200c2037c09b00dd003e31d800f0bb5023e0a2801880af08b40e2808e8033041402b81070031015e0108018806300c402b4021808e008204fc01701c9023e092877a80b7022c047863480af003402b4045801a0e7a020c00d02d900fe11a8014806718f42ee800f004f11ac01d8138803308d400a80270082006402d80330d32013c34a403381360a640198091013e02dc01f8619008a045201fc03f022902de05b8045028d02de035804f0319027e0108045007e18aa019c6390bf6068c0448033073d016e04d86790c7a016c2ff80890076095c008818e8083009c00c836701360084022805b0082027c31f860103ca046a04fc299072205e2020c6390c3e01042fd405b808a1a3433c803f0c45009e00c805b0016009a002c1cd061e0d1407280b707a606bc0028427013e0ddc12c40278d3e1a4433f8643018e002404d80270c09031e34d835502a2065c1a3405b8032002c02d40b7839a0d14072810b022606ba02dc3670d2e19fc0108045007e18a2013c08b006a00440c5401980b6006406b82910d3900661a580b7052200640f2803b00de190430180890106061c02e402184b20b940fb82c6802b0054010866b03361a0c343833f0162026c31d86210bfa065404582b907d20fcc08280b10c420c940ad80db01ee009c070402180420052020c031053205d2010c02100821c1433980b1013618dc14c861d0322) (q (ReplayFast.packedGroup 5 0x19ba001c00301d60022001c00b000300040038002801708d40074007800e002c02a8008801708d4005400780f6001a004c009001701ec12782f704fa00341c282528013005403d8011000f001c00f800900150046335800380b2000a007c0270025003617d82950022013a001c00d0d6a000c01180d70007006435c800f0d56003435a87050d6e0a14001807900be1a92007c00d01d61ad2006c671002e003c35580fd06920c1411f800c801f006c2f38235002e0c9400786b1012e00841898742801f0a1400d85e7001e005a00dc235004a00cc06b8016803301ec3584017864a00c2005c7270e8e00740aa80190132005c00581210156071c1c9811f0242005c00d87468047000c373401f81a200b200dc0bd00fd006605080688023109c001c003000200b4009400380520164001837b0102065c13f800d852a0b4c1294003860600ac006801b060e0c2c04d80030c1e0a6411c840f0dc20244183830b013603ec30740038136003400d8309060e0c2c00c80350122000c0b680110171000e2f480450006033a00cc00d00360c1c1858019011602143234019813601e405886a70bc618b40a98040801b0c24185800d00f21a82006c3090616026c30580190bca003400d8035049e0bec048804300cd0066185830900360c0c00f86af0136182c025864901aa00bc3508023003100be15d8091019a050c1a086aa803f0c2c184801e8057015c15f838b02f6094a00fc6ab0526015a001c0030d6d006e185802b005e00dc008801b003e183201bc02b0616192a017c30b005600bc3518073003500be185802b00360c1c184864b00760224358802f0007024c001402f8d52033c1cf402b800200a60588012802b005400087770025009e0588026802b000400a401f8872056400f803d0051000602c8001069200fc082829500560b4c1c5807501320c8a015c1b3031206aa010c04b0762008401b4023836e052c39e402183da072438c4001804206ec07180008033029400c40218002008c0a783c3009603fc0db8321006e00840f5817302fd008e0008101027d006638b813d0e9205240b2400180b200c404d83250002006401580230e0a0364328402b803200fc000870501d601ac017839504a6098435d808b0152020c008861080330124000c09b00b200ac12580010ca60134040814300310006000803180a6081c0404001809a00fc0188705005a00e404586c10d8a000402340318062022c028805b00ba0194167863080bb00442f7861302ae185202dc03f00590146045803f0e0a00b402d8065075218bc028863280b7022c00885ef0c26185c0af818507e60b6a01cc039062d) (ReplayFast.packedGroup 0 0x2001c0028003002a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12957 : (runProg 5 (evenMask 217) (s12957,get4 s12957 0) p12957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h13 h50 h52 h66 h74 h77 h89 h98 h101 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u37 := (R u101 Z1871 101)
  have u102 := (R u118 (R u101 (R u98 Z1956 98) 101) 118)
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
  have u54 := (R u52 (R u50 (R u49 Z2523 49) 50) 52)
  have u58 := (R u52 (R u50 (R u49 Z2524 49) 50) 52)
  have u18 := (R u52 (R u50 (R u49 Z2526 49) 50) 52)
  have u117 := (R u118 (R u113 (R u101 Z2713 101) 113) 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u100 := (R (R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102) u114 114)
  have u106 := (R (R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102) u114 114)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u112 (R u106 (R u100 Z2279 100) 106) 112)
  have good : Claims4 f s12957 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u96 Z1556 96),Z3617,(R Z6955 u18 18)⟩,⟨Z404,(R u112 (R u100 Z2073 100) 112),Z4915,(R Z7511 u18 18)⟩,⟨Z936,(R u112 (R Z2487 u108 108) 112),Z5265,Z936⟩,⟨Z1199,(R (R Z3179 u54 54) u58 58),(R Z6198 u74 74),Z1199⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1643 96),Z3706,(R Z7086 u18 18)⟩,⟨Z519,Z2226,Z4999,Z7569⟩,⟨Z1018,(R u118 (R (R (R Z2783 u102 102) u114 114) u117 117) 118),Z5603,Z1018⟩,⟨(R u89 Z1287 89),(R u48 (R u32 Z3280 32) 48),Z6402,(R u89 Z1287 89)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R u100 Z1799 100),Z3871,(R (R (R Z7212 u18 18) u58 58) u74 74)⟩,⟨(R u13 Z619 13),(R u101 Z2332 101),Z5097,(R Z7795 u58 58)⟩,⟨(R (R Z1094 u81 81) u117 117),(R u113 Z2930 113),Z5982,(R (R Z1094 u81 81) u117 117)⟩,⟨Z1380,Z3333,Z6598,Z1380⟩⟩,⟨⟨Z300,Z1977,Z4763,(R Z7319 u18 18)⟩,⟨(R u13 Z737 13),(R u48 Z2411 48),Z5202,(R u13 Z737 13)⟩,⟨Z1161,(R Z3075 u58 58),Z6098,Z1161⟩,⟨(R u96 Z1456 96),Z3446,(R Z6805 u18 18),(R u96 Z1456 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1561 96),Z3642,Z6959⟩,⟨(R u13 (R u1 Z411 1) 13),(R (R (R Z2108 u33 33) u42 42) u57 57),Z4924,(R Z7537 u18 18)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u113 Z2613 113),(R Z5280 u102 102),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1221 32),(R u118 Z3189 118),(R Z6226 u74 74),(R u32 Z1221 32)⟩⟩,⟨⟨(R u100 Z186 100),(R u96 Z1649 96),Z3763,(R Z7093 u18 18)⟩,⟨(R Z538 u3 3),Z2235,Z5058,Z7598⟩,⟨Z1029,(R (R Z2810 u51 51) u53 53),(R Z5720 u102 102),Z1029⟩,⟨(R u89 (R Z1302 u81 81) 89),(R u112 (R u96 Z3309 96) 112),(R Z6438 u58 58),(R u89 (R Z1302 u81 81) 89)⟩⟩,⟨⟨Z258,(R u100 (R u98 Z1845 98) 100),Z3875,(R Z7218 u74 74)⟩,⟨(R u13 Z628 13),(R u48 Z2350 48),(R Z5139 u102 102),(R u13 Z628 13)⟩,⟨Z1122,(R u113 (R u89 Z2937 89) 113),Z6026,Z1122⟩,⟨(R u89 Z1399 89),Z3352,(R Z6702 u58 58),(R u89 Z1399 89)⟩⟩,⟨⟨Z320,(R u101 Z2014 101),(R Z4775 u102 102),(R Z7489 u18 18)⟩,⟨(R Z774 u77 77),(R u112 Z2431 112),Z5224,(R Z774 u77 77)⟩,⟨Z1178,Z3108,Z6118,Z1178⟩,⟨(R u89 Z1499 89),Z3505,Z6816,(R u89 Z1499 89)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u32 Z1582 32),Z3649,Z6980⟩,⟨(R u13 (R u1 Z424 1) 13),(R u106 (R u98 Z2170 98) 106),Z4933,(R Z7550 u18 18)⟩,⟨(R Z983 u81 81),(R u113 Z2617 113),Z5303,(R Z983 u81 81)⟩,⟨(R u96 Z1236 96),Z3222,(R Z6282 u58 58),(R u96 Z1236 96)⟩⟩,⟨⟨(R u1 Z195 1),(R u96 Z1655 96),Z3830,(R Z7167 u58 58)⟩,⟨Z561,(R Z2240 u108 108),Z5065,(R Z7615 u58 58)⟩,⟨(R Z1041 u116 116),Z2823,Z5745,(R Z1041 u116 116)⟩,⟨Z1307,Z3320,Z6466,Z1307⟩⟩,⟨⟨Z263,(R u101 Z1912 101),Z3879,(R Z7236 u74 74)⟩,⟨(R u13 Z643 13),(R u48 Z2364 48),Z5146,(R u13 Z643 13)⟩,⟨(R u118 Z1130 118),Z2999,(R Z6046 u18 18),(R u118 Z1130 118)⟩,⟨Z1411,Z3388,(R Z6734 u18 18),Z1411⟩⟩,⟨⟨Z347,(R u101 Z2018 101),Z4805,(R (R Z7498 u18 18) u58 58)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2435 112),Z5254,(R u112 (R u96 Z813 96) 112)⟩,⟨Z1187,(R (R Z3130 u53 53) u57 57),Z6154,Z1187⟩,⟨(R Z1516 u77 77),Z3522,Z6900,(R Z1516 u77 77)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 Z1605 96),Z3699,(R (R Z7039 u18 18) u74 74)⟩,⟨Z470,Z2203,Z4973,(R Z7563 u18 18)⟩,⟨(R Z988 u81 81),(R u52 Z2646 52),Z5357,(R Z988 u81 81)⟩,⟨(R u96 Z1244 96),Z3260,(R (R Z6390 u18 18) u58 58),(R u96 Z1244 96)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R (R Z1789 u3 3) u33 33) u36 36) u51 51),Z3860,(R (R Z7203 u18 18) u74 74)⟩,⟨Z567,(R u13 Z2311 13),Z5070,(R Z7631 u58 58)⟩,⟨Z1070,(R Z2891 u116 116),(R Z5962 u74 74),Z1070⟩,⟨(R u89 Z1340 89),Z3326,Z6574,(R u89 Z1340 89)⟩⟩,⟨⟨(R Z294 u66 66),(R (R (R u101 (R Z1922 u97 97) 101) u102 102) u117 117),Z4751,(R Z7311 u18 18)⟩,⟨(R u13 Z680 13),(R u112 Z2390 112),Z5184,(R u13 Z680 13)⟩,⟨(R u118 Z1140 118),Z3047,Z6074,(R u118 Z1140 118)⟩,⟨(R u96 Z1445 96),Z3430,(R Z6794 u18 18),(R u96 Z1445 96)⟩⟩,⟨⟨Z377,(R u48 Z2045 48),Z4853,(R Z7505 u18 18)⟩,⟨Z920,(R u112 Z2476 112),Z5260,Z920⟩,⟨Z1195,(R Z3153 u117 117),(R (R Z6178 u18 18) u74 74),Z1195⟩,⟨(R u32 Z1531 32),Z3531,(R Z6946 u18 18),(R u32 Z1531 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),(R u96 Z1558 96),Z3618,(R (R Z6956 u18 18) u58 58)⟩,⟨Z405,(R u112 (R u100 Z2074 100) 112),Z4916,(R Z7532 u18 18)⟩,⟨Z941,(R u113 Z2512 113),Z5266,Z941⟩,⟨Z1200,(R (R Z3180 u54 54) u58 58),(R Z6206 u74 74),Z1200⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1644 96),Z3756,(R Z7088 u18 18)⟩,⟨Z522,Z2229,Z5007,Z7571⟩,⟨Z1021,(R u118 (R (R (R Z2785 u102 102) u114 114) u117 117) 118),Z5694,Z1021⟩,⟨(R u89 Z1293 89),(R u48 (R u32 Z3283 32) 48),Z6414,(R u89 Z1293 89)⟩⟩,⟨⟨(R u65 Z232 65),(R u100 Z1801 100),Z3872,(R (R Z7213 u18 18) u74 74)⟩,⟨(R u13 Z621 13),(R u101 Z2335 101),(R Z5106 u102 102),(R Z7831 u58 58)⟩,⟨Z1095,(R u113 Z2933 113),Z5994,Z1095⟩,⟨(R u89 Z1388 89),Z3337,Z6638,(R u89 Z1388 89)⟩⟩,⟨⟨Z308,Z1996,Z4769,Z7323⟩,⟨(R u13 Z739 13),(R u112 Z2428 112),Z5211,(R u13 Z739 13)⟩,⟨Z1164,(R (R Z3103 u108 108) u116 116),(R Z6102 u74 74),Z1164⟩,⟨Z1466,Z3447,Z6806,Z1466⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u32 Z1575 32),Z3644,Z6962⟩,⟨(R u1 Z415 1),(R (R Z2109 u33 33) u57 57),Z4926,(R Z7538 u18 18)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u113 Z2614 113),Z5287,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1229 96),(R u118 Z3192 118),(R Z6238 u18 18),(R u96 Z1229 96)⟩⟩,⟨⟨(R u100 Z187 100),(R u96 Z1650 96),Z3764,(R Z7094 u18 18)⟩,⟨Z558,(R Z2236 u108 108),Z5059,(R Z7602 u58 58)⟩,⟨Z1036,Z2819,(R Z5723 u102 102),Z1036⟩,⟨(R u89 (R Z1304 u81 81) 89),(R u112 (R u96 Z3310 96) 112),Z6442,(R u89 (R Z1304 u81 81) 89)⟩⟩,⟨⟨Z260,(R u100 (R u98 Z1848 98) 100),Z3876,(R Z7220 u74 74)⟩,⟨(R u13 Z634 13),(R u48 Z2351 48),Z5143,(R u13 Z634 13)⟩,⟨Z1126,(R u113 (R u89 Z2939 89) 113),Z6030,Z1126⟩,⟨(R u89 Z1400 89),Z3357,(R Z6706 u58 58),(R u89 Z1400 89)⟩⟩,⟨⟨(R Z321 u3 3),(R u101 Z2015 101),Z4778,(R Z7492 u18 18)⟩,⟨Z777,(R u112 Z2432 112),Z5229,Z777⟩,⟨Z1180,Z3109,Z6122,Z1180⟩,⟨(R u89 Z1503 89),Z3506,(R Z6887 u18 18),(R u89 Z1503 89)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u96 Z1599 96),Z3651,(R Z7006 u58 58)⟩,⟨(R u89 (R u65 Z446 65) 89),(R u106 (R u98 Z2179 98) 106),Z4936,(R Z7551 u18 18)⟩,⟨(R Z984 u81 81),(R Z2626 u116 116),Z5304,(R Z984 u81 81)⟩,⟨(R u96 Z1238 96),Z3235,(R Z6350 u18 18),(R u96 Z1238 96)⟩⟩,⟨⟨(R u13 (R u1 Z199 1) 13),(R u96 Z1658 96),Z3854,(R Z7170 u58 58)⟩,⟨Z562,(R u48 Z2261 48),Z5067,Z7616⟩,⟨(R (R Z1065 u17 17) u53 53),Z2832,Z5746,(R (R Z1065 u17 17) u53 53)⟩,⟨(R u89 Z1335 89),Z3321,Z6478,(R u89 Z1335 89)⟩⟩,⟨⟨Z265,(R (R (R u101 (R Z1918 u97 97) 101) u102 102) u117 117),Z3880,(R (R Z7291 u58 58) u74 74)⟩,⟨(R u13 Z644 13),(R u112 (R u106 Z2375 106) 112),Z5147,(R u13 Z644 13)⟩,⟨(R u118 Z1131 118),Z3005,Z6050,(R u118 Z1131 118)⟩,⟨(R u32 Z1432 32),Z3397,(R (R Z6750 u18 18) u74 74),(R u32 Z1432 32)⟩⟩,⟨⟨Z348,(R u101 Z2019 101),(R Z4817 u102 102),(R Z7499 u18 18)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2436 112),Z5255,(R u112 (R u96 Z819 96) 112)⟩,⟨Z1189,(R (R Z3131 u53 53) u57 57),Z6162,Z1189⟩,⟨(R u32 Z1521 32),Z3524,(R (R Z6903 u18 18) u74 74),(R u32 Z1521 32)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u96 Z1606 96),Z3701,(R Z7054 u18 18)⟩,⟨Z476,Z2204,Z4985,(R (R Z7564 u18 18) u58 58)⟩,⟨Z989,(R u118 Z2775 118),(R Z5422 u102 102),Z989⟩,⟨(R u96 Z1245 96),Z3261,(R Z6394 u18 18),(R u96 Z1245 96)⟩⟩,⟨⟨(R u13 (R u1 Z211 1) 13),(R (R (R Z1791 u3 3) u33 33) u51 51),Z3866,(R (R Z7206 u18 18) u74 74)⟩,⟨Z588,(R u13 Z2314 13),Z5071,(R Z7657 u58 58)⟩,⟨(R (R Z1090 u81 81) u117 117),(R u113 Z2921 113),Z5966,(R (R Z1090 u81 81) u117 117)⟩,⟨(R u89 Z1342 89),Z3327,Z6586,(R u89 Z1342 89)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),(R (R u101 (R Z1923 u97 97) 101) u117 117),Z4754,(R Z7316 u18 18)⟩,⟨(R (R Z720 u74 74) u77 77),(R u48 Z2404 48),Z5185,(R (R Z720 u74 74) u77 77)⟩,⟨Z1142,Z3048,Z6076,Z1142⟩,⟨(R u96 Z1450 96),Z3437,(R Z6797 u18 18),(R u96 Z1450 96)⟩⟩,⟨⟨Z380,(R u48 Z2050 48),Z4854,(R Z7508 u18 18)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R u112 Z2478 112),Z5262,(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1196,(R Z3156 u117 117),(R Z6182 u74 74),Z1196⟩,⟨(R u32 Z1535 32),Z3613,(R Z6947 u18 18),(R u32 Z1535 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 Z1559 96),Z3619,(R Z6957 u18 18)⟩,⟨Z406,Z2083,Z4921,(R Z7535 u18 18)⟩,⟨(R (R Z957 u3 3) u17 17),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z5267,(R (R Z957 u3 3) u17 17)⟩,⟨(R u32 Z1209 32),(R Z3182 u54 54),(R Z6218 u74 74),(R u32 Z1209 32)⟩⟩,⟨⟨Z141,(R u96 Z1645 96),Z3759,(R Z7091 u18 18)⟩,⟨Z531,Z2230,Z5043,(R Z7575 u58 58)⟩,⟨Z1023,Z2787,Z5695,Z1023⟩,⟨(R u89 Z1296 89),(R u112 (R u96 Z3300 96) 112),Z6422,(R u89 Z1296 89)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z1811,Z3873,(R (R Z7214 u18 18) u74 74)⟩,⟨(R u13 Z622 13),(R u101 Z2338 101),Z5107,(R Z7852 u58 58)⟩,⟨(R Z1119 u54 54),(R u113 (R u89 Z2934 89) 113),Z6002,(R Z1119 u54 54)⟩,⟨(R u89 Z1389 89),Z3339,Z6646,(R u89 Z1389 89)⟩⟩,⟨⟨Z309,(R u101 Z2006 101),Z4770,Z7325⟩,⟨(R u13 Z740 13),(R u112 Z2429 112),Z5217,(R u13 Z740 13)⟩,⟨Z1167,(R (R Z3104 u108 108) u116 116),Z6106,Z1167⟩,⟨(R u13 Z1486 13),Z3500,Z6809,(R u13 Z1486 13)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u32 Z1576 32),Z3645,Z6964⟩,⟨(R u13 (R u1 Z417 1) 13),(R Z2135 u97 97),Z4931,(R Z7548 u18 18)⟩,⟨Z979,(R u113 Z2615 113),Z5299,Z979⟩,⟨(R u96 Z1232 96),Z3207,Z6242,(R u96 Z1232 96)⟩⟩,⟨⟨(R Z188 u66 66),(R u96 Z1652 96),Z3821,Z7095⟩,⟨Z559,(R Z2237 u108 108),Z5062,Z7603⟩,⟨(R Z1037 u116 116),Z2821,Z5743,(R Z1037 u116 116)⟩,⟨(R u89 (R Z1305 u81 81) 89),Z3317,Z6446,(R u89 (R Z1305 u81 81) 89)⟩⟩,⟨⟨Z261,(R u100 (R u98 Z1857 98) 100),Z3877,(R Z7229 u74 74)⟩,⟨(R u13 Z639 13),(R u48 Z2352 48),Z5144,(R u13 Z639 13)⟩,⟨Z1127,(R u106 Z2988 106),(R Z6034 u74 74),Z1127⟩,⟨(R u89 Z1401 89),Z3372,Z6710,(R u89 Z1401 89)⟩⟩,⟨⟨(R Z323 u3 3),(R u101 Z2016 101),Z4779,(R Z7494 u18 18)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2433 112),Z5230,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1185,Z3115,Z6134,Z1185⟩,⟨(R u89 Z1505 89),Z3519,Z6889,(R u89 Z1505 89)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u96 Z1600 96),Z3672,(R Z7031 u58 58)⟩,⟨(R u65 Z447 65),(R (R u106 (R Z2185 u74 74) 106) u108 108),Z4940,(R (R Z7561 u18 18) u58 58)⟩,⟨(R Z985 u81 81),(R u52 (R u50 Z2639 50) 52),Z5305,(R Z985 u81 81)⟩,⟨(R u96 Z1241 96),Z3248,(R Z6366 u18 18),(R u96 Z1241 96)⟩⟩,⟨⟨(R u1 Z200 1),Z1765,Z3855,(R (R Z7174 u18 18) u74 74)⟩,⟨Z563,Z2295,Z5068,(R Z7627 u58 58)⟩,⟨(R (R Z1067 u17 17) u53 53),(R Z2839 u117 117),Z5954,(R (R Z1067 u17 17) u53 53)⟩,⟨(R u89 Z1337 89),Z3323,(R Z6482 u58 58),(R u89 Z1337 89)⟩⟩,⟨⟨Z267,(R (R u101 (R Z1919 u97 97) 101) u102 102),Z3881,(R Z7307 u18 18)⟩,⟨(R u13 Z676 13),(R u112 Z2378 112),(R Z5160 u102 102),(R u13 Z676 13)⟩,⟨(R u118 Z1134 118),(R (R Z3025 u51 51) u57 57),Z6054,(R u118 Z1134 118)⟩,⟨(R u96 Z1440 96),Z3412,(R Z6751 u74 74),(R u96 Z1440 96)⟩⟩,⟨⟨Z352,Z2028,Z4820,(R Z7500 u18 18)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u48 Z2471 48),Z5257,(R u112 (R u96 Z822 96) 112)⟩,⟨Z1190,Z3141,Z6166,Z1190⟩,⟨(R u32 Z1522 32),Z3525,(R Z6904 u74 74),(R u32 Z1522 32)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u96 Z1607 96),Z3703,(R Z7082 u18 18)⟩,⟨(R Z484 u42 42),Z2205,Z4996,(R (R Z7565 u18 18) u58 58)⟩,⟨(R u52 Z999 52),(R u118 (R (R (R Z2781 u102 102) u114 114) u117 117) 118),Z5459,(R u52 Z999 52)⟩,⟨(R u89 Z1281 89),Z3262,(R Z6398 u18 18),(R u89 Z1281 89)⟩⟩,⟨⟨(R u65 Z221 65),(R u100 Z1796 100),Z3868,(R (R Z7208 u18 18) u74 74)⟩,⟨(R (R Z614 u74 74) u108 108),(R u101 Z2326 101),Z5072,(R Z7670 u58 58)⟩,⟨(R (R Z1091 u81 81) u117 117),(R u113 Z2924 113),(R Z5974 u18 18),(R (R Z1091 u81 81) u117 117)⟩,⟨(R Z1359 u74 74),Z3328,(R Z6590 u58 58),(R Z1359 u74 74)⟩⟩,⟨⟨(R (R Z296 u66 66) u102 102),(R (R (R Z1945 u34 34) u37 37) u54 54),Z4757,(R (R Z7317 u18 18) u58 58)⟩,⟨Z724,(R u48 Z2405 48),Z5186,Z724⟩,⟨Z1148,Z3049,(R Z6090 u58 58),Z1148⟩,⟨(R u96 Z1451 96),Z3441,(R Z6799 u18 18),(R u96 Z1451 96)⟩⟩,⟨⟨Z401,(R u112 (R u100 Z2061 100) 112),(R Z4868 u102 102),(R (R Z7509 u18 18) u58 58)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R u112 Z2480 112),Z5263,(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1197,(R Z3157 u117 117),(R Z6184 u74 74),Z1197⟩,⟨(R u96 Z1546 96),Z3614,(R Z6950 u18 18),(R u96 Z1546 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1560 96),Z3620,(R Z6958 u18 18)⟩,⟨(R u1 Z408 1),(R (R (R Z2107 u33 33) u42 42) u57 57),Z4923,(R (R Z7536 u18 18) u58 58)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u113 Z2612 113),(R Z5277 u102 102),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1215 32),(R (R Z3184 u54 54) u58 58),(R (R Z6222 u58 58) u74 74),(R u32 Z1215 32)⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),(R u96 Z1646 96),Z3762,(R (R Z7092 u18 18) u58 58)⟩,⟨(R Z536 u3 3),Z2231,Z5046,Z7576⟩,⟨Z1027,Z2796,Z5697,Z1027⟩,⟨(R u89 (R Z1301 u81 81) 89),(R u112 (R u96 Z3306 96) 112),Z6434,(R u89 (R Z1301 u81 81) 89)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),(R Z1817 u97 97),Z3874,(R Z7215 u74 74)⟩,⟨(R u13 Z624 13),(R Z2344 u77 77),Z5132,(R u13 Z624 13)⟩,⟨(R (R Z1121 u18 18) u54 54),(R u113 Z2936 113),Z6022,(R (R Z1121 u18 18) u54 54)⟩,⟨(R u89 Z1397 89),Z3351,Z6694,(R u89 Z1397 89)⟩⟩,⟨⟨Z310,(R u101 Z2007 101),Z4773,Z7330⟩,⟨(R Z772 u77 77),(R u112 Z2430 112),Z5223,(R Z772 u77 77)⟩,⟨Z1175,Z3105,(R Z6114 u18 18),Z1175⟩,⟨(R u89 Z1497 89),Z3501,(R Z6815 u58 58),(R u89 Z1497 89)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1581 32),Z3647,Z6969⟩,⟨(R u1 Z421 1),(R u106 (R u98 Z2167 98) 106),Z4932,(R (R Z7549 u18 18) u58 58)⟩,⟨Z980,(R u113 Z2616 113),Z5302,Z980⟩,⟨(R u96 Z1235 96),Z3211,Z6258,(R u96 Z1235 96)⟩⟩,⟨⟨Z194,(R u96 Z1653 96),Z3823,(R Z7142 u58 58)⟩,⟨Z560,(R Z2238 u108 108),(R Z5064 u102 102),Z7604⟩,⟨(R Z1040 u116 116),Z2822,Z5744,(R Z1040 u116 116)⟩,⟨(R u89 (R Z1306 u81 81) 89),Z3319,Z6458,(R u89 (R Z1306 u81 81) 89)⟩⟩,⟨⟨Z262,(R (R (R u100 Z1869 100) u108 108) u116 116),Z3878,(R Z7234 u74 74)⟩,⟨(R u13 Z640 13),(R u48 Z2362 48),Z5145,(R u13 Z640 13)⟩,⟨(R u118 Z1128 118),(R u106 Z2991 106),Z6038,(R u118 Z1128 118)⟩,⟨(R u89 Z1402 89),Z3385,(R Z6717 u18 18),(R u89 Z1402 89)⟩⟩,⟨⟨(R Z326 u3 3),(R u101 Z2017 101),Z4799,(R Z7497 u18 18)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2434 112),Z5241,(R u48 (R u32 Z797 32) 48)⟩,⟨Z1186,Z3121,Z6142,Z1186⟩,⟨(R u89 Z1510 89),Z3521,(R Z6898 u58 58),(R u89 Z1510 89)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u96 Z1603 96),Z3675,(R Z7034 u58 58)⟩,⟨(R u89 (R u65 Z452 65) 89),Z2189,Z4946,(R Z7562 u18 18)⟩,⟨(R Z986 u81 81),(R u52 (R u50 Z2643 50) 52),Z5306,(R Z986 u81 81)⟩,⟨(R u96 Z1242 96),Z3258,(R Z6374 u18 18),(R u96 Z1242 96)⟩⟩,⟨⟨(R u13 (R u1 Z205 1) 13),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51),Z3856,(R (R Z7202 u18 18) u74 74)⟩,⟨Z564,(R u13 Z2305 13),Z5069,(R Z7630 u58 58)⟩,⟨(R (R Z1068 u17 17) u53 53),Z2840,Z5958,(R (R Z1068 u17 17) u53 53)⟩,⟨(R u89 Z1338 89),Z3325,Z6486,(R u89 Z1338 89)⟩⟩,⟨⟨Z268,(R (R (R u101 (R Z1920 u97 97) 101) u102 102) u117 117),Z4745,(R Z7308 u18 18)⟩,⟨(R u13 Z678 13),(R u112 (R u106 Z2386 106) 112),Z5183,(R u13 Z678 13)⟩,⟨(R u118 Z1139 118),Z3045,Z6066,(R u118 Z1139 118)⟩,⟨(R u96 Z1444 96),Z3427,(R Z6793 u18 18),(R u96 Z1444 96)⟩⟩,⟨⟨Z354,(R u48 Z2039 48),Z4843,(R Z7503 u18 18)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2474 112),(R Z5259 u102 102),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1193,Z3147,(R Z6170 u74 74),Z1193⟩,⟨(R u32 Z1523 32),Z3528,(R Z6918 u18 18),(R u32 Z1523 32)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u32 Z1642 32),Z3704,(R Z7083 u18 18)⟩,⟨Z518,Z2209,Z4998,(R Z7566 u18 18)⟩,⟨Z1017,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z5536,Z1017⟩,⟨(R u89 Z1286 89),(R u48 (R u32 Z3274 32) 48),(R Z6400 u18 18),(R u89 Z1286 89)⟩⟩,⟨⟨(R u65 Z226 65),(R u100 Z1797 100),Z3869,(R (R Z7211 u18 18) u74 74)⟩,⟨(R (R Z617 u74 74) u108 108),(R u101 Z2329 101),Z5083,(R Z7779 u58 58)⟩,⟨(R (R Z1093 u81 81) u117 117),(R u113 (R u89 Z2928 89) 113),Z5978,(R (R Z1093 u81 81) u117 117)⟩,⟨Z1360,Z3331,Z6594,Z1360⟩⟩,⟨⟨(R (R Z299 u66 66) u102 102),(R (R Z1948 u37 37) u54 54),Z4760,(R Z7318 u18 18)⟩,⟨(R u13 Z735 13),(R u48 Z2409 48),Z5196,(R u13 Z735 13)⟩,⟨Z1160,Z3050,Z6094,Z1160⟩,⟨(R u96 Z1452 96),Z3445,(R Z6802 u18 18),(R u96 Z1452 96)⟩⟩,⟨⟨Z403,(R u112 Z2064 112),Z4910,(R Z7510 u18 18)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R u112 Z2485 112),Z5264,(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1198,Z3158,(R Z6186 u74 74),Z1198⟩,⟨(R u96 Z1547 96),Z3615,(R Z6952 u18 18),(R u96 Z1547 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12957 ok12957)
