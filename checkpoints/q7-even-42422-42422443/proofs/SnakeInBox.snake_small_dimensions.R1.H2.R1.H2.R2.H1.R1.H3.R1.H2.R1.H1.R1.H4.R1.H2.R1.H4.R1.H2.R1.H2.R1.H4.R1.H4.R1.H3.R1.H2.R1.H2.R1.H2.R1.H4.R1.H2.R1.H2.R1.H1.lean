import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s36966 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 972886382169604132) (lf 90117)) (node (lf 24741897609229) (lf 117658683703382) (lf 24741897609229) (lf 24741897609229)) (node (lf 12617996332616565440534) (lf 1135001672419541036) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8121147447) (lf 15571083368) (lf 8121147447) (lf 8121147447))) (node (node (lf 11611021453) (lf 864780748316999696) (lf 118758664765482) (lf 11611021453)) (node (lf 65424633258023) (lf 9297978747454954586128) (lf 65424633258023) (lf 65424633258023)) (node (lf 942183) (lf 1135007169977679926) (lf 942183) (lf 942183)) (node (lf 114852675792889672658419772) (lf 122610043666506) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 119859250946186) (lf 963862690173468712) (lf 14497235026) (lf 119859250946186)) (node (lf 1581247) (lf 864793387331960860) (lf 1581247) (lf 1581247)) (node (lf 7584161833) (lf 131948912312404) (lf 7584161833) (lf 7584161833)) (node (lf 17249018097) (lf 134149546344456) (lf 17249018097) (lf 17249018097))) (node (node (lf 1368103) (lf 981884785264377910) (lf 1044953873959944260) (lf 1368103)) (node (lf 14698504331) (lf 864783493069537320) (lf 14698504331) (lf 14698504331)) (node (lf 7584210991) (lf 990868890211549196) (lf 7584210991) (lf 7584210991)) (node (lf 3178809) (lf 111060070252556) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630814725) (lf 3441009) (lf 6567806593440074252326) (lf 4630814725)) (node (lf 130304812884133) (lf 138551552344160) (lf 130304812884133) (lf 130304812884133)) (node (lf 1794139) (lf 819750795330633774) (lf 1794139) (lf 1794139)) (node (lf 66528440295481) (lf 107758515421240) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 11745222795) (lf 1134996725959720976) (lf 8707908131370195288106) (lf 11745222795)) (node (lf 1405189058262908968) (lf 1134986279256752144) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1990819) (lf 1080966172667183162) (lf 1990819) (lf 1990819)) (node (lf 139104664527037) (lf 129756868477023) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 778263) (lf 837764099630121004) (lf 972880885550907442) (lf 778263)) (node (lf 565315) (lf 119852807913500) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 14967046207) (lf 7449976939) (lf 7449976939)) (node (lf 3244301) (lf 9002893888271801679880) (lf 3244301) (lf 3244301))) (node (node (lf 8486322021408760414342) (lf 107214866743354) (lf 8707908146763358076998) (lf 8486322021408760414342)) (node (lf 1941645) (lf 8855401018067335692328) (lf 1941645) (lf 1941645)) (node (lf 62129856946281) (lf 945846088077295652) (lf 62129856946281) (lf 62129856946281)) (node (lf 3547567) (lf 8117450174931155845132) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541129293831) (lf 3219847) (lf 882796790993584166) (lf 22541129293831)) (node (lf 96218744414351) (lf 6346436645261274316816) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956933029675162) (lf 9298023799943902789678) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284712) (lf 1004418178241675324) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 9731940489) (lf 105564055535644) (lf 15570108472) (lf 9731940489)) (node (lf 7010609527555859234970) (lf 92365419511836) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443580645) (lf 963875879145603136) (lf 16443580645) (lf 16443580645)) (node (lf 974943) (lf 8559919828922833928200) (lf 974943) (lf 974943))) (node (node (lf 1564815) (lf 1116987276527599660) (lf 118760543928376) (lf 1564815)) (node (lf 5302181895) (lf 6862963506918730334248) (lf 5302181895) (lf 5302181895)) (node (lf 15772246187) (lf 1004410478170505224) (lf 15772246187) (lf 15772246187)) (node (lf 3522847) (lf 90169349013516) (lf 3522847) (lf 3522847))) (node (node (lf 128104447402149) (lf 981891934036115520) (lf 1062977069904658536) (lf 128104447402149)) (node (lf 8781650092016033906830) (lf 9150368781461153497132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 14966669354) (lf 16577896691) (lf 16577896691)) (node (lf 3244363) (lf 765702100364902436) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11476770955) (lf 107215269134371) (lf 8707908129171172032550) (lf 11476770955)) (node (lf 1089973376620322978) (lf 9150359758868735950864) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16913244378) (lf 1135002771931267118) (lf 16913244378) (lf 16913244378)) (node (lf 16980598971) (lf 1044942872669577284) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237129) (lf 138551552344092) (lf 127556503011396) (lf 1237129)) (node (lf 11658900736126696767532) (lf 819750793317302300) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16577798375) (lf 9150666030031676768320) (lf 16577798375) (lf 16577798375)) (node (lf 1958079) (lf 93467615510536) (lf 1958079) (lf 1958079))) (node (node (lf 352291) (lf 981891932828155950) (lf 972886383780216892) (lf 352291)) (node (lf 7046995977) (lf 9150368779262130241576) (lf 7046995977) (lf 7046995977)) (node (lf 15906726061) (lf 860280996711710732) (lf 15906726061) (lf 15906726061)) (node (lf 3326251) (lf 8560036924712169029644) (lf 3326251) (lf 3326251))) (node (node (lf 102816082665643) (lf 1117005970372755534) (lf 102816082665643) (lf 102816082665643)) (node (lf 133605361377491) (lf 7600923344060025405484) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250681444) (lf 13288333382) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3424599) (lf 120957285662756) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228003) (lf 972892979239469092) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 1135024766928781398) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804250415315) (lf 981879283209945132) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130803) (lf 16376127604) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140973575) (lf 927848735286345744) (lf 8707709972986590625834) (lf 1140973575)) (node (lf 100617327796375) (lf 7600923328666862616592) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925349) (lf 1135007169977778230) (lf 1925349) (lf 1925349)) (node (lf 139105067245805) (lf 1062960569982378058) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10478164998020239958042) (lf 107213658783784) (lf 134154512400466) (lf 10478164998020239958042)) (node (lf 1581121) (lf 1116994970222805020) (lf 1581121) (lf 1581121)) (node (lf 136904835915945) (lf 1135039055815114836) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162371) (lf 990866690986672136) (lf 3162371) (lf 3162371))) (node (node (lf 88859811120685952352403462) (lf 1080971125167358006) (lf 9003002007648207601732) (lf 88859811120685952352403462)) (node (lf 1663173) (lf 8855301938875533361192) (lf 1663173) (lf 1663173)) (node (lf 7449731119) (lf 1098983321835044876) (lf 7449731119) (lf 7449731119)) (node (lf 3391803) (lf 127552744914956) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4765048839) (lf 3539313) (lf 8707628905994274553894) (lf 4765048839)) (node (lf 1062952877763674276) (lf 1135043456478969976) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 104576584825608357357961290) (lf 7084387489496965791790) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13872528070710259515448) (lf 14496292920) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892968591) (lf 94560953065500) (lf 14496972850) (lf 13892968591)) (node (lf 32439015923739) (lf 1080943082923098128) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315726437) (lf 1080966172667281466) (lf 7315726437) (lf 7315726437)) (node (lf 9445872513900345000124) (lf 1044956066809110620) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319067) (lf 927836092177694764) (lf 882808885621522488) (lf 1319067)) (node (lf 1614019) (lf 138546787287068) (lf 1614019) (lf 1614019)) (node (lf 7449960523) (lf 738665112055087112) (lf 7449960523) (lf 7449960523)) (node (lf 3408145) (lf 9002902895471056437256) (lf 3408145) (lf 3408145))) (node (node (lf 22542605918217) (lf 1135009371618508858) (lf 1098997069891141706) (lf 22542605918217)) (node (lf 15906611341) (lf 1080956277062631464) (lf 15906611341) (lf 15906611341)) (node (lf 1657395039200723052) (lf 1044925280483532836) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3293509) (lf 8707754992490189996044) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740061023700435124228) (lf 3441021) (lf 8117414160427787976742) (lf 9740061023700435124228)) (node (lf 1071961176664260774) (lf 7084306408210998558736) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332555817045) (lf 9298086850338686091310) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058410180968664) (lf 1062972120223285308) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 5570453523) (lf 10939432988) (lf 108864268189756) (lf 5570453523)) (node (lf 9224227823600260169882) (lf 783720896249823260) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906676933) (lf 1116998268757901376) (lf 15906676933) (lf 15906676933)) (node (lf 2105591) (lf 7453223270889304653832) (lf 2105591) (lf 2105591))) (node (node (lf 2214830097) (lf 819750800632234030) (lf 1098987168514752568) (lf 2214830097)) (node (lf 98531217821735768159698950) (lf 7895981175048344272936) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930661) (lf 945830694914506760) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260709) (lf 7305649320498383061004) (lf 3260709) (lf 3260709))) (node (node (lf 127554691580068) (lf 1080971125838446656) (lf 127554691580068) (lf 127554691580068)) (node (lf 1974417) (lf 7600878308063751618604) (lf 1974417) (lf 1974417)) (node (lf 16577880275) (lf 12819251250) (lf 16577880275) (lf 16577880275)) (node (lf 3359055) (lf 972870989006585892) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11476885643) (lf 89619861569552) (lf 107763548586026) (lf 11476885643)) (node (lf 16443138213) (lf 7084333429808762830864) (lf 16443138213) (lf 16443138213)) (node (lf 778327) (lf 7084387493895012302902) (lf 778327) (lf 778327)) (node (lf 16846250171) (lf 909835982755938374) (lf 16846250171) (lf 16846250171))) (node (node (lf 1777825) (lf 878296496611885096) (lf 115462009143366) (lf 1777825)) (node (lf 12685107373) (lf 95663149137948) (lf 12685107373) (lf 12685107373)) (node (lf 16040911015) (lf 113256140800078) (lf 16040911015) (lf 16040911015)) (node (lf 8658067569) (lf 8560054936911655288840) (lf 8658067569) (lf 8658067569))) (node (node (lf 1400995) (lf 1080971124630487086) (lf 1044953873423073340) (lf 1400995)) (node (lf 1663051) (lf 819747496795750440) (lf 1663051) (lf 1663051)) (node (lf 16980517101) (lf 14966423564) (lf 16980517101) (lf 16980517101)) (node (lf 3408175) (lf 6936741460621285212172) (lf 3408175) (lf 3408175))) (node (node (lf 129205167038635) (lf 119859854393428) (lf 129205167038635) (lf 129205167038635)) (node (lf 133055538421954) (lf 864785692898099244) (lf 133055538421954) (lf 133055538421954)) (node (lf 139104933028083) (lf 14966931530) (lf 139104933028083) (lf 139104933028083)) (node (lf 3440987) (lf 846766893926121508) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335435) (lf 3424613) (lf 1044953871812460580) (lf 1335435)) (node (lf 59927477723149) (lf 1117012562409111587) (lf 59927477723149) (lf 59927477723149)) (node (lf 118211661586583) (lf 1116987273641721900) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 882803389875388466) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301723147) (lf 963877532305375248) (lf 8560172049193664806954) (lf 5301723147)) (node (lf 1107989974220161174) (lf 864770299735310352) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1925351) (lf 7896071256936496496698) (lf 1925351) (lf 1925351)) (node (lf 139105067049149) (lf 122610043732050) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 270363) (lf 1116999921246863400) (lf 16376332404) (lf 270363)) (node (lf 96718788228421268288241696) (lf 963875879145439260) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136905372803241) (lf 1080983764853325914) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260675) (lf 7231970428395444469768) (lf 3260675) (lf 3260675))) (node (node (lf 100616656707719) (lf 864793393975787578) (lf 972892981521170502) (lf 100616656707719)) (node (lf 13624713357) (lf 927833888658145320) (lf 13624713357) (lf 13624713357)) (node (lf 16175194287) (lf 105014366765092) (lf 16175194287) (lf 16175194287)) (node (lf 3326269) (lf 1044912086343680012) (lf 3326269) (lf 3326269)))) (node (node (node (lf 13355786375) (lf 3342709) (lf 107763280150566) (lf 13355786375)) (node (lf 1062952877763625100) (lf 783705503086903312) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 138003542139091) (lf 9150422825756193669166) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554793) (lf 127550328922168) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10035172900632860393480) (lf 95660598911004) (lf 134152364916786) (lf 10035172900632860393480)) (node (lf 94905178124558541550600218) (lf 774711497837576220) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852630117) (lf 9298276008120105762874) (lf 7852630117) (lf 7852630117)) (node (lf 1056891) (lf 1062977062656868447) (lf 1056891) (lf 1056891))) (node (node (lf 1826977) (lf 963864889196724268) (lf 1062952873400696888) (lf 1826977)) (node (lf 1613893) (lf 131948912312348) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 860285394489851912) (lf 16040960235) (lf 16040960235)) (node (lf 3244315) (lf 1044953869933412360) (lf 3244315) (lf 3244315))) (node (node (lf 57727112241161) (lf 105558753935395) (lf 990910679370924114) (lf 57727112241161)) (node (lf 43435743043599) (lf 9298239969427482083368) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194345) (lf 765703202493775910) (lf 16175194345) (lf 16175194345)) (node (lf 3227975) (lf 1098997065730392076) (lf 3227975) (lf 3227975)))) (node (node (node (lf 92368641532038) (lf 3383707) (lf 8707745999584586399782) (lf 92368641532038)) (node (lf 1466419) (lf 9150341744470226436112) (lf 1466419) (lf 1466419)) (node (lf 51133398294557) (lf 1116988373153251374) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615707) (lf 1004413780731969604) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838659591) (lf 119859854393372) (lf 127555966140476) (lf 5838659591)) (node (lf 68723839311931) (lf 927836086473162780) (lf 68723839311931) (lf 68723839311931)) (node (lf 9003074085041038983332) (lf 8855401031261475225664) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 2056439) (lf 8707601867903835865096) (lf 2056439) (lf 2056439))) (node (node (lf 6509830161) (lf 864786796906020910) (lf 129756868476984) (lf 6509830161)) (node (lf 1035945575865442498) (lf 9150359772062875484200) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314407980) (lf 990866691188293640) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3211559) (lf 8117306059743079727116) (lf 3211559) (lf 3211559))) (node (node (lf 127554691563656) (lf 1135014321366990912) (lf 127554691563656) (lf 127554691563656)) (node (lf 63227757764691) (lf 9150404810258172526636) (lf 63227757764691) (lf 63227757764691)) (node (lf 16309182643) (lf 12819333180) (lf 16309182643) (lf 16309182643)) (node (lf 3162451) (lf 97867541135396) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1155085) (lf 774708755769425936) (lf 120957688315946) (lf 1155085)) (node (lf 2007229) (lf 8855220860888101011472) (lf 2007229) (lf 2007229)) (node (lf 1827023) (lf 864791189650931766) (lf 1827023) (lf 1827023)) (node (lf 68727732084829) (lf 118760544133190) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1269787) (lf 864783491727163427) (lf 129755660517446) (lf 1269787)) (node (lf 16980123837) (lf 1080959575597105180) (lf 16980123837) (lf 16980123837)) (node (lf 9076870068535266164902) (lf 1117005965339394126) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8658034785) (lf 107761266884616) (lf 8658034785) (lf 8658034785))) (node (node (lf 10773348923201055662114) (lf 1135014320159031342) (lf 8707854098070271393852) (lf 10773348923201055662114)) (node (lf 12175256455500754599946) (lf 9297978760649094119464) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104127590573) (lf 882782499154460684) (lf 139104127590573) (lf 139104127590573)) (node (lf 3162419) (lf 8117333081340843999244) (lf 3162419) (lf 3162419))) (node (node (lf 129205167022219) (lf 131948912214051) (lf 129205167022219) (lf 129205167022219)) (node (lf 64327135158341) (lf 927836087681400876) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980582645) (lf 1769567) (lf 16980582645) (lf 16980582645)) (node (lf 3244381) (lf 972880884611383332) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 2483101701) (lf 3342701) (lf 9003001990056021557284) (lf 2483101701)) (node (lf 103915460059277) (lf 131952334995552) (lf 103915460059277) (lf 103915460059277)) (node (lf 9076798002144061472918) (lf 9298276000423524368428) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 1004413779524010034) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956875) (lf 107212048171024) (lf 8560181056392919564330) (lf 9731956875)) (node (lf 66524816023607) (lf 981863889644453904) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990891) (lf 9150449853951027707962) (lf 1990891) (lf 1990891)) (node (lf 141304224653533) (lf 1099000918718709842) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 221207) (lf 783720897659125804) (lf 129757942218856) (lf 221207)) (node (lf 1153027620231151776) (lf 1116998268757737500) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1117020816129425576) (lf 1117024657037197408) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3326211) (lf 7305793433487435923464) (lf 3326211) (lf 3326211))) (node (node (lf 127005338427527) (lf 107214866645050) (lf 1098997069622706246) (lf 127005338427527)) (node (lf 1941701) (lf 1080956277062533160) (lf 1941701) (lf 1941701)) (node (lf 16040911023) (lf 1004410480049553444) (lf 16040911023) (lf 16040911023)) (node (lf 3440961) (lf 8707709956493916209164) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 120957419880486) (lf 13355901063)) (node (lf 11142112669538808283150) (lf 79170474573840) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 138003407855771) (lf 8043645202929371578414) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956283609) (lf 891817742196850748) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1224996691971768328) (lf 100066497314844) (lf 13556596792) (lf 1224996691971768328)) (node (lf 138001394393259) (lf 864783491727163420) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852564517) (lf 927847082797678656) (lf 7852564517) (lf 7852564517)) (node (lf 1007735) (lf 76974940848136) (lf 1007735) (lf 1007735))) (node (node (lf 1826971) (lf 94568939520044) (lf 990899676335603768) (lf 1826971)) (node (lf 15302435010) (lf 1135039055815114780) (lf 15302435010) (lf 15302435010)) (node (lf 16040943819) (lf 860290892048072712) (lf 16040943819) (lf 16040943819)) (node (lf 3490077) (lf 8707854069482969071624) (lf 3490077) (lf 3490077))) (node (node (lf 57728185999369) (lf 963877535526600768) (lf 9003002015344788996178) (lf 57728185999369)) (node (lf 13893198023) (lf 7084333445201925619756) (lf 13893198023) (lf 13893198023)) (node (lf 1990771) (lf 118758396649510) (lf 1990771) (lf 1990771)) (node (lf 3457353) (lf 91270471270436) (lf 3457353) (lf 3457353)))) (node (node (node (lf 5033271307) (lf 3539327) (lf 1044953871946678310) (lf 5033271307)) (node (lf 11289920815357025861650) (lf 6862963493724590800912) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725987057693) (lf 981880382721572910) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255135803) (lf 122610043617348) (lf 8255135803) (lf 8255135803))) (node (node (lf 1761431) (lf 131952334995484) (lf 111063828348996) (lf 1761431)) (node (lf 35738221912093) (lf 94564442800156) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047274567) (lf 9298140903429819285568) (lf 7047274567) (lf 7047274567)) (node (lf 2023663) (lf 6936723444023752441864) (lf 2023663) (lf 2023663))) (node (node (lf 12953329809) (lf 95668451049518) (lf 7305793462074738245692) (lf 12953329809)) (node (lf 8486466157489704943750) (lf 7084333443002902364200) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177963) (lf 1099000913752653832) (lf 16175177963) (lf 16175177963)) (node (lf 3424553) (lf 6272640659568023879692) (lf 3424553) (lf 3424553))) (node (node (lf 32438747488267) (lf 113260637192270) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033618214931) (lf 837764095133827116) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867109) (lf 13154902084) (lf 68727597867109) (lf 68727597867109)) (node (lf 3391829) (lf 108862657576996) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9887652990688889487364) (lf 819744752043212816) (lf 801734195918815274) (lf 9887652990688889487364)) (node (lf 31339772796967) (lf 7084369458605781860368) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450695200) (lf 9150512902146787754038) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329366077) (lf 1099000917913403462) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85232590957988797898440714) (lf 927833893154439208) (lf 120959835799626) (lf 85232590957988797898440714)) (node (lf 532543) (lf 100061195714588) (lf 532543) (lf 532543)) (node (lf 66528037642341) (lf 119853210615892) (lf 66528037642341) (lf 66528037642341)) (node (lf 8657838145) (lf 14496628744) (lf 8657838145) (lf 8657838145))) (node (node (lf 11611218085) (lf 878307492667850806) (lf 8117477227315245695044) (lf 11611218085)) (node (lf 14698537163) (lf 8855274917277769089064) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 909804096918732812) (lf 1957999) (lf 1957999)) (node (lf 3309875) (lf 9395699724) (lf 3309875) (lf 3309875))) (node (node (lf 8633913990596238000266) (lf 136352529055828) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1531287651155091524) (lf 981879282807242796) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 2023543) (lf 14764728412) (lf 2023543) (lf 2023543)) (node (lf 3408225) (lf 972885282657959972) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 8707755005684329529380) (lf 155653)) (node (lf 59926403964965) (lf 117660831187030) (lf 59926403964965) (lf 59926403964965)) (node (lf 12618104422856248672278) (lf 963864884700430380) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986896951) (lf 15839256684) (lf 7986896951) (lf 7986896951))) (node (node (lf 94567664820362) (lf 864770297789153296) (lf 1062942977796014122) (lf 94567664820362)) (node (lf 65424633258007) (lf 7084387473004291375120) (lf 65424633258007) (lf 65424633258007)) (node (lf 942187) (lf 9150566945342316298294) (lf 942187) (lf 942187)) (node (lf 114852675792889672658288700) (lf 990902975072010314) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569869) (lf 963877533915988008) (lf 120960372670546) (lf 51131384569869)) (node (lf 1564859) (lf 102260219002908) (lf 1564859) (lf 1564859)) (node (lf 8121032745) (lf 136347495694420) (lf 8121032745) (lf 8121032745)) (node (lf 17249018049) (lf 846751500763332616) (lf 17249018049) (lf 17249018049))) (node (node (lf 30239724216359) (lf 981891933365026870) (lf 1062968272469459012) (lf 30239724216359)) (node (lf 129207314800843) (lf 7896071247040891846696) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960527) (lf 1044912086343999500) (lf 7449960527) (lf 7449960527)) (node (lf 3211577) (lf 115458116829196) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1105927) (lf 3457393) (lf 765703199876530214) (lf 1105927)) (node (lf 130303739076749) (lf 1117024662070427760) (lf 130303739076749) (lf 130303739076749)) (node (lf 51133398278219) (lf 819750796135940142) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926621122617) (lf 122608700391480) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 13892706443) (lf 1135014318145765392) (lf 11945836594) (lf 13892706443)) (node (lf 1531963) (lf 963849491537641488) (lf 1531963) (lf 1531963)) (node (lf 1597603) (lf 1135009369000935482) (lf 1597603) (lf 1597603)) (node (lf 139104127525053) (lf 129757339123820) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 516111) (lf 878304193461829676) (lf 972885283597484082) (lf 516111)) (node (lf 581699) (lf 6443139100) (lf 581699) (lf 581699)) (node (lf 8255283307) (lf 860264503768612872) (lf 8255283307) (lf 8255283307)) (node (lf 3293453) (lf 7748524298456525225992) (lf 3293453) (lf 3293453))) (node (node (lf 8486322024707295297670) (lf 1080966176089964602) (lf 9003074066341757288518) (lf 8486322024707295297670)) (node (lf 15906611397) (lf 981877084186689576) (lf 15906611397) (lf 15906611397)) (node (lf 13577380161132323242088) (lf 118758262431780) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3178821) (lf 8560172032700990390284) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1140924423) (lf 3375485) (lf 7231970444888118886438) (lf 1140924423)) (node (lf 131403384971431) (lf 6420223621556246741008) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029609626) (lf 927837186387722286) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410315284696) (lf 118760075132988) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10805715081) (lf 107215269134364) (lf 15838576696) (lf 10805715081)) (node (lf 9224227824150620029098) (lf 1080956277062172700) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638241477) (lf 981890277923520576) (lf 15638241477) (lf 15638241477)) (node (lf 909407) (lf 9002641686692668473352) (lf 909407) (lf 909407))) (node (node (lf 1826959) (lf 1116999921515298860) (lf 990900775847247928) (lf 1826959)) (node (lf 6912925767) (lf 7084324435803647606824) (lf 6912925767) (lf 6912925767)) (node (lf 9224444023324234301610) (lf 891787499385962504) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178789) (lf 738667308461096972) (lf 3178789) (lf 3178789))) (node (node (lf 128104447402121) (lf 105564055797824) (lf 1099005866923688040) (lf 128104447402121)) (node (lf 1974479) (lf 9297942734051098345516) (lf 1974479) (lf 1974479)) (node (lf 16846332147) (lf 801734198536060970) (lf 16846332147) (lf 16846332147)) (node (lf 3260747) (lf 6936741473815424745508) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13624254603) (lf 113262784528419) (lf 97867943788586) (lf 13624254603)) (node (lf 12685041829) (lf 9297933711458680799248) (lf 12685041829) (lf 12685041829)) (node (lf 1826911) (lf 9150666020136072118318) (lf 1826911) (lf 1826911)) (node (lf 16846315739) (lf 1062957271447494724) (lf 16846315739) (lf 16846315739))) (node (node (lf 1777815) (lf 774711497837576227) (lf 129755526299716) (lf 1777815)) (node (lf 12953559227) (lf 837765192095219740) (lf 12953559227) (lf 12953559227)) (node (lf 15638257863) (lf 9298239982621621616704) (lf 15638257863) (lf 15638257863)) (node (lf 9445859000902036996286) (lf 7231889363602151653384) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 417827) (lf 95668451147822) (lf 8560181066288524214332) (lf 417827)) (node (lf 180326886850628) (lf 9297942731852075089960) (lf 180326886850628) (lf 180326886850628)) (node (lf 139104396091621) (lf 765688908842614796) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375405) (lf 93467883945996) (lf 3375405) (lf 3375405))) (node (node (lf 96218878664843) (lf 1135020368882270286) (lf 96218878664843) (lf 96218878664843)) (node (lf 1089990970954113218) (lf 864785692092792876) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13724918087124272316500) (lf 14966898758) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3473751) (lf 127554355527716) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138823) (lf 3260771) (lf 8117513238520078680100) (lf 1138823)) (node (lf 33538124849165) (lf 119857706958938) (lf 33538124849165) (lf 33538124849165)) (node (lf 119311441748119) (lf 8855419034664868462636) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130791) (lf 16375513183) (lf 16712130791) (lf 16712130791))) (node (node (lf 3154255887) (lf 89619862028304) (lf 7305793452179133595690) (lf 3154255887)) (node (lf 135801968418983) (lf 864770298930003984) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990885) (lf 9298276005921082507318) (lf 1990885) (lf 1990885)) (node (lf 139105067245789) (lf 1062972121162809418) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736280076) (lf 1116985074618007587) (lf 14765719644) (lf 85837127663781805736280076)) (node (lf 70922862567481) (lf 1135009369000722460) (lf 70922862567481) (lf 70922862567481)) (node (lf 136905372803301) (lf 1135043453861691476) (lf 136905372803301) (lf 136905372803301)) (node (lf 3187075) (lf 1044909887320424456) (lf 3187075) (lf 3187075))) (node (node (lf 100617059377319) (lf 1116999922186387510) (lf 8707908145663846449220) (lf 100617059377319)) (node (lf 1810635) (lf 9150449844055423057960) (lf 1810635) (lf 1810635)) (node (lf 16175194347) (lf 12819136548) (lf 16175194347) (lf 16175194347)) (node (lf 3473723) (lf 129751768203276) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9597689991) (lf 3178869) (lf 97867675353126) (lf 9597689991)) (node (lf 1062944631225090188) (lf 1135043458626453624) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 104575551798932480008470554) (lf 837765193840148526) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 13872496543863466164280) (lf 14967046200) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7600842263877932630150) (lf 94568939094044) (lf 120958225186866) (lf 7600842263877932630150)) (node (lf 67623924949035) (lf 1116971880478933008) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852597349) (lf 1116994970223116346) (lf 7852597349) (lf 7852597349)) (node (lf 9445872513899808129212) (lf 1062970465587028060) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319063) (lf 927848737165393964) (lf 891816085010481208) (lf 1319063)) (node (lf 1630403) (lf 117654187327516) (lf 1630403) (lf 1630403)) (node (lf 8255266891) (lf 1004392885984198664) (lf 8255266891) (lf 8255266891)) (node (lf 3457297) (lf 8117513223126915891208) (lf 3457297) (lf 3457297))) (node (node (lf 57727112241189) (lf 1135014320964337722) (lf 8560280153176907939914) (lf 57727112241189)) (node (lf 1062970471896088716) (lf 1116985074618466344) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1657395039200723048) (lf 1062939679261450276) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3342661) (lf 972892977628856332) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9731907719) (lf 3506557) (lf 8560136018197622521894) (lf 9731907719)) (node (lf 1071961176664260750) (lf 756683907872915472) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725987057755) (lf 963865983540953134) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056315) (lf 1099000917242314812) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 13086916636) (lf 115461338054716) (lf 1237015)) (node (lf 1548349) (lf 819749693805658140) (lf 1548349) (lf 1548349)) (node (lf 15906676901) (lf 1135012667535818816) (lf 15906676901) (lf 15906676901)) (node (lf 2105583) (lf 972867688592605192) (lf 2105583) (lf 2105583))) (node (node (lf 4362346525) (lf 878301994572759086) (lf 118761349333048) (lf 4362346525)) (node (lf 127008023109831) (lf 8043555127638289121320) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930605) (lf 1004418174752014344) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309861) (lf 7453223273088327909388) (lf 3309861) (lf 3309861))) (node (node (lf 1044928033423917192) (lf 1116998271643877440) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16107815056) (lf 819749695819005996) (lf 16107815056) (lf 16107815056)) (node (lf 16577880243) (lf 14966734898) (lf 16577880243) (lf 16577880243)) (node (lf 3440975) (lf 8117333094534983532580) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13624369291) (lf 107212047613968) (lf 108863060230186) (lf 13624369291)) (node (lf 2007219) (lf 783705505637187600) (lf 2007219) (lf 2007219)) (node (lf 778319) (lf 837769592691966006) (lf 778319) (lf 778319)) (node (lf 16846119099) (lf 1004413780866187334) (lf 16846119099) (lf 16846119099))) (node (node (lf 1777801) (lf 819747502097350696) (lf 14497136710) (lf 1777801)) (node (lf 16980091067) (lf 963865983540641820) (lf 16980091067) (lf 16980091067)) (node (lf 16577781959) (lf 1080977167783460942) (lf 16577781959) (lf 16577781959)) (node (lf 8658067553) (lf 97865662087176) (lf 8658067553) (lf 8658067553))) (node (node (lf 1466531) (lf 1116988376039227438) (lf 1062968271932588092) (lf 1466531)) (node (lf 58829979639883) (lf 819747497601056808) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091565) (lf 105012756152332) (lf 139104396091565) (lf 139104396091565)) (node (lf 3440943) (lf 7231889365801174908940) (lf 3440943) (lf 3440943))) (node (node (lf 129204227498123) (lf 6443139107) (lf 129204227498123) (lf 129204227498123)) (node (lf 1089990970954113218) (lf 8855301941074556616748) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712114419) (lf 14094426194) (lf 16712114419) (lf 16712114419)) (node (lf 3473755) (lf 118758262112292) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597579) (lf 3506539) (lf 1062968270321975332) (lf 1597579)) (node (lf 11068532865973856059404) (lf 1117012567442522202) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 9076798002144061571270) (lf 1135001672419639340) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880247) (lf 1004410480989077554) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154239495) (lf 981874338628845584) (lf 8707746001783609655338) (lf 3154239495)) (node (lf 1107989974220062870) (lf 8855301925681393827856) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990887) (lf 8043645209526441345082) (lf 1990887) (lf 1990887)) (node (lf 141304224719085) (lf 990907373118521426) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270359) (lf 1134999476013858856) (lf 127558113624156) (lf 270359)) (node (lf 11806492703664705601568) (lf 981890277923356700) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1117024664621465828) (lf 1117012562409160794) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3285391) (lf 7305757404690416893960) (lf 3285391) (lf 3285391))) (node (node (lf 127005875314855) (lf 878307492936286266) (lf 990910678565617734) (lf 127005875314855)) (node (lf 15906611403) (lf 9150512894450206359592) (lf 15906611403) (lf 15906611403)) (node (lf 16040943823) (lf 846766896274964516) (lf 16040943823) (lf 16040943823)) (node (lf 3350935) (lf 1062926485121597452) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 111061815083046) (lf 11208351879)) (node (lf 1433647) (lf 819734300642738192) (lf 1433647) (lf 1433647)) (node (lf 121510733439131) (lf 9297996778346138517550) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775554777) (lf 129749620613176) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1224988445433233416) (lf 95668450738204) (lf 12616958008) (lf 1224988445433233416)) (node (lf 94905178124557991190806554) (lf 783718697226534940) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7315693637) (lf 927847081992372288) (lf 7315693637) (lf 7315693637)) (node (lf 1056887) (lf 1099008066416705644) (lf 1056887) (lf 1056887))) (node (node (lf 1269911) (lf 963877534184423468) (lf 891820483057057848) (lf 1269911)) (node (lf 6778691653) (lf 136347495694364) (lf 6778691653) (lf 6778691653)) (node (lf 16846266603) (lf 105012487716872) (lf 16846266603) (lf 16846266603)) (node (lf 3375389) (lf 1062968268442927112) (lf 3375389) (lf 3375389))) (node (node (lf 31338833158153) (lf 105564055699520) (lf 1044953874899468370) (lf 31338833158153)) (node (lf 12322848423038629232654) (lf 9298275998224501112872) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175177961) (lf 12819152934) (lf 16175177961) (lf 16175177961)) (node (lf 3375433) (lf 8707854071681992327180) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1138699) (lf 3408255) (lf 8560199068592405823526) (lf 1138699)) (node (lf 32439284424723) (lf 9297915697060171284496) (lf 32439284424723) (lf 32439284424723)) (node (lf 68725718605853) (lf 1135002771931168814) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615675) (lf 945863680263340100) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 6442737692) (lf 129754989428796) (lf 5838921751)) (node (lf 33539064438813) (lf 94563637493788) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892455) (lf 9298122889031309770816) (lf 1892455) (lf 1892455)) (node (lf 2056431) (lf 9002749773083725561864) (lf 2056431) (lf 2056431))) (node (node (lf 6510092321) (lf 878307492130979886) (lf 134154915053624) (lf 6510092321)) (node (lf 963883583311200390) (lf 9297933724652820332584) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788191944845590572) (lf 1004423672310235144) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3227943) (lf 8560027917512914272268) (lf 3227943) (lf 3227943))) (node (node (lf 1400875) (lf 113262784577614) (lf 1400875) (lf 1400875)) (node (lf 47834460741651) (lf 9297978762848117375020) (lf 47834460741651) (lf 47834460741651)) (node (lf 9224480056519836713138) (lf 12617244732) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3227987) (lf 11006312484) (lf 3227987) (lf 3227987)))) (node (node (node (lf 15944059559941) (lf 878296495001272336) (lf 127554758180906) (lf 15944059559941)) (node (lf 2007205) (lf 9150368766067990708240) (lf 2007205) (lf 2007205)) (node (lf 1585337444088922204) (lf 864791190456238134) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 68727732019261) (lf 122610043633734) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3959660571) (lf 864783498371137576) (lf 134153707094086) (lf 3959660571)) (node (lf 139101174472877) (lf 1116988373152940060) (lf 139101174472877) (lf 139101174472877)) (node (lf 1908841) (lf 1135020364117311566) (lf 1908841) (lf 1908841)) (node (lf 8658034753) (lf 108860778528776) (lf 8658034753) (lf 8658034753))) (node (node (lf 88255274378863047984037892) (lf 837769597188259894) (lf 972886384317087812) (lf 88255274378863047984037892)) (node (lf 12175328513094792527882) (lf 7084387486198430908456) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906676909) (lf 1004410478438940684) (lf 15906676909) (lf 15906676909)) (node (lf 3195187) (lf 8560054939110678544396) (lf 3195187) (lf 3195187))) (node (node (lf 6862972516324592599178) (lf 131952334995540) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327672045637) (lf 8855364991469339918380) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114405) (lf 1827032) (lf 16712114405) (lf 16712114405)) (node (lf 3277149) (lf 8117414159328276348964) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 4630585349) (lf 3285391) (lf 8707908128071660404772) (lf 4630585349)) (node (lf 130304812884139) (lf 131954482479200) (lf 130304812884139) (lf 130304812884139)) (node (lf 9076798001593970114710) (lf 6863008546213539004462) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 1044932977064927282) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956871) (lf 1080953530431176720) (lf 8707755008982864412714) (lf 9731956871)) (node (lf 66524279136297) (lf 79171280338960) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925315) (lf 9298023806540972556346) (lf 1925315) (lf 1925315)) (node (lf 141304224653501) (lf 120960775348316) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 221199) (lf 878297596391964716) (lf 134155988795496) (lf 221199)) (node (lf 1153027620231151776) (lf 1135012667535654940) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1117024664621465768) (lf 1135039055815114848) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3211529) (lf 7748515291257270468616) (lf 3211529) (lf 3211529))) (node (node (lf 6715398561535624495238) (lf 963877535123947578) (lf 8560280150977884684358) (lf 6715398561535624495238)) (node (lf 1613965) (lf 1116985074618368040) (lf 1613965) (lf 1613965)) (node (lf 16040714415) (lf 891802892548751396) (lf 16040714415) (lf 16040714415)) (node (lf 3473729) (lf 7305793435686459179020) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13356032135) (lf 3506553) (lf 127554489745446) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 79171279880208) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138003407790235) (lf 864786792409727022) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905641238745) (lf 909830485197799484) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 9731956877) (lf 107214597963804) (lf 14093533240) (lf 9731956877)) (node (lf 102816351084699) (lf 927833887449874460) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778560549) (lf 8855365002464456196160) (lf 6778560549) (lf 6778560549)) (node (lf 1007727) (lf 630578718380752904) (lf 1007727) (lf 1007727))) (node (node (lf 1237135) (lf 107213927219244) (lf 1044942872669356088) (lf 1237135)) (node (lf 1630279) (lf 1135043453861691420) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 846751503112175624) (lf 16040943787) (lf 16040943787)) (node (lf 3522845) (lf 9003001974662858768392) (lf 3522845) (lf 3522845))) (node (node (lf 10920940888539839889416) (lf 981890277923356707) (lf 8707908153360427843666) (lf 10920940888539839889416)) (node (lf 13893197967) (lf 7600842279266732589100) (lf 13893197967) (lf 13893197967)) (node (lf 7852679251) (lf 990883183862710310) (lf 7852679251) (lf 7852679251)) (node (lf 3539273) (lf 6936723459416915230756) (lf 3539273) (lf 3539273)))) (node (node (node (lf 5033517067) (lf 89619861889040) (lf 1098997067475222566) (lf 5033517067)) (node (lf 12550856883) (lf 7084324422609508073488) (lf 12550856883) (lf 12550856883)) (node (lf 68725718556701) (lf 9298140893534214635566) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599027) (lf 990899676335603775) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 131954482479132) (lf 115461874925636) (lf 12282159239)) (node (lf 68723839311917) (lf 1080958476085461020) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047274535) (lf 1080969471202164800) (lf 7047274535) (lf 7047274535)) (node (lf 2023647) (lf 8117315064743311228936) (lf 2023647) (lf 2023647))) (node (node (lf 1335331) (lf 107214061338670) (lf 972885284268572732) (lf 1335331)) (node (lf 7047012421) (lf 7600842277067709333544) (lf 7047012421) (lf 7047012421)) (node (lf 132507057873069) (lf 738667311078342668) (lf 132507057873069) (lf 132507057873069)) (node (lf 3162411) (lf 91268860657676) (lf 3162411) (lf 3162411))) (node (node (lf 58827831894059) (lf 113262784675918) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438020456222141603906) (lf 8855274919476792344620) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867093) (lf 13154115652) (lf 68727597867093) (lf 68727597867093)) (node (lf 3424597) (lf 111061680865316) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9887652997285959254020) (lf 878301992559493136) (lf 6936777505910978658346) (lf 9887652997285959254020)) (node (lf 31339772796951) (lf 819734302656217104) (lf 31339772796951) (lf 31339772796951)) (node (lf 1585337444088922144) (lf 100062001266742) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 68727329235005) (lf 945866978798223434) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627467) (lf 927848736896958504) (lf 127556905664586) (lf 12550627467)) (node (lf 516155) (lf 1080963973643681820) (lf 516155) (lf 516155)) (node (lf 8121032805) (lf 1080983764853276756) (lf 8121032805) (lf 8121032805)) (node (lf 17249050873) (lf 120955406614536) (lf 17249050873) (lf 17249050873))) (node (node (lf 15369314469) (lf 927848737836482614) (lf 972892981386952772) (lf 15369314469)) (node (lf 15772278987) (lf 9150422822457658785832) (lf 15772278987) (lf 15772278987)) (node (lf 7584211051) (lf 945860934504169484) (lf 7584211051) (lf 7584211051)) (node (lf 3326259) (lf 103363488743436) (lf 3326259) (lf 3326259))) (node (node (lf 8633913991695749628042) (lf 138549404860500) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1761367) (lf 94564443127852) (lf 1761367) (lf 1761367)) (node (lf 8121147507) (lf 14967079004) (lf 8121147507) (lf 8121147507)) (node (lf 3440993) (lf 8117450188125295378468) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 286725) (lf 3162467) (lf 9002902910864219226148) (lf 286725)) (node (lf 33538124898317) (lf 1080981571400237142) (lf 33538124898317) (lf 33538124898317)) (node (lf 12618104422856248573974) (lf 8855401020266358947884) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986798647) (lf 15838576735) (lf 7986798647) (lf 7986798647))) (node (node (lf 1171471) (lf 878307490117713936) (lf 972880885014036522) (lf 1171471)) (node (lf 65424633159703) (lf 837748701971038224) (lf 65424633159703) (lf 65424633159703)) (node (lf 106994141370981130044981282) (lf 1080963973644025910) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 114852675792889672121417788) (lf 1004423676739420234) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10478020867438799962124) (lf 981877088682983464) (lf 127557442535506) (lf 10478020867438799962124)) (node (lf 1564855) (lf 102261024309276) (lf 1564855) (lf 1564855)) (node (lf 136905372803303) (lf 138546787385428) (lf 136905372803303) (lf 136905372803303)) (node (lf 17248952513) (lf 882780298319167496) (lf 17248952513) (lf 17248952513))) (node (node (lf 88859811120685952419553314) (lf 100066497658934) (lf 1098997069488488516) (lf 88859811120685952419553314)) (node (lf 120410416439435) (lf 8043645199630836695080) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960495) (lf 1044957718492545036) (lf 7449960495) (lf 7449960495)) (node (lf 3277113) (lf 14496661516) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 6936741474914936373286) (lf 2617319431)) (node (lf 130304812884109) (lf 1135039058432458864) (lf 130304812884109) (lf 130304812884109)) (node (lf 67626206978131) (lf 8855256906177794457646) (lf 67626206978131) (lf 67626206978131)) (node (lf 66528306077753) (lf 122608834625592) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745222791) (lf 92369915805724) (lf 103366038880306) (lf 11745222791)) (node (lf 33539064487979) (lf 981863890047156240) (lf 33539064487979) (lf 33539064487979)) (node (lf 8929278100447367282850) (lf 963872581281824826) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445872513900345131228) (lf 134154915668084) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 778255) (lf 864785697394393132) (lf 972892980178993202) (lf 778255)) (node (lf 614467) (lf 131948912214044) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 630578720997998600) (lf 7315742795) (lf 7315742795)) (node (lf 3326221) (lf 972886380290555912) (lf 3326221) (lf 3326221))) (node (node (lf 1384489) (lf 1080971125435793466) (lf 8117513259410799607882) (lf 1384489)) (node (lf 14832672909) (lf 8855419032465845207080) (lf 14832672909) (lf 14832672909)) (node (lf 13577380161132323242088) (lf 990882084351082532) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227973) (lf 8707745985290935238668) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1140924421) (lf 3391869) (lf 7453331373773036159014) (lf 1140924421)) (node (lf 131403384971407) (lf 6715371526736136437776) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956382669815962) (lf 927837187193028654) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1121531563521933528) (lf 118759873044540) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 720655664502898824) (lf 113260637044764) (lf 16375513144) (lf 720655664502898824)) (node (lf 9224227824150620029082) (lf 1116985074618007580) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638241445) (lf 105559559405632) (lf 15638241445) (lf 15638241445)) (node (lf 115457138689183988937637950) (lf 90169080578056) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8191210140627507527822) (lf 1135001675037114412) (lf 1044943972181000248) (lf 8191210140627507527822)) (node (lf 5839052807) (lf 7600833269868454576168) (lf 5839052807) (lf 5839052807)) (node (lf 1941613) (lf 909801897895477256) (lf 1941613) (lf 1941613)) (node (lf 3195173) (lf 6936714439023520940044) (lf 3195173) (lf 3195173))) (node (node (lf 128104447385737) (lf 107215269396544) (lf 1099008065946943596) (lf 128104447385737)) (node (lf 1695889) (lf 6863008545114027376684) (lf 1695889) (lf 1695889)) (node (lf 16443662547) (lf 93464864161834) (lf 16443662547) (lf 16443662547)) (node (lf 3293515) (lf 7231889378995314442276) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11476787339) (lf 117660831105059) (lf 11408965674) (lf 11476787339)) (node (lf 1548467) (lf 6715398548333900709904) (lf 1548467) (lf 1548467)) (node (lf 794719) (lf 9298239972726016966702) (lf 794719) (lf 794719)) (node (lf 16846315707) (lf 1098986074036666436) (lf 16846315707) (lf 16846315707))) (node (node (lf 14563860617) (lf 774711505823563816) (lf 134153572876356) (lf 14563860617)) (node (lf 106115557187757) (lf 864786790262095900) (lf 106115557187757) (lf 106115557187757)) (node (lf 15638257831) (lf 9298276011418640646208) (lf 15638257831) (lf 15638257831)) (node (lf 2105473) (lf 7305676339897124077576) (lf 2105473) (lf 2105473))) (node (node (lf 1351843) (lf 107214061436974) (lf 972892980850081852) (lf 1351843)) (node (lf 180326886850568) (lf 6863008542915004121128) (lf 180326886850568) (lf 180326886850568)) (node (lf 16175177957) (lf 12818939916) (lf 16175177957) (lf 16175177957)) (node (lf 3457325) (lf 6567806579146423091212) (lf 3457325) (lf 3457325))) (node (node (lf 129204361732267) (lf 117660831105108) (lf 129204361732267) (lf 129204361732267)) (node (lf 119861130453186) (lf 7896071249239915102252) (lf 119861130453186) (lf 119861130453186)) (node (lf 13724936101522781798484) (lf 13557555274) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3359067) (lf 129753378816036) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 9002956954059747770404) (lf 1335431)) (node (lf 59927477723173) (lf 119859854442586) (lf 59927477723173) (lf 59927477723173)) (node (lf 135804250415303) (lf 9298140892434703007788) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130775) (lf 16376389748) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301739535) (lf 107212048072720) (lf 972885283060613162) (lf 5301739535)) (node (lf 855784546461073558) (lf 7896071233846752313360) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1876163) (lf 7600923351756606799930) (lf 1876163) (lf 1876163)) (node (lf 139105067245757) (lf 1099000918181838922) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10478164998020038606860) (lf 1116985077504344104) (lf 15571026024) (lf 10478164998020038606860)) (node (lf 11806208975238779568160) (lf 927847081589604380) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 132506789388457) (lf 981902372954128470) (lf 132506789388457) (lf 132506789388457)) (node (lf 3219847) (lf 1062924286098341896) (lf 3219847) (lf 3219847))) (node (node (lf 96218610196615) (lf 1135007172595253302) (lf 9003074065242245660740) (lf 96218610196615)) (node (lf 1941707) (lf 9298023796645367906344) (lf 1941707) (lf 1941707)) (node (lf 16175194343) (lf 11006631972) (lf 16175194343) (lf 16175194343)) (node (lf 3506491) (lf 134149814779916) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134560903) (lf 3277173) (lf 11140530214) (lf 10134560903)) (node (lf 1062952877763674252) (lf 756683904920027152) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 104576584825608357357961242) (lf 837765194645454894) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710259417144) (lf 120952655151160) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1187857) (lf 94562496643100) (lf 127555295051826) (lf 1187857)) (node (lf 94902964506261946789871642) (lf 1134986279256850448) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7047258181) (lf 1135009369001033786) (lf 7047258181) (lf 7047258181)) (node (lf 9335178535360133824700) (lf 1062972122370768988) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1319055) (lf 94568939421740) (lf 118759872757816) (lf 1319055)) (node (lf 1663171) (lf 119853210615836) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 747672311309844488) (lf 7181262891) (lf 7181262891)) (node (lf 3490065) (lf 9002956938666584981512) (lf 3490065) (lf 3490065))) (node (node (lf 31338833174537) (lf 927847087293972544) (lf 9003002010946742485066) (lf 31338833174537)) (node (lf 1695823) (lf 1134999473396383784) (lf 1695823) (lf 1695823)) (node (lf 1657395039200706664) (lf 1062972118612672548) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3162439) (lf 1044953870201847820) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11342520455) (lf 3539325) (lf 8707709970787567370278) (lf 11342520455)) (node (lf 1071961176664227982) (lf 756683908678221840) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332555816989) (lf 95663954755630) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615731) (lf 891820484734795844) (lf 8389615731) (lf 8389615731))) (node (node (lf 3691175955) (lf 117660831105052) (lf 14497054780) (lf 3691175955)) (node (lf 35738222026797) (lf 837764092583575580) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443547845) (lf 8043744292016778559552) (lf 16443547845) (lf 16443547845)) (node (lf 2105567) (lf 8117306057544056471560) (lf 2105567) (lf 2105567))) (node (node (lf 6509830173) (lf 837765199141748782) (lf 990907372917112888) (lf 6509830173)) (node (lf 118211393151111) (lf 774711501327269928) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314408036) (lf 118756383383560) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326245) (lf 7748371178268217606156) (lf 3326245) (lf 3326245))) (node (node (lf 1044928033423917192) (lf 1116999922857476160) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1728595) (lf 819749696624312364) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 1564728) (lf 16846315731) (lf 16846315731)) (node (lf 3457359) (lf 8560054952304818077732) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13624500363) (lf 756694357259911184) (lf 111062083518506) (lf 13624500363)) (node (lf 1548453) (lf 8043564121643404345360) (lf 1548453) (lf 1548453)) (node (lf 1827035) (lf 8855274924974350483510) (lf 1827035) (lf 1827035)) (node (lf 9298289549712696230074) (lf 945864779774967878) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14563942537) (lf 837761900606865448) (lf 120959567364166) (lf 14563942537)) (node (lf 139100906021037) (lf 981880382318559260) (lf 139100906021037) (lf 139100906021037)) (node (lf 16577781927) (lf 963883576398102606) (lf 16577781927) (lf 16577781927)) (node (lf 8658067521) (lf 9127264264) (lf 8658067521) (lf 8658067521))) (node (node (lf 1351717) (lf 1116999921649516590) (lf 1098997068951617596) (lf 1351717)) (node (lf 50033081278475) (lf 8855256902879259574312) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175177901) (lf 122604942196748) (lf 16175177901) (lf 16175177901)) (node (lf 3457327) (lf 7305676342096147333132) (lf 3457327) (lf 3457327))) (node (node (lf 102816082649227) (lf 10939531348) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995625029) (lf 9150449846254446313516) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549875) (lf 14966997074) (lf 16980549875) (lf 16980549875)) (node (lf 3490139) (lf 990882084149461028) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 106663500660870) (lf 3178861) (lf 1098997067341004836) (lf 106663500660870)) (node (lf 95119232770189) (lf 1135026963804553306) (lf 95119232770189) (lf 95119232770189)) (node (lf 8191327264458147414166) (lf 9150666019036560490540) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 891817741525762098) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301723143) (lf 981891930814890000) (lf 972886382572257322) (lf 5301723143)) (node (lf 9076653868811560468630) (lf 9150449830861283524624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892547) (lf 864793389479493690) (lf 1892547) (lf 1892547)) (node (lf 141304224719069) (lf 1044950569250971730) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270351) (lf 1135014319756378152) (lf 129757136912476) (lf 270351)) (node (lf 11806492703664705568800) (lf 105559559241756) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9150666052579048063144) (lf 1135026961187078234) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293443) (lf 8117414143935113560072) (lf 3293443) (lf 3293443))) (node (node (lf 100617059360903) (lf 927848738104918074) (lf 1044953874094161990) (lf 100617059360903)) (node (lf 14832722061) (lf 963862685006069800) (lf 14832722061) (lf 14832722061)) (node (lf 16040943791) (lf 1004406082002976804) (lf 16040943791) (lf 16040943791)) (node (lf 3375425) (lf 972880883000770572) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355835527) (lf 3375481) (lf 115459861659686) (lf 13355835527)) (node (lf 25841409253391) (lf 837748699420655632) (lf 25841409253391) (lf 25841409253391)) (node (lf 138003542139035) (lf 864786791604420654) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775456473) (lf 882808887433527356) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1224996691971784716) (lf 95662008287260) (lf 13153894456) (lf 1224996691971784716)) (node (lf 103916399648939) (lf 819747494782369820) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315693605) (lf 7896134310629814681664) (lf 7315693605) (lf 7315693605)) (node (lf 1056879) (lf 6051162634893771505672) (lf 1056879) (lf 1056879))) (node (node (lf 1269903) (lf 981879287706239020) (lf 945863679390810168) (lf 1269903)) (node (lf 5704818693) (lf 138546787385372) (lf 5704818693) (lf 5704818693)) (node (lf 15906726091) (lf 74773166489608) (lf 15906726091) (lf 15906726091)) (node (lf 3391773) (lf 1098997065461956616) (lf 3391773) (lf 3391773))) (node (node (lf 57728185999397) (lf 107215269298240) (lf 1062968273408983122) (lf 57728185999397)) (node (lf 12322920488879339945998) (lf 6715398563727063498796) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248952553) (lf 882796792805621798) (lf 17248952553) (lf 17248952553)) (node (lf 3408201) (lf 8707908114877520871436) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1812045835) (lf 3441023) (lf 8707773021182350671910) (lf 1812045835)) (node (lf 11289920815357227327522) (lf 6420241635954756255760) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 68725987057749) (lf 963865984212058158) (lf 68725987057749) (lf 68725987057749)) (node (lf 8255332443) (lf 1004418178778546244) (lf 8255332443) (lf 8255332443))) (node (node (lf 1237127) (lf 10939531292) (lf 134153036005436) (lf 1237127)) (node (lf 68723570860077) (lf 963864884028997660) (lf 68723570860077) (lf 68723570860077)) (node (lf 7449944167) (lf 981890278326222912) (lf 7449944167) (lf 7449944167)) (node (lf 2056415) (lf 6272640657369000624136) (lf 2056415) (lf 2056415))) (node (node (lf 1319057) (lf 927837191689322542) (lf 1062970465587003448) (lf 1319057)) (node (lf 1035941177349128326) (lf 6715398561528040243240) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429788193594314358828) (lf 1044909887320743944) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3260711) (lf 8707601870102859120652) (lf 3260711) (lf 3260711))) (node (node (lf 32438747504683) (lf 963883583041880142) (lf 32438747504683) (lf 32438747504683)) (node (lf 63228026200147) (lf 7084387488397454164012) (lf 63228026200147) (lf 63228026200147)) (node (lf 2007157) (lf 14966816828) (lf 2007157) (lf 2007157)) (node (lf 3277139) (lf 103365099356196) (lf 3277139) (lf 3277139)))) (node (node (node (lf 24740957921293) (lf 783715955024183312) (lf 129753781469226) (lf 24740957921293)) (node (lf 134153036513444) (lf 9297942718657935556624) (lf 134153036513444) (lf 134153036513444)) (node (lf 1585320401457348640) (lf 8855301946572114755638) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 70926889558109) (lf 990900776048754758) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6107144219) (lf 864783491928686632) (lf 115462277578826) (lf 6107144219)) (node (lf 16980091053) (lf 1135002771930857500) (lf 16980091053) (lf 16980091053)) (node (lf 66528037642343) (lf 117654187327572) (lf 66528037642343) (lf 66528037642343)) (node (lf 8657969249) (lf 111059801817096) (lf 8657969249) (lf 8657969249))) (node (node (lf 10773348921001831055364) (lf 878304194132918326) (lf 8117459212916736180292) (lf 10773348921001831055364)) (node (lf 12175328519691862294538) (lf 837761895305265192) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484269) (lf 891789698409218060) (lf 16980484269) (lf 16980484269)) (node (lf 3227955) (lf 8707628891700623392780) (lf 3227955) (lf 3227955))) (node (node (lf 8633913991695816810658) (lf 131948912214083) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1531274456545771588) (lf 9150512896649229615148) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 16980549861) (lf 14764703807) (lf 16980549861) (lf 16980549861)) (node (lf 3318163) (lf 8707709969688055742500) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 2483134469) (lf 3375473) (lf 9003074047650059616292) (lf 2483134469)) (node (lf 130303739125901) (lf 136352529055840) (lf 130303739125901) (lf 130303739125901)) (node (lf 16711885015) (lf 7084369475098456277038) (lf 16711885015) (lf 16711885015)) (node (lf 2039929) (lf 1099000916571226162) (lf 2039929) (lf 2039929))) (node (node (lf 11745239183) (lf 1080971122617221136) (lf 1062968270724628522) (lf 11745239183)) (node (lf 66524816023593) (lf 1080943082922999824) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925283) (lf 927843784262795322) (lf 1925283) (lf 1925283)) (node (lf 141304224522429) (lf 122610312216668) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 778267) (lf 819749701120606252) (lf 134156257230956) (lf 778267)) (node (lf 140750441922720) (lf 113255335444508) (lf 140750441922720) (lf 140750441922720)) (node (lf 1117024664621449384) (lf 1135043453861691488) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3293449) (lf 972885280778911752) (lf 3293449) (lf 3293449))) (node (node (lf 8486322024707362447522) (lf 981891933633462330) (lf 8707854103567829532742) (lf 8486322024707362447522)) (node (lf 1941725) (lf 1134999473396285480) (lf 1941725) (lf 1941725)) (node (lf 8855513644349823500462) (lf 1004411579561197604) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3506497) (lf 7748515293456293724172) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7305658333200028598407) (lf 3539321) (lf 129753513033766) (lf 7305658333200028598407)) (node (lf 11142328850567594819598) (lf 1080943082922541072) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9224371956933029675210) (lf 8855301942174068244526) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956185305) (lf 1004413780195098684) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 9731956873) (lf 102265520603164) (lf 1769528) (lf 9731956873)) (node (lf 138001260109995) (lf 92364614205468) (lf 138001260109995) (lf 138001260109995)) (node (lf 107598678076773038304034852) (lf 9150512907644345892928) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 1007711) (lf 7231754255613330292744) (lf 1007711) (lf 1007711))) (node (node (lf 1564823) (lf 1080958479508570156) (lf 1062957271447273528) (lf 1564823)) (node (lf 5839118407) (lf 6420241649148895789096) (lf 5839118407) (lf 5839118407)) (node (lf 16846250187) (lf 882810539452432392) (lf 16846250187) (lf 16846250187)) (node (lf 3359007) (lf 8707908112678497615880) (lf 3359007) (lf 3359007))) (node (node (lf 10920940896786378440712) (lf 981890282822516800) (lf 1044956074325377116) (lf 10920940896786378440712)) (node (lf 16040714439) (lf 783720898799976492) (lf 16040714439) (lf 16040714439)) (node (lf 7852679219) (lf 12819185706) (lf 7852679219) (lf 7852679219)) (node (lf 3162443) (lf 8707610890496253411364) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9597722763) (lf 107214597963811) (lf 8560280133385698639910) (lf 9597722763)) (node (lf 16308953267) (lf 774698307187736592) (lf 16308953267) (lf 16308953267)) (node (lf 12839492374438441861204) (lf 1080959575597514798) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980599019) (lf 990899676537126980) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 136352529055772) (lf 14497120324) (lf 14429642887)) (node (lf 68723839311901) (lf 1116987273641295900) (lf 68723839311901) (lf 68723839311901)) (node (lf 6912794663) (lf 1116998268757999680) (lf 6912794663) (lf 6912794663)) (node (lf 2023615) (lf 8707610875103090622472) (lf 2023615) (lf 2023615))) (node (node (lf 303139) (lf 963877534318641198) (lf 8117450201319434911804) (lf 303139)) (node (lf 4765294601) (lf 783718699776720936) (lf 4765294601) (lf 4765294601)) (node (lf 16980484331) (lf 1004392886252634124) (lf 16980484331) (lf 16980484331)) (node (lf 3244331) (lf 747674507715854348) (lf 3244331) (lf 3244331))) (node (node (lf 90068884478223274941366282) (lf 1080977171206242382) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438020455122562727954) (lf 9150422824656682041388) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528306045013) (lf 14966882372) (lf 66528306045013) (lf 66528306045013)) (node (lf 3359063) (lf 115459727441956) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9731940491) (lf 837759150552727568) (lf 846770192461004842) (lf 9731940491)) (node (lf 31339772698647) (lf 819734303461523472) (lf 31339772698647) (lf 31339772698647)) (node (lf 876645) (lf 1080963973643927606) (lf 876645) (lf 876645)) (node (lf 68726792364093) (lf 1004418179181199434) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111115) (lf 92369916166184) (lf 129755928952906) (lf 14698111115)) (node (lf 516151) (lf 1116992771199516700) (lf 516151) (lf 516151)) (node (lf 8121098345) (lf 1117012562409111636) (lf 8121098345) (lf 8121098345)) (node (lf 17249050865) (lf 127552476479496) (lf 17249050865) (lf 17249050865))) (node (node (lf 15369347237) (lf 107214598209590) (lf 8117513256112264724548) (lf 15369347237)) (node (lf 13893197963) (lf 9297996775047603634216) (lf 13893197963) (lf 13893197963)) (node (lf 7584211047) (lf 945832893937762316) (lf 7584211047) (lf 7584211047)) (node (lf 3359031) (lf 107761535320076) (lf 3359031) (lf 3359031))) (node (node (lf 1417261) (lf 138551552344148) (lf 1417261) (lf 1417261)) (node (lf 65426781003847) (lf 1080958476085788716) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147495) (lf 15570108479) (lf 8121147495) (lf 8121147495)) (node (lf 3473761) (lf 8707745998485074772004) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 155659) (lf 3195235) (lf 972888581192892452) (lf 155659)) (node (lf 59927477723179) (lf 1117010368419266646) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311441748167) (lf 9298122878036193493036) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 15839518828) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973579) (lf 927831143100301328) (lf 8117414162626811232298) (lf 1140973579)) (node (lf 93696104730989123407757334) (lf 9297996761853464100880) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892581) (lf 1116992771199860790) (lf 1892581) (lf 1892581)) (node (lf 114852675792886373586534460) (lf 1044946171204460618) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10478164982626875817996) (lf 92369916264488) (lf 129756465823826) (lf 10478164982626875817996)) (node (lf 1564847) (lf 1080966172666970140) (lf 1564847) (lf 1564847)) (node (lf 132506789404841) (lf 1117024657037197396) (lf 132506789404841) (lf 132506789404841)) (node (lf 1157563659344281792) (lf 891787497708126216) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 88859811120682653817520134) (lf 107214598307894) (lf 8560280149878373056580) (lf 88859811120682653817520134)) (node (lf 8634058124478159274122) (lf 864783493874843688) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927759) (lf 1062926485121916940) (lf 7449927759) (lf 7449927759)) (node (lf 3359035) (lf 120955675049996) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 3506545) (lf 8560054953404329705510) (lf 4764803079)) (node (lf 846771849111306380) (lf 1135039060579942512) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 67626072694859) (lf 9297978763947629002798) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872528070710259515496) (lf 14497079352) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13892706439) (lf 107213658325020) (lf 107764085456946) (lf 13892706439)) (node (lf 67624059232299) (lf 9298140877041540218896) (lf 67624059232299) (lf 67624059232299)) (node (lf 1876069) (lf 9298140900131284402234) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345131196) (lf 134155385634932) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 86441664369572614215221262) (lf 878307491996762156) (lf 9003001997752602951730) (lf 86441664369572614215221262)) (node (lf 680003) (lf 136347495596060) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 1004379691844468744) (lf 7315742763) (lf 7315742763)) (node (lf 3375377) (lf 8117459179931387346952) (lf 3375377) (lf 3375377))) (node (node (lf 31338833174565) (lf 1116999922454822970) (lf 990910678834053194) (lf 31338833174565)) (node (lf 15906414733) (lf 9150566937645734903848) (lf 15906414733) (lf 15906414733)) (node (lf 1657386792662171752) (lf 1044940127917113380) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3260741) (lf 8560181039900245147660) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2751602697) (lf 3416479) (lf 972880884745601062) (lf 2751602697)) (node (lf 855780147877691534) (lf 6862945479326081286160) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1810525) (lf 9150512897748741242926) (lf 1810525) (lf 1810525)) (node (lf 1153058410315186392) (lf 1004423675799896124) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3422740499) (lf 113262784528412) (lf 107764756545596) (lf 3422740499)) (node (lf 9224227824150619963546) (lf 1134999473395925020) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443613413) (lf 1080969471202066496) (lf 16443613413) (lf 16443613413)) (node (lf 2105595) (lf 7231862342004387381256) (lf 2105595) (lf 2105595))) (node (node (lf 1318945) (lf 1135014320024813612) (lf 1062958370958917688) (lf 1318945)) (node (lf 47834057990151) (lf 774711500521963560) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930667) (lf 1004413776705437704) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227941) (lf 7231862344203410636812) (lf 3227941) (lf 3227941))) (node (node (lf 92919873962120) (lf 1080969474624847936) (lf 8707908158857985982556) (lf 92919873962120)) (node (lf 16174932113) (lf 7084369473998944649260) (lf 16174932113) (lf 16174932113)) (node (lf 16443662515) (lf 118760074985514) (lf 16443662515) (lf 16443662515)) (node (lf 3342667) (lf 7305676355290286866468) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13624270987) (lf 136352529055779) (lf 103365502009386) (lf 13624270987)) (node (lf 1466533) (lf 6862972500923845558288) (lf 1466533) (lf 1466533)) (node (lf 778331) (lf 9298276001523035996206) (lf 778331) (lf 778331)) (node (lf 16846250203) (lf 1099000917779185732) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319049) (lf 774711499381112872) (lf 111063962566726) (lf 1319049)) (node (lf 139101174472891) (lf 927837185984806940) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040911047) (lf 981897974504915022) (lf 16040911047) (lf 16040911047)) (node (lf 8658067577) (lf 8117333079141820743688) (lf 8658067577) (lf 8658067577))) (node (node (lf 1368227) (lf 1080959579020197934) (lf 990910677894529084) (lf 1368227)) (node (lf 180326886834184) (lf 7084369471799921393704) (lf 180326886834184) (lf 180326886834184)) (node (lf 132507057823917) (lf 9396019212) (lf 132507057823917) (lf 132507057823917)) (node (lf 3359023) (lf 765688906225369100) (lf 3359023) (lf 3359023))) (node (node (lf 102815948431499) (lf 119857706909780) (lf 102815948431499) (lf 102815948431499)) (node (lf 133055269986498) (lf 8043645201829859950636) (lf 133055269986498) (lf 133055269986498)) (node (lf 13724936103172250566740) (lf 13556768842) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3391835) (lf 134151425392676) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597575) (lf 3342691) (lf 990910676283916324) (lf 1597575)) (node (lf 59926403915789) (lf 1080983770423492698) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311441649815) (lf 1080958476085887020) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130743) (lf 1004406082942500914) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154239499) (lf 963859940119330832) (lf 8117450191423830261802) (lf 3154239499)) (node (lf 1107989974220161190) (lf 8043645186436697161744) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1876131) (lf 864793388674187322) (lf 1876131) (lf 1876131)) (node (lf 139105067180221) (lf 118761350226002) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10478164998020239958028) (lf 1116985074618228776) (lf 15839461484) (lf 10478164998020239958028)) (node (lf 11806492703664705601592) (lf 105558753935388) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136904835899561) (lf 1135024762163822678) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227907) (lf 1098953083654176776) (lf 3227907) (lf 3227907))) (node (node (lf 127005338443943) (lf 1135014320695902262) (lf 8117477228414757322822) (lf 127005338443943)) (node (lf 1663117) (lf 927833887852838952) (lf 1663117) (lf 1663117)) (node (lf 16175194319) (lf 14966620196) (lf 16175194319) (lf 16175194319)) (node (lf 3522875) (lf 6936777489418304241676) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208302727) (lf 3309941) (lf 103365233573926) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 774698303697944592) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 104576584825608357357895706) (lf 8855274920576303972398) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872528070710125199416) (lf 127556167467064) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10035172900632860393480) (lf 107213926793244) (lf 129754318340146) (lf 10035172900632860393480)) (node (lf 94905178124558541550665754) (lf 9150666003643397701648) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258149) (lf 9298239979323086733370) (lf 7047258149) (lf 7047258149)) (node (lf 9445872510601273245884) (lf 1099000919389798492) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1564833) (lf 107213927120940) (lf 990895278289027128) (lf 1564833)) (node (lf 1728707) (lf 1135026961187029020) (lf 1728707) (lf 1728707)) (node (lf 109412288176133265261412394) (lf 12818907144) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3522833) (lf 990910674404868104) (lf 3522833) (lf 3522833))) (node (node (lf 57728185999399) (lf 927848738507571264) (lf 9003074068540780544074) (lf 57728185999399)) (node (lf 61028197556295) (lf 9150666016837537234984) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192107241) (lf 1099000915631702052) (lf 132507192107241) (lf 132507192107241)) (node (lf 3211591) (lf 1062968268711362572) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11342585993) (lf 3359103) (lf 972885282792177702) (lf 11342585993)) (node (lf 8781505959233624260750) (lf 8855193839290336739344) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725718605909) (lf 1080959575597416494) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615723) (lf 909834883244310596) (lf 8389615723) (lf 8389615723))) (node (node (lf 5838659603) (lf 119857706909724) (lf 120958896275516) (lf 5838659603)) (node (lf 35738222026781) (lf 864785690750451740) (lf 35738222026781) (lf 35738222026781)) (node (lf 15369543845) (lf 963875879816708160) (lf 15369543845) (lf 15369543845)) (node (lf 2105535) (lf 8560027915313891016712) (lf 2105535) (lf 2105535))) (node (node (lf 4362346513) (lf 878304193596047406) (lf 127557845188664) (lf 4362346513)) (node (lf 127007486173319) (lf 8855211866882985787432) (lf 127007486173319) (lf 127007486173319)) (node (lf 13429734148749317144620) (lf 122610043125768) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3162407) (lf 972867688861040652) (lf 3162407) (lf 3162407))) (node (node (lf 127554691580040) (lf 1135012670153392192) (lf 127554691580040) (lf 127554691580040)) (node (lf 50033618231379) (lf 8855256905078282829868) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 1826872) (lf 16846315699) (lf 16846315699)) (node (lf 3490127) (lf 8707628904894762926116) (lf 3490127) (lf 3490127)))) (node (node (node (lf 7453250302387237781643) (lf 878294295977984016) (lf 14496907306) (lf 7453250302387237781643)) (node (lf 16443220133) (lf 783705506442493968) (lf 16443220133) (lf 16443220133)) (node (lf 1827031) (lf 9297996782744185028662) (lf 1827031) (lf 1827031)) (node (lf 2072701) (lf 1004418178912763974) (lf 2072701) (lf 2072701))) (node (node (lf 118757994446984) (lf 878304193193394216) (lf 127556637229126) (lf 118757994446984)) (node (lf 12953559213) (lf 95663954444316) (lf 12953559213) (lf 12953559213)) (node (lf 15503777959) (lf 981897974907617358) (lf 15503777959) (lf 15503777959)) (node (lf 8658034801) (lf 103363220307976) (lf 8658034801) (lf 8658034801))) (node (node (lf 10773096719422698307588) (lf 1135002774548742190) (lf 8560280145480326545468) (lf 10773096719422698307588)) (node (lf 12175328519692063694914) (lf 9150404808059149271080) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484325) (lf 882810539720867852) (lf 16980484325) (lf 16980484325)) (node (lf 3506479) (lf 972870987395973132) (lf 3506479) (lf 3506479))) (node (node (lf 129205167055019) (lf 13087014996) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045651) (lf 9298023798844391161900) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028069) (lf 1769663) (lf 139104933028069) (lf 139104933028069)) (node (lf 3178845) (lf 1062939679261130788) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 872488965) (lf 3244397) (lf 8707854084876131860516) (lf 872488965)) (node (lf 130303739125925) (lf 1135026965952036954) (lf 130303739125925) (lf 130303739125925)) (node (lf 9076798002144061571222) (lf 9298239971626505338924) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 909824987639660594) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301985295) (lf 89619862126608) (lf 8117459198623085019178) (lf 5301985295)) (node (lf 35737953558569) (lf 9298023783451228373008) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892515) (lf 8855301948771138011194) (lf 1892515) (lf 1892515)) (node (lf 141304224719037) (lf 1098993765584617535) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 778273) (lf 783720904101576748) (lf 134155183489116) (lf 778273)) (node (lf 106115624304800) (lf 1080969471201902620) (lf 106115624304800) (lf 106115624304800)) (node (lf 1080992019110461608) (lf 9298276025712291807322) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3318163) (lf 8560136001704948105224) (lf 3318163) (lf 3318163))) (node (node (lf 127005875364007) (lf 102265520816186) (lf 1062968272603676742) (lf 127005875364007)) (node (lf 1810629) (lf 92365419872296) (lf 1810629) (lf 1810629)) (node (lf 16040911055) (lf 882795693293994020) (lf 16040911055) (lf 16040911055)) (node (lf 3408193) (lf 8117414146134136815628) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208417415) (lf 3424633) (lf 14496874534) (lf 11208417415)) (node (lf 61026049810471) (lf 864770297587531792) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410684874907) (lf 7896071250339426730030) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283625) (lf 1004410481660166204) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1224996691971784712) (lf 107214061027356) (lf 13288128568) (lf 1224996691971784712)) (node (lf 103916399583387) (lf 837761893560287260) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852564549) (lf 8043708263219759530048) (lf 7852564549) (lf 7852564549)) (node (lf 1056863) (lf 6124949611188743929864) (lf 1056863) (lf 1056863))) (node (node (lf 1564827) (lf 981891932693938220) (lf 118760409694264) (lf 1564827)) (node (lf 11953940565910645915652) (lf 1117024657037197340) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 122604673761288) (lf 15906726059) (lf 15906726059)) (node (lf 3473693) (lf 8560280116893024223240) (lf 3473693) (lf 3473693))) (node (node (lf 57727112224777) (lf 963875884313002048) (lf 1098997070428012626) (lf 57727112224777)) (node (lf 12322920488879339913230) (lf 6862972516317008347180) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1153054011731837160) (lf 1004413778718703654) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3424585) (lf 6272640672762163413028) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2885787659) (lf 3506559) (lf 972892979373686822) (lf 2885787659)) (node (lf 11289920813158002606098) (lf 6715389541134645952528) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332555767837) (lf 9298122879135705120814) (lf 53332555767837) (lf 53332555767837)) (node (lf 8255266907) (lf 118760409915460) (lf 8255266907) (lf 8255266907))) (node (node (lf 1499287) (lf 13087014940) (lf 108864805060676) (lf 1499287)) (node (lf 68723570860061) (lf 981879282806915100) (lf 68723570860061) (lf 68723570860061)) (node (lf 7986815079) (lf 8855419045659984740416) (lf 7986815079) (lf 7986815079)) (node (lf 2056383) (lf 91268592222216) (lf 2056383) (lf 2056383))) (node (node (lf 1581217) (lf 927848737299611694) (lf 1098999263142838328) (lf 1581217)) (node (lf 1035945575395639430) (lf 6862972514117985091624) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104396091627) (lf 1062924286098661384) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309863) (lf 9002749775282748817420) (lf 3309863) (lf 3309863))) (node (node (lf 58827026571307) (lf 981897981551394894) (lf 58827026571307) (lf 58827026571307)) (node (lf 63228026216531) (lf 837764094328520748) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867123) (lf 13153894463) (lf 68727597867123) (lf 68727597867123)) (node (lf 3293523) (lf 107763145932836) (lf 3293523) (lf 3293523)))) (node (node (node (lf 24740957888517) (lf 878297594512916496) (lf 134151828045866) (lf 24740957888517)) (node (lf 1499191) (lf 6863008529720864587792) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695200) (lf 9298023804341949300790) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329366109) (lf 1044943972181205062) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107389979) (lf 878307491728326696) (lf 14497169482) (lf 6107389979)) (node (lf 1135012671898730668) (lf 864791188308672540) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7584161895) (lf 1080981565829988436) (lf 7584161895) (lf 7584161895)) (node (lf 8657969217) (lf 115457848393736) (lf 8657969217) (lf 8657969217))) (node (node (lf 10773348923200854310916) (lf 864791194952532022) (lf 972888583340376132) (lf 10773348923200854310916)) (node (lf 99740291233317385788735498) (lf 837761896110571560) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9298240007368016167084) (lf 1004411577950584844) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3277107) (lf 97865930522636) (lf 3277107) (lf 3277107))) (node (node (lf 8633859947400709554314) (lf 131954482479188) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531287651155091538) (lf 9298086849239174463532) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 1135043461982863588) (lf 14765514844) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3375457) (lf 7748515306650433257508) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 4630618117) (lf 3408241) (lf 93469628776486) (lf 4630618117)) (node (lf 103915460010125) (lf 138549404860512) (lf 103915460010125) (lf 103915460010125)) (node (lf 16644776150) (lf 7600878309163263246382) (lf 16644776150) (lf 16644776150)) (node (lf 66528440393785) (lf 103360468844600) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 13892722831) (lf 1116999919636250640) (lf 8707854088174666743850) (lf 13892722831)) (node (lf 1405158271937331240) (lf 1116971880478834704) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1990851) (lf 102261024522298) (lf 1990851) (lf 1990851)) (node (lf 139104664527069) (lf 127557845188703) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 188431) (lf 878301994438541356) (lf 118759201636402) (lf 188431)) (node (lf 1597507) (lf 113256140750876) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 9298276037806919712880) (lf 1925227) (lf 1925227)) (node (lf 3178765) (lf 8117450172732132589576) (lf 3178765) (lf 3178765))) (node (node (lf 8486285992611741450374) (lf 102265520914490) (lf 9003002008747719229510) (lf 8486285992611741450374)) (node (lf 1810573) (lf 963862685677174824) (lf 1810573) (lf 1810573)) (node (lf 1974385) (lf 1004413778584485924) (lf 1974385) (lf 1974385)) (node (lf 3522881) (lf 972885281047347212) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 3187075) (lf 134151559610406) (lf 1122313)) (node (lf 91277957943849737030778894) (lf 1134986279256293392) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8191345281055680184474) (lf 9150449847353957941294) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445854497302812360920) (lf 945859282216828988) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 88520417976457) (lf 107214866432028) (lf 14764703800) (lf 88520417976457)) (node (lf 138001260044443) (lf 981877083783626780) (lf 138001260044443) (lf 138001260044443)) (node (lf 15906709733) (lf 9298086860234290741312) (lf 15906709733) (lf 15906709733)) (node (lf 974959) (lf 7305541231908302716936) (lf 974959) (lf 974959))) (node (node (lf 1826967) (lf 1080971124496269356) (lf 1098986069003108408) (lf 1826967)) (node (lf 6912860231) (lf 6715389554328785485864) (lf 6912860231) (lf 6912860231)) (node (lf 16846250155) (lf 882780300131205128) (lf 16846250155) (lf 16846250155)) (node (lf 3490079) (lf 6272631652368769122316) (lf 3490079) (lf 3490079))) (node (node (lf 92919941079177) (lf 981890277923381312) (lf 1098999269853921372) (lf 92919941079177)) (node (lf 13893165199) (lf 783720899605282860) (lf 13893165199) (lf 13893165199)) (node (lf 7718199347) (lf 11409285162) (lf 7718199347) (lf 7718199347)) (node (lf 3195211) (lf 93469494558756) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10403029131) (lf 107214866432035) (lf 8707854085975643488294) (lf 10403029131)) (node (lf 16308986035) (lf 8855211853688846254096) (lf 16308986035) (lf 16308986035)) (node (lf 16980353243) (lf 1116988373153349678) (lf 16980353243) (lf 16980353243)) (node (lf 16980599003) (lf 1004423676336767044) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429905047) (lf 138549404860444) (lf 120959433146436) (lf 14429905047)) (node (lf 68723570745373) (lf 1135001672419213340) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040927463) (lf 1135012667535917120) (lf 16040927463) (lf 16040927463)) (node (lf 1958111) (lf 9002758780282980319240) (lf 1958111) (lf 1958111))) (node (node (lf 319523) (lf 981880387217866798) (lf 8560172059089269456956) (lf 319523)) (node (lf 7047012361) (lf 783718700582027304) (lf 7047012361) (lf 7047012361)) (node (lf 139104127639725) (lf 747674510333100044) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309867) (lf 6936723446222775697420) (lf 3309867) (lf 3309867))) (node (node (lf 90068884532266470469812234) (lf 1080977173353726030) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020456222074355730) (lf 9297996777246626889772) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434676557187077582389332) (lf 13289119814) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3408215) (lf 14496858148) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11610988683) (lf 878304191582781456) (lf 882798990016839722) (lf 11610988683)) (node (lf 30239992635415) (lf 9150404794865009737744) (lf 30239992635415) (lf 30239992635415)) (node (lf 942181) (lf 1116992771199762486) (lf 942181) (lf 942181)) (node (lf 114852675792889672658419804) (lf 118760812568650) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698373275) (lf 107213658685480) (lf 134153975529546) (lf 14698373275)) (node (lf 516143) (lf 1135007169977434140) (lf 516143) (lf 516143)) (node (lf 66528037642281) (lf 1135026961187029076) (lf 66528037642281) (lf 66528037642281)) (node (lf 17249050817) (lf 129751499767816) (lf 17249050817) (lf 17249050817))) (node (node (lf 1026915284316102818) (lf 963877534855512118) (lf 990910678431400004) (lf 1026915284316102818)) (node (lf 15772377291) (lf 7600923341861002149928) (lf 15772377291) (lf 15772377291)) (node (lf 7584211023) (lf 118756651819020) (lf 7584211023) (lf 7584211023)) (node (lf 3424567) (lf 108861046964236) (lf 3424567) (lf 3424567))) (node (node (lf 33538124898341) (lf 981902379597906006) (lf 33538124898341) (lf 33538124898341)) (node (lf 12618104422856248672326) (lf 1116987273641623596) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121147479) (lf 15570821224) (lf 8121147479) (lf 8121147479)) (node (lf 3490145) (lf 9002893903664964468772) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p36966 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x59c0ce41a382ce068a0fcc16903f1475e03291d6a56f0cbc1f543e5865e0f920cdc16703350d5e1958356883711bc20d441988de106220bc46f082d0a36182828c85230c14148426182d609820fdc16903f50d56195835486a30cac1a8435386560d4a1f4c32f07d1104e2378412882b11bc20a431786020c5a222c46d088911062368440887f11b421f444388da110a1acc32b06b14ad626592b687c70cbc1f1529782d24a5a251c4a3256948862379220a4570c14915424b83360684274824aa61b3f9c33b8fe08eb320e43ac477f90721dfa985d3070bc54c262c885b6a60f1ea4417530582ae0c6a981c03325fa067a980c4ed09ca190297fc5570ac612921acc03b09de0d6297ec0a50142005297dc457029a1b948e880f1020e498c96152f9891a05fa97bc495001e067a97ac3050c1e035c14852f388ca1be423b52f1859e4bb21f3c32f07cd4bbe16c92ed88ae4b62975c307013a4852974c48702fd4b9e0a582cf25cb03cc08452e381fa02640a252e18de211a496b83cf0fca1f9c42888470fee1f7c23b811308054b7e378845725864b760a692db9006042439dc7a10e754b660a992b8a5af03dc32c83cf08594b5633082c2a4b7496c08352d383de0b0a23dc46508f54b46237841ea59f139428c52cd8b1a162c25252cb860a035c14652c988ca1bc423b92c78c4e4b163fd8837907220da961c465029a115c23b4cd1998e33441e78cd68a2b139428a52c1899e05fa95fc6c90da21a921f3c5d107cd4aa695488dca57b2f7458c8b09059a2b7295dc6fd0ad61a9a95cc4650df211dc92a91de885703d41e7842aa553273416789a697bb4aa45f682cf17b94ade111817ea56b125400781a0858b0c0c16247618a4e015c24281dd101e1e4c3b052b3a0120fb47fc52b184c200540f680fb058d4abe01781a087c711b423783e2a55b13b427486e2a5570784161425782c6095a954c2d305b23262953c2111e814a9633082c4a4931bf492452a3865e0f9a38ec7f50e394a860aa80eea53f035c149529d8656138c1aa520582ce13940ce43198602055c17883188ecf48143b3529b811608f2163c303058d4a661818661058d4a5e2a0806d03f10936183824ca52b3d8c7bd82071f154a4e12492918b321654252528f82c2015c0ef528da51a46041af9172a51b0d841ae9194a5172aac03a8b32a513059414881a2a50f1b443638646a50b1ba4341528381b2105a8fdc3250a5a47ec8f15281803e3caa8f1c16100b6077a795c4b3066d1ea63fa87a8901304a409980ee8ebb3cac79d83f11e3d1d4e27791e283331b5c3698199049d1cae0a886f508ca160417f808b05461fdc3fe8851104a1cf43b3884f0e56208c93f823d016a02dc2d485ab03a6136c0128057002e149c25481df0ebe1d743fa88330e2a20243a98009090a061c0668603024e1b14078864b058d49fe2c082ff011608ea93ec845108e207a93dc6ff06350c4e37582f902a60b6c18952798b02152c2d452778dda0c4223cc4650dea11e2900c4b1240149d69018742a4e7497437d86e2a4e3016c0ee4771907e1dc28c6d271097212d48c652719ffa12c47ff526f898a05fa928c2f924a149b6262926b842a05fa934c79524cf21443b3526588ca11e408392638ff21cd64238734a4c3055c92fc0d901dd497632e865b094905fe0b2817e833f059c0cf51e382ce478a18ec3010639496e08d80b4a4b303d421752578b0216aa92ac79d0fff20043ff525385fa0a5c928c1530629493e06b815701dd493632c80f7055d492e18186692493162c3715247813a0564062523b890a48ec2a94745895e05d238dc74510821c6a922c0c100a1192633086e28c8b19243648644a4871bf43525241902e1d1a91fc6770aa548f6246848706a948ee40a883f100948b60ae801d245948e6292854ea46f05740ff8176a46b149c104854ea4670d6c89b5231856e0512917c7a5102f20cc40b40bf817e020a389c713105a1792916c20f02ed48ae30c80df0521489e02f92268f7b1ef441f87a2a4531ef441f8742a44f0174912c0e7244703840a252218c32037c20b521f829a049c23b873d10a21fda90ec7bd107e1c7a90dc6310c6e1b8a90cc12d0256093436c8292a42f14dc252801303f148562c8824ca427197c220521180c2020a907c5130aab18d431e86e28aa3155423e8550a41b14942a9520b8cd20b0a904c307049547d6238859b07811abe1038fca8d5b1ab436386ae8eb747d43ad52078d8a16ac427920590a220723d6c83f0f791c2e38587aca40720fc3ad4005800a000429381dca40319e42a951ff81b205123eac7130fa91ebe2d985168eef1c4c3bb470d8e1a1eba8fec7c110661f4a3a8c75110821dca8fdc3730e2e1d7a8fcc55323ef1ef48fac83f102947ce37485aa8f8b21043a84247860e091a38bc7170f891d3e41f874e86730ca419c47758eea20cc3ae51f1817247be3fe91ed904a1caa8f5c0dd002947a606d8014a3cf035400a431b86020c6a8f2c08b016d478e01d81a08247048c08d865305621a148f0c78710a2210a8efc2f90625477603a80aea3b73d8c1079074a3b33d047f282091f7d475e0b3824103e547561078f8ca3a744dc1f6914a9e4b0d6c1b08f2482e705740b951d18d9e1b348e7c033006e05128e6c211040e3d8a8e5c207041a3efa8e4c1530621) (ReplayFast.packedGroup 6 0x162411d53ef841216a29f6c79d0ffe11ea9f5c7170e794fa600f807aa7cf14fc0fd53e58cd20b1a9f1c1d30a8a08b29f0c08b0b0249da9efc1e1271204d494c53dd81e60b3c08553db85ba1bb48ef53d98ff61edc1b253d782924f56929939b85ae4e6a9e9c08b01694f462cd9388a79f1bfc98253cd83c21b1c36582c7026a4e229e5c7fd103647b43fb92670116160492b883f036202da9e4d389278f1b4c16353c581e64f0e32982b0a78314dc0fa53bf899a0ce28ffc46f23fd4ef637693bba3be1a149dcc8130f2d1ee63dc87fca76f0754158480b90164ed63f08404a7674ce42d453b18a8a0eaa971c6f525c64c429c3c6f7270d4ebe123824d0b2a07e29d6d1ef08f54eae9338726a75307942a153a7a3d20a4a9d2c097076d4e8e22c9350a74319ac2225351829a01d498893510ffa046c8f680b48acf159c252539f867a4e7630380d308094e6e079845925b94e66027939782aa03129cac0d705214d262bf9348a72702341db835f0b554e46045938fa3be4d5c05a538d8b024e1a9c5c09d271307849045387a6b64cec2d4538581fe110a9c1c68527031cec426537f81ee1964158537d9ede083c84e537b835202ba9bcc10b26ef4c6c05a537581ee10ba9b9c1d304554dc6017819ea6df4b8c989536d89ca067a9b5d35723bd4da602380b6a6cf03d422993658ca210ba9b1c37908854d8625a820f245a4d7e9208552a6a305349a85353a6a60ed2091c6530d0a048c421926704754d761bc85ad81fe19ac22145a78b5a1ad42d3535b82964d6637b91dea6af1cb43ce53558df2477a9a9c36907554d46988934fa4c6042a9a6c7ff0edd4d2e04e9324a69302341da5347a67216aa9a2c4c10a314d0e40d85aaa68303cc085533f8afe0cf41db533d8d62477a99dc79f10514ce6995847aa66f0cf41b25335a53e0142999c0f50ca24cc61e7842ca65f15fc2d5532da6264cae3ff8826a65349c405b53278f921c9a992c59124114c8e2cd9208a643162411e531f89c6146298ec0b724e216aa98dd1ed0e6d4c6626292cea62f1f543d353158ca210b293ed27d0d094c0e09d80eea5c71a14970c8130ff14b5e98892d3a3de02da958c1b11fc54aae40387f6a54f1c643fb529f805600b40a2529b8e2a1cf2949c157063947c68f89310a4f3049c4065277816a16a4938c72f1051499604680b6a4b33f5c25b8fe6a4a71bac22c9312a4931644124478f8f1e200a91fceff09663bc291bc68309621a12395c3030e55487e0b592b08ec305843b0521988ca487a125c1670495485e2ff92e0a3f70c1494f51e5860e4a4a8eec14d24c947260b393028857119c21544778de211da795c6e924f121660b4921690af12c491f485582924772429c46d25c5214623392d6909f0c1c96948478cba4922422c05b23f5210610692a6907f0bfc94d4839860e4aaa419c2f924ed20b61908f2a904b14b4938482388ce4962400c12f24311fd625c92368e8b05743a247ed8df2494a0b7c15d02dd0c5617c831484770bfc11d41df82c2077a0eec16103b90dde19283768f43053c8f2428785fa0a1a0c3c15f030d06160af81848313057c0c4423d85fe08f211cc2ff04710dce1928372847f0bfc11f417582ba05d20b8c15d02e105de0ae817684b3058c12c425582c609521a4c2f923910c4617c8310861f0be4187430d85f20c3219bc321066d0c8e191834887b70c9c1ed43df864e0f7a217c467085d0ed623583b48853119c21447318f421cc23cfc7a10f3d1e3e3d0878e8e5f1e8439741279002049a39cc8010e711f3e40087ce8f2720043f6472d90021cb2004c79300111e463c987908e9b1e4c3a647258f261c923bdc7930ef51c563fa87148e471fd439147d78fea1f5a40dc82510451f3641287cc8f7320943dc476d904a1db23b2c8250ec912f641c84bc8fb720e43ed47e190721f823dbc8390f6d204e42388448fcf211c3f347d9908e1f623c4c8470f11201e42888068e33214438c47e590a21f923eec8510fb91f2642887c88f0f21443c3477d90a21df2408c81b10591fce40d87f28f0b206c3c240f9906603e23f8c8330fe11f0641987c08e4320cc390478390821e0a3a0c83f0e811c2641f87088fa320fc3e846c590b21b12407c8530d89203642b86c4901721543624807909e1b12297c8130a5d12f640884bc890b202c2424805900e12123a0c80509091cfe40784848e7b203424241278e7e049a398c741024d1c6639e812681f31cc407c40098e32002238ac71500111c4638880088e1f1c3c00447098e120022159c2fb05650ab617d82ac855f0bec15742b185f60ac2216c46708590ffe23483fe880711a4201440188d21002202c46908090ece23583b2876f11ac1db4371864a0dc21bac32506e90dbe192836e87bb0c9c1ee531388ca11da239c46508e511d62328474a5e7054c97952d586064b52909c46d24254abe0b392aea50711bc94152a586064a92988c15108f1494637c9250a3c714b48f14199814a06621f5c5d107d548b625a922ca47b00c491e524d85f6493290ac30724294c3e2618338a4170c0c9054249860e0922127c307049d0f0623883c083e705a40f941f782d207da0fac16903e910f6236843c870f0cb41c3428f860a0a3a149c30505250a56182829485930c0c16442c386060b0a160c303058106860b381a0833b)) (q (ReplayFast.packedGroup 6 0x1b642db47e382a20234a21847a8f9b02343f187dd0f9a1fdc1db86b5166d4e0e0ab83168e371c6c0ba535781fe19ac22052fb8dd650ea970c09901360052935c04b0029488e9ab8314a3a303cc32982aea1df0bb494c4c898df22cda642c15127992cde0a8847a901f181c06982868e3b0b7c0ea93c48427056404e821328c9145622c810a8427488c040880f0e3a0564a489469013a488c030948b048652240b48765166e0c5c171821303f2122424d949924d61454a3f944b21de152c5d68c85191143be5e68b4d190b0a6ca464b379436524468c8ba900c2522c1218169062e0b8c0fc8489293249ac28a947f291a512c14d8c84901f1c740ac949128d202749118061291652240b4880f062e2ea450d82e305de07e42448537293249ac28a881e901f488c040871d02b25244a34809d24460184a4582432912074c0b48765062e0b2c171821303f2122424d8537293249ac28a83c528fe512c40f8b77175a194c17d86e915822dac5c893c50c021e24235880e95f743bc1ae90e08e3b0564a34809d24460184a45948900e21d9418e831705c60bbc0fc849b0e3a2beca3f8b3723172b1c558854b15852cde8e880f10dca4bec8ee8aff88b22e7257dc71d244605a4030948902b20274a45831d062e0bbc17181f909365264a4894690912145493582cb0dca090c0388765291a51fca2591d101e22bec0a692e095f72bec59b854b16760a6c57f4b3795ba0a6c5654afb966e0a6c57d4abb83663f8a38ed22302d20184a448159013a522c18b82ef05c607e424d9499292251a4244851524d614dc38e881fa91e523238ec81f244605a4030948902b20274a45831d062e0bbc17181f90922126ca4c949128d2122428a926b0a6e0b2c37280710eca02b41e2871d1e7a51fc01d91a107360d748c5471d95763fbc78680190e8a1d2c38e80490046009c1aa91469577053455d8b7d01e64b8623d87f90e6a041255dc14d27061164929862525c21a1a40fd22300c252240ac809d29160c7418b82ef05c607e4a489469091214549358537252e0b2c36386e508ca074c3b294932186523c5638ab715622b0c17d8653292a207c1e2949715761884407c57f101d52660178014a92f0564a44946915860c7437283c50b4615fc55d54958ca61e2440982b10d0a518c078844708862afaa49cac5291e430aa48c7030639523e7f281b522314e0e3758b5116f62b145d784590a964e0aa46ceed218206dc7e9548b849a1b2c18d82e305de4eba39bc81b0e6d51fe030947ea913056418e831724460184177809d0d96093417181f909360634a3fc169002951e622984511a094d3e0a680f5089a491e9a79312a44702749cc8159013a491ca32830119e21b1c36586cd049a0c5c17182ef28fe00bca3c947b2445521e7c4820f1fc552167bc820f1fa5520e27e8ba8a903464c8bf835b237945868b0915b06b645a2a3fc30102b21b34197802f02d20b8ca40801510a6036406b947f25455206a3d814501b2035c95b947f89264abaa3ed47d181a113456f547d8896116456b547b80d20402a3cd29702d2111403481f909360052a3bc46107554cbe27f932ea8eb3f7c887820f1f0948ce8a79233228151ce06f841aa8e319449b751d59fce475488e546f8bfe18a2a36c50106c951ae132939499e3056418e421385de33c403887651a3a0b8c59982ef042551a60ac8cab8e0a0c723b2c2f12809084e60882df03a632ac079865305621e2c3b282130a960f2468c4cf199e22aac0ac809d28cb4824365831ca4ef3bfc1ae90f099e330445999465264633c404692090af21b2c2c88d1924ee0c6468e5465815a5192a33c45306e9519602e8082a8c71bd42a5865108961a129aac1530f2a4d52a30c2011b15517e7ea8f7b0402419a9bfc2cd03aa4dfaa2ec2b128b2477aa2dc2b128b31e243cb47638b020b340ea82130ec61d94933879b047604549ac545782a64d529bac65926e951560ea82cd04261d8c3b292670f3608ec35a91dea8a705e4118542980ea3d0228ec6592851146e28d84870a3951460468149289f494ca26d1ef0169512e0528195049950d62cd9434a89314fc0fc54478ca21a12a22d3cb0e55510e1da94418f9a1ff2a1fc0df083150f606c8418a8774c4c970868282470754091543983a64c8a9b7c6eb26dd50de97e824ca86b02a4126542983aa49fca1482b0a8670e049dac0fd088549de37481490a9601d493b47cba76a1f2aa18c03f016d50be05b931b021150b618e86c90d965082a15d381021550a63c48768a70703cc32993830215509e0f19208a84b0bec3c38719055e032c1288290a83f062c12482470db2507aa11c38b088950860c5824d283f04ec149541d89de00ec1ab53c985ca4f22a0dc1e1264702a4991475f8e2a1d7aa0cc66903d20b1a9fbc30327ed505e94f8014a82b4b84989541385b2502a9b1c65f26c5504607f82c4a70b07dc0f985412709503e24481f6a81b1f9c3fc4429879e10a2a05d1df0216502639c879ca79b023405a53c9a79a078418d8129025a4f22a03c0d908354f0e07982d7278550160ac927aa63b1404023931ca7df160404587f70ffa499c8f6881b24fe4fbc05a54038d921b4435554018e4a20629ffc6ed05a24e3a9fec1d520cd4fee30886e2a7f316241da53f78cca0b149fac5cb0dc54fce382831aa7e3) (q (ReplayFast.packedGroup 6 0x39541f784230d9a1b6c3208b208bcf179c72c4b2188da33f22f3c6db01221b3431f8dfb1c023a9c2f386251c55179e753801f095a11b41f983370f4e204467e8d030896179a4f5c6cd0db65542297c4c90671024670093bf0122397c74e80eb06c2354a048c0910a5e0fb46ee452f87c63954748834786c203ac6a5409181220f8c1a384231bd9109629b8576868f11b4590846d19f201c41d583e30206557c22c954f0d4209cc7078d9481230f8c73e8e851ca212b400f83ed066e1e8c3e893b10122541471b40919d0a0f8c73e83ed1d16007c25683370f460c9c2378471084a38f467a8ce913d60f5c1ec80912ac239ac26c83470e821c242c18057076a1f3c297556188de11c41a980311a8f0d846a34e3d9d0a112c2268b290aea1a841398e3d1b3e082c56953b180e24ec2aafc46d2abe33e45fc84590aea33faaafc46d08ae116c60485751a29390621195049c6f09ac70c4e0f803a12bc10582711c6e391c7208e3d08460cdc3d187d12a0a09ac707555d8e1e1f04a8e555ba58a18b2aacc5bd0bc9555e3de882caaab19dc67f555388de11c4a9a47138e261e9aaa8c64125a1215e1048856aa9f11b45948cff089a3412aa6c26d0d55552e0368541070d025600580828123024404a870887d711bc23683eaaa9311bc236847106a20d4c248800b070d35ee0108d7aaa8f0a44149825d2a8b064c2525543812e4fc2aa0c14d2a7f54e4989553d8ad216daa9dc6f5262254e699585aaaa6f02049cc5343a6861e6a9dcd3b90d053616237846d07c935de6bb8d8487c717141f143eb865e0faaa9ac03106a535de237847106b635dc1b083530062349aa99cb292a63112c590552f8cd603fc16353bb8dda19449dd4deb8a4a12cc6f5552d82ce05940e4447788ca11542ed8477258a18a2a95c2eb254954a638086468c931bf4324552789060f72a92c74d2459548e32f843caa4308ac11882e903f5547e02c8078aa3b01642928372a51f149c104928eaa371b4436495198bea1a9aa39c61928e547e602c852523f20dcaa8bc01d00323af2a8ac1e701f60b02a87c0c904b2543c0bb5513a62e0cdaa88c74b0f52532601084bb066d0896112830306025322a87c7710e85543638c8794aa174d7c0ba540b8296502aa84c219296554160649504aa0f12ec0108176a8cf12ec0109466aa0b16fc1ee42a184f20a82003c00704b1519ea338176aa07149c2a954f98f3e20f2653cca7195a113458554ef84b21dec39f54c78de618a441e879f062952fe3798314a7ff0b745ef4ea58a8a08a2417d4c7105d3a3e24484990bed39960a793fe8903120412b47f58fea099c6c54e43842a52ca3fac7f5097612e41358e649bd70cdc917854e9b8f0fc419b4d8985ae31a26bdd46702e535ae25f94f88feb3764010826b297e0e443fa8d7b1b1235ac1f88ea48feb0994a77849904d652fc6f58e8f2a0638243fa80eb1b8d1fd63fa80eb1c851fd601094670fe9540e181830729d13a960d395029d1f3a3c0758ea49d1f0fc40758e8e9bd709aca5f95051c120fc46f55505804234cca81d46702e934ce1c881a7035234caa79c3910302071aa72c3f10bc5519ea63874a9bbf083c0b948578a4e215a6d9c05908460dd26b0c1711a7b49042a743919bbe0e6c1c88d3d29e636cc0d281b729c90e4669e83912a0653cc25781730e861d2c3a387ad0e46205c6b083911bbe540ca798d3d095e35941c483971bca37dc906852528cd358670183991bbd0e466ef833129e636cca8283911ac154166d981fd29ee53cc1008dbca9cb52646974ddf9bb234f46d994db06b6377a3a2c1b70e8935866d981fd29ee53cc6b082032a090e461d3839129ca5412a81d4f3003a00846b2839b1bb152de02c83729adf0a94a5b4d3daa0637fa691cd230036005c6b74d239a7a007c69154f3aa06362c6ff8db329e6536c6ef835f1a5d54166d981fd29ee37647018dbd074e08046b25503860a36cc1839205038634bc9878db329b653eea7d8dd8aa0312640fd54ff8c76144aa7ec61d0bc553ee1ae8ddea9f316cc28954f786060c1418394d783ea535c0f954f5842e52baa79c1bf293153c613a94ef86060c141304c7f852e31faa76c5c5254553ae0fd8228a9d301840fd54e780ae01e2a72c6d706061b84182830703fa539424885430346002c0f954e586060c1c0fe820303ea36f2a71c54100da07eaa70c0190e89537e2968372a9bb12e40ba54db860a0c1ca6cc4ef0076068aa6bc4910016068aa6ac4b502ee4904906546780b2519c03d54d3a8120422a62c0592989534620394cf80620d5aa66c05b0a5a0dd2a65c05900f5532635182f6a98f1ea419b54c58e961c8c03d54c38e9220442f054c18b8a17daa5fc303060a52f62e88260a6e701c49b954bb82de52e63908078a96f000400181df0eea0962a5ac3a10b6d52ce1818307295552c62678338a95f0c0c18393c0a95b015c03d47218e421d1aa55c06103e552a607581c6a94f101c95154a5880e528e2718356a94305dca4fc5e310221d22a4ec5c507d1526e8f78b36a9330c141839497805e066aa4ac5810b51524e17d8653100d523e37b938f829e4e3aa45c16902ce0922a44c7052525519638085110b6d4fd62e793f4a887194c3425427802a4bf4a13543ba41209340f2818f09494fe62ff8626a79b025c9fc53c58d92) (ReplayFast.packedGroup 6 0x560622c8eb324c6043aabfc355014a091aa38cf25007651c2abecd07198e0a6463e4c75853631d2abdcb8905322db271ec1551c7955e601b81a0aaeb017c041555f8de2557a9d7c45f0d4940161af8f489e6303fc1644f258076067a188c31129f218b278ecf311e4a3c72387c135275e091a07cc0f90e1d103e01c840f06ad3b2e1de803b06a920f68028ed2906b3b2c7fc835d20011ee636586d90be6143c320477daaea2d12143c7b908f5044e41a883d0efa1e7c143811306214ebe15b8069275d55de15b81f8aaeb0cf45a4557382a6557aab8c33d080955a60a99568aadf140c5a74e3d9c7a55b609d80c4aad74bcc92a8348aad31be49f68348aacf0e7c35255658c4a4712ab1c6592555558622f8100aabf556c23d555583160a4aaa9c18b23f5554604e93989c7b122424386e129de031471e809d0b3940161ae9004aa931804316553380624a72962d2c508f548be416922f2419549e41b8820aa33027412355178ffa206c2d1550f84861672a17d42f169d54165a18b5305a22d02a77c129026a0312a70cb8d05aa2dcaa3cc03106a951c62cd8e4aa8df0f142ce543f877a392aa1dcb8d05be2ae2a17c4fd16a1509e5a98ab105ba2d0aa09c00b03ed4f7612181f48e8b1b4c3659518864f0c9c3a24d61896a35829edc5bf2a1d4ec6a459426a75b4a44a1d476184121d826d6c4491b5901ee02b807a88ef1b9c23b53a3889651c29c9d487223114560a68514a71b1bdc9c65391829e4e42728c4df1ca138760a68e1c9bdb05446f64daf889a36ba6efc01d1bbd19261818648a6ef007c19b520d896648329b1c44d28f14cce0a793d2a5c70b7c9d152b982a24ae2940c451266510ae228842a83bb08240ee4e9d83863a72723c0db1c8d494e16c935aa3e30084a8b51d185ae4742877c14b27b53ace0a692529d5f117c9b1484f8cd2213a756c321250120960b0882486931be41a443198dfe0c62753cea71d5a26a416788de9d5b0b4416e88bc9d4f26444e782d71181077602b852703b93a8e30c943e9d3b130431d92ce9d23137c27086e28543069c1504e8d88b24b8a745c1e12a5d3a16030805d24113a069899441076d39f60e2926e9cd7125424685129cbf00e41a94e518a6212fc2524e4b89ce0d52724c0350289391e0c88292957706e455d43b3811a0eca717c3910356069c7174e3d88e2027c0a24e3782ce0cac277925c9c3b11349894e198fe21f4a707c57f011a1e743cd872d0f9e206c9c980b69c1b0bcca024e078b2612926f6c08b289a4c426f4c14d0df2504a6f1c54b0dd216a26eec08d0afe0eda6ead51d0a4a0eb41a3854e9b9f01840fc4dcb8d961b4c3524dc78df618fa429c15510a649aa6e0c703252536de2bf953a9b5f03d46ca4dad90a2503423a4d9f829a04226cac14d0215363e0a593dc9aef052c03a808d26ee4f726b4c6f128dd354e2de82569a8f018410c80829a4354cc5914d17837e014267ec4232a4e36ca590c1e121dd2846040805093d711bc238835090b306dca70485780c207da33ac675073e02446b4480b82a247c233ac6d50d9a215caa6885710b209cc33a8eb31d5e19f4405467593d619dc33d867493d73ab433c826d1c8d21663668e010db611b413986411bf638346e786251a3a345c2248d0a90af02441d08d77073235ca3a2c0c90b7e53ba03dc205020601ea231c5bb2475050e19083f310ae48bc9404091812238040a195491bc5050e1c4835b1bb902460488143073a38042578de91c0e083c91685250e89050e0488143072e007c6ee414388c6050c703467584da39220a1c6750baa36144f58d8f03fa1b5409c86db04da132c0bf8267058a174c0a18dd5040a37020a1c6df028614dc0fa8859031e09324f5c091074619d46ee8d851c0212ac6f48ded1b1e01641f883370f461eac3d387710e4a204403d826d1baa16ec1338dcb0bca032416b82588ceb0244231839d0ce9202e1368e4a8ceb36b41398eb288c7118c6c782731c19118e048880b1bd238042548d850cea0e5c2ea8e010952118a33ac52508da19d43d2480b8422363c1368dd48fab0524a17474588da1d1c33ac8170aa619c633784608bcf09cc13686a689af14dc0fc44638d9a1b6c32092d108c513560a986f9062a495497944639cb23a9c6e38e90868f167c1e54091812237ec1a384d70bce27ac6c28e010d9a1b6c31f846308da34847538e910846284433a84d48bcf37ec048834709ae36142f386708ceb14941cc8ea28ce33a9c36a86cd08da3a441f7842307321a94aaa8ea28bcf187496844d793d63a021a3cdfb012238046c284d7064212b400f83470bce39f474683ed0b760cdc3d186710e8205740b18d9f04ce3862338c46f08e2136c26c8db706b239aa2f3ce01095a19c41b085e68ce3007c1f68db30f7a0cda2f3ce011b0a352caa9835b1cdd0d1e6fd80910bce135c7008d85068e37ec04884d71c0219c46a380eb0bcd19c66fd80910bce135c00f8e01095a0fb419b87a30fa239043388e1d04ce36bc33a80eb1ab119d63d5874d003e1d12338c483012237ec2f384d707da007c70084ad066e1e9c40880eb0bc618941b08d368bbf02340a893ad016d135e7008e511cce2c843128e2289ab0fbc21185bb09560c946d987c30e2e20443ea873d0bbe0f6c1ee84d509ae13643388675019e202a590ce671b0a)))) (q (q (ReplayFast.packedGroup 6 0x5ae436f85910e360e7cb1d46df8e361b4c36586df2d7317c4ab346df83a20f2436f535f841e4d7a2e8c5d107d152ee02b820129755ade25a81748bcf1b4c36585e6ad6b12cc8c656a1ad422c52b59c5112d095ac685a90b706ba3bb293bd27721c55a9616789a0a0eb41d4b5256af82f65ab62fa84d0ad573f8c8398203223158ee36986cb0d4a5534b1d56a9a0d2080c7eb51cb9fb2080c8355075a39641d40ff8fe4ad4f419c10490d2a39b08148e69074ac7758ec0e856a5a0ce434c1018fd4aa9b1b4c365954cad471bd4a9c564f829a593a9a1c6f726864d6ab50cc9505a62fa2844c0f328153fd60b280148f170bac163476d8f161db4aa14f999f3242241008ff4acfb59f456d82cd160d5a7e0ea9542ad3b566427e9538a8df13f42d5471ba8de027438d561b81ea11346cf546f8ad214c4027961b28dd5a6e88690eb06b64372b4ccf85221a3f7c83784af29cd5a5e37b8314ad2b3e243128f8cad271bdc2d45597ab2e5a4699585a6a7db4fb4928568fa17a443431291109f4f0d747d353b38dea4ecab46c1532d171be423d925528ad5a2639c8104acf759ec58282cd15b15a1e37b85a4ad0b1b2c36c96838be21902b40c5f10c8559fe99d9358acfb0b641678bdaacf70b641678bd8aa8f57bcaa35545abde037cac595d92a89539e10094e6ac034b54b0092a4acf317fc1ff5677acee0b4416e8b04acef32b41678b34a703194c0799380aceb0bd40f0825f25a959ce32880f508a610b29c0d3810d0932c60f082e904511e3e759878f27852c2665882d105ba2c22658cb3b059e32c2b38ca35152d59be2ed845525f559b620d89b8acd705e4b34c2f50461599e0b48165044d59960148186946b28d451b82d715055936379964c946b0b4416e8a34acc70ba4163566188962c4ab2fc15308f559762b884a4acb7204c33f5659873e1aaab2bc1d1039201340d15587ab0e4c4ab19c6d32c6615acb2992cc9e1f3c3c1ae913eacab0bbc98255738c020a64ab9561784b6585c16243118c020a64188565385ea1d12191c0290645557e0a8955eaae71bccab9565186ba4662b16c5af2c59593e0798d94ac9b1b9c66f564b82f20722a0ac45928295926174825b2a290a1e1438364ac8f125c24e859cac8b2c5464a82d719bd590e41b95488b4713f437785a2ac831bc43798cda86231bcc188563f813600f28c9ce4700293cbe8bf8f2f06ba464a36fc3c50dbd58f62288cd4ac771304af4563989ce0d42ab6c12b2ad958de6718b1705ae325ab1acb1b089a3362b19c2f50bda4aea317d5dd0c5d58c60b48165045558be0bc81d0ab030534ac0562d897e57a236fc6e10da61b7c3658e912bd212242ce562b81e24772afbc4952bed588637086d30dbe1b2cb10519b89fa3cdc8c3d19b06ba461ab14c05f00ba0512387c6e10dbe090c122870ea4631b8436f96112b8648c2b13c03506a94a362ff833d251a1012b12c53b03ed588e0348144ac434ab40d1561f88ae55aab0ec2630591586e26f84e9039d586612d952b2c2f04cc1484f3182d205ac4de8f31132156be27995aeac2b002c1aa561381960a52ab1c4652ac63872ad6c4592b5a1452b08c53b03e9583e36986cb0d4e0ea43544ecb89ce3b2ab05c33d2c1611eab06c4df0a2d582ea2093a4ac1300341aa560782ce05940e354f989e655221f0c3e10ba520ce0a582dd106653e4af14bbb81162eeab02c49309321672a08c25f2821580e148828f01b6067ab00c0fb03ed57fe2b486a6abfb04a418d55fb8196106aafcc5690d4956fe22d95beabef126c2ce55f582c60c9aaf9c5310aed57c612d82c4abdf059c0b5828eabdb524c32982d710861a0aaf5c79d0e724b9aaf4c4df0a25381e2cb8e06abcf097c16255e595b60b7460b55e38dce176c31455df8316577aaf0c4fd2a91577e12e828eabaf1b2c36c95d6abbb0cbc1958412a85b05ac19785d109492006a16818b1001576e4a08943094924ee49c893b0949576612e8290aa930a64aa455d78bd61902aeac0d72541574e12e9394aadf13f4ab746b382d2059ca8c462fa3d61062315c62f0d6618aaae8c2e3168156f6ade8c40ab9f1b2c36c85f30c81573606c841d0831572e2ed8682ab93053451b55c788be110a6cacd9508e94b6e0a6845725b557161f48412ab8701940fb47cb812e034c3e555c18ca203d4adfc68327034e0408455bd987e176c61a5415a82a510a3e5c33d0c0e1f2aaddc2dd15b156e62818366ab6f1bc423d52dba5b611d2adac25b245556ce06f8294ab63034c20155af807e072a96ed2dd262556b69319312ab571bc45d74d95a4c63652ad4c2e317b5168e2d195270c5d569e375845526254a6e1b6929a8f971f2c1db55a5879e100aad1c18b0391568612d952aab3f04cc14a5341829a0b4c9a0559da54610f2acdc4431709566637a847aab2f1bd4239559589fa545a946c11f076d3c769468f1c8e370e849cc470f8e1e0512024c71b0091564e0108336ab230aec0a255178dea545c23d432389ba0c8aac7c5db2419563607f83e8ab17037c1495589804205d2002c8151032480c3a6800502e5561e8f780b0a6a71ffc3e7847308f6111c08a9352ab0b052c16e8832ab0702749cb54e7803a539c390c72102e550ae07a942b288d3cce799918306ba465a914d09b06be4282087d22906e904360868111021d) (ReplayFast.packedGroup 6 0x5d362e685c90dc55d2e30886e30b9a106a7fbc3ef1fed402e1f8900aae934a742719627007648528f0d1e105615d1e37386532786478434157458b861704371574382920b7c03a810aae831944227867eae7f053c16d91deae7b053c9b4561b829e0b348ef5321812e4c82715c2dd2c35389e7158e2702895cee25f8512ae731bdc9f657378c16182425252718dee1e849389256acbb157cb2e52ff8e024bfc30485e90c815cd62bf85a8a447053c9115137a296454c1f89136ae67547c90e951ca447488c05b57318c1e554ab97c70319e103e637a8b3680ab015407c4385870a0f02b96c6fb0d495cae3778b370ff61ff441b881b0c4e5ca635f85aaae4f183420c57258b02022c98e56ef9df244341b090dc835706acb7781b5035e3ee2b91c4eb0dc559467488512a2935c3c28d4f35a30a594479a4f0f9e1e4522b90c35d21c95c7e85f90c30cee4312b8ec65928b95c6ea0e824d0b3658e2b8ccfd906be3b12a45d48b002a4bf4017824cae2f059c1275715865a0ca41d55713829e477ab88c4fd24ad383e0a786f71c1e477a3b3c5810b521d9c11e546f8dde51bab87c1c72e1b1394289570b8926144ab04c4972c1155c62ff9570a6d74dac05c57098926589ab83c487092215da0d5d0c103563f4aa93d5270b555c160188050ae07437c1b08efaae032e6c27e8b98adff052416f807528555bf62998576adf71b4c36385b6ad3b1bbcb4e56f98a0216aab7bc2f50d5953ae00594eaadeb1bcc9f6c15327d95bce285850524b9517616681d50dee1604b79823b022a046ca2e56f38ed2499c3c48795056204449ac56f1859a4ff2b6bc5070a1a4972b62c4e30a2d550637a9540ad830b4455b4c8d961a323416b8cbeacef2ae45c682d716e52ce61688b38ac8b59dcb2256bd8dea1bac67156b588ae1124589564d97462eb42298ac0ac83115cb6b55df8a02169a90bc449242d079e0f396c09f8314ec7e055d98a8a5ad2ae9c6f12c991e2e330878aab171bbcb2054118c2657629eec6132bbd4e963359410a3b716249d251d98a764f726efc4b51bbd471630995d2a1431864ac54f2589de3c927e2c6d30d96137c80d96c50d4d1b7e8608fc52169179e36f90a1238a179c2d8851a8bcf476c36986cb2d7a42848ec85e6ad8b17d4b6256a3ad465662b77d03b034e3f8ab5ed3bf072e1a92a38c4e928e1476e85086df2036179c1cc91d9809650fcb4d50a181d6179a80dc5af2d793f161ad90b6835706ac8164f999e7e3e627e1d1d92d42476c1008f8a9f6b2f2c0c18bbc9ed73dac10782091f893dae7b582031e8d06f60de87590f313d165028a0f079e27da79fcf3f1e893da680d90a11f693cfe1088207041a3cfa7a2cfc31e8a080c7b44fc3841e3f0ab76c06905760402b3ad67525215bae0188e4a8b3b137c2ce56e9998a2c3c2268cc2adcf1404a8b56e588ba1e963f887a4ad872be40c18ae8985730ac61a82cf15d15b0607d9662ad0b132c0bf537da22643b41ad90dea13b4df484e4f439e863e4a2f3c3c90bcd589617a92ba990f0a645b44c7398e60a5c14e8c86ab070274062550f89d206729a3c1e12cc54cb64d29083859e236a7f7c6f5265a16a22f3c5e705ea1b4c3658fef0aea09cc353506196ca0b3c55a4fef8bce0bd4b61958304613f06274950e9dab3bb486081b1205938f626f84c50a2d179eac185e71daa3fbcb4284df0dbe145cb618e3c9e873f041048f429fdf1b7c28d948c9dab5b0c36f8ed52d0a137c71e85169dab1d9436f85791daa2d0c5a78b51169a1bdc27e8153268d3b5636f851b2d86560c9c98ed510821d94ac186df1fde111cb1284fd17164b645d54fef8da61b2cb604ed58dbe560c28d86d30d965b0477f9119072e0d848714ec19dd206bc76a4eb79d8206bc75b4f3d96862d4414c8b3e9dbb3fbc79e81af1db93fbe0dc81ad20c13e4e7f78f930402420ab50d1d90406476a7e1c20904223f0a9bed37d1f9208247a7509da13a3ebc1009012acf759ecb50533ba6764d62639ccdd053631cab71cb8716d60a645d556df82a65b7ab70cb8702962b02b6fc14d15715b7686090b506c23bb2ac1c6df2d865af42988399078a560c2ce84e71de53afe75f835b1d815b6e28185011a0d4cee99d9692a9bf016ca6f56d9acfa2faa5ebcbe315a60b3c5eb50859f2a3fc410090849e5b0fcc1f68f2cadaf112455f527b85e249eab6ac3f328cd37ae00d8deaada70a7414d8bc6ada306cc76b56cf89d2067a92cd259097212ec87256538ae2594ab66d06f0406443a958d2b11dfa5b3476252b1ad9e4ac47dc56cf836e06a481d548da91a2aee55d8efd036a3b12b66c1b703563b5ab65c5bb0bc95b2677f96c79d8a080c77056c58be21462b61c3a10da61b2c1cf96c18d5609c435256bf829a3652b5ec4df2d7712fc28b4ef395f63bf4779835b1de12bee57d835f06c2435ab5cd407083d5a062fa96808e8b1b4c36586a70e8a5a062f692cca1130b3c8445647aaf62ebab1dcb8715820b3c5bb48fd91fa241c47988a525e223b2a9fc6f52a7d58965d492d9171157deab692a0aaa33be486e835d21d5428610090a0a6fb080c9be554d84865892836c52520d9471636586d92d0146d68f380ee8e37460c8e283f123691b7e36f95510dbe0f141e495f72c8e4b849cc46df809e1b7c38d839f2a991b7e38d86d30d96)) (q (ReplayFast.packedGroup 6 0x4992c34d4411371619e2238474b0c7230cc2789af110a61644e281510026249c041807530c651944e686f1262661963fe91ed1909618e442800f11ee01440238eb8b0c3548c4e0585fafc66176beb8992b0b75a744e65859b09e0f2ac2bc0cf07a6100ac2ac2d72885614e4e09779865a0cbc32f9778b09f166cc275851932619449d089c08f9b0cf43e6939eb09f0cac19680a907814536194832f227245341f89156a3630ca4197917fa36245fc1f891bea2e3510450146af8d5e45c484382031fe51abec2786af202d613e0ff820d213d61360ea9844b0971be464492552c35612636896b8b08f0d7c8ba5845990a4eacaa151f5815247d2983c4b7260d610e4be947313c93e9624384930a0a3e92c20c5cd256d60fe1dc83aab07b03dc9b2583b87865d5ac1cc2d12cdd56165bb8b87175a2b049e194592b0959365b98b8d27362ae2b20d6412c99392ea1a8e4b04993ff612d8ffcb06f17cc3225835ae9a0fa2c19d4e3075560c62758619299d60be37a84fd050d491e22b9246b05b0b44a21582b8a060a1a7dacfb5168d4dbe22c814d26dd54d61e29534b05301ac1c3582789d61834a6742b98a7e0ae40fd58258dd6025c2c48e80b0471074a675821883a54d2c0fcb5923b62dfac0ec58f2dd5606e115826f0459606629885330dc5605e2b985610949605616c8a3ea8d751ac0ab86c90639564694884a50a6e4822144c2892b2158de36385d289a317cc2684cafac6e2ce659c8b0705ba32ba59cc2cf1671484e22f9212b0271b6436586468bdf17a42f784a4b02340443129014aacb55948e04fab9f560fc47d8580f84e61912c06c60f0529602e3068416b00314dcc00580985de4e0ac03ca4905322912c02cb8705322daac01c23100c208a20efc1df04e609b48b641dfa02a09c47f84007854a001c0ef580189ae07d4032824c86b33c943a9932324560d62a35d46b27055ffe04e824ca8830364306841d082d4cfe046933f288203e210ec537043a373a9ecd3d92b3151b6acc87fb0f6e51b2adbc1512b6d5ff617e860110195fee06b9578a39b0b2c8e69294908321047f2820b1f1556ce30c95b2aff309a491557f787725d5abfac50b2e6d5fce249848b0a255fc60d0920500664822bf7c3b906a95fb60c5824cafd7183c8fd57e988ae13529b5c14f05b201d49b557e784b64bd2bf2c2cf26b51d6e10385530eb6478abf1c0f305ae042aa15c45328555f861f99376a7f711bc9fd57df873e08c2beec49309161462bedc2f327e5181617a8604afb30b8c9825675a7ea0982302c249038208a2301d6532ce914563c384590ca603cc9e182d72926510c91b85150c0618143b057d782f232c2beac4cb03a1045683290a3054a42ca05cc2e91d1502ce059811501715ca637787990f3620dc40d97290c5915262ec85490cfd5f4e09982c48fb34c4c1fc87d90ff15f4637680f508a6502aa47c08d291d10be989940d085d516e167935b01e6516abe7c70326095f363829304abcf1994af357cb85e64f3abe4c5450d4d5f1e1718316ad235a44988562383e60194b1157c5853a4942be1c1a703523bb2b68d6d120595f062f88644af7f1604bdec6f52a7354e407c57bb8dea4fbc07c57b98ba251cabb3c0c92ecd5ede2578170af6b142428784a49eeb1b441624f559eaa07fc7ba5785af0a09d2bd9c5db18ed5ec62e8949d04e95ebe25684b7238546668cc9172af5b12442448512ae2f05a4b8b57ab9d463c9485050938a2254a27fec60f05213e9696685b69ed73dac8498ffd04023e92bd4c4b51a7a377a9a2c63b26891f2e2c487caaf0317c4bc057a7852e060c81657a5863a1c1428d416182c2015c38457a388de11c4bcd56cb8c765ae2983c3f126ee4c1cb655199a3320fc48c857a18e0a16da97dc459029a4beabcfc0f924aa5a5abcec44f10a11f9e30684128fbf1f9c3ef5247829a491abcdc4e306a15e6622f8ceeaf2f117ca19579581fa0052bc5d78b0d0135d6bb78d7508855e4e1f68e9482b3056418b4833853220cabc8c4fd0c4d5e3607f93a107ce5e32bc7c0ff2f1b19ac162578b909a5e263cf91deaf0f138ca675785891e12842fb5783898217dabbfc32d2efd35d619684c71ae95e0637d8642aeff0dec252577d8276106abbdc13508894e8607f93a0aef3117c21e576f8cc6199c25255f98dfa57e2a68c4e10c22129202dc7bd00b535f61f98e9a9aeb14d425243779afa5dbc6ba8d250926534202dc46b08ce016c2968376aeef08cca6c57759a5203ac6d154d1a9a235fa2a6c5252eda47dc2a65769aeda5da470c57738e9a2162bb8c20d24015dae23584672ed55dbe6be8d75294e35fa70cc46708ca5dba1edc46708d216ec1ed445d88ce11a42dd83ef08ba38641ed445d88ce119433b83ef08b94c5e233846907e216ec98b882caedf19dc22e5317a62e0f6abb6c46b08ce14941b7576b80b20dc2bb4c7ad0fdd5d9e2df8256aecb10cc1f483e50c2250f2bb1c3ed28cd012e02592a0aec314941ba575f883a5c9abaec45905ba4ae268bc02f1a2d5d6e2f485ef1c0d159e182860f0dc5156e2ad8566aeb31bdcb92575780765d5a8e7c50b0a0a1292848c60d0c81422e8e781a29dc7422c848835f1dc55d5e2778354aeab49d40bb57538c2a1062a24c2b928915d4624884890a31528625c94a0ae9f002c05081a12429) (q (ReplayFast.packedGroup 6 0x49fc29387e510c20c7c91d88c30caa208a19fc88502a20ec44a9800913921604b8a85452765033644281510012272437a83b112a616040458447262254ec74087fd23da0d7c05b40098762254c442808b1cb6274417f8861063e0cac197859f0dfa3cbc2b489b51b2a111c22f88c3138227140a480f508ce463c1e189af30ce1fec3fb87fd0ffe1f2438c91ed076e0ed4065833f06820cf41b6836b137211bca39841b12f217e436886d9254e03344e686f1101a558c32a842713263e7403a8073124e002417688190e7e08c42a884fb0bba0ccc0b684bc9f3b0ca419780b106ba3e728c7c39f1b2b26d472d89d10ad23cbc1d88953110a022c17f832b065e61b4b8a89c100e227141e1846702a211244d788c308ea03d46ca87f705961f2438c9403076e032c19e966c9cb7396c461517d83f608b28bac151289a4c4a091c2d50245396e4e28f2f1cb62734373985d0762254c17f832d065e11940a6845926261fdc3ff880d29266142797c3b112a616042c489c9078626ba72dc9c508b20534375832d065e396c9d0899301e60b5c96e4e5b936a271419789c130d2145622c814d0dd64a04a06931287630ec428a821313a23cbc4c988c301e6396cb7f89c90dd227140a6845925b93cbe1d8851504262744b7f89c90dd20cbc19693a11382230c2298e5b1e5e249c2a5944710961ffc75989c49e5f14541d882131cb62744461832f065a4e844e081e105d202044e2822d029a15149d14e5b8a2a0ec410989d11186027416582d705be264c493938b03c2091c36982c304b6128c0bc88f78102089a1d8c5150eca614c46189c5029a3cbc2a2984f135e145404e83b10ad227242bf96e711ee0ea49cc43b191862714797984f135e145407a844d029a1514235832906560cbc23a87f70ffa200c40d918f0ad227242bf86f52a2e5be48d5917d1cb645d421383b1067a201c39889b90bf257ea8d5c44d06560d841ad804f1e4d463e226814d08ea1fdc3f2854506520cac1969179231e208c1ad86bb2356545c2d989c89e5f26d4c4489c51186115cc438515013a61bc03889c506520cac196832f01820f241cf89c9087a1bd479789c1269e0b2c35594030df65ae2c44c9c51186115c0a6984f135e145404e83c9139215fc37a84790ffa206c9cc96f993925be447b5887918627140a68515013a0ca4195832d065e5f644c980810756111cc33845f0fee27044da87e510a259ac4dc85e728e6128c12657d98bce4e2ab7fc3c90a294fce0418fc2926702342bf931c8a2b5bfc18c96ff12665f6428a8447309e231c47081571956236c2bf93f32f97602445753f39bc6209c3ff931111ad24ceb7f97d927e624caa31c0712fc524cec048932a887119423589da926714540a4984f093e123424d849506560cbca21892b128e11ac04694631002247c17e893b1d661fdcbe587190196034c94989332ffb1b2420d57cb865a0cbc07a80f3126e4e8449154638a2a510c4a3849f091a126c24a893b11d2613c495808d02923acc3fe91ed26d1510ea44851500ea004c0418149088e613c246849b0aee510c7c5854b13c6023405a91ed0ffa4c44510544380ea277c513945114354fce18c96fea6374c6c6d75305930e51cc501487b8bf2201a28ac89910d6145444e887b260a5f2c4515305a79221fc3c781d3264a0bbc09693f290f7145444e87050026126c43d81f9264a04b418e487b8a2a227417197cc8a2b21ac0a684470dea4c4c3fb87f90fca204c28a889f0e0661f4439887b10fe510c1659304a8870cbc19693a1112a518c45182e72f9d21ee37a8447065e0b4c43d88a308be225444688512882224243dc54b288521be43d947311211456bfe887f05f61bd4223886b029a613c44493130ff2204c39a87ff0fee15fc2358233063e6224437880110f6145430088a3101a117c32c8894affb1bd4223886b029a613c44493130ffe15fc2359887311221bc40097fd10f5622627f9540b10f0cbc19693a1112a194418c88a2b10b1bc4239588386520cbc8de91b307da4602c40d881143a1bd451158818dde1bc450d587f85de5f32becd6ff00265f64c048082b0fb1c0cb2a587b917651cc466587980a23bcac3bc32906563bcac3ac6c7063561c6aef8047265161be009849b0da619840fc9208b0db0cb41979522afb30ca419683ab30de004c24d986d0e0a5f640fc8cab025a4c92c36c48d093661b2c37d86f30e20ca419683ab279215b450d88db134a289cc39d39b1d6561c62ba9714b0df60242cf848d09365c54c36c3190aed61aec35845b08b227bac35c8cb08aa235ab7fd6ff0b226162c30c0d90829617e30695dcb0bb0cac19786010bfe25e4a3989b8a54f159c30689791372034c9538474adff6164442984f135e0234194832d138a0544c2e96ff075601c4c368927118661844e886eb30d61164ac387f9008e1cd4c2f88f6b0c30cb41979865089a6182c32c15130ca11d2c36d859138a0cb4194985d110a5bfc1d5801303fa020ab7fc5450ada15a449389d111861164b7f586b9d66230ac2ec39d30b9618e12d8274adff054437593130ff21cd4196832f05be5d0cb7f936f01e227043258444b0bb111cc3188c3110a2714194832b073e61ac01f804711ee3bccb3589d130ba074c12481c1045561763c7985cb0d727144428151309e26bcc3387fd23da) (ReplayFast.packedGroup 6 0x1dd683782011f0904e609c86e28ee7083c7f8452d804212ec296447d88fa42f2296d5131c81128e7ef81a7206d11f623e81a502be057439f800f091a12547ef81b5221a49143d79474890b12ecac4447d92fe057c39f832b065e3f7c88090eb09760d6cac4910d0e861dc4bb3827704f240dc0e184a284d312dc2de97670ef620c4a7241d7ab120fc4a4f41bf8c1e0a3a0c2c47d1ff1057e242852d02be264c0c281d682bf14b4242897f0e7e05740fe8e7d04d25ebc97c81bf06560cbc8d9919520b213740af452d84ce42a2242c73f02ba07f473e8329065648ca1a2c3b112b509a64bf815d03fa1cfc73e832b04d2453c1ad914084d305740fe92f9034a1cfc73e832b132609a40eb8279030a5d9c8ca87730f8a13ea0ebc73f02ba07f497c81bf206d06164bf84ad09b6057e13c815f02ba07f497c81a50026126c18f832b0b7e5d9c3b987770f8a121427d818503ae08cc0fb909482bb25fc1a2815d0a5a1cfc4bc8e7d038a26ba12cc0c9054a09643ba91e2935f123424a87558ada145a296c15d0eaa12cc296475582ba1cfc194832b135e1d540e2969a8eab1d5402c801f02ba1cfc007848d092a014405680790e4a1eac40c93772472167c28b827307bd26be0ae852d8656465c39f835b2382071429649278f7a54723aac755001e1cfc493815d14224be2493c9271f5a1d54296492789e625e2134c26921511d560ae873f038a25e20aed0bd06520cacb4d897f02ba1cfc195832f1fbe440487584bb004214b40d281c302e640dc3a1874b005213743a787a9030e09e4854826b073e44447c283f126ed14b639f800f091a125402883c90a2d11f6800835b20210f7e194832b065e46641ad91b307e2470a1a2c32d21ed0876234846707bd0576194832d065e442c23e892722ee45ec7fc8423136a0cbc194917b065645cc007873f00a206941f7918523a609ac891815d095e46040e1904f135e09e43aa87772ecd0576197832922f6003c39f805107de461413591230192474c1969177084606940ae8001065e0ca48bd832d22ee108c19591730b7e05c43a187ad0fa20f7c19e837082bb003c39f832f065245ec195917300a206940b987430e9e1f444d7904f0386620c26c826b224616fc064815d068a0f7a0aec77102ba0cbc194917b065a45dc18f85bf01921d0412c87090a4a14b41518059043926be01484dd030e09e41359122924f003c39f847d00a20694885832906560cbc4d792b307da0fcc1998335232246dc493817306b61d0c8d9874f0386415c01484dd030e09e41359124935f003c39f847d00a2069419789af137240224d7c00f0e7e11f402881a5065a26bc4dc9006935f26bc88549b9897635ea4d7c423136911f6885873f06520cb419780ad135e3fe48039009256603047a7801f00b201e438f87250f5a1eac23e9376843b42347cf821d230526d64f4986d30d627f24d7d10b12fe5d8c4c9c32f220125fe19490dc92f30ca4195969a92a737040044927865e452a23ec47d1b66403c259839d2025230e00c84b51a7a05ca442c6eb2b592186481833d11f5217612d828f051a1b44be948238c1e424a39fc32906565542302c4bb02e517762c0857f13c2613c4b645878da21b1c32144fb89ba599225ec013093607dcb8982cb097a13ec4a385f10c82160e36886a689f7053c16c84fb27a622da27dc32b0422081491444bd8936127c246849512da576c999807511b90ece13b800f092a068ca3283b30f4200fc1ebc179038d0ece4b8896d0dfa5524058c4f30b6d01160a886f908f61ff48f687fb106e613c2c8856d28ca01141d983d7261213ccaa489e1097a023403880b0897b59ac51543d7b09e0cac19786c90dfa278c3e68a0909f6106c07295dc876701142c8856d28ca613c0a886f908f61ff48f683d7016201c41d984f30b6e1b2437e9553131d0ece37c847b0ff61edc195832f06ca0ecc4f0898b266e51cc50343b38ada1be423d87fb106e0cac19783b328e6263c30296b92bb90f5e2c8984f010a0234bf6897a87670eccb358a0887670cf4b3589e2819f01c4b354045807e16442b69465309e054437c847b0fee1e1c3fd8837008a010c27d86fd2ef24c2427985dd097a054437c847b0ff620dc18f832b065e262c4bd885d13061814067940712fd033e0a8847b0fee1f243fd88370fc21edc19e928d2ae24fe4b3c80cf07660d8c2c18587096e0f5c94d46058df217e436886270baa58922eec56d0dfa4c24279859128ca1be418495490c0a5de450981d303c2269c07b865925520ac227dc59128ca613c37c832b065e278c51584bd131e1f34aa48a0909e60364bfe85b6897b062c9658267038d109e4c7947314110ede22c886a876b1514b50436d80ea4f4a1b5c2fd05fe252a1a0c31900110cfe2bf969c8013396c4e898530762254c19f89af012e16244e288c3029a119400482ff06560cbc07a844d08ea1fdc3e491db0e320cf406589b90792106c4e4860d30b50cfe1e2800980122712066d77d0781002672d89d1067e61b44e080cd00e20ec400489c912a622146f6844d11850cfe06680710012272444283b112a6111c6f689c4819b271400489c9110a0ec44a9833f088e37b472d89d1019a117c4e040cd910a0ec400489c902a2254c2c084471fde033437a931127de396ca9d84a923f21fdc933883f09b6))))) (q (q (q (ReplayFast.packedGroup 6 0x275c39883c911291cc659b87f71006499c3cf961b07625a7c4b043b387aa0a8c0078013093615a41e183c907660ec400481fb01560c047f88101083e055c8ff43b38e620f2444c83c313b615a407b86fd05460114194832b065a0cbc0a783b30756111c46b8d77059e057420f96b928e61b644c380b106210ece1e48569073e226402286f313de1bf400988d71e5e020c228883102ba0bd41d986aa8e631cc4465844d0682219616792d88e63112402292170de20f0c2b4865908ce1bf417d832b065e1cc47fc88c7119a51cc45d88dd076222dc2c4886491bb1bc497987fb0fee20dc40395490af202c21eac04506560cbc1ea89f71436283c90b8449140a51cc4c483410532420cab543d587aa27a450688d10e634bc41a043d5b1020bec02284670cb20f5480889cd100e2074398486f879e56c2398c9cd28dd0f56c40804507aa1cc41e2886f0afe16044e98957242e11241d8897b10f70a6426a486fb1020114195832f10de21ec44fc5ff0c02610a43dc2fb2ac6232a437d88107aa1cc432c846705f6112423987f7100e17e4433c04506560cbc73596b90e7e05740af80c128ea13f41ce988290cb201c82c47318cb2119c17d8045111a485c224886f0c02195c40387f73109195e2bf85811112613c43b43d581ee196423382fb008a054407c87f707aa17fc6d6865687ab03e43fb8467008a0cac19783d513ca51cc4be86010caf201c2bf8581138a274a1eac0f90fee1f940a884670cde1124217842d07aa195c43287310c02201c2bf858113aa613c4ae473181f21ff440d87f702a20c7c43d88070b5254ec2fe852509f2188491d979f23220ec4800465781f2200c3fb815106560cbc32b887b100e17e420d80cb0e62022c046886690f715fc2c0886792f6613c800465781f21fec41b95e1068119562bf858912d11776195832f0bfe18044ff43b386560cbcc24404592862874232832b065e011451198810bba24443fb8655100e17e4433896d0cae227c8c883b28caf219c4b689110ffa206c3fb926710f6284c0228a230bba620450e83c513c216a4aa18657040e08249a788dc90cf0114511891110061e7c1d8865724a6237232bca1d08ca24443fb80453102288c2ee89430caa201c2fc832b065e0eca32ac9110ffa206c8f687f70f9228744fc887b142611240228a230bba219c18f86510cae19544c5984f076227844d3889f2d26321495c8ddd2a76084426c84a92475269e4c583b110f6284c32c89a70ca228ac48888030f3e0114511849f091a126c24a88dd24a65f64aed498b90f6284c32c89a70cae194448887fd10361fdc3e49267143a27e4224804514461774c40886712da45cc004815325b227449d982cb0952262c44f83c513c24f343ad9542a2e725b443d8a130cb2269c3288a2b122201145119881143a219c173898b280a227a4c5c31f02a24644a22494385f20bfc1d8896c922328744fc887b14261124022988108e521ee46e89f9143a5de4515832f065a4e844d3865305f6011451185dd31021194195814d25860b5c3fb9415100e152c2fc83b3ad720572022ca1d13f20cb4197804527425de44d38a2b0dd623749cd92c2808b0f0c4f08911076225b42c482ff14260ecc5158651143a1bac02289f90892127c24685f723621194195832f08e65ae443d87f692230ecc5158a1d1222250c8b983c9113d244650e89f91426112497987f90e6a0ecc515804506520cb42b683ab00e2237416e8dae8767011450e89f9142611241e189e106520cb42b483ab079201c4c32889e808b284c23088dd068228744fc8449078627840a692330ffa47b43fd88370ad219bc24f848d093612541e4925505b20574aed889f011a287437c832b065e107cb5c973d28e61b64488898b008a0eca92aca1d13f2112496c523388ea2872793c5f92d713c7e78f8f2706b63cda914c5030536557a066c32b065a0cbc36886d3019918ae314862b0c02401a8e9c0c128e9470e0ab97daa38315142ba8569127e46ce27e85a69cb70cac1968e5aa3571bc470e519785f60bfc4a7442786560cbc2ff8426a32b41947e98203218546460a897baa31f0cb41978807292619445035183a0ca3f4c1008f78a30305449695177891a1254a448512a2e71bacb9f914fa4aa2cda8a0c32d065e201ca498651129e4e844b043138dd60c4c3ce87ff2cbd44960278ef2a247278cc278970a12b0ec400489712912495c51350938b12582a846c2992de941663fb8472a0af140492b504f81ea20c2808c32b065e17fc30093049393023404589c8a01f0b5c9725009879226924bdc32b065e25eca3989d490df0cac197886e9ad31bc4195832f0c5235a4213c601084d401e27e8988a0030cac197894b28e625727fcc32b065e17fc300987a9fe305740af87ae93ff27fca3989829f93596c3fc4fad889a053437595c09f3f15fc99d4f9d8a2207327b7c6f90dda2882797d6a511ad09662df82589cb7027c1e04e418baa19126d9c2f905fe0ec44b24d95878a35ee4ed8a11867a476a503ca0d274226824e8c6f70b5527362bf85811393276cc278964938b613c4ad49c1a9a65c4a4dac58113bd26be0a580f50211264e32886ed0d0525fea2c91d0906301d4a0547c582ba1f1410581ff1edd1f160af815d1e9e08147e447758eea3f7a3d7d6cd1fbd1dee46b936b1131) (ReplayFast.packedGroup 6 0xa6414e89871212096c0c592ca853f0d1402285db093e12342fb88cd012e0b2c14f800905ba235a14fc32f0656055c18d86c92d71025e04b83b106560cbc1b59473008a0d142ee8455310a1fe440983df0de20a7c34382db06910c9e8cf839d23450a7e1a285dd08aa025c1d8829f0ce64b6214fc0450bba0d1422a98850de20f7c195832f06d651cc3fc8813093e12342fb86830cfe107c4664097808a1bc41a285dd08aa62143fd883707be127c24685f706d60a7c313809705f209dc3ff83d502220cb419784f92742096c230846b06520cac196832f2312467c8dc91ad224e12b426c83af02c60c9c295880c89f3054c39d9093129d025e1b58045068a177422a98850ff620dc04b829f2bc5025e004836b008a0d142ee8455310a1fec41b83df0de2127c24685f702220a7c313809725ee13e40dc81af1dbe03ac82d44f991de0b8c42e409786d60a7c00481a52912025a14fc32b065e51cc08880450bf217fc4cd823f84b64e5204bc36b04ee0a7c02286f1068a177422a98850ff620dc1ef862707aa0eb4362836b04ee1fdc3e492670ffe11ac24f848d0bee0cb419787810f061d3c3d684f9274219348a0880d012e4f348ed8651299a13ec11f464d865e0bfc74b8961079e400227cc111008a0c7c42f9197134a203427c84f50c9e1934402436b808a0d142ee8455310a1ff440d87fb106e04441b589750c02578c14c83b10012253ca4489a51e566024491436b808a0d142ee8455310a1fec41b836b0c021cc4af1436b865e0cb49d08045068a177422a98850ff2204c1ef86f113061944341836b07620b7445d436b893e12342fb83df008a1bc42ee834508aa62143fc88132e82194434188cd0ffe0f54235832b065e0dac4a585891e4e20322eec3df008a0d14197832d022226ac9d08a17089262143fd88371ad20cac398898f28e61772398c2990012109e171938287bf01141a285db065e0cb408889ab2742285c22498850ffa206c24f848d0bee0cac1ef83c911461774a39898f084e1894230914c8bbb0f541a2849f091a17dc194832b065e282420f833d2331109e213955f0de20a6484a43df808a0d14197832d022226ac9d08a17089262143fb87c90ff620dc3f086f107aa0eb41958a27079615fc9468a0910ce51cc3648cf1131e578400443d5868a01141ea85db13c6244451043d582220114196832f07aa0f7c4d08db3202228841e193a10dce286c50689cd09fa119c328920687bf0f541a2849f091a17dc02283290de2244422a85dd310a1fec3fc883710261a1c16583c30e6239ac1ef91849223613c0228971078a0f0c4518a2711bb13f4bdf45dd808a1bc41ea984f068a0cb41978455310a1fec3fe8837103623741e1891127421774bc88a0e9223044402289a52e22253a46ec045068a1154c4287f910261fec41b86f107aa127c24685f70ca21a0c16588cd068a0f0c39848cd82ba057c10690148e630114195832d065e5ae420f85f90d921b64a3986272bc60f048038299025a0c6c00443d5868a0444022832d065e278c4ca89db0dce4e842328455310a275c3fd87f70ff21ffc32887e1106e1f9440997410d060b2c1ea897b0bfe0f3c201811926290f5637382fd0c02189c40695e30b420a644ef97cd00110d160888045065a0cbc1ea899913fa4e8437389e908ce19441a288cd13a6613c1e1895b13ee160439848cd91960cbc196811113324e844f48467008a27f437389ef089662143fb865107aa0d1440387f90e6a23321a2c2f905fe0d12466c32f065a04444cc93a113d216244ad8e2b07610ecec2783b305fe256a44fc329065a0cbc8bc91a507e246b244ac66105da4aea314c601053218a241ec5d50c520c6414c80088e770cac197899b28e625d2090c11102410bee36886a882430bac17a89228223048402282fb11ae232c32c80090bb661ac37386530e76602445782d52cde1a0c08891e08e77048402282fb11ae232c32c83b1116e00240ea97ca8d8b19544da89568cb3194c0a9983887f321bc3ef979c8767613c1e283c312b622344fb80f90b024aaa1a4c41f02b90bee09083b311c1048609083b3069200240228a21029a1bc44fe83f926261fdc401879f05f6192c196832f0cb2285c22281290d8a0b2c18b46c582420ecc02289fd07f228840a686f126261fe439a92e4869301141d981211442053437889fd07f24c4c3fc873525cd0bee3c386f108ca109c07982fb100e1b144b883b1059e0d2414c82b1053a263c0e9941f12291b162c4858113c60f0c51343f988ae2882090d86b07f204840a689ee82430484a2183f913a60f5402286e70e76256c1d8883d07f2011437388030d8920f616b97888e77194c17d8589101a1ffc362d31313dd04861fc83d5008a1b9c32980f305f6613c1e283c312b622344fb81490116160441e81210d8a1cec807483da43227ba1fcc49f091a0ecc2fb80f30ca6011437382d70bb65d1c341884b0e7221243ed95bf07f2043497381490762002441e826d270520f641e80eb02ba080480a483d803e0cac44a94bb107922560d292f722ee4ac21d9d77907651cc627e920687ab0114195832f113d0ece02283d50dfa0ecc50686f10e62057449b856b079222540a8847b0ff620dc46691c3001123360228a0d0de20cac19796b9083e1b64a3985b729f2260a398c6f10786)) (q (ReplayFast.packedGroup 6 0xec4246849b06520cac1a083b70aee13e431583df05b6193450d804f06891936b4683b087bf0f7c1d8462b89f20edc1d883411ede011419794410c5628844518a09144e4cfc8c891228c570ec416d862b2d1a2262315c3b12e7e1e743cd87ff1036322450d89cd1bc513e61a083b1093e123424d84950c550ede1a083b1093e123424d849509f20edc315c92f1276251c22a92d905ba22ba27cc0450a220ca41959124876f0d041d883b707bf28840a9968b05b223821dbc3b105b60f7c44c83b725b10f7e022851107620d047b783290656053cb9f879d0ffe1cb464489c915f602da1a2c54b24ed0d0627c8341008a1bec1d8832f068a227444c94410a220f0c2b481530df222444449093261221da1a2c04506520cac0278345008a0cbca2083c506820ec450d89df07be28140a986f9212625a227cc3b1029e0d0427c893f14365a2c16c88da89f315a427c45dd87621c9c8f687c90ffa32245018d7b12c913e60228511075f1becb5985b6868b14447794341868a0ec40a786f70b3e13e4644968b0ffa200c40d879f06821514a4a9735075d12f61e083ca875f0ebcc27892b05b2231a1a0c3b11912200c3cf87fd23da053cb4580ad008a1bec337861d0026126c1e5984f03ee17748e68341123613cc25e87a08bbb004c056808289f3125424d848d093e24ec1d880ad0dee5de450684f9007e1dea27cc045065e510450189ef079e1366194832b065e3bdc874835d21b50d162cf83b1093e123424d8329092a0cac1a288731276013c1ef8153068213cc7794345868a226402783df12ca01141979441140627341d8832906563bcc27989d1104e1f3c6ca43df809e1cfc02286fb06520cac04e986f27323bcc1d0863b2acd0d1602286fb0762054cb45834505960b6443583df013a61bc2f886a9073a1a9a1efc3b10dee597c401879f02a65a2c16580450df60f7c33083af0b0217c4be493b287bf0ec40a98045065e253ca2085e71336396c849899487ab08540e843b192a601121d7c91b24a622da1b5c07104550d2638085110c810d16166968a8683127c246849b092a24ec49f891b0df2160423d932b13a1025e2c08096864f1becb41431180ea0a7e0ea8f6283af5f0cb68415f8b76075a090c7a1275620fa088c6d30d5103361b09098816347bc3d04097830208f2022c0b1019a235c022849f091a126c24a83c93102286c4e684fd022224ec2d5809710521e7c92983408223273404b804506560cbc0fe8e0d02ba002420f89d128e62084b218986819b03341e28097008a1bc409088c713a64b0c3fe881b02be0f244ef811109fa3834bec80090d8a27420afc097008a15142b491b313bd048604b815f0ad239ac4bc832b065e5ae404b815f019a0c64195832f083e51cc36485f9012e15a402286f10cc20024b2f87fb106e04842ea839d05d61aa20afc0450de2025c066866106520cac19783c9022207f470697d901020bb40ae80090caa107cb5c935328e617e4364883b0d4e1754090c62b02be189a088c3c9008a1bc404b80cd0cc20cac1978111083e5ae4a3985f90d92048422398850ff620dc18c82eb00121a9c14f85d50c560c440afc299200d048604b866105d61aaa088c73f02ba057c8e940cd878a025cbbc8111008a268445f899d132a46ac3fd87f70fc220dc3e48341201204444d080450de215fcaf0928d0e7502c600980b110d6033409081fd01060e7404b88d7022222fc465977911a211240908327008a56dc3fd883706560cbc14f96b902be51d2193c2cb05ce4b64004429f8db21b2404b8111117e198402288d70de23fe435385d50c4e13cc27e85b711b5048646b80452b6e1ff440d87fb106e025c08888bf0cc21bc47fc832b065e057445791c1083e5ae417694730d921a9c41e88ba819b235c43580452b6e1ff440d8111117e025c195832f019a057445791c12d720bb4a0140cd91ae21ac02295b70ffa206c04b801306520cb40fe8083075615142b491b311b502c604b80130162107c0ae815f03fa020c066856928e90336c2c8e6b3102004c0ae81fd0106003c39f8051034a00fc0af809709360c9c0fb87c5210a0b9c004936b2d3102c604b801309360cac196832f01b2106c36486d90da20334058839d0796613c1e08327026a1e2c0fb82ed0d4e09ac16240b1819a0cac19780d908361b4436c86c90bf251cc04b85690786111cbbc839f053e0d04223809701621a9c1658121008a1bcc96c8899209e2832058c4470baa02c4188c14b008a1bcc24f848d09361254313883b0ffe62144c3893b05b20c4214fc097008a470c004829f257617541a2883b0ffe1cb4c4289db11320234b9e966b12110d1602280090de602c4313429f83fa048404b40cd86560cbc06c841b0da21b2404b801306520cb4066856907561aac17a8082819b0cac19780d908361b64364832d0796613c06683c1026a0a7c193c111008a26844d2887f11ba253a14fc3cb309e025c009849b05d61e2c355857503ed025e04b8a21053e0d1402285db0dce025c1ea846b093e12342fb811106560cb419789a11b6640449d08a0d089e5d041938843231e0ebc44f839d235d0a7e04b834502220cb4197829f089e281a14fc29f068a01142ed86e7012e0f542358111065a0cbc4d08db320224e8450686510d0621244218837231e578c2c489650762) (q (ReplayFast.packedGroup 6 0x14444fb8329008a002403c832f07be44d41959133078e18ec89f8e2102ba14444c482fd001e004c24d8495065a0fbca208a051e8a286c46d80d3067a4e840a689df134a11d4c2780f30fee25a40d181fb0e32410411a907e87bf01141e3863b07be03ac03c832906563c3c1f884d887bf0114004851113ed0f1e004815d00f2011424f832d065e617c1e38261274225e48a585111e890f1e23e8079223d002632685dd08c6003c0ae80090c56003c24a81a1078e4bac1ef84f9130d0f7e327818307bd193e27c896487bf13e44b28079008a0cbc4ed93210ed61dfc407917080130024007862b07be0112326c04512a613e450d462b80a201e477645dd808a24244a984f980f20eca231c32b007e01e419496b087bf1c0467843d18f360c321d9c6f927d90dbe03c832906565ac21a2c21928910d0e783835b1e150d0603c832b063f0d741b0914482bb011403c800f0026126c97a97eb01ae0ec418f83410e7e0574411805103fa4bdc0aa934b013a07e415d8e268683011497a80d707620cac03c832901d63ff4132826b1e1e0d044f788cb13320b3cab4434189b201e419483f107de44a426a8f2e866b15b4114431f80f2286c4fb831f2c3e236a18fc0d7008a3ff499641218c0e21ba03cc34506820ec4194832b00f2286c37b89cd063e22640a789c9263a242419a85ab09e63bcc1e5803f309e259409081812c950cd60228079063e22644e483b1029e27bc19794411406209c19a872d141a02dc1e7803f09b10c7e03c8045068a286c4e683b10dee27bc19794411406123424a831f0b560cd450683cf09b244140278516866b20a43cf834514360ec4196832f27422684bf288d6863f0d1403c8a1b06520cac27985011de6013c4844079868a0114197944107620ca4195832d0df201e419a8ef309b213ccb2f87fd10360c7c72d85790b5627dc7a288db27424bc44d2431f8762054c19a968b09b20d14022832f28820cb418f8f4527425de459c431f86820ca4195833507621be4b2f87fd103647b40a9968b05963bcc27984d9063e01e4c2784650026126c196832f0b56169c35f86bb0af2160432b854507660f041e7808512c202d49d0807122f90cd61a081fd01d6057218fc079309e0ec437c8345008a0cbca208329065628144ae965f0b021ff48f6881b0b5613cc2808ef3120600fc02787a1112101e61d886f9068a0114197944106520cacb2f87fd103601e450289d50afe16ac27985011de6240c02783ca80f30d1403c89df07621be4b2f87fd1036054c1a083cb02aa020418f85452766577c36288fb009e560a18fc0790682274c1a283cb015a02041ef834310c60c7c194832d065e0cd47c08f831efa3e2c1e783d1066614949f5836e866b0ca41a2834103fa0f2c040832d0756111c4e983b10df2597c3fe881b02a65a2c19a90d921c6547429287ad102a48043ec4335868207f44e98345079602b404083df13be123424a832d06b60cd42d585a70d8a5ccc04e90fb2a6e145a1efc34103fa0574194832b065a0cbc87390d721d23dfc1f6833521da5ccc1ce80eb24ed01e61d88153068a1be41a081fd06520cac196832f067a424c87390d721d20f2c05680811efe016400f80790e3e1c9439192030f5a1eac3a588252a0e41ac7ec821721e23ab41e79760868b0114380834103fa0574197944107620ca419583c90ada0f0c1a28a0313de276c44c833d011a053c86b90e908c60fc42ee90f30c764c221a2c0450e020cbca20834103fa05741d8800f02a61be4b2f87fb0ffa1f848f683df09f2118c045808d10c627544ab930909e6144431d805111f6011c1a244f987621be40a980450e020cbca20834103fa0574194832b11222224849833d10ee435c874930907e218ec8794463808a0cbca20834103fa0574194832b016e00fc0238ef309b2144431d886121e60fc486b43df87621be40a98045065e51044e989e5111a02349cf90932e7a25f44ad973111fd0ede2d98ef2868b0ca4195927709b20ec40a9968b0df20d040fe831f065a0a1c77a923f1e020d0c292867908c50d0627c83b707be0d141a083b1008a004c24d89091ede0a5c4c392f52fd6096c97b81f926962264023877a89f30edc1a2834107620114007801309360ca4195832f288224245018297130e17c430797eb2c324bdc4f781f9309e4d2c4ed805111320cf40238f191e520fc479143df893e123424d849512750ede1a083b1008a0edc32683df11d224bc14b891f0c1e586449192f1115d0f7e1d882cb05b20b3445f83b70cc20d1402287010be257fa1dbc3b102a60d0402283b707be245414b968b131e0b3406b8ffd13550f7e18983b0876f0d041d8804511d224bc4a3829708aa247c96c80d71ffa0b44491434586820ec4022849f091a126c24a8517068a23a449d82970c9a247c30780d71ffa0c9c49182d1128d0d16246849b068a0f7c2bb83b714410f7e2468341092a145c1d884f90df2193416c83b70a8a597c3fe881b114e577c46d43b7876e19342468341092a145c97c83de89f30ec40228909052e261c1fec60f064d0f7ec3b80c110810d1624683410762126c33782db0aee19341a243b7891a0d0424a8517001e0ca41959878868b0ec4376848d092a145c17c804506560cbc4848a1b288214044e6854b140646ecb438eb1234220741fe918e8683) (ReplayFast.packedGroup 6 0xe8e1d188ce8753114c505428387520e84141816502d241d21d4c3a909f20a0a1d4c3a905061a1c16d82df11810ea61418687139e0ea416c88de87530a0c09481690752244c2ee8183131a203c9fe89a8875305ac0b481290506126c0ea89a905820ea4450816502ce09d4301804f101218ec0e6460382ca05acbc2449b82d6059c0b4902520f641f413c92cb13190ea614181290d0e273c0b483a92de226a21d4c687139e053c094808b015a0a0c0fe82ff02d600440b3816902be0b044078a1501e2263404188df08ce0b6403a8f5f1f1e09e413f950d06190e4e32586510ca63cc2142c79524ce1e7417f808b029e20fc142812685531bb4b8990ef10d10a0e141952d09e6059c0b281c7007e0a54154812902d64b2c027891d10e2022c938893d0a22250414c849a865f05ac0b381be861f05ac85242a98d0e249414ac16502d20e4a141c68702d605940b4832f050623cc4928991052a0aa41d482a5061e3efa1d4c16b02ca05a47e8830f834e0452154c16b02ce05a480f82a520550a56b33868711e6020414a42838552180c0948283065e1a1c250816b02ca123c24e8167092e05a44a289210e621bb48178dd31faa419c0c18237034e247418795b30f2a24c4a4985ff2fd6576a154c283065e1a1c753829582ca00340b3902f1faa06a40288eee85070cbc09482ff02d6059c0b4891311ca23b41d486ed0c0621b48178dd320ce4294045814f0d8a08dc154879d0f2a049ca4980cb050617e414a88ea8e631cc449248238bf2584a340d1ef26650ea648982d111d90cbe0b28169065e25141c9d667074208a2197c80f0d0e04a40b3832f07261a041d497a71181207600f94ac875304a43438169065e0e4c40786810306057c0b282dd124a26f4229881d044e059c41183a92071208e151816502ce05a47de902920be0e5482a91e324061d0c1d2950720a1207634382dd124a05a40b28ea4900b16fc6b793da8d0325dc16e88b8872723cc16e88a4865f1a1c0948393065e060c34088e4872705ac0b482c30c96203c0af816512ee24744c088b90296114c402432f82ce05947dd816b02d24094161864b02be0a8c343832f07261a060af88f3120a2294376814b0d012016be8880527790e4e34382a302be05ac0b482c102ce409407881290726230446786ed052e0c3c3ce87950f26499c99083a3108a4d921d1c44f11910e4e0b381651f7605a481282a3103a4134411904907260e8c822904323c649d4a83482582964ef2411c16702ca3eec22d94670732410a40ec16702ca1a1c151815f02d605a4161864b204a3eec752832f924a239449a88ab052e114c0a597d1065e4eec00e84b92eaa4a3a407c16b02ce05a416182c10da2567a406c12b063520162a287df80e208ba3e2c8bd00ea21f23c1c48f092e145a343d7cf0f0504a6094816702d25464343478ba59623aa3c1c16b02ca0c64bc2478181b25d7a3bfc1fd02ca00440b493f28ef713cc0e6468782521a1c3bd83ca85030aac13f828124f11dee0b3816924911dae04692228e7f116496c473b8e76282c46a845113d91cee39d88cf0892232239dc44d08ae279a398c2d112411c9639288ab059e2482392c2cd05b222f238fc9e7119224b44d989fb00ea5f4236fc14f1f3d1b1616897128d0f02a42cd97168d0b05942478167092e071c28b43f98fbe214219ac60707f104a64b18685066a04a4b4589508d0b04a44a8814b1165193e0b2816909f20e8483a44f982ca05a4a2f4335866a245c0948951059a0b6c4a684d912dd0cd60b2816909f2193c19a468182ca05a411482270a8a01c4a15464f8c9e0bd44b7464f85d2253427c812912a215b41e1963112aa01c40408875011a399227cc4f90c9e05ac0b282f504e9195e0b5816905da4b5227cc8b312de04a44a884f912c5193e09489510c5625bc32782dd1165193e459862b12de175409489510cae257c340864e8caf04a44a889670c5625bc2ea86f702be253432986570d061a06426879f21dd195e22d89588cab05ac0b392ca8c9f114c4c9462b85ea18aa326c0712c6118ae0b281690aea08a22eec167205d04a60b5816702524b2c4a441299b826024315896b02ae32ac4b386ef0bba04a44a6831912de194c48b854b0d02210c3c3848f093a15dc8618129129a059c45991d104f240f2315c129129a0c644b782d71165180e0b2816911ed17762ee831912dd17766e0896b0bb62562094c16b02d20b8c160812930ea0b0a27cd0ef0f3a1ce427c415f81fe057a27cc2dd08b205348078e2b1b3e25344af80f102bd13660b5816905d64b5224fc595049d126e3799222892b1b4436482e32bfa0b12246c0090c0502c60588c8888fb13940e192ae88c7101ca0e43df858a0b0429f8856878f18cc31c86e2876360c48fd436f897612b47f143418c1613c2197c6ed27720c3a196c0090cca19a48e7432b88a2116c22b8d14865305340a581491521057e0b581690cd60b220aec14b0292220203cc4590d09011600480a3014e0052009c0131e220d7c8af401386ba0d6c78b400982ba011400980090b3e01e42468329092a145c484850122760d040758f0a82bb13e41d84045802601e4194832b06de1b7c1948079216a0cbc85d81a5008a187431d81c5218a49640af8fd2802701e485e400f86be44ca004c32900f20cac36f80450012)))) (q (q (ReplayFast.packedGroup 6 0x8dc14282e707460ba44cf43a3846e0e8c32682ef046e0ba44c8464d846e0b2c96c8459089a115c4cb815f0cae28521d1c237059622f445f815f05ca237c46083a325b10b9e3268285046e0b2c173873b0e3a5a34460471d82a208dc16581290e3a1e2403a93d323da1ff43cd8eb328ae273c4c886611e611c7611b82cb089a1c7496c89248e7704a411b82cb1272267c46a807502be05249e98a0b0e5203d439a873b02150b9e3268285046e04a43b48939133e235403a815f05ce05249e98a0b143e1ca407a83a30f9f1cd4ba147698022020c3268285046e0b2c0b2816902a21da445588bd02be0b9c46788df076a4e8a3b4c151046e04a43b4878900ea4f4c8f687fd1d661f3c17889a88f9f08dc0af82e714291e26490815f12691da611b871d05c6248238ec151046e0b2c094807526364f4a326c285046e21a444b887d02be224c22682e3046e0b2c96c8880850b08dc165871d050a21a444b87691102222c96c42858e3a08dc17782850e3a266c3c487cf0ada19323e7c8c127ae273a3c4c62b0e391936094823705961be43269390850b1c7411b828505ea287a142c71d13b223543c489c301e604a42c4846b046e0b2c15487cf0dda1e5414294928f130bbc11b476d85de270a3b4c30911751c76008808302521da446289a50f1224e446a81d50eda1c723c4c1290f1207549eb88aa8f1304a4aa189a30edd1da611b82cb025221a4443889710e2053407981d52a861dbc3b487ff0f124edc35893131117115c44548c5825223144ec893911aa07540a480752a864eac9e948c58252022c0088083046e0b2c4ce89a7118a26b449486f91325269e11b82cb134e5a3449249a7846e0b2c09481d5308a550c03a926726aa23024cec23702520bc44d288df133a25124d2c12902d22314188892893471bac4c2c7ff166d1f3e11b82cb025205ac0b389c313b2261437695b32e2628043ce87cf1421268609482ff02d6059cad9832f136e272c2ff92ab2b6d266e46c889b1432277411b82cb133628944d0968d138d268611b812905e60b9c49e89a3133b01d4c26499b846e0b2ca28845900ea4b6449e82ef138d266625f8576807300e4724499581fe19ac17495f0932701d49c7498f80da15040fb40a7814e00524c5c2d925b126260a8966e930f0bac4b181e92a3612924c1c15125ad260624b84e509c625f601e801492f7142c1968957020125e632f86a692eb2b9457b8b0d0f962c42089c6f30bba0a64300811292e316dc4b7c6d90d9619024b6c4a5108e144a4b5d32928dd25a62728167098218dc90d97450a7e12924b3c4e72e450fe61fc812080130024ac845ef801217ba4b2c009302d258e004965c92c300247d2495f801250da4aec0092fe9256e00497b492b300246ba495780125dba4aac00929a1254e004979492a30024a45494f80125b5a4a6c0092de5252e00492fe92930024b9b494780124e9a4a1c0092eb524fe00491ce8ab700242ad4937801246d2498c0092d011d160048744925f0024aa3492d80125512495c0091fe9248e0049632923f00248c9491b8012381a429c00910a5245e0048e50922b0024935491180124ec2484c00925c1240e00493ac91ff0024a3f48fb80124a4247bc009282d23be00491c891d3002496648e18012487a46ec00923c9236e004927291af002492e48d1801247a2466c00923cd232e00491ea802b002400a44a580121292464c4fd27f117362e68431256d231e33b8550917f195c45e48bb846e0bbc44048b78c1a1074138864291670bc44a248af846e229c17a86551319229e32a891c914713fcb94489f846e0b2c09481d512e6228c0af82e31172260444f8976914708dc4b982eb1319227e0a5845310de08249dd489d82ca05a47a14899803e3d42448c3911b4e06bc6c84139826e04e2446c16b02ce6032392c14d0e4922160a688849113053c18a46c58dda1b12296c3ed0a5921fe376982c90ef16044e848758c0248a2439c2ed27bd21be16e97d090d7054cbcf4867829e5d62387c08d2e79193e387864e800b080c002460580421812431c6f92cbd21866998d8a90bf1644bf6484d8cbe571a424c4b72fc1012e06a804a9087053cb4b483d8df25af21a2c061068920ee004823302524bf2411c2d72701203e0a692dc8e630544ac347258dd65052343c4532b81193e29d92308c071bccaf04005896a00122eec6f32a91075e0eb8fb91fa606b4762451d88964d9227ccfbf203e06a40288ee081ef03dc28e43a982ca05a47df430f9ec607fc7a042ab82ca059c0d54295a8ae49a411e4283932203cc4604237852a0ea40b5816905064b5409481670bba2484455893901e60534327830f205e0aac11b823509f2247430193cf124913e60948235046e119417f82810df213e2327c16b02d20a0c96a872509f1180e232812905fe05ac0b386f928ae1e743ca81271046201a2eec3a902d605a414192d50252075445e81650022193c16c81ff040a26443b280831e8113e618c892487530a0c9e783a902d605a414192d5052a13e449243a982d605a414192d50752180c2ee89908c0707f40b5816905064b54008860301061f147b143a982d20ea416990668c07501414143a985060ea41668319118117760fe816b02d20a0c96a84f98e4a419a24dc8c108b2270a1d4c16920cd0e8e1d184590751) (q (ReplayFast.packedGroup 6 0x5a409480790196004404980830622229a065c09300ee04a40b2816702d222ac0ea901f1f7e069c832409380ee08dc1778093118204a40b386552f4e22e2049c079046e0bbc32b812901160b2c07980930746032c038849b26f1032e04996310a8a08dc17783a3072601e4165856d138e3a344e1409380ee06942478497012658c43aa82aa812701e411b82ef0cae023c436807100ee04a403c808b046e0b2c154879d0e5a011c0574079811e08dc16588a1012622ec17486ed055221f4434879d0f2e052c39c881300f21514b18807105ce5f8a049c093011e228411b82cb02520594008816910e2075443e815f05c6224c43480831102194422983b51049024e03b81a502ce05a4049408f8c56023c03b812902ce05a426c88ab117a075480f81830caa22e2047c077046e0b2c0b2801102ce0bd417884d90106057404780f3050621f449087c5019650a47ad91ed034e0f42047c077034a08dc094816702d20bd426c808f10e221f40ea8093a03e19543bf408f8cde08dc17a82f109b2023c3968011010601dc094816502ce05a404580cb0622056c04981a91f71024e11b82f50cde024c3ca92670252022c0b3823b047220fc0ed858126c224f42b4903c847704a40d4c183114d056e7a0937b1eb5032e094808b0022020c03b816502ce24843e2942910aa06a47ad408f8022020c03b8237059604a40b281670f3a023c0458093285201d44458f5b1322069c1864093846e0b2c1a3830d052e22ba047c79d0f1a08dc165812910e22204047887c80ef08dc1658129050208ec45082f109b20bd4440887d10d221c40a580f300ee1e343ce808fa67a4eda03bc23b0502228426c887d0e72023c03b82530caa21e2047c23b0502228411b82f510e204a426c887d03aa05ac0b4906280ef056c11d8281114208dc17a887110d205a40b282cb10b6004404182f11102052c09484d910fa075407980cb0126023c08280770e2a1de43ab87090e86059c13d827d29ba05d423f825704fe3e4c13c902884ff08ec11b828111420bd4438812909b221f40ea81690d4241da13ec23b046e0a0445082f510e204a426c887d03aa0ea213dc16502ce05a42a2820f1f6e227413c8481030d032e11d82370502228443484d910fa03cc17882f510e2222c09481d51102052c17f816b02ce05a4065887904f640846e1827c84f704a417f816702d209fc13d812684ff059c0b48db104f23712065c23b046e0a04450886909b221f407982f105ea21c44458881029604a417f816b02ce56cc146888f019611a4093423b910e0a04094808b050a08dc1658011055a0bc426c808304fe0a7c45588bd03aa1274b89879524ce1e1c11d937f0d76233c9db80f11d5d127637c88d4853f1e2c1408887046e0ab417884d90022020c13f86570252022c16584a1091e127424b829f124203cc38f876f0f1a1e74b89830d0d621ad437982af047a576c13c832f12391c7e11b82f10cae0a14165872d078624f437b935b0f36206c0948581011605940b385ab2b5e02da14fc78b0502221c11b82ad05e21364008808304fe0a7c394871f0f391ca611b82cb28ae267a38fc12901161cb442a803f2c0d0a7e03a88870022020c0948169053d09fe32b812901160bfc0b5816702d20d1c14188c1132201d40ea888b1ac63d947ac812704fe032c14689768caf053c0a488c0855b0a04156814911bd0ab64438281128a1e2c11b848f093a0ab44d4815f05c6195c50a88df01ea251403a89cf0252022c11b82cb0e52215401f88970f3a1ce408584510e3d225e11b82cb02ca059cb8986f31f3a28a2394ca1511be251403a823705961ca439a8daf143d0ab64438281128a0ab407988de855b04a40ea808b11160ab42328a1e855b04a417f816b02ce049c06582ad051a2632156c16702d20ab413dc27b04fe408a445c12903aa08dc165876f0f1a08ec35d93b6855b08dc165812905fe05ac0b38169055a40843c6827d824e09f483c4887850208dc17a83a310db08dc165968d143d0e8e11b82ef05ea273a1a3c23711662492173c459112d01e63298237059601e444b42818f160a1411b82cb07860a0444d889707464b6422c886885030d1c094808b05022864173893d11b21db603a944e85cf08dc16582ef11b21cfc4e342818252022c37482e705021ffc39680b708f600fc0948581046e0b2c0b2816705de23544e1877b26850a0611b82cb0f3a4d643b6823705961e749ac8129011616043b7823d24fe1e3437484650252022c17f823705de0ba4460839313220a0c4d091d1050225da173c6e902521604045823705960bfc250848f093a125c173893b2d3a1194aed832f123a26143b7878d0f3a49fc11e9359124a0b8c455892101e60a048e842e7891e127433785770dd204a40b281690a960b9c9f0478b914a1954475888b12261e2c472886d046e04a40b5801102ce05a403a8083110e0b8c47681d51eca3d6413c8f6691171e2c472886d025200440b484d911da020c18888a4910f19bc11b88f305ee21bc0af89048f1708dc45282f512260bbc47990ef0f3a1ffc75989068eff04a4436818310f11da632f93ae8e771834321471d82d6059c3c546578aee1dfa326c14900ea4de21a3c1510292235205ac15101690a161a38284874704a44348eb30ffa206c79588bb10e10b9e0388fc2850b) (ReplayFast.packedGroup 6 0x12924afc5f112831bec35345a9846e05ec2d4493b8da21b1c3204935926a0b6c16c8b2892730b6cc0a493599960b7c5874929946e0b7c54b492580625d5c7254921a8760b6416d8ac6923b458c1b08f129227252424a490784be09d2482c6930da923de1e1835091e7032c4b748ed878a48f2472d5290c8a131c4a4442d81da03940a2440196b22dfc8498b8287ff19dc33e90d482331fec3fb87e10fca0ffc20086b9023210b21c3c957070d237e18186e300291f8e5e08bed14c202c460845898b121f8a46dca5b14ae0a6453048d98bce125246ad72f28d2146a467c9570879231617781589183472c87848bf967e2d145a487cb167922eea4290c28e43007439088ba917b1504a90898e91770074a8f413f841e04fa45cc20f0a4a5ea2087c525021d019e03580670ce90036006800b0a0a25ea447c88f11723ea4100909a9173080c1078f6c870f14f41c348b3887204e2457d7eb0a3213848fd48a7857e07e23adc5270eb506f60de8314914b301c5fb8bc30f962f4a450c9570885227e15f81fa913b1464ba88657060607ea44dc303065a0e8a44bc20d1127082c7d7489192a60e04037488f9e92400c1048fc691173f2c7a88209202d221e29395f4910303ec00a487d8b0251ba43cc2cd2d1921c618280d7028921b63808511261121a605180990795216ea9785d090ab1bc40a880473055211e0aa809d028918be4aa862e87070e0c333977b0781057e12d82e302bd20ae0f680fb278e4822412c4bf2d890bfe22d82fe901b55ec14e8c74806f00dc0198144900b4b2c85083e68f8b183420e8642851348aca6c40c3818602f406b92f5028a214c144947a8f1b01a40a2478b8ca60b5c97d4789a23606dc78045c18bee1dfc2e085c30b6216d41d1477fae1617da048c4b502e100e604880388ef302444b4476f8122259a3abc09112d90f1e04883c68eab0244c0c4729812260d2144c0910511155604885548e3f0244b114715812259d2389c0912e951c2604896508dc70244b1446db81225d3236ac0912e891b36048908a8d6b024499a45678122159a33ac0912449195e0488e908c93024432445e581224fd22f0c09111ed156e04893f689f3024494f44a18122211a24ec0912559125604888da88df024490d446d8122492a1f5c091244d0f8e048920e8747024437141458122051217fc6e72b950ab64a486428553024401c8354850702440b386890d26157495684a4812302446f94281805e070c9b6409181d6024209fd22d003a52e2098c4930916145a048c28108de04c424e841f0c7602442ad8d26826304fc09880ef0d9a1b6c14184a11b0a5ae4987864085070a046ac82a908de35046c28d4b07d6107c2dd861d05590a0624e82ff0bca0aa40d98019050637ec366846f0db611b420f861d0c825e8c6c2930f092a12e40ba874910220a0433885e085030a042dd835d1cdd0bfe24e82831bf60e7c9df83e30db60e8c17f80911ae50e8ebd196ca85530aa469584f91c025e8c98783a31b3913e61548d2b09e60a0c6fd80911aba0e941b08d98893b353c1418dfb093a38041b083971cb1127624e84f88bcb34dc2f297a3261e38941ae8e228bcb0a0c6fd8e01012235b41d283611c450aa6154813f02624b4407742a9855205941418dfb0daa1b3436d846d0c823614133826d0ba61184353855d0aea256c93743eb9ab2352c1f88d408553179470082a92f4652c41f5462b853a2c222f2c4f30ce916a6af384a48ab70a0c1cf8dfa89f35e8c1f5c3eb1ce512864f584870671127614183971bf5126e3d19376892b3564733835d1cf112063d687d119f911c6101950287d7353c1ae8e5887a3139428b43a9854a20121d1c35d1b310e4e2258abe868f12e4aac42e78e9a1212141c2831be60b9c23785f1083d0c46a888484861b0a7463f42ff86c23802141c6cd0daa111c17382830d490b9e17f82e72a9d0bfe236832b05fe11242278b3485ff11b41958b2f08aa2cb2141c283061a361417f430d87de0fb41cc8e6685ff3a641f983991ca90a0e2a284470daa1b34236847105ce553c354856905960bfc5918b1d164a15fc14182f12dd10bfe173954f0ad2151423682ff089a053467d86f5267211b42388ce70afe1bd42d442ff8a8a0b9caa786d50d9a111c35485691a0211c4674857f05960bc49c38cc485cf11b4173953116450b9e236845908a633e2156c4b72616564a154c63b25a10a7e54c8455154d0a1600580508507054c99d42818b7616f472a83eb1c2509fe30586090db2156ca32427d811a4fc213dc6d90d96165c2c982538196190a11dce2f1121076ead1818b27ba05ec47d895e8353181cad8418385a255aa0afc4952c2e0a44363880c82bb15642b284a482b715742b78948819717cc2f584a48127311c65e8b932f4e31e2047c5bd096219e429385e51056480c3b8800680f312dc1f986770e2620b203bc077025208dc0b3809300f20bbc174808e80f301e403b81a5001a05940b3816909f101e603c8077025205940b380cb04023ee40c18655113d032e03c807702ca00440b3816901063d047ad81a72305023e4c886552f4e25ca03cc09300f2023c11b82cb128a24843c482e31156195c492845301ea1bb44e0409382d204a403b8079019600440498083062208dc04782a305ee059c0ad81831b8240b414d894082b7))) (q (ReplayFast.packedGroup 6 0x5724d6c21b13593c661e480768d671acc03b4f178ac6155c1e48077094912760c0849c938305244e04f138dde4cba418c2d91061152637785489e23083cbd44f0dabde00523a2c2370e893c2e915819728593c267288bec9e0f3f5c871820f1ef9023e8a89153225a447c04790809e0716f43b04a1f879201dc50f4ee9a062069c7eb430d861a31c414d8cc89dcb2e5c5ce888515793b8e2d885b502713b7eae986eb19c9234614895ef11a128ae515816705193b6638085b1001a0e8a4a3d5ef128d3afe89c914306ba3c2275ed189233e0d7479d4c879736321c5c04eb1929a3a9e17a895e9b4f0bb40fd41eb83d608aa475c93724be23ac0944d2f872206b469742538a0a1c044ae8252972b0e440d38d8a96d32e545c78b690f962d72646d62b12392bde58c829b15ed2b1e81781af21a125d66468da712ea0b5c375814d1852424c64849019d4e2b1a47ccb7316ca0a645bd48eb91d623e43e589009d4f59dc16e82cf16f92b1e56396c115713a9612f82c29d3350240864a1f91d2287a74bc94d16213a46bcd963e9d1b01a40fd4e799196101c01e4e738dd63f24989494f929e0e8a1d7c5112a5a252c1d74e6f92ae23a41d14a7d8dfa06041c8816714f9273e4e783a292c31c044b0472585ae1c92423d7fb02aa00dc423819e9cd71bf43554e259c4a2fa2503c949140e1a241d14e6780d20052732cbcb17c65e9c5de4e5b9faa519c8634e59a1ba519c7ef44a3894642f272ac2d717a9394656e82dd1831392e16793fe9c9319845884e2f8da61aaa713c94b12e53896add8c129c470b3c56f4e139c263c5c0d6904a9c2706e40d78ed892ab1b444aa4e0d8b8e23a25e8d6d317da0a5c5e84e07872a150a4a5c94b1c03182c19348f38b1616344794dfb8302067424ec391093937ce64782d3161d374e4a9843e9b8b3d441028fca8417082c0ff8f7095ff2bfc55e4dc3adbe5b826d9c13300de23426d8d0871f2e08047f94daf81fa03ec3364da7997e31dc66987cb188135ee6bd91129b3b08fc17b4d9988ae11545634d95970e2eac5bb8ac10de642226c8c61901be57bca0884a49b0b1b542fb4d7b9df60d7c8764d7780de03ec17b4d75846e17bc3534d73883a58e2024c01900912ad65628ab505322ae2597c449165d35be005940f02fd35b616181009ad3080c1078f729ac74efc32049e984ca27a26aecf991eaa08141058fce912f3d3c44b8f949ab3220417b4c47890e124c2fb4b0b8a7e07d2580cc4716162c0416a8b1a9a9f14fc1d14893a2d6224c8094d4ba1663f4c10690c29a8318d438081692966226c2aa853f1b9d34de3808961278a16dc3208d338b16032a695cf5304123f32693cbad2d1a2e3268dcd651c06083c6c54d15a5d20d4221cc133083610e41f44b7196e22e3414c8bb299fb43447778361218d081e83290c3040e42ca673cf79218608448594cbda39a5a9c94a4cabad52438a64dc8c124ee5aa41ae96c698ff36f470182031b1531e6270861a92a301a40fb859112a131d6ba781f496170b3416d8b0a988f0b6416f82d319352ce66ec8d2f06c237fa53ec19314f92c760fa81f309225852588c6fd0d4d2bee8688eef06be432255fcec51fb20d747eb4aa79fc63f641ad8fd6953336f40ff8d8a861f517c187820b040a3efa2e7c5cf04e9295e0fe94af14ad29f62ab856311ae2782420c8411faa3dec10790d294f75d4c0d14a579b7a51846b244ad895a12a48714a2b93860a42514c9c32729289eb0e82f6944b01a4abb4a23860e0934124855501425122510c6f1258e2cda50fc54309491b3636681c6943b12fc4ff462d8dde18b2373c6f10dce346a50dc4b70976576480e42c9859219944e44a1988ae5afa366c4e50d99285e25f973b2e0e1a6c3478708942b1b64365864294271994334895a9423138cba949d186060e8c236c46d13a125562a18954941f199416449fd8da227f2506d13d1e1a0d748a349a993521c7a504c55912ed281e4a4863e940b1bf4a9e4a0388b25982500c1d5192d27fe3aa857693fb150c4e149fb80fa24aa4fcc6fd0b6d27de2b7855d138527bea6c89eda45650724f5c6db254527a616482f692e31c044b84141825e050406249e78c4a3ec24f2c03906ad20ce01b819a8d3b180441946918d221a724f1d4f7025a570c24886cc93c3270c1d149df806606824eec00b12a1274e4e98ebf06c23e9a4edc3571e39275e37d856693ab16441198129060e1c044a483a293a73e6c7d1835f1d79274633284a4939f4fec30a84a4939b29f414c8a9088972a2c54f829914f50a7e14f844908962a824e5c5ef12dd272633484a487c3255c1f0469d8d3a0e8a4e3cd031a16116459349c59676115459949c38c2e184c25249bd92ae26de4a984428a7b14f41d149b5b00209224d9c537094926b615b89ab80d2135a4d4c2b70289269e347869b074526962e7866c93470f0c1aa49a184ce0b124cfc94f0d55267641d824c93373c0c894835d225525a63aa85770bce25a24cbc0650155264658b82d3192d263689691690c4a45b24c2c6cf0dc216da066cee3130a0334772498586b60d74774497b8e02032c4bbc9490c81247607180e90289004e009891d22b116a616386690b5125ce4af86d1064d25b62658424927308dc37e87450b6d24a649c892892d3244c2bb496783020e442f2828b0eaa) (q (ReplayFast.packedGroup 6 0x29445cd8b8b158a115c16c92b88ee73a8c90840dd878623ac09e901d1ff24f14a4495290ee64c94510826d13423f0cbab80dd0ef9288665e8b5113d25a3c13593948ee704f49e29529291223ac7fc877304da2684bab943d28ea1df24d0d1fb28ea27a23b9c13d278a54a4b7d88eb203a3fe44048773287a1df47ac910e8efb1df48754773a9125d5c90a91fb163a26843b989e9969a2d445a1908d167d23ae09e839b2ddd04f680e88eb027a0e849cb413d944204f447589e91b8204bc7fc8809074201dc80f854524de13cc8148fc7061d40a65a68b4f14822ac47069691089a3abc5a549e9827a40744f493970795407e25f8537084a252437d86431166195c2f749e9874223ae09e8a2124de13cc80e8ff9203e3704475932313d24e5c7e18b4d169e29045a18b3d02a2160443b953b104e20a4396879f26664d640818ab093d323ac1e28a211b8204f480f88eb203a3fe4404926f0106018c80883c1073e138c28b84c10b0e5cb44f490751c1923ae80f813d24de13cc80e8ff911d64e5c7e18b4d169e29045a286f50afe54e2475cff9205257540aa807d11d540a609e83caa03f407481092111442370409e902924de3fe48168487091213048088587079641041e0838b2e5a407a820c3572e36504a816d021027a0f2c816898f07a250d2816ca21027a408480e83cb2022145c815c4e307813f660b48fd8a05304f4510926f1ff20364930860d14224a8490885170982190c37d901fa8ea38365a68b4314822ac4bae8b52827b288409e83c900ee1564129413d9442405428585051cde04bc7fc8e0d027940563809014827b0f24285926f027a407c7e190258786402209ec3c900ee28542f588e8825f04bc09e80eea03f37041e480770a0a142c937808300c60f0c78890091136125417b90749cdf0f2403b870101b2497c306980b0f8a04bc2e28e6f293938361e480771442142c380901f060a5fac97a860f0c8638343bc501f9ff228841e49211203e0f0c1e4926f28ea402280fc3c900ee1c0406c925f30161f140978ebb0b8a24fa804cb4d167e2d2452087cd16893c463688609143d288628d85b30a3628849378ff90b3e4024837910f1fbe3c447c2500994424074992901f2f560f2404a900923f613841ab839b2aa1407e80f8a2124de3fe48114f118a4e3c42811c7af16a22d0c59f829921792886510851aa04305a480e93971d474a8403088cc944316cc1e49211203e49bc2798ff9101240847519475169a2d445a18b4914822ac443185ff0ff2288439a8b4708ae176c9738b532b422d02751d7ab1d460f0cba450218792484480f926f09e63fe4a3a8b4d16a22d0cab98b3ea03f055cbd2501d825a4c0a80bd80714a1405697a860f202709ac3215011942a1304b064ff9a0223fe4a465011a4de13b2804c3c9012a4844992936ca00f09944205003a17a3be40d6903689db13b485e47298e52051272fc65709490a4e85083511cbe13ac1494f618b363d824d1c3c9012a268a7b0c0a9049d3ade9f284a4836306c475b81b9035a3d82800c4e52fe13fe696096ee9feb002c08080369fe70b8c10994aa9fe3438c86382111ef93f6675d80ca9fa3130c1e84f91ac0648127aeceff1d8a083c75c4ebb8a7614fc23741b19f223aec0d88f5c9f9f257c36897809f8f09c450a8fc69f9b04d4127415d8c160572276cef903663f7a209c4132839105646b83a2882748843a98413082a13b4abc4fcb8a96169a06ed7ab03363c940ce80dd2ea53f262c093b282bb18240ae4fc79eda12fc2bb851709c2269a7dfc2c303da005279fc901195e3cfc27f8c989f732c8c66282cf193d0c56b4b83151e77562c68c4b2f865611545974c999f72326416b8ce49947332c22c8b0e9653126479d4897a9062eaa449cca31652332c16b8c8e8ee7224c3b988969e7f240465784ff1611328e59482dd059e328a3b9c2110ee5357679f8d5c893f1244957849e89bb157c26e4fbd926a30047ddcbe305ba2b4a7dccb0916313ede4a984449f632e041d98b9693fb1b644fe4991acfa2644b6c4faf8b1a13c27ccc6dd0d9e1902793cf271f3122ce26387550d1215da125c24b2a311ca645987289f533f0c15a88409f4f1bec3204fa58aea08ac11882ed29c514f629c853c9f3f5a3c4864f9d860a183c3aa4f9b8ae225da793c5031e4e33827cccf2717113e5e37d8976940f1bec35449e1860a278226ec571140d062615d950104c100a601484dd0e9e06227cac78f16e53e4e991929723e93e3e17a89729ee7183c7864f2b80423caa7b7c1e902013db624884890a2d3d9e0658a149ecb0bbc1184f638be21ab27afc031287d18fe36886c70c7d3d6686682111f093d561f691b69e933a94ac682c09e8b2e045ce82dd15793d0e88890dd07e6442a503c6fb140d2ca65818b2905a22c3a79dc48b0aed3cc65588b4d16a61c945a04f2f958a2eac5d9878f16f53cae00f8f409e53512c4884f278a0213f45c54f2388b6208a125d499005e525c04e824a91371c0444d42838ade0a0a4c9c2d913250026359800893c709044f14471896a11c2314c6f30c51123626c848c91931bbc464492d8c3224b2481c6b31205237635988dc9a5f34bc6e64ea58cca3a925cacb951b9925b610a92108dcf1bbc37343838b260e0a415c21712d90286050882a9e331bc4961415d9e32) (ReplayFast.packedGroup 6 0x13142d985b5079201dc1cf89a324220e3c45085a904de098c16482f711ae490a2d4ca0d1d7e141c4cd899f0b5219f46538e2317dd16262d981c7020e075c1e4859f01c603a44d08fd3218637341a188bb1ac20f0c292858885530f0cbcd403981d224741548039209f028c00a504d8bba2b2a825c6fd133d3ade466803c8c5718ac80f4d8984ce0b0a63bc9c323f52f2e9ce8b8293a3240444987d9053a0a6cbd9497d97962ffc14c8be28c571f64315829b15ee362463b478d80ca1e322adc0e3079201dc4e8855b081a04d407d897c8ab7156c75b50498aa249040485045ab8626a259fc0e306871b8c041431f86ae27940058100801f003c18f8342933f0f2403b899e866b2cfc5a98b41168e2d2c19a8b48a0870f24820c0771a6d252e1e4807712952ade0ae864084133b740d88209156d40b65f783b3182540264909008a0531bb4bc546a3857a1a8a5ddd265177602da788c60b1e210e1e4ab838728ed0f7eaba83df1601409e5a683b31685408e42b898f075501e686190b51dda4314851801b0b7a01e423090be9bd742d486290bb07e237aa810d0d521a619dc867501fa05e06b477745cf8b9e383280ac52713b5400e77d90ed06ba437a782cf8906c23ae20c1ca4d1492294c0c18a469d832924ab48a4c9bd742d477690c31bd642e26e7ca49145a0b745294d4fa966353c6e7400fa276003c7824db3827636ca55bcec1037206b481341d59566075455b4ff9969a29045a28ab128a22d4a2c4cb51167a2d34520858916893eb65a1968d16993cf62a0806d070e273a2c4c6f10b110e4e22c83929cdf079c00a4107820e5bba69ec47523de2d6e05a8c8501162d6a507c3c900ee235cb1249db896a34f40bb410781ba4074097810709ca283c80a819d0b624c947ec89da9613130c9674a0fa61e041c272859f01ba07f450784a7091213142608e6f18f23c940cf800b09da54847998b09106939be3a9955098f316447944a0fa59e041e98790bd079201dc08389610a1639bc30e825309324a8c507827304ce31e274cd16d22b60fc48b24a0f879201dc08389610a1639bc4049015217a094c24c92a30b161c0430e812f01ba283c2c38bd10e2a31e681b911121524374880826984f209a25e8c1e92cc5283e1388fd90451262650782190589041e98785b11d32407490a812f079201dc06e97dd11d6041c17a9625112a383436884c50eae051e2719550820f037480e921511d642f48018e99291204bc40483c90b6a051c08348ebaea223ac96584c504ca08a45e88230820f5f7455a96e316e231e419484591d660e8c3fc864b0e6a403c083890116f6291c4c48b74820f01dc1748107098a099c28c95151d4723344c04147a006202406e80d924be42845088147156a5b8c5b8851908b23acc26287f90e6a403c47c810788b20ba413a822904620af40389581020e0e3c1cf82dd01ea566a74cd01d079201dc06e84c104e609c4c0188cd13021462706c26104e9326677881ad2061276e38083c900ee161c321856712ba276c0ce4b0982e21d1c40b8b0897a3086442e94e896130e3c1cf92390aa2469c33b91a894430f0c14949db83ca40024d0c591133923ae96788ae90472bbc61682cf18751f665848c988efb2f4479e47738a023052351c53f0cd90e9e16c80751ef50a4ebab8292827b41d4908884081bb3fe409e80dd0a8a1dcc1d386450baa1f643518b4d16861be40a997c116a62ac416e84591f5a208c5a5826b2f1e2d02351c13d074e19142f889da874f0e9c7fc8b510ee62d0c5a6880915622d1c22b8f190ff2200c39a879f25ce2d0492890ef05322d4cad08b3e874f23ac3be89a101ba04f480e8ff90d461a849cb83a7144123ae3be80dd203a4e5c81090cd256a41bc0ff8fde8efb03744d0877d0d420b2c3b9813d1ff25a3c5d588eb15892886b478f4317351df64d0877301ba04f47fc8a2101ae1df4263826b0aba28aa510c773027a3fe43be89a10ee603747fc88090d121a7c13582c5217a442c86696e3156a115c16c8df293431dcc06e813d025e26841e4804b25422ca4b83870701ae036430d89ff06ae132478e49a193b61dcc09e8ff91d4626824edc7731ff2248486649a192422eac5628a5117162ecc03a84591d32515a3ecc2710c891dce0ab927b291203740ab80ef01aa498409e83992e0e276a06ec13d01ba1914138877302aa40749cb823700fa24da3b9c0dd027a191413880dd1b8201dc09e864504e63fe43b989731c191dce83a8773108103763ec826d01ba288481089a094431f6409e8ff914423a8c5a84a2180ee1f641368a209f8f1e7408d968894431ebc3b9947491d72e2c5288b9b08ae4ae206ec7d904da0b2c06e813d203a3fe40ab831d0dfe23ac9cb902100e21ebc5a68ab12b022d4a475c157063a1bfc4758b4d169e2ac45108a4091d723ac751c2712d1d288607c87f90e6a288418c8b529443053422c900f2ba123ae5d58ac5175e29449718bb28fb304f47fc880927061f644758b4d16a22ac45a18a211c1a4a645a092f1168d288609e89a104e65a3a4d0cff92542035c81148eba70632f483a807104e6099cb4782c117562e6c5c58ac516f6115c0798de88fb34e0c11b80dd027a3fe4810877311d62d345a88ab12dbe562cb4785d5168e115c3ec910d06c23be2475d383108209cc3bed68f1756)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x255cc2084610b132cbc3ae81ad20710cd62d980390a2249bca4485b10b1200e428880dd0c7618d420e850b0a0a1c04bf583c900ee075c19a894d0d4e12541658d1b1f590cd631a83c900ee226c28585050a220cd42aa8d1b20490cd64ab83351f8621045118b0a8b1300e428880dd083a14141e4807124de16c447b948903ae35049248c9b168629045a68b3d0d0232220a1c1432db9111606e980f03990f7e4ab8444828716cc1ef81cf02860f7e01c8511020e107428283c306a25ac20a1c039020e1c042db858f1ae6003a049c80f156900e6049814305ea024c0a1803907bd11d61868c8687bf15ac49c4143812615a40a14207883e20220a1c0390126050c37e83c900ee5bec2db89312485050e01c81b10072073c0498447040e00e41ef83c929120bac0a1826d256110565dc91db17c1081e01c8939012506c69e291fa82871df438f8d952dbe11d43fc873511f24d0455a40938072073ca4481430792081c2b693c5078647ec1ef80932dc62ad45b88eb310061e7c3fb87c91de61c4c877833b045a59340f0981e8127073c958826d03623bcc19d8c73101e0534116901f0c56040c0f084750ffa200c8f6879f082a1624023885524ca024a20ac29d052e43bc645420988b62b02103c039039e52241e480772dba08242b2855918ee1df420a871f0eda081c5b84415839e5a14958420980725224b6e81cf02860f249e291fb0efa10540d88edd18e6203c104821100ea1164b468a96901f2bdc14e829715f9156e2ad8e248edb24843be471f8efa405c03a8ab48e270b2c69396e3156a0ba4b46964d1d6516a654b8459146d162654b8a69146e2a2419498248ab7156c66f82df1629156e16d82d9166911060a8876c882b0f2455a901713d22dc416f8075040d082676e81b10412084470982f7056a4b2c63992d915ee01d453c829b1529050e1d08039079201dc0a184150dfa110220ac0390286073ca4480710792156c4b6821f24925bec9e291fb07860f7c6c4862b0829156e01c81cf29120e7c03892b1278a0e3c8fd83df16e22ad4b7186eb08b256048ee890105ba03d42d68b848883248c2db441596e22ad480b96e316b647bc75943df80725b720a1c039079255d4041805d039e050c06e4393998a31ec14c8d0284c75a34b748c8f2c9e2c3a103cab5202e5b8c194876d023622120a1c985123904be37892c50de2189a03cc0d90e250196032891c807316cc09783d729122684475814305960bd4174826d04e209940eb807909c600e203cd6b11a4e2ad4b7188f9190e115407986eb101d00e62d981072fba529cba881fd29120f2403b859f00f21b5c336803901e23a3421d822b00e23b946f58ab514325b8a03cc5b3020e107c20685b10b6a0e8c7718207088201e46938df707265b8a103d42308c1050e09783d70b66268447597dd020e16c42da820702864aec44a89790da238341f484c5263e5ae20a1c5b3291204bc1eb89a111d6050c271826307be0f86480841487bf18acb5842c99c720d7469c42638b6a16cc09783d7134223ac2d88107040e121c131826709c61384bee978f07d25ae2131d7dd0452600c7068275057a22720a1c5b10b6604bc1eb81071342081c47597dd03fa52242da83c900ee167c28c84c5046208a470694f104ea0aec15e8039073e0e3c1d1841f0b5a10240a18dea840f5d441399345188e08c411484e10c9253a20a1c143156a5b8c64384572005050e64c830d18e6050cb5a8449053a0a5c64141439df604f61ae90ec825f081ca4485b31342098c097826d04ca071c96581072ea21df407180e91f86346c822412f840e522409e812f090e141c457877c825f04f410394890b6616d40978589079201dc28681c704e60e1a097d489027a081c2d9812f083e42843be81c704ce0f2446d867d02a214344be80e901c6050c13189a10b6216d403b841505920eac4c783c30ab64af4adb87fd23da2eeca7d8713094a0dfc5979002859305441e48077088e11841c584750786255cbc787fd23da2eeca7d87130e3e287a097c13d040e16cc083812f0a1a071c2e08267259622820a1c13d040e16a40e382670a1a09cc13189a11336107c20683c900ee16d42d984e3070e16c41ef83e107860b246ec8d651b7a380c70481431bed0f861e4807708c20e2c4ab83e1143d266e09e85b3040e16a40e3826725960f2403b85b50a1a138c13983871143433488790a9206e444413c867917a516a6a4485b30b13041c3be90a1083d04f613189a10b660f2409e84c50b1209cc13385070b520f2403b85b50b660e1c65e83df931e0eac23083c32f1e2c72131c9a1040e52242d983c900e20e7c04a83c3253a0f7c136826287bf0f242d985b5291226841cf838f07be02541e1929d01060174aba8071040e01dc13184c524de099c283899f259626f433e955128fa37dc48e43df879202541e1929d027a49bc133899f07be105233ecbe918220a645e645a99fe2105493b82111efe0d7475c4589898a4ba428c44159dde431c1ae90c884c7075c0e397512046326c3be8fad1ff247ec45782cb2a35081e2c484c5291249bc139826d0a0e081c1e480770b6a16cc67394890b6242f4131841e870f235c3534263a186373486290b32d6219e420684152059081e2d983c9242255d4103826285930d4494e840d00160e1c1d142638a0e) (ReplayFast.packedGroup 6 0x22fa758c3c506a1347e68f84249d1b146cb4d4773a85e55bc3b948b38da21b1c4594e518c8a059c0d58f9e93fb27f49ca4b9f91f22dc4049878f1a412e46b768870967750740e642db9ca20b6c16c8b3a83ff149c0ff4667a6ae4a5c0fc866708791f2e5af8b9f16d61f2c5c84d699d4a1292653c5030a02329a44bc3b3112d34ae7b48d2b1ad23da271cc07d1ab201a41cc822a9c4f03ec48a4e258b024d0a5bec6eb08f50b3616682db16f9280e50196349a7b054469e44af95b2304c16b8bd886df0dbc7eb84af21c12a6654c8dd09c47062ca1a4bd597ca2f1c5f383f917a9385681f90311eb64c1c81a41078eaa041a709c39d1e8537ae22f8a069b8b0fcc1f691089b67293422a8a5284934c944ef824894b3296452e8a5b14c6196453040ab80ba02aa6d8cbe32ad22fea6c2c4c71b0934c622d95ec99db1194234846b19d9082650c82091759346e2c896ce9913183c6984a4590764c9223bca45149629345248a5314a2405c300815308ed265e88183f1222d262612089968d33157c489443f873a0e3421f43a98abe1a647cd41ff83fe0ea2332c66513112f4610c8ff2831301a40c441db8d66076a52bc6f520ad278e0198c888cd319a45e8496194ae346a29dc13513c5125e24b8960848b14ec1224d998032005c00d8f47261e3d4a0b5c16b002926ce0b489b293e701dc1e489f2927b01dc1e4893c92d30f244b44d958dea5112061c0c32fd5255636c8954930f04dc76c44398da210e246fc16b11bd259e0b589668b8313042e044d989b2261a4acc4c712b12b1e56390b29b133c2c8504d758df635d2690cc732dc52cbe11b8e26889f3484597844e8e8315ec2be87409ae72e9c2268baa9a8316b432f943309ad24be4e1892e91bb23748634935926a3eea105c20b1b8a36c2453c1330276229a581c2cd1605044608895f29a735c1c59480089a6336cc1484d23959e2b6456d886b145d347e29b96012781091612295c28417082c6d84d1d8926184cb014d19907623ec904492f9b6624ba670d44b032a1b644a34ca79a320ecc67044958d92125257cc1512b91215657c8b2705322c3a3aec8550eb92a1e06b89c3125d28fe14e829b14f128d6b388a35150e0b3c51f4c99859e2c92422d071108a43e24bdc75323ea25ea644c2410335321e7808efb07de3bda641c18d12211ca648881a284b341bc86690f721520964880440b881610243944b9d9fc226e486f43df92a60f7a5bad4c302e12d6e87997211e012cb67828f7c963b59043b64aff848e536257ec3f306212bde7fa819e848f4c8c12340a5ae3602940548352956f5c0c8894247848e5d5c243957e956b0c0c430890095431a24349870895133adc00a4a39826a0f02511c6bb1fdd28666cc876c94132ecc5d584591589271e2de8f76938b271c4e2845708b634724f4c2471e4921ce86d90e507de437a246c48d10e526f61c691f49347507491094d891bb0fc48654247a6465d5c46e9709048d267e41d920893373f8488981b71df5261641d824692f73c940cd950f00660f024a5c4fd2e5523ae37386eb0dea347a088c6cb02210bee36482fa915f2a2c55082dd1471229e03788ca910b12e4a61817690b7235c354458990b6162444248a19e2a45741b0916e913b0ae48bf48859fee3ffa42dd01920163fea42acf2d1e360fbc79042b990aa0fcc15c48559eaa46123b6caff172d1a0606c84170d921a0238fccc516460b746824713aa5e17447a446dd89fe169a227cb35089e2cb225ec38d09791a0636886d9139d18ae0a893ca8b130fcc1f6900c892b1b4436c86dd139d11167b0875323e90ae61f7917a84c7216ca5e41078ede1292032c25b047e1b4416140398572019401c810712961114131948905ed098e222803900ca041c4a582632f9e073c4808cfc888b00e403281070e0211141388ab6888b00e403281070e022adc1e4803900ca11141f081071296107413197eb04e607341e1900919f90f8617197ce866b2c8c03a8a9a859301a4453426384c60ae62b6810684c700e403283c900ee1c0495881070996282401c8065088a10740d28d2f079201dc47987012562041c26586330eaa25ec1a083c31a29050e0d781b91db5041e01c904300cb01942b6833480cb16c401c8511020e18ec28283350a16283c03283c900ee050c1318635083a5224380889b120209b44ce83c900ee08b4c1984610786255cbcd82c907450aa61e48abd14962e5c5ce93d716e901964d080390a22041c19a8263045618d41e480770b62226c0fe859f29c601946918e031b16379429289da80cb18d41e48077113608ac11885550a7e0ae47468064828700e428881070c7618d420e94890a1614140a183c900ee34bc2d8889b0aaa255cc20849503ae09b4230901f2c8a1624449426380720cd41e480771d6218ac01c8511020e18d420e833529120f2403b8263043e16c4154889b07c10b261648dd884c718ac03880390a22041c20e833503fa050c30e8263072237643fa8d8b0c0a1d243c282a11a620d741548e1484c700e428881070c6a16c438083a3007214141e480770a16255c28881070c6a16c444d862b00e21074a4489010552118413196412005098e1318b968c5700e428881070c7618d420e83352912142c28281430e020f2403b81d71a5e087c1c3901f0b62226c1d196451126)) (q (ReplayFast.packedGroup 6 0x204a9a807d810202f4027802302aa01f406c91ff287a6184364861119e2563405d82ab11f901f60778081017a03040278023009605541e4830d29620e6419c83970712122c24784cd254619146e983a910e201f43b9910c8753121c0d081ab28ea42f45a487650ef903be0778081017a0304011804b118a19d411382f5061a14bcb188e390029089e11b8e67044d050e04080c10046012c00a885300d20f940a1822a861b008cb4d4143873a2272077c02329625a6a040c023010203740aa80ef0286581c75f40818102050e01195f6828321044d5830e827b1dbc1ab40c58bb63cd204ecd731589026e37c90928133044c5c08b5d157a2e647a28e24804703ac04e802302aa0204ab680c50132026c09e888d002904f60aa802301020504ac183c5013a370420e813d0792050c1d48165046e1a140d582e905ea0c321d4c155004602044844143ab0653bc419409d827a008c04083c5083e02741d48023010203ac0a1424b8a36044c23a90c0828704f41e4851b02aa52340a180c4813b03640aa83072b0602743598853124a027c12581e312290ea60758023010204f40aa80c50132026c1d482770e3a00521d4c02301020554062809b013210041ce83a8880304f401188c501020554062809b013224ac0408155018a026c04c83c90a36100425396dd156e286469044a78aea3e941d5440187320ea6b188014867f1a7c1d4430d96d224043e596df1e725a3437a8400852701a409c853f113d084e02c976082b33c9c6538896827b04f404d8099009e2fe209ed5370045044eb6d9700804703ac01140bb90a60fa204fd7b9245501f61cc83391f8621042448a2480931b340e840238226107404f839b004601249378d1480930124011809f0736044c20e83a1078a5e6c03e8307060a34bca5988be80fb0124089841d078a5e6c04f838f07420e7c05d839b004618ec1e4815901c61a1431e863500e2247403e886f079204c49518dc10426400497a8ffd04ca3c6c3568c8710e623ac09e42138da6179c21e858911d6400a0acc11307920124342863d0c6a008c04f839b083a038c1e483a1078a5e6c03e818109ca0e4410988468093008c04f80bb0226370403883c9291a01245a18b4715622d3c5a681530dee566422b87f90e6a363c5a083031919012604f839b0226107477980a51d62124442b83a119565b241b096aa8047027c089841d2c0e008c186815880470a4cb0381a5013e0e6c0898dc1083a01c40aa83c9015a07440e3863b0c6a18f4284850f03020e44071896911b21b8c1cf83c51436247c00a8023031a3c3c4528049126a129a149d607013e044c20e815905260c360e080e300fb01f41e28e9100290a4e08981590a1e142431e86352c0e027c1cd80bb083a0f240e38181283a0e4448e8969078a084e4378c9a82b3027c089841d039e50741cd8ef28287026404d892a8227084c089826d02b1044e149809f0226084c93792c1083e099c915839f078a0d4c76a8c7302860c3422b880e84270f24089851b291a0cfc3b2809f07420e6c05d8159059633c4363830100e2055420f80e3123a0994371821317a20b8c078922b073e0f141c78101087a101c3738c9b08d62d1219fc3c90226146ca468293813e0e6c1e481130a360f241cf83c5067e5b747798ab705263c84690486f9f8221ba19fcb97171e2e6c55e8b99029a0cfa089cc810792044c262851309c6027c0e080e32c7e27ea089cc81013e02ec987807102aa0f240e3818109ca0e446b585130982044c9c1876519e2107c1658bd10dca03648ff86e301e22b041cf8c9b094e23ac5068d310bb63af2698cc11248e2b72506cc1918264b7c56f44a797f62b4cac08c00822732041e481c709ca144c26084a71ad606041c897ad2fe6027cb03930f034a055405680e30dc62b041cf8015004606340c888571936044c70687130d5a01244be8a0d1801044e04f8c81261e071c0c0839102aa038c37180bb15820f242728d6b2c0e0054bd6818d10ae326c0c8891d01e20b2c0898ee31b6255a47824c8183a2073ca5883c506a75d5c779409f82aa0f2406280990136027c3428014813f05546988c81018a027c04d841d06a60264495948d1de64efc1cb838907320ce449d972d1af6122cace8b1c9a630f24640851b02aa031404d8099013e0054247960906723bca484c909018932060aa80c5013602645fcd607002923ae475845708aa2b7a5b5d4b1277e09d2437c139057e353a3aecccb19020a64685404980921d722c4cc0117c62fe44378ad2809301242c44a1b94364632503c5f10ade281a560c16700760052475cc1308b62b62373c3c91dca1b9c50c88eb248e462c79646e796be2dac5bb8bab175a2ea456085810c021b9c2ed8d309e732ea45c492ed15853cb679c919d06be471a790c45701252d2e35692d52ac12d265a98b47169a2ac45a4851516953c6e5eb8f0a9e2b4284bf5841e9e1f4a8cb0289ea8287050c79b81ad20b92f8614c8be0940f08dc46b8a069e172fecb468be2819b03340094f05a5b62b3a771c97d0cfa5a345f692df159d044e5e68be91822044c60784fd1821274e15d8714819b033410289d29dbb58f458a4edb892a106a6b4d20b1ad13b66aa894a32ddd3afe03e88cc9a2b0f1468a8ef29d6f50fc7794a0d941a3c3c33b8ebe9bd311346f448bf9936) (q (ReplayFast.packedGroup 6 0x1ff440d87f70b3e22ac2148acf1a4604fc14c82cb1596181c06b82a710ee5cac2d38ac90baa1514aaa951b0d92185c1c342a7959a2b3c14c8acb05f2499c37a8465004628bc279862103b62b242c0927f054e201a214c31902bd0abe0af81ef15ba008c51781512b32200c3cf8ab12f8a0c64567415f88522b2c56f8023145e0544acc88030f3e1fdc93386f508ca126c56a861921421ffc0c082af02be554c35f883f15910abe56f84291596126c56a95b5159a194c37a8023145e0544acc88030f3e18643ff81572456094418281ef15ba1ff440d87f70f0e2ac49e586dd09fe5cac3c18ac90cf22b4405482af01e247fa24dc42915962b7c0f78add004628bc0a895990ffa206c3fd883710fa4cfc4648ac915a2176c2eb85d91c4607bc56e8023145e0544acc87fd23da1fec3db88ad11522ac4023969d016656e43a0849a8c0f008c5178151115a22a46ca885d03162b220afc15f10022b343b2949288532b7c0f78add004628bc0a895990ff620dc2148ad30596008c51781510bb659bc3148653159e0b8c566442995be1fec41b8ad30bb618a49c18ace83df008c51781512b32200c3cf87f70fca1f243fd87e10f6e1bd42cf88ad115222ac4198acb0c0e2b3c6919713052e0b2c558884715be1b145668d95159210a456a80d90c1a10743c0944106761c4c6ee81ef15a21004065864509e6256c1b295e7007e2022214cad311d62b7c0118a2f035204841e68ad727420da49a4842915a1211e0118a2f02a25664401879f0dea181c567971305961fdc3f2883315962b4c3fd87e10df617c43e28ad502422b5c32f8dea8c0f0c640118a2f02a256643fb87e510061e7c4198acb0ff61f8456f83e1159a194c56f87032f9e0bf43f286f508ca2b3445b8ad50c0e4e74403833b0b0215fc5648ad123ea0da41bc8ad728fa60f2419c60f101e37043ff480fa5ea158c4eb86610cbe2b4c5668ad70ba21124428944115a91ffe5678023145e2b7c362823f15991f2e30794208b17162c4eb459385962cba2c5c65b0cba256c1fe456395b2162c56d85911592163c56883c9145e158c56e85790db21bc459b85df0ff61fdc41b92670f9220fc8ed948903020d7c56791fb2099162e2b18add0af251bc41387ff004628bc07c8ad88ac72b644558593088e1f2c56d85970b1a162c36986cb0bde5cb42b185af12ed1f2e0118a2f02a21b2c2bc86d911561f2cb5184f30c8e190420e894315aa4cfc56847cb8b26165e4758ad28b27008c51786cb0af21b6445587cb15b654ec27998130c82107456a933f15a2165c2c980ca8f971f2c37c8dc1159d1f2e0118a2f0b1e2b440468591159205442bc86d921263a0456a833b2b991e0e37a93391e251dfe0a8969c8ee70d7c6ee442986d20de456b865108511db60cf80388ecb1604564471d8e3a1bd4ad5471d97521bbc5d546e792fe43ba366d67f10ed1a8e25c8b748d3f3fb44dc91388d0b0864706465989821dfa31fd0e513723f9a308c6cb1c5d0826104876c88ef47bc05941838792060c8208a5083070f24525861d079229349e281832912292480b939504b6291c32c887914a6290417a893883070f2430e93c529123b0416589391b6611dc11f81828bcf002c028c02300a1162627197ee89b70fb4a6444cd8382071401c44a9803a05ca10dc21b0952166c175961089530f0c21244a78c761702247c38d12f510061a5841887ff0e6477941b79e823ae40db8f8887532f2c5b3430d971213545d442db95723e545c642aba1ca3c041b0911a844f1b24b1b41878a7e07da0bfc2371b8e18fc0ad894082cb0b6c67282df16310506b5a8edc827f2b64b468ace81df57945f540c3873e1ab205ec67b07fe447205dd1150cf2445a056c5e50d460e8a040d54b058101f672a8bee80d712c4254911a80d3136c0c340538a4e41b2027c6cb0da61a9a025c4b526be377a011c0231bde008c1e4804b0102013c05e807d0a3604c47b68783002a0504040804f00fa008c05e83c90a3604c43c180bb2f0e03bc0608a1500a60a0423e80c32411014e50a804f11aa012c1e48783002a49bc09880bb2546014c7b6930f015a5facbff86751c4e01ac0348e0d1aee19bcbc08e15129212fc7e18fb51fbe1c6c09f81559f563df20a1ce65168d02ee06c80bb301503be04080bd0046012c1e4804f00fa1e0c00a8f6d0262146c0778141898218c431b960d074617c46d7867481df020402783c900fa146c3c080ef03fa02f40118783261e038433a81431cb103be1398081009e0f2403e81310a361314b6287812546008c7b6878312925e04025801511aa4c3c2c381e701c209b44298461113a026644990cc80fb020405e80c1009e008c0aa807d1ebe03bc06c91ff013205940a08e510c8a5a3c0bf88530eca2714230910a8283055406c91ff009609c41358237002a214c713806b00d252740a0825882ff013c02583c91ca21914b47801510a6389c034899f1e4a06ac5d38b5117162ebc5bd971d16c1059604c8081009e01f4476817e8133008c0aa80ef010202f48ff807d1ebe013c060804b079224444628f25013252c40b240998356089c174827105ea1914b47809917662e2c5628b7b08b657ac87741658102013c077802302aa02f48ff804b00fa3d7c48897ab118a03041e4816504da09cc00a864500d2092c709822c81df) (ReplayFast.packedGroup 6 0x431483290c3217612c44434115844a0ae404780e900ee038c371801502fa01c410f8223042a004c139938306b2159426790c5022a419486190c1096219e43ad8f3f21720e54b7b456593fa4b2c514837f1fe9133e1398223099e1f64278c39f2ded133e1398013042a088c10f880d099e13fc31288f921620a9483b44cf88ea089488d90ad223241cc77e85db0962274415296f7169623e43ad8395006e06b482943599dde42cc86890d5037218945d78b8b14a21bdc9c8948f16c24c8c5c942b9811e0a86a5896ee811f345c13392cb044a01fc07380eb007e087c9c1827300260854111807700e21ad4b828b4b011e1314098851b1eda4c3c317858705864a8c8669645112632bc51a82b91015023e322968f011e1f6416186d10da65a6c27884cf1ad1023e56390a5216640bc13c8b6e80270854111821f04ce5f3404796fb058605e4139897125760e6c1cf801301d6345cb8282a1158e2634504948085435a3c3ec40138446023c1cd96fb043e05e413992bb12e2099c9e29395042a0b0cbe6803906b2004c15589d1001d023e2b284c504ce085404784e511de4c940ce92f5259d023e13984c504ce0854111821f2962023c270838f1e221462047c0390cc603ac96597cd03fa50f411d97dd254609641ca83d308ea023a11dc7010c8508966f7839b1bb201c4354826d1b16008433d82252a121fd411d839101d60e544308c7f0c0a1d2c3a487470f521e1440b8e091b92380c6e68de50542563c41646a98d5201c41cd87f5047609d2354ce43073619ec22380710fea1b841c88303060a0c1c6e48dd11b7a0a940118dcd04f2306c6368c6b1bda29da33dc39b1bb208ec446867b1b16382457e8df68cf737dc038839b0fea08ec36b86cf04da1aa46e68e4307220c0c1828e091b9236f46e88279054a19ec637488d90ee34ba370c6e10d9e52d46f78391030222260758879a61e00e22b2c39b099908ee1398dcd10f2159411d827104d621f61c88303060a0c046e48dd104f241845b345659bde21e436b86cf060e03ac987863b0aca146a43cd4f310ef03ac6f74873832631da122c4c7048a2a82438c4bf2e0e214c289486f95364b64545485f804601dc2f0893690af3f0c0a148538c7a18d450e4851878632ca09bc133026e26a2423c8812531048e2c0854b024520fea8d89c2859b0b34a82483384ba347208cc3cf08920464979480f846e17c474b48018b5e25ca3ffd22d0e861eb4292805906ea4d84338c4210ce11fb60e083d08f4b037c57f478389c61dd626094fe8ecb146c9678038897300740da82bd09064d820bac4b9003206cc0ba466380465c121f1c4e3294e101c1f2848b0cc65e6c1de83e28eaf070c38cc02f24891b7601780508d8b03a40118b3e817f55d414280bf0d691a2e02c920d28024fa233fc65d2751181e9a6927e8bbb2dcc1d98b768ba7013c4fc45af846e1bec284850f070d160e36485828b2f1a5434586d51cbd02be0a780ae8acb0c146fd80388ac72534b7d40c181821ad22abc6a50952197432d895a89af1e9419b44c990e637144cb44a992761a9224dc01d298a12a2002c00508e110a600e80191d710af625c94c302e90abe382930883470abc01185650996131c25f848b090e0e741e5856f054e07240c0802f0722068c243848b097e131c26584c928d607242a282bd2b463d0c7de8428857b06041c882a7005e068e0d180a926460af44d68674857b383413a82bd11c10abe01183a10aca132c26384bf090e0f2c24d80dd27060a1417184d726461dd4157449b8ade0e7401184c7097e1914264849b1e86340c54f8b2719925d74685449b898e12fcb4744298c8a3d0cb478c511992341c9c68b2687a74a8c44e42af8c8a4dc4b4781ab16a10a9e0e880dc848b1bf426086890aae16bc4828e5e82bb03d4998413f89961acc0ae89b50d961b4c47d813f0bda09b40f6c39d0d51057626586b32d0a26140f6899d0db21b4c47d813f048a17b412f82eb0ba654ac7df978f07ca013473c8808827f1644af94027804e2b6202ac1c32869009e0118a2f02a2119445688a902be2b6c1538adf0dd62df43fd87f70ffa200c3f091ed0f3e04fc565815d1592022c1579489159e1e8444493330d8a0a6456e87010a222b4c0138ad50c1a10743234027802e0bf406981a9273a048438c83d3004e0152157c023145e2b240459369156105760af8adb055e0c1c09f8acb004628bc0a882a715be2df4401879f0ff2204c375815f15b6158c3f683b315620a6456e94650a8a05743808adf0ac60e8c1a4864b0baa165c33f413f804628bc0a882a715be2df4401879f085204fc56e860f0ffd04fe2148acf004628bc0a882a715be2df4401879f0fee499c0af8adb2f8a2ac409f81ef1592022c3628acd00ca21740e98181047104fe165813e8853057ca448ada854f057c56d82a7055f522456742a7855e0a9c558886307661fdc14e87e5101e2b72157c2a715622b2c18c8acf052e0eca153c15f15b6522456783b3027e0b2c43187fd23da1fec41b86fd004628bc0a8856311560ebc56e829915960c148e282a715921e8401f82af0b6e29f40e742af8dfa13cc283850d0eae3c5c1c385f90baa04ba153c3af15ba522456782a709e60a640ed8aca854f522456785dd159607be41d885e82bf0abc0af81ef15ba008c51781512b32)))) (q (q (ReplayFast.packedGroup 6 0x8fc04d83df87be2c0486643df804e01f4866409b800e2494bf581c1004601dc8e2895b0a1e0c1c0c9860f1c8e4bd420e88530c7a1b1495190070a7a026c1ef84610175249613292f484ef3e4c1e5409b8c1e4bd48098c010c1e08fc5ef91c509e6008c5318c1302a25fac97a8277128a1074a0e809b180e0f9c5fb8dad181a0e0c49f8c172f7e2f0c387c37923e9026e5e98c071b822fbc0a7870f16a65cc45e1809b18251c3e38791ed0ffa218c6094915804e01f6725807c9213198475345958b2a3d9a1d2c007074911b6368846c920b001c07385e090fb1fe439a87f70f0e21f4bf148fd8bda17d425248ed800e1e3400a48eb8ca656fa472cc831339237e2b593c511bd2386b24801491bf001c2b586fd129e16da43ed37327850c160bc82e906090e1e00385070b660f2403b86fd09420e1a15dc2bb09f2237a0d6c1ad035521de14e96f4835b52c40d6485b800e008c07686b4903b008cb82969a8e6f008c00941ad834a06b4391c0232e0a1b5e075969a8d170de41e045efaefe0f020d7c023079506b60d78ed5037206b481d41af9dae3bf40d78ed48b5f08449004391800e12fc31b86310a121d542f789fe86eb126412997dc860f08dc37d83fd0b5e3e744ad4305846e183c42e98632c2e064c2f985eb13910c0e00386d68603245c4b742a5b0223faa11ac04d110102d604580b4844b0ce424594a6840b0c9402c955c80f70e241e040079b9a01ec6ff930f000d01ee279807b1b92001c1c88181060a0c04112826704d609940e489611f321df4297823080f7001c9df839104f206bc279800703020c147048f990c4a2dbca5881c8800f37bc075800709e62ce2003c00706ea37641c88303060a0c1c6e88dbd29c6379403d93c1296607d47018d65093209846e4820504f23732102c21106060c141808bc5178e0b3c168868a80f70c0c1808dd1044a373443b8d2f00f6099ca7a882d2cd621f203dc3910302071c118857510b5001e00381d306ea37641128205172a2a646e88d8b1e56359470186050e961c8c03d881c840b001c1ba8267044a0e441818305060e0c046ff8dd11aca37247018023040a0a942d98dcd04f22f1460d8a7718d231b40bc8235029e61c45b2400783a60dd42a28225197a1cdc13982671ba238240038dc88e6f08945ca854506ea074c65e8dd91b161cdc6b244bb809a00521bac3751c0608946b28dd904da362c25d8b95003e25840b9874b0f5208946b28dd904e23824424881d873a37da1bacdd904da362c25d8b95044a359400f896102e61d1c40b87430f5a0c0c18387371b7a538c6f2804b241a016429283750ce237da39bc4bb003e05cc3a587a91d5a1d1c40b87230e86480ca73881d029248d40ee928f103a540c22d86e9201e1cdc92b48d989ca3e42323c6570c8d235620394ec8307060c52748c587560f0caa548bf80465c14bb286b48ee35c148b040078cf212c42939503102a480c3b885bd000d22de6f1854b0dd249f2456c5810479225e5038f62870f225c2868597070d22ae24991c5034122a60118d16905b05e448041ff896a07fa406c2e910590046008880c913f16cc47247858be21e123adc32f0eb5211e11b8846809712d40254137826a04da362c2250d89227625992388cab1954543415d88a205723fac5750fe9225e2d9904a8c2b008c9084187830e4e121f5c22507d5100630a8400870b028c1c2489180662622446c15300462be2443c1511b2921860b48f3c862b494418a485b86022ad2416c2371cdd203600588908feb117c6a046b38d6634621a1c22506850e1e11b83868fdb03fc33596628fb317bcb964791ac5e5c341eb478585ea20023adc60f123d1d2622c8eb30e4a1e3c3fc854503a61cd4a31822a8dc301dc28888f28daf1e340fb415982b24302367d70f03a11aa627283d68cff073c06e41238dd2048a33dd837067118e601388eb180211645fd45c3a93602d22b2c2311b4e08aa269c4c50fd9133e10789b888a7008c520410f80462952025c0591bbe043c292820f0936114c02543a58aaa03721cac9dd00a10d661c591f486af072424e96568523437c1888fe0851348ac4b390a082cf131c01d84ef06ae10341aa94db02ce18e43aa84a50b86171c9fd859b051104ee09d829113bd0ae605d8b52851f56d4a0e828e817b425c773835d211d004e11280130d8a02f20a3c5110c7a142442d8870818757a48158512817b52c4009808300ba55d4112867501ba05ec133826d12da0254139814702560ae4b07899f06b202f406e81cf018628441d08fcf0a250d6676c922b05c1030e2b480c285c3536453d42b98026051c0ab826d04e643347de839f1e85051e009808300ba55d4112867524be02f604a8ed88177408405e80ba81b7036c146401382f2004a047d0dd07da4402035c5950cfd004e133801300d6131404782b9098a52c40a38516857301dc11280e301d2145c3718981022b01141e5406b811e087c1398013042a088c035893b05862504a58938319fa24046578a350a02011c77e406b843e09cc0388223042a004c9c1808f06b207f403b817d022a0a8c96a8d6900ca1c4c26982b908ea0b848589077223a4424293806b2be90b861ca867905c22dc477081b920e50e5688383f107de438c1d2911485c301ac33c950316e220643c882e1053a0a5c64542b9a146) (ReplayFast.packedGroup 6 0x366c4928e689257016c72687090755245633b84b11bb60e2448a4925841e47e248ad4b1261e3634235820f23f23a1c075835f1a8923de02d8e048e13101c1dc8cec88630e24741440989be1c241f48409086206aa02dc39900b6376a44ece6106be34fa02dc915113a016c70584b7124a1ef41f883f3073a3a4c4958e750b93529c20388f70b9215a41f18327083d24ae1ae87cc924b0e846b34915913a0e641d08e0b073a376c25b8d7d0f7a35fa44ec399071a016c1d08e0b1af2393c44e839d1d0522761f989151cd20d746a280eb1139245648a83f310921e8c3e883db1cf619bc73f88f7a94e101c24988f716512456233846510920fccb7247bdaed61ef49bb489d896e007c19b87a30f5a5dac73f47cd81d6354202dc3a11c161f3410b8d671b7e0e646ed805b07e60e746fc405b896e016c1c68de680b7016c9bb47cd9c1607f46c6839d073237e4b6a8dda83731f3469481b91b511f360da81b31aa9165ea8e91f711390cfeba897dd046e5e0c2608fc50b2d0bee19f85f105f60c9a13fc17904510236046827f16ba31343e68c3507665a3414b8c210c1e24523e6cdc10119164e098860904750c4e2f882f52f023f3c2c396250c165aea13fc593189e09fc5de8c4d06261f3461a431386320c4a3e6c02314d603e4401879f24a62ba22c9c313011a1444a448c35189a164cb464313989a314c13f8bbd004629ac1898c4f25c62ba2189c27f177a52241898c3484ff2494610808d004629ac094892b189e144413f9529189a107462587cd0786310a495cc4d011a37040118a6b186a04a407c87fd10362ba4bae8c530df61e142f885450ae2157c4bb84f30b4d2496046807d189a370461a83052d1a02346e08c2a923b37ec0d644d985ea471403284d9047d21f622c887c811b24946218c51189a2474a448c35004629ac378815108f6200c3cf808d02520eccb468299059630845748c2b132643bc032823f177a314c0f489f7107d2476628891d189924966288c4d07862476627891d18a231349c1892505de2ef2492c4fd004629ac3788b370ffa206c7e582f118a5247662784fd004629ac3788b370ffa206c3fd8837186a5a34b9585a70c060b2c2ea85450cf230846298583122b08fc615491385d635d2481c30917ae0b6458148ff8bea17b448148ef93961792474c54b1fdd237644692c8848b1a8411b8244919b12d4a8548bf9fbe443c7c2910b009643da459c5752ded228677690c106be42da438c0270296052452d48618ee2512242fc52328b5214e2ea86ac800f001c45f4647800e191a3c6c00710bd1de60038870848b001c1224147800e051a033c00700cd0f8e00383e28ee3001c3c64597800e165a060c007018102fe00380be827b001c09e476f800e274a056c007015901260038048820f001c0834755800e361234cc0070d31102e003840a8d03001c34044dd800e137203cc00700f10c7e003831e8e2b001c4304709800e27aa371c0071fb11b6e0038eba8dab001c459453d800e14f235ac007134d1ace00389ce8d23001c4d44675800e1a42332c00713c91966003891c885b001c2164657800e285a2f2c007122500de00380368bc3001c3bc45c1800e1dba1e3c007078d155600385548b3b001c38a4531800e1c2227cc0070dc5137e00386da894f001c36a44a1800e1ad2237c0070ce9113e00386568747001c2f24349800e1782183c00709f1092e0039288842b001c23741ab800e0e8a0a2c0070289066e07a8de882d300c492240618c2a085410c816900c2066c00a8349049607840d59383277e113ca46830683574e0c01180eb005e4efc22781ab12021dc2125c34902d201840cd80151d1e185410c821529d2092c0758031277e0f9a227d7dd2f050f9e00385c12d35092e00a8c47119a4e0c9df824b00760674a0897831de5092e42e81d70072196412596dd01262dc41cf845b156d0d260b4806103360054747826b0c2a0134b1783d72f060634a74866510120cae00384a68337185410a819b0656074402688fe8657001c0b48ebb0bd6256a0cdc00704d601840b4819b0c763aec31b84c10c62094c06583d109be2674149885f120a04b4751419b8692018430a82150656066c1cf8209277e2ada1a4d2f500c2185410a832b033608649c1816901d6525cc0988ff006217ac2f98341094a07a448090cc833706b4a46802f1ee6066a195c615043208540f0832b035a523401788fe86574e0c480839f0412433a183c20904320784480839f11410aee00382ba8507113c9b1832b19fe116467c427788b2053475992632fc504e6298859c8137001c141407d9b82001c307807d0e024bd48e297eb004601dc13586410c860d2498088ef0a1624fc98786c5123a23a4250853d0eaa04e44ab947680fb01f407591c500465fac03e809b09ca0a0413b802f01ae01dc50a80e711da267a13bc007004601dc2f980cb1d761aca04dd2f5013609ac322415f9602245204dc0eb00fb026cbf589250c1e08fc06e841d283a057c193807d15f5057e003892525ea026c06e841d07ce5faca0e80230c1e08fc272863b09a63f44b5d863d01d21b14803827715ee25e403e90d511ba3c2a04dd2f504d6183cbf58925047e4714183809b0c8a1074a0e885300fb156c580899100fa057a429d0d121920d7c0758eee813724948e283070c1e)) (q (ReplayFast.packedGroup 6 0x14cc1988117075610cc08383bf00b617149518411028a111c1e180cd08ca0ac459a8b31023a055cb22411d9ace14cc00f86c30d7a38ec45b845c822f016c1c0862705a617149518107078a01dc263891b022e04d407e83c1069a005208bc05b05a603343138381073a16b408383c500ee1714263891b04e24a8c139846512b2110c1a586c707820e14096834906360b52083c0cd0c4e0e04299833108d611946748cf3020e16b41d58c9d0a8a2c7c08b86b71e45041e232846b19d2189c02d85d50d7a047408b86b7163e0ac4adf82cb086d033602d82d30b8a4a8c31383810a660cc423584650cbe213422f81330756131c13886930aea15743fa8237092a12943598107089e5d4c48d80eb019a2fc2169c3810c4e11a4299833100b60b4ca91843d07561b1c36994410ea90b56b22841a85a7189c1c093a11ace14cc00f86c30d7a11ac2328447073a117c1588b2311a62c7c59a8b0507862cc4169845d05aa22da169c5330666016c1c0826b064239ec7448e17043a16fc2a38e7f0fae1cf419584f71d0d0ac6313845f088e359c02d85d50d7a11ac08e81170d6e119416981090e661ce43c3884b0d0633cc65683c505622ab40e9807518260e74c0d42d38c4e117c1ce805b08ca59141698cad04e60b7c7b284ae85a7189c232845f2c8a0e7402d82d3095e09cc7b24469a742016c2ea86bd023a045c35b846908ca33d465287090d822512384d3a108ca11a4652805b0baa1af408e81170d6e548c68786c18e162caa313c46708ca11ac67784691a1a016ca4e85d50d861b0435b94411a260f0c68884fd2a4e189a21bc26b2f1d106e2998d671c76387c6c98d3b2ed606cc173c2e70f8d0e0621b97f708ce1194235841b19de0e044ec85330662008c1e58015006200e221bc43708ca106c235846719de0dfc3de853306621c2401180eb00720f2a21bc7bd0f020e343de841b08ca11ac2338cef07020dfc38489d9004603a41e587c32d7210dc01b80148f87119c232846b19de0dfc4ec87bd00b61b2436c8495098216da384c46b08ca276402d943d092a130473887091d3d106e02d841b06f2527220dc3b90f7a61841bc83b907161ef4299846708ca282c1e1837d06f634443e188cb08351f0e233846519f2282c198805b0c1a125468980eb098213f4bc9919a8f7b119c234846519da0de4686470b85ae56fa384c35b0a67016c9df8dda89af13042da8215089e146222ed76b243a532a1edd3bf00b50dde139805a843b16fc064821c824b14cc10a405b824a0f6c1bb8d5b00b634940758d7e86ef52c41bb405b824a0f6c1bb930f1b06016c6c383891af25db4bb987c687b70e6c1bbc12500b6382c011837707b635c473180131b2e11743a181751c4111763d6838f08635db472743db88620ddc01183db024a016c70583f307e235f47558d811d26004c6d2845d0e861eb41ae976d1cea1c24741445d82ea38b2218c3db08ba0ddc00d87bd0046004c3858e0b096e016c1c783370f561d340ba84d71d5610c474144d79c16016c26b8e328e17016c7058da509ae36aa22ec3db024a016c7058d711cc63974bb4838f1c9d0dde1bb8d3f01d6395a1bbc3db1c160ddc1f987cd1af90dde1bb802307b6016c22e8eab0026369401084310f851176011837708ba004cbba445d80b6382c01084d71aae03ac75043779c16008c1ed812500b6361c6c08d2507e6117470c87bd0fde00843858d5b1a2e357c19183768f870e3c74144d7896e135a3dece0b096e049402d8d871b02135e26b8e188863555cbb643db824a0e7c6b341259c1623dc258812507b6007c98b83370f7a1e9c3f98e19086239ec1c58e92886304941ed8e0b11ee12c43de846908ca10c41c58e7f127e33d2218c01f09620cdc3d387f31c321eac3a687a30e161ef4741922d1d361c241c58e751b4a0d741918d51115236ea1edc4310f860e5c1c48e8307b6245473f43db8f8610c409288f71c16249473d83db0fa61fc470c83971d0524961c487c38862393c09287c306f211ac2328ce88f87119c2328cf88863049470588f71bb60e5c235951d0f861fcc70c843129623692218c46b1269049647b8e0b08d6249449581251afa3974a588430824b24ac47b8e0b024a0e5c4a0838b1c9d250623585252a3a1eb440a89351b2e09b42d78e34926b5474a9287c6824b12c4361846b022e049435b801f126a0e2c73f951d23f25ccc2cb87c70cf24c743a68e450c0a09b46d14935841e08446d1826d1c8924ae4958ddb126a250470588f70962007c98b8945129e250c736835d01d635224a7c46b0716101c73d91f9041e08446d0826d1c7d2516233846908ca343c22f8d0c864711ac2348322928724d44a0892b1286008c03b80eb008a196421983e507d2101c20e83c32fe63bca4a1c46b08ce1194bcc8cf2928324946fc44b98c4a12e249ace0b11ee249449a493f81d6101c6a2835d1cd124d649a85db0cf2047435b8465004610745558b3325163044c0489c119b924d633c811d0d6e11a4232841f00462a8c5958dc11382333a495c92511ee52c41cb846b0863369491687430f5a547421849259c1623dc258846b0cee0fcc1f7892b122a394ca5883891b42249473d492b87e619dc258846b1cae52c41c48da3124a39fa48ac8f71c1619dc22384b100e2245449594b108d60e2419c848b294e) (q (ReplayFast.packedGroup 6 0x47c40b98747102e15443378f2f018a0aa2124c03301ba086413a423b89824efc3b241f1806616441d181f10476037480e938904c108ee23e89a083e316440198395006631e406e41e5895e14140f2860f04761b8c52241e5895e142c28280330b220f2403b82490dc6161c4ea81e5072a07c2257c701261215641e48077113d126e20e92a2890b0b7439f446d94a22a5414b8a7e88d7008c51e4469896a083c24d44678dba06b2232c02300ee121c248887288bb50b451544438eea00cc9a244398066135a1d2c619013e197c0d541f18e02142c28283a5049211b429f81f8803f007c00d80211d6903ee0af80fb2bce12940f893e4851342840c98288886f4474312911886a70f0c1a940db8322036a218ca13250d106e4a68554882339f406e440b8ade157447741cb8066072a1acc35907951026011807724be00c4142801487b72fa43668bbe870b303cb468bea868b19d4099432d88ee56da096c7e70b8a5712060c12d01820f6a096c0c1074225c2060c32d073600cc2d88345070a485409a812d018200e21c2c3a10a0a00cc38c83a50da20e1403e89de868b0f2419680330a0a0e6c04a92450ed90cb61d083c9092e102419686e3002609c4114432d88120e3c380832d0c86142c01983a1079201dc304895d0c1e3c440f4926d0d090cb620485b100fe0e6c1a283c900260cb21a2c5b10aaa00cc922800d10b50cb61e480770aaa0cb401983a10072102c20885cf068a4002208c1951ee5102e01c83c900ee1554196863500664f9c46c8265045110261d0897107b70f2403b83a1092e1c0469985b6870f190449d860f1bf50e1638083c900ee164498492091136353a1bbc0330c8907e663a81f884bf17844f4425580560f0206fc0e101bd00ce98784cd006507ae03f81ea806709540198387038d09561bb8033070e14342d98507034a0f2403b94cf221e40dc85e90eb070a120c28f85250a4e129487b906f1342538c151825f215209e427d875104a90e161e4859f221e3f7c0e08d6086ef00cc1c3850d0b6606941e480770b3e443c7ef81c11ac2147c292852721ee41bc03681c70c5e00c400a41c187b651d206fc0e711d900ce98780eb006600e203cd1fb11b500ce2d8838700f20f0cbab803301d2038c98781c10a2214340e185b3034a0f2403b859f0b6a102420f838b2d723b6c4aa88910ee2037c0fe884106ee1a4203cc3c32eae00cc1c3930f0382144428681c30b66141c0d285b50b620eac1e480770b3e107c03c8715094a3f0c06fc51f070900ce288850d070e03a420f80df07921b1407184f90b66141c03b85b50b620e7c1c783c32eae01e425280330cb2102c21c88cf1ede287a019c0330e51037e0c880df245613e40b543db83fa48443d74387a61e070cc1d9550870b49dc6b08abe86ef063400a43518b661d141bb8583162239248fd8351098a173a1bbc5b3101e1d1411b84c10bda09ac96583510da2500c270861b01b20cfc19c8039009a039c00a80670ee2287a1a8c6fd079219240d583870cbe0ce401c80e7050a04043c6432b9de226e4762432380322332190c4c1089e145a173c28b0b3908ce1de8350825308cc09488fa83ff3f84881911520e2433c0ff90aa80b7016c90342b180b6524a10ec05b2849049e02d81268373016c40341a18d2e1a340d5412381d60742027c04f0b06048a099c6fb0aad0026265800882470e1c2e94037806e068208ec5630acd03364c9811b1061017e26084a70949016e6f882b100be0cac02d84c109c618ec289841100be0f2403b832b09c6016c26080cd08d6119c232838f0786233c677405f80be033408e832300be04741908e76823b04cc08e82e7007e0ddc23582b1043a0e147548e311d2a06e41f681231d0e0ee4bfb81cd171d048e02d852d02450e16190811c843b0474173837706c236a2099c11d05ce016c46a8384823b016c08e83db02662354729413387b6398417383771b2e21643a187d1043a04ca208c8d500b50c861b082e785ce38a40758d3485cf10441bb805f00b60b9c6a68d431a5206e41588d51090a1d2c3d484db11aa3522173c41108360ddc0758da3036a0b9c066838f1cfe5db4190441b9d3e03ac6aa4411823a03ac02d93bf1a7d0e161b08e9e870327b457f432b80be3782191c39b1c990c6e03b8014822f2024221405f8636045c02f835b1d3d0c861d08ea08637017c08ec3db1cad045e02f83db1cae03341c7811d00be045c3d887c11d425db473f411789e6017c1ae8323022d0b5612286890429049648b84c12e760494252405f80be03ac16a405f80be0d7402d831b065619bc1c084b306420e1419187b10f825db40758d44870b03ac696432180b618ec2608e9d09ca3514289859f0a99017e02d831b0c76047426083db1cc6017c3e387bf0e9a1c341918db51d3a4b3c0e08d3f034a365c00c96b6863703ac18d835b06ba355218dc3db11390b561ed82d5023a398a16ac35d023a355a02fc0cd07420e3c2188e6280bb017402f842c85a71c640d642b1873e0332099c0cd00b609ac1cd8e10824709ac70d411d8742033208bc0cd1a9a36e43ab8e9e820f131c349855d0b821292066c05b04e20e042998331022e0eac223805b0c4e041c1e180cd04e6119408e91f504d65e3c1588b35160a2cc457781230462009a08ec62700b610dc31382d30702) (ReplayFast.packedGroup 6 0x5862100c269049e2ebc5628253088e02742d6935d06d22e4c100807526924c9c6424253958a262c1294269958a2e6c22b8b7b049e2ebc0118a512622200c3cf831917160b3ca2b424f849e52245c58ac517362434491826905264bc45bd429385ea15ac44a8661067e39aa134c24f0ad627e212cc61709b1093e1e48a51158a2d4403a824f174e066c129c3191715093e1e48a51158a2d4403a83c3172632148f6879b0ad21bf432f845f0d560b2ca2b82f11715093616e92d88403008c52841ff991e02e466141e985be053422c854b11d21aec9b740af807e02ba0efd8610c35023e047910a837f0e84b2c41998b6210e20c4c72b2621025ebdf80f909e6025c3fb41558116053c37b97130d9a1e542798097a4ce025c0e641438b021c9c3969267104e22b42d581810ef504de8ef93591e7502c67d98201213d02664f681be80cf3f5c76283611fc500b601981d0802f01dc1428904800700340118017079618dc31e87030df61b2c36386c90dca04c4142930f00ee00fc0738349002a000c06c80f1005e0e2c1bc83d305060404016888d26261fe43fe873523da019c4578fbd016e17b4045808c80cf4b646cf8b0e805b2a6c5918cc50e3e2702015cf411fb63f5c4938eac802f00340988023002e17ccb62878125460f44bf5960d00ee3db406585f1064218c40758285261e039c139826b0692005413881352f9e00b40cc84bd005617ba016c293057e05ec336402b84e2357404781ff0716096200bc02301d600347b6828500ee0ab42c38a15097e13142b3847d01ce0d2400b802b04ea370409a824d0bde5484512402b826a09943b797cf049a17ba00fc1350691005e00680eb02624c3c001873b07160f4a006c02300660a1402880e7060e005c00f802f2fd600ac075970501c25c9c2d9930f0e0201dc1298375001a150429c837f093e085408083e1005a0bac23085330bdd00b63538d5d045e11841e98142803f03ac011807704e6099c13682530b0e15041bf8d6c802f008c0198051005e5fac01580eb2e0a0384b9380e7060e16cc987850b00ee00fc30e83ab078616c46e08395001a261c21c860912923c449518189002e05b4208826d062607a404c9137003e28d4480964512ea02c418582970bbe307a00fd12103be411c8ad826922c9005e23797eb0312147c6e084470b3e03c4073803f04ea0b2c09b82e903fa59a400b81551fbe276c38d4017811a0aa481b886f01161f54b61400380a203ac0d7901104a90006016801f277e00b400180011eae0064761400180060eb4016801f002e00640338f4d0b760e241cb8f4b1ea20fbc0004067802e366400c8003005a007c7a782252009005e001802d08523ad2001c017005a007476983ad00063b3c255801f07320e5c7688ecd0cee0e247648f5d23f1000e987801e8003000c000842307ba47f41b8401f803e47c476380171e8d00b607583c500ee093c033802d005e0052127c43b0c8a161c1e2807704f61aa412a801500a2028c07380e111da11bc284850f078252442a18953045617944a497871ab25ec4941402d878a01dc13d86a900ce005401689dd117900b61dc843b078a01dc0338015005a5c9c2e083bb071209ec354824f0c8a01342c992a302aa37042f7c22b10ad05560aa801d1fbd10ee1e2807704f617c49df85ef042a1a14015825508de0e2c21d86968d0b0f1403b85ef277e17cc2f882710d52005402880e701c223b49c18509045a03ec34245ef878a01dc13d86b30bde00bc35e864107811af62f7802f0d6f0f1403b904e8bdf0f1403b8045078a01dc13d85f30bd61acc1a085ee86f70dec1e046b38be209c41e280770d5200c4b8283bf08de039c07088ed270608d411783de8d530f140758077008a09ec1c683c12e0a01dc022846f01d609ec1cc804d12a60e341e098272f020e7434bc2830d2e3e8400e8ffa8d2f008444c46918df6056c0d546859e56431a320c067002901ee03b807b0795189e3a98f291e4917b69a381e11f99170630789468ab32fac1e48a5a8aaf17c4400441989820c8a12ac03104a910261e5837d078101ee022807a81b303642048418806b101c1f28433294a00d432c454d8982452226bc4d717ad151e26284e3064514ce1f484c885ab17b434983990d1215bc2ae80771236129404d86b305aa0d0420f969a8a63129c04d452d92f606b2293c5811771146644683291629144e16c90b28a23221c07c450d8a361aa4191450789ca0c8a14ac7a5283905ee38783ca80bf3404abe8cc71a0e0a745cc846500be554c0c586c90da24b2c12d8ca102f614c4b9d82cb05a2546c684417bad1a331a02fd57d1a0e331c54e814f0de60234045805f047e47ec6508181164a0b3c0799713052a1e5435d821c80bf341cabe8cc7053a2e6423289f30d921b4436c84890a625cec02f817b2d1a0b2ca8d9863112512262488489064513ee2aa84f9889e0c8a26dc2032029135e4818df2899b1b5434984a7020d05960b28f08895f12fcbea446d9242509a1d1d017147e11b2191c5190066144a166c52506450ae616694e12a09098635682b884933f440eb423b836643120f8d41d038d03162da8033018a13140f292cf134103160198591072a0794019823b203a485499281d31612164406e938903e20f0cbab824909da16cc50d803301ba07f42cf88351e66))))) (q (q (q (ReplayFast.packedGroup 6 0x2e645d4845705fa0f84bf38b8916da4bcc3fd87e1024206a45d283cd03fe03fc9098bb085fb2de45cc82df975261cc5d8831925e22e22126c24d17620c645c48b991752115c0118a4f02924bcc401879f047e0b7cb23830685bf09345d88ba906322e245cc92ef169e094c9788b78849b2ea4c398b790403109c0ffcb9908ae09345c4418f85d20784032414385ca5f3a05ac4590401025e1c980230896025c4be80b5007e050c37c84228287008c22580b5007e025c4be83132afa332437885df10a102d623a809712fa0c4cabe802d012e25f4011844b0286025c4be83132afa017405a8cc908ea00cc0c7826f2d29063e23a809712fa0c4cabe803310aa063c3ae85691271063e02e82df1ef5050e03a8854816b025c4be80230896050c42a807504da02d20a1c09712fa0c4cabe80230896050c02e83a710a9050e04b840312f9025e04b847503fe239423a802300ee050c0c7957d089600fc0a8808d0116160405b896b23da33243fe886283ff11d401181430d961b4cb2984f90da61b2c03b818f02f20d5c2cd83ca831f00cc49188de828711d40a1818f0b2223920c7c475028602543ae8023089600fc0bc8151011a022c42a8eb308b21ff439891ed00e215b43d0823110fa0ba46474143807e008c22581512afa050c046808b0b02260c4b589c482871d74011844b02865d7442a414388ea02543ae80230896332463881ff0c020bf4adb87f7037215e4472409788ea05e4011844b02862154abe842b0eba116404b83d703a2063c6b597d711260f72215c023089611d40a1957d02f210ac04bc08d0116025a215c2f5028605e441d81d1091a23fcbf98e0c816b11d4215897d0872050c05a957c8873008c225803f08ee218a215c6f90046112c201803f08474dac42a4403862655f40168474828700ccb1740b590aa008c2258475062625f40bc80772eba100c3ae801505ea15d41188071016a02340c683d6816b1bdc04581430169100e189897d0046112c42a975d0eba11d42ba807f2cd50c4e011844b03fa0c4c42a86f7029e01d492982d91f8e264a189c393062602342c084228627008c225839302a2100c66486ef12fa5664b4e87f90ffa15fc39a91ed19662154215841f0626117c32f8379087a101c8fa4313add20c4a215ccc900ea170c196811b007e202475796e923b9108e66480230efe112a201c97d0eba008c225839325c62c3a0ffc6510ca607fa0aac08b029243bc16e879d02aa1cb4a1843dd82924c4495c8ccb10fa323a1c2c2e9120d0cf65e48be117e90b2629f82c885270a4c00140ab81560c06322809c8233138c6b540ef8b024cea069c02701a6305c5fe8319181e2fac1c280ef2fd1034e0118a5f02920c046028c0f1d661fec3fe88030fc247b43cf90ef17d6046460a833d023e034c05b8bcf007e107c92741199d66200c3cf90ef17d60464be7433d860230145fe8c0f0a2a302c2ff85db08061e2c1e68bdb27420de4ab88bf28603303c1808bfd004e115c19e83dd17d6108c60a887b25e22f3cb0c8bda88471074bc043dd86320c0219ec457060218643068bcf182a21ec18c8bea8603305c01386eb0046297c0a8847b10061e7c8778beb02ae0c5c08cd8732b5103be4c880ef0596009c08c866117d624f4ad095e7179e0a5c14c8b4f182a155c2f883010d2104665f586f9026a03fc605844d1c3a13543fd87f70fc21f941ee8c0517fa0464215812106760da45e796190db20cf41e08bf287bb56d45e78299182a08fe37d85f10f89053611f8b4d088e05345a192d908be11b20a6c23f08be009c5a68b531d661fe439a814d088e403c2138b40847f114c230802711c62d34473844708462d3c98888030f3e10e4165839d07ba2d0c42197e516821984443895f167a1df411f825b109e0bb221cc14d26b20c645a1442388c22d34223856907ba2d0c96c8b43004e0b2c1678b410e8a1984724864912be17542fc809d11ba13cc49c43dd863211821cac8f90bb9036e174825b2c92036c4408f751e190dfe0d6968f0139045603b811486eb000c28d40b1911602c4101820f1ee10d56a4483ca837f054c0a88a948157559485e40958df23b7a02ec375079202541cd9211010655d41d081bf2df65e8451382c702be33f402e90cc812b0e6c1ba83c92aea0f242c78591012a02ac2c683551d6e10b4b4d41bf86ea5bec37e89f9037e09bc1cf8dca86eb00cc93743719e0e0e7c86f4349803600847624081b05202020f4c48b03d10cfe349853083d715840f542e78d920b9a18ac60b0c8d08ce273823280d7157c035431380ea052492d430b804601da0a3c4bf028d0c1e184831485db08dc41f428f84b60a3a15fc6fb09510aa62b886988527008c05f426984b60a3212cc65720361de431a86b4849f08245ce41e98932171c5144189ad2a3de204ecbab03122d4404e8a0917662b140f48baf07922944100c4411d66046c3e787f883d302745d98ac5031207a45a84189958a06245bd809d30e62eca0c4c09d14122ecc562820105ca242c487809d141207f41278b61004629440c49489175d093e04e8bb314122b149e48201849a2e2a04ec24f04d208045a882ed04b23a2c04e81e1158a1c7459080f10cc220e42ba82670fbe477212cc24f04d208045a88023175e29441768ac5121e242c5b0872b2622115c5cd425384b2) (ReplayFast.packedGroup 6 0x138c19185170b62097c01c40ef87a2075a068c2f5097e1ab426297de819b190c05ac60f240900c69208176800f00c4444800680630f0cbab86fd0b66001c27284430ed200c40638489006602d406681f9013f027c20f40cd8b66001c2728443016a0f0c06380330b621bf480080cd2456107a066d75705ce06ac13286ad074a1734b5c40b585d63922018c0c700664b3c26285b32cd2001c27284430b6613c2003c0070736031c24485b30b620f2437e8033018a03440188039050a020c05a84e1089e1924a7482290d1a087a05ac3c900660a141cf8083018e16cc20c96f68063001c1cd80c500661c647929550800f031c24485b300660314068800709ca4dc49b680dd00161592003c0c7261e16cc01983c90072033403b85b1016a1bf41a880ef0356113c35282850636038407382650062001c14681de81df0bac1e482850cbe040400b40d18066131420892cf05ea0d42066c1990d1a031c01984c1259e0d42063c5b30b620f2403b86fd006603042b1811d0836079400182150d4a48141cb8038816b124c24c848b0bca5f7203fcdc1198a017c03f8c9f15362c8cbf2879d0e7203cc7dc814f020a031c591807f193e3704662805f15365f943ca8787016a34148e882512786074c329879710263ee40a7807700e20cd45fd80cd10fe1b7c814828319d217541bc8275191205e463d844512f62e5cbd3808c819b0cd45fd8071018e2c8c03f8c9f1b82331402f97e50f2a1e1c05a8d0527c64f0a063cdc1198a2a6c03f8fb9193e2c8c02f97e50f2a1e1c05a8d052786074c17b80c70f3a1ce40a780f304da0dac08240c79536053c02f854507964c8c077808c816b3704662805f00fe327c54d8b232fca1e7439c80f31f721bdc03b85f1016a2fec19a8831291e111c67480c72e5a151434887630b360232063c05f0c965174a2d9439011902d62f888b3088e4b9a03fc05f1b82331454d8077018e033404680b517f60ba40bc8b2302aa341437d85f10cc2155c03f8385089e258a05ac1fd0169033606880b5818e2a6c6e08cc517f6017c37b8b2305b20334707844719d24d7414182eb016a225a068d41b0795031e02f8dc1198a1bdc54d814f172e219c2808933008e02346749435030206f414b97e718f502d62848e00815f285432185870d224afa031c0f50116193202fc0631a12017c05781fd024d02bec048bfc80bf018c6848b25198e0b74877879d0e7202bc08680631a1202bc5928cc705ba017c0d480b51a0e0a740118a9d029201d45fe80c719420ba485940c7a1de1e7439c900e815f02bc5924063816a341c02f81a9164a008c54e8319198e0a740688c7d018e0bd4069807500c63de2068cd0700be06a40118a9d10ea340205ac19b198e03440cd8cc71a02008c54e8b25016a61f45fe419b9a022c940cd84851a11066e02f81a91a020eccb4682970596031c63e405f80be034c680819b198e1be459282d900462a748a79712833703446808b2500462a7402f80b501a5049e59280d300462a7405a8d0080bf017c66380d100be331c59293831a020b94c398ca080bf008c54e8d010df2453c093805f164a008c54e89f32e2643bc1678d0919421e142f8807f02f2157c1c2895a82c3143cc1b41278766340206bc7710455034618c8d0880bf008c02f40638046034c0388b25010655d40318d01109a066c67d40c7863203441298ca103fa331c0d480c7164a0a741678d0707fa5fac2698fd11cb5034666381a900fa034c683829d0a262c92063cc99216502be22c8d0080ff3e3c17a82fa80bf2c941848d0700be55f414c86f303b6035c54e808d015e342403f92cb04d20944189407f9a1243bc3ca92670f3a1cb416e808b08ca05e40fe814f05f227c44fa8181032208e411e81d30d76161403f82e919421b9c07981d9043a049c30c80c719ee0344999807302c21c4440a877704ae354c23f854f205101fe8e289f312ca005403f822e815f05e404591c508ca053c4f982f504a6258c65082cf01e65c4c3ce87950e721cb49338787015e33ac13e8181047208f40e986bb045e08740389403088e363a13ec46523f642849658805039a0bb412894cf0706493467d40af811609f499081d3030208bc0e68071015d0c4e3738ca082531ee409441ff8006198c0ff430d8d621aec2d5421f873e087c1cd81fd01d63d0c72c40fd8cce03f421f42df945a293422c8a52827b00c409e424d8dae3bca122c65d0cb6256c49d40a397c62ffc14e8b46809306bc05180492ddd028e1e28077071a0e841ba82853026095400a4049904a554200fc319049a0f0c0ab831d0d920c5c00f804905be0934c0482452be615dc29a8255078a109499196fd165237046b5952d073a26dc05182fd299e0e8445383e9082d028e0518f0d04da595a00fc2df30120374011948902ae01dc142831d0d921b2c06c830d003e12f2186d4cf10121992183cf250ea650746c4922085fb246c25e42dfb0125224b83424d80460d52122d809034501262578dc125261c143c892930e0a1bfc257938302ae4074404924f04da34e402442018066080418582370a12311a11bcd6b0bd604920f8d78703e1080601982450aea1a8411b839083ff0e3c1e041a995862e640d482df16f106a60d48bb104022ea20d4cba906322e245cc81a908ae4bbc5a782532c8e0c320d4c24d1742)) (q (ReplayFast.packedGroup 6 0x24c42f881cb009e02fc17a8e6b2806197c46b825b07860bec01c975704de3c7217dc1690e323eba12dc5f50be2047412d8350817f013c05f876513f109bea4e96b8817f0f2405f41cb8066013c4fc80330786013c6e5861104de0e6c12697572dd6072a17bd0e30cf24392173c04f2789045e1c6811685c740f481f8677207105060a096e88197592c27780ca830f16b40c38b0b276908e625987c7103208e215bc88d2d1a2c5c2d381f3a65656620eccb1514762cc40a781f8836b101c1f284330cb1037e03b80de836300cc04ac6d700f328841e180792eae00cc18f981d06765224055804f079200fc0d888710b6e1b944ce82fb0792167c04a8bbb0ab25bd453040958e4e47b43e4879b24a2105203cc3c300660c7c05594892eae06c433e83c928f213ac03c8871303a013c01f89f9012a267431c93130ffa47b45dd41b18066592a0c2ca65052e29a2055c18501d602ac15b80e5062e09b40ec418581560c5c027897081570bdc0d882b703fa09bc18b831f07920a1403b80ab11e617cc19c81b528920f1c0c241b1856e09bc173804f1f860adc05583c905ee0a1413781b105ce039418a89a103fa07cc17183a32852024a17bc2b704de039418b81c8836b0b9c18b831f061d02ae15b8271062a0bdc0b682e7062e0f2403b804f01d6038407380ab09761dc484e40ab8c8a06d4055809d041e279a191c6fd0ed10bde027831705ce05b49c941b181ca0c5c02781b0856f0b9c027884101d609cc86697cd062e0c540fe804f079225c42e989290ab607f401f8165065a084421b40e5862e07f41e480e5056e484445481fd009e0f24b558cab2aea0d6c3d788c1085a0efcbab42b78736039618b88a903fa013c19193c528ea03948eb853b1f524e52072c04f062e07f4072884101da193c4fc9489028a0adc17b4323809e22a47e1431785ce003424483c900660a140fe8e7d009e3f0c0fb80eb01890b9e1e481fd05cd0c560fe8315079248440fe804f00ba465218ac1fd062e09b418a431fb04e0f0cc109528863b03ac85e4317809e22ea187c04f061e34aa18ac04f1a9601746734313879201dc0278d36861f013c7b582ff86b6223a06cc0eb01ce036217dcbe914ba1dac5f842e787d6020a172c5db20910b863808d62858f292496c8a4c8587194c17f42c18afa1d82151d43507950a560199308832321740c8802300ee238213ec88d276504fe1e486e0809f04fc1cc804f0b665a6a09fc0eb027d09a678f918706c2611a09fc399027d05be344849c827f013c1db401d8c0a05bcbdb801d1f45013e1e19757009e04fa12fc033039d013e075804e827b06ac206813c827f0e6401c404f8ada013c06e83c92e09013ec1d856d0b6607240e7813f009e14dcae1895108dd013e2d981cf0ada072409f825f04e6013a131d41d09de0a5457f845d082d097e131983b04bd098e331856d01b9097e2d9826d0391096e01992ce83b307241bf40b180f603a40ec40a796b25a345af407b80f6008c03b83cb07320e6c1c481d9016221a405340b1a9620e5c98780eb083a4efc49d83390916567415f8283133625bc243865907822daca0e831f05960ba415b81cd07c202c47d641d9a77e076203dc39704d60ce4987852f00f6122cc1b893b057e126c1418389087901ee9878339306e1074245849b04d624ecae784870a5e0994133839700460e241e5807b087a0eb4332831f2dda0a8c357884484af0e7c2d6423d883e42f211cc0231ba908be5118e72843b189404e420b8ae25ab20fcd67f0b4d0796197858a83bf2d7c5c3963b0d9904b6306812c83bb13f4280809c83b7130c28341d9a61e19120dec4c3064504060e8809c81f719dc1a3405b8c3e188c312805a80af015c3af81dc80ab0154a99406f804601dc005804d203a2a22032c0eb01f601bc07d80e701d6008c03b86450b0e1bec18a8f6d2d7602bc22f891300c901be028802f0a3601ba07dc0232e0a03ac9df85f11d1902be37d80ae80df19141bf406589420a14080404f80de008c03b804d002a013c50a864306ee609c4348408809f008c03b938301c2039c1a1804f01f6099c1ef80652a5e1c4c11a846105060b1c0a2820b0da2011420b90bd22ce46fc452897d0bb6059207dd38307be008c03b82350581013e0269383108e076c0268847004601dc320938301c2039c1a18267061e42f407d8569009d03ee01380d307963f7c88890cd21ee3e141d68bdd2cf624d408186252b2d01be0118077009a0054320938301c2039c1a186c90d9606f407d81d9108e1bf41e5804500de0f044a981db04ce174420b89a3294607220edc2751cfa5a3c95e90cc83b31b1c9c181d905860f7a0ecc1bd01f64e0c38380330d8e013401180770c820384073834304ce4e0c18781d904b60f7a0ecd0bd03924e0c011807704c6595c170897d1f6e121c249846106720f4a07dc02300ee013400a938301c2039c1a1807d0c8a1bec9878e7d0a1e142413a830f01f6396c1318e98837b1b1c026802300ee19049c180e101ce0d0c13593bf05860f7c34986950755066e33c8bac83330474100804882ab197cbcb414bad465a342934127829e052c51e411d88861384093811d00661e0cb6541278c761304a60811d00661e0c01195e9293a0f2c1bc8a391d5d04769df80eb0c7613043b2410d804601dc49b41058982) (q (ReplayFast.packedGroup 6 0x13c037851b033206b404e81bf809e06640d681a9003e0e646e196ef049a13f401f833b218260bcc024199809e064e24781ae80df15cc0df80cb023201bc02797f30332013c0c941bf8132013c2ba801f0e0e06fc0cc89bd039e1b4caf4817906ad073e0278575003e1c1c04c81bf0393011423b41bf8ac25d5ca0e803b09de113c0b384df0845064e35b82fc82cf166cb1040998132059c2b98561073210fc183969a82cf15cc2b08654826b032c144941c8133013c6b584650a35015604c84bf00aa059c00b82010a12285409a860f0f965fac9ca8281203a064c0e489a2826b015404c813502cd005e25f804f104a04c40d7801705f9064e0278476826b12fc027813509ca11f41e88237203a285447294d908ed04d609a899d027316640ec4135809e04d413d8138826b013c0c9882508ee005e09a80172039064e02a81a5040214240bc83d70b0e0aa4987804d0325066602781ae83270e741c68f4308ba0a7c1484167809e151418a8d6b2c5a007c27281bf133a3f2419a409980aa013c30e8d6b0a3658b4272801f08ca2674446857501320a6418d8485065d0266027854506a20dfc2c0959480ab01541b5809902ce064c25f8489217a007c32a849a8327013c1aa805506d613f486080990196059c02a836b0332126c0c9968f03d2108a0ccc01f02cf013c2b9809900aa059c0c0c0eb0d9d059e0bc809980aa013c1a3851b035a026407584bd042e132c4f483fe81330154027851b068e0dac027835509fa430400f829d05f5015602783550a8a060402a83470a02007c2d38575042901560278055013226f40d740998302026432298130886059a04cc181033101560c080550132073c32280cb0b8e13bc21141cf8132183c72384bf0a12528c91081c98ac250b202ac0550302536406581998402142450a82a9050a013c1aa86e909e60ddc2c08545003e0bec0cc85a48197072400981ce80ab0604123853700aa032c3224055848e078c10b8055038e063400a4181809e0d542a28575030213cc6e085a7042b0bec142819990521e7c8778316830315d41cc839d050a0ce40758ab708b60c5a0b3c04f098e060436a95f3042a09cc0b34181809e0e640cc816704425f3c11e82fa82cf0edc02783a10732059c02481a52d31059e1db804f035e4c8c1bb84c706aa0a1437484bd039206040b384c30bd60bf2261c545010a1d9a1dbc3b7024612f61a380eb29190ede02784c70a6e0e6402481c90bd60e94277969a855f013c157423d8be20a1419c86ed0baa0c24135831706520b74343823d2f1e0edc25dc0f311d505aec01816a8967579c33483a4895f4c3c244804f00721d94902936d098a618ca7544ab809e001c4fc4497871247d40d743e1809e125c371981a86f70e941f0837a8617053c18b41d986161652065c30b0195008e01181d881bf008c06f418580460612254c30b14510b1e01182c68547008c15144a580461f8a093c023024d1286185892e893f0c2c25d407f804601fa11bc30b046d0bf6011830b05f90b7e01182de815f0c2c0574245861609120dfc023037d07a618581e8822b008c08a449d861623f224dc023139912661858a8881b70c2c06d449586161a42249c30b0c81005e01180168813008c2044431861610c2246c0230a310ab618582ac89170c2c7b344878616133216ac02305a90d66011835882f7008c0bd447f8046351a20dc30b0835102e185840a868b0c2c1a241c18046070223bc023097911d60118870824b0c2c09241078616041a099c30b02650e461858390846b0c2c11a41838046060a238c30b0fb1051e185814688df0c2c7cb415b8616056a236c02314b1117618589b685530c2c154444f86161a02225c30b0929110e18584dc8687008c1a14441804616a221fc30b18ed10ee0118dce8873008c46d4437804628d2219c30b13c110b618588f288570c2c2f244278616226a14fc023053d09ee185827a8653008c194404586160112211c30b12c9105e185895a882b0c2c4ab44118616254a201c30b12910fa6185893087cb0c2c48f4015861600521f0c30b1235020e011808287bf008c53343dd8046220a1e5c02314850f260118a48878b008c52d43c1804629821dbc02315090e9e0118a82874b0c2c25243a3804629b21c9c02314610e1e0118a648707008c53a437f804629a21bbc02314dd0dae0118aaa86b7008c545435580462aa21a8c02315250d1e0118a4c8673008c54d4335804629ca197c02315010cb60118a78863f008c51b431b804628ca18bc02314750c560118aae861f008c538430180462a3217dc02315210a360118a94850b008c556425b80462a5a11ec0231549080e0118a8e8063080c0188470838b3f9c0d98f0082cb48141c340779e2a11d47d8401384da01dc011825b02f209cc009837502c901de454802301c2099c146825b02f20a14b8294b102fa09cc0e280eb2706004c03b804f02ca2684116800d09125f7431781fb047a5e3c04b826f88c214ca0e2c1c504b709cc73e8164838b03ac454802304e605e40be970500ca283c02783510b063eba0b2c8a9035a03ac0b2968f060105960e280eb0c8a5a3c02680e72706096c01180e1063605e4133877102ca4b5495e425b81d643320e5d787283a072205ac0b511b102fe1cf804f017e490c00396fa817f17d419c83c900ee) (ReplayFast.packedGroup 6 0xd6c0a0935081a303442f886fb100209140f640d181a217c449d896f092a25ca068c1170be21bec31a8fc50356198407e84c50b9e034403e40fd8be203f400086ad1f8a1bec08b8635035619841e896c505460e7c024837527ce32f4116814d24de075a08bc5f10df6046407e8f6d022e3f3a08cc5f102fd045e25f82ac803f007c1014075834201d208ac2e9096504460be820a820f4c3c170410385ae0b0a040d78f010103f6027880e81f700047b240d189820342077c00b19c1036602785b6815b013c14a409b809e21b204cc04f2df501de8c8851080eb1ad41a2406f8b265f72031c04f118901667bb80fb1f0d01560528f92809321a4204402386522234185848c803f0f3c1804017a30203e2004d1dd023645d2000c001002e0e640278b292e0e00240928779073a3d0c4cc8537035e4c8c6b5801f09e6013c2a2805f00fe02347de888d0b0207e4651953e801300240118001009e005cb8381af0092131c212932300aa004cc1394cf00fa595c06c40558002005c004804f0092131caf986d5078e109401182a70cfe5074bfc8afe809301240118001002e0e341ce80090c8a24ec1cc85c9087a0154027882b2d0a099c1c080ca80ab0744a46806e8093000400b804f001219140119707304500260118001002e013cb838009077e589a004c0230002005c02780490012007c38380cb009e3b2c0d18d3900a90026075804f00460124065941d081a000400b9707081e00ec59481d10012099c12540498046000400b804f035e01241519323014a166c69c848f0c3248ac02c8463073a03f405680630e0d01be58e8ab680c7055c5c840598002068a024c00100463c940d6809d009203741d881be8093000400b804f00463c940d683a1071a0e740d48399035e151407581dd156e2cb458e82df030e4d748398f3100ea0752011c3990499005e02781af0046005cb1681190391005e00b80cb00920e742b78001009e06bc02c8063005e01bc08886b708ed01be00b80630026013c0d78059137a15742b7868f0d360d5c219838d0742086c250406387fe016602781af002e032c024855d0ade50742778e3708960e9402c81ab0d6a018c113846304ea004c1504063802e032c031826703a1018e2ae856f283a112c01d80eb01be098a02cc0cb007650744968166809315bc000804f0d42026c19f85c7035e166c16a8d1f0701008e00b86fb0046032c2b7855d081605bc2374023802e00040278391048a13cc2a2839d015e12540a38579059606bc2cd8049004611d4069951707b5008e02480170002013c1c88245092a06bc2cd839d015e051c165857909e6151402c827d009e15142d38023104e0ca49c3872d05f60db461d40598092005c000804f0722091424a81af0b360e74057814705961574279854500b2336c5988c5d06aa049c03a808b28aa0bac6544059809e06bc000854500b24d7415b968d187a335c1a8844d00c5016602781f500b201bc02f845725da2804838406f987a30bcc25830e80b32c5c235984b160d012600b8001009e0e441ce80af05e2051a00bc001009e06bc2b7839d002e1bec0ad80491f4e02bc12c901b01d613ecbe786610cbe013c0d78825137a04c41e884f30002013c2a283992d6214cc02c81a91b86169c0f981de80b3135c80f40498bd21a2408382d4802f013c2ae856f035e146c00b81ad091e0e64126941d09de364200bc04f0a3600040d781a9013a0e641d0838d075a0e7402781dd049a43046fe90e1222643ec7c483bd00b2121c88d88490f461eb41b985290a56016a000c5753012005c03780ef009252a4000804f0a3606b40d481dd21a2005c03780ef2952013c04c81150002146c0d680770cb22404297838501fe09ba04cc01700de03bca548001009e146c0d6809d035202642a285d5098e17dcc048dc30e0e077425385792a2e34842d1404981de01bc00b94a905de0ba417a82cb01de02640378001009e146c0d6809d1b8601241ca8d27300a1d2404940ef8132013c0c9806f0002005c02785730301026604c804f0ac215cc254825d084613a427781c9035d02668fd91c501dd01be10b817900de02644c2883323f603be30b8422813301bc02784cb02f2085c4f481af264620cc02282fc80df0e64000839d009e132c009850d02f2088c1108b2d2dba2adc67e93830206024a02ac0cb026a5362024c001009e146c0ac400180de000402a801701d615cc0248399073a15d41048ab680df013c00081af203601ba02ac04f000206bc02a8e3d00df20940e4405584e60884000804f0732005c075806f19fa06b410b987d035e15d449d805501320d3c2118ea512010266406882c80df013c00081af042e4c8c1cc8f2500a9012602780ef2919000600b8179024605e4c3e804f0ae615840d781a50c3a005c0fe84f30a12080420b85b9073a0e841cc80010092132407583e3285a09d41658abf200601bc3518b5a80df013c2a2845b08aa008a024d259009218fa02ac0131de50126a5085e3105e3f5a00bc06f03fa15d402a80130092005c98781a5040201342c3839d071a3d0c22e8283173901261cc806f0c8a0154009804f0ae61584201804901965a6c0e5826309de51042e289b280ab013c03780b12dde01bc00b82010b0e13cc02780b10aea15141ce81171e8601fc02f8283217e5a4402a406f8132)))) (q (q (ReplayFast.packedGroup 6 0x1b424484e500c62894074803680db00cc007804f23aa22ec024800d005a523410e939280c7013c019805d1f8607f4006848900c6002c0ca81f680c701740278033001a076c78380491eba0f0c94e8abf24ee0d741078f7e80bb01b4019804f00c608c403e82e700ba002c13288d080bb01f41e197570092523404c8063009e00ccb34802d00ba24440cf8ef309220e5ca908d7b28662c7203ec063001a01b4019804f04620ba4115802d091201f49b681e3002901f6005819503f501b6027803300c608ac0e9823105960ba4b34987f0092003401689e300da024c6908095291a48140628659012e03c496d406d805a1d4c02488a1009200b43a9800d03b65ac2031c049001a00b4031875329121df481396b103b65232031d489005a012406e800d0066013c2cf8063204e3f4c861948d0852136c4ed81db20ca1494b5890b9283a1034147929680c700b4024800d01ba003c031806d095601f4a38809e80db18e420f80a30c3256d42368d9d02be011c0a690ce80c70124019804f0b3e3bfc762842909b6276c77085251dea01b44c780152a9a512a024c02d007e179c055804900c603ac00a802f0945012604080490db20034173802d0912179c019804f1e525482024c08105ce00b401f8049001a122436c94890156179c019804f08fa1df4041c99d2a4102060758081005a1b72040d1fb291202ac0068033005a013c85e84a3012634843be9669046208ac17481d30129003e0068033005a013c00784890832047427284e1018a09cc04085e7015652248fd95210efa42f2040c00d001e106427293bf0071003e139826b01020e5c223808305ce00340168c470112029ca44800d005a0f0c1738033009e02b411582e903a6003c01f8049272a2e7a007c02d001a00e4bab9395173e003a056c2cb006600b40278fad06e202ac7ae83612725029e019802d009e2104118814c812b2dc43c788f8810300cc02793bf0756020c1e182e7001a00b46238e8f04e209ac42082312f9a020404482b91f590226a4681ad272a4aba041c3e9140901f6027832280c700b4006809d08a62d3437885df07862d12006c701001a0364216800d8b62018c9878033001a01f401c40638066003443c930f005a141431a841b084e142c2aa84150106269409d80b500664c942308062810714142858555082a18d420d87010066013c29e947680fb00cc0068701005a037406280cd00660f8203cc089016d00ce01980eb073600b401980c102d202fc1f3802d00660e6c1cf85e70106004c7a181fd1cb100ce060803280bb00b468d4033805a00cc36280dc8067017405f802d00f20994019839b0072236490286d10c32184c1cf838f2b3a107c141910a806701e4138826503fa1cdc02e9489017e01c4016804f0b3e0b9ca468183272a02741cd839f078600cc1048d3d300901e60fe873700ba02fc016804f0452018403c838500fa0e7c1cd80af0a665234127407d805a12ba03cc737009e08a4c0181fd291202fc016859f03f6147c03c89011faa434c4618eee80f31cdc01684af2919017605f883b264a01842c8899d1d0a013c39b8615002a11fc65880ef007609d42ce85b5017e00b4a46839f041235ea019c02d009e167c104809d0d3e455c8aa82e51fd900b601980cb00fa0e6c05f809900ba00b40178079073e0e3c22e828326f9017603e817900b901f603e809500660f0c77997570195026e86c83611de902560d8807d812a02b4372809b0066164415781ef0786032c03e803f01ca0124472867d0872177c19e4095812a097cc1d80a7012b00cc04a803305ce041c07580c7291200fc01980ab094a4efcb4740c7809a013c00980df045502be1c78256814f00cc779807da96200b203ac1a5261e119a024c31d1dd9001e0b185bf0e79000e2f8800300aa1912001c075000e17c402a80d105ea08fcbc0826d142a02bc1cf807d2aa2012424f800280fb609c0f880dc80eb4c3c02a97c080bf0bd406840558002034416585f10df60bc417582f500be0154053807d03ca04cc03a8447018d01f605380d105e2008c17a82eb00020b2c2f886fb01ee034c0d78fad0ed2140408b811907fa01f407e411981a217c431a81310cea14ca08bc0d105ea52c41c481170526092208bc3fd0a5903de053841b1409031e306876917aa5a346018bd9179a0fe460440a781a20bc401182f505d6000416585f10df61b4c6e580a7029a03dc2c880c707fa247207bc0d3023206bc9918116814f034417a85790db2009c1788023059604fc19380d309e65a8c9a18be880ab017c06882f505d6000402a83af014e09b407b8fc302334764151961081ef034417a86c4814f0344136805f00aa17c412286fb0356182c2aa800102660e5cb57842b212207941d78119014e381c07b4119827a2cea07bc05f00aa17c41228555000204cc1cb81e5075e029c7b582ff1a55029e06882f505d6032ca6b8f93035d01f60d782a30ea63e4a02ac0d105ea0bac17880010be21bec11f807d023206bc3b4805502ca029c31a81311eda07d407b86751c7a1b147e140f7a61e14ca053c6fb000217c43b480d105960afc0d68447035203dc1639191014d017e02f8119818e0c4a02fc0d105e20bd400082cb0be21bec3b4805e822f140407ec14b07b503de1a38ba316ee03dc5af405f80be01fc785968d161e) (q (ReplayFast.packedGroup 6 0x14745c2403f807e0f2430e810d00725efc5ac80ef01e22e1409f8b81089203ac8de413f827e3cda01fc3c9007e1e0401c80c72f7e2d64077800d01e22e14134813f88922e0209ec60701f104a6aeb8128821b1874086413bb07e00ca09bc459201d04d622388528267194c09997e330aa1e3c91b85fd0bf61d82099c7870dea5f8c32991d130aa0ac416b878f0a924a142de82c080f3074c01a4041808201e2098c4f50afa5502092c601053613fc31641238596034208cc2f301a1002e0058014806b00d4116410d8a06045a052c0d300630294000803103fa210430a9074814b00c40fe80a50d8a00040e040a58002049407480e3006207f40528fc3023200e4244810d29510466018812501d622ec052800f290e048c55d8116821b289409886588063004c13682730062018c39b8001001e04341088cfc80631cdc00080a5001e07f473e930f0a8e09b40188118821b52c4086403180620d747bf821121910296099812503fa107401994b104da038c0748cbd0ee2011400a8659059204d4a0e80a5046635bc2aa80ca826b004c77980d9093104ce7e18841024a07f407180e901d602c4430864f004a1554033412580020494a3a404ba61e012a098c241060504961368124824f018cb7741259eb20004007411980023fc2086c013165902ee0128abe806300c4777405b8862079a005c00b009a043200cc05b00321b14885405b9fc200cc1d68001001e3e1c6ef87430f5a02ea00cc00100663f8400784b51df600640fe81730e861eb41d68119071e43e429294df119a41c4337821900b504667f084b51df600640b987430f5a0eb47c380bbaa3a046487c405ba17e3f8400784b51df600640fe81730e8e205c6fa82290462433c030911701765dc42a884830a42148c02d86a282330e2c1dc83892005045e0ee8100801b003424b4113801a1532058c00d016101ee006807a820f0034151407f801a01fa080c00d035103f6006837481a7003406940f7801a04da078c00d06b103be006817a81cb003419040df801a5b1206cc00d09a5030e00680c2819b00341f140c7801a3c9a062c00d026103060068f6c817f003443440b5801a20f2057c00d19a102b60068c3c8157003465d40a7801a0d42051c00d162d027e0068cda8133003464b4097801a335a04ac00d18c5024e0068314811300341874081801a30ba03ec00d18b901d60068af080db00346124069801a338a032c00d18c9018e1cd804b872e012c0b6806300ca5a3c3228075013a01341cc8493117d01960758063809605b4031839b07320092031c64500bb5a3c02cd48d0201012ea588fdf009652c402c8fdd044a03acb8c4059801a012ca5883971fc23f9c1f781230162044a027cf010cee3bea025d4b11fc5012600683bd035d00e6006851a806f003403240358e6e08a2019c00d035d00c61088eb8804b00cc0188033001e00d4012803705563c0411d800d006e43940b68ddf0c7e1d345ad83e309920e2c11c90fe806f4c3c3c48389072e43fc0259116804b4efc007816d023a52346ef874d006600947788efd06563bcc46a8ef707da3bec1c5823901350096007816d023a52346ef874d0066009426783611de6235488283ed22260e2c11c90fa804b003c6ef8747102e1d0c3d684b5004a4364292804b0426154c33890de804b047487090b50e9e0d7c86b97f7206209ac012806904f2429a01acf8d023a00da019c16d001e083c019803523aa00de9df8b2c806b0034019800f041e05b40db8841085217540c481230352152c15e8265138d00ce0b6811d261e00b48ea4031801e10a4016930f07120e5c018867729aa3e0487d84b9217100c6258842902ee1d1c40b87430f5a05b477d899b222643e47c384690e4222e429282132a3a16bc0a480f502121ccc3e48772805b05b400784b1005a3bc400c803321be19dc01a90d900625354834820d1e0e11fc8634035801e00b401990df0cee3bc400c8dd702da0e3c7be8f07245a4d843a384830a46148440b8885118e016c85a4033805a003c1cf8f7d0ffe0e2c86c402d805a0e7c016800f00660fc401b87ff00720e2c01a90f480730e2c77a403586c20d743ff90e7006a43ea01bcf831d720d7459680351efd00ce007816d0622519c7ae81b3290900b60b68349001e12c40168033066e519c1d587a703fa083c1da884110224a5c15a8058806700342ea83f309922adc1f19002805b175401683f30992003477d816d06ba43b4a538407156e07c4098402da8ce07f4362400f801e3bfc075910e801f003c871839b1f16003c87193bf223a00fc0168fe5221e4c3c88c881f06be43c41cb8389044a445487e9107006642bc1328123108208c4130403387de216406484810e8500b600794b121c5003e006803f0662006c1b09277221e446408e83e3223a441c25b83f10b760cdc3d38811001e3f94a7e8546801f006c08e911d096e0cdc3d5874d02ea430a006c00f2962003c009800d005a00e498c800f00260d4c01c400f806e003c8fd800f009200dc01c800d05ce185c0de400f809200dc0eb8039001e00b4027805d00da0e5c0198261059652247d6403380ba02640078049006e00e41cb95f9001a00b40eb8033009e61fc118822b05d20b2c0e98b9f2b0a55a416d405d809221e401bc049001a00cc016804f00ba07f44208fc301ba) (ReplayFast.packedGroup 6 0x4384856910521f6006c0b180c92e66010c1024007803e009400983971de600cc1df81b5075a0e2c39b8b2d04ce00040078031095a026c01583250a4a54742cb83610e2e13dc77b80071dd500ae01983ad000212b40128737001e00c486c8f7d23f209b413982f7218d009600080eb003e0e7c1cb802500cd007e987811d007e03ac0008033073e0e2c00783ad004a00f40158fd71fce0fc400f8fdc807b00fc1c5803301b2131407480e301d60114061814500aa118421a84110aaa012401e403f80024c3c01f801301b21cdc019813b07560eec1be8498807f4c3c075803f0082005c05d403fa61e047401f84c9003f033400f404181d60e3c987800f023a00c4020804f218a3c040e282cd21fd013e987811d001e03ac1c7802d008300c47f08fd71fce3f6c1f98349245d00fe00780312e3e013c98681b30c7e19dc5ce401f823a4c3c5ad802d157d005e000813a801b01ac001801f00fe02d4011808514064c4c3fb87c900d600fc00680691636022c66c8ccb002e334ca2087810ba20cec97a8ddd0ea650d465f40178ffa206c3fb87e502ba1404186400d810a118403f80b50046280c98987fd23da00fc035801f0082206c3fc87350ff61f840188017012e2c4c5f389bb137e330c9e58c39011e027c3c08ccd001a021caef850100e6550409b86bf1926615c0f0943500ae1b7405e409f812e0cec04cc04728d9023e0428097003e01fc05a8023007e24cc65b4017803e01fc05a8085140600fc018808f00464c4c05187fd23da005c043408f803e01fc05a8023010a280c98987f90e6a1fdc3f287c900d600fc01893672ce60da41e69441015e4f2c04f928117ca30dc0478cb50132403c6484099afce026204fc02300fe02d401f808514064c4c00f87f70fca59cc03583cd288202bc9b387fd103647b466083d9008e26c40209265101601cc10295de81330784222408f8bbe1dcc6db401f80fe02d4011808514064c4c3fb87e500d6096c101831f2ce60f341ad9441003d021e02380b2802f1404b51857b0afe11cc3fe881b061a1fec3db8047002e0d9c08d8087085e4fa490e94b6810b00fc042804700fe02d401f8031014e0f1412d850100460c7c220847b2d461fe42c0873506fe02e480783a6811702d4034825b188218ac07c4085811601fc05a809f0bbe054404c803f08f61ff48f680b7010a028c586946d0b36023a045c07f013e02640518ae50116005a04fc31f013301fc05a803f06520264053825b1d661ff440d8501050e295c19d80ef06fd026603f80b50bbe0ca401f847b0ffa47b405b808b013201a465f8c4106f247d419d8501050d0266194807f016a11ec3fe91ed016e022c04285df013e00fc280807f0062034cc3980ab015a4f4404c409f80fe116405a832908f61ff48f680b7011602142ef809f050e023e19d808e813f15e4a9d80ab0b3602b2047c68b006501fe0358b15007e027c28082fb008e0ca40018cdf0dd224cc65c9725187601fc063808f0b3602a477c81ff0c89031e17d800319be027c19480c7067647d4077836919aa4d9c3f487eb0fc247b440d80b723e6047c35f87812b4a333a063c2fb0006337c194809f06ca1ecc3dd87b70fba1cbc41080b723e6047c35f8405083a333a047cb1500d60bec0018cdf00fe116c01f8329013e1ba44998cb92e4a30ec2cd80470a02175404783c70c66192c063833b06ca1ed440992852c8a50d41478752818f023c08e806b0be617ac58a82fb0006337c03f845b007e0ca404f86e9126632e4b928c3b0b3602a4280804706f603c41a086dd1e6d023e03585eb0baa2c5417d800319be01fc01f809f06521ba4b928c3b018e03c4077800d025a4adc04740c7962a01ac17d800319be01fc01f809f06521ba4b928c3b126632e40188be9018e3254b2284ba818f0ba40f094350e26104a03cd55b1e3101ae03580c7007200fc02380779dfa03ac886406b818e00e414680a705f600c41e28001007e008c18f95990ff61fdc3fc87fd106e1f9439a88131036049452b832d06fe063c1d380f300ee0bd403c812f0baa5bdc22f844700d6080a03cd5990fee1e1c2fc86b9272a094403c82b280ef0e9c18f80a70dea0f7412d8441086e04ca035d1c500620f1400082f504a60e9c9ba836900d60bb48fd8197093a0e94b7b8397022100fe0a08b83020201dc30e80c7027e2e345c383c92f7e2d640188b432b6e1fec3db8039006600fc19d834d06960ee41b1806b066204441d288ab2869050608080770c3a031c09f8b8d170e0f24bdf8b5900622d0cadb87fb106e1f8400083fb11921754b7b82f501e2160c19d941d23f60ea209fcb87020201dc30e80c707925cac2ed8b8080ef02741e48003171a2e1c09f8b8300622d0c55c845902021bd459b87f90e6a05445c08515170a01dc8078b7280ef23c447a83c9020202e4174807716b104fe1e4810102822e1c04e9441079a0f24080815101f21fdc3fc87e50e6a00c40018b43171a2ae41049673170a2e041fa900f027e2dccbdf80b916b105063ed87fb01f22e1a09fc361079202740018b8d0202054409f8781083a510419d83cd17021154ad393d90ff613cc3ed8e4107ed04fe1e4809d00062e3408086f517062cdc99f80170ff61fdc5bf811b01161f843f28b59027e0ceca0e97eb075100fe01f8781013904fe8fa80ef06d2))) (q (ReplayFast.packedGroup 6 0x13c00b802d061200c45df80051046094c61183770532210c3cc88370c05001604683090062000c004803f177e005c0168aef003e006c1bb814f000203dc3ce8739000a316407a8451019e042a002c003001200fc0278aef00622efc00b802d05ea007c00d817900020104021845f02aa0014a01829907ca308a002cfe92262024425a8747102e001442f855280830c240018009007e0ddc0a780f70f3220dc0188bbf002e00b402782530c06308a00bc003001200fc5778031177e43bc16e879710260104046801708b6040c62c8043132a0ba46118299225d01060188003001200fc5df837715de43bc3ce8739029e111c80780430cde023423089950d3a308a004cc5f00120102016c04118c1000e02a800100be000c484805b005a015c57a402d80aa00b402dc00100be000c00f801b00ca016c1d1806781fe19ac0bc82e90fda079c3348231274a105c24f83d480b7000c0328055009e000402f8909003e006c95c82cb02f20c140338aed0cd603fc9d281e72832127c20b81cd29b21e0402d8aea80cf017c001801f00360c140bc804f00aa0004484975d18b619ac07f93a503ce506424f8417039a53643c08c5700b75e3499f837900b5000e02a8031021e009c001975d1785019602a8153009e11e43fc873500be000400f801b121205e418282e900ca023421087fb0fc201a4570812100ce2baa034c055011a10843fd87e12eba309c0908c5700cf5ec4a204065870638ac1c9405f80aa00c4001802880ab2bbc046801f003601940b08377009e017c877879d0e720b747078c4500622efc0a7845b002e403c62c804306f2015417480ff02565e34200811480cb0ddc027805f21de1e743c9873905ba383c6228031177e053c20e8c55011a4a0422d8c5906f2403c02182e92f19017e0018c6080b72b9cbae8c48809f0294027806500fa00f6000801f00360bd43c2803f0079015602d800a809f00c4337807505ba007c00d80a5000201f4014817905d208c4038958080530124021802918822bd41c182cf005a4ae2014c029009222340218055009e4f54572404f809e015e22a808c80ab01244468043003e006c1c981790e91013e16892b8805301245e1810f0052009a024cdc1008b00c418c804130122efa020c0490081010e0218c31007e30b2021cc2d000630cc02183df301230a4bae8ae2808700c45db4041804a319a01ec0d100132bcc04a8041011a115c01e801f00361bd400080cf001100fe022804f008600ac01f80a4809f0114024804f007e00ac17a8054807f5a3402b803e809f02b4052807500025bdc22388650102094c0368299000e42f2021c049003e006c0bc80450de200042ea808d009e01d40568f190ff620dc314806d04a6020402180712cd100fe165801f00360124022802b006200fc0138bb5059e2edcad095b5046a081a02bc2cb009e015602480010d5a0e7c00f801b000259ac024404f808217544a54049808a01040128c4100ca21acb468299184e2bd4165801f00360b641678bc3032230ca022d809063200940188bc280830cd40128383008a1bfcb2a8040808b0dfc1c980890dde000400f801b0062043cb35807100860f7c06d83870c020a6404684fd00f1010e16780f3248e023201fc1530002180414c94c7026a1352012c025007e0106018810e807f00941c98025301212141bf403d80622f02015c031177100960128af3005601d445888b5003e006c0a886eb09fa2cdcb4e972b0ffa17642eb881b0e823f2c2d38743004e19e40b8817905de3f52015c07515ca023417c81510dd6176cad3845507665a34117972b0fee188433985a103710096012802b090a02b2015c0250cde5d7461f84fd2b7a5caa014c0312eba2ee2012c031301200940ab845901a6246498881310fee1fe43c3881300525f1c5db402988b21bac32982d704ee1e3c39291d10d0615247814025812a4b8c5e0401f834a007cc04801b004a00c4023810e804b00c406980251782006c27f803900ed00966e0801f803e0ddc012801b001a007c577808d029e00a4630800318be0a7445194be8053011c0a790ef05ba116c3ce87390e5a02dc08d8108804b01f400fc00d0036007c43b8095000601942428074803f0004007800d0062006c046801f004a5ce4014810f066a061402f97e7090a4bc46194029ae720a5c22b81532eba4c443fd87fd0f6e1d648f680470a0202641b380872f7a0ccc2bd93610aa606ec0148814804b006c006808d003e2bccb9c80032d1a0a5c57a82d115c25f9c571401f853a21acbf4839280372d7c00f8025001a006c04e802b16c62acc01e92d909aa0b3c14c8b5704a62d5201ecab3005b115c046402b804a00342428ab2804b602400f401b80360034559808d090a115c5b1812325b1007e0188b3c80370f2c0a88031167a04645b18ab327aa050c5ab4017a1de1e7439c82dd08b626ba003c01b29621cdc0098007003e005c779401b81d6007ca4681d1004a006c9df8007003e2adc08b85f104110096012801f00c60aac000802c804b007c012806300cd009600f93bf00cd006e0758007003e444c018801b1fc6523401293bf21c226e477983ed11aa4412012c06322362bf4870401b803e52c477980070e6e005a003c02504ce1cdc0098001001e007c0188397165a3bcc01983bf07160eb40da80071dfa) (q (ReplayFast.packedGroup 5 0x13b40028009000e004400696ef2aa200e4060839f09c604142c38471001d003600880050202002400380dd02da08c4165801904e203ec002800d09e6002400380dd2aa200e450a86270046041c36680028033002400880072ddd003e002800902da0062002c001001e001c00f8005001205b400d801d038e00ec1c097570c2a16241d690f7126a3e1200dc00700360024aa8401f803e001c0b68009000a09d40e3801d09ca044c13f85e10db6122a00fc01b0012001c0b6801f038e001410c83812aa1007e004816d038e08ac00f824311c9007e00d800702da00240e3800513de5542002c005073609ac025800480374c3c00e4005803e006c0028265001205b4003883b01ba09ac01c806f142a3ca49c48e0c803f09ac132816d000a00240e3818d003e028400a401f82da099400380050012071c0c5818d1c1a52f42e592831db1006e003801a803b00240b681d080370024b77400584ca4e0c00d800704d6001401c800902da0172002c0010036001c1358645018209940688009203a05b406e8003001e05acc01803501aa07ec4c09863033a075c00290cd0336444200dc26b04ca05b40038009038e006ca6c9550803705b49c180070012074427981c70006618c00d80010046600c0528581219a5a8cb3d40198412006200dc28b07c900260048011a61e4efc031400b87d6035a004c0e101ce006c1a1801d01fa006c00080e101ce0d0c0758009009a002c24987710062003c1d584b50122014c3a388170021007601880e101ce006c1a180eb001205b400e8747102e000440e80e101ce0d0c075804d0016124c3b8836f0062003c1d580530023154c33780108037039c070816d003e006c00085e7006e014401c80c1018a00bcbf58021046200d4030827505763832010c0eb04e2285410f8082803f1c8c00dc0eb01ce03840b6800b07d61dc4000822a802302fc0088460802f19ec076807a8013002401781a500a100260d2800901fa06b2004c31d034a0b4c0d2930f02da1c64774802100021c649228031034e0e7c1c7803304aa1b2c36980e505c6003ca6a9032800b0034b468101059610ec01a81d30279000e0028003009200ac004801705d200a200bc0050006012401e802a8013001400480252f9e0024002800315ca3acc3fd87e1003e006c012802d00561cdc33780290002023400b806100ce0e1413a85d108c202c4003944107a5005e00f801b000600ac0468305183a1fb43898c392882005a014c031005100b60028009004a5f3c00f801b0002000ca29802a802f048461b4009800a000c004802b007a3102004d7cf0089001600180491875000e0018009007e) (ReplayFast.packedGroup 4 0x700024e0c136800c8003002c000800700720004001801a8003002c003800500120014003801304ce09cc404826d0002155c2c390cd058a0082005c031000e008c00f880904e609b4133801d0c8a5a3c00780110016005c00a8457254a006496c4023800e004c006401580225d7400a400380060a4a010c00302bd007e00182a6803b000c013401b8006037200cc0032579005e0018bfe802b000c60c401180062fb2007c0030781002e0018c1080134c3c00985472aa1000e0078003001600e400482730021002600782730006002c08b810d03ba024c0238039035a1b74004400f801e002c00980030072001c093400f8006002c01c8007003602742338058801705e40024003800609cc0024003800e000c322930f000a004c0be80df2aa10016003800c800705e400280190006142401081c7001e001c011872880070014001801c800b05e400581c7000a143c98780252eee007a005c04d0002039c070800b00290016065800103a2005c26880252eee0012012c65503d61d6a010c1c30041000e0948002804704e40014021820e000a002c005154d007e0028abe803b2394001401b800a0a9200cd731000500460028fe2801f0634001400d800a3f7a004cec5000b0004004816d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36966 : (runProg 6 (evenMask 217) (s36966,get4 s36966 0) p36966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6385 := (m.poolC false [23, 45] [30] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h36 h44 h74 h76 h88 h90 h92 h100 h102 h104 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u90 (R u76 (R u74 Z488 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z497 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z499 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z501 74) 76) 90)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36966 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R Z7260 u44 44),(R u1 Z4 1)⟩,⟨Z1082,(R Z4678 u112 112),Z1082,Z1082⟩,⟨(R Z2211 u44 44),(R Z5402 u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3025 63),(R (R Z6392 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 Z289 102),Z4006,(R (R Z7429 u44 44) u92 92),(R u102 Z289 102)⟩,⟨Z1356,Z4837,Z1356,Z1356⟩,⟨(R u49 Z2515 49),(R Z5637 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3199,(R Z6612 u44 44),Z3199,Z3199⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),Z4230,(R (R (R Z7552 u24 24) u44 44) u88 88),(R (R Z669 u73 73) u78 78)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5127 u78 78),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u36 Z2666 36),(R (R Z5847 u106 106) u112 112),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨(R u127 Z3295 127),(R (R Z6805 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z917,Z4450,(R Z7760 u44 44),Z917⟩,⟨(R u102 Z1906 102),(R Z5261 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2815 63),Z6087,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3581,(R (R Z6951 u24 24) u88 88),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3828,Z7294,(R u1 Z45 1)⟩,⟨Z1120,(R Z4720 u112 112),Z1120,Z1120⟩,⟨Z2295,(R Z5436 u106 106),Z2295,Z2295⟩,⟨Z3080,(R Z6455 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z340 79),Z4046,Z7486,(R u79 Z340 79)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z4888 u106 106),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u113 Z2538 113),(R Z5690 u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3221,(R Z6683 u44 44),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z737 15),Z4266,(R Z7583 u44 44),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5173 u78 78) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2701 49),(R Z5934 u44 44),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3375,Z6847,Z3375,Z3375⟩⟩,⟨⟨Z967,(R Z4500 u112 112),Z7794,Z967⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5300,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2860,Z6211,Z2860,Z2860⟩,⟨Z3620,Z6997,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z147,Z3868,(R Z7333 u92 92),Z147⟩,⟨Z1167,Z4768,Z1167,Z1167⟩,⟨Z2344,Z5463,Z2344,Z2344⟩,⟨(R Z3119 u92 92),Z6512,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4146 u78 78),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u104 Z392 104)⟩,⟨Z1494,(R (R Z5069 u78 78) u112 112),Z1494,Z1494⟩,⟨(R u113 Z2569 113),(R Z5732 u106 106),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3242 63),Z6728,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4306,(R (R Z7655 u44 44) u92 92),(R u79 Z754 79)⟩,⟨(R u36 Z1772 36),Z5196,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2745 113),Z5992,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3467,(R (R Z6903 u24 24) u88 88),Z3467,Z3467⟩⟩,⟨⟨Z1000,Z4536,(R Z7846 u44 44),Z1000⟩,⟨Z2029,Z5325,Z2029,Z2029⟩,⟨(R u113 Z2940 113),(R (R Z6296 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3665,(R Z7190 u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3930,Z7395,(R u65 Z226 65)⟩,⟨(R Z1287 u73 73),Z4797,(R Z1287 u73 73),(R Z1287 u73 73)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R Z5505 u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨(R u127 Z3154 127),Z6559,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R Z4188 u78 78),(R (R Z7528 u24 24) u88 88),(R u76 (R u74 Z593 74) 76)⟩,⟨(R Z1522 u26 26),(R Z5089 u78 78),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2622 113),Z5750,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3261 127),(R (R Z6779 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4352,(R Z7700 u44 44),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1834 36),Z5220,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u102 Z2789 102),Z6042,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3525,Z6929,Z3525,Z3525⟩⟩,⟨⟨Z1051,Z4644,Z1051,Z1051⟩,⟨Z2121,Z5365,Z2121,Z2121⟩,⟨(R Z2987 u26 26),(R (R Z6367 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3719,(R (R Z7211 u24 24) u88 88),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3769,(R Z7278 u44 44),(R u1 Z18 1)⟩,⟨Z1086,Z4692,Z1086,Z1086⟩,⟨Z2218,(R Z5408 u112 112),Z2218,Z2218⟩,⟨(R u127 Z3045 127),(R (R Z6398 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4020,Z7442,(R u15 Z305 15)⟩,⟨Z1381,Z4851,Z1381,Z1381⟩,⟨(R u113 Z2526 113),(R Z5649 u112 112),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3208,Z6623,Z3208,Z3208⟩⟩,⟨⟨(R Z694 u10 10),(R Z4240 u112 112),(R (R Z7556 u24 24) u88 88),(R Z694 u10 10)⟩,⟨Z1606,(R Z5136 u78 78),Z1606,Z1606⟩,⟨Z2682,(R Z5851 u106 106),Z2682,Z2682⟩,⟨Z3317,(R Z6825 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z943,Z4460,Z7765,Z943⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5265,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2826 63),Z6098,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3591,(R (R Z6956 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3832,Z7305,(R u1 Z104 1)⟩,⟨(R Z1124 u88 88),Z4730,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2316,Z5443,Z2316,Z2316⟩,⟨(R Z3094 u44 44),(R (R Z6475 u44 44) u92 92),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4125 u78 78),(R (R (R Z7496 u24 24) u44 44) u88 88),(R u79 Z346 79)⟩,⟨Z1464,(R Z4898 u112 112),Z1464,Z1464⟩,⟨(R u49 Z2542 49),(R Z5702 u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3226,Z6691,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z742 79),Z4282,(R Z7633 u92 92),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5177 u78 78) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2712 49),Z5963,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3393,Z6855,Z3393,Z3393⟩⟩,⟨⟨Z973,Z4510,(R Z7811 u44 44),Z973⟩,⟨(R u102 Z1970 102),(R Z5307 u112 112),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6223,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3639,Z7007,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3876,Z7349,(R Z162 u12 12)⟩,⟨(R Z1177 u88 88),Z4773,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2349,Z5487,Z2349,Z2349⟩,⟨(R Z3123 u92 92),Z6528,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4162 u78 78) u106 106),(R (R Z7513 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1499,(R Z5073 u78 78),Z1499,Z1499⟩,⟨(R u113 Z2573 113),(R Z5736 u106 106),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3249 127),Z6756,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4318,(R Z7659 u92 92),(R u15 Z760 15)⟩,⟨Z1791,Z5202,Z1791,Z1791⟩,⟨Z2764,Z6007,Z2764,Z2764⟩,⟨Z3493,Z6908,Z3493,Z3493⟩⟩,⟨⟨(R (R Z1018 u88 88) u92 92),Z4544,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5344,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2952 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3680,(R Z7197 u44 44),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3978 u78 78),(R (R Z7401 u24 24) u88 88),(R u65 Z237 65)⟩,⟨(R u90 Z1323 90),Z4802,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5587,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3165 127),Z6571,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 (R u74 Z604 74) 76),Z4192,(R (R Z7533 u24 24) u88 88),(R u76 (R u74 Z604 74) 76)⟩,⟨(R u90 Z1531 90),(R (R Z5095 u78 78) u106 106),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2633 113),(R (R Z5819 u106 106) u112 112),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3266 63),Z6790,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4360,(R Z7724 u44 44),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R Z5240 u106 106),Z1871,Z1871⟩,⟨(R u102 Z2793 102),(R (R Z6048 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3538,Z6935,Z3538,Z3538⟩⟩,⟨⟨Z1058,(R Z4656 u106 106),Z1058,Z1058⟩,⟨(R (R Z2134 u73 73) u106 106),(R Z5369 u112 112),(R (R Z2134 u73 73) u106 106),(R (R Z2134 u73 73) u106 106)⟩,⟨Z2992,(R (R Z6372 u24 24) u88 88),Z2992,Z2992⟩,⟨Z3737,(R Z7227 u92 92),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3778,(R Z7284 u44 44),(R u65 Z29 65)⟩,⟨Z1096,Z4701,Z1096,Z1096⟩,⟨Z2230,(R Z5413 u112 112),Z2230,Z2230⟩,⟨(R u127 Z3056 127),Z6411,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4028,Z7450,(R u15 Z315 15)⟩,⟨(R Z1390 u92 92),(R Z4855 u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2530 113),Z5657,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3213,(R Z6656 u44 44),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z726 15),Z4248,(R (R (R Z7560 u24 24) u44 44) u88 88),(R u15 Z726 15)⟩,⟨Z1629,(R Z5142 u78 78),Z1629,Z1629⟩,⟨Z2691,(R Z5863 u112 112),Z2691,Z2691⟩,⟨Z3323,Z6829,Z3323,Z3323⟩⟩,⟨⟨Z951,Z4470,(R Z7782 u44 44),Z951⟩,⟨(R u102 Z1957 102),(R Z5288 u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2841 127),(R Z6186 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3604,(R Z6979 u92 92),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3849,(R (R Z7310 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R Z1128 u88 88),(R Z4753 u78 78),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2327,Z5452,Z2327,Z2327⟩,⟨Z3099,(R Z6483 u92 92),Z3099,Z3099⟩⟩,⟨⟨(R Z375 u40 40),(R Z4129 u78 78),(R (R Z7500 u24 24) u88 88),(R Z375 u40 40)⟩,⟨Z1471,(R Z5057 u78 78),Z1471,Z1471⟩,⟨(R u49 Z2546 49),Z5707,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3232 63),Z6703,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4290,(R Z7641 u92 92),(R u79 Z746 79)⟩,⟨Z1712,(R (R Z5187 u78 78) u112 112),Z1712,Z1712⟩,⟨(R u113 Z2727 113),Z5978,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3445,(R Z6875 u44 44),Z3445,Z3445⟩⟩,⟨⟨Z980,(R Z4525 u106 106),(R Z7833 u44 44),Z980⟩,⟨Z1990,Z5311,Z1990,Z1990⟩,⟨(R u104 Z2891 104),Z6235,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3645,(R Z7030 u44 44),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3881,Z7360,(R (R Z190 u66 66) u100 100)⟩,⟨Z1235,Z4782,Z1235,Z1235⟩,⟨Z2355,(R Z5492 u106 106),Z2355,Z2355⟩,⟨(R u63 Z3127 63),Z6540,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4172 u78 78),(R (R Z7519 u24 24) u88 88),(R u15 Z530 15)⟩,⟨Z1504,(R Z5080 u78 78),Z1504,Z1504⟩,⟨Z2593,Z5740,Z2593,Z2593⟩,⟨(R u127 Z3253 127),Z6762,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4326,(R (R Z7680 u44 44) u92 92),(R u15 Z767 15)⟩,⟨(R Z1812 u100 100),Z5206,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2777 u38 38),Z6015,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3500,Z6913,Z3500,Z3500⟩⟩,⟨⟨(R (R Z1022 u88 88) u92 92),Z4552,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2086,Z5350,Z2086,Z2086⟩,⟨(R u113 Z2958 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3697,(R (R Z7202 u24 24) u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z247,Z3986,(R (R Z7407 u24 24) u88 88),Z247⟩,⟨(R u90 (R u74 Z1333 74) 90),Z4810,(R u90 (R u74 Z1333 74) 90),(R u90 (R u74 Z1333 74) 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5601 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3183,(R Z6583 u44 44),Z3183,Z3183⟩⟩,⟨⟨Z618,Z4209,(R (R Z7537 u24 24) u88 88),Z618⟩,⟨(R u90 Z1539 90),(R Z5099 u78 78),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2645,(R Z5833 u112 112),Z2645,Z2645⟩,⟨(R u63 Z3270 63),(R (R Z6796 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z886 u26 26),Z4368,Z7728,(R Z886 u26 26)⟩,⟨(R Z1893 u38 38),Z5246,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2797,Z6063,Z2797,Z2797⟩,⟨Z3553,Z6942,Z3553,Z3553⟩⟩,⟨⟨Z1069,(R Z4661 u106 106),Z1069,Z1069⟩,⟨Z2144,(R Z5393 u112 112),Z2144,Z2144⟩,⟨(R u90 Z3004 90),(R (R (R Z6383 u24 24) u44 44) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩,⟨Z3745,(R Z7243 u44 44),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3817,Z7289,(R u1 Z38 1)⟩,⟨Z1110,(R Z4710 u112 112),Z1110,Z1110⟩,⟨Z2240,Z5417,Z2240,Z2240⟩,⟨(R u127 Z3063 127),Z6420,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4036 u112 112),Z7458,(R u79 Z328 79)⟩,⟨Z1401,(R Z4884 u106 106),Z1401,Z1401⟩,⟨(R u113 Z2534 113),Z5661,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3217,Z6672,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z731 15),Z4255,(R (R Z7564 u24 24) u88 88),(R u15 Z731 15)⟩,⟨(R Z1655 u92 92),(R Z5146 u78 78),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2697 u100 100),(R Z5869 u112 112),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3327,Z6839,Z3327,Z3327⟩⟩,⟨⟨Z962,(R Z4488 u106 106),(R Z7790 u44 44),Z962⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5295 u106 106),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2850 127),Z6196,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3616,Z6990,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R (R Z7316 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R Z1150 u24 24),(R (R Z4761 u78 78) u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2340,Z5459,Z2340,Z2340⟩,⟨Z3109,Z6498,Z3109,Z3109⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4138 u78 78),(R (R (R Z7504 u24 24) u88 88) u92 92),(R (R Z379 u24 24) u40 40)⟩,⟨Z1482,(R Z5062 u78 78),Z1482,Z1482⟩,⟨(R u49 Z2550 49),(R Z5728 u112 112),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3237 63),(R (R Z6717 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4298 u112 112),(R Z7648 u92 92),(R u79 Z750 79)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u106 106),(R Z5191 u78 78),(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R (R Z1762 u66 66) u100 100) u106 106)⟩,⟨(R u113 Z2738 113),Z5986,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3456,Z6879,Z3456,Z3456⟩⟩,⟨⟨Z990,Z4532,Z7839,Z990⟩,⟨(R u104 Z2004 104),Z5316,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2912,(R Z6275 u44 44),Z2912,Z2912⟩,⟨Z3656,(R (R Z7174 u24 24) u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3886,(R Z7389 u44 44),(R u1 Z201 1)⟩,⟨(R Z1260 u26 26),Z4787,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2364,(R Z5499 u112 112),Z2364,Z2364⟩,⟨(R u63 Z3140 63),(R Z6552 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4178 u78 78),(R (R Z7523 u24 24) u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1514,(R (R Z5084 u78 78) u112 112),Z1514,Z1514⟩,⟨(R u49 Z2597 49),Z5746,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3257 127),Z6768,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4342 u106 106),Z7688,(R u79 Z792 79)⟩,⟨Z1817,Z5211,Z1817,Z1817⟩,⟨(R u102 Z2782 102),Z6028,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3510,Z6917,Z3510,Z3510⟩⟩,⟨⟨Z1037,(R Z4634 u112 112),Z1037,Z1037⟩,⟨Z2096,(R Z5359 u112 112),Z2096,Z2096⟩,⟨Z2976,(R (R Z6362 u24 24) u88 88),Z2976,Z2976⟩,⟨Z3708,(R (R Z7206 u24 24) u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3998,(R Z7411 u92 92),(R Z270 u38 38)⟩,⟨Z1343,Z4827,Z1343,Z1343⟩,⟨(R Z2478 u40 40),Z5630,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3195,Z6600,Z3195,Z3195⟩⟩,⟨⟨Z643,Z4222,(R (R Z7542 u24 24) u88 88),Z643⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5120 u78 78) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2658,(R (R Z5843 u106 106) u112 112),Z2658,Z2658⟩,⟨(R u63 Z3274 63),(R (R (R Z6801 u24 24) u44 44) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u90 Z901 90),Z4428,Z7744,(R u90 Z901 90)⟩,⟨(R u102 Z1899 102),Z5255,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2806,Z6071,Z2806,Z2806⟩,⟨Z3560,(R (R (R Z6947 u24 24) u88 88) u92 92),Z3560,Z3560⟩⟩,⟨⟨Z1074,(R Z4668 u106 106),Z1074,Z1074⟩,⟨(R (R Z2162 u10 10) u44 44),(R Z5398 u106 106),(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,⟨Z3018,(R (R Z6387 u24 24) u88 88),Z3018,Z3018⟩,⟨Z3759,(R Z7252 u44 44),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,Z7263,(R u1 Z5 1)⟩,⟨Z1083,(R Z4680 u112 112),Z1083,Z1083⟩,⟨(R Z2212 u44 44),(R Z5404 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3031 63),(R (R Z6394 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z294 u66 66) u78 78),Z4007,(R Z7432 u92 92),(R (R Z294 u66 66) u78 78)⟩,⟨Z1357,Z4838,Z1357,Z1357⟩,⟨(R u49 Z2518 49),Z5645,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3200,Z6615,Z3200,Z3200⟩⟩,⟨⟨Z691,Z4232,(R (R Z7553 u24 24) u88 88),Z691⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5131 u78 78) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2667 36),(R (R Z5848 u106 106) u112 112),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨(R u127 Z3297 127),(R Z6818 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z922,Z4452,(R Z7761 u44 44),Z922⟩,⟨Z1911,Z5262,Z1911,Z1911⟩,⟨(R u63 Z2820 63),Z6091,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3582,(R (R Z6953 u24 24) u88 88),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z88,Z3829,(R Z7295 u92 92),Z88⟩,⟨Z1121,Z4724,Z1121,Z1121⟩,⟨Z2300,(R Z5439 u112 112),Z2300,Z2300⟩,⟨Z3084,(R Z6456 u92 92),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z341 79),Z4048,(R (R (R Z7489 u24 24) u88 88) u92 92),(R u79 Z341 79)⟩,⟨Z1447,(R Z4890 u112 112),Z1447,Z1447⟩,⟨(R u113 Z2539 113),(R Z5692 u106 106),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3223,(R Z6684 u44 44),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z738 15),Z4268,(R Z7592 u44 44),(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5174 u78 78) u106 106) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2705 49),Z5954,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3378,Z6850,Z3378,Z3378⟩⟩,⟨⟨Z969,Z4502,Z7796,Z969⟩,⟨(R u102 Z1967 102),(R Z5303 u112 112),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2880 u40 40),(R Z6215 u44 44),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3632,Z6998,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3873,Z7343,(R u36 Z148 36)⟩,⟨Z1168,Z4769,Z1168,Z1168⟩,⟨Z2345,(R Z5481 u106 106),Z2345,Z2345⟩,⟨(R Z3120 u92 92),(R Z6514 u44 44),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4148 u78 78),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u104 Z397 104)⟩,⟨Z1495,(R Z5070 u78 78),Z1495,Z1495⟩,⟨(R u113 Z2570 113),(R Z5733 u106 106),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3244 63),Z6730,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4308,(R Z7656 u92 92),(R u79 Z755 79)⟩,⟨(R u36 Z1773 36),Z5197,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2750,Z5995,Z2750,Z2750⟩,⟨Z3488,(R Z6905 u92 92),Z3488,Z3488⟩⟩,⟨⟨Z1006,(R Z4538 u112 112),(R Z7847 u44 44),Z1006⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5326,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2943 113),Z6299,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3666,Z7191,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3942,(R (R Z7398 u24 24) u88 88),(R u65 Z227 65)⟩,⟨(R u90 Z1319 90),Z4798,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2401,Z5506,Z2401,Z2401⟩,⟨(R u127 Z3162 127),Z6563,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 (R u74 Z595 74) 76),Z4189,(R (R Z7529 u24 24) u88 88),(R u76 (R u74 Z595 74) 76)⟩,⟨(R u90 Z1527 90),(R Z5090 u78 78),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2623 113),Z5751,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3263 127),Z6783,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4354 u112 112),Z7702,(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),Z5221,(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨Z2790,Z6043,Z2790,Z2790⟩,⟨Z3527,(R (R Z6932 u24 24) u88 88),Z3527,Z3527⟩⟩,⟨⟨Z1052,Z4648,Z1052,Z1052⟩,⟨(R Z2130 u106 106),(R Z5366 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2989 u26 26),(R (R Z6368 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3721,(R (R Z7212 u24 24) u88 88),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3771,Z7279,(R u65 Z24 65)⟩,⟨Z1093,(R Z4694 u112 112),Z1093,Z1093⟩,⟨Z2219,Z5409,Z2219,Z2219⟩,⟨(R u127 Z3049 127),(R (R Z6399 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4022 u106 106),Z7444,(R u15 Z308 15)⟩,⟨Z1382,(R Z4852 u106 106),Z1382,Z1382⟩,⟨(R u113 Z2527 113),Z5652,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3209,Z6624,Z3209,Z3209⟩⟩,⟨⟨Z695,Z4245,(R (R (R Z7557 u24 24) u44 44) u88 88),Z695⟩,⟨Z1619,(R Z5137 u78 78),Z1619,Z1619⟩,⟨Z2684,(R Z5852 u106 106),Z2684,Z2684⟩,⟨Z3318,(R Z6826 u92 92),Z3318,Z3318⟩⟩,⟨⟨Z948,Z4464,Z7766,Z948⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5266,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2834 127),(R (R Z6178 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3594,(R (R Z6957 u24 24) u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,(R (R Z7307 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R Z1125 u88 88),Z4732,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2317,(R Z5447 u106 106),Z2317,Z2317⟩,⟨(R Z3095 u44 44),(R (R Z6476 u44 44) u92 92),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z349,(R Z4126 u78 78),(R (R Z7497 u24 24) u88 88),Z349⟩,⟨Z1465,(R Z4899 u112 112),Z1465,Z1465⟩,⟨(R u49 Z2543 49),(R Z5703 u112 112),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3227,Z6695,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z743 79),Z4284,(R Z7634 u92 92),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5179 u78 78) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2717 49),Z5964,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3395,Z6870,Z3395,Z3395⟩⟩,⟨⟨Z974,Z4512,Z7812,Z974⟩,⟨(R u102 Z1975 102),(R Z5308 u112 112),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6227,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3641,(R Z7022 u44 44),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3878,Z7350,(R u76 Z172 76)⟩,⟨(R Z1179 u88 88),(R Z4777 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2351,(R Z5488 u106 106),Z2351,Z2351⟩,⟨Z3124,Z6532,Z3124,Z3124⟩⟩,⟨⟨Z512,(R (R Z4164 u78 78) u106 106),(R (R Z7516 u24 24) u88 88),Z512⟩,⟨Z1500,(R Z5075 u78 78),Z1500,Z1500⟩,⟨(R u113 Z2574 113),(R Z5737 u106 106),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3250 127),(R Z6759 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4320,(R (R Z7673 u44 44) u92 92),(R u15 Z761 15)⟩,⟨Z1808,Z5203,Z1808,Z1808⟩,⟨Z2768,Z6008,Z2768,Z2768⟩,⟨Z3495,Z6909,Z3495,Z3495⟩⟩,⟨⟨(R Z1019 u88 88),Z4546,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z5345 u106 106),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u113 Z2953 113),(R (R Z6352 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3683,Z7198,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3980 u78 78),(R (R Z7402 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R u90 (R u74 Z1324 74) 90),(R Z4806 u106 106),(R u90 (R u74 Z1324 74) 90),(R u90 (R u74 Z1324 74) 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5594 u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3166 127),Z6572,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 (R u74 Z606 74) 76),Z4202,(R (R (R Z7534 u24 24) u44 44) u88 88),(R u76 (R u74 Z606 74) 76)⟩,⟨(R u90 Z1533 90),(R Z5096 u78 78),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2634 113),(R Z5820 u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3267 63),(R (R Z6793 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4362,(R Z7725 u44 44),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,(R Z5243 u112 112),Z1885,Z1885⟩,⟨Z2794,(R Z6054 u92 92),Z2794,Z2794⟩,⟨Z3539,Z6936,Z3539,Z3539⟩⟩,⟨⟨Z1059,(R (R Z4657 u106 106) u112 112),Z1059,Z1059⟩,⟨(R Z2135 u73 73),Z5370,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u90 Z2995 90),(R (R Z6378 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3738,(R (R Z7233 u44 44) u92 92),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3808,(R Z7285 u44 44),(R u65 Z30 65)⟩,⟨(R Z1100 u24 24),Z4704,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2236,(R Z5414 u112 112),Z2236,Z2236⟩,⟨(R u127 Z3057 127),Z6412,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4030,Z7451,(R u15 Z317 15)⟩,⟨(R Z1392 u92 92),Z4856,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2531 113),Z5658,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3214,Z6659,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z727 15),Z4250,(R (R Z7561 u24 24) u88 88),(R u15 Z727 15)⟩,⟨(R Z1630 u24 24),(R Z5143 u78 78),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2694 u100 100),(R Z5864 u112 112),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3324,Z6830,Z3324,Z3324⟩⟩,⟨⟨Z952,Z4472,(R Z7787 u44 44),Z952⟩,⟨(R u102 Z1958 102),Z5290,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2846 127),Z6191,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3613,(R Z6980 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R (R Z7312 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1129,(R Z4755 u78 78),Z1129,Z1129⟩,⟨Z2328,Z5453,Z2328,Z2328⟩,⟨Z3100,(R Z6487 u92 92),Z3100,Z3100⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4130 u78 78),(R (R (R Z7501 u24 24) u88 88) u92 92),(R (R Z376 u24 24) u40 40)⟩,⟨Z1473,(R Z5058 u78 78),Z1473,Z1473⟩,⟨(R u49 Z2547 49),(R Z5725 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3233 63),Z6712,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4292,(R Z7643 u92 92),(R u79 Z747 79)⟩,⟨(R u36 Z1726 36),(R (R Z5188 u78 78) u112 112),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2731 113),(R Z5982 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3451,(R Z6876 u44 44),Z3451,Z3451⟩⟩,⟨⟨Z984,(R Z4526 u106 106),(R Z7834 u44 44),Z984⟩,⟨(R Z1999 u40 40),Z5312,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u104 Z2897 104),(R (R Z6238 u24 24) u88 88),(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3652,Z7032,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z194,Z3882,Z7374,Z194⟩,⟨Z1247,Z4783,Z1247,Z1247⟩,⟨Z2358,(R Z5493 u106 106),Z2358,Z2358⟩,⟨(R u63 Z3128 63),Z6547,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4173 u78 78) u112 112),(R (R Z7520 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1508,(R (R Z5081 u78 78) u106 106),Z1508,Z1508⟩,⟨Z2594,Z5742,Z2594,Z2594⟩,⟨(R u127 Z3254 127),Z6763,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4328,(R (R Z7681 u44 44) u92 92),(R u15 Z768 15)⟩,⟨(R Z1813 u100 100),Z5207,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2778 u38 38),Z6016,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3501,Z6914,Z3501,Z3501⟩⟩,⟨⟨Z1023,(R Z4624 u106 106),Z1023,Z1023⟩,⟨Z2087,Z5351,Z2087,Z2087⟩,⟨Z2961,(R (R Z6359 u24 24) u88 88),Z2961,Z2961⟩,⟨Z3701,(R (R (R Z7203 u24 24) u88 88) u92 92),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z258,Z3988,(R (R Z7408 u24 24) u88 88),Z258⟩,⟨(R u90 (R u74 Z1334 74) 90),Z4811,(R u90 (R u74 Z1334 74) 90),(R u90 (R u74 Z1334 74) 90)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5604 u112 112),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3186,(R Z6584 u44 44),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z621 15),Z4210,(R (R Z7538 u24 24) u88 88),(R u15 Z621 15)⟩,⟨Z1541,(R Z5100 u78 78),Z1541,Z1541⟩,⟨Z2647,(R Z5834 u112 112),Z2647,Z2647⟩,⟨(R u63 Z3271 63),(R (R Z6797 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z887,Z4422,(R Z7736 u44 44),Z887⟩,⟨(R Z1894 u38 38),Z5247,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2798 102),Z6064,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3555,Z6943,Z3555,Z3555⟩⟩,⟨⟨Z1070,(R Z4662 u106 106),Z1070,Z1070⟩,⟨Z2153,Z5394,Z2153,Z2153⟩,⟨(R u90 Z3006 90),(R (R (R Z6384 u24 24) u44 44) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩,⟨Z3746,Z7244,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3823,Z7290,(R u1 Z39 1)⟩,⟨Z1111,(R Z4712 u112 112),Z1111,Z1111⟩,⟨Z2241,Z5431,Z2241,Z2241⟩,⟨Z3068,Z6439,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z331 79),Z4038,Z7459,(R u79 Z331 79)⟩,⟨Z1403,(R (R Z4885 u106 106) u112 112),Z1403,Z1403⟩,⟨(R u113 Z2535 113),Z5662,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3218,(R Z6675 u44 44),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z732 15),Z4256,(R (R Z7565 u24 24) u88 88),(R u15 Z732 15)⟩,⟨(R Z1656 u88 88),(R Z5147 u78 78),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2698 u100 100),(R Z5870 u112 112),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3352,Z6842,Z3352,Z3352⟩⟩,⟨⟨Z964,Z4492,Z7791,Z964⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5296 u106 106),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2852 127),Z6199,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3617,Z6992,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R (R Z7317 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R Z1153 u24 24),(R (R Z4764 u78 78) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2341,(R Z5460 u112 112),Z2341,Z2341⟩,⟨Z3111,Z6503,Z3111,Z3111⟩⟩,⟨⟨(R u104 Z383 104),(R Z4140 u78 78),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u104 Z383 104)⟩,⟨Z1490,(R Z5065 u78 78),Z1490,Z1490⟩,⟨(R u49 Z2551 49),Z5729,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3238 63),(R Z6719 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4300 u112 112),(R Z7649 u92 92),(R u79 Z751 79)⟩,⟨Z1765,(R Z5192 u78 78),Z1765,Z1765⟩,⟨(R u113 Z2739 113),Z5987,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3458,Z6880,Z3458,Z3458⟩⟩,⟨⟨(R Z993 u24 24),Z4533,Z7840,(R Z993 u24 24)⟩,⟨(R u104 Z2007 104),Z5319,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2920 49),Z6279,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3660,Z7177,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3895,(R Z7391 u44 44),(R u1 Z213 1)⟩,⟨(R u90 Z1262 90),Z4788,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2367,Z5502,Z2367,Z2367⟩,⟨(R u127 Z3151 127),Z6553,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4180 u78 78),(R (R Z7525 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1515,(R Z5085 u78 78),Z1515,Z1515⟩,⟨(R u49 Z2598 49),(R Z5747 u112 112),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3258 127),Z6775,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z811,(R Z4344 u106 106),(R Z7692 u44 44),Z811⟩,⟨(R u36 Z1821 36),Z5214,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2783,Z6035,Z2783,Z2783⟩,⟨Z3517,(R (R Z6918 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨Z1038,(R Z4636 u112 112),Z1038,Z1038⟩,⟨Z2104,Z5360,Z2104,Z2104⟩,⟨Z2977,(R (R Z6363 u24 24) u88 88),Z2977,Z2977⟩,⟨Z3710,(R (R Z7207 u24 24) u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4000,Z7412,(R Z272 u38 38)⟩,⟨Z1344,(R Z4831 u106 106),Z1344,Z1344⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z5634 u106 106) u112 112),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3196,Z6607,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z658 79),Z4224,(R (R Z7543 u24 24) u88 88),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5124 u78 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u36 Z2661 36),(R Z5844 u106 106),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨(R u127 Z3291 127),(R (R Z6802 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u90 Z905 90),Z4440,(R Z7754 u44 44),(R u90 Z905 90)⟩,⟨(R u102 Z1900 102),Z5256,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2808 63),Z6078,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3561,(R (R Z6948 u24 24) u88 88),Z3561,Z3561⟩⟩,⟨⟨Z1075,(R Z4670 u106 106),Z1075,Z1075⟩,⟨Z2189,(R (R Z5399 u106 106) u112 112),Z2189,Z2189⟩,⟨(R u63 Z3019 63),(R (R Z6388 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3760,Z7253,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3765,Z7264,(R u1 Z6 1)⟩,⟨Z1084,Z4684,Z1084,Z1084⟩,⟨(R Z2214 u44 44),Z5405,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3036 63),(R (R Z6395 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z300,Z4008,(R Z7439 u44 44),Z300⟩,⟨Z1361,(R Z4845 u112 112),Z1361,Z1361⟩,⟨(R u49 Z2524 49),(R Z5647 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3201,Z6616,Z3201,Z3201⟩⟩,⟨⟨(R Z692 u10 10),Z4234,(R (R Z7554 u24 24) u88 88),(R Z692 u10 10)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5134 u78 78) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2678,(R (R Z5849 u106 106) u112 112),Z2678,Z2678⟩,⟨(R u127 Z3299 127),(R Z6819 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z939,(R Z4454 u112 112),(R Z7762 u44 44),Z939⟩,⟨Z1912,Z5263,Z1912,Z1912⟩,⟨(R u63 Z2821 63),Z6092,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3585,(R (R (R Z6954 u24 24) u44 44) u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,Z7296,(R u1 Z91 1)⟩,⟨Z1122,Z4726,Z1122,Z1122⟩,⟨Z2301,Z5440,Z2301,Z2301⟩,⟨Z3086,(R Z6460 u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z343 79),(R Z4122 u78 78),(R (R Z7490 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1452,(R Z4894 u112 112),Z1452,Z1452⟩,⟨(R u113 Z2540 113),(R Z5694 u112 112),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3224,(R Z6686 u44 44),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z739 15),Z4270,(R Z7618 u44 44),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5175 u78 78) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),Z5955,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3380,(R Z6851 u44 44),Z3380,Z3380⟩⟩,⟨⟨Z970,Z4504,Z7804,Z970⟩,⟨(R u102 Z1968 102),Z5304,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2881 u24 24),Z6219,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3635,Z6999,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3874,Z7345,(R u36 Z154 36)⟩,⟨Z1171,Z4771,Z1171,Z1171⟩,⟨Z2347,(R Z5484 u112 112),Z2347,Z2347⟩,⟨(R Z3121 u92 92),(R Z6515 u44 44),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4158 u78 78),(R (R (R Z7511 u24 24) u88 88) u92 92),(R Z400 u88 88)⟩,⟨Z1496,(R Z5071 u78 78),Z1496,Z1496⟩,⟨(R u113 Z2571 113),(R (R Z5734 u106 106) u112 112),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3247 63),(R (R Z6750 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4310,(R Z7657 u92 92),(R u79 Z757 79)⟩,⟨(R u36 Z1774 36),Z5200,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2753,Z5999,Z2753,Z2753⟩,⟨Z3489,Z6906,Z3489,Z3489⟩⟩,⟨⟨Z1012,(R Z4540 u112 112),(R Z7848 u44 44),Z1012⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5340,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2946 113),(R Z6303 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3668,Z7192,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3950,(R (R (R Z7399 u24 24) u88 88) u92 92),(R u65 Z232 65)⟩,⟨(R u90 (R u74 Z1320 74) 90),Z4800,(R u90 (R u74 Z1320 74) 90),(R u90 (R u74 Z1320 74) 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5507,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3163 127),Z6566,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4190,(R (R Z7530 u24 24) u88 88),(R u76 Z600 76)⟩,⟨Z1528,(R Z5091 u78 78),Z1528,Z1528⟩,⟨(R u113 Z2624 113),Z5752,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3264,Z6784,Z3264,Z3264⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4356 u112 112),(R Z7718 u44 44),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z5235,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u102 Z2791 102),(R (R Z6046 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3531,Z6933,Z3531,Z3531⟩⟩,⟨⟨Z1053,(R Z4652 u106 106),Z1053,Z1053⟩,⟨(R (R Z2131 u73 73) u106 106),Z5367,(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,⟨(R Z2990 u26 26),(R (R Z6370 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3733,(R (R Z7213 u24 24) u88 88),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,Z7282,(R u65 Z26 65)⟩,⟨Z1094,(R Z4696 u112 112),Z1094,Z1094⟩,⟨Z2223,Z5411,Z2223,Z2223⟩,⟨(R u127 Z3050 127),(R (R Z6400 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4024 u106 106),(R Z7448 u44 44),(R u15 Z309 15)⟩,⟨(R Z1388 u92 92),Z4853,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2528 113),Z5655,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3210,Z6628,Z3210,Z3210⟩⟩,⟨⟨(R Z696 u10 10),Z4246,(R (R (R Z7558 u24 24) u44 44) u88 88),(R Z696 u10 10)⟩,⟨(R Z1627 u24 24),(R Z5140 u78 78),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2686,(R Z5853 u112 112),Z2686,Z2686⟩,⟨Z3320,(R Z6827 u92 92),Z3320,Z3320⟩⟩,⟨⟨Z949,Z4466,Z7768,Z949⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5267,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2837 127),(R (R Z6179 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3595,(R (R Z6958 u24 24) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3847,(R (R (R Z7308 u24 24) u88 88) u92 92),(R u65 Z116 65)⟩,⟨(R Z1126 u88 88),(R Z4751 u78 78),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2318,(R Z5450 u112 112),Z2318,Z2318⟩,⟨(R Z3096 u44 44),(R Z6479 u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z353,(R Z4127 u78 78),(R (R Z7498 u24 24) u88 88),Z353⟩,⟨Z1468,(R Z4900 u112 112),Z1468,Z1468⟩,⟨(R u49 Z2544 49),(R Z5704 u112 112),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3228,Z6696,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z744 79),(R Z4286 u106 106),(R (R Z7638 u44 44) u92 92),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5183 u78 78) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z5967,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3397,Z6873,Z3397,Z3397⟩⟩,⟨⟨Z978,Z4522,Z7814,Z978⟩,⟨Z1977,(R Z5309 u112 112),Z1977,Z1977⟩,⟨(R (R Z2885 u24 24) u40 40),Z6228,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3642,(R Z7028 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3879,Z7351,(R u76 Z175 76)⟩,⟨(R Z1180 u88 88),(R Z4780 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2352,(R (R Z5490 u106 106) u112 112),Z2352,Z2352⟩,⟨(R u63 Z3125 63),Z6535,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4168 u78 78),(R (R (R Z7517 u24 24) u44 44) u88 88),(R u15 Z524 15)⟩,⟨Z1502,(R Z5076 u78 78),Z1502,Z1502⟩,⟨(R u113 Z2575 113),Z5738,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3251 127),Z6760,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4322,(R Z7674 u92 92),(R u15 Z762 15)⟩,⟨Z1809,(R Z5204 u112 112),Z1809,Z1809⟩,⟨(R Z2774 u38 38),(R Z6011 u44 44),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3496,Z6911,Z3496,Z3496⟩⟩,⟨⟨(R Z1020 u92 92),Z4548,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2083,(R Z5348 u112 112),Z2083,Z2083⟩,⟨(R u113 Z2955 113),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3684,Z7199,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3982,(R (R Z7403 u24 24) u88 88),(R u65 Z239 65)⟩,⟨(R u90 (R u74 Z1331 74) 90),Z4808,(R u90 (R u74 Z1331 74) 90),(R u90 (R u74 Z1331 74) 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5595,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3175,Z6579,Z3175,Z3175⟩⟩,⟨⟨(R u76 Z609 76),Z4206,(R (R Z7535 u24 24) u88 88),(R u76 Z609 76)⟩,⟨Z1535,(R Z5097 u78 78),Z1535,Z1535⟩,⟨(R u113 Z2635 113),(R Z5824 u112 112),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z864,Z4364,(R Z7726 u44 44),Z864⟩,⟨Z1886,Z5244,Z1886,Z1886⟩,⟨(R u102 Z2795 102),(R Z6056 u92 92),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3540,Z6937,Z3540,Z3540⟩⟩,⟨⟨Z1063,(R (R Z4658 u106 106) u112 112),Z1063,Z1063⟩,⟨Z2141,Z5371,Z2141,Z2141⟩,⟨(R u90 Z2998 90),(R (R Z6380 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3739,(R Z7234 u92 92),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3810,(R Z7286 u44 44),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1108,Z4706,Z1108,Z1108⟩,⟨Z2237,Z5415,Z2237,Z2237⟩,⟨(R u127 Z3061 127),Z6414,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4032,(R Z7456 u44 44),(R u15 Z318 15)⟩,⟨Z1393,Z4857,Z1393,Z1393⟩,⟨(R u113 Z2532 113),(R Z5659 u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3215,Z6663,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z728 15),Z4252,(R (R Z7562 u24 24) u88 88),(R u15 Z728 15)⟩,⟨(R Z1631 u24 24),(R (R Z5144 u78 78) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2695,(R Z5865 u112 112),Z2695,Z2695⟩,⟨Z3325,Z6835,Z3325,Z3325⟩⟩,⟨⟨Z960,Z4484,(R Z7788 u44 44),Z960⟩,⟨(R u102 Z1959 102),(R Z5292 u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2847 127),Z6192,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3614,(R Z6987 u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R (R Z7314 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1141,(R Z4756 u78 78),Z1141,Z1141⟩,⟨Z2331,(R Z5457 u106 106),Z2331,Z2331⟩,⟨Z3105,Z6495,Z3105,Z3105⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4131 u78 78),(R (R (R Z7502 u24 24) u88 88) u92 92),(R (R Z377 u24 24) u40 40)⟩,⟨Z1478,(R Z5060 u78 78),Z1478,Z1478⟩,⟨(R u49 Z2548 49),Z5726,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3234 63),Z6714,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4294,(R Z7646 u92 92),(R u79 Z748 79)⟩,⟨(R u36 Z1727 36),(R (R Z5189 u78 78) u112 112),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u113 Z2732 113),(R Z5983 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3452,(R Z6877 u44 44),Z3452,Z3452⟩⟩,⟨⟨Z985,(R Z4528 u106 106),(R Z7835 u44 44),Z985⟩,⟨(R Z2001 u40 40),Z5314,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 Z2902 104),Z6255,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3653,Z7034,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3883,Z7375,(R u1 Z199 1)⟩,⟨(R Z1257 u26 26),Z4784,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2360,(R Z5495 u112 112),Z2360,Z2360⟩,⟨(R u63 Z3136 63),Z6548,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4174 u78 78) u112 112),(R (R Z7521 u24 24) u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1509,(R Z5082 u78 78),Z1509,Z1509⟩,⟨(R u49 Z2595 49),(R Z5743 u112 112),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3255 127),Z6764,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4338,(R Z7683 u92 92),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1814 u100 100),Z5209,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2779 u38 38),Z6019,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3503,Z6915,Z3503,Z3503⟩⟩,⟨⟨Z1025,Z4628,Z1025,Z1025⟩,⟨Z2089,Z5352,Z2089,Z2089⟩,⟨Z2965,(R (R Z6360 u24 24) u88 88),Z2965,Z2965⟩,⟨Z3703,(R (R Z7204 u24 24) u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z261,Z3990,(R (R Z7409 u24 24) u88 88),Z261⟩,⟨(R (R u90 Z1336 90) u92 92),Z4812,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R (R Z2476 u40 40) u44 44),Z5605,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3189,Z6587,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z622 15),Z4211,(R (R Z7540 u24 24) u88 88),(R u15 Z622 15)⟩,⟨(R u90 Z1544 90),(R Z5101 u78 78),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2652,(R (R Z5839 u106 106) u112 112),Z2652,Z2652⟩,⟨(R u63 Z3272 63),(R (R Z6798 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z888 u26 26),Z4424,Z7737,(R Z888 u26 26)⟩,⟨(R Z1896 u38 38),(R Z5251 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2799 102),Z6067,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3557,Z6944,Z3557,Z3557⟩⟩,⟨⟨Z1071,(R Z4663 u106 106),Z1071,Z1071⟩,⟨(R (R Z2158 u10 10) u44 44),Z5395,(R (R Z2158 u10 10) u44 44),(R (R Z2158 u10 10) u44 44)⟩,⟨(R u90 Z3009 90),(R (R Z6385 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩,⟨Z3756,Z7246,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3826,Z7292,(R u1 Z41 1)⟩,⟨Z1112,(R Z4716 u112 112),Z1112,Z1112⟩,⟨(R u76 Z2278 76),Z5432,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3071,Z6448,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z334 79),Z4040,(R Z7481 u44 44),(R u79 Z334 79)⟩,⟨Z1412,(R Z4886 u106 106),Z1412,Z1412⟩,⟨(R u113 Z2536 113),(R Z5683 u112 112),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3219,(R Z6676 u44 44),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z734 15),Z4262,(R (R Z7566 u24 24) u88 88),(R u15 Z734 15)⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z5165 u78 78) u106 106),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R Z2699 u100 100),(R Z5871 u112 112),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3357,(R Z6843 u44 44),Z3357,Z3357⟩⟩,⟨⟨Z965,Z4496,Z7792,Z965⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5297 u106 106),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2855,Z6200,Z2855,Z2855⟩,⟨Z3618,Z6995,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z139,Z3864,(R (R Z7318 u24 24) u88 88),Z139⟩,⟨(R Z1154 u24 24),(R Z4765 u78 78),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2342,Z5461,Z2342,Z2342⟩,⟨Z3114,Z6504,Z3114,Z3114⟩⟩,⟨⟨(R u104 Z386 104),(R Z4142 u78 78),(R (R (R (R Z7507 u24 24) u44 44) u88 88) u92 92),(R u104 Z386 104)⟩,⟨Z1491,(R (R Z5066 u78 78) u106 106),Z1491,Z1491⟩,⟨Z2567,Z5730,Z2567,Z2567⟩,⟨(R u63 Z3239 63),Z6721,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4302,(R Z7650 u92 92),(R u79 Z752 79)⟩,⟨(R u36 Z1770 36),Z5193,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2743 113),Z5990,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3460,Z6881,Z3460,Z3460⟩⟩,⟨⟨(R Z995 u24 24),Z4534,(R Z7843 u44 44),(R Z995 u24 24)⟩,⟨(R u104 Z2009 104),(R Z5320 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2921 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3661,Z7186,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3922,Z7392,(R u65 Z221 65)⟩,⟨(R u90 Z1265 90),(R Z4795 u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2369 u38 38),(R Z5503 u112 112),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3152 127),Z6555,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4184 u78 78),(R (R (R Z7526 u24 24) u44 44) u88 88),(R u79 Z556 79)⟩,⟨Z1516,(R Z5086 u78 78),Z1516,Z1516⟩,⟨(R u49 Z2610 49),(R Z5748 u112 112),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3259 127),Z6777,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4348,Z7693,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1822 36),(R Z5215 u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u102 Z2787 102),Z6036,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3521,(R Z6920 u92 92),Z3521,Z3521⟩⟩,⟨⟨Z1046,Z4638,Z1046,Z1046⟩,⟨Z2108,Z5361,Z2108,Z2108⟩,⟨Z2979,(R (R Z6364 u24 24) u88 88),Z2979,Z2979⟩,⟨Z3716,(R (R Z7209 u24 24) u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u102 Z277 102),Z4002,(R Z7423 u92 92),(R u102 Z277 102)⟩,⟨Z1349,(R Z4834 u112 112),Z1349,Z1349⟩,⟨(R u49 Z2510 49),(R Z5635 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3197,Z6608,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z659 79),(R Z4226 u106 106),(R (R Z7544 u24 24) u88 88),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5125 u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u36 Z2664 36),(R Z5845 u106 106),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨(R u127 Z3292 127),(R (R Z6803 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u90 Z908 90),(R Z4444 u106 106),Z7755,(R u90 Z908 90)⟩,⟨(R u102 Z1901 102),Z5257,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2811 63),Z6079,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3572,(R (R Z6949 u24 24) u88 88),Z3572,Z3572⟩⟩,⟨⟨Z1076,(R Z4672 u106 106),Z1076,Z1076⟩,⟨Z2203,(R Z5400 u106 106),Z2203,Z2203⟩,⟨(R u63 Z3023 63),(R (R Z6389 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3761,Z7255,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3767,(R Z7267 u44 44),(R u1 Z12 1)⟩,⟨Z1085,Z4688,Z1085,Z1085⟩,⟨Z2217,Z5407,Z2217,Z2217⟩,⟨(R u63 Z3037 63),(R (R Z6396 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4018,Z7440,(R u15 Z302 15)⟩,⟨Z1366,Z4848,Z1366,Z1366⟩,⟨(R u113 Z2525 113),(R Z5648 u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3203,Z6619,Z3203,Z3203⟩⟩,⟨⟨(R Z693 u10 10),(R Z4238 u112 112),(R (R Z7555 u24 24) u88 88),(R Z693 u10 10)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5135 u78 78),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2680,(R Z5850 u106 106),Z2680,Z2680⟩,⟨(R Z3316 u112 112),(R Z6820 u92 92),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z941,(R Z4456 u112 112),Z7763,Z941⟩,⟨Z1923,(R Z5264 u112 112),Z1923,Z1923⟩,⟨(R u63 Z2823 63),Z6095,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3589,(R (R Z6955 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,Z7304,(R u1 Z92 1)⟩,⟨(R Z1123 u88 88),Z4728,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2312,Z5442,Z2312,Z2312⟩,⟨(R Z3092 u44 44),(R (R Z6474 u44 44) u92 92),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4124 u78 78),(R (R Z7491 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1456,Z4897,Z1456,Z1456⟩,⟨Z2541,Z5701,Z2541,Z2541⟩,⟨Z3225,(R Z6688 u44 44),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z741 15),Z4272,Z7629,(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5176 u78 78) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),Z5956,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3392,Z6852,Z3392,Z3392⟩⟩,⟨⟨Z972,Z4508,(R Z7808 u44 44),Z972⟩,⟨(R u102 Z1969 102),Z5305,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6222,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3637,Z7006,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3875,(R Z7348 u44 44),(R u36 Z160 36)⟩,⟨(R Z1176 u88 88),Z4772,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2348,Z5486,Z2348,Z2348⟩,⟨(R Z3122 u92 92),Z6520,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4160 u78 78),(R (R Z7512 u24 24) u88 88),(R u1 Z420 1)⟩,⟨Z1497,(R Z5072 u78 78),Z1497,Z1497⟩,⟨(R u113 Z2572 113),(R Z5735 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3248 127),Z6754,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z758,Z4312,(R Z7658 u92 92),Z758⟩,⟨Z1783,(R Z5201 u106 106),Z1783,Z1783⟩,⟨Z2755,Z6000,Z2755,Z2755⟩,⟨Z3491,Z6907,Z3491,Z3491⟩⟩,⟨⟨(R (R Z1017 u88 88) u92 92),Z4542,Z7849,(R (R Z1017 u88 88) u92 92)⟩,⟨(R u104 Z2066 104),Z5341,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2947 113),(R Z6330 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3670,Z7193,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3966,(R (R Z7400 u24 24) u88 88),(R u65 Z233 65)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z4801,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5508,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3164 127),Z6568,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4191,(R (R Z7531 u24 24) u88 88),(R u76 (R u74 Z602 74) 76)⟩,⟨Z1530,(R Z5094 u78 78),Z1530,Z1530⟩,⟨(R u113 Z2632 113),(R Z5818 u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3265 63),Z6789,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4358,(R Z7723 u44 44),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z5236,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨Z2792,(R (R Z6047 u24 24) u88 88),Z2792,Z2792⟩,⟨Z3536,(R Z6934 u92 92),Z3536,Z3536⟩⟩,⟨⟨Z1057,(R Z4654 u106 106),Z1057,Z1057⟩,⟨(R (R Z2133 u73 73) u106 106),Z5368,(R (R Z2133 u73 73) u106 106),(R (R Z2133 u73 73) u106 106)⟩,⟨(R Z2991 u26 26),(R (R Z6371 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3735,(R (R Z7214 u24 24) u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3774,(R Z7283 u44 44),(R u65 Z27 65)⟩,⟨Z1095,Z4700,Z1095,Z1095⟩,⟨Z2224,(R Z5412 u112 112),Z2224,Z2224⟩,⟨(R u127 Z3051 127),Z6408,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4026,Z7449,(R u15 Z314 15)⟩,⟨(R Z1389 u92 92),Z4854,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2529 113),(R Z5656 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3212,(R Z6654 u44 44),Z3212,Z3212⟩⟩,⟨⟨(R Z697 u10 10),Z4247,(R (R (R Z7559 u24 24) u44 44) u88 88),(R Z697 u10 10)⟩,⟨(R Z1628 u24 24),(R (R Z5141 u78 78) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2688,(R Z5859 u112 112),Z2688,Z2688⟩,⟨Z3321,(R Z6828 u92 92),Z3321,Z3321⟩⟩,⟨⟨Z950,Z4468,Z7772,Z950⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5285 u106 106),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2840 127),(R (R Z6180 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3596,Z6960,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3848,(R (R Z7309 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z1127,(R Z4752 u78 78),Z1127,Z1127⟩,⟨Z2319,Z5451,Z2319,Z2319⟩,⟨(R Z3097 u44 44),(R Z6482 u92 92),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4128 u78 78),(R (R Z7499 u24 24) u88 88),(R Z374 u24 24)⟩,⟨Z1470,Z4901,Z1470,Z1470⟩,⟨(R u49 Z2545 49),Z5706,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3229,Z6700,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z745 79),(R Z4288 u106 106),(R Z7639 u92 92),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5186 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2724,(R (R Z5974 u24 24) u88 88),Z2724,Z2724⟩,⟨Z3399,(R Z6874 u44 44),Z3399,Z3399⟩⟩,⟨⟨Z979,Z4524,Z7817,Z979⟩,⟨Z1989,Z5310,Z1989,Z1989⟩,⟨Z2886,Z6232,Z2886,Z2886⟩,⟨Z3644,(R Z7029 u44 44),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3880,(R Z7357 u44 44),(R u76 Z184 76)⟩,⟨Z1181,Z4781,Z1181,Z1181⟩,⟨Z2354,(R Z5491 u106 106),Z2354,Z2354⟩,⟨(R u63 Z3126 63),Z6539,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4170 u78 78),(R (R Z7518 u24 24) u88 88),(R u15 Z525 15)⟩,⟨Z1503,(R Z5077 u78 78),Z1503,Z1503⟩,⟨(R u113 Z2577 113),(R Z5739 u112 112),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3252 127),Z6761,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4324,(R (R Z7679 u44 44) u92 92),(R u15 Z766 15)⟩,⟨Z1810,Z5205,Z1810,Z1810⟩,⟨(R Z2776 u38 38),(R Z6012 u44 44),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3498,(R Z6912 u44 44),Z3498,Z3498⟩⟩,⟨⟨(R (R Z1021 u88 88) u92 92),Z4550,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2084,Z5349,Z2084,Z2084⟩,⟨(R u113 Z2956 113),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3686,Z7200,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z244,Z3984,(R (R (R Z7406 u24 24) u44 44) u88 88),Z244⟩,⟨(R u90 Z1332 90),(R Z4809 u112 112),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5597,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3177,Z6580,Z3177,Z3177⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4208,(R (R Z7536 u24 24) u88 88),(R (R u76 Z616 76) u92 92)⟩,⟨(R u90 Z1537 90),(R (R Z5098 u78 78) u112 112),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2636 113),(R Z5828 u112 112),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3269 63),(R (R Z6795 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z885 u26 26),Z4366,Z7727,(R Z885 u26 26)⟩,⟨(R Z1892 u38 38),Z5245,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2796 102),Z6062,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3542,(R Z6941 u44 44),Z3542,Z3542⟩⟩,⟨⟨Z1064,(R (R Z4660 u106 106) u112 112),Z1064,Z1064⟩,⟨Z2142,Z5372,Z2142,Z2142⟩,⟨Z3002,(R (R (R Z6382 u24 24) u44 44) u88 88),Z3002,Z3002⟩,⟨Z3742,(R Z7236 u92 92),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3813,Z7288,(R u1 Z36 1)⟩,⟨Z1109,Z4708,Z1109,Z1109⟩,⟨Z2238,Z5416,Z2238,Z2238⟩,⟨(R u127 Z3062 127),Z6419,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4034 u112 112),Z7457,(R u15 Z320 15)⟩,⟨Z1399,Z4858,Z1399,Z1399⟩,⟨(R u113 Z2533 113),Z5660,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3216,Z6669,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z730 15),Z4254,(R (R Z7563 u24 24) u88 88),(R u15 Z730 15)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5145 u78 78),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R Z2696 u100 100),Z5868,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3326,Z6836,Z3326,Z3326⟩⟩,⟨⟨Z961,(R Z4486 u106 106),(R Z7789 u44 44),Z961⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z5294 u106 106) u112 112),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2849 127),Z6195,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3615,Z6988,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R (R (R Z7315 u24 24) u44 44) u88 88),(R u65 Z128 65)⟩,⟨Z1142,(R Z4757 u78 78),Z1142,Z1142⟩,⟨Z2339,Z5458,Z2339,Z2339⟩,⟨Z3108,Z6496,Z3108,Z3108⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4132 u78 78),(R (R (R Z7503 u24 24) u88 88) u92 92),(R (R Z378 u24 24) u40 40)⟩,⟨Z1481,(R Z5061 u78 78),Z1481,Z1481⟩,⟨(R u49 Z2549 49),Z5727,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3235 63),Z6715,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4296,(R (R Z7647 u44 44) u92 92),(R u79 Z749 79)⟩,⟨(R Z1737 u38 38),(R Z5190 u78 78),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2733 113),(R Z5984 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3455,Z6878,Z3455,Z3455⟩⟩,⟨⟨Z986,Z4530,(R Z7836 u44 44),Z986⟩,⟨(R Z2002 u40 40),Z5315,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2907 u88 88),Z6264,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3654,Z7173,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3885,(R Z7383 u44 44),(R u1 Z200 1)⟩,⟨(R Z1259 u26 26),Z4786,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2361,Z5498,Z2361,Z2361⟩,⟨(R u63 Z3138 63),(R Z6551 u44 44),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4176 u78 78) u112 112),(R (R Z7522 u24 24) u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1510,(R Z5083 u78 78),Z1510,Z1510⟩,⟨(R u49 Z2596 49),Z5744,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3256 127),(R (R Z6765 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4340,(R Z7684 u92 92),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1815 u100 100),Z5210,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2781,Z6023,Z2781,Z2781⟩,⟨Z3505,Z6916,Z3505,Z3505⟩⟩,⟨⟨Z1027,Z4632,Z1027,Z1027⟩,⟨Z2095,(R Z5356 u106 106),Z2095,Z2095⟩,⟨Z2966,(R (R Z6361 u24 24) u88 88),Z2966,Z2966⟩,⟨Z3704,(R (R Z7205 u24 24) u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z264,Z3992,(R (R Z7410 u24 24) u88 88),Z264⟩,⟨Z1341,Z4826,Z1341,Z1341⟩,⟨(R Z2477 u44 44),Z5607,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3194,Z6591,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z634 15),Z4212,(R (R (R Z7541 u24 24) u44 44) u88 88),(R u15 Z634 15)⟩,⟨(R Z1550 u78 78),(R Z5116 u78 78),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u36 Z2653 36),(R Z5840 u106 106),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨(R u63 Z3273 63),(R (R Z6800 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z889 u26 26),Z4426,(R Z7743 u44 44),(R Z889 u26 26)⟩,⟨Z1897,(R Z5254 u112 112),Z1897,Z1897⟩,⟨Z2801,Z6068,Z2801,Z2801⟩,⟨Z3559,(R (R Z6946 u24 24) u88 88),Z3559,Z3559⟩⟩,⟨⟨Z1072,(R Z4664 u106 106),Z1072,Z1072⟩,⟨(R (R Z2159 u10 10) u44 44),Z5396,(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨(R Z3012 u106 106),(R (R Z6386 u24 24) u88 88),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3758,Z7251,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3827,(R (R Z7293 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z1119,(R Z4718 u112 112),Z1119,Z1119⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z5435,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3075,(R Z6451 u92 92),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z335 79),Z4044,Z7484,(R u79 Z335 79)⟩,⟨(R (R Z1415 u12 12) u26 26),(R Z4887 u106 106),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R u113 Z2537 113),(R (R Z5689 u106 106) u112 112),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3220,(R Z6679 u44 44),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z735 15),Z4264,(R (R Z7573 u44 44) u92 92),(R u15 Z735 15)⟩,⟨Z1659,(R (R Z5168 u78 78) u112 112),Z1659,Z1659⟩,⟨Z2700,Z5872,Z2700,Z2700⟩,⟨Z3372,Z6844,Z3372,Z3372⟩⟩,⟨⟨Z966,(R Z4498 u112 112),Z7793,Z966⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5299 u112 112),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2859,Z6204,Z2859,Z2859⟩,⟨Z3619,(R Z6996 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z3866,(R (R Z7319 u24 24) u88 88),Z141⟩,⟨Z1155,(R Z4767 u78 78),Z1155,Z1155⟩,⟨Z2343,Z5462,Z2343,Z2343⟩,⟨Z3118,Z6511,Z3118,Z3118⟩⟩,⟨⟨Z390,(R Z4144 u78 78),(R (R (R Z7508 u24 24) u88 88) u92 92),Z390⟩,⟨Z1493,(R Z5068 u78 78),Z1493,Z1493⟩,⟨(R u113 Z2568 113),Z5731,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3241 63),Z6722,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4304,(R Z7651 u92 92),(R u79 Z753 79)⟩,⟨(R u36 Z1771 36),Z5195,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2744 113),Z5991,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3465,Z6902,Z3465,Z3465⟩⟩,⟨⟨Z999,Z4535,(R Z7845 u44 44),Z999⟩,⟨(R u104 Z2010 104),(R Z5323 u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2932 49),(R (R Z6295 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3663,(R (R Z7188 u24 24) u88 88),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3926,Z7393,(R u65 Z225 65)⟩,⟨(R u90 Z1268 90),Z4796,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u102 Z2382 102),(R Z5504 u112 112),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3153 127),Z6556,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4186 u78 78),(R (R Z7527 u24 24) u88 88),(R u79 Z557 79)⟩,⟨Z1520,(R Z5087 u78 78),Z1520,Z1520⟩,⟨(R u113 Z2621 113),(R Z5749 u112 112),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3260 127),Z6778,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4350,Z7694,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1828 36),(R Z5218 u112 112),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2788,Z6039,Z2788,Z2788⟩,⟨Z3524,Z6921,Z3524,Z3524⟩⟩,⟨⟨Z1048,Z4640,Z1048,Z1048⟩,⟨Z2109,Z5362,Z2109,Z2109⟩,⟨Z2986,(R (R Z6366 u24 24) u88 88),Z2986,Z2986⟩,⟨Z3718,(R (R (R Z7210 u24 24) u44 44) u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u102 Z283 102),Z4004,(R Z7424 u92 92),(R u102 Z283 102)⟩,⟨Z1355,Z4836,Z1355,Z1355⟩,⟨(R u49 Z2511 49),(R Z5636 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3198,(R Z6611 u44 44),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z660 79),(R Z4228 u106 106),(R (R Z7545 u24 24) u88 88),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5126 u78 78),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2665,(R Z5846 u106 106),Z2665,Z2665⟩,⟨(R u127 Z3294 127),(R (R Z6804 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z913 u66 66),Z4448,(R Z7759 u44 44),(R Z913 u66 66)⟩,⟨(R u102 Z1905 102),Z5260,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2814 63),(R Z6083 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3575,(R (R Z6950 u24 24) u88 88),Z3575,Z3575⟩⟩,⟨⟨Z1081,Z4676,Z1081,Z1081⟩,⟨(R Z2210 u44 44),(R Z5401 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3024 63),(R (R Z6390 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3762,Z7256,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36966 ok36966)
