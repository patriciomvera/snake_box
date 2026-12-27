import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s23668 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 90117) (lf 90117)) (node (lf 15100813469) (lf 8855446047466539712540) (lf 15100813469) (lf 15100813469)) (node (lf 1646729) (lf 119860189937736) (lf 1646729) (lf 1646729)) (node (lf 16175177961) (lf 6272523563778688778248) (lf 16175177961) (lf 16175177961))) (node (node (lf 5033271307) (lf 107215269134376) (lf 5033271307) (lf 5033271307)) (node (lf 15906218125) (lf 15033172008) (lf 15906218125) (lf 15906218125)) (node (lf 1761367) (lf 9298276037806919712880) (lf 1761367) (lf 1761367)) (node (lf 16712016057) (lf 7231790286609372577804) (lf 16712016057) (lf 16712016057))) (node (node (lf 1543675923) (lf 837748699420753936) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 8265069181109560524844) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553499295900) (lf 1004403881905946644) (lf 138553499295900) (lf 138553499295900)) (node (lf 8657838145) (lf 6789167522324991524902) (lf 8657838145) (lf 8657838145))) (node (node (lf 12550643867) (lf 8043555121041219354652) (lf 12550643867) (lf 12550643867)) (node (lf 1581247) (lf 7600923349557583544374) (lf 1581247) (lf 1581247)) (node (lf 136905372803303) (lf 1004410481391730744) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457327) (lf 945863679390810172) (lf 3457327) (lf 3457327)))) (node (node (node (lf 873778601320824964) (lf 3211625) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 30239724216359) (lf 1135001672419213352) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 119860592590926) (lf 1695823) (lf 1695823)) (node (lf 1990835) (lf 8559955857719852957704) (lf 1990835) (lf 1990835))) (node (node (lf 9887580933094851559428) (lf 12080144436) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12953444497) (lf 1135043453861691432) (lf 12953444497) (lf 12953444497)) (node (lf 1761481) (lf 882810539452432392) (lf 1761481) (lf 1761481)) (node (lf 2072701) (lf 8117396131735627300876) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 7379508356586416799760) (lf 1220629) (lf 1220629)) (node (lf 66524816023605) (lf 102266258800686) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843421) (lf 1044916484390510612) (lf 1843421) (lf 1843421)) (node (lf 3293443) (lf 8707908129171172032550) (lf 3293443) (lf 3293443))) (node (node (lf 85835946946058649289785356) (lf 8043591149838238384156) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 581699) (lf 9298276005921082507318) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 129755190755388) (lf 15772246187) (lf 15772246187)) (node (lf 3522875) (lf 8117513256112264724548) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1613957) (lf 3408249) (lf 1613957) (lf 1613957)) (node (lf 57728185999369) (lf 1135006070465789992) (lf 57728185999369) (lf 57728185999369)) (node (lf 16175079625) (lf 136354072559706) (lf 16175079625) (lf 16175079625)) (node (lf 8121147479) (lf 8117369107938839773192) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973575) (lf 1597524) (lf 1140973575) (lf 1140973575)) (node (lf 92487031319406406334308386) (lf 7379517379178834346028) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 138003542139083) (lf 860280996711710732) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056887) (lf 6789149498030877360148) (lf 1056887) (lf 1056887))) (node (node (lf 1237015) (lf 9664364560) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 102266661453876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 133056612319426) (lf 1004418176765280294) (lf 133056612319426) (lf 133056612319426)) (node (lf 3522833) (lf 8707908131370195288106) (lf 3522833) (lf 3522833))) (node (node (lf 270351) (lf 9150422815860589019164) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 138550948364346) (lf 1630279) (lf 1630279)) (node (lf 131957302050988) (lf 1062972120760156228) (lf 131957302050988) (lf 131957302050988)) (lf 3162439))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053937981860438154) (lf 927847081589604392) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 50033618214931) (lf 1008926169741606996) (lf 50033618214931) (lf 50033618214931)) (node (lf 13872528070710259417144) (lf 7453367386077380771848) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 18143082815497) (lf 1117024662070427760) (lf 18143082815497) (lf 18143082815497)) (node (lf 33538930286643) (lf 9150449846254446313516) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398294557) (lf 1004418175020449804) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056415) (lf 8117396136133673811988) (lf 2056415) (lf 2056415))) (node (node (lf 1515671) (lf 837755296490520604) (lf 1515671) (lf 1515671)) (node (lf 68723570860061) (lf 12080283700) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 860288695843356722) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 990893079265771576) (lf 3162407) (lf 3162407))) (node (node (lf 1237135) (lf 10469670940) (lf 1237135) (lf 1237135)) (node (lf 1646665) (lf 119859653066816) (lf 1646665) (lf 1646665)) (node (lf 16040714415) (lf 1062960569982378058) (lf 16040714415) (lf 16040714415)) (lf 3440975)))) (node (node (node (node (lf 155659) (lf 3342685) (lf 155659) (lf 155659)) (node (lf 12953329809) (lf 9298239962830412316700) (lf 12953329809) (lf 12953329809)) (node (lf 58829979639883) (lf 138551887888456) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974509) (lf 7231754255613330292744) (lf 1974509) (lf 1974509))) (node (node (lf 11476770955) (lf 117660831105064) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810471) (lf 1008919572671741992) (lf 61026049810471) (lf 61026049810471)) (node (lf 12618104422856248672278) (lf 122610311200831) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615707) (lf 6272640659568023879692) (lf 8389615707) (lf 8389615707))) (node (node (lf 3422773267) (lf 1008885487810969616) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 1135001672419541036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 882810540257738772) (lf 778327) (lf 778327)) (node (lf 17249050817) (lf 7748434242956652068902) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698111115) (lf 6641611578635998052380) (lf 14698111115) (lf 14698111115)) (node (lf 1581121) (lf 9298023804341949300790) (lf 1581121) (lf 1581121)) (node (lf 136355080093896) (lf 1062954527768805432) (lf 136355080093896) (lf 136355080093896)) (node (lf 3195187) (lf 1044943972181000252) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630585349) (lf 3309933) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 11677319208) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040714443) (lf 14630469716) (lf 16040714443) (lf 16040714443)) (node (lf 16846315699) (lf 747672308961034248) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887652997286160605188) (lf 927848737836482614) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16174817453) (lf 8264925065921484406828) (lf 16174817453) (lf 16174817453)) (node (lf 2040033) (lf 1004411577682149384) (lf 2040033) (lf 2040033)) (node (lf 14020102025499227422780) (lf 945832893065166860) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10182836931262867980292) (lf 7084369458605781860368) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12416639157) (lf 11677630510) (lf 12416639157) (lf 12416639157)) (node (lf 843877) (lf 860280998456541222) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 8560118005998136262698) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663780156267462668) (lf 6863008536317934354460) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630403) (lf 8265006138411358617658) (lf 1630403) (lf 1630403)) (node (lf 68727060930661) (lf 909834889686761540) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408193) (lf 8117513257211776352326) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617319431) (lf 3506553) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 12214255656) (lf 1400875) (lf 1400875)) (node (lf 131956429406408) (lf 138553498501216) (lf 131956429406408) (lf 131956429406408)) (node (lf 16712130803) (lf 7453313342881852227592) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956875) (lf 14631329882) (lf 9731956875) (lf 9731956875)) (node (lf 100617462112403) (lf 9150404810258172526636) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003407855771) (lf 860288693293219852) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007727) (lf 765693304540315668) (lf 1007727) (lf 1007727))) (node (node (lf 5838921751) (lf 136349106503696) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078634) (lf 9297996781644673400884) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892455) (lf 1062972118746890278) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 1044932977064640562) (lf 3293461) (lf 3293461))) (node (node (lf 778267) (lf 7600923335263932383260) (lf 778267) (lf 778267)) (node (lf 98530627489893313900199942) (lf 9150593969139103825978) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211047) (lf 1004418178912763974) (lf 7584211047) (lf 7584211047)) (lf 3342663))) (node (node (node (lf 9740205138888510980100) (lf 1597475) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33538124898317) (lf 1116998268757737512) (lf 33538124898317) (lf 33538124898317)) (node (lf 120410953375891) (lf 1117024657037197396) (lf 120410953375891) (lf 120410953375891)) (node (lf 1693423836756508728) (lf 7453376393276635529224) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 1224996691971784716) (lf 7084252365015470014480) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1387141674337476628) (lf 8265042159511796252716) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 68725987057693) (lf 1044912086343999500) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023615) (lf 891794094777925652) (lf 2023615) (lf 2023615))) (node (node (lf 1515669) (lf 85767544438812) (lf 1515669) (lf 1515669)) (node (lf 35738221912093) (lf 131953475846196) (lf 35738221912093) (lf 35738221912093)) (node (lf 66528037642343) (lf 882803389875388466) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457321) (lf 7453367412465659838520) (lf 3457321) (lf 3457321))) (node (node (lf 1826959) (lf 131951865233436) (lf 1826959) (lf 1826959)) (node (lf 57729259970569) (lf 138551351017536) (lf 57729259970569) (lf 57729259970569)) (node (lf 13577380161132323242088) (lf 1044957723190165586) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3162451)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 819749693805658152) (lf 417827) (lf 417827)) (node (lf 12175328519691862294538) (lf 1135017065582329928) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2105585) (lf 8117197971152999383048) (lf 2105585) (lf 2105585))) (node (node (lf 13624369291) (lf 13087637548) (lf 13624369291) (lf 13624369291)) (node (lf 11745452199) (lf 136347495596072) (lf 11745452199) (lf 11745452199)) (node (lf 14430134423) (lf 1004384089891045384) (lf 14430134423) (lf 14430134423)) (node (lf 16980599027) (lf 8707610877302113878028) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013707411) (lf 6715389541134645952528) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 9150593961442522431532) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 1004411578487455764) (lf 1827031) (lf 1827031)) (node (lf 17248952513) (lf 7453313359374526644262) (lf 17248952513) (lf 17248952513))) (node (node (lf 15944730714125) (lf 6715425576528734748700) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806492703664705601592) (lf 12214501430) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7181262891) (lf 108864469516348) (lf 7181262891) (lf 7181262891)) (node (lf 3424565) (lf 1044950569250865212) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9463472261) (lf 3408241) (lf 9463472261) (lf 9463472261)) (node (lf 100067236438150) (lf 819754091852234792) (lf 100067236438150) (lf 100067236438150)) (node (lf 16040714383) (lf 16912449620) (lf 16040714383) (lf 16040714383)) (node (lf 16980533429) (lf 765686707470549000) (lf 16980533429) (lf 16980533429))) (node (node (lf 95118293082253) (lf 13087752250) (lf 95118293082253) (lf 95118293082253)) (node (lf 131954281660588) (lf 7379508371979579588652) (lf 131954281660588) (lf 131954281660588)) (node (lf 51133398278219) (lf 1044940126038065160) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599005) (lf 8560172032700990390284) (lf 16980599005) (lf 16980599005))) (node (node (lf 83418980840616371454885892) (lf 102264245534736) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711622839) (lf 136351119769646) (lf 16711622839) (lf 16711622839)) (node (lf 942187) (lf 860288695038050342) (lf 942187) (lf 942187)) (node (lf 3178765) (lf 909820588183748650) (lf 3178765) (lf 3178765))) (node (node (lf 720662262378037388) (lf 8264961085922410414108) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953868501719538221060) (lf 109963645616186) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13429734148749317144620) (lf 1004418178778546244) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3522881))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 1135007169977434152) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080987069697294480) (lf 981897974504915022) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16577880279) (lf 8707691939896383438856) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 113262784577614) (lf 11745222795) (lf 11745222795)) (node (lf 102816619585683) (lf 837764094328520748) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675162) (lf 122604942229516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 909407) (lf 7231925398996240449556) (lf 909407) (lf 909407))) (node (node (lf 1761431) (lf 9298122862643030704144) (lf 1761431) (lf 1761431)) (node (lf 35738222026805) (lf 8265006135112823734324) (lf 35738222026805) (lf 35738222026805)) (node (lf 6912794663) (lf 105014769451050) (lf 6912794663) (lf 6912794663)) (node (lf 3440925) (lf 8117513246216660074546) (lf 3440925) (lf 3440925))) (node (node (lf 1319063) (lf 9298023790048298139676) (lf 1319063) (lf 1319063)) (node (lf 118211393167559) (lf 109964048269376) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194347) (lf 1044957722384859206) (lf 16175194347) (lf 16175194347)) (lf 3539273))) (node (node (node (lf 9731907719) (lf 85766403588124) (lf 9731907719) (lf 9731907719)) (node (lf 1351112876580225036) (lf 963880277192015912) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1089990970752647314) (lf 9298276023513268551766) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130745) (lf 8560199052099731406856) (lf 16712130745) (lf 16712130745))) (node (node (lf 1187983) (lf 7895909104260166680592) (lf 1187983) (lf 1187983)) (node (lf 1482931) (lf 11543412780) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441861148) (lf 860278798225293332) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658067569) (lf 7305793440084505690132) (lf 8658067569) (lf 8658067569))) (node (node (lf 828750302433935496) (lf 1134992876326158364) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 68723570810909) (lf 1008905279020630068) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642341) (lf 1004418177570586674) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244331) (lf 8707746009480191049784) (lf 3244331) (lf 3244331))) (node (node (lf 4362346525) (lf 1008892084881096732) (lf 4362346525) (lf 4362346525)) (node (lf 15638012103) (lf 8855401031261475225664) (lf 15638012103) (lf 15638012103)) (node (lf 1657395039200723048) (lf 1044957723861254236) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 1597575) (lf 1597575)) (node (lf 1409156) (lf 11543085096) (lf 1409156) (lf 1409156)) (node (lf 981897982089117834) (lf 9298167929425630068808) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7718199347) (lf 666607515668217864) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944059559947) (lf 927848737299611694) (lf 15944059559947) (lf 15944059559947)) (node (lf 8781505959233624260750) (lf 1080987063388209192) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101255881) (lf 1004400582565707784) (lf 15101255881) (lf 15101255881)) (node (lf 16846315739) (lf 7231925394598193938444) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013756563) (lf 9150359758868735950864) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558569) (lf 6863008546213539004462) (lf 35737953558569) (lf 35737953558569)) (node (lf 1585320401457348640) (lf 1004418175557320724) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195139) (lf 1044926379994873894) (lf 3195139) (lf 3195139))) (node (node (lf 33537050976269) (lf 98966515908636) (lf 33537050976269) (lf 33537050976269)) (node (lf 17248559289) (lf 9150512902146787754038) (lf 17248559289) (lf 17248559289)) (node (lf 15906726059) (lf 122610311200828) (lf 15906726059) (lf 15906726059)) (node (lf 3424567) (lf 7453376426261984362564) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1155205) (lf 3506545) (lf 1155205) (lf 1155205)) (node (lf 1035927981531652230) (lf 12080021544) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893181585) (lf 136353804124246) (lf 13893181585) (lf 13893181585)) (node (lf 16644980916) (lf 8707628889501600137224) (lf 16644980916) (lf 16644980916))) (node (node (lf 774698310208405636) (lf 1008916280780783688) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 7896017206044386557996) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 1004384090159480844) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224653533) (lf 8707809035685718540300) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537312389) (lf 9298023783451228373008) (lf 10537312389) (lf 10537312389)) (node (lf 16711688377) (lf 100067638165556) (lf 16711688377) (lf 16711688377)) (node (lf 1892547) (lf 882796792805621798) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 8560172049193664806954) (lf 3375377) (lf 3375377))) (node (node (lf 990878240020267148) (lf 7379535384781250838556) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13423386818) (lf 117660227125306) (lf 13423386818) (lf 13423386818)) (node (lf 139104396091627) (lf 1044942872669577284) (lf 139104396091627) (lf 139104396091627)) (lf 3227973))) (node (node (node (lf 13355835527) (lf 3506557) (lf 13355835527) (lf 13355835527)) (node (lf 129204361732267) (lf 1116994970222805032) (lf 129204361732267) (lf 129204361732267)) (node (lf 63227757764691) (lf 9298167932724164952142) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577650871) (lf 945830694041911304) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892968591) (lf 1080977173353726030) (lf 13892968591) (lf 13892968591)) (node (lf 1089971177462849682) (lf 7379562415175108132908) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 53332555817045) (lf 891789698409218060) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105583) (lf 828743699323617300) (lf 2105583) (lf 2105583))) (node (node (lf 10134659209) (lf 9298239956233342550032) (lf 10134659209) (lf 10134659209)) (node (lf 33539064504349) (lf 8265042163909842763828) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638257831) (lf 1004410480452206634) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 8707854092572713254962) (lf 3359007) (lf 3359007))) (node (node (lf 1269911) (lf 8855337961075482624028) (lf 1269911) (lf 1269911)) (node (lf 7896134315035445444742) (lf 9298059838636526469184) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943823) (lf 990902975072010314) (lf 16040943823) (lf 16040943823)) (lf 3260747))) (node (node (node (lf 13490069641) (lf 107214061027368) (lf 13490069641) (lf 13490069641)) (node (lf 11611234445) (lf 1135017065582231592) (lf 11611234445) (lf 11611234445)) (node (lf 46734814781461) (lf 9298276025712291807322) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712016057) (lf 6272559594774731063308) (lf 16712016057) (lf 16712016057))) (node (node (lf 1187981) (lf 9297861653864642740240) (lf 1187981) (lf 1187981)) (node (lf 1482901) (lf 131952938975276) (lf 1482901) (lf 1482901)) (node (lf 139103322218653) (lf 1004396185324437524) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034785) (lf 7748524305053594992660) (lf 8658034785) (lf 8658034785))) (node (node (lf 3959644179) (lf 7084324429206577840156) (lf 3959644179) (lf 3959644179)) (node (lf 532543) (lf 9150422830154240180278) (lf 532543) (lf 532543)) (node (lf 62129453998121) (lf 1062954527366152242) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391789) (lf 8560235107285029503032) (lf 3391789) (lf 3391789))) (node (node (lf 6510092321) (lf 9150548916650155622428) (lf 6510092321) (lf 6510092321)) (node (lf 128106595147913) (lf 9150666030031676768320) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194349) (lf 1062977062656868447) (lf 16175194349) (lf 16175194349)) (lf 3359067))))) (node (node (node (node (node (lf 155653) (lf 3178845) (lf 155653) (lf 155653)) (node (lf 1319057) (lf 9150593952646429409308) (lf 1319057) (lf 1319057)) (node (lf 15638012041) (lf 123158724870216) (lf 15638012041) (lf 15638012041)) (node (lf 16175177961) (lf 6567671468958578475016) (lf 16175177961) (lf 16175177961))) (node (node (lf 5033517067) (lf 109964249595944) (lf 5033517067) (lf 5033517067)) (node (lf 15906218125) (lf 16107044904) (lf 15906218125) (lf 15906218125)) (node (lf 65426781003799) (lf 122606687084582) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056315) (lf 7453151215494289850380) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 864770297587630096) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 1008900880974118956) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 81368088805396) (lf 1826911) (lf 1826911)) (node (lf 17249050873) (lf 765703200144965670) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698127515) (lf 8264916049926136627228) (lf 14698127515) (lf 14698127515)) (node (lf 1564859) (lf 864791189650931766) (lf 1564859) (lf 1564859)) (node (lf 1117024664621465800) (lf 1004418177973239864) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3506479) (lf 990899676335603772) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (node (lf 30239724199943) (lf 819750793317302312) (lf 30239724199943) (lf 30239724199943)) (node (lf 12322920488879339945998) (lf 123159127523406) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880275) (lf 8707529810309797806088) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887652990688889487364) (lf 13087703092) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174817455) (lf 6641611587432091074604) (lf 16174817455) (lf 16174817455)) (node (lf 2040023) (lf 882780300131205128) (lf 2040023) (lf 2040023)) (node (lf 68726792364093) (lf 8560117989505461846028) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 29139004465171) (lf 98965710602256) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524279119913) (lf 105564793733166) (lf 66524279119913) (lf 66524279119913)) (node (lf 17248821469) (lf 1044957719029415956) (lf 17248821469) (lf 17248821469)) (node (lf 3318163) (lf 7231925411090868355114) (lf 3318163) (lf 3318163))) (node (node (lf 85837127537679366701088780) (lf 8264952078723155656732) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 614467) (lf 7379562422871689527354) (lf 614467) (lf 614467)) (node (lf 9224444023324234301610) (lf 129757338239036) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326269) (lf 8560280149878373056580) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (node (lf 1333096278779019272) (lf 837769590141796392) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 15101141137) (lf 138553095848026) (lf 15101141137) (lf 15101141137)) (node (lf 8121147447) (lf 828737102253850632) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154255887) (lf 14362001443) (lf 3154255887) (lf 3154255887)) (node (lf 92487031301390908245950482) (lf 100067101294636) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733373595) (lf 1004396184787566604) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 747678906030800916) (lf 1056879) (lf 1056879))) (node (node (lf 3691175955) (lf 117657408552976) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550600218) (lf 837768492375031860) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315726437) (lf 990883183862710310) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 828760191998033970) (lf 3178773) (lf 3178773))) (node (node (lf 778273) (lf 9297996768450533867548) (lf 778273) (lf 778273)) (node (lf 47834058006599) (lf 1135009369000935482) (lf 47834058006599) (lf 47834058006599)) (node (lf 138554573168812) (lf 909835982755938374) (lf 138554573168812) (lf 138554573168812)) (lf 3211591))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (node (lf 1053944578930204810) (lf 105558753935400) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 102157552558725185994768402) (lf 1117012562409111636) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1693423836756623416) (lf 8117450172732132589576) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10035172900632860393480) (lf 702640709391581200) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339638579221) (lf 9298023798844391161900) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725718605853) (lf 990868890211549196) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 8560117993903508357140) (lf 2056383) (lf 2056383))) (node (node (lf 1319061) (lf 864776894657396764) (lf 1319061) (lf 1319061)) (node (lf 35738221977645) (lf 117659824472116) (lf 35738221977645) (lf 35738221977645)) (node (lf 15503777959) (lf 1004403883919212594) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 1044936275599523896) (lf 3211559) (lf 3211559))) (node (node (lf 1564823) (lf 117658213859356) (lf 1564823) (lf 1564823)) (node (lf 57729259987013) (lf 123158187999296) (lf 57729259987013) (lf 57729259987013)) (node (lf 8855513644349823500462) (lf 990907373118521426) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3457359)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15101075617) (lf 9298275991627431346204) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519692063694914) (lf 1008916274136907848) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 17248952553) (lf 7305541231908302716936) (lf 17248952553) (lf 17248952553))) (node (node (lf 13624254603) (lf 123158389325864) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594852390) (lf 1117005965339246632) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12618104422856248573974) (lf 630578720997998600) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615675) (lf 6789149493632830849036) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570453523) (lf 1116971880478474256) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 8265105209906579554348) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 882786897200971796) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 8117369124431514189862) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698373275) (lf 6862972507520915324956) (lf 14698373275) (lf 14698373275)) (node (lf 35738222010401) (lf 109963377180726) (lf 35738222010401) (lf 35738222010401)) (node (lf 136355549880520) (lf 107764957872188) (lf 136355549880520) (lf 136355549880520)) (node (lf 3227955) (lf 1062958370958917692) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1409392645) (lf 3342701) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360903) (lf 1008901980485435432) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893197967) (lf 15033172052) (lf 13893197967) (lf 13893197967)) (node (lf 16309182643) (lf 8117315064743311228936) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321394720907) (lf 1008913531129298998) (lf 86321394720907) (lf 86321394720907)) (node (lf 16174653585) (lf 6715425585324827770924) (lf 16174653585) (lf 16174653585)) (node (lf 2040009) (lf 1004418174752014344) (lf 2040009) (lf 2040009)) (node (lf 14020088513050138345532) (lf 1044912086343712780) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10182981046450943836164) (lf 100065222246416) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136901614297269) (lf 117659421818926) (lf 136901614297269) (lf 136901614297269)) (node (lf 876645) (lf 1004396186532397094) (lf 876645) (lf 876645)) (node (lf 3227913) (lf 8707691958588081111082) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736230924) (lf 7084369465202851627036) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663171) (lf 8855301948771138011194) (lf 1663171) (lf 1663171)) (node (lf 68727060930605) (lf 909834883244310596) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440961) (lf 8560235114981610897478) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764803079) (lf 3539321) (lf 4764803079) (lf 4764803079)) (node (lf 32438747504683) (lf 100061195714600) (lf 32438747504683) (lf 32438747504683)) (node (lf 123159128375440) (lf 136355548954736) (lf 123159128375440) (lf 123159128375440)) (node (lf 16712130791) (lf 7748461248061741924360) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956871) (lf 15033983072) (lf 9731956871) (lf 9731956871)) (node (lf 133602945179827) (lf 9297978762848117375020) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003407790235) (lf 828739303625916428) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007711) (lf 7453250299084138692628) (lf 1007711) (lf 1007711))) (node (node (lf 1237139) (lf 138548129792016) (lf 1237139) (lf 1237139)) (node (lf 1126004372998078618) (lf 7379562419573154644020) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7986815079) (lf 860285396771553322) (lf 7986815079) (lf 7986815079)) (node (lf 3326229) (lf 8560172053591711318066) (lf 3326229) (lf 3326229))) (node (node (lf 188431) (lf 8265006121918684200988) (lf 188431) (lf 188431)) (node (lf 98531217785703672605851654) (lf 9298167921729048674362) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211023) (lf 990900776048754758) (lf 7584211023) (lf 7584211023)) (lf 3424585))) (node (node (node (lf 79791760605864921497911300) (lf 107212047712272) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59927477723179) (lf 1135012667535654952) (lf 59927477723179) (lf 59927477723179)) (node (lf 1089990970954113218) (lf 1135043453861691476) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2040055) (lf 7748524298456525225992) (lf 2040055) (lf 2040055))) (node (node (lf 1224996691971784712) (lf 7379400270195359711248) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12416622771) (lf 9150485875051465343020) (lf 12416622771) (lf 12416622771)) (node (lf 68725718556701) (lf 1044957718492545036) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958079) (lf 909808493555843092) (lf 1958079) (lf 1958079))) (node (node (lf 1319049) (lf 1008892084880736284) (lf 1319049) (lf 1319049)) (node (lf 68723839311917) (lf 136351522422836) (lf 68723839311917) (lf 68723839311917)) (node (lf 62129454243913) (lf 1004410480989077554) (lf 62129454243913) (lf 62129454243913)) (node (lf 3506473) (lf 7748515317645549535288) (lf 3506473) (lf 3506473))) (node (node (lf 8191210140627507527822) (lf 136349911810076) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1477237857281687560) (lf 9150512907644345892928) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 13577380161132323242088) (lf 1062964968028889170) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3195219)))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 1597573) (lf 1597573)) (node (lf 12148121733) (lf 837764092583575592) (lf 12148121733) (lf 12148121733)) (node (lf 129207314800843) (lf 8265123239698251857992) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990771) (lf 8559919828922833928200) (lf 1990771) (lf 1990771))) (node (node (lf 13624500363) (lf 1116987273641295907) (lf 13624500363) (lf 13624500363)) (node (lf 11745452175) (lf 138546787287080) (lf 11745452175) (lf 11745452175)) (node (lf 16577650887) (lf 1004393985495842824) (lf 16577650887) (lf 16577650887)) (node (lf 16980599019) (lf 6789167508031340363788) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161191059) (lf 7379472327789397770256) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558581) (lf 9298167914032467279916) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827023) (lf 909808494965243924) (lf 1827023) (lf 1827023)) (node (lf 17248821441) (lf 8707691956389057855526) (lf 17248821441) (lf 17248821441))) (node (node (lf 33537051025421) (lf 6862999529118679597084) (lf 33537051025421) (lf 33537051025421)) (node (lf 96718788228421268288241696) (lf 123157516910646) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040960235) (lf 122608834625596) (lf 16040960235) (lf 16040960235)) (node (lf 3473717) (lf 1062964968028782652) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1122437) (lf 3441009) (lf 1122437) (lf 1122437)) (node (lf 126456052433063) (lf 837768490630152232) (lf 126456052433063) (lf 126456052433063)) (node (lf 8781650092016033906830) (lf 119861129461846) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980582581) (lf 7231889363602151653384) (lf 16980582581) (lf 16980582581))) (node (node (lf 95118293049477) (lf 13087801408) (lf 95118293049477) (lf 95118293049477)) (node (lf 131953073684624) (lf 98967589650476) (lf 131953073684624) (lf 131953073684624)) (node (lf 67626206978123) (lf 1044909887320743944) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067180253) (lf 8707745985290935238668) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10182981059645553156100) (lf 105562780467216) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12953526453) (lf 9150593962542034059310) (lf 12953526453) (lf 12953526453)) (node (lf 106994141370981130044981282) (lf 1004403883113906214) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 945849385739583530) (lf 3244301) (lf 3244301))) (node (node (lf 8117288054694580748428) (lf 9150404801462079504412) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953940559313576148996) (lf 8265042167208377647162) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13429788193594314407980) (lf 990899676537126980) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3547567))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 864793387331960872) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131956429357200) (lf 1008919572671791182) (lf 131956429357200) (lf 131956429357200)) (node (lf 16577880247) (lf 882780298319200264) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706443) (lf 963883583041880142) (lf 13892706443) (lf 13892706443)) (node (lf 133603213631667) (lf 8264979109117012951084) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029609626) (lf 882810539720867852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138689183988937637950) (lf 7453286327881157722132) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159251) (lf 8855446040869469945872) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026797) (lf 8855301945472603127860) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040927463) (lf 122606955495466) (lf 16040927463) (lf 16040927463)) (node (lf 3473693) (lf 8560235103986494619698) (lf 3473693) (lf 3473693))) (node (node (lf 1319055) (lf 109961632350236) (lf 1319055) (lf 1319055)) (node (lf 127008023109831) (lf 900825484228100160) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194343) (lf 1062958370959122502) (lf 16175194343) (lf 16175194343)) (lf 3162443))) (node (node (node (lf 13490004103) (lf 107212853018652) (lf 13490004103) (lf 13490004103)) (node (lf 1417387) (lf 1008916274136809512) (lf 1417387) (lf 1417387)) (node (lf 8929206034056095482002) (lf 8855446081551400173658) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018089) (lf 8117513223126915891208) (lf 17249018089) (lf 17249018089))) (node (node (lf 9731940489) (lf 8043483056850111528976) (lf 9731940489) (lf 9731940489)) (node (lf 12148170901) (lf 117659287601196) (lf 12148170901) (lf 12148170901)) (node (lf 139103322218715) (lf 747678908379611156) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067553) (lf 8117450179329202356244) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269787) (lf 6641602571436743295004) (lf 1269787) (lf 1269787)) (node (lf 68723570745373) (lf 1135006070466052148) (lf 68723570745373) (lf 68723570745373)) (node (lf 62129454227497) (lf 1004423675128807474) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260715) (lf 8560181064089500958776) (lf 3260715) (lf 3260715))) (node (node (lf 6509830173) (lf 1116978477548601372) (lf 6509830173) (lf 6509830173)) (node (lf 13490512009) (lf 8855446067257749012544) (lf 13490512009) (lf 13490512009)) (node (lf 1657395039200706664) (lf 1062970465587028060) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3408215)))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 1204363) (lf 1204363)) (node (lf 1474692) (lf 94563637493800) (lf 1474692) (lf 1474692)) (node (lf 1053955576127045770) (lf 9298276015816687157320) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2023667) (lf 7231790284410349322248) (lf 2023667) (lf 2023667))) (node (node (lf 15944059559941) (lf 1080971124630487086) (lf 15944059559941) (lf 15944059559941)) (node (lf 12953444525) (lf 1117015860944044072) (lf 12953444525) (lf 12953444525)) (node (lf 16711950551) (lf 860288693024784392) (lf 16711950551) (lf 16711950551)) (node (lf 16846315707) (lf 7748434228663000907788) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161240211) (lf 9297933711458680799248) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 7084369475098456277038) (lf 66524816023607) (lf 66524816023607)) (node (lf 12987084341976450695200) (lf 990873288258060308) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3219847) (lf 1062940778772791334) (lf 3219847) (lf 3219847))) (node (node (lf 51129237020685) (lf 7600869292068403839004) (lf 51129237020685) (lf 51129237020685)) (node (lf 1153027620231119008) (lf 1116992771199762486) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943819) (lf 127550328660028) (lf 16040943819) (lf 16040943819)) (node (lf 3473719) (lf 7748524331441874059332) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221601413) (lf 3539313) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174537) (lf 98961684070440) (lf 31338833174537) (lf 31338833174537)) (node (lf 16175079631) (lf 138552827412566) (lf 16175079631) (lf 16175079631)) (node (lf 16913416372) (lf 6789203534629336137736) (lf 16913416372) (lf 16913416372))) (node (node (lf 774704907479523466) (lf 1135017070347386952) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 32439284441139) (lf 8264952087519248678956) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733439179) (lf 860278797688422412) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980484317) (lf 8560280119092047478796) (lf 16980484317) (lf 16980484317))) (node (node (lf 12147990677) (lf 109960827043856) (lf 12147990677) (lf 12147990677)) (node (lf 1116998273120780468) (lf 819754093865517108) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990891) (lf 1004410480183771174) (lf 1990891) (lf 1990891)) (node (lf 3408145) (lf 8707746001783609655338) (lf 3408145) (lf 3408145))) (node (node (lf 990879889489035404) (lf 102265050841116) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 109964384813188) (lf 123157785346106) (lf 109964384813188) (lf 109964384813188)) (node (lf 139104396091565) (lf 1044957722250641476) (lf 139104396091565) (lf 139104396091565)) (lf 3260741))) (node (node (node (lf 11208417415) (lf 3539325) (lf 11208417415) (lf 11208417415)) (node (lf 129205167038635) (lf 1135009369000722472) (lf 129205167038635) (lf 129205167038635)) (node (lf 63228026200147) (lf 9298239990318203011150) (lf 63228026200147) (lf 63228026200147)) (node (lf 9150697582724241866934) (lf 990866690986704904) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7600842263877932630150) (lf 981902379597906006) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1089973376486105234) (lf 105564659515436) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 68725987057755) (lf 1004411577950584844) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105567) (lf 7231952420594004721684) (lf 2105567) (lf 2105567))) (node (node (lf 12416376981) (lf 9298275985030361579536) (lf 12416376981) (lf 12416376981)) (node (lf 68723570860085) (lf 8855337974269622157364) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040911047) (lf 1004418177033715754) (lf 16040911047) (lf 16040911047)) (node (lf 3440927) (lf 8707908135768241799218) (lf 3440927) (lf 3440927))) (node (node (lf 1269903) (lf 9150485866255372320796) (lf 1269903) (lf 1269903)) (node (lf 8486430125394151096454) (lf 113262583201856) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943791) (lf 1004423676739420234) (lf 16040943791) (lf 16040943791)) (lf 3293515))) (node (node (node (lf 900799099506311300) (lf 107214463729704) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15906218155) (lf 13825065000) (lf 15906218155) (lf 15906218155)) (node (lf 51132995510293) (lf 9150666047623862812768) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039993) (lf 6567707499954620760076) (lf 2039993) (lf 2039993))) (node (node (lf 1187977) (lf 774698303698042896) (lf 1187977) (lf 1187977)) (node (lf 1499191) (lf 136350985551916) (lf 1499191) (lf 1499191)) (node (lf 138553499295962) (lf 860285395295158292) (lf 138553499295962) (lf 138553499295962)) (node (lf 8658034753) (lf 8560181044298291658772) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107389979) (lf 7379472334386467536924) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 9297996782744185028662) (lf 516155) (lf 516155)) (node (lf 66527500509225) (lf 122607895019576) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457325) (lf 8560280143281303289912) (lf 3457325) (lf 3457325))) (node (node (lf 1319069) (lf 8265123215508996046876) (lf 1319069) (lf 1319069)) (node (lf 1646789) (lf 9298276011418640646208) (lf 1646789) (lf 1646789)) (node (lf 16175194345) (lf 1062977070374420584) (lf 16175194345) (lf 16175194345)) (lf 3391835))))) (node (node (node (node (node (lf 90119) (lf 3244381) (lf 90119) (lf 90119)) (node (lf 1581217) (lf 9298167905236374257692) (lf 1581217) (lf 1581217)) (node (lf 15638012041) (lf 131954818023496) (lf 15638012041) (lf 15638012041)) (node (lf 17248952557) (lf 6789032397843495747592) (lf 17248952557) (lf 17248952557))) (node (node (lf 9597722763) (lf 1597480) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 16643981352) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672326) (lf 107764958093380) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389615731) (lf 8559955859918876213260) (lf 8389615731) (lf 8389615731))) (node (node (lf 5570207763) (lf 9664004112) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669479) (lf 1080958476085788716) (lf 135802102669479) (lf 135802102669479)) (node (lf 794719) (lf 81370236289044) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 8560054953404329705510) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550627475) (lf 9150359765465805717532) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 8265006136212335362102) (lf 1564855) (lf 1564855)) (node (lf 136355549880550) (lf 990893079467360312) (lf 136355549880550) (lf 136355549880550)) (node (lf 3522863) (lf 1044942872669356092) (lf 3522863) (lf 3522863)))) (node (node (node (lf 872488965) (lf 3244397) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 837765192095219752) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322920488879339913230) (lf 136353267253326) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880243) (lf 6272640657369000624136) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887652997286160605194) (lf 900827140072210486) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 16174669969) (lf 7379481350381815316524) (lf 16174669969) (lf 16174669969)) (node (lf 16711950537) (lf 1004410478170505224) (lf 16711950537) (lf 16711950537)) (node (lf 14020102025499227553884) (lf 8707691942095406694412) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 46731190509587) (lf 810727103401459728) (lf 46731190509587) (lf 46731190509587)) (node (lf 66524816023593) (lf 9150449847353957941294) (lf 66524816023593) (lf 66524816023593)) (node (lf 2105569) (lf 1062930883168428052) (lf 2105569) (lf 2105569)) (node (lf 3326211) (lf 828755793951522858) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736280084) (lf 8855247889082935050268) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 680003) (lf 105565599039546) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 891820484734795844) (lf 1941613) (lf 1941613)) (node (lf 3350935) (lf 8707908145663846449220) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3449251) (lf 1006706695) (lf 1006706695)) (node (lf 10920940896786378440712) (lf 864791188308672552) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16174882961) (lf 131956428636256) (lf 16174882961) (lf 16174882961)) (node (lf 7986896951) (lf 7231952413996934955016) (lf 7986896951) (lf 7986896951))) (node (node (lf 5301739535) (lf 14362894422) (lf 5301739535) (lf 5301739535)) (node (lf 92487031319405306755432466) (lf 819749695819005996) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003407855819) (lf 860285394758287372) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056863) (lf 8707610881700160389140) (lf 1056863) (lf 1056863))) (node (node (lf 5838659603) (lf 119856431841296) (lf 5838659603) (lf 5838659603)) (node (lf 138001260044443) (lf 8264979113515059462196) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047258181) (lf 1004423674323501094) (lf 7047258181) (lf 7047258181)) (node (lf 3227925) (lf 7748461271151486107698) (lf 3227925) (lf 3227925))) (node (node (lf 221207) (lf 7379562406379015110684) (lf 221207) (lf 221207)) (node (lf 47834057990151) (lf 9298140900131284402234) (lf 47834057990151) (lf 47834057990151)) (node (lf 1957999) (lf 945864778902454335) (lf 1957999) (lf 1957999)) (lf 3227975))) (node (node (node (lf 22541129293831) (lf 3506559) (lf 22541129293831) (lf 22541129293831)) (node (lf 1053944579064422538) (lf 1008911876090232872) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 102158438002440724053245970) (lf 1080987063388209236) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1693419988264484920) (lf 8560172030501967134728) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10035172900632860393480) (lf 6641530507245635469328) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33538661834773) (lf 109962706092076) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725987057749) (lf 1004423672578670604) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023663) (lf 8707691946493453205524) (lf 2023663) (lf 2023663))) (node (node (lf 12416360585) (lf 900805692213231644) (lf 12416360585) (lf 12416360585)) (node (lf 35738221977629) (lf 119858847760436) (lf 35738221977629) (lf 35738221977629)) (node (lf 9076870068535266164902) (lf 122607492366386) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227943) (lf 1062950674377441336) (lf 3227943) (lf 3227943))) (node (node (lf 1826967) (lf 119857237147676) (lf 1826967) (lf 1826967)) (node (lf 40136939708425) (lf 131954281152576) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974385) (lf 1004423677276291154) (lf 1974385) (lf 1974385)) (lf 3490127)))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 783720896249823272) (lf 319523) (lf 319523)) (node (lf 12175256455500754599946) (lf 1080973869248577608) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17248952553) (lf 7453115184498247565320) (lf 17248952553) (lf 17248952553))) (node (node (lf 13624270987) (lf 131954482479144) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 123151745450024) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430134471) (lf 1004379691844468744) (lf 14430134471) (lf 14430134471)) (node (lf 8255332411) (lf 747674507984289804) (lf 8255332411) (lf 8255332411))) (node (node (lf 10134659219) (lf 1134986279256391696) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 9150548925446248644652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 1004410478975811604) (lf 1843423) (lf 1843423)) (node (lf 17249018049) (lf 828753594928267302) (lf 17249018049) (lf 17249018049))) (node (node (lf 8043618171440365453450) (lf 7084333436405832597532) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 70922862567481) (lf 900819986669961270) (lf 70922862567481) (lf 70922862567481)) (node (lf 7315742795) (lf 107758515421244) (lf 7315742795) (lf 7315742795)) (node (lf 3277107) (lf 1044946171204288572) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 1116988373152940072) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040714439) (lf 16107044948) (lf 16040714439) (lf 16040714439)) (node (lf 16980582643) (lf 8707610875103090622472) (lf 16980582643) (lf 16980582643))) (node (node (lf 95118293049483) (lf 1080971125167358006) (lf 95118293049483) (lf 95118293049483)) (node (lf 16174817425) (lf 6862999537914772619308) (lf 16174817425) (lf 16174817425)) (node (lf 136354475983048) (lf 990866691188293640) (lf 136354475983048) (lf 136354475983048)) (node (lf 14020102025498287898684) (lf 7305793435686459179020) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 10182981059645553156114) (lf 9150404794865009737744) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12953526455) (lf 123156980039726) (lf 12953526455) (lf 12953526455)) (node (lf 876647) (lf 860285396503117862) (lf 876647) (lf 876647)) (node (lf 3260681) (lf 882798990016872490) (lf 3260681) (lf 3260681))) (node (node (lf 121506572230805) (lf 7379517370382741323804) (lf 121506572230805) (lf 121506572230805)) (node (lf 1728707) (lf 9150449853951027707962) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314408036) (lf 1004413780731969604) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473729) (lf 8560280150977884684358) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (node (lf 90067113590792198824411146) (lf 1008906378532012072) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131955221397648) (lf 138554572243056) (lf 131955221397648) (lf 131955221397648)) (node (lf 16712130775) (lf 8117396129536604045320) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745239183) (lf 16107724912) (lf 11745239183) (lf 11745239183)) (node (lf 102816485367955) (lf 7084387488397454164012) (lf 102816485367955) (lf 102816485367955)) (node (lf 9224371956933029675210) (lf 1004403881369075724) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974959) (lf 8560054943508725055508) (lf 974959) (lf 974959))) (node (node (lf 1237127) (lf 9298086833846011674640) (lf 1237127) (lf 1237127)) (node (lf 1126004372998013082) (lf 105565196386356) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7047274567) (lf 1004400584847409194) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 8707746006181656166450) (lf 3375389) (lf 3375389))) (node (node (lf 86441664369572614215221262) (lf 8855301932278463594524) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821732469624815622) (lf 9298239979323086733370) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584210991) (lf 1004423676470984774) (lf 7584210991) (lf 7584210991)) (lf 3457353))) (node (node (node (lf 9740205152082650513412) (lf 13087408144) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59926403964941) (lf 13422362664) (lf 59926403964941) (lf 59926403964941)) (node (lf 981902380672499858) (lf 8855446079352376918102) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130745) (lf 8117459179931387346952) (lf 16712130745) (lf 16712130745))) (node (node (lf 1224996691971768328) (lf 85771570872336) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12416622771) (lf 9298059827641410191404) (lf 12416622771) (lf 12416622771)) (node (lf 12839492374438441861204) (lf 1062926485121916940) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445859000902036996286) (lf 1044916484390223892) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1515681) (lf 1080949679992406044) (lf 1515681) (lf 1515681)) (node (lf 68723839311901) (lf 138550545711156) (lf 68723839311901) (lf 68723839311901)) (node (lf 62129454243881) (lf 891817741525762098) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522857) (lf 8117450199120411656248) (lf 3522857) (lf 3522857))) (node (node (lf 1318945) (lf 138548935098396) (lf 1318945) (lf 1318945)) (node (lf 1477237857281671176) (lf 1116998268757901376) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1657386792662171752) (lf 1062972121699680338) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3277139)))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (node (lf 12081004676) (lf 864785690750451752) (lf 12081004676) (lf 12081004676)) (node (lf 129206509461643) (lf 8855446071655795523656) (lf 129206509461643) (lf 129206509461643)) (node (lf 7986896947) (lf 8707493781512778776584) (lf 7986896947) (lf 7986896947))) (node (node (lf 7453250302387237781643) (lf 837765192699297838) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040452267) (lf 1008923970718318632) (lf 16040452267) (lf 16040452267)) (node (lf 14430036119) (lf 860280996443275272) (lf 14430036119) (lf 14430036119)) (node (lf 16980599003) (lf 7231889365801174908940) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013723795) (lf 94567664025616) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813353) (lf 9298276000423524368428) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843297) (lf 1004413777510744084) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 882796790993616934) (lf 3162371) (lf 3162371))) (node (node (lf 18143888187405) (lf 7084360458003596869660) (lf 18143888187405) (lf 18143888187405)) (node (lf 11806492703664705601568) (lf 131953610063926) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846266603) (lf 122609640030268) (lf 16846266603) (lf 16846266603)) (node (lf 3506485) (lf 1044956066809086012) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 13221568645) (lf 13221568645)) (node (lf 126455515504774) (lf 864790088797028392) (lf 126455515504774) (lf 126455515504774)) (node (lf 15101190345) (lf 123159664394326) (lf 15101190345) (lf 15101190345)) (node (lf 16913465586) (lf 7305676339897124077576) (lf 16913465586) (lf 16913465586))) (node (node (lf 6346382602072256233604) (lf 13423370312) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131954281660560) (lf 7600869300864496861228) (lf 131954281660560) (lf 131954281660560)) (node (lf 67626072694859) (lf 1044957718224109576) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249050861) (lf 8560181039900245147660) (lf 17249050861) (lf 17249050861))) (node (node (lf 10537312403) (lf 8265006115321614434320) (lf 10537312403) (lf 10537312403)) (node (lf 136902151184565) (lf 6863008549512073887796) (lf 136902151184565) (lf 136902151184565)) (node (lf 1925351) (lf 105014501015590) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 1044928579018129450) (lf 3293453) (lf 3293453))) (node (node (lf 990879889489084564) (lf 9297978754052024352796) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 97926681115941660810297348) (lf 9298059835337991585850) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13429788191944845590572) (lf 1004423676336767044) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3178821))) (node (node (node (lf 13355786375) (lf 3441021) (lf 13355786375) (lf 13355786375)) (node (lf 102816082665643) (lf 12482723880) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728595) (lf 8265105228598277226574) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 891787497708158984) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222791) (lf 981897981551394894) (lf 11745222791) (lf 11745222791)) (node (lf 837769598330101906) (lf 9150422824656682041388) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 9224371956382669815962) (lf 882782499154460684) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 8117369114535909539860) (lf 2105595) (lf 2105595))) (node (node (lf 12282159239) (lf 9150593946049359642640) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026781) (lf 9298023803242437673012) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577798375) (lf 882810541734133802) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 8707809056576439468082) (lf 3490077) (lf 3490077))) (node (node (lf 1564833) (lf 900805693018800156) (lf 1564833) (lf 1564833)) (node (lf 127007486173319) (lf 8855337980866691924032) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175194319) (lf 1062972120894373958) (lf 16175194319) (lf 16175194319)) (lf 3195211))) (node (node (node (lf 9731907717) (lf 900827138327379996) (lf 9731907717) (lf 9731907717)) (node (lf 11611234445) (lf 1080973869248479272) (lf 11611234445) (lf 11611234445)) (node (lf 51132995625029) (lf 9150593986731289870426) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105593) (lf 8560280116893024223240) (lf 2105593) (lf 2105593))) (node (node (lf 9731940489) (lf 8264843985735028801552) (lf 9731940489) (lf 9731940489)) (node (lf 12416622741) (lf 119858310889516) (lf 12416622741) (lf 12416622741)) (node (lf 123709890977949) (lf 1004393986301149204) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067521) (lf 8560172037099036901396) (lf 8658067521) (lf 8658067521))) (node (node (lf 3959660571) (lf 6715389547731715719196) (lf 3959660571) (lf 3959660571)) (node (lf 95509714816837451367415836) (lf 7084387493895012302902) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 66528037642313) (lf 1044940128856637490) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309867) (lf 8560199078488010473528) (lf 3309867) (lf 3309867))) (node (node (lf 4362346513) (lf 1134992876326518812) (lf 4362346513) (lf 4362346513)) (node (lf 15638012103) (lf 9150593972437638709312) (lf 15638012103) (lf 15638012103)) (node (lf 132507192107241) (lf 1062972122370768988) (lf 132507192107241) (lf 132507192107241)) (lf 3424599)))) (node (node (node (node (lf 1597579) (lf 3228003) (lf 1597579) (lf 1597579)) (node (lf 12081004676) (lf 963864884028997672) (lf 12081004676) (lf 12081004676)) (node (lf 1053962173196812426) (lf 13825114190) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2056435) (lf 7305577260705321746440) (lf 2056435) (lf 2056435))) (node (node (lf 24740957921293) (lf 900827139937992756) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745468561) (lf 1135030259721961512) (lf 11745468561) (lf 11745468561)) (node (lf 1843415) (lf 105012487749640) (lf 1843415) (lf 1843415)) (node (lf 16846250203) (lf 828739301277106188) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161436819) (lf 95667175669776) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136297) (lf 9150404811357684154414) (lf 66524279136297) (lf 66524279136297)) (node (lf 12987084341976450695200) (lf 1004423673115541524) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227907) (lf 8560172046994641551398) (lf 3227907) (lf 3227907))) (node (node (lf 51131384569877) (lf 810733700471226396) (lf 51131384569877) (lf 51131384569877)) (node (lf 1597507) (lf 8855401025763917086774) (lf 1597507) (lf 1597507)) (node (lf 16846250187) (lf 127556167467068) (lf 16846250187) (lf 16846250187)) (node (lf 3359035) (lf 8117459212916736180292) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1220741) (lf 3252619) (lf 1220741) (lf 1220741)) (node (lf 57728185999399) (lf 1008905279020367912) (lf 57728185999399) (lf 57728185999399)) (node (lf 15101190289) (lf 123159932829786) (lf 15101190289) (lf 15101190289)) (node (lf 16913465524) (lf 801715504489578504) (lf 16913465524) (lf 16913465524))) (node (node (lf 774704907479523460) (lf 13826023502) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 63225878437907) (lf 9297969755648862617644) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003542139091) (lf 747674510333100044) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606910172) (lf 8707908114877520871436) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12147925125) (lf 7896107262643771342864) (lf 12147925125) (lf 12147925125)) (node (lf 1531963) (lf 7084387492795500675124) (lf 1531963) (lf 1531963)) (node (lf 1925315) (lf 1004411579695415334) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 8560181056392919564330) (lf 3457297) (lf 3457297))) (node (node (lf 270363) (lf 8264979100320919928860) (lf 270363) (lf 270363)) (node (lf 109964384813188) (lf 131953878499386) (lf 109964384813188) (lf 109964384813188)) (node (lf 138554573168874) (lf 1062957277017636932) (lf 138554573168874) (lf 138554573168874)) (lf 3293509))) (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (node (lf 837765199746654346) (lf 900825483422728232) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 50033483997203) (lf 1008923970718318676) (lf 50033483997203) (lf 50033483997203)) (node (lf 2039929) (lf 1044909887320457224) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 1080987068958376032) (lf 1187857) (lf 1187857)) (node (lf 1089973376620322962) (lf 864785692092792876) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 53332555816989) (lf 909804096918732812) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056439) (lf 7305739396888977145876) (lf 2056439) (lf 2056439))) (node (node (lf 1237141) (lf 810733698323644444) (lf 1237141) (lf 1237141)) (node (lf 33539064438813) (lf 9298059832039456702516) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040911015) (lf 1004423674591936554) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 882806686598266936) (lf 3490079) (lf 3490079))) (node (node (lf 1564827) (lf 9298059818845317169180) (lf 1564827) (lf 1564827)) (node (lf 8486466154191170060422) (lf 12885590080) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911055) (lf 1044946171204460618) (lf 16040911055) (lf 16040911055)) (lf 3342667))) (node (node (node (lf 1138699) (lf 107214597963816) (lf 1138699) (lf 1138699)) (node (lf 1417357) (lf 688168) (lf 1417357) (lf 1417357)) (node (lf 1531274456545771588) (lf 9298240000213807661152) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 17249018089) (lf 6789068428839538032652) (lf 17249018089) (lf 17249018089))) (node (node (lf 1319057) (lf 810727101253877776) (lf 1319057) (lf 1319057)) (node (lf 31339772796967) (lf 138550008840236) (lf 31339772796967) (lf 31339772796967)) (node (lf 123160135155868) (lf 1004400583371014164) (lf 123160135155868) (lf 123160135155868)) (node (lf 8657969249) (lf 8560280123490093989908) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361555) (lf 94568469331996) (lf 10537361555) (lf 10537361555)) (node (lf 516151) (lf 7379562420672666271798) (lf 516151) (lf 516151)) (node (lf 108807456308923179341512744) (lf 882810542673657912) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359023) (lf 8707908139066776682552) (lf 3359023) (lf 3359023))) (node (node (lf 10805813393) (lf 9150566931048665137180) (lf 10805813393) (lf 10805813393)) (node (lf 13490495625) (lf 13422461000) (lf 13490495625) (lf 13490495625)) (node (lf 16175194345) (lf 5460866824533992112136) (lf 16175194345) (lf 16175194345)) (lf 3440987))))) (node (node (node (node (node (lf 155655) (lf 3277149) (lf 155655) (lf 155655)) (node (lf 1843361) (lf 9150666010240467468316) (lf 1843361) (lf 1843361)) (node (lf 1663051) (lf 136352864600136) (lf 1663051) (lf 1663051)) (node (lf 17248952557) (lf 630578718649188360) (lf 17248952557) (lf 17248952557))) (node (node (lf 10403029131) (lf 113262784528424) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 16912449576) (lf 25841409253391) (lf 25841409253391)) (node (lf 12617996332616565440534) (lf 122608834625599) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389615723) (lf 8707529812508821061644) (lf 8389615723) (lf 8389615723))) (node (node (lf 3422740499) (lf 981863889644093456) (lf 3422740499) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 1116987273641623596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 122605479100436) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 8707628905994274553894) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698111123) (lf 9297933718055750565916) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 9150449851752004452406) (lf 1564847) (lf 1564847)) (node (lf 131957033582792) (lf 1044957721445335096) (lf 131957033582792) (lf 131957033582792)) (node (lf 3162419) (lf 1062957271447273532) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1409359877) (lf 3260781) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 864786790262095912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198023) (lf 14362001492) (lf 13893198023) (lf 13893198023)) (node (lf 16846315731) (lf 6789149491433807593480) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887652997285959254020) (lf 13087719478) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12953428113) (lf 783720898799976492) (lf 12953428113) (lf 12953428113)) (node (lf 1843401) (lf 891787499385962504) (lf 1843401) (lf 1843401)) (node (lf 14020102025499227553852) (lf 882782497342455820) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 46732801187861) (lf 9297969740255699828752) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288719541) (lf 109962840309806) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843361) (lf 1062972117538930708) (lf 1843361) (lf 1843361)) (node (lf 3178761) (lf 7453313361573549899818) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280076) (lf 9297969746852769595420) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 864793388674187322) (lf 1614019) (lf 1614019)) (node (lf 68727060930667) (lf 1004411581708681284) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375425) (lf 7748542346939895201862) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1543577607) (lf 3473785) (lf 1543577607) (lf 1543577607)) (node (lf 1333122668064743432) (lf 900819985864507432) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 16175079569) (lf 136354475212896) (lf 16175079569) (lf 16175079569)) (node (lf 7986667575) (lf 7305739390291907379208) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301985295) (lf 14630469667) (lf 5301985295) (lf 5301985295)) (node (lf 102816619602099) (lf 8264961094718503436332) (lf 102816619602099) (lf 102816619602099)) (node (lf 120410684874907) (lf 1004400582834143244) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007735) (lf 6789167512429386874900) (lf 1007735) (lf 1007735))) (node (node (lf 5838659591) (lf 123154966773776) (lf 5838659591) (lf 5838659591)) (node (lf 855786745484361882) (lf 8855274923874838855732) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315693637) (lf 1062954526560845862) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 8117396152626348228658) (lf 3277077) (lf 3277077))) (node (node (lf 221199) (lf 105563585773596) (lf 221199) (lf 221199)) (node (lf 98531217821735768226848834) (lf 8855446063959214129210) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584211051) (lf 945864779774967878) (lf 7584211051) (lf 7584211051)) (lf 3293511))) (node (node (node (lf 40134926016521) (lf 3539327) (lf 40134926016521) (lf 40134926016521)) (node (lf 1417261) (lf 1080969471201902632) (lf 1417261) (lf 1417261)) (node (lf 102158438020455122562727954) (lf 1135030259721961556) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259417144) (lf 8707745983091911983112) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1224988445433233416) (lf 6862891436130552741904) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 33538930286613) (lf 7600959372857044434988) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332555767837) (lf 1044940126306500620) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023647) (lf 882786895388966932) (lf 2023647) (lf 2023647))) (node (node (lf 1220745) (lf 10469310492) (lf 1220745) (lf 1220745)) (node (lf 68723839311925) (lf 123157382692916) (lf 68723839311925) (lf 68723839311925)) (node (lf 1908841) (lf 882810542271004722) (lf 1908841) (lf 1908841)) (node (lf 3424553) (lf 7305793459875714990136) (lf 3424553) (lf 3424553))) (node (node (lf 1564815) (lf 123155772080156) (lf 1564815) (lf 1564815)) (node (lf 57729259986953) (lf 136352327729216) (lf 57729259986953) (lf 57729259986953)) (node (lf 70926084186217) (lf 1044950569250971730) (lf 70926084186217) (lf 70926084186217)) (lf 3539279)))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 810742494416699432) (lf 352291) (lf 352291)) (node (lf 12175328513094792527882) (lf 1117002666804412488) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974505) (lf 7748263089678137262088) (lf 1974505) (lf 1974505))) (node (node (lf 11476885643) (lf 138546787147816) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 131948912214056) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16577650899) (lf 666607518017028104) (lf 16577650899) (lf 16577650899)) (node (lf 8255135803) (lf 8560036924712169029644) (lf 8255135803) (lf 8255135803))) (node (node (lf 10403094675) (lf 6641602564839673528336) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 9298140892434703007788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 891794096455729172) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 7231952430489609371686) (lf 17248952545) (lf 17248952545))) (node (node (lf 1286173) (lf 95667980976156) (lf 1286173) (lf 1286173)) (node (lf 11806208975238779568160) (lf 9150485880549023481910) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742763) (lf 122608700391484) (lf 7315742763) (lf 7315742763)) (node (lf 3391797) (lf 990907372917112892) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 4630683653) (lf 4630683653)) (node (lf 127005338427527) (lf 1135002771930857512) (lf 127005338427527) (lf 127005338427527)) (node (lf 13893165199) (lf 16643981396) (lf 13893165199) (lf 13893165199)) (node (lf 16712097973) (lf 6789167505832317108232) (lf 16712097973) (lf 16712097973))) (node (node (lf 86321394720901) (lf 900827140340645946) (lf 86321394720901) (lf 86321394720901)) (node (lf 105564794618000) (lf 7084360466799689891884) (lf 105564794618000) (lf 105564794618000)) (node (lf 1794139) (lf 1004423672310235144) (lf 1794139) (lf 1794139)) (node (lf 16980599021) (lf 8117450174931155845132) (lf 16980599021) (lf 16980599021))) (node (node (lf 10182981059645083369476) (lf 7084387473004291375120) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136902151184567) (lf 131953073193006) (lf 136902151184567) (lf 136902151184567)) (node (lf 942183) (lf 1004400584578973734) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 891806189405831210) (lf 3326217) (lf 3326217))) (node (node (lf 121506572181645) (lf 100066027552796) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 9298023806540972556346) (lf 1613893) (lf 1613893)) (node (lf 110016824881924623630630956) (lf 945863680263340100) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3506497) (lf 8707908146763358076998) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 90068884532267570048622626) (lf 1116992771199516712) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 131956429406352) (lf 138555109113976) (lf 131956429406352) (lf 131956429406352)) (node (lf 16712130743) (lf 8560117987306438590472) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892722831) (lf 16644595832) (lf 13892722831) (lf 13892722831)) (node (lf 133603213615283) (lf 102266124582956) (lf 133603213615283) (lf 133603213615283)) (node (lf 8191345281055680184474) (lf 105012756185100) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974943) (lf 6789203541226405904404) (lf 974943) (lf 974943))) (node (node (lf 1499287) (lf 1008885487811330064) (lf 1499287) (lf 1499287)) (node (lf 9224227823600260169882) (lf 864790090139303988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274535) (lf 860288695306485802) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 8117459203021131530290) (lf 3391773) (lf 3391773))) (node (node (lf 1319067) (lf 9150449837458353291292) (lf 1319067) (lf 1319067)) (node (lf 98531217821735768159698950) (lf 9298276008120105762874) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449731119) (lf 1044943972181205062) (lf 7449731119) (lf 7449731119)) (lf 3490121))) (node (node (node (lf 9740205152083120300036) (lf 85764591607836) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 59927477723149) (lf 109956800512040) (lf 59927477723149) (lf 59927477723149)) (node (lf 1089988771729391762) (lf 9150593984532266614870) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130793) (lf 8707754990291166740488) (lf 16712130793) (lf 16712130793))) (node (node (lf 9731956877) (lf 702640712344371216) (lf 9731956877) (lf 9731956877)) (node (lf 12148170901) (lf 113261241024556) (lf 12148170901) (lf 12148170901)) (node (lf 12839366271999406669852) (lf 1062972117002059788) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8658067577) (lf 1062930883168141332) (lf 8658067577) (lf 8658067577))) (node (node (lf 1515657) (lf 1116978477548240924) (lf 1515657) (lf 1515657)) (node (lf 33538661785629) (lf 9298086853637220974644) (lf 33538661785629) (lf 33538661785629)) (node (lf 66527500754985) (lf 1004411580500721714) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162411) (lf 8560172056890246201400) (lf 3162411) (lf 3162411))) (node (node (lf 2214830097) (lf 981870486714220572) (lf 2214830097) (lf 2214830097)) (node (lf 1646791) (lf 1135012667535818816) (lf 1646791) (lf 1646791)) (node (lf 1657395039200723052) (lf 1044956066809110620) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 1474732) (lf 900814488306286632) (lf 1474732) (lf 1474732)) (node (lf 1053962173398212802) (lf 9150593976835685220424) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255332403) (lf 6789068426640514777096) (lf 8255332403) (lf 8255332403))) (node (node (lf 1155085) (lf 13087653934) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 1008926169741606952) (lf 16040452263) (lf 16040452263)) (node (lf 9076798001593970114710) (lf 860285394489851912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 8560054939110678544396) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161207443) (lf 7895981161854204739600) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136309) (lf 98967723868206) (lf 66524279136309) (lf 66524279136309)) (node (lf 1585337444088922204) (lf 945837291984273428) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3187075) (lf 891803990382575654) (lf 3187075) (lf 3187075))) (node (node (lf 33537319477261) (lf 7379508363183486566428) (lf 33537319477261) (lf 33537319477261)) (node (lf 11806492703664705568800) (lf 136351656640566) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726091) (lf 120952655151164) (lf 15906726091) (lf 15906726091)) (node (lf 3359031) (lf 1062977062656868412) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (node (lf 126456052375686) (lf 900818886352863272) (lf 126456052375686) (lf 126456052375686)) (node (lf 16174932169) (lf 131955757547606) (lf 16174932169) (lf 16174932169)) (node (lf 138555110080692) (lf 8560054936911655288840) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 702640716170477700) (lf 109964249694280) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131954281644176) (lf 810742496564248620) (lf 131954281644176) (lf 131954281644176)) (node (lf 104576584825608357357961290) (lf 666609717040283660) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249050845) (lf 8117513225325939146764) (lf 17249050845) (lf 17249050845))) (node (node (lf 12147925139) (lf 9150449830861283524624) (lf 12147925139) (lf 12147925139)) (node (lf 16711622837) (lf 7084369478396991160372) (lf 16711622837) (lf 16711622837)) (node (lf 1990887) (lf 122606687060006) (lf 1990887) (lf 1990887)) (node (lf 3326221) (lf 7305793452179133595690) (lf 3326221) (lf 3326221))) (node (node (lf 990879889489084556) (lf 7084387479601361141788) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953940565910645915652) (lf 12482936890) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788193594314358828) (lf 1044942878508122180) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3195205))) (node (node (node (lf 11208351879) (lf 3473789) (lf 11208351879) (lf 11208351879)) (node (lf 96218878664843) (lf 1008908577555300392) (lf 96218878664843) (lf 96218878664843)) (node (lf 50033618231379) (lf 9150593980134220103758) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781943) (lf 909801896486076424) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706439) (lf 1008919579315667022) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376620331187) (lf 9297996777246626889772) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1810525) (lf 1004410478438940684) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 8560090972305744085012) (lf 2105591) (lf 2105591))) (node (node (lf 14429905047) (lf 9298167898639304491024) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311931) (lf 109963242962996) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257863) (lf 882798991828877354) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 8560280139982768406578) (lf 3522845) (lf 3522845))) (node (node (lf 1826977) (lf 8265042150715703230492) (lf 1826977) (lf 1826977)) (node (lf 8486466157489772093634) (lf 9150485886046581620800) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194287) (lf 1004418179181199434) (lf 16175194287) (lf 16175194287)) (lf 3244363))) (node (node (node (lf 13490004101) (lf 13087506460) (lf 13490004101) (lf 13490004101)) (node (lf 15906218155) (lf 1117002666804314152) (lf 15906218155) (lf 15906218155)) (node (lf 51132995624981) (lf 9298167939321234718810) (lf 51132995624981) (lf 51132995624981)) (node (lf 2040041) (lf 8707908112678497615880) (lf 2040041) (lf 2040041))) (node (node (lf 10805715085) (lf 8855139796094808195088) (lf 10805715085) (lf 10805715085)) (node (lf 1515701) (lf 123156845821996) (lf 1515701) (lf 1515701)) (node (lf 139103053766813) (lf 860280997248581652) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034801) (lf 8707745989688981749780) (lf 8658034801) (lf 8658034801))) (node (node (lf 6107144219) (lf 6862963500321660567580) (lf 6107144219) (lf 6107144219)) (node (lf 1564735) (lf 102266795671606) (lf 1564735) (lf 1564735)) (node (lf 66528037642281) (lf 1044957721042681906) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326251) (lf 8117513249515194957880) (lf 3326251) (lf 3326251))) (node (node (lf 6509830161) (lf 8265105201110486532124) (lf 6509830161) (lf 6509830161)) (node (lf 13490512009) (lf 9298167925027583557696) (lf 13490512009) (lf 13490512009)) (node (lf 16175194349) (lf 1062977068226936936) (lf 16175194349) (lf 16175194349)) (lf 3490135)))) (node (node (node (node (lf 1597587) (lf 3309923) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 1008900880973791272) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 117661569302606) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990867) (lf 8117233999950018412552) (lf 1990867) (lf 1990867))) (node (node (lf 80999653353768227677749252) (lf 12080021539) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174669997) (lf 1135039055815114792) (lf 16174669997) (lf 16174669997)) (node (lf 16711868617) (lf 122604673794056) (lf 16711868617) (lf 16711868617)) (node (lf 16846119099) (lf 7231952416195958210572) (lf 16846119099) (lf 16846119099))) (node (node (lf 7748434236364146507923) (lf 7084360451406527102992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542185) (lf 7084387489496965791790) (lf 35737953542185) (lf 35737953542185)) (node (lf 1585337444088922144) (lf 1044940126843371540) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3285391) (lf 8560280133385698639910) (lf 3285391) (lf 3285391))) (node (node (lf 51131384569869) (lf 7896017197248293535772) (lf 51131384569869) (lf 51131384569869)) (node (lf 565315) (lf 9150593966940080570422) (lf 565315) (lf 565315)) (node (lf 16846250155) (lf 127558314950716) (lf 16846250155) (lf 16846250155)) (node (lf 3391803) (lf 8707755023276515573828) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 1080962874132037672) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174932113) (lf 131956025983066) (lf 16174932113) (lf 16174932113)) (node (lf 2023543) (lf 7748434226463977652232) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 688163) (lf 1171471) (lf 1171471)) (node (lf 92484965266054652776169490) (lf 7084369473998944649260) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 121510733439131) (lf 1004393985764278284) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056891) (lf 6567788569145960087572) (lf 1056891) (lf 1056891))) (node (node (lf 810733704834072708) (lf 9150485859658302554128) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064487979) (lf 7379535397975390371892) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990851) (lf 1004413778718703654) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 7748542331546732412970) (lf 3490065) (lf 3490065))) (node (node (lf 270359) (lf 8855274910680699322396) (lf 270359) (lf 270359)) (node (lf 13222035588) (lf 136351925076026) (lf 13222035588) (lf 13222035588)) (node (lf 1135039063399415980) (lf 1062957271447494724) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3342661))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 1053944579064430763) (lf 12885426216) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 63228026216531) (lf 1117010363385823316) (lf 63228026216531) (lf 63228026216531)) (node (lf 1693423836756623464) (lf 1062924286098374664) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 9346855575561) (lf 1117015865977405536) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482805) (lf 8265006130714777223212) (lf 1482805) (lf 1482805)) (node (lf 68725718605909) (lf 945832893937762316) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056431) (lf 7453313349478921994260) (lf 2056431) (lf 2056431))) (node (node (lf 1237129) (lf 819740897712603164) (lf 1237129) (lf 1237129)) (node (lf 68723570860077) (lf 113261777895476) (lf 68723570860077) (lf 68723570860077)) (node (lf 16577781959) (lf 1044940128319766570) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 891813885987225656) (lf 3522847) (lf 3522847))) (node (node (lf 1826971) (lf 113260167282716) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 117660629778496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911023) (lf 1044957722653294666) (lf 16040911023) (lf 16040911023)) (lf 3359055))) (node (node (node (lf 2885787659) (lf 107214866432040) (lf 2885787659) (lf 2885787659)) (node (lf 1941677) (lf 14362001448) (lf 1941677) (lf 1941677)) (node (lf 1531274456545771540) (lf 9298276029010826690656) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 17249018041) (lf 666609714691473420) (lf 17249018041) (lf 17249018041))) (node (node (lf 1204243) (lf 819734300642836496) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 927836086876094508) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1135030266232520860) (lf 860288693830090772) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969217) (lf 8707908119275567382548) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361547) (lf 774704903452196892) (lf 10537361547) (lf 10537361547)) (node (lf 516143) (lf 105565330604086) (lf 516143) (lf 516143)) (node (lf 108807751456828358694338600) (lf 882806688410271800) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440943) (lf 891820483057057852) (lf 3440943) (lf 3440943))) (node (node (lf 12953329821) (lf 9298140883638609985564) (lf 12953329821) (lf 12953329821)) (node (lf 1908937) (lf 117661166649416) (lf 1908937) (lf 1908937)) (node (lf 1974511) (lf 6124949611188743929864) (lf 1974511) (lf 1974511)) (lf 3473755))))))
set_option maxRecDepth 524288 in
private def p23668 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeac80c484f8742213a1ddc3a7077500ee01d8fd09f8713dc7e14fdd807a3f7214cc387053110ce2898432899b143c26643b9874e0ee220fc3ab083d10661d58418882f0eac20b4309870a0c22186c38506190c3e1c2830e88d70eb4235434f87060d3a1a4c38306910d1e1c1834688e70eb4239446d875a11b21eec3a907b9125e2888496860f0e14183430b870a0c2a1efc3a907bd0f6e1d483da87af0ea41eb43d987520f6220dc3ab083510761d5841c88e30eb423844d58a1e1352268c50f09a1133e28784ce89a7143c2694fb987563ee285ac3a9216942be19890aea0eb0eb483a4ff3870a3fca860c03f1fa142fe01783b4a17b04c43b283b48ecf21143b347f7902e1fda3ccc8450f3142ee0c081b0a17308c4006821aa16f040c8434fe98b7215020c4c1891fd142d602f856307bd034606a80d100410ed61cf83b4a167004c10c50b18a72006411a50af870a193c0a7830aa15b1414380851aa1570d54853446f875a11ba854c369214f139c85050a58ab208640068236a14705d40d241bf8df214240bd84570ff21fec42f8853101a1fcc28d81bf09111d5e3d98756a14307e4837417b82f61a3c22b84b8a13f01e484ec20302e1426e34b83488a3f141428f50998a22143425650978ab2162284ac5d30ba21502849c385029e0c1a848c1f309ce141437c851b0cbe423e4088843908a210a845c50503e6139c28d487f90e62204445887f06aa41ba70fd08b1c3e06740cf8dfc9c3f387c0cc8e10a11b15642c2508b9c32381c0cd8e5aa11309fc10c5087873e00bc0978765076911be315846e95ab2b544e789c106a62612842c17f015a06c2237c11d08dd420e7548e7f08f23a9a837c5050e02146c80b839495ab41bc570835515a90a0e01c82830431420629c8019046d0d2e1c1834aa0ff073c0ec81708eef1e943bb507d83ae07940b843bf80820efa83dd07103f607640da5079822611c283bc053046d41d6287851108d541ce2b0855d0dd90b0e10882c2a0e307ec0b8506f86ba0da45d6506d875a044c237506b88f23e3a834c6970695419e5f389eb06aa2efa807c705201d0e6e384839aa0cb0eb42375063829e0c32830c55904653f7e1c0820507351df67ef877ca0bf030c147434d87060d3282ec3830d2e0d3282dc181036d41662d0809304c5415e27c8452a0ab0bc410e457f8a8a15fa126c20f00fe0932829c5df0bb615021d8c39f07614146107807f04a5413e49d89d3013a2b927dfc26d1f7d41361f485450769412e37886a8a09300b48225047870618743108348a08b151c1db4fbf8a8e163c1cf820f00fe00b4129876f076d1ef640587bc903b010410d474990161d22306c60d0bfa1bb23b8c03904391d963df874b8f4a1d2a39ec04104311c4e2b18fbe8dc7049c0d246458dc61b7c117829884170e04389820b073505ce38486bc828707dc37e85050b9a0dfc061833d101a204c42f88370eb21df442e873d106a410c14780e901d617bc2f882490a9e012403f80250b1e150c12987750ee2202c41e8721103a1d9400585330452050c32281cd0da605cc341834ca08717341bf80c3051920c642888531061410637a83928a3b141437e851ca07f0be481a503d817a1c0c376503b8752144c28883dea073020c1284787909a1e1a81bcaf70b56312217ac2f5206b00f410d50338a8218b42de5031823a11ca17fc37d05fd40be01483b300d240b639487b6a0230de4808502b80520eca814c08b0831409e3d3902590be1df20d1c5050a3a068c407874f90a61d3a348c6fd0a0a172c21285f11fbe1f7a05ec6930d22150205dc0bb001e02f2811c381073540860e380e8a03f1a5427b86bca03b17342f8501b8b9a088414750198116107280bc7af102b205c40a501584fa404e01c8218a02307e41cb500f8ba21bb2806c50f07061a7c376500b8c56047416c41bb8c3615043258638837306e40e781baa013040c098484f8aa201341e64729909e1ca2803c04b00d9401607c80b8a0071a5c376500188822a027ffc7170f693ff62998823109a206a7fdc58d0b613fde0188ff69ff3163c13685b09fef03d405c4ff5876616d47f7c7b9104b20f4412476f9fde1dba7f9c65902ae0c2a7f8c0fb00f51f4e3e98fef909a1ed27f6c015001e01ea39dc6a901d62144429873a8e8f20b43a34feb8fa6213439843bb80760eea7f4c69509a13f5e337867d0dd916de1d58fd68b6716dc29585b29fcf16342da4fd78b42024c20d410f84fa3f5a086c10f021a07aa7f2c5130bc210ca7f1c14f065205c23e3c80b0f8d3f8636985f110ba3f7e42f882e8f8321343e947178e2e1f02410c84d0edd1fb60a881ea8e3f1c7c3f6471b8e3620823c6c71f0f191f0e38d87c29fbb0bd410a43bd874e0ef27edc5b51fb31f4c42688229faf09fc7594fd58b6a16c47e9c6f10be11d8e42787629fa30e9c1df47db8c1e161a391c7230fb53f3e37b86629f9b0e9c1f783bc8ec321343b0478b8f163f2e41e87709f93204c7e3c8370e79054e0aa815300413f160a6814b00413f0e34a818309a13f0606180ea9f7f017c11b439586f20e52071c09d01c5293e7df832106260c7c5274fbf9f7e2e1c18a8a689f7f0c5c1918a449f7b188416c4fbb83a207640db4fb982fe060c20e4fb783a6076c0db4fb588ae23127d9c05700b607aa7d8c1f90725) (q (ReplayFast.packedGroup 6 0xcfc694518981f60aba8c3c60f0561461630782b4a307187c83c5181a302078c0ea903f043600cc33d8170a30345fc1c2838116d60cec698831b063a28d28bfc2d51a5a0e141c0903f19e20b8c698917d8cf60cea16ac383070a0b548bdc011043545e61c2838722ef014c11851758b9a17ba877c37b0d161d7a314c1f521dd18963148624a2e7148422551718c82197a8b7d08f0cd145b62cc85bca23f031c88f50f383161a7c26840cb8de643ca064c0c9019600828b5c17f02fa01d40388020a1bb43741cb434182ea1a2c1a051698cae0c3a8b3c70122cb07dc28f4a938c8e052418042c989d22a4a0a9c15300420b2418550378d9217a2587d03718892a662ba8a989303260458784dd130d260626d84e91301458e2ba8aa0a19315dc864516182ae125a8afc6410cc5045e08d811703d50ff60db905b02fe098a01ac3fd00694576201858aa2b70ccc0b851598d12137c8255157870606040f542ff82920bfa8aac2ef22351e7e3cf87a8a2a7409c1465151830241a28a7c6210c7145360bb84e10dc544b63af912ca04307bc39f87552041219e433914b9f9203a28a4c0310169451e0f988668287443c0a147e38fc6204a879d0f3218d445e1d683ab099d44260c081b485ff191c17f47e7a2121f823adc75b0fcd3f5621284230a9a445c208417982f20d022e4c7310e6a14cc41485c91faa152c3af51458146450e39b87bea2831c843ba513f8e361eda01ac035077944f60c184f5036d44ee29d8638a2731fec4075137865a082a89ac151092d44ce12a905c868705d41a147d182fa05fc010434386c20d0a3a0c7410fa144c6253844ca25f187c836512d905e17ba826c57900ce4132895c18120b944762e680c3101a204c8128fc7106a410c88e80e8a2531b5c36e86bca24f029c2da91258e6e20aa891c70722431a5c35e46518ca21bb288fc5cf0845189631286eca23b09b42f7511b807a087288ccfb90865445e391875ca22b00b405351138d2a13cc35e50e586da43923e5c7cb07d543d61b090f4a223030c074510f902620d47e3880d204a030c2e6901d108a08fc07550fb86da43ea1a1c68b068544362cc825e8fdb14443f647cd8f9a204a885c139026a0082884c7f50915441e7e4851ea20b409439c510383c205c2880c2590b4543fe1888170a1fb031c2124ff59fea03a287dc1f109d241ba87cc69f09a943de3238149091543d634584e90de643ce407882d0d5143c60a7830aa1df0e5486e80e8a1db142c063872490b71fe43a647578eae216a875c053046943a62ac8234a1cf43741ca50e58dea0e52871c18309a5438603380eaa1bf158c1ee45f383161a7c26945ed8be61b0c2f650dd8e7e1eba86dc1f921b31c041ca90d78f5e205428f50d5902a1e0a869c8350be1434634a84d290771ec441d50cf8066086a866c3c307d540ae815807aa19705dc3448457097143262e585f0a0c7205441c505f8b9e0a3a826c0eb1fea17c2822c71f0f75410634484b8a073430c7e480eaa05f0044832502b809e01440f55021a042069a807c1cd10353fd63a0883a9f630314075421580660852433c6f309d2431a432c7a11031218e0068017027d050e1c1814290c30e7c7fa41bf8c8206fa42fc38520c5068e0f981a290a70e7c817451b8df2146a071c1ef01c505ee283817a90a300a4826484d8d26403a422c37f20bd20f61bc9040906f0e7c8224817873e40aa405c59120710afe10882be872f0de41cb428d86fe0a32127c20f049d094e107825284a3083c128480183ea3f021e3c3a1078d0f361d083cc86030df41804229841a08a2113c20d044d0a3e1bf828e881f0e8c207428b86fe0a2a162c21105890b0610882c08f670de47d8439386f20e4a1c8c37907210e3e1bc838e87670e7c1d943b7873e0eda232c3a508c90f261d083c887970e841e543cf87420f3a231c3a508c5108e2858422896f141c25b475b8f661d6a3d8c7b30f611e863d987a08f0b1ecc3c2476d8f661db23a0c7b30e81073640b81cc8eab205c3aa47e5902e1f923e7c81710011cfe40b873e8f4b205c3e7400b8f4a002a3d1c7a50f451cde3d287368e5f1e94397472190161c8239ac80b0e6920d641b88348fc720dc3f147cd906e1f323c0c8370f011dee41b877a8ed320dc3b447ef908a1fba3c8c8450f211fd642287f48f9721143e5482d90a621423fdc8530ff51e7e429879e8f1f214c3c7477990a61de23afc85f0ebd1c9642f87248ff3217c3fc47f190be1fc23efc85f0fbd1e7642f879c8f2f217c3cb4807905a201a402c83d10091f5e41e87d68e6720f43994533909a14ca38ac84d0e291fa642687e88da7218c369485d90ce1b4a40fc8610da5206e43286d28ebf21743694533903614ca3aec81f0a6507363ae81cc8eb71d7c0e647598eb60732392c7590399002e392800a8e431c84005471d8e3a002a38cc71900151c5638a800a86830dec1a0434386f60d0a25cc5070971121628484848913142424444878a12121a245c509091510962858424881b0e8c206441187461042205c3a30815119e1d28466a18f141428d45178a0a145a28cc5050a3106262878188a15b07e4856509b8706426a1cdc38107350efe1d383bea0d30e0c8345079875a41e2862c3331fbd430e0fb851c8c8b1c0480840d581aa1912814c3ab205140c63159030a033) (ReplayFast.packedGroup 6 0x36b42a2802d014e1cdc3df83b307d2059c6554dad84ce2caa6bbd0630bdd346690880971bae376c6d684751a2b14340eb81df0a1e30a461584dd036e27824f7d211012e075c0ef850f1a3a34540d98d19096235dc4f784751a1a32d601a8cb49aef35dc68e4d9f8d46341a6bbc19f1a0d0bce2a4903b1b990446310811105e60b6a41bd193228620da691c50f0a2640a2675c04d0aa20f2a3acd08f0ccd11b63fa875883471f4c41b40a1a45237ec6dd80a11be233ac6f48475034600bc082846c99d702846f881a31bf636ec288850f075a40c46bb920d1a4600bc23d810308db20dc3df874b025606746cf40a1834637ec6dd80a10a1a143c27e818f08da33ac0d78d23005e487c9088837185237a43df846123f511b6287850d09fa13ec0d18dfb1b76151c2368ddf0b1a1694040802d242e449a6fdc035218232d683e867b07f642620d1c1a31bf6488c6f8846d1bbe12c4916847708ea32d4691522d8a1e30a2911c6bb2021483e04b850d03ae077c287920ea0eb14ec239446d8a22143c9118de90a2641d420f801b08d941d69118de90a7641d2911c50f0a26488c8148ceaa4570cb48115223a44648a681f8d22a24f1a846fd818f224d489e28785130126168420f52258c420b6a911d223240e37ea911d223244a3f446dd5225805604141d28479079a4122911c19b1be2063c910c50d0a1e13f28b7c6a109fd454e00a80b4a023143428784fa9fa3143c2898419001e3f426e8c5110a1e48226c3c6210c75028628685111ba2028461a8df10a22143c26c8c32965700f48d843f787ee4812050cdd1014240446dd8b2b0a1e143427e8d870db614440eb813b20462d8c5ef831f14fd404601a90c120f937462888c269657487c69143cd8eca04aa050c0a1079a0c4430485110a26307c2868c351bf60aac07c82ad054a2bcc6758bdf165609b43809011018e173c8a943cd8a1a144461a8311079932d68608dba879b143c2888c33079a07dc289850d089612ac6138c3909b2146437c916e879b14444a140a18a1a144c22785110a1e30cc2868511186a0374286851308920f8403c8cb50142348c01383fb07de36ec6e8804b00d21c9c39787170f7e0f3429483b5243f11e40d1d2111bd1028690f86fd0a2202840d184d9184d068e04b81210a2237c40d789e302ee068a050c50d0a26112403c8cb507c2487c06e851119d6307c37e851103ae077c2e585f11072205405090c709ae1374348c1b713c5028637e85cb0be220e43f28025038207cc34884230096020403480a10e661caa90fc511186d487637f85cb03ea434e8698396a4371bf48619219a0c617c290bc26f1b3d0e4637f8390a1a7434c3d652158f7e1cbc803520d8a22143c906521388f23384908c61f20e9483e0d884fca41b044c236520b84fe085a904c3ad2061336e0199088997f336c85a8cbea40f143c2898597082d481602a83d8a40727d426d89eea4031a7c0c5834ca37f151c8df50df80be437a89fc50509ca146c8478662a0071c14801457da27e15f28ffc11720c947f634085888f170b143c591e0a3f71d2c09551f788aa135c8fb51f98d2a13328fbc4cd096230a22ccc5990b8147d630485c0a3e7165c20d51f18b4210728f7c5210891028e04080a282db05b40b081eaa3db13ec0c18500a3d713ec28091e9830613528f3c1fb036147962a683e700960f2a8f1c0810b1a103a8f0c58f04da41428b0c65922c1477e00a841a9fb702042c68fdb081d453e179914ea3bb1bec1c991d10cc51d46421875084cb01f413251db820604a28ecc3e900d9475e2c785b4a3ab19ec31c51d38cf618f28e8c7b110952f165e28bcb09ba270a8e7c6fb0cc6212c3d88396a39b1bec1cb51cb86da2b5a8e4c53b0c690b5617582d4a38f0e0c1c2862105e20b5a8e2c58f0b61470e00a80b8a38314dc2c451bf876e3fbc2d851bd81ea01ea8ddd1910eea1cd48c9519d8c3e41928bcc33f1aa936a603f80811aaa46746d44979a2f225e23e3c7c70eb946e681f8170a36f0904014919aa36b00a48cf51b38ede0eca8d8c2f9043946be0068218a2f345e40f181d5070a0e1c85c903f05ee05c28d6c3e9102d46ae31a91a98a7616f25cdc3191735469e35d8634a34b12ec23551a380fe028a8d0c52108a5467e8cd83b2a33b0e0c1c385a1012609928cdc7bf0e5e01b28ccc58f0a6516462c8840ea3170e141c3856300be08e2886c5972031351e09d84fc9a6b109c2db43c78a9a0f1a698c081014d34b630f86349a53165c2de482f905e17c24bcd19912f133c61c18387231532ee12e8b35801e08624bcccbb1a8e34c46968b35070607540ee8385070234d469482f919e206c40cc897512ee25e418d835715aa18cc4c34d2984de09a46944d4785ee2cd2694cd47221a34a28cccd2d070e0e048cbc0f9055d44361c18387221934b680a919719e232ec59a81d503ba09cc69a81b11a520664696919905ee34c2696cd35166a0e0c1c08d2d136d466669a8b350706466418c8d2d12c1466669a8b3507060e144d48d2d867e0bc4696519785f22cd28cac27d0ee12d261aa8b48a32701fc0535191867e163c828518f8d7618f28c6c61f0d7618ea4cac99513260d5c4d3518b811209728c0c3e70a9a012c1e6457f87c615342bf517f891a41b259ad18107060e1416a8d2d22fe085c59a82731a6a))) (q (q (ReplayFast.packedGroup 6 0x18e212bc473096234ec2a2811f00de0f8c84384670ace095c1da87b70e3648446a085110a1e15fc2818c5f08be318a281c1e50dce19ec699830d062a12ac5c64467823e01bc2588d3b07c615142399087023e01bc2588d3b07c6159c12b8545076a1ed43f484732422350423387bf0e961434287812b031e14bc28184ff1a89140e350811f00de12c469d83e30ace095c2a283b50f6a1fa423992111a82119c3dc88250a5e351428186bb1a7e34dc6a4836f1fcd14be08f850d09ba30aa281c06f0742011491392071a562f146a444b1824232d2239c5110a1e04140818d41241234ba12bc02f0ad507a611882910699047e23983bf024201bc0f481e503be1b9c9088db11a82151423d83e31bca12c4668803300a632a410c811f06164204118802104ae405466d80951ab6484c6f6858f192112c6908847b1bca00bc287851305ee19ec1fb863d0436085c29d86bb001e00e41338ded083e484c6eb89ef076511ce1df812103ae077c23c81051a760f1466882f70cf60fdc10d82170a6e18846c7800d007208d46b582e519ae06c414f8b6b033225742bb89a487ef0bdc8ea43c588aa07940ef86e70066014c2048ca9219e08646c7830b1ad6047c16f9081046218640108257202a336c6ac8cd70f163702037c06f0a8a0efc1e2406f8ace15ac03783bf190e0f12037c3bf078a0e7c1fb8c9310a21efc3a583e90ace15ac0378027210e04ac16f85670ad6086c01c8cb9033232fa236c2f704350f162888513078901be082810308da33e4315806e87ef0fdc69e8053006603ec200807a88db144428780ff020a11cc67c446588f20eda204c2f7219d0a0e01891bc808b153c2a6804519260a0c16f90ce80df14442898d0c808b15342a78d2702d212c433d8d1908120fa4014828305be320c2a585290a5e14b428192110c7a33e43508479020a0ed43da87bf0f721fa43a5872f104a1194233812b02ee01142b6856f18d2085c13385bb0b5e22fa022c06f00da07bc023804508da122a693c5670ad6018c6684d198506344616f881c85070a0c1df840899df0bdc40e42838a9a153c6778283190f11e468c428399de15342a785290a22144c6438283216a42dc6978dd11a2233e2141ccef005e14a4141854d0a9e321c1da87b50f0e14bc2a48d3d1a4e42dc6b7862105da0b6400b82369a4f0bec1818d6f02060b0a643c54d0a9e0a0c1f4816f1925320e2888513190e42d46414d19a42233e22d6c7b9104a16b2688c105210d34366b790b51a5d33e628885131a8242d46e44cef8ace15aa141c5670ad60a0c668c12120f90a0e1418ca985e2433a141c28303ca1b9c185854d0a9e152483e83f720ee34f2141c56702420a0a649c5110a2632a485a8c92997f364c2888513216a34da65cc5110a2632fa2b5c56b05070a0c65c81af244132e6021903f19712f16107854323310a0e37086db05061af42b5828300862f1467c8ce519de1a8c6684cf984fa2caa5e2c56b007a010c8d8803d0dc214340eb81df0a1e09f41398ce5069a330c0db8cd1178a0cfc6638cf585de086a2b5c043197200e410c804304fa32e2141c0430eb60a0c65c40438086481c2b54c3f84d216d60cf80a68ad7010c0508c3f207e33d49138cf90a863f44686802d0ad616d41d94cf5814230fc81f8043244e33e468e8cf51fa2343267ac58f04da150c016856b1b3e2182648c543005a489c6ad826d10c21a848084c8981ba113a2dac58f04da01fc01685b4987f40fc6934af58f1e0ba245fc5110a26153c2a688be8ad715ac1f18d1093df163404085b58a1a143c2da4043a07e010a2dac7bf0f721cdc41280a70b6a063c8b7478b867e1e2a463c54f009208fc11348c387c2112a45fcdd5216a352242cc3e9236d1d76321875e8eb700f4844472381f6112a348c1f90e020e5c80b90ac8b93450c1d9404180823f32021d20f008515ae288851307c20fa41ec8055192112d61f4823f00d912c628885130a9e153467a90b51a21108e3ad842287ef144428983f688c3003c131445d818a07dc22dd10701d5102628885130a9e15341e2cd3b216a369a179cd45216a3732021c0a113de430468c84b11b6a00b405085452422379404083a30a22143c289845b184e30a460e88bf076e117c23084090f6a1c542998043078a0bca22dcdad005a02842a292111bca02041d1850d0a222bd43488df50b1a15ac25a845708b6117461a88c30b9230dc2d8882302ce0aac38a8caf14fe01944a145c98b1a32241d1850d0a06144c2f286fd0a2e113c406881301ba20d42e480a28ad716342a283a30a22143c4638c33082211643e087230f6a208c3ae83b30ad616c2348d2111bca36b457a809703ae077c28785a5187e1a4462182f916ca06dc6cc837113c91a46286851103ae077c25a8457186a30ec37986a510b220548458690987f16949088de50a1a075c0ef850f0a2606dc2dd8dbb08ae30f461089e51aee30fa6ddc50d0a22144c4f18c35183e30dc6bbc1f30b96345637e8d770a312bd6288850f15ea115c57944b19a321b842588ddf1b7634526f4c50d0a1e13846f44dbba42200b42a280810a1a143c0b38cab07d20ecc3df87371b5a36ec0538de989ce30f268ac0971a29377e23a91f68963484404b86e10a1a075c0ef850f1b6212c48fb8c3d09ce06dc4f24dbb8102484425884e11b62) (ReplayFast.packedGroup 6 0x27028ddca0b06aa2f3a8dbc7df223d364e37c8d9308bd46c609382e8812b07640f080951f8946b62cd8429082d24e68e88664923f24e41b8891ea2b70134114492fa2b623a41b0892ea3330f4424b519186b20d6c4e848e786ca0d44473515b86ae0db44735153a3a2457a8a5c5930b79450e0fc851ea27f20b435240a98df21904054411d823a11c2876c13b20e1439616390e5069540a6321831b07253dc60268f7097d707dc6eb48f991f20d9c1b688e491f323e41b28926970f1b7c3729028964b0d645d147cd970e2c945d68beb06fa05d487643eb8f9a0faa5fbc9cb17520d845fb4bab86ae26ea5a9c357137126964d28b5317560d644e64bf38df21bec5f943938df60e4a5cec6410c862e7289ec37117f544e62ad83d6a24f0d441b28367138542062718c3c968f0d941b38a0a907b190441e49a5a10226941aa8b46a1030d941a889be8a7314e48404fad8b36106a7d1cfad07ca3e8a888c6210c6d036e006800f01b53e9632083c31f4a122a883c2bb05fd43960ec830aa1c700541ed50cb89b62d92862c5ab16d942fe1108a92a16b0f0c85a851ea16f154c2c350b58fc643f2360c3290d8120f60f8836d107a47446d850898a6e14ec2f1415586160c240aa82348eaf13ac3ab50818a7a178a371c17506b21b8a40fc7fb103d16be2ee85aea0ef0b3c1a5506f86360292360c2cb21e1109606284248ccb19a43608664a0931904333503b830606ca818c1f311d140b62728afca05313540ec8496a037031c212c14908491d5e3548757034910961e18647084940461b6898287db15ec1f6500989ee438a803c6f90a3d400e1638ff29fcf055c1874d9f829212223f3c6f309ca431a212c7e708491ca6274836d1b3d1c66163906889a71ca438c418789a613340c390649fa31bf428f4fcd8dfa145a7e1c4f309a53ebe3cc83009f4b072c2124f9f904241427b8c551079d37ee0c5818508e137c60ab830c837b39dc7d283e51f5d06ae340858a835306a40de81aa9bdb016c11b4ddf9efa39441f48f709baf1be40544dd58b562fa21a7c18b069d372602f82349b8316ac5434393872636ee8e88666892b017424a83dc9b631bbc3314dad801a454a3acc1f90eb11f863d5879915251f2e3e587e08f9b1f3428f4da787ce0fa47cf4d9fa15a405c3d947598e02435c3d940a98eb2147a052c6430ccd00060548001014901ae014806b205a205a6c9d08f0a3d360e42188328bd320d42f44a13942a28841ab8a129b03022405c4d7795fa2b3c1ab8ada813f1cd404f4d5b83fa06c26acca6b06be294a2bec57d07653526535837312c5351619f8a129a8300541304d3fa42247fa69ec26f237521862a3886088e713642394c3f80fe30fa232c02f08c934ee377913e8e5b07cc396457f83ee15fa1e2c545078934de1c190029a6700b41db4d2f8a8e3f9a695c26b2321349e102915a9a3307d48884d0d83ee41ba67cc4e12195146e282851a99a30dfc80d4c8784da321a1a0c361068133360f890e49987080489e4cbf873e4122428c39f10a1202e107880a8f671c043d94cb98066086265ac7092189324e2878fc2992315148d64c8780fe163c1284c83821a04fa637c677080a425a2aac5530aaa1bb2631c62105da18e262fc25524012e3602e83d893df07640e881b29347156c1ed48bf80b207aa3f8c54f044d1ede8398fb3046d1e2e1d4856301791cb626e90c68e4714142848c6e8e370d441aa89a28b5f17642a0457f8186452c861456f818a172c21245678122130c20e454d8112098a2a5c1ff2045140e2e5921a88e705ec89c851888bf1be48af43c587c642fa181c2ed05b1095e28685130e45047e25586388087159c2b58121196a159c2b5811f02420c0c021921104ae01bc6d88105078a32941f3802708be3604803872d0e8e04bc1738d8e88bf15ac236803919ae04840eb81df1b1e06c40cc89688607010c90882570dc2075c0ef85670ad640fc6fd8db1020a0f1465282411b020bdc80a8303042e06c466b8d6b069609cc6c7819905ca356419f899283d3480c4f84043a02a07a40218473048201bc1f185450ace15ac08f802f020a0ed43df874b0a9615348678ca905be359422f8cc688e7010c0f4901500de0f8c2a283a10ace15ac08f802f020a11cc1da87b50f7e1d2c39b854d195200cc28182188a9b327c64682e708bd11ce014806f07c61514239454b820a0b8c84340438ace010c2b5802f00de0f8c2a2811f076a1efc39b874b0f6a07a480a825707420c0c281852f85ee085a281c2670f0e011413f82730a0635946d18d530c322f12281c105005e140c30c82e5058a04c419f81991985140e0178cc71a9a06648c9404383d2405403783e30a8a1b840ef8567199a010c015811f020a0ed43df874b1af6066409882df05ca086c10b8d630022188416d84b184e60d32239c11f242a0ed222fc199026107a680a806f07c6151490882570ace3384021802b023e0ed43da882108be07a46c144678fe220fa0f4d21105ee085c13381e904fe09cc6b88ded1b2a46446ad445f8ace010c015806f07c6151408f83b50f7e1cbc3a584670482117a233c02b200e117e65590cf19520b7c6ca8d7103324022181c2ed03d31b840ef862106060b6416b801703d1095e2b3856b00de047c23984b11a7615141f184670c26421c16f82570cba)) (q (ReplayFast.packedGroup 6 0x4140818d731ba23792065c4e903e6032a80bd0370d4d216e910901723fd1fee270914d10b605ea3f9c7fb0fe5177e1c385df0dd9497e0fe80b1036d49762ab83d6a4b7365c6c6847b1a094966178834aa4af0c4410552558a12278a929c18b0d3e0d2a7efc3391fbd49466f584791b7d493e41191c4a49b0ce415a524b83c2125a924c1db09a943e60c590f88d331a6434e854098a3142c2838c50a48f0a445455245805a10343e983b28bf317e437652438a6a1702206c50b0a0e1032920c01720c948fe38b83c88817142c283858d08150f1e2858509078d15262a48586881b02042065045805e11e41d8904508c548f60cd84ee88c7141c284810508c548ee20687c1100548e602583c88587186416148598b1a1042096c04910b1031e063812c80a700cc029807aa3e318b42d74fb3870a193c3764f39812647c279bc05f247108e67d982389c673cdc79c83e71c6548e62b183daa46f14d42c446238c4e188c37652358c3a186c376515383ea1bec8a98396834f07bc1b9809d034d0e560fa836b072943860fa90e0a0bf031c82f52338b9e088442245818e021602324c64b0c92150219ac70d066a152a7f4c62d1fd143760fa90dca46316ac7be52298662217a86ed0dd01d5488637e91648efb15dc37b80c3203a1df4668520f8dee45944088813108620d432f904d8d9a17c2547c5cd01864132537ca8f14dd157e2af86eca41315542c1510b827204d41c380d103d605fc8854a3f8aea28fa901d0590531016602c83d8a36f173488f4ba786b60d9c5d34d838aea17346c19170a2d71734147877d223f1bdc901412d8b9e447c096828ea1af172c37b85750be220cc41c87f521ad444686e80e8a1fb053c0b850e79df23ea423d8f9aa1af1f947d2509fa39216fa804c61f08d53f0e29b85829e4315d43334e77a1ce03b26c1cd830be137c60ed81b49b93015403d4a8f952215d45474d5b9b760e5a01fc03f0779315e2ce841697ef1bdc9044bf3840a0e6a5f8c6951289166637d858183f2435a099c581017904b63f287828087010c05040038266000c096427784ee16625e5c35712c12e7e8f68d5b0a012e764b18a6b06c2294a504c35714112e665e58bf6971f080c09d916b03612e166c1865e837f13640df4b8185e24442599c6f717e52c7634a8fc29637173c87e46c18ca61b0256ec69520112b1632c8df09517158c6e445538aa64882525c5e10baa0ac2516cf21149628b45f34a4b86320c945cb4a2d863a2dfa4d1d23113460c741928b7c93472e3c18c8bd6931b10b44d1487f8bea42da402cac504422a9a3f1c2450ece1eaa29cc53912cd1f365f28bbd06aa27a229cca5506aa297a276cadb241e25f2211c3b709da20143dc427b8122131c0c6409581f602520c4cbdd06d2278204ac5ff01f239dc211829d087a422429c82f70dbe1b6424e85210d7a06248d682f9042609ec04a909c8a330c6c5254189830e47cc00d90650311108e101863305ee0be490980f91cee080c14e82f7246a1b7c36c86330d7a135c318887f054e17143728439131a1284516885f04260bc417c82732452426c84f908502820254203851908461c8e5c28319064a2e7a211cbe306f21f345018b331792315c39181f108451f3637d89e703e20e5c49c87ab0aee210c5ce451995162b743f181f30a3220343ef87cd063a2c6c88f8b8095bb42b418c8325101a2e648db8b1c95171a443f181f30a32204440688430f9a117c332857717e12a260c584fc94c30d545dd4a2d853a488c2ae805b145915762ae8232945b1b94178830a90ff21fc10182f70c660be49094a2b833234f243fce7704260a9c07c86df0db217143728203087248d435e82f705e218cc17c84d702e243c483f8d5b053a09cc0a0834d10fe02542038a2b15ba146491b880d0fbe28b45448a27223e2982544d0a1063648ca516ca8b223e28b2515ca6512d62a2452b8a2b06f207c42858423818e05d4211523795ba1464348880d144e46dc530523584fe39da919ca4306aa257a918ca5d14ee0c6c52345ef8bde47fa793c58d0b1e3c9a916d0a114e5389656d83191585384e71b823d1c4937fe709823d1bfd3c865428a5f0636292273bd0b305ee48b443282b09c5b3c8473b823d1c593c86120823b1e4148be52f8691150147de7218f0d9e1a08fc7b14adfa3ee2b7a705ce0507d23a7a5c2cbf5063a2e12634ca65149a0c6c54d4add83f207cc4b14ad19c160f8c709483b8af615e463445ef907617ba2c8c0830b2125fe56e897f06aa2b42916c209073548a67e2909ca10f0c9418e8abe9103041423c908690ff21fc44581f91101488e2ae8234a44318cc2c45135a26a12b290fc32517a1486e3189094a42f29944b5835514ad18ae2bd857918950476315811c95bf2b7c4e549cd86361a424e4c6df0db21af24c6c4390a711f8e4e489cb131a27347e687e3223d2b7e5d4835d15bd485626e8c28a42705c40a884ac973b1bec5ce8662a41f0d541b48ace92731bec49c8396a41b0d745d243938c820e4a904cfd10aea4862901c5750be147fe37f83968bdf1bfc2f751fb9f9a418e83185eca1af435c3224eb587ca3ad24e4c5af139147de8fb89bd06a6260a8fbc36906aa2b4a8dec64109092f2e5e5835706da26f25e5cbcb06aa2812432c63120a50d0e8a38865068546ee8dd835706da) (ReplayFast.packedGroup 6 0x10840df88d1918221dc27c8e6b2261145e464868f0a0e06fc1bd88cf07520eb445e8fab087610d444b88cd116a173437b85750a2e3f8240dc6f707520eb4903881b0a2f1904321911d118906fe46488cb0a2e06fc1c582a9216506fe45988cf07520eb446081bf118a45844e688a691671364460475d88ae367a28bc8dd06f6233c1d483ad0a2e230446588cd240e232443681bf0a0a136434790c30eba2312454d0ab0715145e73688a90a2d226e2e585cf113522a628588dd06f6233c1d483ad1182232c4669207119206fc26c868f118a3f343aed161101a1d74453451791ba0dec46788d111ae236446a8505037e136434788a90a2e190c40a881b0b9a22644e688b29cdb0ea41d68439019e1b9489a4e639cc639b41f18e749f370c942cc4beb8af60c745f548c387c2006400988c31f36074c0f082a9071601ec87f8644819f0ea41d580ce8e5b1be43964d838dee360a30ac1f70c2942d62e790b4a49f0c9439448db8e22152a469c5090a0e236a454c3a9075a22a48b088d2a27f44fc40750bf862a42fa81dc1fb2175033e06784328f3f15dc7f047898b9a23621a0c79f06811d8e0ef86ec82170bf408587890ec61542405c80b1042493a5a4d03b169148a62f2842108a1489e8588d08a433151c40b52078b9a172c44b8fab1179456e4ca838a8aa315448ad51f3965606e28cbc0c303ee03a28c4c4f3222d461e2bc85f0a2f307dc68a5145840a0cb41cd51278666082a88ed161114d073e0e7902291c31be428b48df8952114246ec8dd11be1bf447048dd8dee1be446e510583fe0e6a459d1051165445e1d583ad23f1441614d90b2a1eb43d48a350e79f223e5423a8f848717007c00c801d00260e2a7d5c5e107520eac06c84329ef73dec1f48e4c9f370ea41d585d5086539ae21d8441220a39ac0b3849d116a0e9c1d483ad119222f446284570786439a735c441087622f445a8e6b1df312744624e6ba20a232429f83a707520eb422b83c31f523e6c735847b07d23be47d5813b0cee18e2882c183222d3e761f38f9c9fcb03647f2507783f604ec0da424d858e093258dcb1b150141360fd9156a0770db43284b498ca2449c5a446b983f640ea262c6ed098a35ca359c6b90d661bb280dcee31ede11e47bc4bcd884e47ca58dc9670e522a1a3e5c7cb163528261968ac487d715ec1f545938b26165437649bf941226fc1b68bcc94130d54504500f8c3e11c2803c62d0a813f9e1b88bae9fbf0be431d4f21997e00b48a245318a620b1273bc02f076537d62a2854f0af937b6481831b11fd379635d85bc966f095414c4831863a2cda352c1f7200d17ae35288310bd5376e0a78dec9ba319647f34dcd897604726dec20521f936de1398fdc9b6b109c5c64da98cd612b26ccc59d098210726c5c4271e6d35f64ca82b49ae7188c2384d67811a10ac20c4c578982315a6aec60f0b15355621383da9a83001c0954d238c3e12ec2384d098c9e48a2669c4e70d2132860fa8369013a39da642c2c7215d2dd63208f20932b1c347ef4651932a449c8c889b68b6b02042da41c18c0216f2076c5110ca1039e07381c101d92c7e37b87ab0f5a210c41a904d0ccd2c6611d823f0ccd291634d9076944b1a5c0b942098e1a08248114a0d8a6e18ea4c5c233046214d46a048958442030c2e68845220a03aa315c5cd0c2f1bf490c92208c2b1bf488e9220871b12f4235438b916600821bbc4571ef10b0e37a86fb189d042e08582c285ab165c20e42c18dba125a15fc2bf15fa0d5c56742bf86d60d4c5e042898c562a142ba8a82850f14d42c1424d8c9e0c2a084c7d10361041e8e38d67049a32144bc838306ee0e141c3838105aa35f417e872119a6225413f8273163e362c6de8d5516ea0b84695838b071a0a2414387730f1a0afc1608109020e185c30a900e912b0e048e38d6712f20b546be82fd07060e146918a43148a3574508472184fa465a16ac2f7207e34248e38d67070607540ee821704fa2c7c6c581b119a60b940cc8992849b2c6412682d51acd09361c38381049a32848c48d8b207e34241c181d503ba0e1c13e8b1f1316334a126d03f1a12040c4bc820d07060e1c1c08049004e283444a8a25047e36dc80a8cd31b521c843ba918704ce09cc1268d54941b25e41c38381163e0ac43078db7047e289c5068d5d86a6362a58cc979070a0e1c6be8b19238e359c17e8b1f1446348e4bc823b1972328258fc27322f2362a58ccd7d07060e141c3838116322c7c18c8a249a3b00ac0cc80a699cb0d845d24ac395862b6c18d8afa931706c40cc898a995f173c80d4c8993c230c42748c2a8e8b083c03f871485e71d14179920b1be90bce1798ddb077e36d43a290cf195e37342a3858d102e1ee44128217043600e4672808104ce151c014850d0a2616c42f28c89206d0bce1df8db50e8a433c65780291b9a0bcc1cf92271a46481c6ae8ce51bea083c03f8547102e1ed438a8dd1206a34723a2c3bf1b6a49746b98ddb244e348c6ae8ce500fe1d126b9c3bf1b6a497480a8ce501021d163a282f91a391d166f2839f1ba20b7c1788d731b3208440cc81310e861d1438a873305e6029c657926184ce32e26f2c2f92422347423c8de4a4bb0efc6da802d202a339281bd145102d0bce28885130092012c1794dcd87c2144428983e907ca028492e8dcc9ba3)))) (q (q (ReplayFast.packedGroup 6 0x27b426d89e4916f30c426d8c28916b13742748c42915f22bc5b643278a1e0c9c459c8b309ce4852459c9e509b22782303c53b0b8101be024804b00dd0c9e28689e70a1a37a4615430b96a627120e7c6471b3d033619381cf21ca0c2c36a80cc8bf3181c2fc48b18c5e1502457d0cb16cd219e04e8866915b1cc48c9474f81861f1a0d3c74f034d017602e88be9157062c34f90f308de0d2a314c09d0c51024e04985a104c122a6886841d0b3a1af20dac1fb0369229e0fd907f0361229621d843d056d096e06b8020815f096c2a040ab83f607640d880ab015e220a451cdfb20d11f1e0fb903887971f1c1e547858f0a212a44ec541109a160a44dd17b24491fc6013806c8abf156c2af42658ec21fc438a828504c91ab635682088027004c80348658026219234cc0130d31042600981088fa3004c3e84133802604ca44cc0131fd119260098648912f004c8854891802647c2446c013243516be00985ae8193004c06441538026054a445c01320a522260099094910f004c81e4885802640ca0ddc013037502f600980bc9107004c7e24541802615023e5c57522e10f0e1e187ca90fb15dc58f476383ba1d8a43dc1f5072d21e63218bea90ef0e245a448758dee2dd242dc1f910b50cae06290e0849b0cac12648738e02450a1c6c627071921b61968dbc81a3004c06846698dde19a2435c61f1a7d21a61a8919090031bec83747f3932a2daa3d9c707222502d607c80b4861f053c1874789805a464a3aec5770be10e5637a83948e5b031486e471983ea47fa0c9c3250aee064a386c1e105311ab63f9817a8d571ec466645c58e22408a2d6c5db053114fe37d90dc8a7b1ab435f86aa839f1b7436b81cf069502c60589166814b1be4052452d802603cc5c7451b85220ac228bc66b0cea1bb2259c52d0b5912662fb86052469114623d84791eed110e3258564879b00bc08283cd07690eb60e98df087570d9c4f64021802600821d4c4e109d6139c63b43a786c22d521cec1f303e207bc49a438b89aa133c34a8500837f06fc1b3836513e906fe5b9836d1339064e37f90d2803b007472983e71f0900761f283e31cb9006619c91048027007425488cb002600620a3c3e71ecd004e0098580828b391c1f18e4e819f0f941f48f7280270e2c009801d244e06fa009c145002600640fc8fd1102620d437f814707120e2c15a8193019e17142f885791109064e1c58145002600640fc8fd1102620d437f81470326145c8c3438b828e004c1f090b3003a12a41c54145828e42cc00e84a900260f840a28d0921620e2e7d5829d08a10826323875c837f051c00c888d063222b20c9c019003a42c468481450e0207e4251801310f2222485a8886828f007485984a9094600641bc801305560a7c8588d09028a14140fc870121b2450c406881310323f1c3d8814710d621e4444887d1a32030c189814910f61c944618193027621ca0a3c0190632229a0a2c01d095200644458319115500668ad801c8027004c254801c8027051400e80190026051c03d88831172456c00e88b706220c7c18c889d114a42bc0a782c721da22bc8558874828b051c0a28311003a220c452820306320e2c3869022828b00742548145003a051c44188b9215e0c7c0fc889d058e22bc31990d906ae22ea0a3c4ab00390516188801d04120e2a066c1d1204502de1f48f3c81633f24400401f8642454a00ec01f088606fc467801d073a0e9c00983ab075a22c4460886911961ecc87c88b3094223142598641016221b40fb851b10221fd43f780cd091221dc27e80b7028a051c7d08eb7005a027404c871d0e663e3c68e847e8163007c25088c50886232c3d988b3119e02c4066881111c103360df88b103021e2446786410f66230429f87f50eba229c38c86388163007c03c80dd119e128446286410966110c46587b311661be41d683ab037e22c487c83e1074e0ea443b84fd0e5a3ea47d08e731022012c42988430a8a197a00fc443037e233c29e83a907560eb444d801f1162232c3d988b510ee43e439684fd1032225c3d8916102a2229c24b86430dae226405882670b820ab41c58369093102c68908788803f226c0fe84430f1206fc00e853d11620e0c8958181003e099c13080cd0fda12b200fc789037e22c48a881fd088614fc00f83a9075a224425680b122c242ec09d82d89137110c46783a9075a12b489a91610c7e232c45a886d114e2fac44248998f1206fc45886970886232c46088cf11221af42dd90910aea233244bc4ad088712744678443117a23147d5843b086a225c4668d831169110e22184b391823ed43d944438886129c45a444388860f0c462444388421e248c488d3119e0ea41d583ad1f4e37142908fa911821ecc27084b30886234240fc4e50d21206e2e5911e8f6706fc1d583ad116243e446447898a7e18d2371c3250d2106fe29f81bf0c69145e44d87891131126618d87b2837f06fc1d68c93093221da269c4d300d912660df911709ae462446788c111961be40f9908b101e1d3c37188a3196a22a20dfc37b119e06fc46485070d1e145c221849911a91f3e320881f02f51266347850706f6233c46084e111ae1104466881b0f9e05ec24c88c491af230427083a9075a22d424e88c508ae0f0c2908fa88887111c22188cd116a481c40d87f70fca3e9477c48d58a2e) (q (ReplayFast.packedGroup 6 0x34da6b1ca811a8f436c52f4cfd99fa0e0c26483450a2d13260218d4685d7111c222843f04ce17fc3088d63042e03f407880fb09923f8a0abc65902ae0baa264c2671fba0e1408684c9110d0bae18682eb1ba1360675e8e15047e3a426bdc26f04d635bc700823f1d11226e5da8c1911362f626b1c445088e0ab46b18d7385ee0cea6b8cf871cbe0fa47cb4d6f84de09ac74b4d6ba35e0f626b2cf1b1cbe08fc7cb4d6381fa03ec81f92129aa7354c13782691e55354e7b2826d1e49353656880b704da06f259acb350831352656881bd04de0072264c3850d8212b432c8ac503ca3cdc0ec8497099211c2418ca551502226c52f405d80ba2dac192883095432944535831b1541351e3f683d89a6f300c60489d309d2341e60190a117a1270e1a9836b13850afe13382bf174a0d7c5f44baf86d20dcc1ae8bae9a0301843e84cfd84be097429a90e2819303241794ce197a216046014cd793ea43c2663c5a30a81078e0ea81e302e132ae42187fc994b1bdc3334c9f8df21bbc63e4c99811610ca649c5930b7d0d3e34f834e991b18648324c838c1a18e25cdc05b046107f60fe81b28473099411c484d83a621347f14ad197362b441f48eb48ad71c0c2b5434392ce0d0c52a4c77865243c25f5c265046d2f160f981ef12112e6e7568eb107ce3822076c0ed0caa15025c7c4e913312dd63dd88c296ab00e46c048e18a6a23825a9ce851bfa0fa47404b498c3234fa1edc55f07b528c65188ef51c420f9477d4a3194620fa41f18e1c9463386c1f38ef093eb195c3298540939b1c0c33685df002524d62ce81e491c314ec32d467f8ce219fc0f248d183a607844268170837b06f46d38e6707c639ba05bce3311a202dc71a48d187c60f9471b47b78f6e3d920b1c15d02c6077a00ec01d11a23dfa46ece0b1d45236604e89c68f6f1edc7cb48d7871613f2243c8d7090e271246bc36b06d2277246ac465201a13ea469cd4906d20dac4b848d19f120fa472a48cf83f61fb22bec64904ad12e635a860c890f0dcc5ec44858a8a15f216cc01105b1057e0af816b03bd107e04580b881ef1f440ef40ef81ee03bc0ef41c5902220343fa87f9090a121c36381c509710c9e34c841e85b30c9c16c45fd8bfa42da20fc59d083d2336264876291730d1413147e38fc60e5a44ecabd12e62abc55d924f141d226e1a990da912f074c8814887870a053c0ef484d826e04f4068483788261a749248432819b0b1c06641d789d6075a29ec4eb0a791fc6068829881270a44049405b80b6015c0ef47b79dde3e2c72f86ed0e5e1efc64883bf1f0d1bb6025824107ce1fc230dc8b90d21143631a86e70c36187428646e79f8618d202eca4f14622dac18d8a348087010c02e455f8086157a370c043113917e602185f88933010c24c45178086145a2c9c0430b25131602184c48d67010c6b946a98086413233cc0430d6505b6021816c8bbf010c2ef462580864822311c043112d186602186228c1b010c91a4239808608e22c2c043205515ae0218fb28aab010c641451180861eda287c0430aa91436021860c88cb010c69b432780861892179c04322ad045e0218116858b010c4264265808641ca12bc043110d07ae0218fd6821b010c08641e580861bb20efc04303d5075e37786a88087010c20082570085028630c82c48087010c81a80a08087010c0f281d702e20c9c179850d0a1e351a050c04320f9011619291ba808712c423282650ad6028417a804503ae077c17b8cef008606c466b8d8f0b0a3292232c4b104ca15ac0508511191a00bc0228679020a11e423287bf0e9604c40cc8c9e8cf34844655451184ca15ac05082f5008a075c0ef851105ee48440218ce1036236542c2c23f03322572288c3e90a8a011444044b1807211b21d2c3ff0b1508762c2806f8a6e18e2022d211043a011416f84b11ae235942048c99074a0284021806f103a35aa037c23f00de087417a804519fa009c23c83e9233621421d2c21d05ea011467e8027020a0e9416f881d042e086c6b58267001a00e42888cc71ade0664025867904e6353236dc011244919e63a287310f1112c637081df09620d3416f889a88cb151423244b185be101613982168697233410d421d919e01146b1862105be1b9c0f2834b0086087c18682d900220b5c258821c86970d2c20244b18dc2077c258434b919e011441b8d62808b233c02282e5069640fc680434b8ad6099633c86da808b0ae410888cf05be1b840ef88d1020635ec1a592110812365464f8619004e234c05080430812327c024823f008a0c9c17992111b2a0e9433d909907ee463c1f0853b1b4601b43938bc504ca354a469d2110a1a1b9c33c821b001a14441ff913491a3233c6bd82f51a0d233e81f88cf05c60b8468348cf85be086c00886e103be085c139834d244a40fc6b282e719f923360068234906f19dc8a7451384da20da288c5110a26155c1ef48cb8ab2161a464d075083d23162ba857912dd0c2e18589dc9187151401783b6917f0c945cd48b7825a3242202c1e503ae19dc84c840502e11b6e1ff9098864f135c37086db0a1a077c28988bf116e1af42dd832724be113a3cfc6410dee1e7a460c29f165922fe26b81df064e41dc10b48bd8062470c03d48bb8646259a45bc50d0a1e22dc61e8c4909be30aa45bc8b709ca136462148b9916a) (ReplayFast.packedGroup 6 0xabe157807105612bb66048bd106da274a573cbd70aee2f5256fcbc117d20d544f64a9995322a6a55dcc030d222f424eec36706ca2772553cc0b0d222f4a534c4771f010eae1d58b4d13320db45b643ab87562fa41b889c687570d941d54a6794ce3abc0ce8e80939f46ec4e74a67833e066477941d983b22a9a08cc02f2179045608a81188acb174c2b248cd94d2299a2dfc5930d5e16fa08bc8cd022d28fe5b58a3f146e15dc5ad4a3f8af628fa144c28915752b662cd841c926b4224306459b8b3624d256bcb710d222d3a2cec59b0b3a19fa56acac10b7929a62bd8a6917f1299e5348a6692f725ec56c4ad38cae43aa566cff31b9a4582560c5350b0d2af627384e513b9281e50d8577160d25b61b68ba2918b2314503857b12d92aee5368c070aee3012534c5790aea29a255cc9e90aee27aa2e0c6b50b26170255acc2f14fa15dc6164ab1989e2f9c1b689ea9553419c3e685770a712a9e0e881b08c530da431443cd88f20f32311c1fb0c451f2e37b87ca8a2700b4289469b807a33d2167c69b059d20de37b8c9e84f309e45aa45d98bb220da181c62106052a962dc854084cb087c1324aa38de217aa548c029206d0fae37c83ea95131bdc864480b8a8e202a3fdc3590ff5298e57b858115b529665918a5f04422dfa45fc8bf17060c745f64a538652217a1a1c343150126ae2fd860b0ec5261e4c389ab0642201454249ab94be0c8c5f34987947220145a64985a27a273a20bc4170832260e29a8981802a08d24bfcc4716ce0c845f1451995221464531497795021d6452f41198232077a167c2cf06910d0e1a18a8685b30b6410d497592ca29e41b68a5c913b273c18e89aa90d32274434497394a6290c18d8a588e3725cc38d8b5106b22ea238dc71b06ca2d124b9c9cb0e3626f244ecb9d06da0d5452d486992e22f2c4b142cd859a0d1a1d3c3a71679207e4348fe690030d545da463f8a2a18fa3f3cb7f16462f7c5e88caf17b51e164cb8b4b06da2d7208bc1170d6518fe31f8c888e5326b41b68b7c8c7f139427389ec8a5b1bcc89f90c6888f3dec7b640ed81da0792222c7050d2e1af41768a8920d110fe38286bc85a3024420c42ad80b608d2155cafb15ee2b6c57e924f12f90a9657b8adb15fa1ca44be40fd897a13ea038c2ab00e203f450c413d86221602038c44700e103ce0f8839680e301c415580fd055a2b6a077c361159901c60388e6701fa0aac0778805103e01c407788050406399c15580fd12e616040a78abb06a2386c56940ef888a03bc0388e67055a0aac07e809501e604f45748adf13062c4423281f1064a1bec2bd863f1ab504f6079844500e2399c15682ab01fa12b42c0831115c20c948018ad481e71114038820301fa0aac15682a5087e04ec2968fe315c20b442c08aa916222b1c580857b044220043c2905e81df01c473382ad055603f40778aff154e227407e82ab15da399c4ba832503f20e5c3d390250f5e205434882a50fce10fc194813c81df01c473382ab01fa03bc0798805863e0c945b540ef80e2080c73380fd05560ab4152852d027602ac7f18ae10b022aa4589880506ae2b4c0c080ef217525d64c2836d162903261aa91ca80e3399c07e82ab054a032403884450c6639b438081f9094625d418f8ab115462ae421f90b5156925d607e82ab1cce01c40648633103f160473640718e16080c038881f12e60cc4857864f21fa04d407c85ff12fe48924b9c2ab01fa2bdc2c0831f06322aaa168cae9154a2b045738645044238d2064ce6701fa0aac15680c915fe2a9c25182d1063225d455e836d12e525d64ba898715960d5485782c715ad25d61b6835712ee32144ba42d183f239aa064c20300e2207c0798311063e0c6455e8aab06ae42bc87e814f155a0b4409c80c8903f0cdc09d80ab21d903ce0798b13161240b434840f386ce2aec40f8ab680e3080c079807092ff235482d47e79cce0ab415282ab01fa260421f813d200625fa09ec7e7027939b655d8365130539ae38086450d221ebc40a898095ff40445894aed8df61bd458a497b95da0db44bd4aa786ce0d944c3498189ae2604455897f92fe1f9e84587e7130d20161c2897904422b1a09ecaa715fe201482f4137826e397411d8f18826f090411e8e28804304f409b8020913b22745b54e67855a0aac07e84471c6f2bdc86d8ada9c6b409c82f4ae1a10e2b8418c8ac89c672b6486d8ae8916317442e988b0869f43cc237834e9c3b087c119826592f2099270dc0f105e5382e7c28e53047e3c526f8cf0f047e39124b4ca7914e613a44b242c9859225a203ac35306d226ea038c07100ea059c08449d589d227526f4cbdd21b630aa6e2c2c718ed36f627384e512e122ce4598c3d185613844f34da795022ebe4b384e714f92c6e306863481fb182407e46558caa1592527cb1b14bd0176527805c92df25bc4af831b12c527fe26c89fe93a309b479a49c39d2609ac74e49b78a6e18d2125c24b14a90d7e5d789c3136e0d7c4e84da384d63a526cfc04b00923c5a6cacc07243e29b26c7cb670d222d326a4c59f03c90bae175821699fb29742c08a7285d70bc485740fd81f2099c10b80fd04ce0bac2238445055a40fc3198b9f23e6363a07ec60f01f6099c39e82eb088a10fc15280f10bfe03f467e8d4d094635aa67ec2670e7a33f46a44d8f890e))) (q (q (ReplayFast.packedGroup 6 0x19ac2324279842e06be02e8279055212a431981af1be20aaa242c97b1c6511864f8809d129d09e62e2805d11620be40f1851704f239b410c859f08c109e602e807105f241fc17886330b8a12a40d7834704f2229c15541af835e09fc30781af0552099c0cb85e5053e38b4390827304ba2fec09b82bf05f20bc416cc07f238a208c41488210e6a34ac68e8ebf047a3b5a152c23d048238aa0d7c6090c1e01c402e85c51cda09e412e81971c5a342409b826f1c49065e304903f0b8a183c02e870b035e17fc25481971a1217940f188a7175a09cc1338cf105e20b620d7c197054a06bc45342a580ba12142e284a9149e017430784850b8a12a40cb8bcf054912163198216832f01c42e2827d04f239b43b8405da07e01740cb83eb9baa229a0cbc05d032e06be09d911a835b00a4024919e832f065c83d805c832f065c2e2805d055e2d144538135027206b40688162832f01740d790710296171403882af0bfe2f2a02ec60f032e01741f582a90b7612142d9849d040e10ec44e83e1019e2e348dc45b3890a183c0cb805d07d60aa42dd826707c21a8473380710bca112c44e842111ba033c6ef84270b66208c41487c10f7a478c7248f7519223da2242c05d07c214846cc860f032e01741f582a90b76148426b826707c21a84733807122e628b42424519890e25ba242c42111ba033c6ef8427245e2e8c5f68b9d1fb5111e45f851887d718241f585c5032e227430781970b8a0fac02e83e11cce148422381bd15a200741378e34888f0f8403891730baa2d142908da90dba20f21f5c60f00ba399c46e80710b8a0fac2238d7709090fae26b85210eb101d603a920d138d01762e283eb11b2017442f86530c7123661f585c5145a0bc4849489da25220f642f8a2c90632cac83f92588eb31d6456d869115ed1d66452869111b10fae1f585c514be29b42c0900087d7065c733860f0bca1d642dd83ea8eb3183c73385c504ba01c482784410c122a6c53188a504de1d6446c448580e2179424245b589d625aa0cbc609032d121e44e8325063226ca155ca5f15022a1c4b38a7d06da429a0cbc19705560aa45168b812125065e30782ab055220c40cb8a4f0a42111c543896709d629f20cbc60f1062377c0678e6711ba0f8415582a904ce17945d18273005a151c64491f7032e3fe4558849d08761484414857b090e111c39a85b51ee920c630782ab0552399c2f283eb149e12742208a7114ee29e44b2883d14b90fae12e8a9b174609cc63a42bf8a8e150c732823b1e39065e06783c117462df48fb802d0a8e163c7fc88231052208439a90512346464c19e8067032e273c1f58b9885570afc2e28207055628b4849915521f90afe15f85c51d150afe2e282ab0c1e28b44c39093058e0afc09b88309d172bf44be8af721f62b6a452c947013a279a433c1f710cd0aae733860f00e2179424285c51cce183c038825d0556127422088a5209e35ac06742ab979e0aaa744c91f1431121650c891f11ba1212742c071089539ce2c7858d1e6139be15785ff053139b615785ff1b8139ae8bf84329b531c140f284931b51399e13e80ba9c27135c9174df19c2637c271acd991585386e20984fc9c2704ec6ea49758aae1f6a4b4ca5d12ea25a49164dff97a224ec6038bff003e2d5a6f8c13b114d37b626b8d8e9bab02cc0568dcd910641c26e0c8d105312ace5598afb06422b6a6cccac50959121e1eb83d9028f14d48ef4145890e25ea067c147019e05126bbcbcf23ee067c4be44c5891e13126a9c5d108c9352621581de99eb183431d45d18ba2174c00948d991b224ca1a1c4071fc9092e514824b068533c654d8ba323ee09745be854700fe3fe4411882910421cd46958d1d1d9d32666ef826f11b9247e4b3809d120923e62cd901891d3021464c478591f2247c47442b185621e12481c90311c60db4486454d99e235242a64485890a3a8a0a3cf6f028e391264fc02d237d322679483e91c5d31d65be8547005a3fe4627cfef07652fee709824104763c12242ce051d3e00a4745854f1d46121474f4aa589721abc2af8aa497db3dd4788823f1c912f567538f2d04da3e1a5e9c6f908b92f3e8fb8a9b04de097215fc2bf1aed2f2e13c80390fe112ce1d984b309092f062718c74976f00546cc4bb5853e2a2a511c31b14452eb653e8a8114be334c4b34a9b9ca23c4c11f8f7c93c30a7c11a494b93c22f741aa8bb6925f24bc4a549cfa376273a54bc6bb0b8529364f0809d1281291e13282ac947b3b2473f826d1ddd0c5e5268a9b062e28f22e2c2050b8918a606286288ff728f454a8a8d12d6295c54b8bc50ff528de53b8a47062e28da5d4cded12152dc62f08fe501b2480a08bc11703bd262e06b90e89307143c2a0425f8bc2097a05dc0710175097e06c829884bb2dc46ff824104763a3a066c29113160abc066825f130609725d1cdf11edd262e148898a861327d4184415582aa41825cec5450a8e3df25c1c029005e385a5becf291c5e08fc7804b719d46381411f8e8a9387354c4e18ea496bb37545f24b5b856e0abc078829896ab418c9104b51906a2c225a2c381167b0e1c1574b098b5617b22c3c5570b0d045608a82da960337045414aff86b20dc45e749ff81522f7a4eed1ff072e2ccc63d43a9875213944ff49cf939e2eb41b08bfa856327745ec83711389) (ReplayFast.packedGroup 6 0x4340b1808f099a06341a2820b21ce1af428d81450196234a0a5c0b70a5e082c0a5435d94f629246578a7e829714bc10181710296078c87e809f016e10f429085250952129c24e8071055e0a5464683b905420a245168f6f08a23b8a150cbfd183a30b461390d7185d02de04f80b700e209da05bcb45013e14bc03880b709561cf44ca82af0a360a5410b82190a2e18cc007859f04c61a7c27f8a6711660aac15288dc816f2d1404f80f10a5e080c39e8b2b042e43f40b8907f2426054421c886b0b6e0e2c45984fd016e0a841cd8cbb148a18d205bc0b7145a06267b684511dc1032e12e8c9904de38b205bcaf1031237a204fc071013e129c254858b013e12a4253843d0a5e1274101807107722d145958d6b21fa082c2e08b4714b5027e038809f07fe19dc2c5409f968a14bc1018071013e02dc84f86b50d5e2cac10b90fd20fe144459f40b7968a19d433585bf1926164c4ca85df055d027e5a280f10a5e080c04f83fb07de12ac250886b1656085c17890fd20fe0d1c05b8a190196092e57e8af712fa43d456740cb84060e6c57089b2816f2cac83f821705e20d1c10190fd138602dc54f8b9b054228b205bc20321fa02dc1508bf3049502de4e18973164a0d7428c409fa07e2d14297820300e2037487e817120fe484c1dc84cb042e086417889950c5e18cc0118347055e222c14285170d06032c2428a31037a2b4405b801d00fe321c0cc809f0ee9032e6a6835f11361edc4e280cb0b563052265c1510e262e342168b3c883b132c20e4b479a9a268c4e14a9f93862a7c09b4ac5958a34242564abf863e0c5455f4b3f80e232d404a8b5a854b0a9473a823b1e3d2cf64ca8b5a8b83170484f4b258f6e2f546f48a3d210611e41368f32830f1a540c349c593ae436c4e24af38666085a24bc2e1092d2bbe59289c486070c0c823863695772db45c78b6694cf0afc71b8d7116ba436c58748dd9576377c46e826f14c526ce4e189b2919329cc5778c168c0f437c14c825f2271046e08d88c88b83181c2e048c98122131c46444cda1e64164131869d09992386470858114cd2b9e2ba8b1e94cf233457348e195de23845334aef8af615dc60a4a998b022a6252dcaf315f62b9457c90d715dd23862bc8c1682ff05fc7dc88e115b11bce379851e86a70d4c1b58a5a95ff24cc348894695db368c7594a9f9af62a7c1348d80953f3d04783823f1c71196e54f8eaa8b83490c32d85c085af164c16b4a9f9c0e08fc7464a0b84422e4a2e1c27f0b8527d63048a9e936701d471b43a1873e0e847cc496d88ee3daa2f1c5930bc5253e28285090a1631522dac96d0b6a2a722efc0130c92177a41bc4ab0c7907a641b81e890bf05a442f81b8916b2d9c5b084e516d922a61b08bb88b7b46ac2de86750cd6164a41bc8b513650f4e2ee83d28f3f145441b45b38c1e16ca0a1c6fd02851c8e284879e87970e841e544df811622a21d4c72318d107a60f483a909bd1c366ed8170861b253c5018a0b09b627f2165c2cb13ea0c34445870c95632a940cf819d1cf9253e4a784e909ba31e2552ced91ec2066c74e4a9fa41609fc276c5c3196a0ada03ac07509d929de1f78fe494e33edc7dd8d01036d299e63d858117f1298620083ea94bb16045f342e18dae0b82527c5e1089d28ce0fb90309383076c1c54929864a0c7449449b9807a15524dacb1f072d26ce8408c488ca319445b540578e263f9402b498589c2310a187c30f0675045e248848f022d25ee6068577181d122e7348e7107c63982233c6af0d6a1892052c6430292122c23380a492df1b2468a496d9b7a0b221adcaff14160d6c4e0494f978231fa4a2c1f30a3d24ae3be8bbc91b3003c10d46638df2198a45fcb7b17120d544da4877926a18e240fcb3f16960d544cb4627a0d63e0a187c9f5061d0c2e185862712da0cf41b0830a8ca32d1c4c2455d98360dc44ed43a7874e194443b881e80af2a2c118855d00ae10ca1d3c877074e194241bc8370de61bf464045e38bc6079212dc0d304b522c65a689c706b22e9232ac35113710c0e84d905d030a0c0a187c30f06750f4e1e98654915f159c6a4489d8952114a42fc50123da217a44cc4ab0675217e0b491e68bc709942f146ad977e30e462086ad172d20f64958931128a1ab44a1482997922fd41aa8a028e43387c3908a6707d23bf4400c1991d75126e252849b07b11fee12f82b48fa306740cf8b528eb3186483647219cb63e0c1f48f948dd3458c54f462790022f621a4cba717de0d445e142c985922a3208ed201023a0d241a386271bf5194e2bb85ec8ba3060c26744df940a137c4fd45bb830622ba2d9c3ff035509ee08d827a8887464c05380811e610b8636e86e50dd203b216ccb2912822e446178c2d0efa29f216bc55f0a810afe5768d3684f30b1c6e286dd069106be5f18a6113cd065e62785b080bb0174385860f0eb217440cb85bb1132110c55289951679065e329860f04f2065c2e2805d1a1206bc25585e50eb2174414f85b30c5a0b5c15f866b0952128c038851704ae1a5435884430e421fec6a3903f05b20b9c1708da71da91c861f5844b02720f5421787d102c50b66519895d06aa28d215fc267026e38b415f872104e640fc12e82d917f51d662ff805d0e1606bc67a8653a07e078a2d9c05d0b6617fc02e870b070606bc67a45b38ba2)) (q (ReplayFast.packedGroup 6 0x1fd43f78fc7237a122423f847d039606641f280e486f7207c56f894b0bde0de403a83550a1a419c3e686f70a7212743d98bdf17c20dec270817b0b961ff45ed8843086a1f2c5e845398f9a0de403a8355000224cc286906715522162074c37900ea0d5407440758b9e207c56f80750c66419a03ac65d00ea2aa45d2889d174a000449880750f9a2c7c38c41af8df60c946ad4075974a207c56f85cf00ea18cc83386fb000224c41bc81f1053e14e45908325072e030c3d7853f0e7e019c68c8bb1033e11040d7468f833a1a422f7c27f00e90dee1bd84e10bdd0de61bc8667800223b22f7c68f0a0e1f3a1bcc9c710fe1f3444d906710be279c333881f15be17bc3d989e513761a3c1bc849d13c61c8c29c45ef938e21fc3e6889b20ce199c0fa85a50bde227619285389137207c56f86330b9d21fe2e7881f15be21fc31989ea835f1a440d7487f80ea271c0fa86fb053e263c29c80c3064a14fc1cb80670f5e274c40a844122ca06ba333c65d0d9a1bfc2f2853915520c9433391d10e31217e8338f9b0a71173e45885cf13760d444cc45cf86aa0d945a040e98a1a03a4833450d938e2e941ac8b4d103e18cc56f40e9938e2e940d7807510be03a429c41578186116a074c07112661be41ac8b4d03e60a7c59180c308b62f4421b8bdb0b9e03a40cf90c7101a204c8128fc7108a03ac10f8a59047608fc0ab89fe88b71be4033845a81d3030c28680e890bf197455487cd000224cc42cd20f035d20ee0008932903f207c5d589c6903f0db467247e7833225f2130c58b212e017200acbcd002a09823b1c3ef1b151cce1d980a70f711c4e0198ff08e2303fc09f4557877e01721fac55707ea47f2053c07f1f961ccc41291e1014e0d848eb43718122057a1b3c36706e20db451a436792ba0d9c4b146c78cee195431a46b58b1e163479f46b395b2006c35946a983ca145c341d13b037519f634991008cf30004229466f83f604e40b38a708cab1adc358860d1305177e200858489f313e42ef8655202606e232ac5df09f209f40dc463f8c0e3f92317c5090a0e30ca2fac7f10565177e09d84a90e0e13e43ad85dd8d7a01bc05e45c9810213322e0c67b18c516fe8c9912523ad16f600082b28b6b07dc7e044b98e0a1abc2dc85f50972260a2cfc0fb0b2700cc6e44583800222722bec15b03b1157e10f897904ad112674284488aab000415b451b95ce1c62288c2050e2248aa286cfc710261a92267c58f04a5133601685c922290d061a08ccc859316d416443f19f92039a131c57d0b0509862ab83f11aa90346131826101a21aa2265c5211d0a47ba24ac67707fe1432248c60f07490b06066821680f7004400b807a84733f9421981db03a60784160823887a70f4c34c44859602286221ec9d11f2d0f7e2bc8c8087172c142ba8b0686bf1b346eb4345892234fa077c0ef15c50a560cc8eb28453153c114421d8cee0872101c58b158221fc56a86490cf107f6453813b206902ae5b388b521422d32000c0fb01f240fc00080ab0cf6229a055c0ab0002080c14a907f242614840fe429585ee0a520a5c8e1029633f214ac295054e085a14ac0010372148442f80ab00e247bc25691e70676196414a8a4b016d02ae255903f068a000410180ab02e10d1614a852e861f1b1c3304307860e2b4c87842a18abe0f7214ec10d028a049c51f40f19ba245a41ef408f903e2bbc1b286548003000407884ab094e0e141c08a2d12f20e0c1c2838707020c3c52c858114162cb2000c0f107f603e400040798a72358a000c345011e03c403c8203053a0fbc1ff82a1054e12ac13380dd04fe09cc81f90fd20fe2e6c5168000868b023c139903f01e201e415084a7011e0a9c83f835e861f14e44bb42e7a11e329215fc6750cd6164c44285bd0bba1abc28b41e385fa290a078c08f054e0d1425480f114da33845e882bf063e18cc5ab40f1868a03c407d82a10406078c1c290fd061e42ba155c4290839078e81f8071068a12a422480fb0542078c1c5808f053a0a8407d81e3040641fc5cd909d04e609fc15582a701e20d1425483b9094603e413380dd0cee097421e88b3115612140008a31003a0b9c0cc81af133218cc31f4485892a36d429b8d3f099d10f61528f7b17450aae04782a7068a12a4155443988661076048841d0ec50aae6b1896714be0aac1b2863314710e2e27e85010d2a224428b435f9ac60aac82e8538868b0a8410180fb068a40fc87e434580e2023c153829d068a268c1af843d19c10d7e4d18449093a1f9c6038289180a274c37d81f113690d1681f808f077201c42c580f1054e03ec150820320fe484c0f1843d09920d121aec35d14510d1651680ce861f00f417785548003033c5d1825d17062e741d987bf0e6e468c0008ec703323c92150c67b011e0a56153829d05ee11b41fb806f001a14ec3108235061d06360408858829723344708a98828b23144b289db0aee2762086ca6f107625ea047c0fb011d032e49a83f6811f03e404740b78d6e1ac43b1409f88f629a2047c071016e0ffc04784a90b15023e05b83ff013e03c403880cb021a19bc33e8995168a0abc5608163052a023c45c81e4821b01c42c540cb816e0ffc29782030cee484a05bc09f00e209dc04f80b7087a148429284a9094e14bc24e80f1040601c40a590c114b60a848978b450512) (ReplayFast.packedGroup 6 0xa470c8177197209cc019800107c201ec2fe87f10922183c6be41778052386401980011dda05dc1f083e3052905de7618eed005238640b784011db208f453640e18f6a1c5c67584210002100c30788df1ab9031e2a383b280530ebc031802907c20f941f48ee91dda0fd40bd805d05b900a63ff8eef0a8e405473f88170f7220943df87370f6a1f0438b82270052340c68280c71dd6163404091e301460fe46978411099a03142e580e10de2138c0bb8689034a1d343a987df0ff21c943af88350ade410424191810be1031e3ff8eef0a8e405473f88170f7220943df87370f6a1c5c41082270052101c1878ec305823b246438ff92346475c14280c30b9a031c3788a8b051e3ba481291e5105d0c3e1c18eed070a08ec187438580921ffc2ed8eee870701243ff8eef0a8e17ba113c7ff1dde089c16090150f9d089e1338ec3044e0e14776852f070608ec76c4385805220021c1cec3044e099c03183af0a5e01741ff8a74844f012413387ff1dde151c00085e5102e1ed43b083811db222dc11d8eed05660a1411383ff0a910e06133852e86a7148430783ff08a50c3e2d98ed885bb0f841f483e51dda161c77442959b923ba20f3c001209d06be2bd81ae83c70c3c35341dd949a2bc20eac5d7149d041e00084ab08a501ae08383b900d5065e04c8714820f0fec03540dd8c86198a035c06b04fe2d12035cb45052a041c1cf8979041a099c0cb806b1b3a37dc65885470052012413e8273238e339c6af8d7500fe34f4053818f03321c7468f80ff007a0be409f406b832e041c1c28381238e01ac17b917c80d709cc13e835304e6099c4bc81d51936079c06e806a83ab25e445b8c95193a075464b4197852a041c81f91c70812065a0eac33f03c5065e139827d032e357c6738d9d1bee347c6ba802d1455065e0ea81dd04fa06c4019827304ce15141a9802d05ba0e0c0cb8da08707099c4bc838307020e1c67d8d791ac2066411e85bf0d4221a21c3c33f03c636245158cfe83c725e41c18385047a078a1a9c97907060e146678cc51982332417e833f047a290a16ec979070a35446a58cf71a9e0bf40cc823d12bd065e07d858f12f2153c016839f041a0e0c1c2838707020ad42f285b106a6065c411861307c20f8c410807b1b920b720f3c02d12f2087c37581e7070220042f2889a80d708fc03543038002226a16ec2dd1b2234ac6b64295870e0e040009184816f163c0cb40418a4201041f780b7095a437c33d85830b3e017205bc5210c0e12341f784cb085a124c05b88d7085e010400084a308a607ec46788870702462c14a8d7300b90a5600081670b9e479a05bc0b723d905562ac815484a712348ce40f38dfe03ca087c169052a043c297827d2075043e08786371e99043e36d84051e763e1c17b833f04a63e1c2028f3b067e0a540c78169021e3bda129c771155a09a4759410f8206099c087807f005604a43a188210f0e14c4129429582d23bdc2028f3b1f0e0bdc14a83030db617047a6833f13260664087463785ee18da36dc1691dee3e1c17b82e51e9a18de36d846c852b1dc475982950f990c0e20282f7208e0c0c19886370b82426a181c67b0605101617b84048edf000442f4083a4321dbc135833f0106133a400c3e9047e37d2374c6e914f10676400819d03363aaa400c8011f29226e15a885f053121fe0ff81b090bf09cc15b485983e2473240fc27f0b2e47d2359c4bb235a1aca3ffc00113e91ff614f90a48fdf0efc77347cf8b4a28f4135826f1cf11dfe7d7877e8f9b09a44be47cb9c6209bc70047658b9a0a3a3aec6f70eb90c3e35f830e8e4701fc2a3839f0b1e06540c8802510c2065c40b8a910de21ed406f8821190e17342f88839039a040402387448a47148c35b85008c7f17fc22945838956160a1fcc5471ff50b3606c863e830b061416643a387f2167a1d0c3a307411bd60fc80011465050e0fb81428967150c25946458c8a2772262c4c51919065e2a3819689b7123c8d244b78d12136c25b46d3800223ea1bec37d0dde190c369436786ce29ac520836512e11b9e5588aa51d42066477046d99812136c600468d853625f233ec53723a9192e32586ff0dea3132325cbe50de22fa2303c3ef084e132a2fac0490a8e0fa42f7c23f2369176e2a391b4858309cc160406b87d2151403580051521173e0188dc88b0b100c307858322b914e620080528a1b09f401c900489732e1c8f484330dba492a1e9c3d301d911fe0dc897c868b187c1a24059a1be097c02c860688fb082c22944678bb619f2225caf510810eee1ff844c876f000415a437b8cee1b9a15ec2bd0a96236c36c85f4857b39bc15b41798d1a0af40bc4355833a04c623d802f02621d941db41818972119a0a6c001089904d625480010956053409a81810706058c09c825b0895053633d8383030212ac2548449029a057c06983551fee479a0a6c181095612a40008453029a01741dd91e6829b41c40a684a90956112400084530baa07ec87e82370e16192c46a910886ab07ec0c081b1070612ac00090850166220c2c29070852b0a5477b43538b1e3ff48e241c586a6284a0bdc60f119503a62e282b281cb115c26c81c5215901d62f7837900ea0d542869067103e2b7c4a5837b01d20d54000893303de110424e87b317a22f7c5f0864108ae13840bd87fd0ffe))))) (q (q (q (ReplayFast.packedGroup 6 0x232c69c8d8d040236fc1de88030e2e0afe31b85871b4908062cb81c11a5219cc44286af080d07660298db3003607646df85431b1a067c351826f077a201c41391d71aae09cc595847e83b3014c6d981b307c2006c0ec8ca3004a0f9c6d284c91b5610343ee87d90c121cdc403820122da355c61f8d8c8403141c28286a10bf213c20ecc0531b66006c0d9860907c2170c6c6819f01f6113422982bf09f205120ddc47708c5014e0298dbf0d7606ec8d48de52296042e2ca810a8377014c3048dbe82171aec28b863480a7006c0d981bb03b201c41f08201194610240298d7f1a72183c6dc823d00a634e42048d7f0066433c654807b1b920b7c6b48d231b4a042c6d7420187c208046dc85fb0c16124c31885350fb508061f386071b4907662f2850b1b56478c2c687c11046183c6dc85431b1a09bc2d841bb800206cc1f091a08367006c81f83bf1a16132c10084f503660f446d28401093e0ffc65183b51b721f2439786ed1afe0bdc0bb81d9227606ec8cc41b38972006c81f83bf099613d42858507086a06cc61044f59a16142c27a84350a92277a27ac5050a92279a100c4cb0a12141461a850b0a1210d460f41b389ea060c10081b2899740fc1df8d0b0036132c2fb8db30336274a2fbc521099614141df903f1a16006c4eb854983323632265d03f0a0e141409d8c130306479a205c42f0a9d100e26b81b8878f10347f58d30877b141c282819f0d4613c21dac3c70d6632ca00dc01b196e0ed48608cd4876b0ed42018c8a876b0ef424a8ce9076a33b464885f50f6a32f438b87c106e2102c66c876319b9100e00d8167196d0ef61da83bd0806141c2828c3d0847127431744038a16141434a87b31846100c44885168807141400d8cb702d22fcc4bf8cca877b006c17c8cb6876b006c3ad8cb68383165c0c081c08037006c67183b519d20ffc24a86770d42060467684cb0a0e141423d802f0a8e108a1dac01b19c60ed466c83bf19aa11ec26143b58036338c1f783b508ee11ec66f8cd50c3e123481783bc876b0ed464583ef0806132e1dc8cd488070fa45fe43b58036338c284803519aa11ec46187b50fd2118c66f848d184d006e00d83bf19a9006e1da847919be187c290801b19d20ffc24a86770d621adc2568407091e152200dc5210c3e010466c83e3078e1f143eb80fd19da102c66e8d230976469400d84fb091e1adc2ed40fd8a42187c35d85c3234e03f42fb8516876b0efc66a802f0d8e322c0208cd9076a33b435d840319d2130e1f183c4880718042018ad4878b154c1e243b58a8e068c66e84c307c2100c1da855319d1130e28385050a42132c630842b0986057a363c6c700823362363c3bf19aa14141f283710e2e1ed429083c518160ffc67446b38a16142491c46a987de010a0d1c1a308151a9e07d80528d3314242828c348c6f142c2848f7082370204285850724760f4a021c48d084e0f644a7811b0a4e010a306c553018d143e287860d20f2123c25e81e48bf3067c6c643d38a0e141491e4239881a1f4c69940ed81da0f4c2608699097a158c11c45539ffe0f1a264cbcd084e023404884c9089113b62838505187912e6285850518450fce02a83f30e250fe68f18fd907f10eee01680c686e3142c284804b07ca0f22179d237238218d431c85530c6d0b5685c829b042d08e68b0823883631dfc422410986220b5446d82af0622236c09d81fb006609f40b381b9021206c40398183219e0bcc5628a2c85e718cc1c242d58002100415982b5062213b208ac2f30229098e30080fb0b2e34a41dd8453085610a4383837104c60b5434a84068907060c0fd8151090617e421784b88277148409d901503710d261a48b4f16860d5c5b9413b827612a427c863c8cff07d488841598272056407b40af8d8202bc13c41af83ea06ba331c24904e1016e02d85b28993149c26444ed855211f2043c60909d90216042808702bd01ae03586b2868b01ac1a243d380d60f4a0c0c06b03010dc603583708cab01ac354463780d61952318c06b0d8d098e0358262892b01ac24a42a180d60a822f1c06b0bc508e603582388c4b01ac43b420380d6080a15fc06b057d032e03580ca8c3301ac641461380d626e216bc06b05ad0ab603582ac82ff01ac0bf411780d6045a306c06b0eb1131603584c48bf301ac45745ef80d623e22efc06b148d045603581148bb701ac56c459d80d616722cdc06b0b3503b603580ec8b9f01ac58d44c980d613220b1c06b02c5057e035815e87b701ac1ed45b380d62faa2cfc06b0cfd15be0358b9a8a9f01ac467405b80d6016a021c06b0085152603586e08a7301ac2fc449980d6126228bc06b0a2d05b6035816c8a6301ac312450f80d61862249c06b0c19120e03587ec880f01ac28742c580d60b1212bc06b04ad079603581e483bf01ac0ef440591da27ac4ef8bd313cd0fd60358b488747446c17b902281df26542aa40c9a4021ecc661897d019203ba1c3ca5314590e1625484fa83d701ac0f5435f97ee15d41af438383de07c441d430f8c62150207bc06b03f603da16ec2071fc50a563a288ac8263040c1718130816f00b405b428f80d61234435422780d600040b585de834b07ec08441778c3e0fda070c7ef005300a470c80010a7200a470c87ff1dde151c7618177202a0e8c73f8ee9005a069407083b2834b) (q (ReplayFast.packedGroup 6 0x42e01880ee81f7286457d8adb0dc62bda07bc15b0c450016002837c81db001439140d1800a44b205dc0051fc102e600290ee810b00140e6407b800a2172029c0050ebd01461d680f680772acc01d82eb157e28541898a108077283c5578ab306320bac5554037806e30644eb84eb181500de55e89d5182100c633d827d00a61ac434b869300e202f436e870b0c5a22242a680370062059c0429149075a0bac0af817d057a01448bb403780a602f43168889007601742b186b1017613e42558071089223a483d80370171014e31688890a2d0146255803105063fb403d805101aa03446d640438002099c20f402980f6467200dc6770921001680a8004802b0ffc0bd4005800a148407680290036014c01685070a0a005407d810b033613bc40188070fd21eec0dd8cbf11860ec41f080430992373c33b81c0808700a46e980431bd5042e014813900a6343c1f78d8b0992042c6798d25191e17d44ba8d2081f7006c0298029027203ec0968d2107fe19dc0e08d25197e046c3da412d8036014c016850b0a0e1424282819b09de200c40488070e2e1d2c3dd8d330a5235041e7401581da00a409c80530036346c00a84010216372c2618def030e1c5c13187b5197e37ca085c401000a1494014842700aa263424d83db0926314434a8634802b04e468d80ed0052014c00d8cad021605dc6f184630fd61c7c3e187bb06e2214465f8dcb1bde00546f9410b995a04e468d80ed0052014c6c2810b1bde0fa442883c5025a372c3b18d428217014c1d783ff0cee0982076c05301da11ec23c8de30216372c0b180fb1bdd058e02980ed08f611e46f1810b1b96187c0028029003600b41ff8677092a18e427c818102c6061c38b87b5018e0f941788cad114600cc13d8226830f0dc431b8cad18de350a076c13900a6346c23a8d170216343c07d8d2101da200c08dc71706e218dc6478c6f19e5042e354802881f7014c2a2801b005a0f8c2a983b281db04e40298d1b075e141c28284950d4213c4076925a805300a409c801b00a600b4283850501f63764689819b08f613bc40387bb118632fc1d88ddd1bc20f840c340fb805204e400d8053005a10343ec87c1100e1ed407d81a30762046c1f0810b030f19dc300818106f5042e029801b0472151409c8def07a6348207dc0050a4e006c014840d0f821ed409c8053030e346c23a8d1701f634842a28c91248a323c1f083e30216343a07dc02901f600120c3c029000a014c23d84791bc6061c6f780fb81f612748044187800a149c01480530a8a324473b8cad07c20f8c6e5810b891a4814217828e81f7187c292849507fe19dc58e8695030e14c424789aa80531484002c4ed000a142428284a11869001601480410052001408584bd0a4603ec0a8c0010c7d03ee282850901f630d2085c10b0a1614146118509186a00145c389c10865042e282850b184600a4002801b0976130421484270a2e19e42828c470a1230d48b08b930d9e070c03888a515ee0aa45f1831b239d03ee24781e48053001400d850513ce03b4014819b1b2d00a609c802900a503b609c801b0332067c68d4005827206e425c80050d76054400286bb09f6001425c81390d3203ec30284990baa180c08580ec81f71aec5cf8452800b12e40c78505000a13b40c184f70d3230ac60180fb081604e400d8053005a343c23c8dc7092a12ec6e78dc307d20f1c9308ca681f7001427684f700a61a642828c2b180607240ec83e500a61a6409c84951a4232cc23c80fb1bce18fc22984bd091e18440f241c98272014c1d78d2524a211a412984951ba60f8c6fc40058a0e141461e84b9086e0f8426b818f00a6006c36886cb0a12141427b8005186a311462483d10392378455185452489072600d8053005a142c2848547018e16ac92287b5099a08046e1400589ee12e421b83e109ae063c09c801b00a600b428585090a0a109c25d81c90a8e031c58787b504ce1c5c26680050792343c8228dc6839304e402983af0da21b2c36285051a4a374c92883c518ca17ac63341638272014c692847b1be5054621b85c28273101c1f383bd02a2058c09c90d10392187c8368001094218fa0e4c1db0a161414611861f1cd504e61de850507ce05440b185f3177630ac09086cb0392070c3628c49057e101c30f83bd0a0a142c611811320da0f9c0c1813882c7101c30f906d02260ef4285850518460f9c25f81630a0204e62a7813904b5058e20383e7097e0ef4282850b18461adc287843102c5101e1f383bd02a2048428585050d32308c615840708261ac426a81db00822e1c2194413824205441de83e70a0a30ac203850b18461a648f585010d3a120a203d0f90a0a2eec36581c903861b148fc85d118920afe15f89e687cf13b41dec42302760544290849d225e47e409086cb0392070c3628509225e309c92a8c3b21f222a43ab415182a20ef421d84350da21b3c3628509093a12a45ff8c37187215d45c2911e877b05442858509093a307a1dac13b10c5054628281510a16308a0a8c42b02a2460c263816282a3109c34c84ed0826125c0a88698857f0d843ab4201800a48fa0ecc01b00a600b41f1860c83670e34150411b9a4a37cc08d8de080a7014c0d983e10771014e0d983e10036014c0ec8db90c1e232c69c82011b5610343ea87c3057d08066d9860f07c2) (ReplayFast.packedGroup 6 0x9042f284b281d303e417b82a301d103e617b873d00ba033416f90130bca0abc142821905e240fc00880a1048203e40708ea707d215144408ea91a5a093e30f80f681f303e483f83468143382470a8e071c02380c6fe85450b1e09ac19f810306aa202c1278e111c1a1dcc691878d0142383a13dc26f0fcd098e0fb845a815f02bc6e241c5812e0712130c59b083900c62ad8030813f027c313418187fe060212dc26d0b7d029e13580a684af076c21c417f830605fa126c3890c89090e2cd82aa83c3053c1834117822e0fd20e3c1e10689069e4339147038e069c40740af8cae02ba10ac087042a2614618423980a2454211ac387130d08be5b58bd706ca276a10ac4eb09c630a2101c535045a0c22100c5d70ba617544c08fac833f067c04341e38a8a08fc02691b483b31ffc4e1412d8e0604b42af40e9800203a20e2c12109ae066c23f411b8cea1adc69641138002082c2e2845280ab015408d40198226187c00c41c18002415a0d2c6f5073a272a0d1cae50af62bea0c4c18908a225b20cbc9ef20e100ae0158125032d061e32081ae830307ac2c441598f3e147a07acba9125203d207cc1c51ab2284a07bc4a320c903d64858937063224b2063c1590349022e04583bf1db5022e0ec808b1dca031c30083ff0405031e0458ee519b6385c0ec8ee3018e03d476f8c910f6a1f0413b8ec70b22000421081a281eb022c40f8ee4818f022c3048ee48117151c07b8e7d01ea385c5c181811dc60fa406387b9104a061c045808901f23b7c76385e51ff609ac76c40f981ea2e0c70b81811dc60fa406387b50f82076407b8e7d00fa022c0448edf1e4e103c21080f903471484227418781ee143473e418183b203dc73e80f906a503d607b8e7d01ea100413e88bc81ef00b407b8e170b0a3b8c0e08181197103de76c826f0b4a0ebc0ec8063030e068c771860f01ed068e137802d0a8e070464881810f72285c053823f034506b62a2823f0359076680a86e7039306e404341c187d20f8c70b83f31db9068e76082c11d8d061e1f08edb1706060476c901307c23b6c5c18ee5018e1ed43b087b90a8e060470b8e7d014e3b1c1608ec100ba061c14285bc830f231c1ff8ee28303099c13f827d04e63b9476c8e7d1d8e151c399417d8dce021a0abc6b10d6e0792043c087138e061c4f3817d0b01021e0438071030e259c0c0865d034615ec4e9815703b106ee1108a930f361da412141578302259c0d18087030e279c0be815713c608fc28889af15261e5c41f845e8347021c03888ed030e279c0fb818102fa055c05489e2830f021c03888ed12ce06040ab89e30c8211044e9857b00ce06bc4e382a3131e061c1e189de830f10ec043c1810cba259c55c89e902fa055c4f18641194a21244258847102a1ec441a8187138e0004476922113ce021c21a8a8913bd061e0be87190ccd05f60c389e902fa271c0c0865d000223b44b383231572266465a89ed0392279c31581c10345061e0be89c7062217120bec17d0301055e0ab89c7030e060424e89e702ae16644e341578cce12840c081bb0942274c0c0849d13ce07dc1af815713d1076621b8404830307640f189e9000223b44b38201138e06044d7831910b506064f581d90402271c4b3814f042a0c7c4cc824d030108560f189e903b208044e3800110b623b2100c99513d5078e4f5899503b2271c86d89eb03c625f41b5836313da18cc4cc41e383c6274c4e3807111da076414f8967131e019c05841e383c610dc4ef41e380e223b40ec89c713d6259c0f184ab13a5078e380806708b907664f584a913cd073637881cd1086078c33088570d9a17a20e6c6f11066215480b41c98bca26544f584a7010d07064f489e72442204c40c88350f622c241ca89c7132a2ae44b340878376274c4f48001010e23b44c780c3236e45ac419821f108621d44f18a09135e1df44b341bb8376274a043c9d3010e06ee0dd925713cd021e4e989e90aea197404389d313d215d400088ed065a26bc4b3864300ce07040e1c84b0eda091a0e0c5751949021e00088ed13a627a414d858b12ce019c727821512fa000465a8087246227b20ddc00111da055c4f481bb117626620abc1f70546259c0ab898e837732d44f686f9000223b48b28813106a15d480e8b0903471a344c741878712128c4f5849d06360c844f389af133219646e2818186f2436a0bec32512cd04fe12a82b6803300f417c8fdf003204fa0b2c3f10d49058e338870b0b3a1074215816c82b710cc7f2898a82731bec33f412d8dba1934150411b809e10ca085c4490bb213f207bc677216e0a1c7e1863081df18b4445856a81ab2dc415940b3800223f2056c2650469018604f80e080a3004c31082f10c7100c621683d6803318e4009c0130d5e00642dc86490a710066381863300261abc32a80130d5e1aec31687030dca222c44882d70bc6000415982810cde06e2009c6330026006481f90cf114d006627c8031020d004e3368703203e000400c8061016602b401882751106176c9268467139a004c35880d501ee0142030c0010cda18b43818061249a22240f286b105ea06e2030c57d0032000433687030c5a13e4445829f03ca095c35881b91f6e059407b822f00c20f542274019803207ec336862d0e06042c07782af11120b140f282570d6206e41fe80d501ed))) (q (q (ReplayFast.packedGroup 6 0x18fc224866b006a015438940358856090c0af40298882148401a8167093a01dc01484a90416062414f8cb8831328b465481e0805301c401481888203062403b4047808e040438a42c58a3e204c7e380eb0186288c51342bf95b62bec7cd8af6857b24545728067143106ee0dd861885770ce410542b389e622aa0cbd03f032d0aae81f86b8854f398c7d183e91f390a8e00091e324523fea0d5c60f03550a8652e8c46851f25bc296428391b21062140c3bb102e38120aace511c8a0554702424f8aea15e4542424785f218f2113c04b0206089a11dc18f0e21089e03f9141190d08564ca83a483d716842d641dd89ae18d4696861d09a208520ddc6b70c7906260c4808a834f07d40f888f682b3172c0ac41a3a2520b120acc6f70be105562898e2e826704cc0f5413fa21e28ea094d0cd0e823ec207fd03f20e103e635f86c90be103de246828081df238c48484e91219031e350863c8163430c4098fc703ee3ec41208502815304fc12f407794fa01dc5fe80ef00e2250403380a90622031c5ee820b185602c41518b290b6a3f1c4098739204a07dc061845b185e0bac5c8822122ca1b0c42240ef80ee19e40548311018e082c5ee40a9818e2f74058807717fa29f4000894100ce02a4003832d06722e446178ab510f2091c615876b02761cfc0ee80e6815301dc00080c717ba11f453e807717fa00044a08067018e2f7405882a304162ca461580c303ee116c61784a305d602a2063c0c714fa01dc5fe80b1000225040338af101de30bc37d859919420a3c61540ef818e12a42c08c2a818f02c453e828306320bac5c840b1818e2f7403b8001128203bc61580f914fa01dc5fe806701622ca2077c0011282031c5ee807717fa29f4254828303ea30bc8e6857b00ce1eac3b38246818f01dc5fe8a7d054e0aa414d8941185a2ca40338083010e07bc54788950de22e448a28c308153309c0dd8b9080ef01dc2558c2e80ef00044a084a7185607dc03b8bdd14fa19742508c2701de32d45b08323018e2ad405440c780ee2f7407782a9018d03be2538c2b0df2197403b8bdd0002250461880ef0552001c57881a711b6021a077cc310002250461581f7185a2ad407781590536204c5a88af081df2ca40008941185607dc53e8c2d0566443c0419147010d031e65a821680ef00044a084ab050601dc2208c2d156a487421a8c1c80ef30ac2558c2f000225040fa8283239a1ebc40a86a480e701cc03b80c6812b076c88c400983462862003c2a915e5000e003874b000600bc8ed80ef025203fc004847905421cdc07b80950b0a336c8ce900f04a612040aa84bf0066089a0aacf591eae3c2c7a7854707c60aac42740f781fe002404a919d09421a9a04ac23b1971001e3a58003005e476c077812901fe001c004847905421cdc3978155012a38fc07b801505763d4c1208f450a5e08ee80a8267222a3a6a07bce3f1e1212d47a9867707fe0bca04ac72f005e1d2c8ed82a1000611e4094800701fe03bc0aa900f097a467430f811b091e079407b861f111216bc8d38d2d0c721ecc04a4155805e39047a8861f233a094c2478f4f07ca01b41fb8f471fe608ec3768f0b1eae055433b87fd211903be017874b025203fc001847905421e8c07782950d420af431082f1049e18e215ecf8f05e2085c9128267067a0dd2077c621005e1d2c09480ff05e20a5431c8fbd04361ac428b80ef001a488c6844095812a113a15dce3f23b23d4a155c7170f6a39da150c47b00050a561788d86851f04ec043428784aa09e20d3c4e9034d0a0e53e8325185d046673b87bf0e6e066468e800902310a061eb83d90a6e490212dc4a108dd0946120823f06010876093808a83c70c942bb8193072e1b346dd41b5a07e06d20d6d03f07d5054e194815282ff0f7c60d412b87de10bc226410f80ce091a065c581188d020e4ca8281207e0a0c19990cf09420cb40fd9195217606e426b818f04ce09fc40e846d004620dc350870910fe05fc1f085c1055208740bb8273050e09ac000829b05b21ab441e800d0cfa08dc1f7828f010614ac065810f164229544958b76821f0b9415d833f172a29242bb8ecc81970e8481f81b909ae07ec85d813b031e0004070810301961dd441e9083021e01fc8288251052a0aec0618d9f17261f1c5ca410f9e5e3cd47968f0303c638c2065c7490e6a04ac22190828107063c81f826704fe0a041f08283066620748ca846d0046433c2e082a9043a05dc41b86a109420cb44ca870910fe05fc13982870536032c210800d0cfa08dc000828f01060b940d682a1021e096c79642a1879a0a847c941ad9d4e0f34754408381c206b473c8e871bfa3a040418e82835b0aac0878e231d8a06b477f42ab9a7a3f6c7654287857a0aac14342bd857a151c2a18f4a857b043c2a28f5a85570aac08783cd1ea90aae1508e9904b63c8a150c3cd0d6a2182147cb6b12462ce45b48a390efa0a6c58b42879cf63b442e48ed285070a0481f8a6085030aa4056426b8e12407a07cc29f08a503a6000844e815b04ec33c40a185ee0b7c39e90130bca017406680e904320bc481f800d0022008c05680a1050a32d415740ad819a426c12080ad1d2a3a9c74c8aed1a8902b612080cd21361c1435080f90d2a1ecc80f80ad054601e207cc54507d20b7c80780f91d0e220475c40f987d2) (ReplayFast.packedGroup 6 0x44aa41a38002244a0cec00111dd06460008952831300044a3416b8002252209bc001121104c60008942824b0004479411b8002245a08bc0011245040e00088e481fb000448640cd8002256a050c00111e90206000895880d700044784069800224c2026c00112ad00ce00089508033000448340178006090400540158b0a05bc019816f002a082c33c401580021a9c15b80f50299002e0508077002a01a40058015809a045c07e801900ee148400a80030a8a0ebc80a8e07207e038423c8e590236463430f801700d6397c73b8e570102049200cce5b019a11ec23a80e100323962066d03f202a381c00a80030a8a34cc3df8737020601340168e1f2326033207ec117009a01dc17c90151c0e04dc72b80810262396400a80030a8a0ebc070847b1cb6148408d80171cee049407e8e5e826f04c472c82f901c211ec30f8e5b023601aa098c47905f2038208bc1ad02072cac070804d022e040c097c2df042d045e80a8e07038a396c290802d002a000c2a283af022e11e472f8e590c3e046c00b8e770f7e1cdc0358e57010234c40c7812480d7136c035401787c20074129848d002e06ca092c58d0f6a1ee43e08825082234bc257916e82072cac070804d202a381c016801500062adc1788e3d020604bc3a38b74809b4054703804d1c6209b472f860904ce390c00a80030a8a2cac0708a971cb6387c0988e3d05e2085a08bc60908f62a5c72d404d84ce390c80a8e07002a0ebc00082c11c5204dc02e81891cbe01341f78191085e10b409287c10f6a32fc22985270a4a148408b816b1cb506461f7814c824b40547038421084e0492026c01500064054703802d0a8a0ebc72a801d07661ed43b0804d0aa238f417d905505e200447de418985820ebc02e827682d711d472c4125a3c6395a00ac60f002a40d400083a5132a0ffc34088cb216e225c44d40f584e61fea00ac2f70002183c00a83ff092217f44ca82b510be3702026c2fd009a08a2066c2731c6102861df8e5280e31c1400d80a302161cf45958cb90432017400680a10b661ac40dc807112fa2b0c37340718c121cf402e80cd0146042c03889c301ea146404e802e81430bc40388609003632e439e805d019a426c595888d01460abc085822d061e02f40d185a309ae14843b188a7024a270c017891f00ea000c3db824104da1f2a017c60901423af46b7802e824b028c07d4123863e0c84542410b8962399c01a81ad2025042604b8075003903b63048697087d037e003833a812f025c051c0070b89025e04b8bd0811f354c04740978212028c188800106620ca4076809711d624fc49081f106ca127406f893c812f03b40518331093a025a076c0ed18050426076813b1805028e084865d01da0004601849d0145042607f810901da43c415c8c07095229cc4eb810b16b20c7c25489d7207e0874605410b895232145d983410c66306207fc14f01fd04263278659020b0004051c3891b2a028a076c58101da0e246ca80130c9e18cc6a9808f21b503b6076814f0b020c4407fc03501fd03b607685150712365401b869081db03b480a8c0921f614541c4810912d2041418f90af132e0b1c18590da82130c4481f8035114d04161c48969063226b2076d0150a2a1a4426b80ed0db21a42076c2ab006d025e1c48d95012e301a06fc64123b9028e603893b012f454c5ff406982d20382027c311207e41ea023c61b1891002e23c81771cb1000e0018f630812013c78c820d00063d8c17b80691f2a1ffc7cb802f012e3e14016839f1cba0124023801d0a42181c7c6808101be00ac39b800b1a62028c033816901c2048c0928a3a81bf000c1c08f62808f000c7b182f7008e02161338216808f00bc72e80971f0a000c7b187ff1f2e0eec0278f1902160e7c10687b5005a012438a82f70a8e366c0848121099a2a4402380ed0322065406f81050246040c0428f351f223d243d7827320160e3c4368aae8217025c7c2802f0ffe3e5c1dd87b50e2e020403f8f8d1e6a16dc69a842119d63e22084c0031ec600bc070810900fe36dc79a410981c200f404b8f85005e000c7b187ff1f2e0eec3da804f1e32012410682f7005a151c1cf84cd04761c52027c0031ec605a40278e5d005e0b0479a80031ec61ffc21e82f700d23e5404b8f851f2e366c070846d001a03b41f0801d0cf626340dd40ed80fe151c07684cc809f000c027406980d2038400181691ec501a626b812100d1025e0018cef1ec501a6070802f012e0422017ceab000612c47b1402b8a8e1efc3ee882b07760f841514003a02a0efc7c2903f01c201dc23c80031f220b7c17181270c3e18ec7a48051010d000e085852109ae3aac188800100823e240c4800308a617146834003877e3e140b583bb0f7e1cbc3da903f01c211e47c8802f073e100472e804b00d2000c12d802b04223d220c4c3bf062200041f0801d0066114a0b5c7ff1f2d042e81f80e1021306740e4405587c2362c00e404f82de3d8a01ac4010c1e00ce01a86a7197232a484983b900663fc402780710b260a7c154802900c618442ff805502122a1408580f507521be40fb82c482170aa436e84930c1218d4709843e82131b740148167055205ac30485cf087e12b408b82e1021601dc084901b19c215ec1504055892601c42c986a70aca07942a080bd239100d6014870b00e2)) (q (ReplayFast.packedGroup 6 0x1c6047807082230174132903f03f60c22071c6110989036600882188127024c1c080850216076430783210183042c0fe802f84ce042c304802f05ca005c134826f1c7209047a040938b6e10dc13390591e72062c215809302da00542ab40bf9c3a2edc11840b58d1e436a053cc47064a2a0203fc013188e2a040c4807f0df6328406188c1057d01fe623853f031101be06080ea80630adc05a402d840e01ba015c5bd01460aba005c00b077e3912005c00b0ffe3942005d03f075e002c80a82c10055002e0458e450a8e017400d8e4f202a3814015802d0ede09cc005821704f609bc16f833507160462016c02b1c0a3914016854708f211ec7258e4d0036187c01883b30f6a1c5c3e0807f09021234723884f0582389a03fc46b234a12bc0c68e4880630f840678521006100ae7028e450a8e38bc00d802b00fe11e423d8e4b1c9a1484053828107c2033c018c48d095a0e340188516814f00b42a380a680ff00ac7228e051c5e09b42c7801b1c9e01fc2a385a5197e327c7df81551e421ed43dc85e7033206540cd8821104a321c8eb80c30d161cea015ce2f1c0a39140168547005632fc053c7b9014e002a015ce451c0a38bc136801b0a8e02fc39887b510461e2414091d709d6033c06c8e4d0eee181c290802b1c9102fe0458e051c5e01fc1368821017d03660458e2f1c0a09b403f80bf899e0cf40888e3b1a56002a037c14f007e05c202dc4a7007f05a401ac13b05f200d42548132806b0be40ae84a9093a081c01a8b6b16c62d5c5b483b50a4a0534037913b0d06360c1ee8b1701b2178412b81de806b04ec103816705f200d40438525007e016c095861280b7408c00983650036007201ac2f90952127410582e080532b440cf82a6802700d45ef819717a2004c2548be714be15ec41d80670276021c1c18029060e10ec0948bda8053004c2548be700ee00a4424819717a2297c2bd803522e22f7a014c03517be065c5e88641005220ec52f8067002604ec04383830eaa1fdc3d2873f07da03ac0e5848908ea11e40b24029832e2f44009813b010e297c01a8bdf00522f8402d8be909522f9c2bd86410dde01dc67c8cab0cbd016e0148be11076297c0cb8bd100ce004c09d8087011e2f9c03b857b09c2148434b81d122460e9466d8e74805300d400982b300522f940cb8bd1002604ec043838314be20ec3258a8f1646317c2aa4029806a004c387818b0d3e070c1038bdf09522f9c320802900b6155c1888331017e36c45f4405b8bbe016c4268886817f212c3b688490e7e065c5e88a5f002612a45f3857b0316070c41d80670276021c188816d0652091405f8a5901c6317c56d402982de00a20e1c83b14be065c5e880670026098c2548be70af6070c3324263802612a44c34197894e004a0b2c08707062e9403a90a2806b1274009c03504c6065c5f380131022210c5f1803502ca10dc5ed883b0df2117403b833914be07dc320834506520cec5f48d3b0482197a1a2cbe3006a059421b8bdb1076065c5f386f908ba297c00988111086190458c879916fe28b45494339832e261c5f18be7006a0ce441d426389422f7a0cbc4ab0069004e41d8be30d4a004c5f34165806a12ac5f38be510762f8c52f80e78aee483a01ac67917a220ec0b2808f17d22f8c0fb8035010e451c4098fc714be019c07380eb01860d14591403582ca4054224870b011e07ec81f8041077e03fc01a819700ba41fc1c280570982016a0b2cbe310762f445f38a5f00ce098c43c81650cf2030c5bf8b23068a021c02080fe868b20ec04e829f15b5004e41d8be303ee3f443798be500262fa21a0c04902f3163c03f802500da134c393872b104214cc0538179099d0cfe2e3917886772f8c37c865d077e20ec352845d101a018c812805d0676087c82f8b23053e01c219dc65d1076129c4c38be3067307dc2508d9317bd0c1e5f2864b0dee023c5f342e78c2e3f4436682e685c728c45688521010e066c153413382ce085c09990c100b904ce431806f13c1037684780dc820f0b8c57b408f8952004c08340618e421f4403040138c120c1c31983010c5a222428b83210cf604cc3198013014612ac1dc805d0f161a54335830711660a9c0478d068643100400a4307932a18b41908889060d0c8635885168287050c863423984720c82198c7ff0f650746304843e82e71ffc0b941c783a2071a135c7ff04d504b62b1812c86131c3402e42cb85960c22190c7ff08890ade81f8dcc815b0f8405680418cf60bdc020409580ce002a020c0950082069204ac13b0892175481f810b23ce44ec04a41a5a07e042c0dc40a1856e1bd405081a4845b08b41db4313810e2bec04e816a860f222c1db43018e0e12a42ee42fd852e0eda050c1f5014103d604b80de8003000407a42bd80020af20d3c001034d02a600080a881df0004077412b800204aa0d2c0010349035600080d485f7000423042f580023a220eac00103a90bce0008afe85cb000448f42e380022292170c0011bfd0b66000890285af00043c242c7800224ba162c00117890ade000839c856b00045f842a38002239a06dc00101b50a86000892484ef0004493425b80022482129c0011209090e00088fe8477000447142298002246a10ec001121d0846000891883cb000448841e1800224020e4c00112390716000894c8367) (ReplayFast.packedGroup 6 0x34e0038582819f001c24240cb800e1892064c00711910306003814a817f001c0a240bd800e043205bc007049902d60038288815f001c51f40a7800e2312051c007137d025e00389a4812b001c5994093800e31b2048c007140102360038c728103001c0c8407f800e020203cc007178d01d60038c7a80e7001c0a64071800e2cba035c007189501860038b6880bf001c5de405d800e31f202bc00718b500f6290803c808f001c1db403d800e015c0748427008e00f4358808f00ba06ec92c80d480bb001c074804704e6097c01e86b7011e186465a83b680af001c01e86b701d2159c023842b03d6023c30c805505ee152c1db4047800e1adc023805709ee07046b3800705ee0be480a854b0aaa01cc1f54057808e1adc3588265061e148402ac0071c3603a2023c6b7011e00f430c4041800e155201ec007085246b427980e8806b001c33c402f817a331a014c35b16d5007e00380e8802b411c31a808f002a0bc484d4015a08e18e2008c12508ae01aa007c4930c32023c31d4007802212a40078011066e001c00f8029150200bc00a80411806008404a402f8956004200fc00f000e004c188802e8023003c003801306220044220801f005f16040c4401f801e0c4400380130022110406584a1001e001c00981f50022110418886fb239a1ebc40a801f22ca30d200fc00f000e004c188915280230044007800700260c440208087016a007c21d803d1805007e00780070082021c1c180150022048400983110892127403b8127003e0e5c01787ab108600d4129816b026215ec8244035801e001c0098041010e0e0c188801102420054224801f072e1ebc39f849d006a011c53d8187183d011e007800700260104043838306220e5c3d7873f002a112424e832b0e5a28e402a82bd05ba0a7c1ae4035950a0cac612401f893a1b0c37d816b180e309461c8b6b084a0b745cb4011801e001c00980110e021bec1618c4709f2110403b8087003e301a008c011088204ec0438077005e007e1dc8441007e005409d860f0876042c17180f70a420182008c011053e003c00380130622042c00f81fb207e42ec0238189177621ec3d39025006a0ca45b3835101c1011e81f84030d2100d60078007002606245408c47165a2e4c3219233035e308c21b8c028053003c003813d0025007e0078169003e021c007800700260c4417680e100ea0db411c9253008d007e0708087001e001c009831100ea0eac1b28ded01d900460078007002600a4008801f010e0da40708169001d007e007800700260c4402081a509ae1a441798c4700260c4425082f71b1e007c61a40118052003c0038013062210ec220813b007e021c24e838306d20044017805500ce00d40b583930261015653d862904a500d6033857b02d500be220849d001e001c082801280230054307810b1c4200446fe4029801e001c307831114c6110401f8015057a00247104021811e0eaa008c2f5062615ec0f3400f8146003c255802100260044014898701fe01dc04380a72152139c07d801321b602bc03a40298026160419080210026003c21b80110aae087c6118189188e03140fa91cd027203fc3d38107204a0a7c82f8b2c8043004c00780110642155c10f80210b0206245c981f5095612846238c350fc24732010c00f095628b2007c60f001e0c842ab80110892015c1df81510226025c010802921be3fcc545800b053e491c01780350182261a01ac05f025a0a52017ca1905d60afa014c421021618242f28fe502b6122c56881bd055e478c13387c107f2208c73285431ff5008600783210aae004422480570226054407f8029005e10cc7f2815b03b6074c06980d7112e0ab4010856100f21194506402f8052003c19085570022112402b80ff02262a2c307829f248e0af4175802f130d00a61908557001e0efc008844902a2015c04b80291516042c14f924703b20af2014c15b019d004619083bf041611042908527002200d408081c702e10046254802d1459003e30783bf001e10ec0088437002a0174038861100fe0154046829f012200a405f8501159a023c2564029821600a2048c00f086e0054008810b03f9023630481bd02162b445958a3103fa09ea03fc0a3001e10dc04b843b14da004c5c5831919c101c6213800e8023003c00885d502c500f600980870b022a040c4806700fd004617b821b007a0bdc00784370772183c00a85d50216109c07a8ad1146206ec153819b0082021a007c00f05ee085c008829f00e2236420d40718a6a0d2a008c00f05ee085c14f801101b6086a008c00f000e102417b828319de01c47d6841b0a761a7410d800d0022167c0b6816101be060c0c582db01e2023422092370211023629d811f089101c6007809102d9003e038841905a202340af800f00e20a7c20b855680e30efc03883210c1e003c2db829f24020aa402e8bb5012606b4084844100f301e403a8016812708cc0a3823080e30c8430785b7001e48041548093077e155c5da80cf00e206b403a40719eba042c30485e51e4a3a7405b8f64801f1cf40388cb90432017400782010ab20c9c0c040718e7a0c8402e8b350b6e024c085860900e2112410580c90126015457240718e7a0c8402e8201166a036407182170126042c220811121e601c4155824a82231cf419086110882085c62b81110a02)))) (q (q (ReplayFast.packedGroup 6 0xc605884a7094200c403b805d0102038c65a809d03de00841b78323024e0ba43ca87930eaa1dec0d0914d035209c40ba808d09ae09241a78078806302cc2bb80b1094e099c01584a100de01840108cb5009a02740f7803118b202bc062403186660034200825f07fe00c400140c582b23162030c577001a0dbc19180df05f631743208ca5018a018442040df824e112c33240c586460dbc2bb8641194a2104423878f106a0ba4093815918a502ce32e80b1094e12843ff8137152a2a74162809d0c8232d45468021024e0dbc0598fcf10921d540d481a109ae05d45128a56816732d48a283168163129c250806f001a10044b589f70956280c4f880b106220c744d8886d0d36424a058c06f012215dc37b9049109220fc3fb8797016202cc5f98a04816716ac00d805081630ccc19680211362441c17f8209137a0ae492989fa815f03147fa406f815601bc0428401066607f2021c0ab001a099c12f905914ed00e6055803914ee12c406f820b003d00e601c80428157099c020838102250266199802080630034133805104de00c412e40898cba03fa018c039011200c2037c2672025018612f87790cc501463ff800d1c5a2a6a006c2670a5e047c1338041042e0864178800d17e626dc8e48cd7046d00a68a3880f105a13a43458361209500860108029169a00ee15d805b0c7900a60148b6b00761294010402980c200ec08b81f50042016c014843516de172c0c98a4080531bec014811703ea01440f1895c80a300ec08b802106da33343d787a90f5a1f94416883500ee227c45084eb03ae456429e843520422d7c36486850d0e03e42d48099018a3f5201ec6411b6100ee51c811703ea00ec5b580af100a47343d58b570ece043a01dc4a9004100a609d802180420a8401d80470042018401e899516d600a45f9832d16761df451d4029805200845b9403d8076008459440298076008459480290106014406180610b9a2d9c0fb86fd12ba2a3c01e89970f0620e44228cd10eba17c411f823d13222dac197811080a32d9c0fb806100421bf409f9146807b2d9c40a914700a100ee01d803c80a300844ce403d80a202ac01e4051969a2d9c0fb8b6b00c22d9c01086fd03c628ea01ec02100c22d9c86188190f6200ec5a68719007a201451d403d96ce00ec5a68d0d007a00840288135037d01460108348807b00a40108a3b053600845a68ad7011e201201dc29b0053008401e8ab68043018401e8b6700a2008410e90c310321ec40148b4d00761c62014c03d0042283c5b3821d00c226540738b6a80432d9c01080b3169a01443488311064206b2010c02101662d345b3805100c2040c686806f131207e428e88190f621c6407d808f134e20343fc802918be2684251895d133e02c4072845713360f041a184b681f720144ae40b380de0084041829b131101465b384d709b2014407d88b480a300840438b67169a21cc40c87b103f2135c3ff88b5169a023c5b59129239a014418890f1145901be5b3806f09ae136408380b301f705cc34a8b64816722d403740ab811e22d2037c285008e008401e806f043a020c081406f80c22d9c37e81f72186443c037808312b901be01e8a0e804302ac5b58995169a02ac5b58b6709ce063c03780211a1901be0558b6b00de023c13b406f969a2d9c0f9806109ce1474355881880cb019403740ab96ce02ac5a68cd3015619744c340ab815604645b381f300c2045c09082e68157197431e404f8c860c742bb8ca4807b018401e808716ce045c027808f0c2a01dc58b90a903aa2d343848618807b2d9c08b81f70156013c0478b6b04ce07ec0158b57007a2d94250922116c601dc408845708e619043fa81cf1682122459c912b22a205041698293022902ae08b8b67009e023c5b5857504ce07dc173831101f5013e86280b309ae013c55d85bb0369013e09285ed1072205441988430166135c0478b6b01562d9c37e920f0cca2514200804f020504960478b6b024315dc51c40ab96ce02ac0478121015e096c5b5920f16cd04860478b6b0aea17b44198839108620543328fd110e60c440f6839b169902ae0558b6704ee302408f8b6b0aea2d5208fc267132a0102059cb670166430c409883501562db40478b6b0ca628e2059cb67015609dc0478b6b23f615dc059403d807a2b72055cb670b56045c05581212186204c41a811f1471048635088b481571a845a6836b0155047e32987f282330c445f941118802002a039c2850055016e2908707011e1ffc2ee82f70416011c088805b04fe1eca02dc05b04fe044202dc7072252016c03987070d7a1a4c180830f0232082c04784f9207e0bc40be82031459016e04791290232082c08884f904ea0a4411a805b02f901ce2f7849d00e5046604787070ffe0bdc2ee4073894e0b340394111842e449c02040ff8af603fa086c2730029042e5b58359177d00a632e808f074e2654014403d808200f43ff9129139209ac38481ff09be09840db40df84ce010206ccc0901b215ec06f410984b216b2083c285008d04161a087648203299454a9153026d03fe12780e281f72fcc0204007800e0a7207bc00705f903d6003822c81e3001c6024001800e0002076c007042903a600381a68153001c05440e3800e2a0a06fc00702fd036e0038af881b3001c37440d7800e1dba06ac0070605) (q (ReplayFast.packedGroup 6 0x8200fc2130041006674e80251d3a3c940018f651eba321c2a191b2802b00544c382f9000e100402388d1002609cc0d684a7002a41fc00f80d5021200c416585190752111c85388650031007e200800720fe011c13981ad094e005414b8023050e08ac07a802700321b040178541003e0154894806e804f005c6b14023808e004c28c83a9088e429c8558023226625cc192831916f1008e009851906da2a8419280508033004c0228868802b00540108007080206b425384a100ba004c05080b70b0200b403b8127012221f45014015a07e001c200800b0116009c1fd84a1094e09f41398047050a06b41f7810d05e2005474e8f251eca3d747af8f43041e0e7c11340158026160405080b70f56210c414809522be024c43e9216801f048c0094007800e000401a4007800e018c16f803a800f001c0568001062204ec6704007a07e001c33d8010800f000403182df0622001c0098015011e003a00ac01301420b7c0608003127208ba007c2b1001d001e031800105be016c158800301c212a4003400f809a1eac3c88037154e1a448d889d6801b281c06d40018802003400080830a5d00062588063001a40fc02084ab094e06e40078001003d003e16f80f703750036677803d0732003400a83e100c60b7c18884a1094e12ac19680190a5e086c8e9810d001e0a6c139802301961a8401f842900a635940358e0a80332a1400c829b12fa287c50e82c51b2500f600a80d7008e129c01e405385be021c1ac810b00be01a43be8b76806301040238255069a1b7c018401580c60b7c00a805305be03dc44c830500cd01ae739886080cf055c41b4015802a018c16f8053865a0b5200ac2c100c6034c253801305be33bc81f831102ee005402982a30e36216c04b405380a601da031c2f70041014e04f80e0809b0e3c1c880e8809300446ca402b853600fa014c00d01550066023802b000b020c13384a707c200fc071804d15021bf402b8019047625c4438886f12be07dc4ca8a85000a25841648142800b190c0fb85cd01861bf41bf868b0172001405d80d100f61ce43c085710ad21e848cb806701d50066253804d00ae2a0401f8995150a094c041801901c6173413383e10186014c2749147005245e42bf874f101a169c04d804900da40943938f9f0519014e07180c3041a07cc37e85cd07c20dfc4478a510c8608941118063101a204c812879d00a63f1c41a828d01f2465c07591750ae205e2031c0e30592430a00cc1f301c6173403180e30dfa17341bf80fd01de090c321806b101a409405c805305160784344824924020062031c84521aa4882026c4a715022fcc1968311011e2a14071808300c608ec12181f30c860134035881110863f3a026c4d709ba0132035c51d01c5018e5f9832d0622023c542808300c5019e082904280c7038c5d78a4901ba430a02ed03f0115015e81f832110d900fe0238995145200fc5968b3100e215dc90781c8807f00fc2538b26807f011c15d8010806717f4139817b0531002607880ab15d600240d1920f15d100b65428013024616040804011808612741f08043007e00b400880430276016c019805705ee194202bc033008604ec1f08d5d0006038417b8006806700b40098041008e004454280430276016c1f08d5d006646ec328828718be095408e805700ba0db46388c6b174231e418c837680bb27e44f9851906ee27f202bc3e101b20db4053403387c2357400183e1016900b6021805b07c200b406c9127018d00b60219137008600b48938020805b0044542804300b60f840558b9715f601ac61c802d05362cc2016c5cd062a052485f82210c8e1e6c0d888351fa60332008c04300b60044893863c8023010c09d808707c235740218047002200b400986fb011204ec02d81f100ba0db401983250fc603cc10f87ad106a206c02b82c70152071202bc3250a3500ce009836d00b62a1a016c0130df6022409d805b01c603a419283970fc61eac3d7821f10861cfc016832b006619a402b4033802602a40518002805b0c9402d866900fd004600986fb0112010c09d805b0022038c0748067064a0e5c03f87ab108619a2008c01300860044188813b15ce2164043401180c6004c02183e11aba0044033851b00860f84009831b005a2922008c49d0026010402380890276016c03a832500660e4442c82d7058e095462f8185059e11c40ce80111ef100ce24e805b0f56210c43a8669006501d600980890276016c1f082d9047607c4814802d04850176044805c80df1b0410981530a821054017406194420a6c517405d87c235740014051939e317c143830d00a21a44243831906da2e82028ca0306da31fa026c2b502e5010e1f08034807b097c00f40398ae616a42f6403180822cdc023400d84ce0104133800d010a0ccc200820520461b54418400d84ce00ac021800d0a2a007a006c4a7006200342558074801b100401e800d0b560e041ff8050801b00c405884a704ce00ac200804d013a0034010803900b90036133802b08020dbc006803901da196a02ec00d05ee0182026c1b3011e013201ec4a7150100c62538a81006202c42538267005612840068401007a008402e80810666027401c806181da097202ec5ab05ee03b4028403d86e60c8c01e85ab0aee073201ec37300ee024c04084eb024e00f404e87510351) (ReplayFast.packedGroup 4 0x3e7be8ea3001e3ca2005c107000e00440008d5d064200140d68003001609cc13e827f07720064086830a801f321c3ba87bd07760ee47b7400384e60c840028001035a005c688801b002a00440078bf300ae000c01d83230ab9005604789950026041c18f804d002a007a00bc0050002005c0898048803b0c844368023006d000e05a8002802f00741908005035a09cc0008995011e004c08380210066005c00fc4a912d1005e6048319002e1ca401e830a803b00442548001064209cc0088995020e0ee4002802100660054009808f035a007c18c8025005600bc0f4801c805722fc1b68357135100960088025215d007e000832104e6004408383b9002a023c00281ad10d20b24017801d89fe128c02382a6802b00742518046800f12a40008034800b1ffc00381ab00030ffc81f80150106001400a800117e60112002c401002a00ac000820b04fe099c4ca820520fe009c87e802d000a00c413e801f04ba220c03e81dd07f600fc28082a4807f0f84088808b17463c345ce81990999000613f8000802b12ac13f8014800b0a140024033806600fa010c03f11a20082026c2df06cd011e02c803e808b0b7c41b403d84f2008201dc2df146d00de63b802080630a142b7402f98be00fa016cd270041009e65a8020804b0bc4010402385de))) (q (q (ReplayFast.packedGroup 3 0x1c00786410cbe21243fb800d002e0c740e78455048e406a006c037040a0c8400e886d0dae00fa000c0010019011600080728013000400440418002036a01fc001074500f600080ce8077000409740378002010201ac0010da500ce000822880630004589402f80022b2a016c001162900ae0008b0c804b000410840238002224a010c00103c9007e0008ac88033000450f401780022b1a00ac0011621004e00081a280230004574400f80022c2a005c0011435001e0008b02800b000408d400395f6000600080050226000400380111aba0c8400281ad000609cc13e827f0026041c005805b001e02fc0648cd30179) (ReplayFast.packedGroup 2 0x242508001005a013c0174001808200049078002800301049108813106a00e40fb8fc700ca20443cc87f50dfa15dc2b680010046007c01584e50292073c87b864704a2116422e83cb0b4e0cfa005c03700820114030800b09ca00f41474007806e009c00c804100621bc41df80d30086005400885770942)) (q (ReplayFast.packedGroup 1 0x1043ff83bf01a6010c0008035006600940098577001a12840108005063a02940888f7d1ede012c2d488528003010c02081f724422044421800d0016) (ReplayFast.packedGroup 0 0x3b006e026401b820b0052006c01b8027000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23668 : (runProg 6 (evenMask 217) (s23668,get4 s23668 0) p23668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 40] [30] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  intro h38 h76 h82 h84 h88 h94 h102 h104 h106 h108 h122
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u113 (R u82 Z2576 82) 113) 122)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s23668 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z788 79),Z5187,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R Z5756 u38 38) u102 102),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u104 Z2897 104),Z6716,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4212 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1118 88),(R (R (R Z5281 u38 38) u84 84) u102 102),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2189,Z5872,Z2189,Z2189⟩,⟨(R u108 Z3117 108),Z6891,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4772 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1366,Z5393,Z1366,Z1366⟩,⟨(R (R Z2400 u102 102) u106 106),Z6124,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3274 63),Z7295,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z647 79),Z5083,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5600,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2678,Z6456,Z2678,Z2678⟩,⟨Z3540,(R Z7691 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3794,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z922,(R Z5207 u84 84),Z922,Z922⟩,⟨Z1977,(R (R Z5791 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6745,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4387 u38 38) u102 102),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u88 Z1216 88),(R Z5312 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5990,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3177,Z6978,Z3177,Z3177⟩⟩,⟨⟨Z459,Z4816,Z459,Z459⟩,⟨Z1407,(R (R Z5445 u38 38) u102 102),Z1407,Z1407⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6159,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3325,Z7395,Z3325,Z3325⟩⟩,⟨⟨Z692,Z5110,Z692,Z692⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5652,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2745 113),(R Z6526 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3596,Z7755,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3859,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z990,(R Z5234 u84 84),Z990,Z990⟩,⟨(R u104 Z2073 104),(R (R Z5809 u38 38) u102 102),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u63 Z3024 63),Z6814,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z4596 u38 38) u102 102) u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1257,Z5342,Z1257,Z1257⟩,⟨Z2329,Z6042,Z2329,Z2329⟩,⟨(R u63 Z3233 63),Z7056,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z512,(R (R (R Z4869 u38 38) u102 102) u106 106),Z512,Z512⟩,⟨Z1470,(R (R Z5523 u38 38) u102 102),Z1470,Z1470⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6272,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3399,Z7486,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z728 15),Z5136,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,(R (R Z5679 u38 38) u102 102),Z1765,Z1765⟩,⟨(R (R Z2802 u102 102) u114 114),Z6564,(R (R Z2802 u102 102) u114 114),(R (R Z2802 u102 102) u114 114)⟩,Z3642⟩⟩,⟨⟨⟨Z139,Z3882,Z139,Z139⟩,⟨(R Z1072 u81 81),(R Z5260 u84 84),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2096,(R Z5843 u106 106),Z2096,Z2096⟩,⟨(R Z3093 u58 58),Z6840,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z364,Z4724,Z364,Z364⟩,⟨Z1289,Z5371,Z1289,Z1289⟩,⟨Z2355,Z6080,Z2355,Z2355⟩,⟨(R u127 Z3255 127),Z7114,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z5061 u84 84),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1510,(R (R (R Z5552 u38 38) u102 102) u106 106),Z1510,Z1510⟩,⟨(R u113 Z2635 113),Z6402,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,(R Z7639 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1818,(R (R Z5720 u38 38) u102 102),Z1818,Z1818⟩,⟨(R u127 Z2852 127),Z6623,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3749,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z792 79),Z5191,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1885,(R (R Z5760 u38 38) u102 102),Z1885,Z1885⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6721,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4232 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1142,(R Z5288 u84 84),Z1142,Z1142⟩,⟨(R Z2212 u44 44),Z5938,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3127 63),Z6917,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4780 u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1389,(R Z5402 u106 106),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6130,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3294 127),Z7326,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z659 79),Z5088,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1606,Z5607,Z1606,Z1606⟩,⟨(R (R Z2697 u84 84) u114 114),Z6486,(R (R Z2697 u84 84) u114 114),(R (R Z2697 u84 84) u114 114)⟩,⟨Z3555,(R Z7702 u94 94),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3816,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,(R (R (R Z5213 u38 38) u84 84) u102 102),Z941,Z941⟩,⟨(R u104 Z2006 104),(R (R (R Z5797 u38 38) u102 102) u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2956 113),(R Z6768 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z273 u38 38),Z4440,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u88 Z1223 88),Z5323,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5996,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R Z3200 u58 58),(R Z6986 u94 94),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R Z480 u12 12),Z4827,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u76 Z1423 76),(R (R (R Z5474 u38 38) u102 102) u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u49 Z2509 49),Z6234,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3352,Z7431,Z3352,Z3352⟩⟩,⟨⟨Z696,Z5115,Z696,Z696⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5659,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2764,Z6538,Z2764,Z2764⟩,⟨Z3615,Z7783,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,(R (R (R Z5238 u38 38) u84 84) u102 102),Z1023,Z1023⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z5813 u38 38) u102 102),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u127 Z3045 127),Z6821,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4604 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1264,Z5350,Z1264,Z1264⟩,⟨Z2340,Z6054,Z2340,Z2340⟩,⟨(R u63 Z3238 63),(R Z7071 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4874 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1495 u94 94),Z5531,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2594,Z6288,Z2594,Z2594⟩,⟨Z3418,(R Z7585 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z734 15),Z5140,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1787,Z5703,Z1787,Z1787⟩,⟨(R u63 Z2811 63),Z6580,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3651⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z3938 u38 38) u102 102),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1084,(R Z5266 u84 84),Z1084,Z1084⟩,⟨Z2122,(R Z5850 u106 106),Z2122,Z2122⟩,⟨(R (R Z3097 u44 44) u58 58),Z6848,(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4757,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1314 u18 18) u58 58),Z5378,(R (R Z1314 u18 18) u58 58),(R (R Z1314 u18 18) u58 58)⟩,⟨Z2364,Z6091,Z2364,Z2364⟩,⟨(R u127 Z3259 127),(R Z7119 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z5066 u84 84) u106 106),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1514,(R (R Z5556 u38 38) u102 102),Z1514,Z1514⟩,⟨Z2652,Z6411,Z2652,Z2652⟩,⟨Z3512,Z7644,Z3512,Z3512⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5162 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1834,(R (R Z5724 u38 38) u102 102),Z1834,Z1834⟩,⟨(R Z2880 u40 40),Z6664,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5195 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),(R Z5773 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6727,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4280 u38 38) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1156 88),(R (R Z5296 u84 84) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 Z2219 108),Z5960,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3151 127),Z6930,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4786,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,Z5413,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6136,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3299 127),Z7335,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z676,Z5102,Z676,Z676⟩,⟨(R Z1628 u24 24),(R (R (R Z5618 u38 38) u102 102) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2719 49),(R Z6498 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3566,(R Z7720 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3827,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5222 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 Z2013 104),(R (R (R Z5801 u38 38) u102 102) u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u122 Z2998 122),(R Z6782 u94 94),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z287,(R (R Z4480 u38 38) u102 102),Z287,Z287⟩,⟨(R u88 (R Z1230 u84 84) 88),Z5330,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2300,Z6018,Z2300,Z2300⟩,⟨(R u122 Z3209 122),Z6998,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z484,(R (R Z4840 u38 38) u102 102),Z484,Z484⟩,⟨(R u76 Z1430 76),(R (R Z5479 u38 38) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2518 49),Z6246,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3372,(R Z7436 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R Z718 u94 94),Z5123,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1734 u38 38),(R (R Z5663 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2776 u38 38),Z6548,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1046,(R Z5246 u84 84),Z1046,Z1046⟩,⟨(R u104 Z2081 104),(R Z5818 u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u127 Z3056 127),Z6827,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4624 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1273,(R Z5356 u106 106),Z1273,Z1273⟩,⟨Z2344,(R Z6060 u94 94),Z2344,Z2344⟩,⟨(R u63 Z3244 63),Z7097,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4893,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1501,Z5538,Z1501,Z1501⟩,⟨(R u49 Z2610 49),(R Z6306 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3454,Z7619,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z743 79),Z5147,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1796,(R (R Z5708 u38 38) u102 102),Z1796,Z1796⟩,⟨(R u127 Z2834 127),Z6592,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3660⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4123 u84 84),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z5271 u84 84),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R Z2134 u106 106),Z5862,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u108 Z3107 108),Z6860,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4762,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u122 (R u82 Z1323 82) 122),(R (R (R Z5383 u38 38) u102 102) u106 106),(R u122 (R u82 Z1323 82) 122),(R u122 (R u82 Z1323 82) 122)⟩,⟨(R Z2372 u38 38),Z6106,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3266 63),Z7128,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u76 Z612 76),(R Z5072 u84 84),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1519,(R Z5568 u106 106),Z1519,Z1519⟩,⟨Z2658,Z6428,Z2658,Z2658⟩,⟨Z3521,Z7650,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z761 15),(R Z5174 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z1850 104),Z5740,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6692,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u114 114),(R (R (R Z5199 u38 38) u84 84) u102 102),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u114 114),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u114 114)⟩,⟨(R Z1919 u102 102),Z5785,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2932 49),(R Z6737 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z249,Z4340,Z249,Z249⟩,⟨Z1181,(R Z5307 u84 84),Z1181,Z1181⟩,⟨(R u108 Z2273 108),Z5980,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3162 127),Z6961,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4797,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1399,Z5431,Z1399,Z1399⟩,⟨(R (R Z2476 u40 40) u44 44),Z6148,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3319,(R Z7350 u94 94),Z3319,Z3319⟩⟩,⟨⟨Z688,(R (R Z5106 u38 38) u102 102),Z688,Z688⟩,⟨(R u88 Z1650 88),Z5630,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2733 113),(R Z6520 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3575,Z7733,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3831,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z969 u81 81),(R (R (R Z5226 u38 38) u84 84) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 Z2063 104),(R (R Z5805 u38 38) u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u122 (R (R Z3015 u106 106) u114 114) 122),Z6791,(R u122 (R (R Z3015 u106 106) u114 114) 122),(R u122 (R (R Z3015 u106 106) u114 114) 122)⟩⟩,⟨⟨(R Z296 u102 102),Z4576,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1235,Z5334,Z1235,Z1235⟩,⟨Z2318,Z6032,Z2318,Z2318⟩,⟨Z3217,Z7025,Z3217,Z3217⟩⟩,⟨⟨(R u76 Z496 76),Z4858,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1439 76),(R (R Z5512 u38 38) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2532 113),Z6255,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3392,Z7450,Z3392,Z3392⟩⟩,⟨⟨(R Z722 u94 94),Z5128,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R (R Z1759 u102 102) u106 106) u114 114),(R (R Z5674 u38 38) u102 102),(R (R (R Z1759 u102 102) u106 106) u114 114),(R (R (R Z1759 u102 102) u106 106) u114 114)⟩,⟨Z2781,Z6559,Z2781,Z2781⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1053,(R Z5256 u84 84),Z1053,Z1053⟩,⟨Z2086,Z5834,Z2086,Z2086⟩,⟨(R u127 Z3063 127),(R Z6833 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4640,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1285 u81 81),Z5363,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2349,Z6067,Z2349,Z2349⟩,⟨(R u127 Z3250 127),(R Z7107 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4902,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1506,Z5547,Z1506,Z1506⟩,⟨(R u113 Z2624 113),Z6312,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3460,Z7628,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z747 79),Z5154,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1813,Z5716,Z1813,Z1813⟩,⟨(R u127 Z2846 127),Z6615,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3666⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4196 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u82 Z1108 82),(R Z5276 u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2145,Z5868,Z2145,Z2145⟩,⟨(R u122 Z3112 122),Z6886,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4767,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u122 (R u82 Z1334 82) 122),(R (R Z5387 u38 38) u102 102),(R u122 (R u82 Z1334 82) 122),(R u122 (R u82 Z1334 82) 122)⟩,⟨Z2390,Z6112,Z2390,Z2390⟩,⟨(R u63 Z3270 63),Z7139,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z630 15),Z5077,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5596,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2666,Z6442,Z2666,Z2666⟩,⟨Z3528,Z7675,Z3528,Z3528⟩⟩,⟨⟨(R u15 Z768 15),Z5181,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1854,Z5750,Z1854,Z1854⟩,⟨(R u88 Z2889 88),Z6703,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3742,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z5188,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u104 Z1863 104),(R (R Z5757 u38 38) u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u88 Z2898 88),Z6718,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4216 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u82 Z1121 82),(R (R (R Z5282 u38 38) u84 84) u102 102),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2205,Z5890,Z2205,Z2205⟩,⟨Z3124,Z6893,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z414 1),(R Z4773 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1369,(R Z5399 u106 106),Z1369,Z1369⟩,⟨Z2401,(R Z6125 u94 94),Z2401,Z2401⟩,⟨(R u127 Z3291 127),(R Z7296 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z648 79),Z5084,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5601 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2694 u114 114),Z6472,(R Z2694 u114 114),(R Z2694 u114 114)⟩,⟨Z3542,(R Z7693 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z35,Z3810,Z35,Z35⟩,⟨Z934,(R Z5209 u84 84),Z934,Z934⟩,⟨(R Z2001 u40 40),(R (R Z5792 u38 38) u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2952 113),Z6746,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4388 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 Z1217 88),Z5313,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5991,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3197,Z6979,Z3197,Z3197⟩⟩,⟨⟨Z465,(R (R Z4817 u38 38) u102 102),Z465,Z465⟩,⟨Z1409,(R (R Z5455 u38 38) u102 102),Z1409,Z1409⟩,⟨(R u104 Z2494 104),Z6160,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3326,Z7413,Z3326,Z3326⟩⟩,⟨⟨Z693,Z5111,Z693,Z693⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5653,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2750,(R Z6528 u94 94),Z2750,Z2750⟩,⟨Z3604,Z7763,Z3604,Z3604⟩⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,⟨(R (R Z991 u18 18) u24 24),(R Z5235 u84 84),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u104 Z2074 104),(R (R Z5810 u38 38) u102 102),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u63 Z3025 63),(R Z6818 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4597 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1259,(R (R Z5343 u38 38) u102 102),Z1259,Z1259⟩,⟨Z2330,Z6044,Z2330,Z2330⟩,⟨(R u63 Z3234 63),(R Z7057 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4870 u38 38) u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1471,(R Z5525 u106 106),Z1471,Z1471⟩,⟨(R u49 Z2542 49),Z6279,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,(R Z7567 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z730 15),Z5137,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1770,(R Z5692 u106 106),Z1770,Z1770⟩,⟨(R (R Z2805 u102 102) u114 114),Z6571,(R (R Z2805 u102 102) u114 114),(R (R Z2805 u102 102) u114 114)⟩,Z3644⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,⟨(R Z1074 u81 81),(R (R Z5261 u84 84) u106 106),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2105,(R Z5845 u106 106),Z2105,Z2105⟩,⟨(R (R Z3094 u44 44) u58 58),Z6844,(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4751 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1291,Z5372,Z1291,Z1291⟩,⟨Z2358,Z6087,Z2358,Z2358⟩,⟨(R u127 Z3256 127),Z7115,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z5062 u84 84),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1511,(R (R Z5553 u38 38) u102 102),Z1511,Z1511⟩,⟨(R u113 Z2636 113),Z6404,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3500,(R Z7640 u94 94),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5159 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1821,(R (R Z5721 u38 38) u102 102),Z1821,Z1821⟩,⟨Z2855,Z6659,Z2855,Z2855⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z794 79),Z5192,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1892 u38 38),(R Z5770 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u104 Z2902 104),Z6722,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4240 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1151 u24 24),(R Z5290 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2214 u44 44),Z5955,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3128 63),Z6920,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4782 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,Z5404,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6131,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),Z7328,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z660 79),Z5090,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1618,(R (R Z5608 u38 38) u102 102),Z1618,Z1618⟩,⟨(R (R Z2699 u84 84) u114 114),(R Z6494 u94 94),(R (R Z2699 u84 84) u114 114),(R (R Z2699 u84 84) u114 114)⟩,⟨Z3557,(R Z7703 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3817,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z960,(R Z5218 u84 84),Z960,Z960⟩,⟨(R u104 Z2007 104),(R (R (R Z5798 u38 38) u102 102) u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2958 113),Z6775,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z275,Z4456,Z275,Z275⟩,⟨(R u88 Z1224 88),Z5327,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6008,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R Z3202 u58 58),(R Z6989 u94 94),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4829 u38 38) u102 102),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1424,(R (R Z5475 u38 38) u102 102),Z1424,Z1424⟩,⟨(R u49 Z2510 49),Z6236,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3353,Z7432,Z3353,Z3353⟩⟩,⟨⟨Z697,Z5116,Z697,Z697⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5660,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2768,Z6539,Z2768,Z2768⟩,⟨Z3616,Z7784,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1025,(R (R Z5240 u84 84) u106 106),Z1025,Z1025⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z5814 u38 38) u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u127 Z3049 127),Z6823,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4608 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1265,Z5351,Z1265,Z1265⟩,⟨Z2341,Z6055,Z2341,Z2341⟩,⟨(R u63 Z3239 63),Z7074,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4875 u38 38) u102 102),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1496 u94 94),Z5532,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2596 49),Z6298,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3420,Z7594,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z735 15),Z5144,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1788,Z5704,Z1788,Z1788⟩,⟨(R u63 Z2814 63),Z6587,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3654⟩⟩,⟨⟨⟨Z164,(R Z3984 u84 84),Z164,Z164⟩,⟨Z1085,(R Z5267 u84 84),Z1085,Z1085⟩,⟨(R Z2130 u106 106),(R Z5852 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u122 (R u108 Z3100 108) 122),Z6850,(R u122 (R u108 Z3100 108) 122),(R u122 (R u108 Z3100 108) 122)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4758,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u82 Z1316 82),Z5380,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2367,Z6092,Z2367,Z2367⟩,⟨(R u127 Z3261 127),(R Z7120 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z5069 u84 84),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1515,(R (R Z5557 u38 38) u102 102),Z1515,Z1515⟩,⟨Z2653,Z6412,Z2653,Z2653⟩,⟨Z3514,Z7646,Z3514,Z3514⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5163 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5730,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2881 u24 24),Z6667,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z907 82),(R Z5196 u84 84),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1911,Z5779,Z1911,Z1911⟩,⟨Z2912,Z6728,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z239 65),Z4305,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1158 88),(R (R Z5297 u84 84) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 Z2223 108),Z5968,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3152 127),Z6934,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4789,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,Z5414,Z1395,Z1395⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6139,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3300 127),Z7341,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z679,Z5103,Z679,Z679⟩,⟨Z1629,(R (R Z5621 u38 38) u102 102),Z1629,Z1629⟩,⟨(R u113 Z2727 113),(R Z6500 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3568,(R Z7721 u94 94),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3828,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5223 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2029,(R (R Z5802 u38 38) u102 102),Z2029,Z2029⟩,⟨(R u122 Z3004 122),Z6783,(R u122 Z3004 122),(R u122 Z3004 122)⟩⟩,⟨⟨Z290,(R (R Z4520 u38 38) u102 102),Z290,Z290⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z5331 u38 38) u102 102),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2303,Z6019,Z2303,Z2303⟩,⟨Z3211,Z6999,Z3211,Z3211⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4850 u38 38) u102 102),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u76 Z1432 76),Z5504,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u49 Z2524 49),Z6248,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,(R Z7438 u94 94),Z3375,Z3375⟩⟩,⟨⟨Z719,Z5125,Z719,Z719⟩,⟨(R Z1735 u38 38),Z5668,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2777 u38 38),Z6555,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1048,(R Z5247 u84 84),Z1048,Z1048⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5819 u106 106),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u127 Z3057 127),(R Z6829 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4628,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1274,Z5359,Z1274,Z1274⟩,⟨Z2345,Z6062,Z2345,Z2345⟩,⟨(R u63 Z3247 63),Z7099,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4898,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1502,Z5539,Z1502,Z1502⟩,⟨(R u113 Z2621 113),(R Z6308 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3455,Z7620,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5148 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1808,(R Z5710 u106 106),Z1808,Z1808⟩,⟨(R u127 Z2837 127),Z6595,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4124 u84 84),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u88 (R u82 Z1103 82) 88),(R Z5273 u84 84),(R u88 (R u82 Z1103 82) 88),(R u88 (R u82 Z1103 82) 88)⟩,⟨Z2135,Z5863,Z2135,Z2135⟩,⟨(R u122 Z3108 122),Z6870,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u88 Z391 88),Z4763,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u122 Z1324 122),(R (R Z5384 u38 38) u102 102),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2377,Z6107,Z2377,Z2377⟩,⟨(R u63 Z3267 63),Z7133,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z618,Z5074,Z618,Z618⟩,⟨Z1520,(R Z5571 u106 106),Z1520,Z1520⟩,⟨Z2660,Z6436,Z2660,Z2660⟩,⟨Z3522,Z7657,Z3522,Z3522⟩⟩,⟨⟨(R u15 Z762 15),(R Z5176 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z1851 104),Z5747,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6695,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u84 84) u114 114),(R (R Z5201 u84 84) u106 106),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u114 114)⟩,⟨(R Z1920 u102 102),Z5788,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6738,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z258,Z4360,Z258,Z258⟩,⟨(R u88 Z1210 88),(R Z5308 u84 84),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u108 Z2274 108),Z5982,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3163 127),Z6965,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4798,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1401,Z5432,Z1401,Z1401⟩,⟨(R Z2477 u44 44),Z6155,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3320,(R Z7351 u94 94),Z3320,Z3320⟩⟩,⟨⟨Z689,Z5107,Z689,Z689⟩,⟨(R Z1655 u94 94),(R Z5636 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2738 113),(R Z6521 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3577,Z7735,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z978,(R (R Z5228 u84 84) u106 106),Z978,Z978⟩,⟨(R u104 Z2064 104),(R (R Z5806 u38 38) u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u122 (R (R Z3016 u106 106) u114 114) 122),Z6806,(R u122 (R (R Z3016 u106 106) u114 114) 122),(R u122 (R (R Z3016 u106 106) u114 114) 122)⟩⟩,⟨⟨(R Z297 u102 102),Z4588,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1236,Z5336,Z1236,Z1236⟩,⟨Z2326,Z6038,Z2326,Z2326⟩,⟨(R u122 Z3220 122),Z7031,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4859 u38 38) u102 102),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R Z1442 u84 84),(R Z5514 u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2534 113),Z6256,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3393,Z7451,Z3393,Z3393⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5129 u38 38) u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R Z1761 u102 102) u114 114),(R (R Z5676 u38 38) u102 102),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2794,Z6560,Z2794,Z2794⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1058,(R Z5257 u84 84),Z1058,Z1058⟩,⟨Z2089,Z5836,Z2089,Z2089⟩,⟨Z3068,(R Z6835 u94 94),Z3068,Z3068⟩⟩,⟨⟨Z349,Z4676,Z349,Z349⟩,⟨(R Z1286 u81 81),(R (R Z5364 u38 38) u102 102),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2351,Z6068,Z2351,Z2351⟩,⟨(R u127 Z3251 127),Z7108,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4903,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1507,Z5548,Z1507,Z1507⟩,⟨(R u113 Z2632 113),Z6328,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3463,Z7630,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z748 79),Z5155,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1814,(R (R Z5717 u38 38) u102 102),Z1814,Z1814⟩,⟨(R u127 Z2847 127),Z6616,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3668⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4200 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u82 Z1109 82),(R (R (R Z5277 u38 38) u84 84) u102 102),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2154,Z5869,Z2154,Z2154⟩,⟨(R u122 (R u108 Z3113 108) 122),Z6888,(R u122 (R u108 Z3113 108) 122),(R u122 (R u108 Z3113 108) 122)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4768 u84 84),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1341,(R (R Z5388 u38 38) u102 102),Z1341,Z1341⟩,⟨(R (R Z2395 u102 102) u106 106),Z6118,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3271 63),Z7142,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z634 15),Z5078,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5597,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2667,(R Z6452 u94 94),Z2667,Z2667⟩,⟨Z3531,Z7682,Z3531,Z3531⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5183,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5752,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u104 Z2891 104),Z6704,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3745,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z5189,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u108 Z1864 108),(R (R Z5758 u38 38) u102 102),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u104 Z2899 104),Z6719,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4220 u38 38) u84 84) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,(R (R (R Z5283 u38 38) u84 84) u102 102),Z1129,Z1129⟩,⟨(R Z2210 u44 44),Z5915,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3125 63),Z6898,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4775 u38 38) u84 84) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1376,(R Z5400 u106 106),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6127 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3292 127),Z7304,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z656 79),Z5086,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5604,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2695 u84 84) u114 114),Z6479,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,⟨Z3543,(R Z7694 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3813,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z935,(R Z5210 u84 84),Z935,Z935⟩,⟨(R Z2002 u40 40),(R (R Z5794 u38 38) u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2953 113),Z6764,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z271 u38 38),Z4432,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u88 Z1218 88),Z5317,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 Z2285 108),Z5992,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R Z3198 u58 58),Z6980,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z466,(R Z4819 u106 106),Z466,Z466⟩,⟨Z1412,Z5462,Z1412,Z1412⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6163,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3327,(R Z7423 u94 94),Z3327,Z3327⟩⟩,⟨⟨Z694,Z5112,Z694,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5654 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2753,Z6535,Z2753,Z2753⟩,⟨Z3613,Z7766,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z995 u24 24),(R Z5236 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u104 Z2075 104),(R (R Z5811 u38 38) u102 102),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u63 Z3031 63),Z6819,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4600 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1260,(R Z5345 u106 106),Z1260,Z1260⟩,⟨Z2338,Z6050,Z2338,Z2338⟩,⟨(R u63 Z3235 63),Z7066,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4871 u38 38) u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1493,Z5528,Z1493,Z1493⟩,⟨(R u49 Z2544 49),Z6280,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3415,Z7572,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z731 15),Z5138,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1783,Z5701,Z1783,Z1783⟩,⟨Z2806,Z6577,Z2806,Z2806⟩,Z3645⟩⟩,⟨⟨⟨Z147,Z3885,Z147,Z147⟩,⟨(R Z1075 u81 81),(R Z5264 u84 84),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2107,(R Z5847 u106 106),Z2107,Z2107⟩,⟨(R (R Z3095 u44 44) u58 58),Z6845,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R Z375 u40 40),Z4754,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1294,(R (R Z5373 u38 38) u102 102),Z1294,Z1294⟩,⟨Z2360,Z6088,Z2360,Z2360⟩,⟨(R u127 Z3257 127),Z7116,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z605 76),(R Z5063 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1512,(R (R Z5554 u38 38) u102 102),Z1512,Z1512⟩,⟨Z2645,(R Z6408 u94 94),Z2645,Z2645⟩,⟨Z3501,(R Z7641 u94 94),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5160 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1822,(R (R Z5722 u38 38) u102 102),Z1822,Z1822⟩,⟨Z2859,Z6660,Z2859,Z2859⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5193 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u38 38),(R Z5771 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u88 Z2903 88),Z6723,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4244 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),(R (R Z5294 u84 84) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2217 108),Z5956,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3137 63),(R Z6921 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4783 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,Z5406,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6132,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3297 127),(R Z7332 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z669,Z5091,Z669,Z669⟩,⟨Z1619,(R Z5610 u106 106),Z1619,Z1619⟩,⟨(R u49 Z2706 49),(R Z6495 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3559,(R Z7709 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,(R Z5220 u84 84),Z961,Z961⟩,⟨(R u104 Z2009 104),(R (R (R Z5799 u38 38) u102 102) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u122 Z2992 122),Z6777,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z281,Z4460,Z281,Z281⟩,⟨(R u88 Z1228 88),Z5328,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 (R Z2289 u106 106) 108),Z6015,(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨(R Z3203 u58 58),Z6992,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R Z482 u12 12),Z4836,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u76 Z1426 76),(R (R Z5477 u38 38) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2514 49),Z6242,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3355,(R Z7434 u94 94),Z3355,Z3355⟩⟩,⟨⟨Z704,Z5117,Z704,Z704⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5661,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2774 u38 38),Z6540,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3617,Z7791,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1044,(R Z5243 u84 84),Z1044,Z1044⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z5815 u38 38) u102 102),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u127 Z3050 127),Z6825,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4612 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1267,Z5352,Z1267,Z1267⟩,⟨Z2342,Z6056,Z2342,Z2342⟩,⟨(R u63 Z3241 63),Z7079,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4882,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1497 u94 94),(R (R Z5533 u38 38) u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2597 49),Z6300,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3451,Z7595,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z741 15),Z5145,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1789,Z5706,Z1789,Z1789⟩,⟨(R u63 Z2815 63),Z6588,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3656⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4016 u38 38) u102 102),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1086,(R (R (R Z5268 u38 38) u84 84) u102 102),Z1086,Z1086⟩,⟨(R Z2131 u106 106),Z5857,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u122 Z3101 122),Z6852,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4759 u38 38) u102 102),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u122 Z1318 122),Z5381,(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨(R Z2369 u38 38),Z6095,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3263 127),(R Z7125 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z5070 u84 84),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1516,(R (R Z5558 u38 38) u102 102),Z1516,Z1516⟩,⟨Z2654,Z6414,Z2654,Z2654⟩,⟨Z3515,Z7648,Z3515,Z3515⟩⟩,⟨⟨Z758,(R (R Z5164 u38 38) u102 102),Z758,Z758⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5736 u106 106),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6668,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u84 84),(R Z5197 u84 84),(R (R u82 (R Z911 u81 81) 82) u84 84),(R (R u82 (R Z911 u81 81) 82) u84 84)⟩,⟨Z1913,Z5783,Z1913,Z1913⟩,⟨(R u49 Z2927 49),Z6729,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z244,Z4323,Z244,Z244⟩,⟨(R u88 Z1159 88),(R Z5299 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 Z2224 108),Z5970,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3153 127),Z6936,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4790 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1396,Z5417,Z1396,Z1396⟩,⟨Z2454,Z6140,Z2454,Z2454⟩,⟨Z3317,(R Z7343 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z682,Z5104,Z682,Z682⟩,⟨(R Z1630 u24 24),(R (R Z5622 u38 38) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2731 113),(R Z6512 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3569,(R Z7727 u94 94),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5224 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u104 Z2061 104),(R (R Z5803 u38 38) u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u122 (R (R Z3012 u106 106) u114 114) 122),Z6784,(R u122 (R (R Z3012 u106 106) u114 114) 122),(R u122 (R (R Z3012 u106 106) u114 114) 122)⟩⟩,⟨⟨Z294,(R (R Z4556 u38 38) u102 102),Z294,Z294⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5332,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2312,Z6020,Z2312,Z2312⟩,⟨(R u122 Z3214 122),Z7006,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u76 Z486 76),Z4855,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1433,Z5509,Z1433,Z1433⟩,⟨(R u113 Z2530 113),(R Z6250 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3378,(R Z7441 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R Z720 u94 94),Z5126,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1736,Z5671,Z1736,Z1736⟩,⟨(R Z2778 u38 38),Z6556,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1051,(R (R (R Z5249 u38 38) u84 84) u102 102),Z1051,Z1051⟩,⟨Z2083,Z5824,Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R Z6830 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4632,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1282 u81 81),Z5361,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2347,Z6063,Z2347,Z2347⟩,⟨(R u127 Z3248 127),Z7103,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4899,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1503,Z5541,Z1503,Z1503⟩,⟨(R u113 Z2622 113),Z6310,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3456,Z7621,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z745 79),(R Z5150 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1810,Z5714,Z1810,Z1810⟩,⟨(R u127 Z2840 127),Z6596,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3663⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4152,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u88 Z1105 88),(R Z5274 u84 84),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2141,Z5864,Z2141,Z2141⟩,⟨(R u122 (R u108 Z3109 108) 122),Z6878,(R u122 (R u108 Z3109 108) 122),(R u122 (R u108 Z3109 108) 122)⟩⟩,⟨⟨(R u104 Z392 104),Z4764,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u82 Z1328 82),(R (R Z5385 u38 38) u102 102),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2378,Z6108,Z2378,Z2378⟩,⟨(R u63 Z3268 63),Z7134,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z621 15),Z5075,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1525,Z5587,Z1525,Z1525⟩,⟨Z2664,Z6438,Z2664,Z2664⟩,⟨Z3524,Z7664,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z766 15),(R Z5177 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 Z1852 108),Z5748,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2886,Z6696,Z2886,Z2886⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3769,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u114 114),(R Z5202 u84 84),(R (R u82 (R Z915 u81 81) 82) u114 114),(R (R u82 (R Z915 u81 81) 82) u114 114)⟩,⟨(R Z1922 u102 102),(R (R (R Z5789 u38 38) u102 102) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6739,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z261,Z4384,Z261,Z261⟩,⟨(R u88 Z1211 88),(R Z5309 u84 84),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5986 u94 94),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u127 Z3164 127),(R Z6971 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4804 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1403,Z5441,Z1403,Z1403⟩,⟨(R Z2478 u40 40),Z6156,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3321,Z7359,Z3321,Z3321⟩⟩,⟨⟨Z690,(R Z5108 u106 106),Z690,Z690⟩,⟨Z1659,Z5640,Z1659,Z1659⟩,⟨(R u113 Z2743 113),(R Z6522 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3589,Z7737,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3854,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z979,(R Z5231 u84 84),Z979,Z979⟩,⟨(R u104 Z2065 104),(R (R Z5807 u38 38) u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u122 (R (R Z3017 u106 106) u114 114) 122),(R Z6807 u94 94),(R u122 (R (R Z3017 u106 106) u114 114) 122),(R u122 (R (R Z3017 u106 106) u114 114) 122)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4592 u38 38) u102 102),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1254,Z5339,Z1254,Z1254⟩,⟨Z2327,Z6039,Z2327,Z2327⟩,⟨(R Z3227 u94 94),Z7034,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u76 Z499 76),Z4862,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1447,Z5521,Z1447,Z1447⟩,⟨(R u113 Z2535 113),Z6260,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3395,Z7458,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z726 15),Z5134,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5677 u38 38) u102 102),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R (R Z2800 u102 102) u114 114),Z6562,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1070 u81 81),(R Z5258 u84 84),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2090,(R Z5839 u106 106),Z2090,Z2090⟩,⟨Z3071,(R Z6836 u94 94),Z3071,Z3071⟩⟩,⟨⟨Z353,Z4712,Z353,Z353⟩,⟨(R Z1287 u81 81),(R Z5366 u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2352,Z6071,Z2352,Z2352⟩,⟨(R u127 Z3253 127),Z7109,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z5059 u84 84),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1508,Z5550,Z1508,Z1508⟩,⟨(R u113 Z2633 113),Z6336,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3465,(R Z7633 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z749 79),Z5156,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1815,(R (R (R Z5718 u38 38) u102 102) u106 106),Z1815,Z1815⟩,⟨(R u127 Z2849 127),Z6619,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3670⟩⟩,⟨⟨⟨Z194,(R Z4204 u84 84),Z194,Z194⟩,⟨(R u88 (R u82 Z1114 82) 88),(R (R (R (R Z5278 u38 38) u84 84) u102 102) u106 106),(R u88 (R u82 Z1114 82) 88),(R u88 (R u82 Z1114 82) 88)⟩,⟨(R (R Z2157 u44 44) u58 58),Z5870,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u108 Z3114 108),Z6889,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4770 u84 84),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1343,(R (R Z5389 u38 38) u102 102),Z1343,Z1343⟩,⟨(R (R Z2396 u102 102) u106 106),Z6120,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3272 63),Z7167,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5079 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5598,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2670,Z6454,Z2670,Z2670⟩,⟨Z3536,Z7685,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z786 79),Z5185,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z1857 104),(R (R (R Z5754 u38 38) u102 102) u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u88 Z2892 88),Z6713,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z5190,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1871,(R (R Z5759 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u88 Z2900 88),(R Z6720 u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4224 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1141,(R (R (R Z5284 u38 38) u84 84) u102 102),Z1141,Z1141⟩,⟨(R Z2211 u44 44),Z5918,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3126 63),Z6899,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4779 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1388,(R Z5401 u106 106),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6128 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),Z7305,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z657 79),Z5087,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5606,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2696 u84 84) u114 114),Z6484,(R (R Z2696 u84 84) u114 114),(R (R Z2696 u84 84) u114 114)⟩,⟨Z3553,(R Z7695 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3814,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R Z5211 u84 84),Z940,Z940⟩,⟨(R u104 Z2004 104),(R (R (R Z5796 u38 38) u102 102) u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2955 113),Z6767,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4436 u38 38) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u88 Z1222 88),(R Z5320 u106 106),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5995,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R Z3199 u58 58),(R Z6982 u94 94),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z478,Z4825,Z478,Z478⟩,⟨Z1421,(R (R Z5464 u38 38) u102 102),Z1421,Z1421⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6164,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3351,Z7426,Z3351,Z3351⟩⟩,⟨⟨Z695,Z5114,Z695,Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5656 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2755,Z6536,Z2755,Z2755⟩,⟨Z3614,Z7770,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3862,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5237 u84 84),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u104 Z2076 104),(R (R Z5812 u38 38) u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z3037 63),Z6820,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4601 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1262,Z5348,Z1262,Z1262⟩,⟨Z2339,Z6052,Z2339,Z2339⟩,⟨(R u63 Z3237 63),Z7070,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4872 u38 38) u102 102),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1494 u94 94),Z5529,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2547 49),Z6286,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3417,Z7574,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5139 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1786,Z5702,Z1786,Z1786⟩,⟨(R u63 Z2808 63),Z6579,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3649⟩⟩,⟨⟨⟨Z160,Z3886,Z160,Z160⟩,⟨Z1076,(R Z5265 u84 84),Z1076,Z1076⟩,⟨Z2108,(R Z5849 u106 106),Z2108,Z2108⟩,⟨(R Z3096 u44 44),Z6846,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4756,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1300,Z5374,Z1300,Z1300⟩,⟨Z2361,Z6090,Z2361,Z2361⟩,⟨(R u127 Z3258 127),(R Z7118 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R (R Z5064 u38 38) u84 84) u102 102),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1513,(R (R Z5555 u38 38) u102 102),Z1513,Z1513⟩,⟨Z2647,Z6410,Z2647,Z2647⟩,⟨Z3510,Z7643,Z3510,Z3510⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5161 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1828,(R (R Z5723 u38 38) u102 102),Z1828,Z1828⟩,⟨Z2870,Z6663,Z2870,Z2870⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5194 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),(R Z5772 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6725,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4251 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),(R (R Z5295 u84 84) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2218 108),Z5959,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3140 63),Z6929,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4785,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,Z5411,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6135,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3298 127),Z7333,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z671,(R (R Z5093 u38 38) u102 102),Z671,Z671⟩,⟨(R Z1627 u24 24),Z5615,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2707 49),(R Z6496 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3564,(R Z7719 u94 94),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z962,(R Z5221 u84 84),Z962,Z962⟩,⟨(R u104 Z2010 104),(R (R (R Z5800 u38 38) u102 102) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u122 Z2995 122),Z6781,(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨Z284,Z4476,Z284,Z284⟩,⟨(R u88 (R Z1229 u84 84) 88),Z5329,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2295,Z6016,Z2295,Z2295⟩,⟨(R u122 Z3208 122),Z6997,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R Z483 u12 12),Z4838,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1427,(R (R Z5478 u38 38) u102 102),Z1427,Z1427⟩,⟨(R u49 Z2515 49),Z6244,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3359,(R Z7435 u94 94),Z3359,Z3359⟩⟩,⟨⟨Z715,(R (R Z5118 u38 38) u102 102),Z715,Z715⟩,⟨Z1712,Z5662,Z1712,Z1712⟩,⟨Z2775,Z6547,Z2775,Z2775⟩,⟨Z3618,Z7794,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1045,(R Z5245 u84 84),Z1045,Z1045⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5816 u38 38) u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z3051 127),Z6826,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4616 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1268,(R (R Z5354 u38 38) u102 102),Z1268,Z1268⟩,⟨Z2343,(R Z6058 u94 94),Z2343,Z2343⟩,⟨(R u63 Z3242 63),Z7095,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4885 u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1499,(R Z5535 u106 106),Z1499,Z1499⟩,⟨(R u49 Z2598 49),Z6302,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,Z7601,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z742 79),Z5146,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1791,Z5707,Z1791,Z1791⟩,⟨(R u63 Z2826 63),Z6591,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3658⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4121 u84 84),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1096,(R (R Z5270 u84 84) u106 106),Z1096,Z1096⟩,⟨(R Z2133 u106 106),Z5858,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u108 Z3105 108),Z6854,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4761 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u82 Z1322 82),(R (R Z5382 u38 38) u102 102),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R Z2370 u38 38),Z6096,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3265 63),(R Z7126 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z5071 u84 84),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1517,Z5565,Z1517,Z1517⟩,⟨Z2656,Z6416,Z2656,Z2656⟩,⟨Z3517,Z7649,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z760 15),(R Z5173 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5737 u106 106),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6691,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u114 114),(R Z5198 u84 84),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u114 114),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u114 114)⟩,⟨(R Z1918 u102 102),Z5784,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2930 49),Z6736,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z247,(R (R Z4336 u38 38) u102 102),Z247,Z247⟩,⟨(R u88 Z1162 88),(R Z5303 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2241,Z5978,Z2241,Z2241⟩,⟨(R u127 Z3154 127),Z6943,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4793,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1398,(R (R Z5422 u38 38) u102 102),Z1398,Z1398⟩,⟨(R (R Z2475 u40 40) u44 44),Z6147,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3318,(R Z7344 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z685,Z5105,Z685,Z685⟩,⟨(R Z1631 u24 24),(R (R Z5623 u38 38) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2732 113),(R Z6519 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3572,(R Z7730 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5225 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u104 Z2062 104),(R (R Z5804 u38 38) u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u122 (R Z3013 u114 114) 122),Z6790,(R u122 (R Z3013 u114 114) 122),(R u122 (R Z3013 u114 114) 122)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4564 u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R Z5333 u106 106),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2316,Z6031,Z2316,Z2316⟩,⟨(R u122 Z3215 122),Z7023,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u76 Z488 76),Z4857,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u76 Z1436 76),Z5510,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2531 113),(R Z6252 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3380,Z7444,Z3380,Z3380⟩⟩,⟨⟨(R Z721 u94 94),Z5127,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1737 u38 38),(R (R (R Z5673 u38 38) u102 102) u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2779 u38 38),Z6558,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3877,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1052,(R Z5254 u84 84),Z1052,Z1052⟩,⟨Z2084,Z5833,Z2084,Z2084⟩,⟨(R u127 Z3062 127),(R Z6831 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4636,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1283 u81 81),Z5362,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2348,Z6064,Z2348,Z2348⟩,⟨(R u127 Z3249 127),Z7104,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4900,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1504,(R (R Z5542 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u113 Z2623 113),Z6311,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3458,Z7627,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z746 79),Z5153,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1812,Z5715,Z1812,Z1812⟩,⟨(R u127 Z2841 127),Z6608,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3665⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4156 u38 38) u102 102),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u88 Z1106 88),(R Z5275 u84 84),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2143,Z5865,Z2143,Z2143⟩,⟨(R u122 (R u108 Z3111 108) 122),Z6881,(R u122 (R u108 Z3111 108) 122),(R u122 (R u108 Z3111 108) 122)⟩⟩,⟨⟨(R u88 Z393 88),Z4765,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u122 (R u82 Z1329 82) 122),(R (R Z5386 u38 38) u102 102),(R u122 (R u82 Z1329 82) 122),(R u122 (R u82 Z1329 82) 122)⟩,⟨Z2384,Z6110,Z2384,Z2384⟩,⟨(R u63 Z3269 63),Z7135,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z622 15),Z5076,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1553,(R (R Z5589 u38 38) u102 102),Z1553,Z1553⟩,⟨Z2665,Z6440,Z2665,Z2665⟩,⟨Z3525,Z7674,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z767 15),Z5179,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 Z1853 108),Z5749,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u104 Z2888 104),Z6702,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3773,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R Z5204 u84 84),Z917,Z917⟩,⟨Z1923,(R (R Z5790 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6744,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z268,(R (R Z4385 u38 38) u102 102),Z268,Z268⟩,⟨(R u88 Z1212 88),(R Z5311 u84 84),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u108 Z2276 108),(R Z5988 u94 94),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u127 Z3166 127),Z6972,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z455,Z4815,Z455,Z455⟩,⟨Z1405,Z5443,Z1405,Z1405⟩,⟨(R (R Z2479 u40 40) u44 44),Z6158,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3324,Z7392,Z3324,Z3324⟩⟩,⟨⟨Z691,Z5109,Z691,Z691⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5648,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6524 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3591,Z7739,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z980,(R Z5232 u84 84),Z980,Z980⟩,⟨(R u104 Z2066 104),(R (R Z5808 u38 38) u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z3018,Z6812,Z3018,Z3018⟩⟩,⟨⟨Z300,(R (R (R Z4593 u38 38) u102 102) u106 106),Z300,Z300⟩,⟨Z1256,Z5341,Z1256,Z1256⟩,⟨Z2328,Z6040,Z2328,Z2328⟩,⟨(R u63 Z3232 63),Z7055,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4866,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1452,Z5522,Z1452,Z1452⟩,⟨(R u113 Z2537 113),Z6264,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,Z7462,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z727 15),Z5135,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R Z5678 u38 38) u102 102),(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,⟨(R Z2801 u114 114),Z6563,(R Z2801 u114 114),(R Z2801 u114 114)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1071 u81 81),(R (R (R Z5259 u38 38) u84 84) u102 102),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2095,(R Z5841 u106 106),Z2095,Z2095⟩,⟨(R (R Z3092 u44 44) u58 58),(R Z6837 u94 94),(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨Z354,Z4716,Z354,Z354⟩,⟨Z1288,Z5369,Z1288,Z1288⟩,⟨Z2354,Z6079,Z2354,Z2354⟩,⟨(R u127 Z3254 127),Z7110,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z5060 u84 84),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1509,(R (R Z5551 u38 38) u102 102),Z1509,Z1509⟩,⟨(R u113 Z2634 113),Z6338,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3467,(R Z7634 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5157 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,(R (R Z5719 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u127 Z2850 127),Z6620,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4208 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u82 Z1115 82) 88),(R (R (R Z5279 u38 38) u84 84) u102 102),(R u88 (R u82 Z1115 82) 88),(R u88 (R u82 Z1115 82) 88)⟩,⟨(R (R Z2159 u44 44) u58 58),Z5871,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u108 Z3116 108),(R Z6890 u94 94),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z406,(R Z4771 u84 84),Z406,Z406⟩,⟨Z1364,(R Z5390 u106 106),Z1364,Z1364⟩,⟨(R Z2397 u106 106),Z6122,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3273 63),Z7170,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z5081 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5599 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2671,Z6455,Z2671,Z2671⟩,⟨Z3539,(R Z7688 u94 94),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z787 79),Z5186,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u108 (R u104 Z1861 104) 108),(R (R Z5755 u38 38) u102 102),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6715,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23668 ok23668)
