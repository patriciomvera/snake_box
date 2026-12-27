import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s30748 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 88521223348365) (lf 837768497676632116) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217785703672605851654) (lf 16912449608) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080093924) (lf 9002812823478508863496) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9740205143286557491204) (lf 3506491) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 127005338427527) (lf 1117012562409111587) (lf 127005338427527) (lf 127005338427527)) (node (lf 1695889) (lf 9298239976024551850036) (lf 1695889) (lf 1695889)) (node (lf 16175177961) (lf 97867675353126) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187983) (lf 3309929) (lf 1187983) (lf 1187983)) (node (lf 64325524332597) (lf 10201137176) (lf 64325524332597) (lf 64325524332597)) (node (lf 12691900403601495359512) (lf 1099000913752653832) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 70926621122649) (lf 16375513176) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 12282159251) (lf 878304192119652376) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393267) (lf 963856087936204828) (lf 138001394393267) (lf 138001394393267)) (node (lf 942187) (lf 1004423674591936554) (lf 942187) (lf 942187)) (node (lf 139104664527069) (lf 990900775847395398) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1204359) (lf 3293461) (lf 1204359) (lf 1204359)) (node (lf 778273) (lf 1008906383028650038) (lf 778273) (lf 778273)) (node (lf 57729259986953) (lf 138554572243056) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250155) (lf 8560280116893024223240) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476770955) (lf 3424585) (lf 11476770955) (lf 11476770955)) (node (lf 1053937981793255562) (lf 85771570872336) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698569875) (lf 1117010363385823304) (lf 14698569875) (lf 14698569875)) (node (lf 16443662515) (lf 134151828045866) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 3309941) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675520925874) (lf 1134990677302935576) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9224371956933029609626) (lf 9932890132) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283625) (lf 882798991359115306) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 84628054252200188107210760) (lf 981874339434151964) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723570860085) (lf 9150593952646429409308) (lf 68723570860085) (lf 68723570860085)) (node (lf 8929278100447367282850) (lf 1004418178912763974) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1007727))) (node (node (node (lf 9463472261) (lf 3490079) (lf 9463472261) (lf 9463472261)) (node (lf 1237135) (lf 1135014320964337722) (lf 1237135) (lf 1237135)) (node (lf 15772278987) (lf 138546787188780) (lf 15772278987) (lf 15772278987)) (node (lf 16175177957) (lf 134149814779916) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537246859) (lf 3277139) (lf 10537246859) (lf 10537246859)) (node (lf 11745419407) (lf 819734300642869264) (lf 11745419407) (lf 11745419407)) (node (lf 134154513055892) (lf 8265123247394833252438) (lf 134154513055892) (lf 134154513055892)) (node (lf 139104933028083) (lf 12348751928) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 29139004465157) (lf 3539325) (lf 29139004465157) (lf 29139004465157)) (node (lf 135801968418983) (lf 8265105198911463276568) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843421) (lf 14966734898) (lf 1843421) (lf 1843421)) (node (lf 16980599019) (lf 9003074058645175894072) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959660571) (lf 1335368) (lf 3959660571) (lf 3959660571)) (node (lf 139100905971869) (lf 100067235512366) (lf 139100905971869) (lf 139100905971869)) (node (lf 7449944167) (lf 129749620613208) (lf 7449944167) (lf 7449944167)) (lf 2105473))) (node (node (node (lf 13355786375) (lf 3162419) (lf 13355786375) (lf 13355786375)) (node (lf 15100813465) (lf 1008919579315667022) (lf 15100813465) (lf 15100813465)) (node (lf 1941725) (lf 963869282075738164) (lf 1941725) (lf 1941725)) (node (lf 16040911023) (lf 108861583835156) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 3375457) (lf 11745222795) (lf 11745222795)) (node (lf 92487031319405306755432466) (lf 8265105194513416765456) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 999917328870719638) (lf 122609640030271) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147447) (lf 115461874925636) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312389) (lf 819744752043212816) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 136349911810076) (lf 16711622839) (lf 16711622839)) (node (lf 1827035) (lf 15570108511) (lf 1827035) (lf 1827035)) (node (lf 68727329235005) (lf 1044938474623008828) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1286173) (lf 98966985670700) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 12214403126) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 8117233999950018412552) (lf 15503777959) (lf 15503777959)) (lf 2105569)))) (node (node (node (node (lf 548869) (lf 3293449) (lf 548869) (lf 548869)) (node (lf 103914386137229) (lf 963877534721294388) (lf 103914386137229) (lf 103914386137229)) (node (lf 118211393151111) (lf 119861129461846) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 9002839845076273135624) (lf 7315742795) (lf 7315742795))) (node (node (lf 684626317392527492) (lf 3178821) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035923583015338118) (lf 1080987066810892384) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1974417) (lf 8265123229802647207990) (lf 1974417) (lf 1974417)) (node (lf 1974505) (lf 11140792358) (lf 1974505) (lf 1974505))) (node (node (lf 10805715085) (lf 3342701) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025198314593337364) (lf 123155503644696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104575551798932480008470554) (lf 14966423564) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 70926621024345) (lf 129757942218856) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14429905047) (lf 927848735823216664) (lf 14429905047) (lf 14429905047)) (node (lf 102816351084699) (lf 1116978477548503068) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 1099000916571226162) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131228) (lf 1044950569250914386) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335435) (lf 3490073) (lf 1335435) (lf 1335435)) (node (lf 188431) (lf 1135014320695902262) (lf 188431) (lf 188431)) (node (lf 57730333745161) (lf 837768490630152236) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722712109) (lf 93467883945996) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 11476885643) (lf 3244363) (lf 11476885643) (lf 11476885643)) (node (lf 59927477723179) (lf 8264843985735028801552) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443482323) (lf 1135026961187029064) (lf 16443482323) (lf 16443482323)) (node (lf 16846315699) (lf 108863597101106) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 3424633) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 8264952076524132401176) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 882786897200971796) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410315284712) (lf 846774592386596914) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 101715094462601) (lf 1080953531236483100) (lf 101715094462601) (lf 101715094462601)) (node (lf 33538661785629) (lf 12080021548) (lf 33538661785629) (lf 33538661785629)) (node (lf 7047258181) (lf 945866978798223434) (lf 7047258181) (lf 7047258181)) (lf 909375))) (node (node (node (lf 13221601413) (lf 3309863) (lf 13221601413) (lf 13221601413)) (node (lf 2214830105) (lf 117660831105096) (lf 2214830105) (lf 2214830105)) (node (lf 129207314800843) (lf 1008926169741606956) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 846753701665669132) (lf 1957999) (lf 1957999))) (node (node (lf 702640716170477700) (lf 3473751) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071952929991475342) (lf 6641611572038928285712) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106587207) (lf 9150593984532266614870) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028069) (lf 134152767569976) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182836931262867980292) (lf 3441023) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1107986675685277846) (lf 9150593950447406153752) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15101304989) (lf 13154115652) (lf 15101304989) (lf 15101304989)) (node (lf 16846315707) (lf 8560172059089269456956) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107389979) (lf 13826023502) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 131953073193006) (lf 516143) (lf 516143)) (node (lf 7449927719) (lf 1062977062656868447) (lf 7449927719) (lf 7449927719)) (lf 8658034801))) (node (node (node (lf 13355901063) (lf 3375413) (lf 13355901063) (lf 13355901063)) (node (lf 319523) (lf 1117005970372755534) (lf 319523) (lf 319523)) (node (lf 1062970471896088716) (lf 1135006070465953844) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13577380161132323242088) (lf 120956211920916) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892968591) (lf 3490145) (lf 13892968591) (lf 13892968591)) (node (lf 8929061901273753084066) (lf 9298167898639304491024) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53332287348809) (lf 9127583752) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130791) (lf 129755526299716) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 963859940119330832) (lf 1237015) (lf 1237015)) (node (lf 136901614280857) (lf 981870486713892892) (lf 136901614280857) (lf 136901614280857)) (node (lf 12987084341976450695256) (lf 16375513183) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 114852675792889672658288700) (lf 8707854098070271393852) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569869) (lf 13086818348) (lf 51131384569869) (lf 51131384569869)) (node (lf 1459221259681833026) (lf 136351656640566) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 66528037642313) (lf 101164197019656) (lf 66528037642313) (lf 66528037642313)) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 3408145) (lf 286739) (lf 286739)) (node (lf 8117288054694580748428) (lf 1135006070465789987) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1035941177349128326) (lf 123159932829786) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8255266859) (lf 8560136001704948105224) (lf 8255266859) (lf 8255266859))) (node (node (lf 83572548509828) (lf 3293509) (lf 83572548509828) (lf 83572548509828)) (node (lf 90068884478223274941366282) (lf 1135030262339436640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12470512453668972421186) (lf 8265105217603160948794) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7852679219) (lf 107763548586026) (lf 7852679219) (lf 7852679219))) (node (node (lf 1319057) (lf 3441009) (lf 1319057) (lf 1319057)) (node (lf 103915996995733) (lf 810731499300421656) (lf 103915996995733) (lf 103915996995733)) (node (lf 138003542139091) (lf 882782499154460684) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445950943288) (lf 828753596807315494) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 48929945346057) (lf 1008895936929988632) (lf 48929945346057) (lf 48929945346057)) (node (lf 846779546229620890) (lf 9150512887853136592924) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1990887) (lf 1004411581708681284) (lf 1990887) (lf 1990887)) (node (lf 9335178535360133824700) (lf 1062977062656868440) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 86441664369572614215221262) (lf 963877535123947578) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 58829979639883) (lf 100060390408236) (lf 58829979639883) (lf 58829979639883)) (node (lf 68726792429613) (lf 107761535320076) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1155085) (lf 3359055) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 100065222246416) (lf 1433647) (lf 1433647)) (node (lf 16443400341) (lf 1117024657037197384) (lf 16443400341) (lf 16443400341)) (node (lf 68727329415221) (lf 127555295051826) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14161436819) (lf 3187075) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 963853888912949272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567305453124927516) (lf 1004418175557320724) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1153058410315186360) (lf 9002956961756329164850) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 101715631349897) (lf 1335340) (lf 101715631349897) (lf 101715631349897)) (node (lf 12685107381) (lf 13825065004) (lf 12685107381) (lf 12685107381)) (node (lf 15906709733) (lf 1044946171204460618) (lf 15906709733) (lf 15906709733)) (lf 2105583))) (node (node (node (lf 2617319431) (lf 3244331) (lf 2617319431) (lf 2617319431)) (node (lf 6509830169) (lf 131954482479176) (lf 6509830169) (lf 6509830169)) (node (lf 1810635) (lf 810743595270570030) (lf 1810635) (lf 1810635)) (node (lf 7449731119) (lf 891789697939456012) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154255887) (lf 3277145) (lf 3154255887) (lf 3154255887)) (node (lf 16107552912) (lf 7600869285471334072336) (lf 16107552912) (lf 16107552912)) (node (lf 47834326425623) (lf 9150593986731289870426) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641205941) (lf 115461338054716) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10268876947) (lf 89619861889040) (lf 10268876947) (lf 10268876947)) (node (lf 31339772813337) (lf 100066027552796) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980353181) (lf 13556768842) (lf 16980353181) (lf 16980353181)) (node (lf 9298289549712696230074) (lf 8560181066288524214332) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550643867) (lf 15033983072) (lf 12550643867) (lf 12550643867)) (node (lf 1515681) (lf 12080185396) (lf 1515681) (lf 1515681)) (node (lf 16040927463) (lf 6936606350433440595976) (lf 16040927463) (lf 16040927463)) (lf 17249050865))) (node (node (node (lf 13745036271623) (lf 3408183) (lf 13745036271623) (lf 13745036271623)) (node (lf 1400995) (lf 1080981569252753494) (lf 1400995) (lf 1400995)) (node (lf 13893198023) (lf 8855364995867386429492) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200723048) (lf 7305757411287486660628) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1224988445433233416) (lf 3195235) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1482805) (lf 8043483061248158040088) (lf 1482805) (lf 1482805)) (node (lf 48934106505241) (lf 1004410478170505224) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577880247) (lf 127556637229126) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838675991) (lf 1008913528579162128) (lf 5838675991) (lf 5838675991)) (node (lf 33539064487979) (lf 810733699665920028) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450662432) (lf 91265841168422) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 139105067245789) (lf 891820484265033796) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736280076) (lf 119857706909740) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459221259480481796) (lf 131953878499386) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196222757368004680) (lf 9127526408) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 1204357) (lf 1204357)) (node (lf 8117414157133615890572) (lf 837769597188259894) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57729259987013) (lf 131956428636256) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 891787498916200456) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033385995) (lf 3227975) (lf 5033385995) (lf 5033385995)) (node (lf 129205167055019) (lf 1135043458626453624) (lf 129205167055019) (lf 129205167055019)) (node (lf 14698602707) (lf 981897974504865864) (lf 14698602707) (lf 14698602707)) (node (lf 7718199347) (lf 11409227818) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 3539313) (lf 5570207763) (lf 5570207763)) (node (lf 134702859493557) (lf 981868287690637336) (lf 134702859493557) (lf 134702859493557)) (node (lf 138003407790235) (lf 122604942458892) (lf 138003407790235) (lf 138003407790235)) (node (lf 113643749955257345633878072) (lf 8707709970787567370278) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 31338296188937) (lf 13087506460) (lf 31338296188937) (lf 31338296188937)) (node (lf 1126002723126591642) (lf 8265123215508996046876) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925315) (lf 990899676537126980) (lf 1925315) (lf 1925315)) (lf 1056879))) (node (node (node (lf 4630585349) (lf 3522845) (lf 4630585349) (lf 4630585349)) (node (lf 1826977) (lf 1080966176089964602) (lf 1826977) (lf 1826977)) (node (lf 12175328513094792527882) (lf 119852807815212) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091627) (lf 9395961868) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887580933094851559428) (lf 3539279) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11142328850567594819598) (lf 131951059927056) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443285653) (lf 9150548944137946316878) (lf 16443285653) (lf 16443285653)) (node (lf 13724936103172250681396) (lf 107764488110136) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 29139004465171) (lf 3416479) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669491) (lf 1116976278525247512) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832853149) (lf 1099000914557960212) (lf 14832853149) (lf 14832853149)) (node (lf 8389615675) (lf 9002857885863061717048) (lf 8389615675) (lf 8389615675))) (node (node (lf 828746454143238280) (lf 12080930868) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 139100906021021) (lf 16107044908) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906676933) (lf 990907373118521426) (lf 15906676933) (lf 15906676933)) (lf 2056415))) (node (node (node (lf 4765048839) (lf 3408175) (lf 4765048839) (lf 4765048839)) (node (lf 1319069) (lf 138551552344136) (lf 1319069) (lf 1319069)) (node (lf 15906463885) (lf 837768491569725492) (lf 15906463885) (lf 15906463885)) (node (lf 16175194287) (lf 97866467393556) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301985295) (lf 3178845) (lf 5301985295) (lf 5301985295)) (node (lf 63225610018867) (lf 8855247882485865283600) (lf 63225610018867) (lf 63225610018867)) (node (lf 135804116164807) (lf 9298240000213807661152) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443547829) (lf 129754989428796) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537345173) (lf 10939924496) (lf 10537345173) (lf 10537345173)) (node (lf 1405154423445291032) (lf 117658213859356) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 778331) (lf 778328) (lf 778331) (lf 778331)) (node (lf 70926889558125) (lf 945859281747066940) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12550627467) (lf 16643981379) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 123157382692916) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 8559919828922833928200) (lf 16040911047) (lf 16040911047)) (lf 17249018081))) (node (node (node (lf 40133315338245) (lf 3326265) (lf 40133315338245) (lf 40133315338245)) (node (lf 10847144907794593103878) (lf 1008926174237950042) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893165199) (lf 8265123228703135580212) (lf 13893165199) (lf 13893165199)) (node (lf 16175194345) (lf 1044916484390453268) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956877) (lf 3342691) (lf 9731956877) (lf 9731956877)) (node (lf 33538661834773) (lf 95667712540696) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526963769369) (lf 1004418174752014344) (lf 66526963769369) (lf 66526963769369)) (node (lf 9150697582724241866934) (lf 134154512400466) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268893331) (lf 10939990040) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665754) (lf 9297969746852769595420) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876645) (lf 1004410480452206634) (lf 876645) (lf 876645)) (node (lf 141304224719085) (lf 1044942872669519940) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506572230805) (lf 138549404860460) (lf 121506572230805) (lf 121506572230805)) (node (lf 47834058006599) (lf 14630469704) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803301) (lf 134149546344456) (lf 136905372803301) (lf 136905372803301)) (lf 3350935))))) (node (node (node (node (node (lf 90117) (lf 3178761) (lf 90117) (lf 90117)) (node (lf 103914654638229) (lf 98966985834548) (lf 103914654638229) (lf 103914654638229)) (node (lf 98531217821732469624815622) (lf 123159127523406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136355549880550) (lf 828737104132898824) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 84122371432583) (lf 3522875) (lf 84122371432583) (lf 84122371432583)) (node (lf 127005875298439) (lf 1117012567442522202) (lf 127005875298439) (lf 127005875298439)) (node (lf 16175079631) (lf 963870381587365942) (lf 16175079631) (lf 16175079631)) (node (lf 17248952557) (lf 101166210285606) (lf 17248952557) (lf 17248952557))) (node (node (lf 88520417976457) (lf 3178861) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325255864341) (lf 113259898847256) (lf 64325255864341) (lf 64325255864341)) (node (lf 1794139) (lf 666609717040283660) (lf 1794139) (lf 1794139)) (node (lf 66528306077785) (lf 127558113624156) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429642899) (lf 83567715835928) (lf 14429642899) (lf 14429642899)) (node (lf 103916399583387) (lf 981870486714122268) (lf 103916399583387) (lf 103916399583387)) (node (lf 106994141370981130044981282) (lf 1062972119015325738) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664527037) (lf 1044943972181147718) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1335431) (lf 3326229) (lf 1335431) (lf 1335431)) (node (lf 221207) (lf 1008913531129298998) (lf 221207) (lf 221207)) (node (lf 57730333745221) (lf 138555109113976) (lf 57730333745221) (lf 57730333745221)) (node (lf 15772246187) (lf 81373255860236) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 3457353) (lf 13624254603) (lf 13624254603)) (node (lf 1053944578863022218) (lf 6641530507245635469328) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605361377491) (lf 1135024762163740744) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 101167015591986) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319124) (lf 783709902878392344) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956382669815962) (lf 14966489108) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956283577) (lf 1044928579018358826) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 84628054252200188107194376) (lf 981891931620196380) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 33539064438813) (lf 9298239962830412316700) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 122608834773062) (lf 1876069) (lf 1876069)) (lf 1007711))) (node (node (node (lf 10000343173) (lf 3522847) (lf 10000343173) (lf 10000343173)) (node (lf 1826967) (lf 113260637044808) (lf 1826967) (lf 1826967)) (node (lf 13893197963) (lf 1008919572671741996) (lf 13893197963) (lf 13893197963)) (node (lf 16980517101) (lf 8707691942095406694412) (lf 16980517101) (lf 16980517101))) (node (node (lf 86321394720901) (lf 3293523) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040452263) (lf 837748699420786704) (lf 16040452263) (lf 16040452263)) (node (lf 1098999269451923604) (lf 9150566962934502342742) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712114419) (lf 120958627840056) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182728842672787832836) (lf 3359103) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135801968418967) (lf 9150548914451132366872) (lf 135801968418967) (lf 135801968418967)) (node (lf 16980386013) (lf 12348809272) (lf 16980386013) (lf 16980386013)) (node (lf 16980599003) (lf 7305793462074738245692) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107144219) (lf 589891) (lf 6107144219) (lf 6107144219)) (node (lf 1135011022429913244) (lf 11677532206) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7986815079) (lf 129757338239064) (lf 7986815079) (lf 7986815079)) (lf 8658067577))) (node (node (node (lf 11208351879) (lf 3195187) (lf 11208351879) (lf 11208351879)) (node (lf 1319057) (lf 1080977171206242382) (lf 1319057) (lf 1319057)) (node (lf 1810573) (lf 981883680853655604) (lf 1810573) (lf 1810573)) (node (lf 16040714415) (lf 111060607123476) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706443) (lf 3408225) (lf 13892706443) (lf 13892706443)) (node (lf 102816619602099) (lf 8265123208911926280208) (lf 102816619602099) (lf 102816619602099)) (node (lf 1108007568553951382) (lf 14965997631) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986667575) (lf 13154058308) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147990677) (lf 837759150552727568) (lf 12147990677) (lf 12147990677)) (node (lf 136901614297241) (lf 138548935098396) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827031) (lf 15571083368) (lf 1827031) (lf 1827031)) (node (lf 68726792364093) (lf 1062952873400926268) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537050976269) (lf 100066497314860) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 117659958689846) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 8707529810309797806088) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162371)))) (node (node (node (node (lf 90119) (lf 3326217) (lf 90119) (lf 90119)) (node (lf 121506572181645) (lf 981891933230809140) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023044231) (lf 123159664394326) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315742763) (lf 7231970428395444469768) (lf 7315742763) (lf 7315742763))) (node (node (lf 79174032212100) (lf 3195205) (lf 79174032212100) (lf 79174032212100)) (node (lf 1035927981061849222) (lf 1080987068958376032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131956429406352) (lf 1116994970222919738) (lf 131956429406352) (lf 131956429406352)) (node (lf 2105585) (lf 129753513033766) (lf 2105585) (lf 2105585))) (node (node (lf 1187981) (lf 3285391) (lf 1187981) (lf 1187981)) (node (lf 11363716799950966136852) (lf 131951596797976) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 104576584825608357357961242) (lf 765688908842614796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926620893241) (lf 134155988795496) (lf 70926620893241) (lf 70926620893241))) (node (node (lf 7896026202252887867526) (lf 963859940656201752) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001260109995) (lf 1134992876326420508) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 909828286174543928) (lf 1876163) (lf 1876163)) (node (lf 9445872513900345131196) (lf 1044956066809086040) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597579) (lf 3522841) (lf 1597579) (lf 1597579)) (node (lf 516119) (lf 102265520717882) (lf 516119) (lf 516119)) (node (lf 12101532535098123534344) (lf 98960878764076) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 68726792478765) (lf 97865930522636) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624369291) (lf 3260747) (lf 13624369291) (lf 13624369291)) (node (lf 59926403964941) (lf 9297861653864642740240) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832787605) (lf 1080987063388209224) (lf 14832787605) (lf 14832787605)) (node (lf 16309182643) (lf 115460666966066) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 9297969744653746339864) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 891794096455729172) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445854497302812360888) (lf 8117414167024857743410) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88520954912905) (lf 1116999920441557020) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723570810925) (lf 12214255660) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852630117) (lf 111057050468426) (lf 7852630117) (lf 7852630117)) (lf 115457138689183988937637950))) (node (node (node (lf 13221666949) (lf 3326247) (lf 13221666949) (lf 13221666949)) (node (lf 2214830097) (lf 119859854393416) (lf 2214830097) (lf 2214830097)) (node (lf 120410416439435) (lf 1135026961187029036) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211051) (lf 8707709956493916209164) (lf 7584211051) (lf 7584211051))) (node (node (lf 1171471) (lf 3539287) (lf 1171471) (lf 1171471)) (node (lf 1433745) (lf 6715425569931664982032) (lf 1433745) (lf 1433745)) (node (lf 48934106587159) (lf 9298167937122211463254) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980582645) (lf 107764756545596) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182836931263069331460) (lf 3473791) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1107986675685179542) (lf 9298167903037351002136) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 139103322218653) (lf 14966882372) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846250203) (lf 8707746011679214305340) (lf 16846250203) (lf 16846250203))) (node (node (lf 85232590957988797898440714) (lf 14362894422) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1548473) (lf 136351119769646) (lf 1548473) (lf 1548473)) (node (lf 7986798663) (lf 1099008066416705644) (lf 7986798663) (lf 7986798663)) (lf 8658034785))) (node (node (node (lf 13356032135) (lf 3391797) (lf 13356032135) (lf 13356032135)) (node (lf 352291) (lf 981902379597906006) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 7896134304032744914996) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 127553281785876) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7600842263877932630150) (lf 3514795) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8929043885775664726162) (lf 85772107743256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526963769431) (lf 14966390792) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130775) (lf 134153572876356) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677910035) (lf 963877532305375248) (lf 1677910035) (lf 1677910035)) (node (lf 16711622809) (lf 1008892084880769052) (lf 16711622809) (lf 16711622809)) (node (lf 12986944728738600517664) (lf 16376389748) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 114852675792889672121417788) (lf 9003002003250161090620) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85835946946058649289785356) (lf 113260637044780) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1459205866317692932) (lf 138550679928886) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 108807751488355205487820872) (lf 103363220307976) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3227907)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440913) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8117414157133615939732) (lf 1135006073083625524) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1035945575395639430) (lf 131956025983066) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7181262891) (lf 8707709954294892953608) (lf 7181262891) (lf 7181262891))) (node (node (lf 1138699) (lf 3342661) (lf 1138699) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 1135030264486920288) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12470404365078690807826) (lf 9298140900131284402234) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986896979) (lf 108863060230186) (lf 7986896979) (lf 7986896979))) (node (node (lf 1204243) (lf 3457393) (lf 1204243) (lf 1204243)) (node (lf 134702859460787) (lf 83567715909656) (lf 134702859460787) (lf 134702859460787)) (node (lf 138003542139035) (lf 909804096918732812) (lf 138003542139035) (lf 138003542139035)) (node (lf 113643749955258445950812216) (lf 7305757421183091310630) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 31337759285257) (lf 1008913529116033048) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126003273486450858) (lf 8043744272225569259548) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1892547) (lf 909834883244310596) (lf 1892547) (lf 1892547)) (node (lf 9445872510601273245884) (lf 1099005860212703320) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1089541) (lf 3440925) (lf 1089541) (lf 1089541)) (node (lf 1319067) (lf 981886984287633466) (lf 1319067) (lf 1319067)) (node (lf 50033081278475) (lf 102259413696556) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788193594314408036) (lf 108861046964236) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 15944059559947) (lf 3440975) (lf 15944059559947) (lf 15944059559947)) (node (lf 11142112669538808283150) (lf 9664266256) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16443482309) (lf 1135043453861691464) (lf 16443482309) (lf 16443482309)) (node (lf 68727597867061) (lf 129754318340146) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 981868287690866712) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567320846287716380) (lf 122605479329812) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1153058410180968632) (lf 8707908135768241799218) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 6789122479188201341064) (lf 548908) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685107357) (lf 14362001452) (lf 12685107357) (lf 12685107357)) (node (lf 16443580645) (lf 1062960569982378058) (lf 16443580645) (lf 16443580645)) (lf 2105567))) (node (node (node (lf 4764803079) (lf 3309867) (lf 4764803079) (lf 4764803079)) (node (lf 6509830161) (lf 136350381572168) (lf 6509830161) (lf 6509830161)) (node (lf 1941707) (lf 1116988373153153070) (lf 1941707) (lf 1941707)) (node (lf 16175194347) (lf 1044912086343942156) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301739535) (lf 3359067) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 7896017190651223769104) (lf 1466419) (lf 1466419)) (node (lf 103366625961301253300994070) (lf 9298167939321234718810) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712114357) (lf 12617187388) (lf 16712114357) (lf 16712114357))) (node (node (lf 10537312403) (lf 10939293740) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136309) (lf 102265050841116) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353181) (lf 14966931530) (lf 16980353181) (lf 16980353181)) (node (lf 2072701) (lf 8707755018878469062716) (lf 2072701) (lf 2072701))) (node (node (lf 14698127515) (lf 16107462768) (lf 14698127515) (lf 14698127515)) (node (lf 2105529) (lf 113261777895476) (lf 2105529) (lf 2105529)) (node (lf 16577798375) (lf 7231754255613330292744) (lf 16577798375) (lf 16577798375)) (lf 17249050849))) (node (node (node (lf 40133315338247) (lf 3424567) (lf 40133315338247) (lf 40133315338247)) (node (lf 1466531) (lf 1117010366271782998) (lf 1466531) (lf 1466531)) (node (lf 16040714443) (lf 9298086853637220974644) (lf 16040714443) (lf 16040714443)) (node (lf 1657395039200706664) (lf 7748479269057321205780) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224996691971784716) (lf 3228003) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33538930286643) (lf 8264843990133075312664) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526426882073) (lf 1004411577682149384) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781975) (lf 129755660517446) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691175955) (lf 1080953530431176720) (lf 3691175955) (lf 3691175955)) (node (lf 67623924949035) (lf 8043591149838238384156) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101304993) (lf 122606687289382) (lf 15101304993) (lf 15101304993)) (node (lf 139105067245757) (lf 909834882774548548) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736230924) (lf 123156241842220) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1876165) (lf 136351925076026) (lf 1876165) (lf 1876165)) (node (lf 13282196226605860044872) (lf 120955406614536) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3293443)))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 1335429) (lf 1335429)) (node (lf 270363) (lf 107214598111286) (lf 270363) (lf 270363)) (node (lf 40136939708425) (lf 136354475212896) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 1044909887320686600) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033517067) (lf 3260743) (lf 5033517067) (lf 5033517067)) (node (lf 129205167022219) (lf 83572547584016) (lf 129205167022219) (lf 129205167022219)) (node (lf 16309215443) (lf 1008919572671742024) (lf 16309215443) (lf 16309215443)) (node (lf 16577896691) (lf 120957688315946) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570224147) (lf 3178869) (lf 5570224147) (lf 5570224147)) (node (lf 134702591025301) (lf 1008889885857513496) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956933029675210) (lf 990868890211549196) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554793) (lf 6936777505910978658346) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 48932092846089) (lf 837759151358033948) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548349) (lf 8855419025868775440412) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 1062957271447494724) (lf 1925283) (lf 1925283)) (lf 1056863))) (node (node (node (lf 1409392645) (lf 3359007) (lf 1409392645) (lf 1409392645)) (node (lf 1269911) (lf 1080971125435793466) (lf 1269911) (lf 1269911)) (node (lf 12175328519691862294538) (lf 123151745351724) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177963) (lf 120955675049996) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887652997285959254020) (lf 3162451) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745452199) (lf 136349106503696) (lf 11745452199) (lf 11745452199)) (node (lf 134155184259268) (lf 8265123242996786741326) (lf 134155184259268) (lf 134155184259268)) (node (lf 13724918087124272316468) (lf 108863999754296) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 15944596496389) (lf 3441021) (lf 15944596496389) (lf 15944596496389)) (node (lf 101717107859607) (lf 1134990677303164952) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353243) (lf 14966636582) (lf 16980353243) (lf 16980353243)) (node (lf 8255332411) (lf 882806687940509752) (lf 8255332411) (lf 8255332411))) (node (node (lf 828750302635278472) (lf 12215148598) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685058205) (lf 16643981356) (lf 12685058205) (lf 12685058205)) (node (lf 16443547845) (lf 1062964968028889170) (lf 16443547845) (lf 16443547845)) (lf 2023663))) (node (node (node (lf 9597689991) (lf 3457327) (lf 9597689991) (lf 9597689991)) (node (lf 15100813469) (lf 963883580894396494) (lf 15100813469) (lf 15100813469)) (node (lf 1810629) (lf 8855274923874838855732) (lf 1810629) (lf 1810629)) (node (lf 16040943823) (lf 101165002326036) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956875) (lf 3244381) (lf 9731956875) (lf 9731956875)) (node (lf 32439150206995) (lf 9297969740255699828752) (lf 32439150206995) (lf 32439150206995)) (node (lf 118211661586583) (lf 9298276029010826690656) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298276040563618513076) (lf 134153036005436) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 99516071190661) (lf 13087408144) (lf 99516071190661) (lf 99516071190661)) (node (lf 11511308765289750364184) (lf 119857237147676) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 778327) (lf 1826904) (lf 778327) (lf 778327)) (node (lf 70926889558109) (lf 8117513251714218213436) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14698111115) (lf 16644595832) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 131953475846196) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 81372987424776) (lf 16040911015) (lf 16040911015)) (lf 2105593))) (node (node (node (lf 40133852274697) (lf 3359035) (lf 40133852274697) (lf 40133852274697)) (node (lf 10847144912192639614982) (lf 1008926176385433690) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8781650092016033906830) (lf 8855419039062914973748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194345) (lf 1062930883168370708) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956877) (lf 3178857) (lf 9731956877) (lf 9731956877)) (node (lf 64325524299827) (lf 98966247473176) (lf 64325524299827) (lf 64325524299827)) (node (lf 66526426767385) (lf 74773166751752) (lf 66526426767385) (lf 66526426767385)) (node (lf 2039929) (lf 14764703832) (lf 2039929) (lf 2039929))) (node (node (lf 10268893319) (lf 878297595049787416) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550600218) (lf 837755297430192156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942181) (lf 1004413778987139114) (lf 942181) (lf 942181)) (node (lf 141304224719069) (lf 1062957271447437380) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103914386186381) (lf 927848737299611694) (lf 103914386186381) (lf 103914386186381)) (node (lf 47834057990151) (lf 15033172040) (lf 47834057990151) (lf 47834057990151)) (node (lf 1117024664621465828) (lf 765686709349597192) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 155653) (lf 155653)) (node (lf 121506840682645) (lf 107214463893556) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821735768159698950) (lf 131955220676686) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355549880548) (lf 8117396129536604045320) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 84122371432581) (lf 3350935) (lf 84122371432581) (lf 84122371432581)) (node (lf 819750800901554310) (lf 1135026963804553306) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1974497) (lf 1008906378532159542) (lf 1974497) (lf 1974497)) (node (lf 1974509) (lf 103365233573926) (lf 1974509) (lf 1974509))) (node (node (lf 9731940489) (lf 3244397) (lf 9731940489) (lf 9731940489)) (node (lf 64325524299797) (lf 117657945423896) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398278219) (lf 1004384090159480844) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077753) (lf 129757136912476) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159239) (lf 107212584845336) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393259) (lf 1008892084880998428) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892581) (lf 1004418177570586674) (lf 1892581) (lf 1892581)) (node (lf 139104664395965) (lf 1044946171204403274) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1597575) (lf 3375385) (lf 1597575) (lf 1597575)) (node (lf 221199) (lf 1116999922186387510) (lf 221199) (lf 221199)) (node (lf 48933166948361) (lf 95662343831596) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234301610) (lf 666609716570521612) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 3162443) (lf 11476787339) (lf 11476787339)) (node (lf 8633913991695749628042) (lf 702640711539064848) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056095482002) (lf 1008926169741606984) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 103366038880306) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 3277175) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675319574676) (lf 810731500642664472) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810525) (lf 1004400583371014164) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 8707908131370195288106) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 84122774184073) (lf 1008895937198424092) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570860077) (lf 9298275991627431346204) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315726437) (lf 1062958370959122502) (lf 7315726437) (lf 7315726437)) (lf 974959))) (node (node (node (lf 13221568645) (lf 3162407) (lf 13221568645) (lf 13221568645)) (node (lf 999887088542466190) (lf 113262784528456) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15772377291) (lf 1008923970718318636) (lf 15772377291) (lf 15772377291)) (node (lf 16980484325) (lf 7305757406889440149516) (lf 16980484325) (lf 16980484325))) (node (node (lf 10537279629) (lf 3359063) (lf 10537279629) (lf 10537279629)) (node (lf 131403384971407) (lf 79169669398544) (lf 131403384971407) (lf 131403384971407)) (node (lf 134155184144532) (lf 9298140915524447191126) (lf 134155184144532) (lf 134155184144532)) (node (lf 136905641320629) (lf 127555697705016) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10182836931263069331474) (lf 3383707) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 828762948696850582) (lf 8265123213309972791320) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101304989) (lf 14966784056) (lf 15101304989) (lf 15101304989)) (node (lf 16980598971) (lf 7748515319844572790844) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959644179) (lf 1597512) (lf 3959644179) (lf 3959644179)) (node (lf 516155) (lf 113261375242286) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 134155384815704) (lf 7047274567) (lf 7047274567)) (lf 8658067569))) (node (node (node (lf 13355835527) (lf 3227955) (lf 13355835527) (lf 13355835527)) (node (lf 1843361) (lf 1080977173353726030) (lf 1843361) (lf 1843361)) (node (lf 1941645) (lf 1008905279020531764) (lf 1941645) (lf 1941645)) (node (lf 8855513644349823500462) (lf 115458653700116) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222791) (lf 3440993) (lf 11745222791) (lf 11745222791)) (node (lf 133603213598867) (lf 9298140877041540218896) (lf 133603213598867) (lf 133603213598867)) (node (lf 1108007568553853078) (lf 666607518017028104) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113038991888536552793096246) (lf 120959433146436) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12147925125) (lf 107212047974416) (lf 12147925125) (lf 12147925125)) (node (lf 12416622745) (lf 810733698323677212) (lf 12416622745) (lf 12416622745)) (node (lf 1827023) (lf 15838576735) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419804) (lf 1098981670956761148) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129237020685) (lf 102265520603180) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 123157516910646) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 93467615510536) (lf 1908841) (lf 1908841)) (lf 3187075)))) (node (node (node (node (lf 155655) (lf 3326221) (lf 155655) (lf 155655)) (node (lf 121508719730837) (lf 1008905283517022260) (lf 121508719730837) (lf 121508719730837)) (node (lf 1035945575865442498) (lf 131955757547606) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449960523) (lf 846751502642413576) (lf 7449960523) (lf 7449960523))) (node (node (lf 83572078723204) (lf 3227973) (lf 83572078723204) (lf 83572078723204)) (node (lf 1400875) (lf 1117015863829921888) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 1135009369000837178) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 101166478721066) (lf 1990771) (lf 1990771))) (node (node (lf 10805715081) (lf 3375473) (lf 10805715081) (lf 10805715081)) (node (lf 101716973740181) (lf 136349643374616) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608357357895706) (lf 801717705861644300) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66527500640313) (lf 134156257230956) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1253401) (lf 963877532842246168) (lf 1253401) (lf 1253401)) (node (lf 138001260109979) (lf 8043708243428550230044) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876131) (lf 1099000916973879352) (lf 1876131) (lf 1876131)) (node (lf 9445872513900345000124) (lf 1062970465587003480) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1335443) (lf 3244315) (lf 1335443) (lf 1335443)) (node (lf 516111) (lf 927843788759089210) (lf 516111) (lf 516111)) (node (lf 12101532535098123517960) (lf 1008905279020367916) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 62129722662957) (lf 101164465455116) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 13624500363) (lf 3293515) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723149) (lf 9664036880) (lf 59927477723149) (lf 59927477723149)) (node (lf 16443400389) (lf 1117015860944044104) (lf 16443400389) (lf 16443400389)) (node (lf 9224480056519836713138) (lf 11946098738) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 3506553) (lf 12013756563) (lf 12013756563)) (node (lf 65424633258023) (lf 837753098406936600) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057693) (lf 1004411578487455764) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315284664) (lf 8707709977384637136946) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715631349909) (lf 1135014318951071772) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723570810909) (lf 12482723884) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693637) (lf 122609103208522) (lf 7315693637) (lf 7315693637)) (lf 2105595))) (node (node (node (lf 882786900221427845) (lf 3162411) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 6509830173) (lf 123156241842248) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 1117015860944044076) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 882782498684698636) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973579) (lf 3178841) (lf 1140973579) (lf 1140973579)) (node (lf 1974447) (lf 6862999522521609830416) (lf 1974447) (lf 1974447)) (node (lf 65426915254343) (lf 9298276023513268551766) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104933028021) (lf 108864268189756) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 86321931657363) (lf 3506559) (lf 86321931657363) (lf 86321931657363)) (node (lf 1107986125593821334) (lf 10469343260) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2072797) (lf 13288333382) (lf 2072797) (lf 2072797)) (node (lf 16846250171) (lf 891816086218522684) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361555) (lf 14631067738) (lf 10537361555) (lf 10537361555)) (node (lf 1548449) (lf 100067638165556) (lf 1548449) (lf 1548449)) (node (lf 7986798631) (lf 5460866824533992112136) (lf 7986798631) (lf 7986798631)) (lf 8657969249))) (node (node (node (lf 7305658333200028598407) (lf 3424565) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 417827) (lf 1008923975214694486) (lf 417827) (lf 417827)) (node (lf 12322920488879339945998) (lf 8043708256622689763380) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657386792662171752) (lf 129752305074196) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1187857) (lf 3539297) (lf 1187857) (lf 1187857)) (node (lf 8929061900174174208146) (lf 6641530511643681980440) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53332287348761) (lf 765686709819359240) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130743) (lf 111063962566726) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677910023) (lf 981874338628845584) (lf 1677910023) (lf 1677910023)) (node (lf 1116994424628740248) (lf 1134992876326191132) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 106390194929471084095537184) (lf 882796792805621798) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 114852675792886373586534460) (lf 8707908141265799938108) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127537679366701088780) (lf 117658683621420) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11953940559313576148996) (lf 12482838586) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196226605860044900) (lf 107761266884616) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 1106053) (lf 1106053)) (node (lf 8117414157133615939724) (lf 1135006070465912884) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8486466157489704943750) (lf 136354072559706) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 9002857859474782650376) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885787659) (lf 3162439) (lf 2885787659) (lf 2885787659)) (node (lf 90068884532267569981440010) (lf 1135039058432458864) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12470512451469747699730) (lf 9298167921729048674362) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986896947) (lf 111062083518506) (lf 7986896947) (lf 7986896947))) (node (node (lf 1812111379) (lf 3482023) (lf 1812111379) (lf 1812111379)) (node (lf 134702322573461) (lf 927825091356885016) (lf 134702322573461) (lf 134702322573461)) (node (lf 120410684874907) (lf 945832893937762316) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643491687329514818043960) (lf 846767995316830246) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 48929945329673) (lf 1116999920173121560) (lf 48929945329673) (lf 48929945329673)) (node (lf 1126003273486450842) (lf 8265105201110486532124) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1892515) (lf 107758515585092) (lf 1892515) (lf 1892515)) (node (lf 1056891) (lf 1099008059235991640) (lf 1056891) (lf 1056891)))) (node (node (node (lf 872488965) (lf 3473693) (lf 872488965) (lf 872488965)) (node (lf 1319063) (lf 1008908582051905594) (lf 1319063) (lf 1319063)) (node (lf 12175328519692063694914) (lf 113254932742188) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429734148749317144620) (lf 111060070252556) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 15944059559941) (lf 3457359) (lf 15944059559941) (lf 15944059559941)) (node (lf 11142328850567594852390) (lf 117657408552976) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14832672917) (lf 8043744299713359953998) (lf 14832672917) (lf 14832672917)) (node (lf 68727329300533) (lf 134152364916786) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1220629) (lf 3375485) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 1008889885857742872) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810651) (lf 1004423673115541524) (lf 1810651) (lf 1810651)) (node (lf 2056315) (lf 846777890921480248) (lf 2056315) (lf 2056315))) (node (node (lf 720660063086346376) (lf 1597484) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16980091067) (lf 14630469676) (lf 16980091067) (lf 16980091067)) (node (lf 15638241477) (lf 1099000918181838922) (lf 15638241477) (lf 15638241477)) (lf 2056439))) (node (node (node (lf 4764852231) (lf 3457325) (lf 4764852231) (lf 4764852231)) (node (lf 10805813401) (lf 136352529055816) (lf 10805813401) (lf 10805813401)) (node (lf 1663117) (lf 9150512897748741242926) (lf 1663117) (lf 1663117)) (node (lf 16175194343) (lf 1062926485121859596) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301723147) (lf 3391835) (lf 5301723147) (lf 5301723147)) (node (lf 32439284441139) (lf 8043591143241168617488) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038939215151126) (lf 9298239996915272777818) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549861) (lf 120958896275516) (lf 16980549861) (lf 16980549861))) (node (node (lf 12147925139) (lf 123156241842243) (lf 12147925139) (lf 12147925139)) (node (lf 66524279136281) (lf 10469572636) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 14093639762) (lf 1826911) (lf 1826911)) (node (lf 68727732084845) (lf 9002902924058358759484) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627475) (lf 16107724912) (lf 12550627475) (lf 12550627475)) (node (lf 140750106329248) (lf 117659824472116) (lf 140750106329248) (lf 140750106329248)) (node (lf 15638257863) (lf 630578720528236552) (lf 15638257863) (lf 15638257863)) (lf 2105597))) (node (node (node (lf 40133852209159) (lf 3506487) (lf 40133852209159) (lf 40133852209159)) (node (lf 1368103) (lf 1117010368419266646) (lf 1368103) (lf 1368103)) (node (lf 13893197967) (lf 8265105214304626065460) (lf 13893197967) (lf 13893197967)) (node (lf 132507192107241) (lf 846758099712180244) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1224996691971784712) (lf 3260771) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 31339638579221) (lf 9297861658262689251352) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769417) (lf 909801897895477256) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781943) (lf 134153707094086) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838659603) (lf 1134996725959720976) (lf 5838659603) (lf 5838659603)) (node (lf 94902964506261946789871642) (lf 8264952078723155656732) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1153045214564941984) (lf 1099000915765919782) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139105067180253) (lf 9002920942854914785348) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 86322065875085) (lf 123158389325868) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613957) (lf 13825065032) (lf 1613957) (lf 1613957)) (node (lf 13282196226605860028488) (lf 127552476479496) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 1597573) (lf 1597573)) (node (lf 270359) (lf 927841589735833654) (lf 270359) (lf 270359)) (node (lf 57730333745223) (lf 138553498501216) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943787) (lf 1062924286098604040) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 3293511) (lf 9597722763) (lf 9597722763)) (node (lf 837765199679471754) (lf 6641512492847125954576) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14430134419) (lf 981902372551442504) (lf 14430134419) (lf 14430134419)) (node (lf 16846332147) (lf 127554758180906) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570256915) (lf 3195253) (lf 5570256915) (lf 5570256915)) (node (lf 134702859460757) (lf 1080947480969183256) (lf 134702859460757) (lf 134702859460757)) (node (lf 8191345281055680184474) (lf 1044912086343999500) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554745) (lf 846770194340085802) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 84628054144109948558278664) (lf 107212853280796) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 33539064504365) (lf 9150566931048665137180) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990851) (lf 909835982755938374) (lf 1990851) (lf 1990851)) (lf 1056831))) (node (node (node (lf 4630618117) (lf 3408159) (lf 4630618117) (lf 4630618117)) (node (lf 1269903) (lf 1116999922454822970) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385788735498) (lf 131948912115756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484331) (lf 127552744914956) (lf 16980484331) (lf 16980484331))) (node (node (lf 86321394720907) (lf 3195219) (lf 86321394720907) (lf 86321394720907)) (node (lf 11745452175) (lf 138548129792016) (lf 11745452175) (lf 11745452175)) (node (lf 120960373522580) (lf 9150593980134220103758) (lf 120960373522580) (lf 120960373522580)) (node (lf 13724936101522781798452) (lf 111063023042616) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 29139004497941) (lf 3473789) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669479) (lf 8265069170114444247064) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853149) (lf 14966669354) (lf 14832853149) (lf 14832853149)) (node (lf 8255135803) (lf 1044936275599753272) (lf 8255135803) (lf 8255135803))) (node (node (lf 828750302635262088) (lf 12483584058) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16980091061) (lf 16912449580) (lf 16980091061) (lf 16980091061)) (node (lf 1099008067021611204) (lf 1099000918718709842) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 2023647))) (node (node (node (lf 10134560903) (lf 3506479) (lf 10134560903) (lf 10134560903)) (node (lf 10805780625) (lf 963883583041880142) (lf 10805780625) (lf 10805780625)) (node (lf 1941701) (lf 9297996781644673400884) (lf 1941701) (lf 1941701)) (node (lf 16040943791) (lf 103364025614356) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956871) (lf 3277149) (lf 9731956871) (lf 9731956871)) (node (lf 63225878454323) (lf 7896026197850478526480) (lf 63225878454323) (lf 63225878454323)) (node (lf 135804116066455) (lf 9298276037806919712880) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 108864805060676) (lf 2023543) (lf 2023543))) (node (node (lf 10268876933) (lf 89619861700624) (lf 10268876933) (lf 10268876933)) (node (lf 12416639157) (lf 123155772080156) (lf 12416639157) (lf 12416639157)) (node (lf 778319) (lf 14764728412) (lf 778319) (lf 778319)) (node (lf 68727329366109) (lf 9002956967253887303740) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698373275) (lf 16912769148) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 136351522422836) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 6936642379230459625480) (lf 16577781959) (lf 16577781959)) (lf 17248952545))) (node (node (node (lf 79791760533807327459983364) (lf 3391803) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059360903) (lf 1080983768276009050) (lf 100617059360903) (lf 100617059360903)) (node (lf 1843407) (lf 9298140896832749518900) (lf 1843407) (lf 1843407)) (node (lf 1974511) (lf 8707908119275567382548) (lf 1974511) (lf 1974511))) (node (node (lf 9731956873) (lf 3211625) (lf 9731956873) (lf 9731956873)) (node (lf 64324987412501) (lf 100065759117336) (lf 64324987412501) (lf 64324987412501)) (node (lf 12691900407449987498056) (lf 122604674023432) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66528440393817) (lf 15570108504) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12282175639) (lf 878300893584719896) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648939) (lf 9297996768450533867548) (lf 103916399648939) (lf 103916399648939)) (node (lf 876647) (lf 1004418177033715754) (lf 876647) (lf 876647)) (node (lf 141304224719037) (lf 8707854102468317904964) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121506572230797) (lf 1008913530592428078) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821735768226848834) (lf 16107044936) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1117024664621465828) (lf 6936777487219280986120) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3449251))))) (node (node (node (node (node (lf 286725) (lf 3260681) (lf 286725) (lf 286725)) (node (lf 103914654638221) (lf 927840490224205876) (lf 103914654638221) (lf 103914654638221)) (node (lf 127008023109831) (lf 136353267253326) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 8707691939896383438856) (lf 1925227) (lf 1925227))) (node (node (lf 684626317392527492) (lf 3547567) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035927981531652258) (lf 1135026965952036954) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1843345) (lf 8265069186607118663734) (lf 1843345) (lf 1843345)) (node (lf 17248952553) (lf 107763280150566) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731940489) (lf 3260781) (lf 9731940489) (lf 9731940489)) (node (lf 11363716799950966136882) (lf 119856968712216) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 67626206978123) (lf 9396019212) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528305946681) (lf 134155183489116) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429642887) (lf 927831143637172248) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393243) (lf 1080949679992668188) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925349) (lf 1062947375842844722) (lf 1925349) (lf 1925349)) (node (lf 139104127525053) (lf 8707854105766852788298) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1204363) (lf 3424537) (lf 1204363) (lf 1204363)) (node (lf 778267) (lf 1135007172595253302) (lf 778267) (lf 778267)) (node (lf 57729259970569) (lf 819754091852234796) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 91268860657676) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 3195211) (lf 13624270987) (lf 13624270987)) (node (lf 33538124898317) (lf 8043483056850111528976) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832787653) (lf 1117012562409111624) (lf 14832787653) (lf 14832787653)) (node (lf 16846315731) (lf 107764085456946) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 3375481) (lf 14161191059) (lf 14161191059)) (node (lf 1098981675520925844) (lf 8043591147639215128600) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 68725987057755) (lf 1004403881905946644) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956185273) (lf 9002839868166017318962) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101715094462613) (lf 1008913529384468508) (lf 101715094462613) (lf 101715094462613)) (node (lf 68723570860061) (lf 11677319212) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 1099000917913403462) (lf 7852597349) (lf 7852597349)) (lf 909407))) (node (node (node (lf 10000375941) (lf 3211559) (lf 10000375941) (lf 10000375941)) (node (lf 1318945) (lf 117658683621448) (lf 1318945) (lf 1318945)) (node (lf 14698504331) (lf 1117010363385823276) (lf 14698504331) (lf 14698504331)) (node (lf 1135039063399416036) (lf 7748479264659274694668) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10537246853) (lf 3424599) (lf 10537246853) (lf 10537246853)) (node (lf 131403384938639) (lf 1008885487811002384) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 8855446079352376918102) (lf 1761367) (lf 1761367)) (node (lf 16980549875) (lf 129754720993336) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182836929063844724740) (lf 3408255) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107986675685277862) (lf 9298140881439586730008) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16980386013) (lf 14966816828) (lf 16980386013) (lf 16980386013)) (node (lf 16846315739) (lf 882808886963765308) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959644171) (lf 13825761358) (lf 3959644171) (lf 3959644171)) (node (lf 516151) (lf 123156980039726) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 1062970465587028060) (lf 7047274535) (lf 7047274535)) (lf 8658067553))) (node (node (node (lf 11208417415) (lf 3277107) (lf 11208417415) (lf 11208417415)) (node (lf 1335331) (lf 1117005968225271886) (lf 1335331) (lf 1335331)) (node (lf 15906414733) (lf 1080962874132201524) (lf 15906414733) (lf 15906414733)) (node (lf 1974385) (lf 9932832788) (lf 1974385) (lf 1974385))) (node (node (lf 13892706439) (lf 3473761) (lf 13892706439) (lf 13892706439)) (node (lf 6863008549520194945170) (lf 8855446040869469945872) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798001593970114710) (lf 1004384089891045384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130803) (lf 127556503011396) (lf 16712130803) (lf 16712130803))) (node (node (lf 6641530511650192507012) (lf 927831143100301328) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711622837) (lf 85766739165212) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 15839518828) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658419772) (lf 8560280145480326545468) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569877) (lf 10939334700) (lf 51131384569877) (lf 51131384569877)) (node (lf 1613893) (lf 131953610063926) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 97865662087176) (lf 66528037642343) (lf 66528037642343)) (lf 3195139)))) (node (node (node (node (lf 155659) (lf 3375377) (lf 155659) (lf 155659)) (node (lf 6936696433977169445004) (lf 1008913530995081268) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 963883583311200390) (lf 136353804124246) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449960491) (lf 8117414143935113560072) (lf 7449960491) (lf 7449960491))) (node (node (lf 83572548509830) (lf 3260741) (lf 83572548509830) (lf 83572548509830)) (node (lf 32438747504683) (lf 1117015865977405536) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033618214931) (lf 8265069188806141919290) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679251) (lf 103365502009386) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187977) (lf 3408241) (lf 1187977) (lf 1187977)) (node (lf 134702591025331) (lf 138548666662936) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825607806998102042) (lf 846753702135431180) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 113643749955258445950943320) (lf 7305739406784581795878) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 48929945346069) (lf 981891931351760920) (lf 48929945346069) (lf 48929945346069)) (node (lf 138001260044443) (lf 8265069172313467502620) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925351) (lf 1062952873400983612) (lf 1925351) (lf 1925351)) (node (lf 9445872513899808129212) (lf 1098999263142838360) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1597587) (lf 3375389) (lf 1597587) (lf 1597587)) (node (lf 778255) (lf 963872585778118714) (lf 778255) (lf 778255)) (node (lf 1663051) (lf 1135006070465789996) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 103363488743436) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7453250302387237781643) (lf 3342667) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1351139265865949196) (lf 98965710602256) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 14161584277) (lf 1135030259721961544) (lf 14161584277) (lf 14161584277)) (node (lf 2007157) (lf 120958225186866) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 3539321) (lf 14161240211) (lf 14161240211)) (node (lf 65424633258007) (lf 927825091357114392) (lf 65424633258007) (lf 65424633258007)) (node (lf 1567320846489067610) (lf 909808494965243924) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1121531563521933496) (lf 9002902918560800620594) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 101715094446217) (lf 360483) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570745373) (lf 589868) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852564549) (lf 990902975072010314) (lf 7852564549) (lf 7852564549)) (lf 2105591))) (node (node (node (lf 1105927) (lf 3195179) (lf 1105927) (lf 1105927)) (node (lf 2214797329) (lf 123158389325896) (lf 2214797329) (lf 2214797329)) (node (lf 1663173) (lf 1135030259721961516) (lf 1663173) (lf 1663173)) (node (lf 7584210991) (lf 8560172032700990390284) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140973575) (lf 3211609) (lf 1140973575) (lf 1140973575)) (node (lf 1974417) (lf 810727102596153360) (lf 1974417) (lf 1974417)) (node (lf 48934106488855) (lf 8855446081551400173658) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114405) (lf 111063291478076) (lf 16712114405) (lf 16712114405))) (node (node (lf 99516071190675) (lf 3539327) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515577) (lf 98966515908636) (lf 1515577) (lf 1515577)) (node (lf 1810589) (lf 14966898758) (lf 1810589) (lf 1810589)) (node (lf 16846119099) (lf 8117459208518689669180) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361547) (lf 15033720928) (lf 10537361547) (lf 10537361547)) (node (lf 2105533) (lf 102266661453876) (lf 2105533) (lf 2105533)) (node (lf 6912794663) (lf 76974940848136) (lf 6912794663) (lf 6912794663)) (lf 17249050873))) (node (node (node (lf 1122313) (lf 3359031) (lf 1122313) (lf 1122313)) (node (lf 1368227) (lf 1008923977362178134) (lf 1368227) (lf 1368227)) (node (lf 12322920488879339913230) (lf 8265069185507607035956) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200723052) (lf 134150351650836) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9346855575561) (lf 3162467) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929061901273685835922) (lf 702645109585575960) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426882121) (lf 882780300131205128) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577880279) (lf 13288276038) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691192343) (lf 1008895936393117712) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 783712101901647900) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695200) (lf 909818390569893926) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067245805) (lf 9003056046445689634876) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736280084) (lf 117660831105068) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953940559313576148996) (lf 123157785346106) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282160193960349040712) (lf 108860778528776) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3260675)))) (node (node (node (node (lf 1138821) (lf 3490065) (lf 1138821) (lf 1138821)) (node (lf 8117414155484147122316) (lf 1135014320561684532) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933166964805) (lf 138553095848026) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846266603) (lf 882780299661443080) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033271307) (lf 3211591) (lf 5033271307) (lf 5033271307)) (node (lf 102816082649227) (lf 1135039060579942512) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668770955282) (lf 963883575726948424) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255332435) (lf 115460130095146) (lf 8255332435) (lf 8255332435))) (node (node (lf 3422724115) (lf 3506545) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447573) (lf 963853888912719896) (lf 103916265447573) (lf 103916265447573)) (node (lf 138003407855771) (lf 1004418175020449804) (lf 138003407855771) (lf 138003407855771)) (node (lf 113643749955258445145505848) (lf 8117414160427787976742) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 48932092846101) (lf 10940022812) (lf 48932092846101) (lf 48932092846101)) (node (lf 1126003273486385306) (lf 9150548916650155622428) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1990891) (lf 122608700555332) (lf 1990891) (lf 1990891)) (node (lf 1056887) (lf 9003074085033454960744) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 1409359877) (lf 1409359877)) (node (lf 1319055) (lf 1008913531397734458) (lf 1319055) (lf 1319055)) (node (lf 12175256455500754599946) (lf 117653516124204) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788191944845590572) (lf 115458116829196) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 24740957921293) (lf 3490127) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142328850567594852366) (lf 123154966773776) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443482261) (lf 8265105228598277226574) (lf 16443482261) (lf 16443482261)) (node (lf 13724936103172250681444) (lf 103366441533496) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 15944596496403) (lf 3391869) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107957911) (lf 1080947480969412632) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353243) (lf 1062930883168428052) (lf 16980353243) (lf 16980353243)) (node (lf 8389615707) (lf 8560136028093227171896) (lf 8389615707) (lf 8389615707))) (node (node (lf 828750302635278484) (lf 11678277678) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 139100906021045) (lf 15033172012) (lf 139100906021045) (lf 139100906021045)) (node (lf 16443613413) (lf 122609640079442) (lf 16443613413) (lf 16443613413)) (lf 2056431))) (node (node (node (lf 4764917767) (lf 3359023) (lf 4764917767) (lf 4764917767)) (node (lf 10805813393) (lf 138546787188771) (lf 10805813393) (lf 10805813393)) (node (lf 13624713357) (lf 8265105211006091182126) (lf 13624713357) (lf 13624713357)) (node (lf 16175194319) (lf 93468420816916) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301723143) (lf 3490139) (lf 5301723143) (lf 5301723143)) (node (lf 30240126951443) (lf 8264952072126085890064) (lf 30240126951443) (lf 30240126951443)) (node (lf 103367511432038939215052822) (lf 9298276025712291807322) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549813) (lf 127555966140476) (lf 16980549813) (lf 16980549813))) (node (node (lf 86321931657349) (lf 734172510832263184) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524279119897) (lf 113260167282716) (lf 66524279119897) (lf 66524279119897)) (node (lf 794719) (lf 14966997074) (lf 794719) (lf 794719)) (node (lf 68727732084829) (lf 909830484728037436) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14698111123) (lf 16644333688) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 119858847760436) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 8117197971152999383048) (lf 15638257831) (lf 15638257831)) (lf 17249018097))) (node (node (node (lf 13745036271621) (lf 3178809) (lf 13745036271621) (lf 13745036271621)) (node (lf 10846928735012479320070) (lf 1135024766928781398) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040714439) (lf 9298122882434240004148) (lf 16040714439) (lf 16040714439)) (node (lf 16175194349) (lf 8707709960891962720276) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971768328) (lf 3309923) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64325255864371) (lf 10200907800) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332287234073) (lf 1004413776705437704) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577650871) (lf 129756465823826) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 878287699444989976) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665770) (lf 8855247889082935050268) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 843877) (lf 1004400584847409194) (lf 843877) (lf 843877)) (node (lf 139105067180221) (lf 990899676335767620) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914386186389) (lf 131952334995500) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630279) (lf 14362001480) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 129751499767816) (lf 136905372803303) (lf 136905372803303)) (lf 3326211)))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 1138823) (lf 1138823)) (node (lf 270351) (lf 963877534855512118) (lf 270351) (lf 270351)) (node (lf 48933166964745) (lf 136355548954736) (lf 48933166964745) (lf 48933166964745)) (node (lf 16846250187) (lf 1098953083654438920) (lf 16846250187) (lf 16846250187))) (node (node (lf 10403029131) (lf 3342663) (lf 10403029131) (lf 10403029131)) (node (lf 1053944579064422562) (lf 7895891089861657165840) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16309248211) (lf 1008923970718318664) (lf 16309248211) (lf 16309248211)) (node (lf 16443662547) (lf 129753781469226) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570453523) (lf 3277173) (lf 5570453523) (lf 5570453523)) (node (lf 846777897163571348) (lf 1116976278525018136) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 9224371956933029675162) (lf 1062926485121916940) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775456441) (lf 8707709972986590625834) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84628054252200188107210772) (lf 963877533110681628) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 33539064504349) (lf 8855446047466539712540) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990819) (lf 1004413780866187334) (lf 1990819) (lf 1990819)) (lf 1007735))) (node (node (node (lf 4630683653) (lf 3473695) (lf 4630683653) (lf 4630683653)) (node (lf 1826971) (lf 1135009371618508858) (lf 1826971) (lf 1826971)) (node (lf 14698537163) (lf 136347495497772) (lf 14698537163) (lf 14698537163)) (node (lf 139104396091621) (lf 129751768203276) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731940491) (lf 3227987) (lf 9731940491) (lf 9731940491)) (node (lf 16040452267) (lf 810727101253910544) (lf 16040452267) (lf 16040452267)) (node (lf 134155184259220) (lf 9298167932724164952142) (lf 134155184259220) (lf 134155184259220)) (node (lf 13724936103172250566708) (lf 115461069619256) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 29138736029701) (lf 3506557) (lf 29138736029701) (lf 29138736029701)) (node (lf 100617327796375) (lf 9150512885654113337368) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766813) (lf 11946156082) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599027) (lf 8707908139066776682552) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269787) (lf 589859) (lf 1269787) (lf 1269787)) (node (lf 16980091037) (lf 98967723868206) (lf 16980091037) (lf 16980091037)) (node (lf 1892455) (lf 122610311200856) (lf 1892455) (lf 1892455)) (lf 1153058960071049438))) (node (node (node (lf 11208302727) (lf 3522863) (lf 11208302727) (lf 11208302727)) (node (lf 1319065) (lf 1008919577168183374) (lf 1319065) (lf 1319065)) (node (lf 1613965) (lf 927840484519903284) (lf 1613965) (lf 1613965)) (node (lf 16040911055) (lf 107762072190996) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892722831) (lf 3318163) (lf 13892722831) (lf 13892722831)) (node (lf 92487031301390908245950482) (lf 8265069165716397735952) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553951430) (lf 1826879) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147479) (lf 111063828348996) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147957909) (lf 810737552788455440) (lf 12147957909) (lf 12147957909)) (node (lf 12416639129) (lf 131951865233436) (lf 12416639129) (lf 12416639129)) (node (lf 1843423) (lf 14967079004) (lf 1843423) (lf 1843423)) (node (lf 68727329366077) (lf 990895278289256508) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8043618171440365453450) (lf 16913031292) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1614019) (lf 138550545711156) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 666607517547266056) (lf 16577781927) (lf 16577781927)) (lf 2105585))) (node (node (node (lf 9740205138888510980100) (lf 3473723) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127005875364007) (lf 1080983770423492698) (lf 127005875364007) (lf 127005875364007)) (node (lf 1974479) (lf 9298167918430513791028) (lf 1974479) (lf 1974479)) (node (lf 16175177961) (lf 93469628776486) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956873) (lf 3260777) (lf 9731956873) (lf 9731956873)) (node (lf 33538930286613) (lf 102264782405656) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691792317210438467608) (lf 1062924286098661384) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 66528440295513) (lf 15838576728) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14429659287) (lf 878301993096364056) (lf 14429659287) (lf 14429659287)) (node (lf 103916399648923) (lf 927827290380369948) (lf 103916399648923) (lf 103916399648923)) (node (lf 942183) (lf 122606955724842) (lf 942183) (lf 942183)) (node (lf 141304224653501) (lf 8707908145663846449220) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121508719730843) (lf 1116999921649516590) (lf 121508719730843) (lf 121508719730843)) (node (lf 98530627489893313900199942) (lf 16643981384) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131957033582820) (lf 8707664918298619166728) (lf 131957033582820) (lf 131957033582820)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p30748 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b4065835b000e117c00443738aca198c23d430b85523a6a004c5a5007200dc01980090006352c72f845508c60c2c77286090872229445387e50fd223ec481891b108e225c3b187fd1d0e3b7413783e100d61784209837303ea0804060884a800f117c003470b8f221eb43c9461180d200c2003c0391dce1a2430880071d0e175c2ff40078c2200e422a830b0e16229c3f488471dce1a24003800104f216fc2ff47f584e60c547d046118072115418586091dce1a2401b8e5f0b4616cc3088e8705a20aec74887f51d9608245aa461180723b9c2d985a30b1a162c2c3845506161c2c45387e9108e182401b8e5f1a9600cc003800104ea219413b8edd0652219c14680a1054618440e88201048a3ea409080691f5a062a433c039006e397c74887f51d9608245b78b7f0cc60b22385c00900061c2a425cfad04891fe63fc884a90cb002400380010b9e09e420088639092215646f889c909f25144864833926222923f6c7e511291d8e00380010b8e09e2307c93111f501de03b845f06b51726498884c80ef0d6c01c8077045b11947744077807208b4743835b00ee078403c80d301da032c01980090006169422a846306163b943048439114a229c3f287e911f6240c48d88970ffa3b741f0806b0bc2104c1b9c5c91dd60dcc01c80371cbe352c0198ecb01920c74013809f02ce05fc1e682448b9316943ae85c90e063b8a1b9c7630c6e0aa4307435b807200d4718837301a600d401c8e310012000c2278e350c1210e445487ed117e0d6a400c17f04891ffe3fc88788feb0024003800305520a4442688530fca1fd448188ad0c6e10e43af8f748fe31fc446047fd801200042e284008ff717c43acc7e911f917262f8857f0d6d01de11680d100ee034c07680cb0a1e078401c8035006e00cc004800700061d64064860f0c26007c0138029013e172421c88a5115a1f943fa887710a60a541d18fb708be3a1c6a58e5f1dce3b2c2eb828b06520f341ac824505e205f40b347558fe2219a39dc7e9112d08b60f080d301da08b4308435b807200d401b8009000a388c71884af096a12e42278e371c76390471a868f06b51c2e30484388c2300e4019850f0c1f0324050845f1d21143e01c8035006e002400280031c4638c425784b50972113c22e8e371c76390471a8e3f0d1e14143048439092e22a449188be845b08b40f080d101a603b428785c9807200cc004800700061d64309829108722144429450f807200d401b80090006388c71884b50972113c22e8e3b1c8238d471f85ab0eba184c21c8637114a24c4481435b8a0a125a16cc933108d0abe2d985b51dd508be34485fe845b034403c822f045a089410f8035006e001c00082d906b6171c13c8845108e1f943f488d911f6213c45e88f1055e15e42c0860b0c1e184430985ef0be21f24337890d121e244c40087fb0ffe234c4a1883111ce1eac0f581ed0dbe1bfc1d787fd0ae2143c29742af81a208b4112821f006a00dc004800700060a541d181eb105e20d440087ff10f621541bc82af0e7616942c1435b83c2034406980ed007200cc0048007000600041ad8279108e1fa445385c90192028c18586130871172601c80350012000c71885c90c16113c21c8e3486b7078406880d301da00e401a80330012001c001857d06b60e8c154829510a61fd445688330b9338c41b9c45d1c7d0d6e2e685c90afe15f42bb82d903c2034406980ed045a089410f8039006a00dc0198009000e000c0f5882f106220d440087fb0ffe21ec4a1890f10aa0abc1ad870b06e6034c01c8035006e00240018e231c6212e47208707089e1d5471a8921087221463fa88ac8e17034406980ed045a089401c80350066002400380031c720dce06480a3061610e445288ad0fca1fd44818853052a0de43ca87390ce218ca1adc039006a3eda16cc2d910ca034403b8039006a001c000835b04f2211442387e50fd221dc43183711f6a3eda1adc0d100ee08bc1168225043e00e401a80370b921734428837106e607ac417880112861eac7db870b06b53ede7db845f1d720f2c7654fb79c5e0f2c716486390c6213c003800500060b842c082949f6b0cac1ac4865807200d44328e389f67397c75c83171d95219622f8ee286b7001c000832b06b6219413b4edf92622112432c845126221da428c57f0afa001c002800305c20a54432892310a10b66112821f006a00dc1d481eb106a1ffc42a82af0c160b6400080d1000e09dc42387e9114e00d40f080d301da00e40198009000610e43ac8e31089e38d23aac7550d6d21b62e385f0906710e43ac47fd8012001424a47598192028c185c45f1dbd0b6601a83a9006e089410f81eb106a1ffc42a82af0c1620cc3fe886d10621fec487882f1002250c068800700060004196832b05b20b5418582950b56213442787e50fd2240c48d884704f2171c2e487550c6619c43e486b68eab08bc11687590eaa1eaa7d8c0f71f5f239c40ac91510293eb60c1818700613eae0c2818100613ea60bd817900613e9e06880f49f4b01ac1454fa3861a04941754fa1824a1a841754f9f846a08ec10a4f9d846e08f410a4e198832109c2118e189f373e6c7ce8f9f1db53e6e7cd830105e63ad27cfc2f71d493e7675b8f9b9d920bec75143eb87ae0faa7cccf991f3600d47114f9b9bb63e6601b803b1b9d) (ReplayFast.packedGroup 6 0x2214406480b910a202a3f9c8df0fe5230e46f88c29227245448948b5922a22d2451c9151145216e48a885a918f24ac46348a192562282485c939126d235649c88d490fb24e443e486b927221aa477c94511dd1fde4a287f691a7251446948c5928a2312458c945116121ee4a2887a90df251443746e592161b9248fc90b123d237648588dc91a3242c46841cb9246072a46dc92311b522a649188a8919f24cc4674841926221023f1c9310fc522ee49888ba8f57252c3d54925929e1eaa47bc9470f5523d64a687aa91e725243d548ef92861eaa372c9250dc9160e47a8582908723cc2c1484191de160a41fc8f70b0508c64208230907720fc118482d908608c23fbc83b0461072e41681ca80271fdc00947f38fe6004a3f7c7ef00251fae3f580128fcf1f9c00947e38fc6004a82cc47108990dd61e2837486f30f141bc437b878a0dea285c5590a1513562ad84d489a7156c26944d78ab6135a237c55d08dd10de1ed843688770f6c21d443587b610d224bc3dd092d15b62ab856c8ad3155c2b4456b8aae15aa822c27120894076137901c9ff3158c7fc48f986ca23e27f2c2531fad03960728fe49f9f1aac7e7484b87ae212a7bac25b1ee9211e13988469f6f0f147db4b7f87b22dfa23dc56508f50a76138829c854309c4150429f84e20a7a28dc5610a3511361f1844c9f4709cc7d1428b84de0a2a143c26f050d0a8e13882a285cf09cc17342eb84e60baa252c3e509490a16137828488270f8420944e78ac6139a272c56309c9138e2b184e285df09cc17742e984e60ba2176c27305d90a9613882a4882b0f8420a441187c21042206c3e10819103e1f0840e89bf158c26f44e18ac613822bac55f0ae9148e2b085228a3f158428f451d8ac21472290c5610a4140fe1f0903ea0730d8c81c500984e24022422c563108908661398218a0af067c82ac8e5104f24ac413505382b206d241ec83d0461414608c9026a09f164436d4873925621ca826c0630489412e0e8820ea0931aec1f788911241411e08b9026a08b0af405282a0a087208449050418c7218fc2d042c78f7e0b1c122503f80d6178420a503d81ca038401843ef87ae0fba81dc593004a0a2281cc6ed206f05f41a45035838207ba819c1db01b60912818c5b10c0140be12688ed03de20e644388389c1f1d141c945718aae15c26efce0d1baa078c6ef4de18caa194c2d04dd782fa0d126e8c8e5125324ac4944dcd9ba2375c0f381e91b99375e6f081e31bad37762eb85fc9ba337746e881e51c1d40b602f902b8086021a814c7af0f6a1e22813c3d7007e051c7f583eea04b0f941ef84c0a047011c0485021846608ec0d9501f8042021a80ec05f0515406e2ef85db0f7d0b7e13682dea03309540d950178e8a0e5280ac60b04d60aa44824fa18fa23e82809c7d507a924062e280530be20204404c90111be2022808c25d0375403e13785d7050d23e612f83bd07a917362e68695065a160c13d87f911f140363a28396a017074410a50098c4602b415150078f861acc3b450058b5217c27c1c6610cba16827bcc4c90a013dc67c18f7908423dc2149c2ab05253e0e213841b1f05400e27d8c9ea00313cc27684f119593ffe239844c9ffb1ed43d687309ff71f143b44ff982fe138a7fbc03d07e13fd6119823b03690fc62d683f0852716b430583d704d6025401e82929123237c4484ff3846608ec0dd482191be20827f8c6870cf61efa7f7c5b70f061b6a7f6c3d703ca212c7438feb9126208e44288229fd3163c2c887509f4b17847d24fe78b62175c39f4fe58f6e0a041644fe38fc209941ea4fe18faa1e3a7efc527160d3f7632783c901a20ada7edc9371272243a7ecc64f0c5e19ba7ebc5570f9a15ba31bc5ab0ebe18da7eac3e10aca158c20a4fd38e3e1c9c3df4fd1832a051a430c93110c106f677485ab1dd506e60dc823503793f3e09884a486630f1c1984fcd900a222a1f6c03907d93f2e2b18fad006207341224857928a215a7e4c5570ade07b47e3c8e3106324e44184fc584be3f0e0bf81ba9f8319c4427c84f11611cfe3a0873f0b410a2613782889f4b09bc7d24fbf844a03ca7dec7430a7e1e3a474c8eb11d13eee023807900613ee60be825f06be06ea7dbc73d03920de27dac74d1f43194c3df4f758abe15142ba4ee58ac21d3c3df42198d5604c41754217842e08cc10c49058b06241431b4e8785fa045c0a44b7f8b9e0164201480592662012399c10701151cbe39987af0e5d2dbe3ae863687d30f5c1f44905920624c447748fd8eba1af2478c3d707e118d630582ab0c69230612a81b6917b03240fa8201048922b61f68637114b223444ec9231209225e33382d0909b081c08180c88fcb097c0db4293852621343f2888907e1225637b8189069121e6087808a90cf027c4334877914a24c44444867803e005c04e8107011221960d581a50489212e2d7803f07e1211e354874f05d9211637b818909c5207e1ee868f0232125a3fec90b103d1fa611888d5127220f23c9c71b0e421efa3c8c7170c1f20a4475892c81230284064408f81220054047450f86b606b40b3435b80f209140d38166845b1d341c9412381420aec150412182ce009c03c8109019101e609181210489001e06980070a1e117c2878039045901de4308931123500263078844800f01dc068807901a6)) (q (ReplayFast.packedGroup 6 0x2d02625d001200633225a1cb4322f12db60f381e91c492da65b48c4b0a522db25b4c5270a5a2da28c2c5e91845460e8c1918509d6329c2938cb2a30b2e042968ca2a30713d42748cc30a4e33325a1c4f7168546062748b04a2ff18bc3b644e78312139a86ac25121a92bd62938af4a2fb1cdc856517b84a206828bcd177194213e4598517789d613b459c4b4389ea13a45a151758dbe1c4a095c12f025609128b9c49909bd45c610a900b039e0a8a8b7c7cb04a213e486a516d86ca06ca8b5c1d1048945a60e984450a41443603d910ca0a709544a790529e370a3c78d513382ee44ca78dc2d51e35448689083eea2cf1864150516590f60dea8b1c1d1202d441e11e9045072d181647791068c07180c2c286049f7f092c40b88371f7d4586069824b22bf43b43f7cfaf01e50b7e3e6825305bd0b760a8815d00610b6e16e82db0fde1fc424b483b907603ca8aec2530aae03d440788150fee239c0c78570a2b7010406451598932138a836d06d03d5455e2db86daa2ab014413d515380f606828a8c6210545453e12690eca29b1cdc3b5514ba25207ba8a4c46d228f22d44735145839a054c108514385aa3eda8a0c2d506f144fe09282e6a27b0624272513b82fe139289cc56d226f416c3b4404d87ea0132856c7c7215944d682d856ea26344c424c87b50a3d449e1f283e30a393f761478fdd224e0dea4a7c54f047605ec0bc909f21a6253a899c6e3066144c624c851d09c6111c7d6512f91c215ba896c44703b61482870c02102cd3f663e2824b0c5e02dc7ec48b3a1c222ca7f3c1770dc63f9a895c83903e144a641b8880a24f21f442c509b8c5e426a892c0470191214e24c88448fe71fcc429512386a2435a890c5f1223f1d64445511d808640cc018511ba066021a88cd05b0ad9445e2ee8412a22b1d0c850511382fa06da4a0c2a1053a188c4a05111918e23927e5c7410545235646a88e28eab034c07942df8c9a034c7ec416d918a23842b8408584ae021401881cd029a083a061c0c31f9505ae0b6816b05be1d543f750eb838243aa887c1cd039e00c2875c3a721d544360b781a0a217074c10a5109848a0cfc164483b902a20ea883c90d0cdd441612a81591fea083a881c1cd02a6084a0d1c57120aa068a880c4b908d124264068908a1ff1bbc3df50fd8ca211b287dc6a50f7d43e632882b6a1ef09648055059a0b211a287ac4990a3e1ed427150f381a2193c7ec50f181a203ca877c7b51fc143b629687c70add43ae39c837aa1d3186414f48018ac62002451c8a311cd439e0ab814d00614396147837aa1c723cc870c8c709ad437e03d80f4a1bb05640dc50db83a64282841d0830cdd43663138468a1af094c03d84f721ab15c482a81a0a1a7031c0b08210a0bb1f3482e8fe4a19702dc86550d18e8642a2867c07b09ee03dc866cfaf0ae1432e068828f01e63f74864c857101d431e06c846ea18b18bc7ec50c38a5a4252860c74f0a45425612680b71fca42544738225102a03ca85fc4e907f242f6371817709ad42463269090a177006417542e58e92075417283989283077429048399072250285cc1c90e7a0dea85bc237048206d285ac17d069542ce02f8288a16310fc28e50af88be12f2856d05d0add42ae0e98520a153126428d50a78c9a11b2852c5e10825428e39b850ca14310fc2905095849a425284fc25502b2084284cd09908d9426e3e2909b1fc9420639c89310c9e0a3c486885710f6420415b509d887e19ce0ee874f0a4119b633987990cd9426e47188e71216244c3b587a10cdd42662178468a12f191436a8788a12b3f94849cfc703e14246069846ca11f205407a508d8f9a19348418670a11716cc3005089838207c2843c7430a41421632683f908dd420e83d8570a10308941bd507fa066022a83ec56f20f723a448b50799162203a83bc5410ae941d6087808ea0e709842ba50718ca20ae2837cfd10ce141b607b8835902a20d2835c7f1111d41a639b850aa0cf034c3fb50659fb61daa831c8c709a9418612081baa0bf15b482ec76b20b7242c47150499f5e03d2819c05b00ba09127ffc7f3107d3fb62d885fc9f7f3efc0f84fb19f623f927f3c23111e93f66079866f1fa3206448c4fc9808203247d0c01f010d3a1e2d7904896df0954829494f818200c24a6c0d301e9252e3e389498a5a15b24a3c88311d92516146837a928704c435582ec8243011c09048bd808e22f249cc3e31ffd22b61eb88ac8b9b09a42e649018842240249bc24d1f9124ce01b8fd092631f147ec48fd8b5623f2495c5ab16dd248e2b09032922b1d047d048eb84de3f9a1f8c3d707e10fb61eb83ec91bf00fc7f6484d8082213246bc03f1d0d1cce0208732824709c409142b787920ada14ac26b05290a461358290887b0f6c21e456f8aae15ba1fec3d907f9100e1ec840286670f1c199427b84d209ea13cc26904f109de134827685730f2415c42b387920aca21cc3db08710dde1e28376856b0f2415a42e184da0b82443c03f07d512561ee849487ff0f641ff440187b21002202c3d9080912461ee849089270f7424945098ab21422286c5590a1911b62ae846c905b221c4164883910e220a42fc88710bd20ae443882a9033221c40c423191d608c241bc8eb106d22de47588b6910b23ac46b481791d6205a414c8eb1051004e4428012901b) (ReplayFast.packedGroup 6 0x16062af85630ac2334466184e90b8105d62aa856119c637146db8505150221440ba40119abe07a406b8757095e358c3ad85a70e0636dc3478d6319ee16042e3801099ef1714008c01110a3182422e8dc28eb7157c2b185611b8a36f4282875b248e33023adc5630ac213ac27a8c9c8eaf358c6da875b0eae1c0c6d6475b8f661ef439447579ac636b42e08429083a33dc9248d9e8b83157c2b18561194e32b465091770a5205645c4443181a6094c86680f4802314141ed91e3115621443f8883f0022125a0bac5050d1e169c1ed91e31156214448f87f1107e1adc24884970b82170c2e287570eb605d487140d79a961ef40f487b30e52357c6b1843101ae34063818d5a972303b48eb40d7807a16a4478888b0eb235ec06b45818ac615946b9903f1b4510c66b184310b8e17145c844319ac63714211803d0b5223c444488331b6a160444587591126202c3f683d70f7a1ecc39485630ac2035c3868d8d097635e42c88d7d07ca3f3c6c4826d108210c46ba8c4b1afe474c6804d7f808606bc046c05f011910c62af856116fe10042758431194935f62b18565081a369a6bdc5c70b8a35de2b18565197334ec81f8d4e9723158c2b28d75207e369a06bc03d0b520f5c2b185611aee36d46e2842311e22224419858109760f947e78d8904da2104653855f0ac615942188cbd197214a42768b9102b2035a6bcc5630ac248822c0c5630ac2160434691e3244236f26bbc03d0b5223c4447891f097616a42b18561024e129434685970b121adc3a9875d0b52359c6ad8423243d15f630c864683d307a469145338a0a47c20f4cd5f1ac612e425881e90afa354c6a586130b5200f44788889106614ca18ac6a1024a0c54176457d8f7208fc6bc8d7b1afa35fc6c085a9007a141421188f11112222c41988bb0eb2478c8f892510afa35dc6c186a1024a0c5417683971fde1bec80252518c1214ce8f18d5683d312c425c80b11ac608e411f85611a96357c6ab8d530b5200f44788505012e2224449888f1176203446e91f11a821a84092831505da0df410a8d4703d202ec29983ab16e5407e00c901ea49f0c7418d83d49727041c043440180b2173c2004b8d8a0a2e345c983f9170549363f588a923f5492e6e887169fab01847ea52498ac6159490c524789de3292495c2ab125549162cb84a4a3eb47d44495243896e1e2a920c5610aca02b4311844ca47f1a841764b3f803e032206bc55f0aca2cfa06ac0d501ae1f8a91ec91f0d6d2cfe59e84eb167d48ee1e58212a367157c2b091b2a473158c2b0921c968f158c2b08565081a103c2c7801f08992bc65789239168a14b45a352398a5214ac5a55237848608e425a81b6a1f3036487c52358c86122a919c529181148c62af8563181548be12692270add48b67f58142a457233c445522982321a3c7ff5227a0f619c2849c73d2126450a912c4ef09ea302a625c6fb0abe158c27c8c4aa447043c0435221824e129290fc5eb0cce191a90ec3e51f9d486e087902ca4330184207476d8f8e1db22a5c7d30a96096a90bc74f03ba0e5a852c06b21492bd66e8871295e70edc80b4af195e22bd457952158fae1cc2909c3e92423447c2f745f1884616a42f8520f85760a228f1c09723c548362c08496a417175420852098b2e0a8a903c7430a35481615d9166a4071c0c2f55201854247fe2c78288a3fb0df417651fb812e182421c51f98e8a1e2a3f3c5c722a90b6616c87e6a3ef0cd417551f59046051a273c6f709cd47ce0308732a3e3047c34c8496992b06540404c93992632542948b7c920f247c48351eda3da05228f7c505092d47b63fe888f11e147ae3fc8892a3d33b7c13c51e78ab612528f2c7050d7524ae305892aa3c7141421d51e18842474a2f8c70d0be1477e2e285eea3bb20cc21c51db8232051a8ecc5970549475e01c83ef1f9a01fa8eac0391126222c405875901020d54802460f8c1e067a8e9c053010147462cb86daa38b184c21c5043822e0bf48e29043126547162d382fd2389473e3f8889aa39b157406c8230a38b1a448e251cb833602028e4c0610825471e04d86130875471638186baa38704c435582eea383217c49251bf8d420ba28dec42507dd46ee050829ca37310842e28053080546de34c811f092946d60cb8146a3672ca4593cb270a4e2caa8d8c6910d7546be7d79186a35b0da40af81b6a357017c142517989e645e28d4c3c50e7223ba8d3cb7118d20e9c62c50fb8d5243ea3b5c7390ed5469636386d51f05468e36f84ef0e1d43f606c90fca2931fc42c1513782fe06d289ac22501e91d9689a8764a1db149c39b87c7049a43b41d691369193094c06991490ae122d6062825704291e6606988c9118a22d4470846f0f32461a8d0c051007202047e683ea8c2309140958610a33f05c43e5919d84a2067c41388e50ae1466e0ee874f0a3d46663e786cb0e5944e63e39138a32f1f64396519584a201ec0d140dd81b6037401845458a8a464e3ec825aa32307048c7c73906f1463637a834ca3171f1c293856e84b7096c2ba51898fb241da3aac2530ea9461e1298570a2f305c436f84d4a12721f447b500385a61abc1924fbb961e18bc5854f97a0b61db27a0c64d0cdd3cfe05082711f75389612681c30a52424c2b64b4996923cfc3838f9696931c0c3868f409683312c5a48b3509de))) (q (q (ReplayFast.packedGroup 6 0xfe426b526f833e088c0f5526d824a0baa935c07902cd3e563828f94a4d304ac252526789ea492e9258570a4cb2edc57b84ed1765498e3708716a4c30184905525f89ee2bda7e6cfcd07d949766e88570a17742ec1ca525b9252244292cc8e70cd3244c3344f3386e23cca908c06108210b86348811705c147ae90883ee99f334048f58cf8a4af007c15050cf81520a820d1c251034524e612790ce8c37186c49c51e58b4e4792540c5ab1501495601f88f0a2fb149c8be519589ee46528bfc7c522fd4436127910c929f08d44a75081874a4202929c5ad07d12636126898c99c314a46705251820a456a0b6c4eb02d936862db8da08be3171c2f85247807a23c28e6c3c9239945b612f916ca1a7153c86950978a9a425a861c3af21850a461558290a3230e9c8c851698a7a45a288ac53b2229436e29e90da9fef0f5c7fb48f98faa23e2680c5a91a010a4604a860b052148ce2d791bca27b1bdc89e52318ba2174c3df520f8bae483a7c4c5391f11487e3708330a41b15bc8a3846e9f1312649064f859f0a3e2c2828f88a41b074c28f51f180d2103a8f7c23b046a08428eac5d9082146d60328244a2f3399c17c8eaca09b406c145817b209945de87d82ec931b14a42b6498b931626342d04add89d62b726e1c8db117d33262ab855b19910c2616a83089b7f196c2d04db78c5e1f143374dad81a6193423747e184ca1f842ba4da781420a8a6c0c7b10f6e1e2268cc7cf0e5133f612c83d499c71b4c3974ce183862cc2650c24d03dd2e36129918a966309340f84add8f9645d254fc55f0ac232945c1852d195105b63e5825102da45e24c1c2fd1a8101566bb8239047e179402a84ad13062a7c68c8db7002204d425982110bca00446df81e50ac615842b2844f171a36b254fc0550966357c6bb841d1306015454f84c90a4a158c11c823f15ba2e0425c821095bb13242af85630ac232742948c9e953f01542568d569307117c02a43fb823247ba02acd5b0bca01540088d0907f6179402a8d23096235dc6be8d4b0b5235ec22a83d91a82355c6b38d5304da132434c811f0c12370a3f4c8bb09290fee2f280550022342402a8d231a761fd419a8d451aee179402a8d23096234ec3fa833508aa356c3de87b30e62355c6a98d810a0a035625b8d5e80ab01546ad4057861e0baa02ac3fb01aa01bc6a58d77125616a401f83ef111e2344449882311121fb408780550992015c6ab81e109521424013915b225d015e0a181130a12355a02ac1351aee35ec2b185610806140427f800d00ae015438486ff0e1a050c12692330486158c11c856f11ca239c4398815066603d454f8add0fc70d7c0db45098ac61584268c69f09490fee69d80d50ac615840c683fb0d3e129400c808c87f7356c6bb83fb0992355a1fdcd77246204d449584bd0ac613e465086d318c2153c09e8b8081ab03546ad819519d5035609a8239048606d46bb85e51a9624ac2d4803f07de224c4058823111234ec3d9855f0ac61ef42b0856516622ccc5978b35130646d46d380d50226046408b8db71b0a45dc35087310da647da06ac3fb07b215540a180d50fc609340e184330a12338c67e8db700fa1344059883a8a13155426784c919c21fa42844da7826a08e412181b50abe2cd42b08b330ac62cc401f83ef1126208c35784a90d3e12946df81131b4d46d609a85630ac2149429484bd02861a7c08984a4a2931a8436d512f9a1207946af511f8b6e438e30c8da0a19b16dc7f787830b2e191a5c9c041172540b66af81e71a8d2e4e02f8b92a00b028415d829c9f9f141490691e29f631fdc8974dc5804e00640644b958a562e526e1d149092936d615d83969b4f409c0a191770d9643b459d4da38216408a6d0c7830c8d367e08c91b49b1b201440e4d898d0a0b426c1c0a1054136062b185610e1a330e2648cc29afb00442328d089a4b06bc082902c974734c490e8d249257107420c8d96920f094c7d848ad85d60e62452c10b01211d6e3ad8ba2802300442298d231ace00449208d631a7a11446af88a51a9612bc6ab8d5b115a12e46b548ad8b4a1c0c347892b120e2a02452cd5b114a35ac01e860b055602542d28423115a0fbc149888911260dbc45d880d062a02ec6a0852b23e235ce2588d5699ab447c8024a818eba1ada452c3d7125622947fb4851804e059a3adccd50a5233623abc12502cd07a688f83ee8023004469184ab1ac61d5c5408d670b4a21446a986091ae612d46b58d4b03d2356c21188ad0ebe1d6c6a34d75899232826b9c0111a6b12dc6914d33a492353a680c42707d933e62e3805104f133de25a8d4a9973010c9114a818eae2a046b34ca7884e4752540cd23002212d415682ab1ac616940088d2310a2358c6a38d3d0eb708342558d571a9612dc2a688f11ad60f2c4478d010d1e351448f875b0d75214625a803d1a951d6e17882f707860df46a0475788c200422e0c619054507a62b185651a9635ac6ab8d531a7a0f5c2d4803d0d1e23c41358613111221042e385c5197105d605b8c42802302c411c823f03d2004469a82111a72358c3d9855f0f7a34cc394870302ea1604214841d19ce49246964581971214a465641758abe158c2b08cd101af330c2748ca6802307a46af80d70eae00442578d630f661ef43948175095e160428285c10852107467c92491b41) (ReplayFast.packedGroup 6 0x4d7e71382a71cfd4d769ae935ea6e74dcc77f5379976e2bdc27c8bba8bb7176c143507d8f9a41f4337537782be06e29bac2ab055a3a3a98ed31d1b9d4dce74c82ab1c714c761558de4a0af094482b4e0b9c164c729b8c24d04a22baa8e2c09b23894dbe74882a71c614db613183bd20253ffe1538de480b301647ff536b8b5a16a478453698bb60a229b3c5db05860a229b2c0391d0d21de43b8438a6c717449b0c5b10bfd497e92f8bb6a60b2ffc5fd84eb17ed48969129304a6bf2ffc5fd84f916014d769ae84f509ee2c329aecb0909f6306a9adc5a51df94d6673381931d814d5e7d481baa6ab00fc74353538b5e475a9a8c5ad03794d3e3e692268c1f0d5430750838f9a0944841487f90fe216c87c534d851e43e29a5d2ad0bd2489a9a4c5e90ce1232e3dd85d925be4c62441c88311954d1e0e1852919414d16955907ba0f619b215ac28f05694d0e3e69082a6831b3439652eb9c1e4bac80b533f86221312875c737038614ac2854947a29e251c87552e18e324b8208ac7cb02292b763e584eb24ba2b7299ec2eb0b3a3ea299dc23b048202bc7d44379a43e088c1bc533983a6427a886c4fb221901c61ab84f30dbe05c403853379286139a13dc05904f54cd60b18216a667058c97149498f8613e44a45331875a20e2997c26120ed4cb623187e0a4971f2c36f84eb24954c0617193010729101602c8404a6570104044520d8f8e4832994c25310514c9e204806ca4df092409e926ea64b049c25d532392860c5425e511987422dea451c52d223110ae451842aa6431a84175531f893a138a708cc6918ca149c6314e0b9c22108c2148e0a9c233d242128e10a63b3d847a384271c194c6e89e8b40a633176420653138b0a4c4a98bc7b70f621b1c3c54b439dde37c42108efc96832d0c5a04797a5ba1e5a98ad317262a4c642758a48a62f4c5c547531989ea4c525cbc4e9172d4c5e53a84e914a94c5653784ef149d4c4e2c38664a62316b48eb530f813e0274122404980920322986c015002e03aa985c06508214c2630e82a0a60f0b548995305983613a4607530381520912977cfa925de00c2831c52311ca12348315129a2520dd2980c23b06914bfe1f283df09754bf62138dd4a5f714d428d48398e6e14ac0e18838a5a71acc3e592d2a5f30f948cd8a86a5ef187414f49e9849a0704956894706e9279e4f489e70b4149f62ec927ca28f0fe48a38570a5eb17442ff5147a28e431a979c6550cae1eec38c817f25ba13946f092f180461042977c14f0365401e2c885970cc920e60f78839200d183e0b786e10c1d4bb60e091cca19f0e4c8678394a5d7076415052e98936138a8d4c6df23514b9e0238166a5cb185432352e38a9e085a969d2d30ad9452e8c883a70382452a6dfc65f1b7d415682a819ca5c34b742d052df89c6137c0c38410a5bb0f941f084de93eb27cc4fa85a0a5b705f41b19010989b0c147804c47a5b631342748c46a5b713d42778c44a5b33bc420d8ee6a5af17a45dc47979f5a139238cc49b1ff11c5638c87970e294b561d88baca4cf03ac12252638a76148210ec6e124c60b549338927043a21bc90f52738dc21f2c93952d391ca238c494890b0e261e7c80352d1814a0a82459c0d902ee22ca967c73703861da441c81eea59b21f441e43778e720dda88cd1190ed54ade35992b691670fe437188b2a15714fc855460f8c1e1c4a965c37d053d424e2ac9092a5931f2c2b852c7804e00840755057a0ae15aa962c18906994b0e09e83ad229e14b447288e3104e20c40ce822319411db612487c30a5a13e488c876ca5831f2c3598f96a57f0ea495f4f978a5a453c1d68f96a57f1acc82d5093878e424a817d02f0add4af61b0872aa57709441278ab6a5731f2c60f52b78ece1e7c38948b3916611ba92cc25124b14ad63598f6ea55f13ec0b892aea56708ec1a652b182de487a844c24d07464222957c3f90dbe135a956c7cd0ae14aae3e685689ee3150c2ba40999ee20262954c42708423b72953c6e106aa1c5a92cc7cd24b215c2952c6d907e616f2951c4f1188d21563e68854880b173c20252a183120d2a94fc9290e1d4a7627b9186a5370ee43c75283a5064a0284cc8e9116e15a42b88525043e4262946c12d25194a662a7909ea257070c895914ca52f4a3c290529586fa0c8a949c4a9108945fe2a087e0a0b714b48a7905b22fd07ce296914f1f8e07ca948c067051547f618991fca4ff3c246fb84271dd143561b5808e9c33027c86a4e1792860d3257acb01027a2d52414c7cb24cd1fae29d87888f23306427b8b0a8bdf01ac144446d80ce49fa118c6e10f2244320e5c05123ad04fe00485ee822b1acc57a85708133386c70c8e1680e31acc3e180d30aba093c389892d124e20a445b8231235223bc0cf81a108da045404c8737027a04fc03881cb0fd54a3e0ee81d307854a361bf82eca24705bc891528b8a6a126425d52898f96094427c8570967f005459f5287963613ac58b528586ae2ea2941c4f909e63112740c2fd1d014a0658f8c4d09da311a86ac1fb0191215627b90d49093212442a8b7ea4ff0cec145527ba4f649fc6f684171bdd49fe20f84251db949f623b806b08213e8600b8fa0a4f737c4771841b1ddd49de5d89277175d228e4518570a4f30e0c151527787f22eca93ac355175549ce1269266a4e3)) (q (ReplayFast.packedGroup 6 0x185c3df517b89f205bc1aa917aa9134c3c93351d18b0e4742a43c13110894c7e375931ea90b1eec3d88730a6d74dac77485a51dcd1b0636086c90b41520e77e87051e013e567ca8f90a9031f6ca24547f983e0d5c5ed51f98faa47e2a3ec621072951ee10492e6a8f339ac17c8eb0a8ef16a42e391eaa8eb3b143818ec8a8e73c04769831d1ccd51c671e81e51cd551be7f58144a8db05fca35c6eb09c551a60e188d4a8cf0934294856ea8cb175ca3152c984a64b22335cfdb0cd5518e0be9290a8c32ebc556807b15ed4b1637b92c499ab109c66a8d008367097c0d9421d8bd20872a2fc74d073151762a187d30ae9472e02891caa8b717e49df53eb815a188c150489ba7d6226aa2cc6890c05515e00f801710f151562388410a8a720840a253b98dda4ee20f8c1c1074e07c2a0bc7db282d4cde99b889491ab09342948fd711aa142a1bac1c111c2238c43d883121120aac1ba54518b22162430050ff8ac643fa250d0fb05dd075e0eb84a10a39513e1608288a89b137420a53dd86fe0bba8ffc2570425087e02193dc81ef0aec8ff812281e303c410f80f6843b13d43e6821ca8970f1c0b7882c8a1b15bc46a850ca8371d147f05257a72e3fb2855c287050a163c92b507b8756426a7ded07b1fc90c1e1d083068a7f1f6ca0d445983a642ac29f8fbd08b20852981c29d014a4c0aa24c361288f1bb4398544589ee15c2913c7cd244e4eca865c24b2195510e1568e2ca883163c2c385fca73f09c49cf543fa27a17bc8b4543d8dda0d229bac5b50baa180216cd3751dd109e616c8278a87711c493054398076078c05d48b38ca222ca02cc26900b150d62af8565020e50d2a1bcd79097546e626491b8a86b1a2424554338b2217faa18c5b10d02191a24bc68f092d50be01f8e5890d3145c28984bc86f32c2c5af813d17b50c1e1a982d50e721acc1bc8869060d50b640d814286f321bc43d8378a85714b41269138a8531d9c3d0866aa02f0ed480b54278dd6137aa12c6cf0d861682330c6610f7d508e18e8319036d50861898894a83f1754206541183b65042a0ec4990a3905d60ba8adea8370d8467e541983ba1d3c1ca541786d6097c1ea54158baa4722a09c34f07a950460eb803089470da40dc44458e8e128c2d084450a35128e25186ef25bd4bee22292faa81f195c97a423186aa08c2a06c23d0a4543060ee90c08e8f1d1c3a585a0a81716bc92353f78b5e4fdaa04c5d30dde16829ffc55d0ab24ffaa03c1e51156501646e8530887b19dc3df409b8aba156404d86130879500e2ad8557192231141d28ccaa3cb0c0c8f253dfa7da4f7c9f954018fae4eda47fc8d111fd4ff69fe83eea7ff22643f688a9111210dc00183eea7fb48ac27e53e98aba15649f453fb895634529fcc2b105a14fde1f7906b27eb1a3c2ac855b0921370e2ac855b0d1e4fcc6e18490a7e715642ab93f28207027c987886502064caa9f8c5590ab61a3c9f883f0a7e71d7429753f1a0d612429f7c8d111354fb62ae85590c1210d29f5c8d109fd4fa604b8436a7cf07949f18dc30a614f960f28530a7c715642ad811909254f8621b93df906623629eec1270061455602983fe8107020c808443b8c1210ea653c5c700a222246538edf22a94446956911109ad4f6e37687be846313ec11852a789f64a9a9ebc06b27ad4f562fc85f70b414b66375872a9ca3393472884191ca54aa69ea92a925b14f66557807b15f54f5e2f08410a7ab37d46f684191bdd4f4e37984e4a2a30e148a853d197fe30043598bd0a79f163c2c38600a79b43ec17453cb8d4e1a8c3df53c98bae0a2a9e3c69d0d361efa9e2c24b075e02dc0f853c382a6058481e507181b241c29e0c7a50e2d4efe37486e70b414ef63ed836727694eee1b48602a7730d8c85a53b78dd61ca216bc2d706614ed61dd8cfca2a7093c8a953b38f9a461a9d8c7cf0f114ebe3e4918711ca239c49489130e1e1e943384d198d8234629d6c4db00d2104a9d5c6eb09c94ea62069319274f17743df53a5a46217ea9d1c7d90ae9055e0ab814d207a09140e790e6a74317a45ed539f84de0b229ced0090591134626284d109794d26032840ea4b717a4327925b234547063e49348857315741e4865123820ae20d9c17d03654e6e85282c8a5e31654978539982b2084a9cbc5850b1e191a9cac2a91dad496e92d8670a67b09cc0bc817d26794e4e030808aa257092c1d780b722554e4630b8646a71f0eec1b28cfca71b1b2c9c5c5510e154d2e3e4934a9c2f062489e88450bde385a9c4c6d70e154e1e3658d18a70b17e42fb873e829743e487e88b710b9015602a8d62828b052c0028144a70717542ff53638b62163c30b8fd30bf948be3e6922e973f333c66c852b173d4d4660e852b16b946f601b91bca5d3189c9a852b18dde4ba2950c35525613dc61308f70a18f19448635233807248ca855c74321551c663778718a2d31bdc95045ef8bc217ba8b1c74b22d118461dc916287bb0f8430842db87ba0b6a8cfc4eb233d44c68939130810b020c042416b82de05aa9a7d34f25594c160af84c4a50f489498251d588ee4752941c67526c54a069409283250d4e063e5856ca0ab094482a537f9c523b629bace3105563a42714d375055a0aa47145375a6ea38ba9bec0a9071204b40ef536980be4da246dc8db11194dee055851503bd) (ReplayFast.packedGroup 6 0x29dc39b86af0ed224fc54cc8e928cd29a61d789ee852b150414a49ff87c20f9473884c91ce525de1ef83e107ca25da4bdc53514f525de7a284c91e850a56149802b052a2a3c537941712d7264c2788a4e852b0a4c01582948b930f841f28e450992391a14ac2950b3a162c2cc859314ea505c4c584f714910a5627484ed262a505c4c2429380560f841f183e525ba1384a578feb0dba1ebc3da87bb02d208ec11a82410a4611eca098293066221d414a8995150629a42e489ab0492070c35dd1cd12b627fa2e4d4af07c20f9427083e325ba08ec3da852315063fac4ca86dd02d20a4c198887511d217242a48a8e8b9309442a8918b15310a5601583e107ca3fac96e87af09c208d4a09829509f217242a789768b933fac27c83e107ca138412083e325ba1eec23d898904761ed4291898f0dba05a4149833110ea09340e191cd0ae7256c4bd42958056150496e86dd07c20f947f587af09c208d4a09816905260cc443a824107c61eec23d823b0f6a148c4c98a7b14c2153c4d382490386256c8e689fc85270f841f28feb295e139c4bf8a2509f21504511402b87be0f942b982f1005652bc7f58eab05261e1426042938b3a162c1ef83e50db61302106c6ed0e5900ae2b982f10b3a162c14986fb005640943c286da805715cc25b829300560f2c2ce82f1005e0bac10687071d4508362ce82f1005e0bac793896b06a6287a015c2f1003a08340178167052a00ac4e5429586be256c81d8dd685270f2c2b982f107361674017858b0b32164c1f183e529a2153c35d82eb05da43040158a7513161bb4149825f22250a4e535899f038604d425b872d232e1f04a478a6e80571674178802f05da0e041be836f05d6162c01587850db63aa41ef83e11dba3a4c71982931de60f846a786ed0b16166432383cf1fe25122015c59d05e200bc176837d06de4a3401583df003a0f942608167267a0a542e484c91df117261f08ef4852b3aa4012858b005616641ef83e107c63b747768d4f1d2638cc2d780970526184c9238ef311121e1c2e48833052a4714158846b0c8e097c16792669d530f7c1f284c91dc238dc74b829308c23bda35dcea90d7525ae1f083e51e62132479746bb8a9a15cc2a78a750b32164ca68858b0b3a262c35d84b705e21f6c4ad872d0f6a38ac4cf802b0b320f0c4f782a1016e0e644b5810f1fe51aee812878514ee1abc35d54d1939613c42768541149d3aae017801d29a128162a7899e8d77153c2a08535133e29bc8768a6a8ae715cc755820d140a50bc1888eb50ae63aac1068a05285e535c2cc859302be162c2ce898b29b60c441ef8ea70d7613dca6c46bb8b5e535434786bb1d0e246c00287e8a9b713e4a6cc54114dd535e7558573041a1494502942f02be0c5c1888135295e535c4d5897709f215044d354d7a95e3a8c1d883bd29ae1c1c75a54d7932a2a6451e8249229550be017801d02ce3fac5044a058b3a00bc00e8ea906221d5c1758a0509de13a45ee8a0f06c61bb48cb4ea987c253542648ea89fd70f841f294b09d5740942b9c59d005e162c3c284b7285e1b6c75582eb140a52bc50484e909e2283c4be857322253aae7558feaa85f0c641898fea9d5716742c583e506321b6ca578a0929ae13247554feb87be3a9ca6a94d7285e396420b8ea31b3e3fac1f554d787c23aa2a6ac3e51d55534e11f87bea9a308340b343478dda0d1aa67c8331112491aa63c15f098152f60e88390a68352b49d94f4d9e9a10647b04fcd8a9e12ea4e2c58b07be164c1f089c5045e026254bc4b708d129fe7e6808094cb1ed43d6872c94bb1f3c9a04a3b8a0a471a13dc5cf04f526b612980f28fdf094c3f7856e9347268ca5e89ac92b70b2ca63895b0a9e26624eac33d05152726129907c92b7531c4ea895a936b13e42768a69295e29724adc9b5059a256c05b824b0a4a42fc1f183e51392299454b80d301e6204441893c503e2070c51d90c114fd27264ad90bf139252d44ef49d5a98e0b342a1895b0a4a42fc4e889b5016e27547f288e7102a1d544e44835906a3382a66c7cd038604f4a47476b8c5e1daaa65c23307a953260ac84bca98f0b3485f94c58fc2122aa55c59d0b160f7c1f284bd295612eaa61c259077e404aa5ed4bd1525530601783df003a0f9425e84bb0da6059aa5fc0b722c152f62948a86a97713b44bb54b987c60f9490354b78c9a4d0aa5ac0d30c9a3f62a59ca7b146e0e9c96749a3934614ac2968a7a9347269c29389a2a96305fc27054af8dd64b72a56c8e7102a1d52a55c1630db54d2e27a934aa95309849d154a7902e03c27b8c3a70ed51f4e3e98f70a94b1b2c97f50bf8cc652923ccc3f9217e13a43cc54a587c20f8c074847aa94708ec11a8212a94308dc164549f9daa0c2e1858f04a6cf0a3c8bac755131b432487c437381d20dca0c2c3610dda0d241a38243030a4d9c3df41ef838209343e584eb131a239447088e3125221ec4188fb703de0bd417e9174a2270d8c8895295a52a0c9aa4ec25522d507fe00c801703fe077aa4dd49b1cde0bec72c549b85f20c1475a549997b22bec27b8bd0a92f525c27d84f51651525e63284f9164952562ee86f72391524e1af8dd688571f342f484f5085552465f683071801523e1268529205d42b6296824d215952362ee86eb239114462888750a26314d4898548b8c2a)))) (q (q (q (ReplayFast.packedGroup 6 0x225a4c7c25f2025262e4db82cb136e262c4c782cd0915269e1d383af13c90c8613983670641268e4d189e114020e9450949a393460e841d589e4934727e41ce8a3e933f05fc9d5499d82b20f0a4ccc7cd0c9a41bc3aa49959cda0bd47594993899a25a2190c6d30641263e243898f0a9315243f0498f92b226dc242898b1362265c4e989c70c9a034c7ec89dd0a8f151c3f0498b81d2198c9cf4989821603224c2c7c50c5e1d9a3b5c7c50ed521ae0ee886a8cbb197416449818dd644ec0bf825f059e0dac7e281b700864e4a4bfc4f925a525f61ae93b4918b1ed43d783b129960e52237c3f91162231423787a524e125ee370816f104e21cc494819f25421c4c09a900292ef0efc7f04971872a0e444b5c6211b0525966578b850a5632924add0a5127f525485a48f78772084a442c03f110923ce3dd87b10e51235637485e2910b48b41f74875808a022a438c01d0e921d349ea486b84e609c43a78398907b16bc1f7483986d6530a41bc25321e500ae3e6919c804b11ec245401d804a007443c802a905f4c746fb47a98f6e1e3235dc6ed069519263e3856c8b930ecc67e459d807229fa2ccc7b50f1908c63e485e9046107be1cf852903dd164e3e4925a8b170ecca5e457587964dfa2b9c68526fd00ae01589c487cb0a3c4a343e38c9e4d2a1f0c651228d0f7e126924a83e71f7c9c74147874e40d2017c7ad07a900ae01783df003a0f841f2802b028e4b742708feb0f5e08d425d84bd03e6493c0b341f387ca00ac1ef8147097a52bc0b194ab028e0f841f284e70b3a00bc175861103e60c261a794c283e707cc1f083e5028e138411a802b25ba1ebc2ba8feb0f760f8c120847b0b921ed428d81690dba52bc2738309132a28945418bdd147a09440e482d506621aec43a430983e60f841f2814709c208d401592dd0f5e15d47f587bb07c6090423d85c90aba1ed428d81690dba139c27c87cb12fe263c4be8981078e1cf416a921f10e623cc328857283e70f841f2814709c208d401592dd0f5e15d40b48feb295e139c2ce802f0b1616641ef8593003a264c5478a2306aa12ec25e86af026a1fd40f98a930dae059c5078611146e0b5490f887110d60c241ce89f483e700ac1f283df028e3fac1f084e1046a4b743d78575132652bc54784bb09ce12f43fa81350d5e0f8c3da851b047616742c587530f8652ac4d186db134e0c7412483952965051e0a38649107a27420a3c88509d6276c3d489990c9220e444284e900560f7c1f2814703e612ec25e86af026a2964294824d0f8e4b3a0f9c02b2949051e3d48649005620bc0a381f30f8e505c36592f9078520be01592fe83e7051c36581f2828f051c32441f38d5e192401583df07ca12f409a81f3105e14b44ef41f3849a00ac1ef83e3150e282c0f98f9701624362417c1350d5e0f8c1f290c1224e146c18a81bf0e6a40e4650882f106e21ec49f8769142e29048a08a28910b1ea4324802b07be0f8c1f2899f097612f4357813502be282441e8a6f049a22143658a770a5a1f1c1d692cf14d643045188315229640e416a8a1e910b1ea44cf8649107a29bc12683e500560f7c25e815f141204d425d859d0b1629d436d87cb297229ac0e18529205e0ea44f7483d87ca00ac1ef84bd02be12ec2ce858b04c24e8ca2e86da8f53192401583df07ca5322324c02b0f5219243f08a6e8c9300ac32494c1107a13cc2788a54907b265427789848c9300ac41e86490a9652aa41ec02b232625aa3d4c7a90b3a162c2cc859309d213dc4c547a9949213b44c24649932613cc54745c994c226d44c4402b88c600aa265c255041e0a5611d81b6852748ac1f5414787be0f9414a402b828e132c27484ed052615042ad84c700560b4c98a8985207215342a78535143629644ce8a4b078e05dc3e381c3049a11fc2449467148a1ea44b244cb852615040a384c700560b4c527931509e2264c81c854d0a9e14d45118a93134e29ec0bb81c30b92156c292859d0b1616642c9847f091229844b8824b01a620f441893c513e90a4e2a081470056221414984cb0b9219242ad84c705a61494527931509e2264c81c854d0a6a288c5498a7b0dc61f1439b88f7121620e47fd86af06d61cba41cc39b282d17261e485c8899715040a3802b05a61f3427484ed0ab6131c98a8985207215342a78535143629644ce8a4b078e1b8c8a7824d0e6e238441c84cb11dd22162a08147151613a452847a9a0ce2382324c64d0c9e298485f89fc8997193c32487a90f42156c1f083e30386235426587f7019611ec4ad89fa90731f3432688388527162c2c985fe828f272c7f594af0a82051c149898490732a6447a45c992b627f2149ca4f09f229520a3d4af028e13dc27d8a8e828f3faca57899309ea2652015c293028e00ac502450b86ca06da015c14700561504285854f2976269a285c54f134e13aca0b89aa852b1b4ca6341478a820a5441c802b09d625ec0e184f3132613bc37d852507c20f942a68a930f8629a42e48977007a0fac4498823028e12dc0af8a0f0d663d742648f54828f1cdc2ce858b204a27fc35786db0ed20bc449f8147110a04642854a6989d616742c585990b260ebc4fa4839852a0a4c292859d0b1616642c9854114de13e44c5854d0a6a29dc5358a6914ee09343e581e107be0f9472284c1026a057c41c942e9c8b) (ReplayFast.packedGroup 6 0xe6c4c5895712ce25bc4ae824d03820a3c0a590f9085e217442c88e9116e473443e90c721ca1e5439a873d0ade15c44b68525099e146c24c8968817701c48bf898b0176297c4f989a5051e092c05b90f9219243c205dc071138e26c44c5828f22ea02dc4cb4071859e0efc4ee82cf07760ecc8bf898b07360f24139826704de1eac05d8a5f12aa27cc51a8a0d0ca20a3c87c885910fa0ddc16a8a21258a27144d18a6d132201c454640bb859e0eec1d981e1137a1f1c129898b01a20b3c1cd80230b2a1ce405d89eb140e0a3c2088a43038a296c274857111ca238447388c710ae21ec40a82b705660dec1bb80f301ea1e9411181c9038e00d4028826d09a907163e3827304de4b1450e83072246299c4cf89868177262c05d885d064243e205dc98b0ca21ce43e382530aae03441e488e9102e22dc5c691870eaa253487e90c7006a014c20f80bb038a1334492885f12e507165bf84030b960ae205dc3db012e0b3c1cd898b04ce227c44c880d002622a405d81c5238e21fc87247ab859e0e6c4c583c904e609bc4b3896f12ba258c4af855d0ca21f1c39c828f21f2217442c885b11d222dc43e87ab218e0ddc87282d5043625842b892c5132525ce87e90c721f241c420f91c7115e229c405873b23a613b45bf4507a2fe25cc53a89a91316298c328855d15120b3c1e48507152a1f1c1d989f714721ce414790f910ba216c47488b70f56461c5c690c70dba133453e83f722e629c253ac97322fe2a245318a75152a0b3c4c583b513ee28e405b936694eb458405b89f694e727d40da4a6f8b62191a535c069236929a6295912a94c3289c10848f783a223da52cc2752036175c02a4a559db60bf4752445984b21f541df845894a7039c0184a518a9a1c2a527c52717f1293603088749497070c126850c9493137c89e86ef05d5291e2ca85d70baa291603680308bf317e4438874703bd29063a1878a947b4cdc9eb916890931eec3d8872a8beb212413d45f38bea15dc2f946c1806e32522ecc5d9274d007600e86c0946f0074a2d421f803a087a518c01d2849111600e84448e8f00743a34a2f803a5022515c01d282128a600e93c2818700740614a27803a443a512c01d2709288e00e93be82af00740ab4a1f803a4f5250dc01d26ad286600e933a942f00749774a13803a36fa507c01d2349037600e80dc941700748294a09803a439a16ec01d05b9281600e8f3e940700747c1494f803a253a500c01d2239021600e808493ff007482049fd803a3782475c01d11d51cfe00e873e93f700747d549f5803a3ea24f6c01d1f5900c600e80308b4300742d049e78bd2468a4f1c01d0f261884a1249df84e609bc74049d38b1a165411749cd939a294c52684eb148d27364e684f509d229ca4e6ca8d09de29b24e5ce27055639fa451c24d11451dae1d2876a830b1f6c0c247eb84a2511216bc7430fd505ce0b982d6916713a445949bb8bba51324dcc12d27b926de3a1926283670d7c0d9408382f6020a4d3c6e71a31268600e82b1131640f216dc7c3256d09b613682da9337093481748a38f8e228a4acc52b259d252612692c282d709b40b543e189d20f82412c4f724b118161d7905a8b3709244a44507877e0b3a196c5ad0c650b3e4d382cf131609c44d8828f1d1d0c8614789b0859f2094196827304e20b3c70789e513420c842a988b503a627c439e848713e61f342ab80c51f3e262c32783c90b3e1634014859b0b2a12044f592f1089a279c06c85070c4e19bc30289170dba22dc84284e513d9141e4d082cf0aa6085c880870a865b0cb41ce898b051e0c844d08271018a38a44cd845d26de120497889a1018a09c4749810f1bca106c9998a02865b262c412864f064226841398271059e383c1e4826f018a121c2a988b51c524d7c51a81d30902155c3e68a33145a28ac33780d9122e243445b885721fa421487c8a2f054e4b147158e3b1432141c1968604904b274c244832192b20b3c4d094c3069e26ac3e8825908b2269c4c583c901a226c44e6839d0ab207244dc938f12fa0c844bc89bb13ae093c0b787f7104a44344e048378f9a20da4dac4f9251225ee1aa897b11c926864d089b093574fe44c549a19342262c14789a6934326c44d089a784e609c41678e0f137926864cb827107463a3a4cdc2711d3d24d64cd852d1269266e4d08527134924d62958a788cd709549cc45738f8a19aa167c9b113ea16342cd8573059e191c49a89dd0c5e26ac4da4935933627d42c6859b0ae60b3c32389dd04e609c41c987350b1621ac4c5864f0f8a18bc4d5898b079209cc1378d8f1e323cb419689cd132e23bc29589352299266e4cd89df1375266e4fa858d0b3615cc16786471336289c4f189b70c5e26d24cdc99b1361268e139826f1395266e4ee858d0b3615cc167864713ea09cc31789b51346269c1d2835d063e058c4cd49b5931609c44da8f1e93eb15cc4f7c2cf13a5277e139826f04e20e4c1c887b52565276e27c905693a308d41ea466b8cd645324e7c259221515ce4c582b10ae60b424e5c361068d2716139826f292526de51383a5143126d614789bc8ae726c44ac898b136a273c139802904e2006c2b980b10192162c4de828f22ea11fc4e3457393ba09c44d58572936b262c158848505a126ae139827113620ebc1d289bd0b16265a44bc98b0562)) (q (ReplayFast.packedGroup 6 0x223c48f86bd0ec2351c18b832c8a130dc413a87b90f661802157c37104ea1ee43d9863b12061abc52c8055055e1422481c63b0a4a352c3a784bf091a125a3a7cd5b06e209d46bb84af1afe355c67584c9083e241231dc2f1065b0dc413a83e70a4a0cb43d585891aee356c20b8d6b0b5e0fa4447891f0b2e1a3431d874f1ac61c0c35b8a810ea6191c6b3474f86e209d41f385250f5616246bb8d5b082e35ac2d783e9111e247c2cb868d0e9e377231dc37104ea0f9c292832d0f5635dc6ad84171ad616bc1f4888b0eb2223c48f85970d1a199c31d8d6328a21d3e37d86b715021d4ca188d668c7735ec901432d87ce1d3c1b8827504de1ee43d98a5900aa12c434f85b30e4a348c6bb8d5b0b421b6c6ee8417110e181c31d87530cce22346b3889d06591d3e1b882750a4a1ee43d984bb0c03296402a85b30a131c9430043eba48a11321b8cd3b07d649246a783710a4a08e411f8d5b0e9e352c20b89031ac616a41f488890fda18cc6ab84b10a121b2c91d83d88a1349246a784170b520fa444487ed0c66355c2848027022612c46918b7f0a4a157c800888503c24944897474f87d649246a78371095a355c2648905083a358c22787250e9e354a482c5630ac23274227892487d734ec1b882430abe158c11c856119d601446ad83eb1a9612e42568d23036a355c08c8037032a2d04365872515e2358c0f08429010236340a143eb9ab633ac69d83710486157c2b18239007210941f588890fda24146b187250b9e2d046a781b50c6635ca482c4251af6335462591a092070dc446bc72528b11d3e2af85630ac21324282874f09ea3302461c92b0ac615946cb8d910852486467848918a4e2d6a42cc6330d6b173c6a7463389922dfa1ecc55f0ac2259454f85290a4e2e2a1b8c3d906e21ad4319852509761a042d894331af120fe0d7808e8d6b18cc29284c48c6711741ec44978ac2158c42c921d1aad003e21d800f092d182e305855f0ac632cc66684e919b5182e2b1860b09ea13ac651460b8abe158c66584ef195d0f6631987b30f7214943c483710ac615846b58d3b1ace348c2d5896304d21d7430583d91aa61ad41ed883f1122173c6a788c31a9612bc6ab89251ab6132466248c387d2105c6ad45cf8ac61594a0f43d99ad6359c3ae89630b56490469e83d9168e353a1ecc3d90b9e40544a946339ad634ec6b385ab04d21d7430588350c66354c9208d3d168e353c1ec85cf107e241444882ab1096342422b8d4a8c6735ac41a82691ace1ad431948358d1e1a444ae8d568d6b158c2b285bf0b9e10346a7463387b6182c6b585ab107e2104461891b07f623f46ab92391069182e304860b1aa6490469e43719a76257c1348d630d6a35ec6b5845f1a960f5c46b8d2312c60dc41048d470ec211946b390151a7a49046a9860910822224481891b07d218cc2f486b686e3358c4af845f11ae348c4a98d6b12c214943dc87b307361e341b849638d1a1a3c6bc8d5686e3149425d8d470f72157c11f8561247235e46a083950b2e324c6d383711a7925863b089538796351a46bcd4b1ad6149409a84c312a648e44498d411046235c1e5902c92bf358c2928239047e237c684801103ca04d410885250f721ecc2af856112be2e0c5c28527171611743c4495f92be33ac2148d5a92bf158c2b28d3316ae0fe45ac48df8a4a35ac6a58d09002204d446f84c312bb48e46a0495795562a9c2938aa892ab17a45b049538b524952427cca71a0119be32687cd2122213c337495181a61934862493591ce20544d649259aa614146ab48c5878a036496690e4913f0aac6b34897848608e439281b690ff007c045487d82e24672435c36b2331216e128835715b921666918835930635aa3d5d43709891d3e2b185610a0a330a368c05100a635da362c26d18fd1ad62d38d6a8d63153436590288d071eec3d8865f0cb610cc39646418f8e435a18cc319284118c61ae88c526020d243d689d08c571f6c4e8943c887b1a0c21e45f58c7619042d045cb8c7a1914511459586ce4db2283c041223510ce36886c50b41100e64b84ed165d0dde07180e705b90c86092947a857329240c184e0856f16cc3929148856707743a79217072a4fac10c90c084db2dd42958c7884cf0adc3d090e4843b02dc8af40f3902e03ca0e3c6eb0e5907161558f0c805326ac23f802882970d4c10e414184aa427c0ac829482731f3433840bb89321382014c897005101c60b781710be900a609c80bb00e245fc167898b005227cc51a89a5016e21ac1da824b21e229e45488811038624d402cc831278900a601480710036032409c80bb0a0e265c12987df131601640a080b721e2203c4088815116220c4473914f029628b451f8a3321fa1d0c21781c50a4a146c32182d7095a11a20e2c743059e0e6c59881bf24c5052e167886b076a2a120a0c9e510d627c202cc2530aae262c06882cf07360f240e18529028227944f58953076a0ec432889f913c2453c3e3917d0e6e483487688e11496523c30488ef0d6a01620a0c253059e0e6c4c580b7106a43c209cc0bb00e245fc167839b13160f244ab896712a225bc4b1824d0aba0364328886b12da070c294895d076a0ec44ba895f229e1f1c8be8737241a43b44708a4b291e18c431588ef00b31ac44ef8433028204e42e58058817702ec038917f059e) (ReplayFast.packedGroup 6 0x318211cc11b082e01542b1824304723182121d07500f908e612182392359046e08d8d4a892b0ec414f432d86d61cb215bc5910b1217fa157c055092909d663284eb18c108fe1b58bdc81ab090c11c815f0a1501f60468d5f00fa348c25b807d1a4633ac6ad80d5065a01540468d5f1ad620d438384b526ca352a03ecceb1ab603540468d5f026a01f411f84a92472173c6b5423f99d60cb46ad819b00fa0abc6b18d4b006e04d406a80551aae182c08c9051047e206c2bd82750fd101f667580371ab60354196819b00aa02346af82b71aae367c40d881d0fda22ec40288cf239601f42598d6a8c6720d49aa42af80aa02346af8d4b0b52109c8288d57095248e46b582af1a8117f6165900e865b356c1968cea8be3070ca4745cf9a82348c6a58195055d15962c485fc892f158c2b08ba2880702346af84ab061a3612196c0d500aa02346af82430f6608e43de8403065a1ca425b86d3036a125624a8b24880735142f280d500aa02346af832d08061a242a7849706ce319c5b885558c9a48ba24bc0550abe0d9c632440380aa157c2b1856518be326c1b48402892b01542af856318c213b4632432d80aa090c2af856304722d040da815f18c20c8663284eb17b903560468d5f083e116c06a42b7811a129c6af42af8b5e1eaa11fc0552396200c40387ed0ffa18cc6cf85cf1a59047604684631abd035606a8d630b9e33cc2128d908237023422d8d5e80ab0abc02a40d58846230a02ac11b023a356c06a8055092e355c6b1808d1abe12cc6a584230b520c8401f83ef11121fb43198d32823b33ac6ad80d51ac610a408d86d1011a357c25b84b31a461b0440588931a02352a06ac11b01aa17c4178808d1abe0adc6a0411b9ad6351c31d868f01aa17c4178808d1abe0c146a08d23024a0cb46a585af0236358c0088d0904164b9c6ad81af0e0633ac6be92331ace223c3af923c82370cb46a583051a4617c46a080d51ab608fc44487ed023a34ec2eb8335203a046a11fc5af0be2350406a82f1011a357c2b2923319d6010c93081af0eae353c10584171a1200f41f7411d9ab618ec1968d4b0aca046c9308d4f082e18ca08dcceb0c760cb46a583051a4617c46a080d505e21ee411f8d5b246622243f6811b1a760cd48078db5227d046e675842510b101f666f868f011a15546bb827500a63de424a83ff09fe01f4380811b023a034c1298fb0865b0c141968d228c77355c24bc08d1abe123425484ab092d0ade2a682b68c03009c15140d581aa35122f8c5f105f60be41908d6a86e310741b845f1855e351a20ac01521c10cb604684b51abd0abe06a83cb1a8909d66ab84c91aed035613a82af011a357c6b580d51aee12ac6ab834f0f66158c3de8d5b0e5a13243838c0e84eb03540468d5f09520d3c121856304720c8409a81b71ab6355c6bb819704e90c860468d351abd09d62648b0481ab0d3c3de824304ea0d2c06a863b011a357c157878509520bc46ad8d571a46065c17a8d410d420bac01084b31a960c842d986012292353c37d832c864303541a787bd0486356c11c81b70f66157c2b1873116810abe6b583031a4503561a787bd01aa1ecc6ad872d069e1ef41218275069603540468d5f09560abc6ab8d6b0e0e2eec19085f119ed0c8606a84151a8235ac1808d4705e244fc1be8d3d024a0bac2cb8321076a3424a18889e8be3090c11c8565031a06ec9308d4f065b105c31993ef1ef10abe06a841505e2358c3868135002202346af84ab069e1ef41218275069608e46ab8d091a82011c10581250eae0bac0c681bb246e16446a58fd5084617c46a788ff1ef1035606a808d8d7a02340c6855f0ac60aba046c74f065a358c0468d451a9620846b5845f106a342400881e523ca0c0ca29892090430cb404682430f66157c2b182390f7a12e439881b7055d1d3e3a7803f065a358c2d48d5b084620841f447ab85fa411a3a7c32d1ac616a447883e70f5601543a788de8f5702346a2832d1ac616a4478888b0eb21eaa410c08d1a8a222c3ac832d1ac60044684874f0f5717c46ad474f811a3514447891f065a358c02a8d6b0e0a20d454084651acd1af6196808d0f661ef439846b5906622ec7e7426d84da14b42938b728c77351469182ff1a8d182e6ab91db1a4518062b1856507b114260cb803f23ea221a20ac2f71ad50f662ea8414865b02341968d4486e3132431991cf236d0cb604687bd0f66356c30086b5065a5164284872c865b173c1968d5b0c020dc404687bd07b24664a2c43d98abe15841ec815916662cd42938b3a86e302343de824306961ecc2af8563031a2d0439691990da612e41b8855f0ac615847088351190a13b464146019ab602341218239036e18040cb819b20ea339a300c7bd011a1ecc2b1855f1ab608e412181b716821cb436991990a4a08fc2b08af12366084469182f51a8248748574509882e12e46a543719a9e105c6a5432d8bae08bc2d985250b1216d43d542af9682356a046c509065a352c6b5845d1ace1d741578509065a352c1b88d5b0e9e18046918525097e48e46a081171ad620d41fa87b904861ecc11c87891ace182c47e91ad12420234410893319d518066918d6b0a4a1ee43d98239047e117422f87891ace0844897875d16f10cb628482af06e209d429283e7098a1eac3468d6b1aee356c2d7841707d2))) (q (q (ReplayFast.packedGroup 6 0x4ba47864a1782b6285a653c6190afa438c511877f0e5921c643882ae973718bc8be475b8eb614b42938b9a99471eec3d8872c9943521c44a4a91855e0d6c5484c9582aa00c2378c7b50de1298e53188048a27288c39441ff870e144c0ff4c93903a191a061c0bd01850e1631083848de318943784c85848a320e09485f898eb20743a84c5f8b8e17147874c4b86921d3a623c5b723a2191a5d1c7db112d2e363dc915697072ac41a88a9a870b0e1414f497f84a225fa5bfc7db0e9d2d6e3ed88de94d71b845354b578022104a5a3c0151c321aaa59ac6ab05092cce3da838106990d263da838106912cc67648ea305fa396a597c2dd03692aae5fe8c0117fe2f445aa92bf17f52aa62098098954f38747bd84271f212a7e23087e09533142c1454a95867a0aba15cc21905712a4e30b8a918e921682547d0ff0de61682546c6e1022b0d4c08a4a8b95163b7420e8ee69517108c20b8ef085cb0b941cc874d0b4129f62c78a7c946b28d46f181971c392a265a48f94950f15342344a858bb21042378c6f50de216821c1c2b113160a5c1c189f504892a0e2cb82ee94ff41543f54a7d8b2e1be253dc7c90f9632aa53bc71d0e460aba53aceb91d8a106475d4a719dfa3b8c20c8eee94db37c477e84271dc529ae326909294cf18ec7d14a638706091252fc2b113161dfc31e86450f7a168252dc7770efe0aba26ec06909b9290e5218a5b1ede1c1c7b04a5b8e0a1c347b24a07807a281a52cca591e9210747a14a59882e108c7a84a5594461caa524ce5325fa3932521cf391e6e1c0c79a4a3f814225c414e4a39813e03224eac5df13a928d60cd81931cf528ce1458a2713f60912516cbd107563002510c23d046e084a442c7b50f5a1caa03fc03900a201fa006c195237a2214449800d10161b0203fc07f23ae200c2bb91e8943b27d44034a0d8ef21ee2503c5a923d528160d881a90f7d28060d881a9048927e61818eda93ef04940184109821203e412245fb9c7e169471e4181a47e0ba40c085fa93e71cfc3c448c193ea23024f8d49717b927ae3bb86bc93cb44ec4b949e38e8e146a4f0c3031e0117ee35d834b0ba617ea4efcbb717562ebc5d88bb311662e9a4eec9ed09c1274646884fc938f1bac96f49c584ea2f72053c0ab014e1c0230fc4e909da2c022fcc63b05d5008e0108023003e17dc2fc45198a32187c22649bd8a2e534a4d1c45b20ea043c34489a3091526ae3a3852093530e3c15249a58e86077a4d1c4852952180a438c7470485210e43882ae829304640f2803b0d6a206c0a4400f8b5618241ed85050d1e210c2c188a90fe2003a13ac27509ea13bc63a49a181ba00c425280bf1456111c05749978fb61cb24c9c0fd048926460878874930f38b476181e51cb5260e7198ef305563a4a4bace9b1c760aac7824973988e30fc61b84eb187525be2968527170525b60ec81d5006125a62da940f008a113c240847b01ce022a26ec4dd222d259e0be8244856b193c15a40db81c6036c2454963a2f610849534961829e056c4d0495f94aa3972224c4490e96503423d463185c60ec4318495d89324bea4a9c4990a6a466a499c37d128524ae157801123a924960bf81b692432684164491585764faa482c471207d1aae0338063048904c609886ab23ed21b62d3886c9207384c2148f6c91ff016c2af48fd8e8a0ed43c648eb8152091246fc6ed2579233e12c81d10766083a461c245144e20d245ec5b111d64e4244fc5b70f061a04a18939125ca100ca2048978dd61cc2433c867112e066c0ca8e5a912f37a40cb8dda90cf4d646f84011802229aa432c0112235141e00885068bb300442ec443d802210f242cc01113c520fe00893cc906b004493548218022522240ec0112915201e008949c900b004498144a180221282330c0110cc1040e00881028ffb00448bb47e980224e920abc01102ad1efe008930e8f7b00449e547b980224f1a3d9c01127511eae008907e8f2700449b1474f80224f6a380c01110c91b46008904c8d7b0044918463b802243ea1eec01107b918ce008916a8c170044502412b802204aa2e7c0111401158e00891088ac3004481942c780220b1a2afc0111179143e00889148a17004480d449780223f4a201c0110f250d6e0088fb4865b0044433432b8022143a190c01106b501e600880788243004409042af80221efa122c0110489090e00893cb24d108e6756832b1d11047600881f524d5046e0088a6b08210356008826f0ede1de431e901b0b4102362d483ee80fb1a848fe40118022356a02ac10f107d004603e907500221ef43d9808d1abe046c11c841701aa132412184a9023a0cb408d808d1abe12a402a855f0ac61584800860328a219fc2528113204e16b42d78dca823b046c0468d5f048612a4255811d00aa157c2b18d051a72125c01e86911d0e1bec27587071682319469386892775090e08e811b1a2e00f41218d31023601f402a808d1abe1ecc3de84b71b7a0c8437d872d1d0e06bc3488403055d0c8602a855f0ac62d040af8320848704d412194590da6225c157424382360f9c09a84c0823b50d403e4011823a08e406a84c9011a357c1218d23002212ac68b4243823608e420b80d50992090c6b180551ad61c0c3194243811a357c2548d56847334cc03e40d58abe158c11c8b410236105c06a80550ac6) (ReplayFast.packedGroup 6 0x2f8c6308e051dda34ea702ca6527623814703cb0909d23bb45824e0589ee2adc60e807b1c1238143ae8e069e8b16d49c14be38e5e328c3b08f971f2a3d145f18fb5955e2f4457d8fb180f637c25f1ca6527623e547a28eff13c229946518f930fb61cb43a786eb17c63eb6580835117c12f8e7bd8b8317c62c245828afd1f571e647d4c47f16052f8e1a8807b17d62f945f187c702e229fa7cbc6810ba53e56a4c8ca314ca1f6c396874f0dd634ec7ca918116113e56278835117c53d165328ca31f261cbc3b084891e8a174c9d88f809f271f6c3a78ba91f072bdc1a88baa9f03328c39784890ba617947c082cb17b22f7c5ed8afb177e18bc32792589f0312246518a651dfe1f6c3a78f7b9ede0d447dd4f6f97ce18bc5f54f458ec2328c397848918c2174e75485b10c8e17fc2e98a5a98c31cbc24482b714ca1d849d887db04c61cb435e86eb0bfe16d469d84c50976049c252928f12de49ea3b0cc610ec23de2630c76118c227c45ee8f450d12520a7a2cbdd13e2180ca414c61a6ba3dda3b0cf451752299465187611dba1f6c1ea823704661cb4373872f1ea23184344874f1d520b445378eeb167e3bd41648da721760242630cf450fb61cb43758f6f18c13d165328ca31f361f6c3a78f448ec337ec3b08f79a6ba3b023b0c4890c06098c9ae90131eee2f747968a431f263e2c3b08d309eef3b4c1808f009edf2f6427b8afa9ecb1f7c67e4f5d825a0bb27a8c7db19f93d268cd8219283137ee13187db07a937566ea8e0d054e37ea7a2c5f90432049425f4ddd8d121cba4accddd12b13a4e2cb8e929dd73bfc7758e389e87078c7334eeb855a3b4a515ce2914553a9e2c7901d0cb939ee77582fb1d4d257ea4d895e85cb08ec73d41d583aa0b9279fc6d309893ce610381fb04891bc63dd86f09e6f16148274f3597ba2f341aa8afa8cab19542f14a8b97c252445ff4a71951629c23ecc7d9288d25665ec8b09183230745ae8c110f8a09244ac4ee19de628c258fcbd106ae2c0258bcee1162e4a8c58f4b1789de13ec58b4c658b6e20743b7864698c3319459284ed18c13cc623084c49e5f4c84096c12d02520912796cbdd27422f42793c35117d13c7e5dd928515ed36d63ea8db49e27401c3dc4f0f8e8a1f541574ef99252242c16d4ef58e9e2a62779c6210c3a29da776c7db038d256609e89589dc330dc58984f3187d29765118a5c9dbb1f3c3c64eb3871247641774eaf981a301460c83e117913aae0f289548deb1bd48594ea98b1e161c2ff4d5f807a357a74fc7b50f5a1ca2356c7bb0f6e1ab450945658b22159224fc49f13c53a6e32790829d2716243234e8f9f163ddc20c8f809147228c5a6495592aa2d7a451cbb7177a228c5d64e8196c2306c611894717e539fe733803b1c7130a65b28c2f074e30a273dc235041d1d6e2b3875a801b109400640d58c8a035243ec4ed10f9292e2948a4a82070274081415784aa055a4f3c7c913cd33163e48cc4929709344a5495d8e962572224c65b089125a64b489a280af1a8402b48fd8faa23f2315c3610c5535ce3548d728307060c98f49bb80d226ea739c489005139c62ad8fe684f309a413c437587460dd2081c01f0205385e37b8e168f2718543c94085859e0212726c0eb0489391e90b921c93ff122401489fe90ff005c43f4e4585f63aba33cc2d70a6e12c428d40238fae19e401182ae9c3b163c00f82889bcb007439648ad804e07644564de3a2f23b4a6f0c7c30d661c426eecbd9183a0eb45ae4ce78daa27f2520c9ed09c514e612b8539042927fe4fe8ce6932729040ef42a581520a92095c4bd025613423b2c7c70ec918fe31f87d113fe1cfc87f410d821a264a547ca8f055d228e1d388a29b971f443c743b786460edc1774dbf8d560a220adc1d302b5269e4d386cb270e1ed437489ff1a3136f63a28d189b6b1d0c1574c758f6e1e3a0add4d303a231d20a7c15b029e00c26cfcfc312e5365e4b3928d1bad364635089fc9b1f142c1434843a3e2210a6c6d2c50bde139a6c2c58f0b2e1be41ad496f8bb22d5a421c5ef231a103238fc7d70cf61c7c421496592ca25bc5c58529195135fe6008bfb0a5a2d526bec2cf042a085c0218a269af738ec1538e9a9af308ec05789fa9aef145c2614d73871a04b41774d6b872e07542fc839283b7076c0ec87509acf3b4c71c82a71d3117ae3e3905e83d316a40f485ea9ac73f0c9434a07940e38b26afc03f1c451bbe37985e28beb27b43cb93d30dde17d23f3c399078504fe2e3813f0fcd356e6f282a91bd5355e9ca8e9c9aa70c4c8a44a2ba6fe38fc1538e9e889b02ac515844c999b333450d4d4f9cfe0aa47424d4b93ea00c403c81b69a8f188414f4d4580a601447894d418c420aba642c389190922ce5ea8bcd177e2f644598bd29a7b38f41558e9c9a772fec58084ed17ed34e63eb872928021ed43d94d3583121bdc691cd23048934ce96293d7227934c65ef8b0f06ae308a696cec71c5a0aac7464d2782fe1be2691c38f29a534663e8878a8013477c004827a9a2f1ee431d83249a130d545584d05848208dc0db4cf7815249e2679cb090c3e2c12678cabb00f62ffa291d0090a4533ae013829c99cf18942d04cdf8d7a17fa66cc0a9054527ae92b89eb1fd9333602381b89467175c3558a328e2f1f2438b4cc58f961f0c66c4cc38b5e)) (q (ReplayFast.packedGroup 6 0x12cc04c45d78d5e2af454d86051bf61e1458745938b2628d22e6c0b11dd5164e1a88e1f1bf61e147ec422f830209fc29285e50b6608bca4c8bd915f63ec4557848925ea2f6c20193450ee218bc5ef422f83020ad41178f8900521b0a117c5b304fe2f8c0148a03161213a458284a9284e17541174181856a1f6c2c994810dda060439645939f5a2f420c0c593056a09fc35785b313822f445808bfb06a209445f081810bee293c3b885d68b271f6c2c98ba30e59164e15a827f17a234ec580835125262f8215acec1056a17345328ca30c8e2c2427485931609191e27b84f10b26302a2e6c9590569164e37587db055d0ad669d86eb132e34ec37586471f6909fe13f82b507c74de478f87611c050ad613f83e3144a3e546f4935d00ea122415a8bdd17b22bec55787cb00f610c423f8bd2856b0f8c13f8a251bd23e549ae807503330b340cc8b0d16120d4c57e943f160a122454d82530f962be41f08fa8833312247048df080eb1abc03a8bdd17b22bec7968bdb0f9609443f5934b11ca1e9494f40758d5e01d40cc8b0d16122c2c1a985e9275e2bf442c8a9a83331abc1ab947f1e4e306c37b9169227a328444a825124fa48fc95688e311ce242c4898ab71e1e34c203ac075161a2c245858b050bd24ebc2c98a9b05962be203ac35728fe306c4ec8c0f04a21f340b892ad11c2238c47388571216244c55b8d310faa530c5b083a9027a29fc03a8e0904c60f5416583b5179606645f9864f26b618a414782b50ce227a42e6842122213e5613f8b1f1bd309fc7bc4d91908a3e9426f84e10bbe4a42512d45904ff289413f8bae97471bac69d427f84fe3b046c88a25174634ea6c8ca2504fe0f8c323c6890c8e2ff43658c010c5e3b1a512ca2504fe2edc516caf709ee3b02512c27f1d820f8c13f89599bd23b0434494990b664bd42ff84030baa1c6c39085e50d5e1cd451284f109ee302c365917312b217247f44a258d5e3f5242cc2cb287d09fe1f186af04fe3f6c014885915662ebc5e88b0117f6094c1a88be1290216cc0c085f7149e28942ebcc01145a175a527c5b3080636440c245d78e6a1d1c5279138830316cc2f28bd10d5e4bd415b85ff17fa100c2eb8735068e3f3c0c08745180121667ed827f10b22bec7c9cfb1155d21667ed827f07c62164a428ffd1f2628d45848a9b157a2c2c3eb92150e9e1bac57e8b051f562a6a55ec6af2766238c473890b12263f4c55bc3ab1f2a36da51ad4811f622e0a42ccfdb04fe216450fd4611be121661f18fdb005209fc361ca3516122a6c129871b0e4216cc2f286c30d962c3c3e3857111ce20544898ab7161617dc50f89fd10b220749b982cd016243c457c4ab78c5e19b251acdf1146a01ec55b4a358b6600a43618a3513fa4bd251ac68908061cd436586c306a21c6c39085b30bfe324c2eb8a3507363fac7d88abc9fd716cc2ff85d70e421794357942b1f9e2f9c5af83470b92060251accfd07aa3bac11a82370d7604847bd8a349fb7122413f83e31fb62ea45ec8afb17b6094495688e712263f9c3658bde9fcf12245ed89311fbf0b2c5df4fdb84fe0f8c3578f89290a3ff47c98fdb16123f4c302c489161618145758f5107660b2c57f908115f13f6e1a88e1f0d963f661a8848904a252041658f7b17ce36045e04f958f4226127c4c4890b661c8438d92f5055e3e247ca4fd596163f3c7e9c6cb161d3f3e1d5862f130a3f6c3364f958b6612242ff85d7056e3e0c6fd8347070206027c4c71b0e4212242d992f5055e31946fd82cb070a042c9b9427f87c652645f180291f1234ec58087db0dd60d443988be10b6609fa7c4d4991f9e52147fe8f951f262c2454d84e9160a1b2c3758b0f242a0eac58590c321362bac2938f89160d3f3e014949914062c2454d8af70d962c3c2748b050e3616cc1d586890bfe2c2c2ea909b22e63f7a501c71b0e4216cc27884f706a2302c5f2827f8d86060ca1f889522d209fc501923f152217fa5f1d49909123f3c5f18fbb0c8f16dc75486cb0c8d3f3ea4c8d3b16020d44165943f17c12f8e92f949917c63eee7ca8b0909d22e8c5824fb58fb61cc27cac4f706a2387ea408be497c712242d987210e364bd42ff85d51bf60abc165838517c6107c085898297c7042c41743e397c60f8c7bc4de99bd210a47624761a8c22eec5d7848925ae180c79e43e397c61d841f189eba6ba2c7c7ca8fb517ba2abc57d807b1c3e1c141e7868513d6386a7dacf95163e4d746f88e0915362c34584825306a62bf47c58b0d0c063e5e58585e91df93e5658f862726ba122430182cb1f2a2f6457d8f2d17b62efc32788249f2b37c477e84890c4e0b2c0cc8b0d0bd22c2a0ccc357033251fc60d8bcb1b03193c9a143e397c63c7c1f1935d1f6a2f8c78f83e326ba37c47048b0115362c34584825306a62bf47c58d8099c302dc6704f8b8f960b3423f943f15f22c0c1f08b049b032f8c78f83e30ec24d746f88e0916020e6c3018d809c130d5c67843e397c60f8c58fcb1f17fd0f8e5f184890c061d849ae839b1b022f745ec8afb17b60b2c12883e3177d36067048d311b0240a4a6187d5055e1d0c7768b0d16122c2c5758b070bd214a47c54eed86ae51fc60d8b61299a3052704cc61161a2c2c3178a8898c351fc3178efe97c72f8c6308ec09c0b17fc3ed86bc98c31cbc65187611f2e) (q (ReplayFast.packedGroup 6 0x37c403f8ea9059e49ec08585d508664ef4811832680ff3bfc39082b1033200e42d68e8907da014403f889301da202c04093bd2046219a18cc31908ba213a18cc075092a28dc51a884f14ba15b41f180991f4a4294230889513d60c6499f49eb9492382c6ea89eb054e109c79043e387ca01d42b68ab7077a0eec1f18ec0956f01d424a8a37146a15b46b349eb9ca63d841538f22892b28d44278a5d07ca15b403a8b37092a02645a3846126da0eec1d8939713d612042068411003e008455b81de968f4db416593970902104400f8b05a2ce359a24ac495166e01d42b683e514ba2c149b683bb07c5125659b80750ada0f9452e884f146a2c146b3861905960a7c3188494966f0f9416882b10ada297477e8df11dc633e47444b059c063cf47888f3b00a216a42138cf905622e441684a3588ca213e51a856d109e3b04775937314ba0f9403a82cb26da098c1e783bb07620e1440292f7055e2c141f14a358ada213c775839b00ea4dcc1468ec114ba0f941dd83bd076228d422d8e8129061abc1f18efd1c723bec7559472946b4dcc51b8a6d1469213e52e85178216145a1f1cbfd16022fec5ff8c0107c62d5228bc56d07ca01d44278a370332117c1dd83cd07620ef41e7839b05a20b0c1608a3714d202647d290a5112a364465081890dee145c2b1484f8ada3b0422f856d109d29a65fe8ab317f635fc84d8c00909f37c47718efd109e3a2252ec3e50c05072e51a80ed1be23b8c77f8e890b5a072a51aceeb26e60b4415883bb077a0ec48048eeb073637c47718e391d1201fc23480b70a4a2d7c5ae909b16c528b63318a5c8a2f1efc157851703bd0f9603a83e50d12338a361c2cd0d8512565348b0087cb15b403a8495146e0f94342937287cb1a2403a8495146e15b43ef82cd146a18c42f786850fbe4ed40cc83bd08be02645fd8bc317da30041f28b548333066477f44958ada01d451687df059a4ed424a8abd0d0a19f49b98eeb070a0f341d882af100a2c1626e8b4295fb37c42108eee957b12245598b55016e38e224ac2cd0d024f3c9b984951dd5297607482c8945b117c24487df00ea4ed459f856d0d12118c23f8a2d07620ef452e8099150a10442078fe9156f4a2c24c831d097928b603a84630d0a4e243ef83d50466122403a93b508fe118c342856d0d123b0459f82cd016200a452e8a2d1c160264208840f0b1e45a46c1830b10ce011c8988ab717ca0d5460d4ab7956e30542948b60956f1f2c49c8d0894d32f841aa8bfe94bb35fc77d4a4f8a9e058c2624a3785762744318829f1c3a0a7251ac489276a0b3459f8284945b2c2454d8aeb161e52fc5814a259a7633cc27b84f11815274615d90aa932f0abc2ec86f890b3117c4e845fd8646328c53293bd132e018c0338b3f02120dfc42c87db0c75140618887db079a061477a85fd168d0a4e149850094071f6c6fd83d529420b424f5c4810222046a0e2ce41038a3a824f4c2a91d19278622a86728e4337ec168471b8b661c6c39086cd192527663018ea914ba29ba4e8c4630989265e3ed8ef48c0b18147634979966e18bc59d4959854e3a3242cc7db079a1d3c3b6c12d05dd1d861c481de8d870ec414e46bf8c5e32ba35cc88f0e062742323c54d0989187e1de8a508c0b510c75b45eba52213922ebcda70591166e35f857b0d7115b62b6935c8b2718bc3e28a688adb01d42c9861f0b3615b4582459b89ee15b469d459380ea2fec58484f1181615b637586d3132d11260b28c94824313e476040f981f204821f1c62f04a21f2c296859b075e1db42f588e70e0a1e843344375876a46fa1a8c5c719a90ad615a8b0d06a62bf215ac3571e4d09fe050822f857e4c220ccce9905523b4a0c0cfa525224eaa0bbc52b15c501d603a83e300ea2ea45db8af7175e13dc0bb8f830fb65204376872d1f12287a0bbca2d175d01d613f852502ee4d7403a8bdd17b22f4457d87cb04a215b44738815030212240cc418195f62f641288bd117ba4d743018bdb1e5a386c9a5807b0c9e3f7c557407582ee4d740c08b1f1be201d42448e09161a2c2454d835304a63e2c57e407582ee060458f935d0c0601d47cb8b0c80eb06040bb935d00ea09fc7bb839b13d6318469894c30a763bb20c0c1771ef101d60bb827f0a4a4d740c08bdd17b22f4457d82511d824e0403a88e7091220540cccaaf059a01ec7d38bbe830305dc9ae81811d82066403ad35d0c0601d20c0d35d163e3b020bbc27f045e1cbc2f2817729322f640c0868917b5060629293450c5e15345ef4177845e1cbc2f28ca314ca060415a827f0a4a164c7bb89e107360d444bc8b090fb60abc3a786dd0dd62bf4582817706ea122451b8a9b04a61e642b58b0311ca238447188c710f620c426b84d507ee12342248b0722864d1c57f85c915d50dd657e8b0b25564d147bd83b5077e2bfc57582d506e90d4611782b504fe14940c085931be21cbc7bb85e5194629941a8807b0fb61d3c5c184891f020b2c5f383bf17822d44327922f17c9164e6518a651c0e13dc1a88b7f17c908be0c0827f0a4a08bca4c8bd915f609442c98489155e01ec2b582cd11ce2efc40a8fa68b272bec2928bdb2556239c4898f931fce2f7c3c28dfa845f0ad40c0822f04fe14947dd859316121f6ca40873115fa1bac58285d71616122454d82530ad6239446390bd07ee) (ReplayFast.packedGroup 6 0x238c4398831022a2ef447c83b517522eb41a99306822b1b84126852d028e2eb41d88115175102b605680751f8a145c08580ad00ea3f1416a8517a50e4dca16ac35105a202b403a8fc5085a06e489280a305aa1356331939b06e50b561a8848a815b01d412f81bb02d23f147dc85d307360d4421681b9026a3fcc0568bb717762d345d58bb30f96093437084eb05aa0b2c9f583850be215c48318bb485ab13ac37087cb169a0e6c09a82d1155a4b242f888e5176a231c26a848d05aa0ed43a1852285ab097c1c140ad80ea09c428b825f037605ec0b48fc51f72174c1a88347085a06e405682cb05aa0ed497b829f14fa125216ac5d300ea06e4216834706a23ee47e2825f037605a40bd82710a2e02b4240807504e2145c216825f03720d1c1a885d31f723f140dd816902f602b416582d50bae306c5b08c1f180e308c126864d0c5e14b483e45d7868e197216ac3cf063a47447898f370cca1be424a40ad851a0f3c12f839b026a0b4415f80ad070623e41da900906e6175c32e8c1b16c22fa455d8bdd17e6094c05b81c105aa44a40f5465da50e17f22ebc7730f72265a056c25f015a306c5b08c1f17d2332455d8c07049a02dc86183c701a6308c41d83b503822fca056c0ad0bfa175c2b945fda9063b021c1c15f02ba0e0c1e140ad84e20e6c09a815f02ba0b744e28383015a0f0c2fe865d18322f946018bef18221f24535465d89d61a0a2fec7430cf1174e2e98351068e01d47f9825f07aa404c3d683971ac617f45dd8b4d175e2ef45d692d7074e3d822fec0751ac606622e9c075059e145c1a8834704be358c7758bbb175e4b5c77e4517885a06e428b80a104ba33322e8c6cb0785155612f87df07a90d4623f835087b3137423d435186a212241a3807503723fcc1ec872f290a3ff43eb92150e9e1bac3fa85550732174c515831d0d6226722aac075037205641ec83470aaa01d22b9c4b9152d155690a872f091200a40dc825f282e06ec0bd831d0dd228c435882dd05360f0a1ecc075037205641ec444b81322eba1ecc351091201d412f8fb91f8a0f642e98d6326e50f6603a825f059a19f46b184891f8a3ee42e981bb0fbe0f541c282af137606e41a8834707b2116c25c90291df62d0c6bf43d981322af21a8c47f00ea06e421684890a2e0d1c1a890dd242a1ba43978489224a028c367856c86a301d424480b1068e117c12f8fc50376358c8f8809917f62ffc5598bf5295a4b221a3c3470d12516403a83511bf616c4216802905a2097c7dc94170376227c653817b19464f2416443478ae61a24a2c8075037210b47f983d90aaa4b6c041901104ba4f240bf85fd068e0f944e98a0308f60e6c0ac81350ba2112c16e45d18cba0f8e5fd8bfd16aa0f8c5fc4555885a0b4412f86630376519416443d980ea06e40ac85d100ea17f4041901102fe0f640bc945925b64f242b986890372179415b834713a6280c1cd815d1432113c228813502ba0b744d0844709761b2c2aa865d8d9a19722aacd7f0aa91b369b9882f083e260a2aac55517f519765db8bb9169a0f8c5da45fd821617462b9868928b201d4216802905a2097c7dc81bb02f64f2432e82c919461744518429784e20a5c1ca8a1705d5175e13880ad05b915ce03a8ff30bfa09742eb83e50d1251641a38ea9085a020c0dc860b04e21794a0b87db05960e6c1c282af27d60a7c511847b076a17242da84690a6a14943668bb718322f1c60e8c110c9e18bc2b946cd8b6a1a242f2927b0aa91a0e6068b5907c630222aacbf517fa15545aa45fd8bae1a2403a81b9085a3fcc168825f057e06ec0bd83e504e2122c23d844305b9175e7e280748ba72edc5d58bb3155a2ebc3cc8bb08adb1ed437389fe8a2f09c402380a113ea157a11cc15f02b208e416e450197762eac1a98ba8892b0f3c1c282ae88672ffc5f0835317a110b611b906087cb17545ab43e38f9a17c21a8c6812506174a1a3cca30b664bd213bce971c6e0aac77b4239915a0f0a03fd37700eb01d411c8ce30ada09dc11c807f00ea2edc57b8bb91776155c3e68baf0bd21fac79e8e1b11c249d4a30863126da0b2c5d68bbd174e50fc32791a917650c66331837301d24e7213bc0750472338c244807f059a51845db8af7155a4aec5dd8ba725120344824423980fe08e434080750b6226c44ec42398ada179403f868904720f9c5d78bb715ee2ee412887cd0ae209dc47288a1085a1204a3042398ada0c64240856d0632042c344807f0bca09dc11c431980fe287a13bcbb717722ec4128908c84732c6c58e8b150f9a19343389099122d01fe18c807519c601fc2da831907ca01d43698a651c09072e35e85a080ff0c6403a8ce300ea0f9418c807f0e36328c2e985b1059e276203fc56d00ea01fc51b93730a2e01d403f8a370ada4dcc2b6807500fe28dc18c81990da6299465185010bf901fe18c83e50ada01d403f83510df61cbc36682771dd6072c1898aa7068e08e47b7435180fe145a13bce031e7a3c441a88f3a80ff01d42b683e5063201fc77581cb26e63aa467b82711d5249ec2ea843314ca1f6c1e6892b0dd62d5a03fc0750ada0f9418c8ec100fe09dc754927b13a6042c24582d10d0611e41d885d684ef37c47718eff1d1201442d6803907da4c44444889301da3b7c40582d101020ac44338277062208e203fc1991dc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bbe4d892e08a7302a475941d583a614e2016c02d03a9197e1d990f68c2f197c37745118c2e1442529c56714a533e61da91f8858b18741624519815614624fbc27313ed27be4f78028946709bc5194cf79b3e4de2462c55d118927964f2937894ff13dc53f49638f96258a08ec23302390f1e1e38e70934f0b3c4d34a89869e2a22627cc150a52306a5ced0f7042a073c2e046a7977a2d343538bba96d7313c624852b16d517462e88ba1174a149c5ce4cf3a626335a66ec30124da3e6a66dcd7b1da9291611d82411489335e3d492e499ab3ffc6f54cc9875a0ea45de4caf873e2eb2653ca2704292d966178b650a5a30b2428c01710a1328611782ae97472e8c64ac16102a600c2646cdc525cd1a9e35986a68ba31744296852919ad073612c8213039a074c252495992b23ada630c61925d643a2300c601055d313694089d29813383c30c92ea95532d3c5d483a3179d27e633180e915510c1630c90e925a2020c97542c5858a4b42180c305060227e472e430186020bfc73743059d6e3b241828e5a95272a4c1cb4be3843212fa5e2c12d05cd2f067698c4d1ccd2e8e0e780ae9723017c43a45db9f4a0dcc2ed4a5994b23d347a34203840607dc2b04b83808606bc0444b7f84a62b72097c12f00612db612c8d7c90874b14421482389762cdc252414590460512517ca2f2275174e10085d296b30dac3014b4785ce1aa41cb47e98ede1de43f44b37a64a13122e8c5d119b52cbe6118c1b0a5a2d824dacc0117fe2f445fd92c116a924d612889b48ad324d42b445379b6a14dc2cc4b1d84c22cba58ac54109890a9610a900b05492af6355833b1c99083e11e8237041d2ade19b8339155328dca698244954f469c553911917152a9e1d6839f19192a5e61183ad16c129f665983ad171129ae76b8ed30e063b6a2edc5ef050a176c031847a94d31fd410c84bc93d327a42614a5d8c9e23d2529ccc50f8e1f3466e40e381c6294a3d4c7b10f5129267238942918704b42504283859e085c7cf8f9d02c2463414188c28b331ebc2cc46ef880e1bba3bac64f0c9a2f12102c5b1270507e610281f904891a9e1d68eda8a231dd43538510948b02bc4f64a37848a0e347ae4a35a30a308250fc17f09c626c63d789b0942f074c28e402588a60092175cfa305d605e40da49d993b23b52501c12f26f50bee6fc82fb1bcd0ba650182e9200e20fa501c3971ad608f4803808290c7218c13d49eb898227a610c895e93b3391478349d39da626ee78082fb1d5926c63da87bb151d269622989a1945a3e941b9499d9da62db477d492b9daa39740f28e2e91e73d0c71c48eb91e617e44af48ad82b24062451c2870a161d14450c287050a2cd4285801f0042269244fc3a3075e3232448c1f720411806310838b0c02128210ec25304390a5e14b8bae8e1f1f2c92e87cb0e1d046e23c811a90cf1cfc3c5484f8022091408d80e300611f9e05288ea8f33031c06089f48f0f1efc8924721824a1ff238dca490e3637642118dd28e3710942148e4e8da3074c7f446cd82de1902358c21308c6083a11cc38b047115b6374856c874f2d9c1d38c328d07356c6fb4679830e039c99346659a82369a32ed3eb08d119261208d788a472ea42918bde8bd72d741d78c1c8baf178c54845d382a607d400880308ba314ac6684523875e2d3a28bc52d112113ce76389e91d6d0ede1db8326885b26b43aa80d117890f8e5ff8b0109e62fda15ac2b51e690e6689e85ea870702bc50c8a4486a312240148a910f6a27fc31d8392868f116c3f042d589661f8214bcab3016e2d5211cc6210ea104565fe862f180101d68bf80748133142c6df4083825a0baa03fc5430e1501d6041834700ea06e412f8fb91f8a06ec0bd807f013226c45db8bb304722eec2758bab02be0b545d4409980ea06e40ac807f00ea3ee4041834703723fcc08a848901321cbc7fe87830fea0c7488f87e681330a5c041807f00ea23e43bb87d504be3f147dc83471fe6358c4b7809917fe2f845e882d586a63b0214bc07f00ea3f14041842d03723ee42448e93272e1be412f815f1fde0f0c1658481079e11742308453103a12ec33986650485045603f807504be06ec0bd8fb901060d1c0dc8029022a08e639794851ffa1f6c3c185b70f720abc11c86191445045608a829700ea097c3ea81bb02f6020c03f87770f0e00a41cd8fc5068e06e409a8ff305ba0b54896896f07c6026622e809885ab01d412f8d62852f0454041807f073601d412f81bb02f63f141a38d6308ba4e5c5548a68822b1a1404140ad97ca306c1a98bd880ff01d40dc8159010601d42aa825f20263a4c1ea87ad282e06ec0bd8169037210b403c8fc51f72189c7f9807f176e2eec5a68bab17662ef412686e109d614b432488a311ca0e5c14b88c705a2135c240927680ff01d412f8fb90aaa020c8098e93282e06e421680791ac601fc62382eb1f362f7c5a783af1da5020e03a90dd022a01d40dc8347015a1cbc96d87f501063ff47f994170fb60c7439886e905aa0e642e842d5a82e1b2c18e83c304e228c414d82dc822b0d441688347015a1cbc3658075068e02b4a42842d1fe63ee47fe87db04be1b4416481b90706505a056c5d306a201d40dc81351f723f140568bb717762ee45a68bab1766093408a8aad05962e9c327934b175d045627593b311ca) (ReplayFast.packedGroup 6 0x1c5e6e88716932702a4a6986211351248e4aa8b54913f360c51f8597010506f666181bc8f672aa45a98caf16991ade1678a928d4f23f487446a5855a37aa2c0c82f05b2109c4e6453792ca336a28cccf9132514561618a94871302a41c492091eb90c860968320810b043c085808502b2145481092988a2b1604042444d86be375c85a87af0d4a365c1ea444b8d9629421efcbaf07522d52042c10b01090e9e630857c87070e0c44f8b8b074a2dea1c1c3a718810c8604190070bf10216087808500e9097641782d90836260a11fd4791dad02160878487010902ae65b8522810b12245ac80ab08c21adc11f80ab010a057c1e582cf07a60dac244825d0b6e311c258863d143d0976313848909764a2c246825d06421134291432191fa2aa45a98b43175d097670589b50f1a1cd45fd8b5517fa51a45fc423f8156118405586b702ba057c12e8151010a0f2c16780dd06420f4c165836b06be069c0c68489090208fc1ef8383188e1dbc31e90cf0f6622cc9438b5308950e0e25d8cf304861ef429b838313790f7e70583df0a2a4a1c69843df8c4e12ec67982430a6e26d2055c6b7010a057c0ae8151079602ac0d3835f06d60b2c16783d304ba037419092b11f460f7c2558ff914e6364425b818d0912248c2918d5b152e332465b8bb709ea2d52226ccb70d4d0f7e0af808504ba0634244848108d235e49f5851914561e3c1c9892318ee30a2055c6b702ba057c12e8151026a0f2c16780dd06420f4c1b5835f034e113405584b706d60d3c2448481047e4a1c4dd83de889b02142448e0b015614d42a68aab14f502ae16780dd0596021412e848108d2113405584ba94f72d9c61f8c3b187229ec2f84b4394da2a0e5418423084a37d2541cded08523b9a539c7af0f6a490c87747238b6e1b2c391871d1925291e85282c9145a4c62491ce0b175e04547a58e1323423c6235bc36504ba06d40be83cb090e120489b834f09120dac16583d30d6e4a1c6f183de8a2b0a1c4518f3687bf3cb45ee8bd9169e0f7c5ea444d88d235e428c8fe10f664744036844c87d71ed43d68c64815702ac28a83ea914327d416e81b6908f2e5c5fd4085821e02123b0d21924221bcc7fc426d84da2d0a042c08500e91d2e1be8a832595021608580850b0305641e592e28a57169c2c042e98b4e1694786426d914237d420f8ef0847f0974244835f05960f4c1744085890e021453984b502ba11741e5870b021604040af84af02a20974244832116ca08fc491884704da28ac5ac852b1e060dac51a426d81521d8211fc23f145609b4054874a847f30b461584f5047d09b651580a9045e077c1c78b69148e09b45ef4a47948e3c0a5b4c4970c05291e1b58f2c92470214539815f02ba054425a84af02160f2c5b2810104ba117438582cf035e069c4ec8b6912461d2c51583f3089e2dac52389e296d70fcc22789e30a36163c74f8a1f12e51d2e8cd900905461d2c28d4b69891214ae05f836b16b232dc2954b6588ba1c2c7758b6513a63bec05f8847908e37a25b2c70b185e2d947c68f8f0ebe3d7a295ca6b0ba10ba62958d7305d122ce4598bd0968f2d1c1754afd855a38f2539c365021e42dc12e83cb1fea259c89b834f010a12241b58487250e2f045ee8bcd169e3cb45e8927317b128d65dd92d7175d273669e8f0891432bf4214841d1bdd1ade17590071905160638186b68a733bfc3818f0c8a570914096853888af259451a852b12a90fd64b284f50d890e0e9cb86f8810b12e4042810f037102fe5b48b6a810b0dac1b28085017d03f64b285d1230613bc6658b95198102fe2dd86db09120b2c1e984811e25021625984b9017e36fc1df81cf1fea041404240bf81fa1b2c12e945d096612b477d80bf1bb24a1a05fc4b909661b2c07e8efb04ba517489b80be81fb12b425c825d1baa043c12e945d091212e425684b30d961b5c70185810d8e03f422b80bf939a12e412e81b502f605e436b86c701fa3fd480b90b70faa0d7c25983f508ba29cc05f84810596103c22783cb11420e0c6a3878e88af374c3018f2d16ea31e473c81e51f0a115c7294e03896612b43a18de9889e146a2c0c25d28ba1b2c25984ad0972160477d92871bab3fe4a588dd5226d03f61af825d01fa0baa2c0c4890d961b5c5ac85811e5a2f7477e84f518c614a45b845818dae12e425686cb0d8e0974a2e835f0b0203f46e980d71bb33fe4a588dd58de6120490840fd84ba03f4041458186be097489b82eb1ba6035e2c080d6972f2fe42948b548b0313d42758dd481af035c2c08529172d37565c085291939374e8bc83cb1da536fe1df91fe9b3f2ef42968bb68a5714ac2968c109b1f2a443904d7d99922d3255ecee5067250621a6c02913f62af41a64d7b8f8e15c26bccd8f0a322cd215cd13d0571358e2d483e89ab7274c7d18bc09a8339ec7654133805200c409980c89a7702740754cb799920eac5b149978f7a265a63bcbad177a2eac1838bba96a70ea41ce8b5289db31dc2768c7e948b34ec5ee4a238aae156c2ae8cb68cc329149d5401d803a288c3304ba39f3a2e8a69dcad709d62b4a3a3c2af0bc61d1a1b8cf5f1e563d6c7a78f6706e23c5a698ce0d1e8e468478a4d09a42e0e4411e824292c308dc1208961036d05267af8f591c923d5c0a48e748267289c09949518f8a25424bfc35712fd)) (q (ReplayFast.packedGroup 6 0x47249c9817f008606da115c24b016e41b2111c3b103bd07e6326864f18a907560438d88839751d438687071e15068e0d18304810f118404341a3952e3182043c0870b6e16e401584c4810f043c03a401b810e042c23080870b7216dc08780750796085c00d84ba810f1a14043846108ca16342c382591b121f84245845306e6068c03583cb042e45c45d141a3879609643f0917102af28b424540878d0a0b442db85b908ca118403a865f0b1a131412c8087003e016c02f85610b8207dc16487b119f9021e0218157010d064611e81d114f5055e0d28156830f2adc0414183842e26745a641678fa216cc3b786390cea28340e54155820a141a093c64f269d03763e3864101ba4652084c8e70452423a07dd16f03460376114822304564572061c0d3129a11bc40740bd84ca462200dc0bd07a60f2c167801b04c6122409384b101ba12bc25581d51046329c1218589003e335c30d8468817b0f2c13180c3017a073c2a782148187006c1e582cf02a60374165826313da18cc0618163010a385c1b640c384c6006c1e582cf02a603744f6824503a607d40fc83d309121bac9d58a41095e12c49db82051d524162015c3cb0a721464015801b026a098c1a7808509120b3c5808bfd0f9a21f45fb8155021203ec0c380c310690556165802b010a2c0429c848917fa1f3409a834f10fa2fdc28c801b02aa059c3ab8127030636341b64155805612045fa84890a722f0c0428b0104a214645e88bfd02aa22d44e7865f037e073c5fc8bed021e0a7439e8baf16d638a41ce8d810322231229cc02b090e2fea28cc36702aa1f8428c808526b914660aa87e106ba00ac09a834f198505562f881630a8217c41b3848902aa07660ec87cd2571076660c87c9183505562f8831702aa1984165831b061a25ec29c8b5d13262fbc0ec8bb70bd61f5460485188a7317c41b386610a4a0d745798135069e021429c8aeb16a205bc4ed45398be20c5c1b386610a4a0d7438d8af312f606fc18d8135010a09345b38fd7126e239c15689130cda118429c497b8be20c5c1b3801b02aa1984186802b026a0d3c536897b15e72d845dd83af0a9a308a536cb5d13262fbc57985eb176d264e1d18bb692f7098c16780dd048a05a4292808513b62c0238dc08509122c2c60f8c1917ce13e4128897b270119862f8831b06ce0c5c0158135069e03b433084b5095636440878deb1db63a147d9805126a519860428b411da517c62a7801b04c602143304109810a03ec08e8108854b20141c789930c3a433a015c2a5095e12e425a87e10be2042c01545f1810a12249ae8a250fb64edc7a2942680570a9422e82cb00560f2c775402b854a12d43f08135069e02142448af717722e9c5db802b04a2193c1b0934b17750a9600d8263010a12242f8860306ce0a94330c10110690a96085834f026a12242f8860306c2151401582b706ce0f2c16782cb0036098c042871b144a0a94515820508a61982152cea90a9e0a9238dcd671dd60c143c945f187a6006c1318085021e04042f8836106ba20d47ba935d14d917c600d810f02161c6c08083cb1c160b2c09a8263069e02142f88367106a151401582ad0e4649fc30c8461054900ae042848915ee2ee45d58bb702de13dc01547238e36382c53682a719aa10a474e45f1810a29b4243935c8037121c00b804700860b2c1e58cc9160a006c1e9804b002a0214244935d144a0d8437582850be22f440b083df160e1ca49c384b70e4635fc08a8f68960f12240768ea9056e1c941508fa314562dac76d8d41040a35149a945f1810a005c023804305960f2c6648b0526ba289400d804b026a12246658b0915f62c2c3e6816115d60ea470585f10e4a4a2c5834ccb802e011c5828043009613dc5ec816116ba0ea47058ea9054228ac102927a99930b2c09a834f010a122457b8bb9174e2ebc3278487176e13dc128802b269605bc5dd83611755330e042848916022ff45f08bfb02de00aa224cb65055d006e00d8017002a1122582cb051dd532862e3800e94df454465047938f2629ba657c3cb2985320e3e785cb0c7a379263ac7b118e931e67d780f098cb023c03a4c4f8baa515217ec2af067220fa170c2fd05c130a62a688fc97ab154c10b416582ca19fc1b3860281170064010808a972f0d94047416586ca023c0b240eb80b603aa4d2c061170505960b286d7153e05942db868505a2122c2be835d1349101e20384e4972b092c4a84511898a1444260484f867a0a1a0b2c16508ba3cc20b2c68506ca2a7c229848b08c2117418b802905a20f44074837306ba0d9c03c8fa513422e545a08165097619e430b84db109d2e565368b7b97f62c045ff8be1126b1f2c49a4b75a8c228d49bc8e1a909f1124054884e96d733546e74b699f4a2cd411d93aa96cf2eac5dd8af7126a2eda421c5ef108503e604280f896cb18841504b599f3e402c40248298f4a20a25a9cbc5010607443a4889f072d1ade9cb857d0d6d2aae19a808285cb0b9440282e50c652a5e19b8a9695534b140c48a97871209122e8caf10ba213ec4b249ab936e4e5c4d54a95985631046188307186508e631d8239055d1a8e26c85dd0d461be2549c7b10f6e1e2a3cfc79f0e211bd61a286f5206d29ee66c82c8937b02a477982a293774b44a3e880487bf0f7c5e849b58bb2104a4d4cc4f16c1) (ReplayFast.packedGroup 6 0x2dc5dc47918f3e1d9a2fec3c914b9072e0e585fc8eeb0b1422443db87b6025c926471b93461b06227847a8d7f16a489046a5847a074c121463b8ee21dec285463985722922154ce6d0552395a31bc36105090ace1598ee8884326c4520405180a218dc38184208c6f10a43604421901221b2190c2ad0c12025c31b890928710b96030887885b70cec59a420f841e0b92159ce9105523b2a080c54d0de501c6087807102020d9c03a4263a5ee1252124cdb70c5e1f148324101821e040403a41f99b9e1a946fb4101805607e4165826300e21f6c244848102020d8419083cb0492257c5e84249805607e4165826300e21f6c244848102020d8419083cb0216043c042895f17522bec5ed8bd3179a1dd416d8249145638a422e92a90bca20942438bd884932f340b78bbf051a0b9487c8b4f10ba092438d91cd179e070c1598bd685b72efc5e980d90aba021457d83f725c6431c5a788b90492217ca2590f9037e07041468391179d07e6165826300e21f6c244848102020d8419083cb0216043c04280ed0e4a0b6c31c802b084207e4431863b09ee121c5db41f9810a07e451582e50d7e121c3c8862f183a13dc5874791810a12243c846bf8d7e148c48146bf847e32dc2148e1288432f445d78115180228ac1d582e515ea39da16dc6cb00e107e677580871acd049e015884c80e3121c1658489024e2f240938489183e049c2448c1903f24a2447088b111ca24a441382510f96049c0388481059612246028eaf218e0fdc4b1913d17cd07e6093808509122c2a093c071024e17a43e48481059602143ba91c11222245c4638929116e07e46018b09178e4abc95390c718162f941fb913c83f30b2c24087752382243442b808501da4d2c128937110c62be45818a8b269a2bfa093c0710902042c08782cb010a12240fc935d161a076460d8c0717762f2c12887eb1b024d3c470862710ae22c487c90c7051a10844174071859601c40429379024d01c616d8481059602145fd8bff0aae2fd45e18b0107920364128928911c2215c458907121f2431c146828f00e22fb43fb83b5037e403216dc48905b6252c61d86bf1955252e24482db12f625e416584f9022a049a16dc48102160b2c042848905b632c46298cad167232cc61f81f921020944645907d0a4a14b432f8b8885b702149ae8c0105962adc085808509122fec16d8bfd157e245c474894b25122bbc1dd933285b7021458f8af3157e244448b890f125223a448582db25122c92579c48917f92afe4988bc285b70eac16d4127810a122461d8b13187a309451a8251024d2ade042848918762c4c61e8e9b18492a2e085810f15162a561e980749517172401588ce94f74de437592648f3f1e543cf48c58b421cfc40e878e81cf08f446240df81be039a26ac0e909a911be1b2846e889b097c226449f8b22127a08ec23d023925065b289408d9b1eec366426f808a09ba536c063289d07563dd81d48de70ed4a0d44078de6101a043c489010d23ae17888ea85074cd414149e985e227a24f5c2f113d5298612c8b9c8ba7011c2e945f59ce617d224fc589093d28de3548a3690cf0b3c433486395ee0214556440190c61002353c23721a6038a1d3c39d2171068e3f382a082232a2c5e8408785960444043857c822304442a686a682230b2c30c904514c2447c2db857d074e1a8418781110345298688f85b70afa1de442642a79c7a3a741538ed6949b191439f8a8e84470eec11144e389c613842ee84108a0f095453040a9a08a48144e880a90676141a09cc0f51fa204e2523d1af135928ce193814f2055286e2a78a20941b11c490849018e1a066c4804a05859a0d7c8d54207821e081a4edc45106e525b6a388f0280db01b44b6499da14a28b49a48a468eb71d6c5cf41778a5a05da073c029046e090404e80e7192a1e1a356c6ad08f5264e54a8c3e8fbb1f7412d47e9807e47b20b3c5b702ce1fa24bdccb3196218bc61f4979810a12244bc8b12899709540db808500521e642654969810a00a43cc40a5814a0b145b28496926f021401485cf1435236e4e6898308320b62462c23b14c5213e1e58074909b098c1ea463b8056378c5d441878c76061a41ac30117b91d5e14585910ed91c8e9de8bda8e37092497646f18f6a1ebc285884e8d9b1ebc19c85f8841b1f6c1b0820c8ceb25cc3e98b168cc326c426f46498c921bc41a5450985ea045c2844641869e01d231cc5b727224b9453b8c4684df0184044413380be1cca097c05f04de01045c981051a4a06a40d885f1026604bc122461b87a22cd207cc0f919190536042814d1b8917c65028fa08bd7043c5cb4207949a25a208dc20702363ce22dcc0411c3221fc42687aa8b1b06b40d387868a732a3c4da4537984e30ac6178c2d157e1b345884519a2d217bc99b43d9858228ca182c7452535099646d88f081cb039464a41db9bfe37f43af8e0083ab09041ec401b8b0a161c2c4858d0b6216dc2dc86850036021c232826503aa11843228453153e122c1b984bb275a0c141e581da860b0dcc07483d307a2091466c8a2d148e268494587510a29076e25d93ad098a03a43318a9f213a208c26c840917060f4c1e882af0e5209140ed838f05ba0c145ba450787a20912237c35f04be020a182c7230a6d099604386850b0a01d40478453153e122c12f82d106e6))) (q (q (ReplayFast.packedGroup 6 0x372404d906b01191d9604985590ab612dc258919b108a3272366c093096e024c18a87f50aba15642ad85570962466c4228cc108fa32d235cc0612055025e6838d49012612e4259844f095a025c2ac85571b5e34bc9f38da8812f4fa445587f11a42025c9f18db88d33357404b8d508cff3aa46d046078cfe4d822d8c5b70ef218f43b785388b5711f464b440d84b20842027c55d0ab610341ff8cef009e0996021887883cf352425c8092823f12dc049409b8d32047c8f3408d88460232049c09b0b56024c68f81e71ad2099468a84a71a364f7c2278d1284cb026c2d582651a0635a42ac881f117e22a404d80930b56347c0f3844f27da344a132c09b012616ac68f81e71ad2099468a84b51b86346a2d5c45f03cd14be2ad8557032a107c44d840d8aba156c8aa4265895e079e0f3840d0a5e00e40498d691aba09946b2452f9ad2026c68880931b36103429741e7881a026c0498d6903ce34446cd852f9b324f7c22a8d9283cf10346ae8d59012635946b485af27e6079c46c88dd1066223c9f683e9082e35846748d5128763532132c5af04ca4fca206c09b012635a423184511a3e344468993ed115620cc3f888891096340c9fa93fa813735a420685ab013600f49f888f10eca223c46e93f30a5e36a42288db88a5f026c6b4840d0b561d942d8852f08a212ac697452f807a16ac478852f111d16c66b4840d013600f42d588f1111e23749f98d5d013604d41f38535162a15642ab8c108137026c6a4844f1aa1026e6b4840d0aba47ec45588dd27e616c46cc842f0162024c2ac8557150e153c29a854119a62e6465d847f0902026c62445b188b615748fd88ab0a5f23749f98d5c880b15742ad8404813718bc05b8ae6812f025c2ae855927c2026a206c093081a366c2278db3012e024c2068d9b1ad215742ac843711561fc446e93f51b7612bc69b809b094e371a206c0931ad216bc01e8dc10a5e1d946e48db30b623694a1d840d19fe36ec21293f68b63024c6b4855b0aae105c41e8889111e1fb4468805309fe33fc0c69074881b15742ac943b0baa11c467f840d084a169e24c8c988a631d4c2954093812611742328d691a9216bc3b28d0683cf156c2ab8703084613f49158d628127024c22e845308ca35a46898d931a5e502c44487ed03ce36740298cf500aa1b320f3c03d003636ac2978db10cfe4e0a049c45d08a611946b485590aae024c0f387748a5f156c2ab86b883cf35a4232845308ba14bc2d380930eca1fea04dc5590aae4f92049c55d0ab2155c6888d1308c2212c68d8889111e218441988dd013610dc21a85311a16024c30381e70546343c1b7837d05c23432297c76b1a22344c68e85b10cfe11844258d1b1112223c41988dd013614bc68587530af91dae2ac85570ed61dd66c98461109636bc3ba888e8ed71dac3fdc5590aae11849f494071b311dd60f294048ed716bc3b2d4cf27d11c7e2d7883d1d0e222c2bf87fa8d9b156c2ab85af007a23c4444888f106623449f48d8b1b563674383841709f91ae621186b9107914be2ac85570a5d106e24c8a1680a715742ad805308360ffa343c37d1bad098e14f8263100a163c2cb817d1a4d19ee7b68f331e49197604a80971d2918ce0e883b3042507f602081fd0f55068603d824f11ca239c4138815034208a41384601808233322b2c62f20f911264f2818287c743bc2f188c486c7388c1558e5686630ea409ec13d1cb905a621f8372822b2fec5298c0117fa2ffc1f18ab304a6112412c836317da0ecc2b28fd711ca239c5d78873122604546db907b1e822afc3d287a117a22fd43b2863101d21abc3828be10c6605a40b1833105a60c922b2c3b30a4a149c2b289e117f10d8e2248bfb07c62acc1298c0114a60d8c05886011af6462c2b7935d17f2149499c46018e722ffc5fe8bfb11c6242c51a83a50ed626142b286b307762f422b2c5250a4e273c5fc444987c62acc5fe8c0117f6248c8618bae87c72fec0428b0104a24d745fe8c0114a628d42b888e712260b2c55f436398022ff41b18bc321022eba1b1c2cb17f630041b1892304b22acc24580e917f6094c600836312461ce45fe89c1146a04541d2917d20ba2fe4292843f03a6285c8698373048a004424c83dd0826253c1f180c1272e39521b1c52d049a453c7e381f0869346ec32e430d959e319c5b88c5921963142138c24f21bd08e6a0b823906c61bb41868271069246641e1427184be1f6c0be903906c61edc13891128693097c3ed93b906c61d3c28582c32166224404c430d84be1f6c0be93b920720d8c1bf8349048a142c536427198961c8211cc17d04be46b2093d07709150296092830d0d9a049c39380a50892180424b872104720cdc59940a5824e187415f92cb014908e6393830d092e1c843a2830d024a1b345338721157a08e2093c30d024a1b341e8812707a61592093c337152e1f9c82282bd0eea1a1ca2040a58e4e0c3413880a506c20f440938bc50e3e0b422b2cfa314ce19ec2b240e185460a7c66c8017004e03841954829a69617a44144903816e0ea493748b9808a0b92431c7031ae9098613081b690bf10fc23d485d88b612fa426c125008e0c341954449a41e0aec00f86f1089105d60ba8b8e870b0aec1c283cd079e039c04c482580e20b42404ce411db60ab478642f385e60bfc72c479f96be) (ReplayFast.packedGroup 6 0x1dcc18a83b50f760bb4010812905120f2c1a5431584e6283a17ec77d0d420c4c1da877307ce0bf41768129062a1f943508313076a0bb41f3877d0ee60bf400c928d079a219403a43e78f0a16ec35083e704e6284ca6243e78d420c4c1da82ed004216ec3be877304e627f417e899100e90e862d98cde8513142c1444399877e095a1a6c2bd05390cb61a085df0516008425042578aa21a8412c87d507aa1bcc187910305d9059e7d793b281ab03543bc87830f02119410b825700560f5206ac76f010e10f4168876f0ef2021c1578783059e283a043c4530f021e0c2328f9d059e1a6c3b784090f7611ec2a592350f021e0c2328f9d042e0cb434d87bb059e1dbc31386cb0a96095c0438215039e102406a82c902ce12e4582810f25522ada196c4650d961e0c16785b70c7a26c43c0854b042e0c160ac8b40858f0afc97b400d83321a0c159800d05530aa472e425b834e069403a4231860a1992113c625151d000600085fc8443000441d41e780021fda0bac0011059054e00088f482470004477411f8efa1dcc157411b80ba40aa04cc2c70131044e4428edc820f25744d8409d8d961edc38e8489005202740838113047a08dc1208a21167e11fc166882082271a1422f84bd0c721f5c24484850226047c08d886929020b3430d411f8c721edc3eb8391046652041668b691a11046e3db80291fd20e641e8887082271edc3eb86fb091200a433387470bae43549548113188230ec61c8c331856149c1d08ed482274dac15983e911161d642f98f03047e3842083c71d1de63b8409185e2813b1edc38e8047096203e408e845504020274122847b0d0a03e40a987d704b612c4a138489008e1edc01480c1192a27ec03388d51dc22484083409d8d0a03e410087d704b6509c2448047023a1edc014809d01be28a464a896b00c623546c7834d020f28940cc89de8137378c0cc8ba8812f0b6c3558820811b061c4af403f83f6046a005c5d5138e507a000cd59012e002c01f8001084a156c2ab819509fe234444783ef0b5a02342328d64800333a400091f3011900060008d4c812f089c6a4409384be44da005c08d001605d400581e680a7082416785d28017024c00584b1011a042c0298ce5084a026c2ac855b0aae327c04b8ca48137014c67284250aba156c2d5805319ca1094005855d0ab211f42d340978932002a029c0011a56023402093928017002c690404f80c24caa005c04f0002156c2ab8d611a9a35542ea805319d200e4212809709fe13f40cd86fb001640c43f88d65111e0fc204bc5590ab6233446888bb111e12442bd83ee80a700046a6808d008e043c029805500c249841968029035611e46a5404f811a011c000804f1a9a01840838053134a0cb401481ab1141014e000808d020e1ae46a6404f99d2108c2d4855b0aae00e41f78889111e22ec46884ff0336002e04985590ab635546a184930136044c69f83150eca015a000c227011a00046ca8231114e1cec202804f1ada34a429782208003023422a811f00022264454800b082e37049f68daa80171fb4444800b113222a42ae855927fe15e421a400ba4a636ca000c08d08aa15742ac855b00a6101404b841707fe0ff400580010aee0fbc4448833086e33d40998d6e8463023423284551b364fb46c9422788be0232027c4051ada013c046841f044304cc677417588be34a208fc4650119025e0468cfb026635c2046c08d08a21f8404b408d9a0e047c04686991a41047e2a080978ab2155c04b811f1732157465d8d0709022b8c05b8c48812f14d404b8489023e341c2ae855708fe05d204bc09707ce024c1108231213a10fc2408469005216dc1f589ab225a146c11e85c10d3e284c23d840909321e8c113855b0aae3244a018ae1198e13547ee8c56881316dc3bc863d0bb21682118c221023e341c2ae8557171e02dc0388ade844308842ae85570902310a110c09707ce024c2ad8557091610fc2348c4507d642a208fc08d0126047c23f822108c2085c11891631b4108c60498221011a118410b87830736189c08f847f0d5e1e9c3d185590f36155c6678cd30ece24f44898db7189108862a7811f012e0f9c2ac855708d210fc608411f823e15642ab855d1976074c04684510819047e2ac85570aba32ec0e98a230a7a5072046c221023e023404984b70962146c28e87b504764564511847f07d615ca110c11f011a024c2ae85590ab6155c53c84b1198232ec240847f0ae6333c2db822128da057c7fc94b10e321b6c3dd84090b61088604985590aae2b8c258855b198221146448ca50aba32ec5a2807b04623344a138409205633a208fc093096e1f82046c11f026a024c357855904421e6c2ab84b1088a21143f0808d08e2509ca5884df09c21ed411d851f191233445a2860f09f63292046c11f011a1f84223c071091511163f085590ab6155c511843f198102360468483090a10fc511408d890a122401480930962047c2ae85590aae11fc65d895d011a16cc22285d50cc102362ab855d08fe024c258811f0ab232ec8cd8c8f088e25744228c871936122456f80290cce114c36680971a0e02342d68ff7111a227431a876b143e108459e804300f64024676476b812615742ab92a50d9e1b546378cbd060e32fa241c55d0ab2156c2ab8cc1090632d2046cd07012e00f46dd8d871b82)) (q (ReplayFast.packedGroup 6 0x115c07e8f6089234a1c7af40798ec209ba018c2cf204602840fa820113ee00c451f82bd00f1120e1938a430e5e20d223ccf5f083a3d3a23ac10f02f6023a21eca2b12e50e0e72e8eb705ea3a920bdcfe3282e05ec682825f043e2004358838286173b5c57e8f0882f715547f180850916097c1ea87b102f606ec021830b07df0fbc43c430b861611440a0825f0aaa3f8c042848b282e11c41ea87af22760e0e943843c82f73f8c2aa808509160b3c0ae89f5088605ec0bf82410aaa3f8c042848b04be0f543d8847b082616442c281a50616505c4c782cf143215f423c817f02fa057c2b98cdd13890c2e7f18555010a122c12f83d50f621eb4a0b898f059e118c22f846508aa120c248823b048205ec0bf81a50f32148423a860b070610f407e83e519ee0c2c705449184be120c04281bb02060fbc2488dc500610fbe03083ee892303045044483802e180223cd105087911d604284451a9510f6a0b855500ea180c1c1825f07aa1ec47f1898f010a0b4443f915b091603a421e809702d211ec012844f14b2394474780bf08ae0ab47c8443d810a1554a0b838300ea097c1ea87af00ce21fc8ad8603131e4e4c8e48043272e3bac21e8a351ec11116245844308f510f63018efd11e62552071c0e30d810e0e21e8383010a01d443f829722b6392221ec25f07aa1ebc7f1941700ce4a1a1c1c43d26ee097ca0b8555087a3f8c4c78383010a31045a68c3f158a30ec61e8a35088a14b47de875f275d0e0e042887f282e155421e825f1fc6263c16782d10706456c4b084750ac2200451986d90d6e4a1c775447582be087a21ed417131e10f421b444592e6057c492443d84be0f543d785551fc6505c4c78445010a019c21e444598d22dc41d78c2a887b300435983ad170a2a945c08923170e13ac9d7443794fa2f72033c17f00ce139221ac52d133510b61bb8d0480a310a40284237a02608dc7f19283040a00921bdc76f06f5108615d882485bb029c16e4417903a41143f385c1057e348a206c1a7035a068a089c6cb022505a60b4848a8817081c03a4409a0ea01d2202c17f21e90ffe7f486bc876f1f3c16b436386c639b2190c2af07021ff2046c2f1011a0c02086d1ef008a01842838a27021a09ba134c31124d904e61f587790f72102206bc253027102be057845f1c5902be13484a708ba3b1c2278269095a3b2472d8ec31d7a1d741908eb7089e02c44c38ec3040e3b1413484ad021e2e44014845d008a1cbc0e58ec120ea050410f8b89174a26dc20e854720523aec5d090b500c2035c24d849d124a00c41db8237015e2f744998b3084d3396c05882690966261c22784b3021e023c0c68ebd00763afc76181190d6a50b2134c3ff021e2e441038ec908b6113c75f8ec31d8a3a0c75e826919410ffe22e8ec687fb1064a3b43f185864da21bdc779055d0d4612c86328693175435e885f1fd100e601e80391b9d0a6e2cb823b048227b43b6829b072d021e87780870b310cae3b8877b055d099e0e0828f04cd030e0b8824f00f6030a14ac4eb27650a1e3e2828712521e44388893d0f4a19a2143c7c5122224eca14421f84660a520e6c08500521bbc2ea8a2e81932d3c5d48aaf17b62f7c2c98bd6813b097c0be87e281372384473887b102a44d41bd409793b6122a034cc2317d60d4c5ef4067810a00a40bf8fc31ff206dc030887f043d013e63c92c8801b013c03386d3001a1a2402784630cfa29dc1e5836b0d9e0272033c07509124354032c08f0b721552027c46308be00343eb8489005219f40278041011e21fc39980c913ea267c02d82550abe091435284c2809f01d4006845f08c6115424286890cfa1a143eb84890052013c46a836716b60f2c2de80650ada0d443a3883f25521c2c5e88bf917f6300429389d880cb1a1416687d701420d246c1894106b6165c3758822809f118c23f86890cfa1f5c3428489059a18dc1e5804f0de20d9c5ad83d1167e019c38582af13a20a1c04b8a370b161b42031c4bb0f7a208a027c0631a7500fe3e58a4680470d7470b400d809e1b4c22f847f0fae0fc4231802307fe026c0328069003e1224014800d167e174c79c81cd0979003624483ff23e6117c23f93d70656008c3eb83f10d0a00a4367936b13fa1b2c38e8463090a026c0348021003e00541a7840b14822a4477084b1247e4b1459f81e1141600fc0068de30a6d026e3eb83fd2416104420785850b1e1f5c39486850da612240149481059a0f2c1b58a691b06026c258804701f2030421043ff88fe01d49308404809f11fc1ff4023804611fc242848907ee02c41668ab317f62fd45e1842d20f2431a011c47f08c6117c027802306560dac202d215291a01d2195c72524c201d2011c47f091200a469c85f724c2482ca0f930b00ea005401086eb06d2131450580230655013e23f804f07ff1a2469c404f88be122402780750e4a2a0a1fec7b50dd626d21f8c7b90d3e195c46543ef80b611ea1f4cfa1023623fc81543e790ba13020bbc95702ee2b942948ae886eb11d4075434d8b5e23c21a5c2c70ffa009c1a6812c868702848ad431986320b4219cccaf27150c56244882485fb0a34313897485db0c3c54b8f2e8513353c74541839dd6060a094c31306ea04a408f834306721a84189928d05120bf4086807485130c4c3c283b5264504a63be86a10626) (ReplayFast.packedGroup 6 0x3762448abb03e60372078c2cd179503761a78b0d01ba0c145ff84f705fd0376586848919e2023c5ff834f1576093c5dd80f1090a306c9ae81a101ba15ac6118525059a190c1df897703f225ac34140f1961a2ffc2448abb17762d8405b8cf1090a306c9ae80dd01e2308c40988110dae209c418890317b90c162428c1a85ff0bfc2448cf117fe2aec12787df090a306c0d080dd0ad6308c4d4864305ad0bfe2448cf117fe2aec2428c1b01ba308c0e6c643067105860b08489157612140f9854f04b207343ef8bf304b22eec1ea836d059a385c5e58b41051e3c748dd8b5883e72eec4eb8159129e0bfc1cd8a1b100e2fcc1ce81f317b90bfe4eb894f04aa05642a780ed1776282c0db887f0fbe4e3c1e58351013a0b345ee8a1b003e2fcc14e89e91e5e2fa478d8bca85ab11fc60342b9a6ba076460d918711ce205414d807b127209c4058822914fe04d4971429b96162c342f48b0084e72c2c55c807b17f909be9ec8bd084d715849114267875e0934296862f0aca1e8485642078faa33e47e5878a83ef18441cc8dbc839b07dc24481cb90ca213a0d6c0a1009106960d287d5077e03542cc87a92946288420b82c8834b1f541df90ef18ea085c51082310591053e36b816307820c920a6c0c1118209540fa814d126d046e30e8621092d043e17b8e2a803b1b2400e40a78fb6043c047932f0d120adc087808f0916046c86a810f0052328c39681c7085a5234053847a82371a24087848b1d52023c045820700521b3c39283a114621b2c97a9383039a10b423d834908a210fc2688701070e505a086c6e90bee195201cc1a7035a091201ac0391bda00d471840a7889e114421f88228077029c0a740058f9e172c1574003834a046a000ce7f0572357c08b8f9900de001400186fb05aa3ff4397826b095a1b2c259826f05fe00ec71d81cb0bf60a6c227851b1c6a141421d88af1156229c3fc87f10eb214cc1fd84931c5615fc3498697098e13241398267021e2e440868061243226d4713847d0f821d8c2f68177294e000217fcd5f022e117414d82d51abe045c7cc82b90e5e12cc7348e23095a09bc002844f1cc6182428291e311561fc424984c91172099a16acd5f022e081c7cc42b99f32043c86a8f9881c700a4071848a854b1f3c2e582d6853738fc01d8e6c84df399401d8e3684d739ac01d8e3c84cf38cc01d8e608397357c22e81179c6200ec72f40b98b8a1afa035c85710f6099a01ec6590cae4b1a016ce2d12b234b4342802d08ba3ae41eb829b1c5a3a34761809508a63af430981171d7e12c476485af281622244198439238e11ac281803d00d616442cf8e93190640c2035c4b11d1a09ac910806b1d461a4442085bf20620f3c0e3406b862209a415c916900d6482a01ecec11d7a3a34a0588891066471c28180950c2610e4235888f123e224c40685af007a3b140e5842304de488426393fd0ace14a405c848a84df1a342988e92822f00f451d8833111223c41a685a905aa3b22016cd2d08ba34b4342829b054a0fac2db8da10f06114c30a826f130e3ae472d8ea3022e0bfc178802d09790bfe3f485a905ab19fc762402d8f060fac94b802c854b0a6c262402d9b42165c866858f0f0616dc1e783cd19261bac252802d228a0f0a05cc0ed0cba02e214dc4611a5909be1898d5314d2100ca4041498f8e052403880fd155909863ef82cd0b92146211ac2cb104905260a4818383060c54556418385962ab20a4c7c709ee01ec94e89391292238447380b1169a21ec40a8271044a08a453f813505ea0bfc467918f175903f627b81a125390226474918a80b707048a040558bde0f2c1e983d106760cf419a8055104a12141af83612636066202ac2bb054a28fa00fc01f008a21e407e805508be01c404781b10ac212b445c94b110fe2e4404585bb096612e410b89a305aa0b3c245867d0d16016c38e92871da5016e2eb874703bd015600f805500e2007c45c80fd08ba01141679075132221fc4fa81b100b60d1c245867d0d1629441f3845f08b602343de92e30306022412193ab08de0c945ee83f51da9022622e80fd068e116c22f818307ce0fcc245868b0cfa113c5c888b913460b3c24c8747011215b421e4089803e03f41a3848b059e116c227867320ea06c4022887f13ea0b34402401f821e03f44d1801f0e5e113c22f84b9015e397425984ad19c608d4a5487d9203e4c84044814905ea3ca2044c0fd1346007c39784b9015e39740cb8045096608d4a54808900be12b41378ce30fb2407c990837108be085c717838303ca2bb211ac0fd1346007c39784ad1ffa12cc227851b0972117c10b86cb09164854a468ed31dae3b544b2841d1d99007e22e8235096a12e438580fd1346290c2578045059e264400f806113ba301c6118c0f17fe0fe47aa8f530eba3d3a11ac0fd1346011411a80610906043c2568761011108d6022845d01fa268c24185bb095a12cc11a887900ba3b4c943848704c2023a11ac2cf13ba007c16784e709c6137c33082350f6a43bc8e8829b063d03f602280fd089e0fba07ec45d059e0fcc509931708e6116c24f847d0902117c32d865708ee1ec43dd8491097212bca07851309be115c7b38f61060a03f222bc4af097211e422b8159011d11e67b58f4f1ebe11e44318f5a8923116c3dd92e3040e023c89d94170922)))) (q (q (q (ReplayFast.packedGroup 6 0x238443d854d11f22f6c01f815904aa23dc5f894c308b20d7c5dc8c1317ce0e748a1403f81fa2c2c038917f00d630645fe84f511f22f6c55c81d9230e239c40a88e31062094c5af825f04022ee43cf8ce1007e013c3aa8c13044a01bc602911503d608ec09a81b484030ea45dc4121824201aa07ed17f183207645fe8071157203f449c83090f3d07d632687cd119100f6173803d1789070e147915a833b029c397418f83da46aa0b8c0432446080c20a41578fb64b62093c68905e9047e16f872f00d5044e2a6863d21dd043e2ca83bd06ce153422582370225042e2a780ef86a2004432f40ed80de013a06fc54f06a10366598818f021d030e158898b141e047a05ac35700d501ce12c81d3139e004410940138a6a15345da8b4d177a060c06c8bb30e6e2edc3e381c3049a26bc2928baf09d215bc28688e511c210bc46388d321d6123c0618af701be15a405a80b3175e2edc2b788e7102a13a421788e5118e037c07a80730ad203b4009846b07c2122c1668ba6802726bc4d98013115e2ec41ed843908fe18344e48bb881bf08a406880d3174e2ec41b983f709ae42f436f8bab047201aa061c24d0f8e15bc47088d321d6123c473881511c6242c472882703861cdc28684e9127205c4061827100f602d4067819d07b6078c8a640d9976e149422880d9049a1f1c2b788e7102a060c07680f500de238446990eb091a1f1c12680df28c201ac12f9137026a057c9988ba881b303bc5d880d301b22ab41658ba681df09343e3856f11c2234c875848d090211fc5568bb9175e03445d3837307ee037c0358a3509ea10ac7de93af01de1d7c71240df975e2ab4a368c6515ee0d3c07e4053810a1632018cb2915da14b459540118216030410482cf0ba6014c22f820b0fba00c4008820103ea05640aa92a902b204d41a7816306da44f40358bfb1602467c5fb40538062030410081f502b20824167820b008e1f840b1836d091627ec06f82448063082c8c9800d00a600c424540538182014a018c45506e62092008c6890182011c10081f50416055c301811b0e4e011c22a80c1041207d41008031045e4114008847b024d055e41283d90fc2055a181cc4d17510bfe386806a85ef032c112894505910bd60538602842b08f416285f904290b8e238846885bf2d245448ec0803b1f3c00e40c5859e031202dc39f00b5030e27880c281ff03fc1ba42db8f5e0cb216ac23b05b502a630c80a8857f04147e441f7877207da08bcd5f022d0ae636583b6854703541cc40e78466039a147c1050be1072e11e81ca823b011c08e428180e2435201ec4890079093e46f88ea846b18f4526421d8b52484a10ac9bb048907ce64288c283db05f437a41cf820a16e20e5c233071106961718344834317e41a08320831f0bdc1818e58821f39bc75a82f5166103963b6832481bb15d46964089879638b40878e4080d701ac60d80890a922d82044c06b183602242428c1e811301ac60d854718462eec243847d157652d4603406b977602242b3806b165e308c5b080dd183e122455d8059843a453c112805911c503760358c2301122d841338bba80d72eec06e856700d6307c0448b61049a039429289a90ce6254c84e842f180e058455d8085168252dc31386f282c302dc84880f1a0f21d52072c06b183e02245b080711576425405b83a9120e2f7447c8cf1161903763ea854d01122d845f98bbb00d6307c2b389d701ba26a43a1909700e22aec8658bcb01ca301c88a843f0cc603a423d823329a6146c2ec81070d462eec0448b61157602dc2b3806b03b2275c5ff893901e20d7c58640f18faa0f5452f89f318ca12c44ad81b281cb01ac60f808916c22eec8658bcb016e1f542b3854d01ba26a43a1909703820f1412689d701a60b7c3aa82210c4e203c40a8fe10f1222c44738a0f1b5a4ecc08f84cf020e303a06ec08916c22eec1d1806b183e425411a8aba818b2a4c3638ce680d7122455d808916c22eec05b824d0ace11fc60380d30eaa204440a883111ce01ac60a89a928ce070c670856b0f3a08840f683a9031e2f7447c8b0c80d7122455d808916c22eec05b847f180e1d5440780d30c861f443a1853b0f1e0e6c3798bf300d603c2044cbbb018a307c24480dd0fbe2aec16685c917962fcc1478089016245d416a4089818a307c06e94c31eca0e6c3ef85c917e64ed412c82cd1796153c2448abb04a6308c04481610421022639c8bbb037e074c8728c1501122202062c1a11846530c1df80e5018a00ac5ea40e58342308c1df8553010e530c3ea87cd0cce09645dd89d705a2072c0e781d1034a2f540f98a2b0c8a03543c680e50e7d07ce15f82a30e820aba0d2c2d10aa6021c4eb80c703ea289c0d282c305020abc39f86450daa4e2a0e5c9d7042a084c06380c1145204d41a789d7048a00e44f68b0d10fa303a0d0c259177618bc0d08bcb05962aec12981cb049e4a645dd81d103e5093e1298bbb0c5e275c05880c701821e644a88c0701d2287412281f397e6074c1d2917d1829072e0d08bcb05962aec3e68b0d039602c449c8bfe839706845e582cb15762eec31786670ace072c7de909b07360ae45ff41cb84b214942938c1503a6273c86981ca83432eec317908112622fcc48b81d1076623a40d08abb010a22d4586852504a23f5a0d0c64f106e272405885250cbd) (ReplayFast.packedGroup 6 0x13401080f30e2a24b447480ff25922f9207fc02106d601ac1a786e126520dac03586e101fe249c437801906be097c1a7808501760b4c02b9133011644dc60540bb809a0f2c1b580ba81e70214912817f226e022c9c9805701e503fe1b5806b009a00643578365002a0f2c3ef835f04be0d3c0428de10e2a13bc0108c0b183a1b540bf913725e6022c9c985f901e74f4c845823e8043013400c83cb06d6008405dd459047d013601380190d5e0b341b2835f06d60d3c0428bdd17a22abc5e68bbf0dc203449948bd9009a24b438887c30fa62f7a026c085155e15245a7824b016e03ca013c485009900861af80850052015c013802102f2022c58e404d80320d94166835f04be021402680571e5e11fc963404d84be00641b2836b009a0b341af83cb002a2ea405d8085175247440da8de3272627943da90cf18ed02ee120817f1e5e25cc6f1404d809a0d7c166809188fe277a026c085003200541e5825f02fe44dc014887f27261e5c4ee93d30f7618fc25490ee803300642428365059a0f2c3ef835f06d6097c04880bb216e44dc026867708fe023445940bb84be0dac1af836507960054242809100320b343ef8085035221fc04587ab27262c1411e820d0cee17d404689c4812302ec5d4895f178208644b994b1117244da026ceeb226e4a1a00cc48506ca005416683cb0fbe0d7c1b5825f010a00640e18dc51472024489b8b4712be2ea44e284650331006604280290f322dbc3d5939303fa08f40e88b53100a257c5d4801908ce131200cc0c1005206644e28797098a1ed43dd845507e6089a00bc36b28b100561e5836506be0dac12f8017003201340d781a9008201141078015017727ac5d440158d0a0daca2c804d0082011407f8a8704be0dac1af83650fbe0f2c0268017059a06bc0d480410032083c10a82250cfa11fc1b2836b1e6e00641af8057008a021402081a9035e005400b825f261a104450081bf0176412c1c98b4d0f6a1cd489d8255185630fc6188c25158a30dc61a823f1bc61c24068824b0ca20f1a12ac0fd14b102ee3dc80bb0df20abc4348750817752c405d84a916da077a07fc36b06be0d941e580170032015c10a822504aa3cdc33e825f06d60d7c1b283cb002e00641668015009a06bc0d48041008a083c3ef80ff141a28042288b6d20e6112425e87b51ad6280a12ac04d008a01040d78017002a0b341e592eb01fe28042288b6d140612f2112c58f0b0e165c8e8874113fe11446e54215859a1f7c10a420f859a1f7c582820f0d0a28ac10ac22f16ca0a84157811323a1083e342820d9456202411782a1042a4f3c0468bdd0e060c2a026c04d018e45fc12f815d226e0b341af801907960d941b58ff5216e227c5a38971250e082e3d98ed2809b0574026420981fa3b52101c8051b0a068a100c2cd0fbe0d7c12f8a0505aa2dbc45141eba3923fcc5ab41d994260092090c1050685035e069864d01ad043e22a847a8113022471740fd8a4602ac6be40ed81da00fc1e5848918c903b62a2803f04b21f5c29f8f65059a0034076820f16b212dc2a880cb01fa3bac34493b7144903f63eb86810cee43a430c8e9f14ce433a076c03f0a8a1a14006938d1456032e5db8af717522ef40a48bae80b709641a88011201500f601e883e807f45fc60c8071157200fc610805b00b22ee202dc0cb16be016c035917f18320eec07e8b0b01da0d7449a8be681db03b48bf8c1901fa2c2c02d812081fb03b45af82590196058c02d806b22fe30641b28925181a13ac76040ed81962d7c1dd80fd04b2058c02d806b22fe30640388ab9069e043c5858925181a13ac07681b8821f01c40658b5f077603f40b18bb900b601ac01f8c2122fe306455c84f906aa2f9c3188bf1074a39740c9804e81fb032c5af80b12665032e5af805b00d62f6c065835706a62c2c5f381590139032e5dc803f18422f6c1d5805b00d61acc8bf8c1900e22ae412980cb161613e44bf852718262a3456e8be710a63032065c03f18422f6c5af805b00d605642a7809d06a22f9c1838bf080b745fc038805b044a032a02dc07122fe016c065c48b00e22ae48bf8c19007e30845dc805916be153c01f8c2100e22ae48bf8c1904a62ff406580f5102a239c8c58d7b182613a4606843f0835032e03889ef00de282c139405b807e2ee40388ab922fe3064610805916be016c2a7822901a2034c5e48c050cc6032c2938c13213a10fc86d816917e2285c39a8bfd07ee123424c8c0d214a13a4269888305ed032e0388ab901a630140688bc90cc6032c01f8bb922fe3064610805916be016c2a787c704a615bc470887b04b203f460981d3213a10fc86d824502d22fc450b873509b6429417b40fda2fe306401f8c210f8e01c455c82530ade238c48588e111a621ec0698c0501a22f2402c8b5f0a9e27bc39b917d214641a43b4842f091a1abc1b980fd0cbe2fc417e90b881fb153c060845f0ba6130a02cc52d00b1016e61083ab0e4500fe038803f021e2f6c365854d11fa2fc45dc839d00b620e41df8273011e37aa02dc03f0d96153447e8bf116be07040878bdb17720e748bf8c1900e22ae44f7805b0a52304c152886b06f209cc115405b80e22ae43cf8b5f17720e7412990891f7e20c444088e3041a15bc5f3879500b500fe07e8b0b22fe07640358c1900e22ae45fe84f5230e)) (q (ReplayFast.packedGroup 6 0x71438281e8815f01940168689040e083c0578a74841f085475c80af841e02bc25c819c842b081c34486851d8a18141c28c5f0cce281a107c6850c0a080c244887f08fe1a2c166825f04c603ac07382a11002259c6c2420da91a4852103c48910fe1a14696860522a2018423f868b1509081634289cd0d0a199c16c898307fa0602101c489011d08064e69373083a260a0d4c1a9064d07f616c8423139906e61e9836506be17e20b8c31b0151040e08183e880cb1224032416f89120054047410382b2000c081915a824b05640b840e395b62b5c2938ad4810b0e0c1798e5b05f23a8a025c36b00950176205816e8097012c22d94a9010a122c227805d09720214014872f0b6a12bc1bb946d04021ab202ec085036e06e402e887480970dac0fe81250096116ca548085097212bc3978ca328da038c100c5d503d507f622d81fd22260804101836917c5080e0db81b90e5e328c0bf94150e35080688986d31e5d07f6042823d216e01143d541db808a09aa0e6c19b17f5071e382806a837b2edc3178c1c836b1b4c52741a986464a54675874a834f140c9a885170a522d8a0d1c68f1501066e2f4806a8303272c74540ab80f602aa0bcc46d095e51aa0b7c4b90e5d056e2768b2a814302840ad4165851e49420adc27f16ca0f4c157411b879600aa04ac0950fe60a42070cf51282e0afa064c9951d8d029619383230762470a03bc043035602149c9815928ba01dc1da807302d20b42002c7cf000901de0d581af202501ce04587ab10fe077a015c03106c200ac084815b13d602240ad8109037a01c4a0b907506ce0d8401586fb04de130410c80a50d0607e408d8da706de379c6fc8ddb05c201dc03940a586c20d9c015810902b6505c038826f069e30ac6138b1102de1a245dc8855162a30b2039d1b103b6166a031c44108f500ae0158031a82e1022015c02b08c600ac2a0802b021212ac0ad8fcd282e0d9c42886890056042403890750112056c0098a2b03f23bac08d80a501c2081ca0c80fd019238bc6a08425052d00ae344817900c60424044870b0fb600ac02d807307fe17fa015c06302b6505c1b38109166e05dc044846906c212ec10c9075082a313c01587e101121c2c09a848b02ca00c20bcd41700c60d9c084815b166e05dc1b084bb04321f84044870b20ea04d416785850b1201c424581651046060433c846908e2110c64a80318062276493d896482ef00449734165811201cc21f92e708d1018e084815b0fb63f8c6fd83d5038e08cc344848b14ca328c8508062806309bc6f980310d8a25940bb875b0f9a02aa0adc45b0fc201c42278689091620947a28372810709a46828082827b20bc9b9819b1a59042609388d700e903fe3268fc1214d03961ae80e4800b328c3968a65000a40a2076c6f3076a022480940ab84a61fac0848a7e8153004402980f8811345fc07f8685015601c401482d101520f4c1e883cb05820b0c0b284650916061c22e8453004a13542ed85e10dee0cec1af8361046a03b4122808f1d26056c09e8b6b054e09bc4918d410752109c14b8088827b023ca308a351be904e60c3823e81ff01c434283cb08ca1184168845d091628b453086190cc6114c1b983d302ca00a400d857d027223f43c680e10a2103ce6128c3b16262b1462080d104a241246bd40ed86f62e3206ac36701d902ee03089b481571a0403892830c0608143c984970e8a22f418c848a80db03543d4404d875a04f200ec01d26c24a0c3748a5b046d007631e802905a21f3c00e85cb0e5500763b7801c804f530c013802107a20d8416883bf0a96154c245846508a618f48b889a0804f1b2c19c40218d96073200bc17f16dd0056342801902b2097c04281a70f0e06bc1b283cb06be0dac010801528b21fd425c8a2b002e383c5d787b31c15005e25c8baf01fa382a00ac01902b20d9412f8085034e1e1c1e5802114562d340d7835f06d6005c00a8fa504022ea41368c3f18820eb4535401586ca005400c815904be02140d38787079600845158017009a0dac1af87df035e009c0148ba901563e8c89f812514ce08643a49107168e195c465806c8157274c0358baf0e0610a417d8e14809b0d9400c815904be02140d387870796008451581af06be0dac5d4804d19f21c2c89f84b513a637d46a08425175d01365d4806b01fa4ad45de40278b1e161c2cb88671f462ea41168c76804300640ac825f010a069c3c381af06ca0b341e587df06be0dac20688050b2e4f3c1ad8fa314e6474401380ab00423b5a013cba913a601ac5d7917f09ea2eda010ceeb03f2202421493d08033097c01080270796199c3428019033228ac02681b5140a117c14482b30b8e108c10e404d86d605fc8bf928680331a1433e825f06be0d9400c804d004217940138015059a0f2c3ef836b13a202ec11d817f147e3bac242928681771ee40428029036a068c10187e72726161c8e889dd09520f8a026c08500ae3cbc04590b68043008400c835f06d60d3c026806b17c21b840428ab3059a2f0c357825f17f6094c3e58711125a205c05d9287226e01bc7d340bb80d62fec0428ab304a62f8437086af0e1d01361b5806b009a0064357801507960d7c12f834f010a008407987150176249c169805710de022c07f8ab1226644dc55a40ff80321abc1a7836b00d6097c1af83cb002a) (ReplayFast.packedGroup 6 0x8c03a80230912319401e86cb0d0a042401182cd079a0ed41de839b0042098c03285011d82010c02dc9250962057417294b0808700f43658674804700f4166802307960f4436b8685004228ac02187d100b6044c287405ba08a0a7c0c392ea8087194c16382c505da4baa011c685079603141e883cb002a1224a30808f00b6019c02c803d004201cc5a68023065612dc2a18a7b1bbd008e01e801500b6019c02c83cb07a21a141668073169a1bcc6e587430046517402140738daa008424480290d0a154412b8dcb05061cfa033c6cb0079016e36b803d8d1200f2021cbad00d62ed45db8ba903de2eca01ec05b002a530c12f868519f21f442448075007a010c16b807280cb03749b982ff139900f602d80150d0a33e403a88f904be1f4404e803d01b200045d4405b80b6191c3428a510d0a1f4416b8cf909120f341e583bf00ea407c7d081df03b5016e33e86850c3e0b343428cf900421f443908203109e34644d38d4700fe0b343428075109e0db45158023060500862a6802080ab0afc03a40218d0a008438581cf00ea1a1401083cb0e150086244805510fe0084928405580ea016c22f805480b7008424481c280ab1b5402a4059802a0db202ac3cb0d1211fc01082cd00aa4f5c2448b3f050a4aa401640558dae1a2400687d10d0a31d43dc8dcb0e8a11fc010848900520f8c59f8dc5081e48fc00a8d3306d9008616680210546042423f94c308be053c00a816f06da00b442192a8805b12145d78055005a0d3c12f817d000206ea02ac071005a0d3c632405180e22acc5aa8bfb00b22eba016c065005a0054028402d805a01940388c6500ce01541e582cd0046153c02d405598ca023c3ef897d0d0a2d046f8826f079601541d5839d180207dc5f6405586521a143338f63059a1a247b085a500f2015477540799ec204fc78a406780ce30ea016c0650fbe25f4038802106c208e40168261059a518493280f280cb019411c8078805b0d84006802d0dda1f7c166867d0e9e12546a3838b0c5501e60328361081101965fd8b5500e22acc032935d00ca019c05b824d00f22ce496488e7102a43c41668b2280f301ac94488e7102a43c41668bc280cf01c45629379162630fca3087cb01f50196038801504be15541668065175e097c0be8015000200b43c381b280cb05f41c28687100901460be8009115900de2a7909f0b72282a012c25f0dd6019a00fc6a100e20d7c990808b05d5003e342847d0049002e005845d1db1002e769801f1bd60144768800f083e10a422f8ecd1dae38bc9ba844f08b61bec0058ecf1daa11ac8fd88ab0212247c0d18eda801f003c25980511da2003c25c8e5d02323b4c00f8deb032a00dc76a845f1c5e24ac0a1844f10361ad4767400f80a23b4431382cf1db6116c76a870b0eba295c03285b5089e3b3c00785050b7e278c65440659db6116c76a875d00a23b4c25f86270e163b44347801f1bd63b5c535852b1966246c48e872f0fda1d648dc886d1d9a3a142f081792149014602884af1cb901460288ed3003e37ac09a84ad1db6129c76a845f1c5e019403c4051895a3b3403e8ed71da6169400f8deb095e397401b89011d6e06542538ed5083e189c76d8a6b0e16410c3ae805119663a9459d8e85094604c203eced3003e37ac766841f021212bc76d8e5d08be38bc03c845b1da901e631385250eba07943858217171501962148ed700564dd2022c1050205010635580f680670aec37880a08013080c2448029001201040a640098a9e0502001cec11a5a4a02000c0090d1200040328685139a11fc0c782030912000c0d582cd00650026244808b00021a2473580650d0a2734004820d031e02bc101872f1dfa043403e8ee714e2142475840098012080c34480010912022c43f818f00ca00a434282cd04be273407385cf1a0a03aa000c203031e000403c848910fe011400480f480f3122402181ab00f103d6682821f01d71f7c166825f04c60a844008d848003011405781c70002019434281c480f31eac16680e6808b00046ee40338fce03ac531400180ca080c244803300f2000408680f50089043643a821f04be158207ac28d00f21a2423f820d14e21224242806f17ea2fec55980d3059a094c07a898d178501e603280af0d0a01e4035870d26e501e60c78079091221fc3614079891221fc0c78203059a097c03c826305420ed48e84079801201e40574033831e002405782030912010c00181ab063a1eac11e8033059a298c03cc079086500ce2448203096e010c9c984b902b20194019848500521a1408686cb146211a431180791afe25d203cc0650d0a4dcc3448489040207f4256847f00f1011603280330d1208341024009840605f401986bb031e081c0d28009059a097c13140098066080c6eb818f040e0c4c49f832900ca1a243428667139a06044c1804505d20022103c6850d1200cc10190b50f5e375c49f8329031e019424480290cce081c4e68181130609ec76f88fb008a10048ef846b0b464dac166844d089e4c3432440458d121a140198203127e0194244802911b601141f9844f0c91081e12f81e986fa0d2a0c7c555040500ce02f873309122e44244803300be0aec43f9200806702bc344868500be080c2448667139a28ac16c867d0d16022c43c8033059a42cc2f7818f0b7e260c0d083130832))) (q (q (ReplayFast.packedGroup 6 0x15bc286809b085e070c14689a08107436c3db853d03a642c421f90d303ae020a059c0b307962d3ca618bde816701e4039839b17b21d4c317917d01d6426c29280b316e642741e140b397b20e6c075909b00f218bc8be8073079a02cc00a8bd701d214940e9933912d20912041c083025211ea059c3cb081101e65ec825301d501ce1e783cb07362f64039805900f201943e6864d29860ecc08181051b6e0f1439c8917121a243c124812311d221ec485852501c61b744c281d301664ab410d8251231e03cc10a82d3206e1b8c07b40b38d5e1b7437e872d17b901ce03980b3169d034e36582d681672f4c01f80b30162034c5ec87cd03a60f2ca6183cf079a003c29e909f0422054c21781f50cde03fc2f2862f17b22cac0ad84f9112e2f720a9c51d095e11a2059c03f0796530c5ec825312a22f7a039cbd904a60f2c1cd8219169e530c059809100e6006401687390392034c3e3918b0a4e45f447087ef05564592059cbd9016631cc0ba8c6c816719340a98917016636dc63e415397b21f3412988e9102e22dc2b8856f129a36b420f8e108167034c3268bd90f9a094c44089171b6e3d043388a11142a31743168629078a072439e90b91f6e054c15586950b86081c05982210b061bfc266832f0dc908661cd83b3076a03545b98b9b16f10856079840501e9005e37d8275002e27c205cc03504ba260c4e680b905b1083e5168014841b046ca2c4207805a040c63f934118e508162a784bc84073004317803e834710fc06d41738dc24b24472887304a60d4c078833302e6179c13c419b833600fa000c0010345012e000804a80ef000403b403f800200fa0fbc001177107c6000829a80c3000403040978002025a0b4c00102d1069600081a4822b000408a41ef8002248a0f6c001146907ae0008f2c83cf000415b41e5800233120e3c0010841036e000844681ab00045bb40918002316a039c00118e101660008072805b00046404019800231ea00ac001104900363af8ed6801333e43ea835f107d000e0008b411bc6071c7968e1a800300240018000801301d4001c0190bd60054001802d001a1214004868507961a240f3830b03b62dea016c35d00330064016800180de0004006848500d62ebc0c18bb709ea1f2c218847f176100b603a801987960064016805900121a14344830b01b641d40ed4059890a000c06d80ca8033000c06d800d00b212140048685056a1814065400d801a0d9c1e5801905020054001848500121a1433380d500a2032c0ed830a8033046c006c075090a41d400082cd130208e40484009801a515c928800d20ea006400440e59a2e0392006c689001905de0d6819880e301c41644037862e05da006c45f109e2d0c242800d03ca01d40168b7b006d079e0358bbd0f862d9a0f2c01500e9076e0fc84291dd507560938074834f017c0d3921a838702742044099912a062437b809907021aa451e89f90a31026644a81890dee0abc04c927d06fe4cda0b5c1eb0baa177439840f1a44e4ab43d2871681a317a43e484fb01a2246449793c12381034640c882b04e208a48a940b381e236b204ac52d1fca238c485883111c221ec47687c7078a3dc48c881c103e21ce44a380b30ed21a440b580d103ce033c04a401d88960224342801c8023004442641bb82b2132a012c36b004901b60368c7480a7056402941ab8f760b6a0c7c00f2715059e007897681b700542aa4083847a063a00cc159003100de006803680c3036c0d54029849a092c062402182ce26b200dc2c30341003e54f808900ea07940ed8089001e056410f8028801f1a1422381db0042003c3428e93011211849cb86070786018486683cf213a06ec22e801b0976208c64984d9038501861e6868501121cbca40911f1b42020ca2f823d1d4e2092010c685001e076c223846108ba114c00d83cd079e324c0ea81e528464c12007c685088e00840ed87770efe18f4322800f0cc601840c241e5811210220edc08908e907662f4934480ef01dc83a41758a4e426a028c051180104fe0558b26801f198c074800e811f1a743a6808e80c7023c09f806281a30f24068817480e3145454c4037805a0162014c02900e200da007c071001d038e03880e2838f01c413741c380e200a40ec40058052001200ec0710039009e0388026807700a401d41bb805210b20d6c071035906ae0388444834f00a416e409780e2025a0b4c07102d106960388318820f00a408341a380e20c320c7c0290d4d061e01488c4809301c40244185805214e2045c071011506060388a4482fb01c46e2417980e20a5a0b7c0710f0d05760388b3e829f00a452a414d80520dda0a1c07128c105060148a26827f00a4509413180e23862094c02907b90466014894e822700a42e7410d80521cfa082c0711599040e0388ada81f701c456740f780e22b2a07ac07115a503ce0388a9c81d701c455740e780e22a82062c071158d02be0388ac0814301c4561408f8052168203fc071159101f60388ab280f301c4568407380e22b62033c071153501960388aa2808701c4552403d80e22b52014c0710051008e0d38c170a2e3042010c6851049000e01180750912008c001898f011d000e166803d0212008c24280210d0a12241cd83bd076a04a43b98043030a146403381ed1f420a7400180651e3d019e01180748087) (ReplayFast.packedGroup 6 0x263c12f82c1036e02743ab9463063e3cda01dc6830566109c6ab927e803700540e3802300060b0c160803b07960f3c1e6804703560abc096801b09420cfc2b181fb0f7e01340248d77044501360ff8130808f0c8c06c80008077019c1e983d1007500d62298455006900ee04680e5000100d648a8037069e01d448a8037006a0d8c09389cd089e114416c8117002a0b0451583cf079a0fc49b987e103fa1c340cb8293098e24144c184c904ee05a41214035834e00ec0008453122a115402389cd006e0d3c22782d90b0200d40268905098e04f49b9870d0525013616c89cd105e3404449880b006a260c05c835723c100ee229891508aa011c4e680371456113c178831d038a1c14026805f007632e2026c9cd05b2160401a871e808f24542298455006e0d3c0ea404580be0992020c0b5000100de515839b01b900be1e783bb0002068406c4023804602a4017811d01f209640aa8074805f056412f825b02dd008e0b1802306ba011c4c480a3265a229400a89a101b5008e022807480232d5401f8bf518022e5403e40038006074404f925100ea0f2c00181d1013e494403a8233047605bc0ee8011071e4df40118367000208bc53b895e8047000c0ee81d100224df404f925100ea08cc11d816f1fea4cb411e802305e2378c1b683d3045e34d45a04023800607740e8801126fa0e3c04f925100ea08cc11d816f265a057411e8001064a00541e9822f05321b640c280728023016400181d1013e494403a8233047605bc7fa932d03ba08f4007801500221edc1c682c9005e008c0878fa50c6200046f18463006e1744a4f4037817e0822017d32d06c23e9403940118006027c0088015047a07440ae925100ea01c43318023a65a036a008c00303a2027c9288a948007000c03a8011004609640dd815480470044001807500aa048412f802f072d004600181cf00e9000e001932d002a03a406d4003809a05f402980031b4600dc00883908007014c026932d02ca008c42c88d707960f4412280410c620cdc0c480028083235c0ae817d06da015c0c583950722010436c808f0c2e036a029c04d02ca05f41b2825f06be014c00080650796257c5a3827f037101961b2835f04be008c02c8f371e5e0f2c029804d02ca024c996815d02fa50644b88391035a13442098096809b118c077402380f2042c03c8367015200041b583610fb602f40be807b002a0f441e5827f02360af400e81f3049e5064357804d00ca0cc407e802316c62d74073909b007d019601f806515d501365a6804d16362c648768b20809b01345de407b86ce00041b087db0796046c1c88057049d01e63ed85c900ea0574399406595e20192039c10f01b5019e18083270001019603383a9212a2d2c2c98b4480b3003c080403d875a3b5a000d17f000100b62a68a5121de1b540c340199ffa042453240179fca238c4188253012a04ec0a34001975200fc0758001002e2bec03d8bd08003005c0008019003a27c40758001003200745ee8bd9001e17340274017802e03ac01e818d0002006400e8bdd005a18a43168bd9001e01649d988e7102a173402780210eaa001c06680cf1dd605dc2ce808100ca4774401406588aa3dca02cc0010032007400789c501b605fc2a68a51080e016200bc15901d6000400c801d17ba2f64007818f0aa62f5435794a321de01944e2801723e61392032c01d17ba07ac9d740598daa04347f0403d8002006400e8bdd17b201640398065049a00f44144073805a000400c801d17ba17a4007818f0aa6021c0ac8109042e31d46ab87d5046101665ec8001003200745ee84f50bd2094c078803d869e263a016c02d0a4a00045ec800f0032007438590ef0d5e042401e81eb01f61abc5ee8bd9001e4ebc13a89f109f23fe4256849909623dfc6318e7d110e14a4a37403d803a2f742f484f50cda244448b892911d21c54956834f048e404a00cc01917bd00b600c8001005a00745ef402d97b200b40f58fbc805b00640008bd9020600745ee80fb09ea076200cc75301d600642a7802d0c5e00645ec87cd0002003c01e8217026a05647828bd9027e384201ec02d01b611ac5ec800f0162117c22a803d0a4e2f5a01ec62f0f9a094c2b28fbd1f0e1fbc4838f7d0c96033443b8d00805b036c00c8001001e10fc01680c104b2020a016c53d03a6054c10b4019969e2f648618bde80032f641cd801903c200fc133800102060f0c84a85250a5231f484e867318e610bc0b0400197b200fc00c824d079e003c000802d007a10fc06982d70a7601649038bdd0d5e4ab4472892901f6279c24c80f480b3003c21f80d30a76481c24c8180807b00b400c839b00020f2c03a806f222a06fc1158135043e41d2016c001076a2f6401f87cd00320e6c01683cf079a0f2c1cd8105007a070439e946714962384217887b21ca42e403f828d06e628b44d080992149000601f801907362f6400080eb005b42542948bd68003006400080b701d500060758bd90002239c40a875517a500065ec8019073600fc84a800f05722f743a183cf0a4a1e241da81e1276613d40008bdd052a00b463580c30daa041a016c1eb133100661e683cb00e602cc06a801501d200640e982450232102200ccbd901660f2c06a94c3005a006429380590766024439c87c700f201cc1e58075024a01bc0e480150736)) (q (ReplayFast.packedGroup 6 0x1445db8b4d0026060c4d789b3177a050c6cf80cb02921f3449c80ab016204d409b81e31b9a005c96a4007a2fe000c0028baf01964ef40084005808e151c0028003176d001600781010a8e00141df801d000e00860018bae800b1534002806b0016010427c802109f2082a010c3cb1d81001600e86cb0796001200dc15901bd00560018baf002345fc003400b80062bda003c06b000e002c00a800303ee2d340148f1f105200440688b1a802b51640358027001641d400a8007001e000c0198b4d0026367c71040158016000c0a1400b800e01ac001800b007e2d345db8029105100460fb8b4d005220a4062400b8c820d3c12f800700d6515c045800b026a01dc089804503ca06fc11e817b0736057c000844d06a602b4034843516a1002e003806b28b2515c928802700062d34009896c800f01ac01394590006001c0ac81f7002a037c0088183176e002c06b825309ea006c0458bb108564ebc1a7866307ee1abc0d2802f00cd006e0ac80df0006009c00d83651d89006e0fb882904a60284000814b015e0d7c762401180de002e0ac81b301be000c0fb8bad176e2eac0a58001023245b2003d07500d6009ca2c800326f2050c70d4003802a002c00380270022000c37d94591686001c00586fb28b2009c00883cb08be00c2001c3cb00161beca2c800f0bd641d40d7808b061602740008003009100468bf801b0076102415e805700ea002c0038027001e1beca2c8efd09ea0f340108011023e016c9124021800e002c37d9459004e015c77e84f51d8a006c1de844d015900460de803e800f0044101800f00660044101854717f601f406d8663003628b43ea803f00161bec00394c307be2d5484a8525108e1d0c6da9115034605a490384dd039643441a28996800f000403e80110406151c5fd8253137e270c06d80e9003628b43ea803f0c5218b400582b1001e0d3c1e583d100464ecc07885cd11ca179c010804f104e08a406680cf000e05cc5f0835f15522c045fb819f02da48a442d40238a8e002c37d9459001e006c943935d0c2e1c64016401180161bec0298055002201641e9803507a20f2c00586fb001e0d7c01b83df02f2392c001802302ca11542318111216e024c7fa845f210e04aa01bc00b0df615240ac928701be024c2a7803702210166000800f081201d40bd825f039e0f3c7218d2d02f207a40ac80c880ab014c02a800b0df60f4c1b28035a6ba3dd42a3803480a7014c0088001001600fc3e4800f003601f402c85470faa036c5fd8a2d2766094c14688e511c24d0c494887b0f4a1c4c35782d718522fe41d38bec80b3014c0088001001600fc3e486fb18020eac3598287022a11f45fa8f4112223be4487401180161bec00d8433163e113407480db0a8e1524008405380a60d3c02ac05511f2102202ac05500af05ec2044055877600d40284053808e30040078ec107963d8c77583a500062fb2023c00f006500c6007830a804f1bec0cd400b8062002c1e5806b0fb6009c023810900321cc403a8a710dd602ea023c06b00160f2c3978127008d00c6018800b079601740354031808e002c1e6806b0062012c83a404d85c6036a018c04700620424005806b0fb6009c007801520ea515c0e78025009a29bc4ce8200809b52345384047909e002a018c04d00160ec41e680310796006c023805322d20f9403580bd01b6006c0d2405380160f2c02680a50981011e00583cb008e01ac02683b1079a00c400d823b047a1aec0f3876c809b01ac00583cd0fb60f2c00080d903d2006c05e820f01b500c600583cd079601ac3ed80bd001e212444281570e562d6c37386e90b7a011c0a789b912de036c031844101d218940d481e88017002c03582810061002e013800f0016013402981f91dd6109471882ad1dd1014e026800b00d60074029846300aa00040118f3e80ab0eac1ce83a900062df2029c04d00d6151406d846308aa06d400087db0a7e000c011825919fa00544d089eb137a084a026c45f00d6009c00781db00560c2a005c00b00d6009c0158e0a80930b9c11f40338dae187a013c03300d601340138c010406003c3ed93bd00020eac0248f510b9201d483a808b024a08e417380c880930f2c024404d80d6014400e83cb077a1b2c0078cf900ea1b2c83a808b00ee08e417380468093003c00e82031db100ee51680da806f006c00a83bf20ea059c335806d0e82064201ac47d002100ce05e806a802305e4008401b838e003c00d803700664dcc3868707007500ce01983cf079600d402f83f100d6006477a403b838a04244e64035909e00ce0e3800f1456006e00d8133109d006e22f801b0212012404483d307a20054019817100060b0c16082a90f7201340978683007600d41b38365033206540f88b2d1aae19ea01ac049002a0b0400d83d107a60b0c3dc804d025e05c422f803500a6176c02b836d00aa05744ea828b1e6e18ec6da91370255015e05e80da80ab152406d4053803601240b883d1002a0b041e9845f04fa0cec28a87bf048a014c063814080a7000c0be886903bd01361878aaa8093000c802801b0046013435080490212117c007936b00060acc27982a90d0600ec0c983ed11261ffc02982f1028a07840be82ef06520d62029c0030046250c91f820502f9013618f80850001012600180230036017c5c980e1002a) (q (ReplayFast.packedGroup 4 0x1412f8025009601d40b5819d02121b2c5388c00800300540008009001e00ac0038f51169a0eb4a0b814320ea37aa004c0150796002400c8075001a0082004c7530012000600081d500160052006c02504be1f6c05d804b014e29c2004c2f10195001e003800905020042004c007000641d400082f100120f2c011801a8013001c83a81af0362000c00082f107960a0400680130011003600382810019001e00380170021003660083cb0002000c5a681ed0079001e1e58001000e003400e8003003e008e001801d02b200240f682a3047d003600383cb00020bc4600800d000a006e1af836b0036264a006c20307563b62004c2f1152600244af4007800a45fc003800d0a9a0f441e58fe101da1c2c63a87430972036c0a8814d0072077c04f804d00c10036003836b06be45fc1e580011802008c25b81150019008e01f82f100462a9c1d68f4903de2594781400786d645fc1e58001069e024c85b80270a9a0d3c00083cb06d6009c00183d307a20bc463a81ed000d009e0018c01004e07b476b402785e210dc1d686b300862e145bf8b8080473b5c76a81cd0a5a07ba00bc36b0009000600b8000801b3c240068f0a803f07b40a18df4802f0d940024013803e07b411f400b99c60002003c139000100168bf800720ea000c002800b007e) (ReplayFast.packedGroup 0 0xc8bf8001001e001c0028014800f083400340058fb6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30748 : (runProg 6 (evenMask 217) (s30748,get4 s30748 0) p30748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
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
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h82 h84 h86 h88 h96 h100 h102 h104 h106 h108
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s30748 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3341,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z708,Z4374,Z708,Z708⟩,⟨Z1788,(R (R (R Z5276 u20 20) u84 84) u100 100),Z1788,Z1788⟩,⟨(R (R Z2697 u84 84) u100 100),Z6817,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R Z165 u20 20),Z3595,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z962,Z4701,Z962,Z962⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5585,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u88 Z2898 88),(R (R Z7175 u18 18) u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3799,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1301,(R (R (R Z4927 u20 20) u84 84) u100 100),Z1301,Z1301⟩,⟨(R Z2266 u42 42),Z6028,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3083,(R (R (R Z7286 u18 18) u82 82) u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u79 Z550 79),Z4076,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1480,(R Z5151 u100 100),Z1480,Z1480⟩,⟨(R u49 Z2518 49),Z6336,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3220,(R Z7787 u108 108),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3418,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z730 15),Z4454,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1828,(R (R Z5311 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u113 Z2744 113),Z6878,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3654,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1072 u86 86),(R (R Z4751 u20 20) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2116 106),(R Z5777 u100 100),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2947 113),(R (R Z7201 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3848,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1336 u82 82),(R Z4951 u86 86),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2345,(R (R Z6103 u18 18) u82 82),Z2345,Z2345⟩,⟨Z3108,(R Z7448 u108 108),Z3108,Z3108⟩⟩,⟨⟨Z590,Z4170,Z590,Z590⟩,⟨Z1507,Z5188,Z1507,Z1507⟩,⟨(R u113 Z2540 113),Z6580,(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u63 Z3238 63)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z751 79),Z4512,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1900 102),(R (R Z5381 u86 86) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2791 102),(R (R Z6916 u18 18) u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u102 Z282 102),Z3703,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u88 Z1161 88),(R Z4786 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R u106 Z2186 106) u108 108),Z5853,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z2992,(R (R (R Z7233 u18 18) u82 82) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z476,Z3879,Z476,Z476⟩,⟨Z1382,Z5043,Z1382,Z1382⟩,⟨(R u106 (R u102 Z2385 102) 106),(R (R Z6184 u18 18) u82 82),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u127 Z3152 127),Z7687,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4214 u20 20) u84 84) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1545,(R (R Z5209 u20 20) u84 84),Z1545,Z1545⟩,⟨(R u49 Z2595 49),(R Z6683 u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3553,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u79 Z791 79),Z4636,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5545 u100 100),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z2850 127),(R (R Z7044 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3758,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1260,Z4890,Z1260,Z1260⟩,⟨(R Z2237 u108 108),Z5930,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3025 63),(R (R Z7251 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 Z503 106),Z3998,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u96 Z1427 96),(R (R Z5071 u20 20) u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6223 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3196,(R Z7724 u108 108),Z3196,Z3196⟩⟩,⟨⟨Z671,(R Z4258 u86 86),Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5237 u20 20) u84 84) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),Z6744,(R u113 Z2636 113),(R u113 Z2636 113)⟩,(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3357,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z714,Z4400,Z714,Z714⟩,⟨Z1809,(R (R Z5298 u20 20) u84 84),Z1809,Z1809⟩,⟨(R u49 Z2706 49),Z6828,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3632,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z966 u84 84),Z4710,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5643,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u88 Z393 88),Z3817,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1311,(R (R Z4933 u20 20) u84 84),Z1311,Z1311⟩,⟨Z2317,(R (R Z6036 u18 18) u82 82),Z2317,Z2317⟩,⟨Z3088,(R (R Z7290 u18 18) u82 82),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z557 79),Z4092,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1490,(R Z5155 u100 100),Z1490,Z1490⟩,⟨(R u113 Z2527 113),Z6448,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3224,(R Z7834 u108 108),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3437,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z735 15),Z4468,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1838,(R Z5328 u86 86),Z1838,Z1838⟩,⟨Z2757,(R (R Z6902 u18 18) u82 82),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z237 65),Z3665,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1085,Z4764,Z1085,Z1085⟩,⟨(R u106 Z2168 106),(R Z5782 u100 100),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2956 113),(R (R Z7218 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3860,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,Z4975,Z1341,Z1341⟩,⟨Z2352,Z6131,Z2352,Z2352⟩,⟨(R Z3118 u108 108),(R Z7583 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z599,Z4178,Z599,Z599⟩,⟨Z1517,(R (R (R Z5194 u20 20) u84 84) u86 86),Z1517,Z1517⟩,⟨(R u49 Z2544 49),Z6607,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3245 63)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u15 Z759 15),(R Z4568 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1911,(R Z5408 u86 86),Z1911,Z1911⟩,⟨Z2806,(R Z6987 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R Z294 u86 86),Z3721,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1181 u95 95),Z4799,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2191,Z5858,Z2191,Z2191⟩,⟨Z3002,(R (R Z7237 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨(R Z484 u42 42),Z3883,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1390 u95 95),Z5052,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u102 Z2389 102),(R (R Z6195 u18 18) u82 82),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3163 127),Z7694,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4224 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5219 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2607 49),Z6703,(R u49 Z2607 49),(R u49 Z2607 49)⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3563,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4644,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1975 102),(R Z5550 u100 100),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2880 u40 40),(R (R Z7049 u18 18) u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3762,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1283,Z4900,Z1283,Z1283⟩,⟨Z2247,(R (R Z5963 u18 18) u82 82),Z2247,Z2247⟩,⟨(R u127 Z3049 127),(R (R Z7255 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z512,Z4026,Z512,Z512⟩,⟨Z1436,(R Z5083 u86 86),Z1436,Z1436⟩,⟨(R Z2475 u40 40),(R (R Z6231 u18 18) u82 82),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3200,Z7728,Z3200,Z3200⟩⟩,⟨⟨Z691,(R (R Z4276 u86 86) u100 100),Z691,Z691⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5245 u20 20) u84 84),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2664,(R (R Z6752 u18 18) u82 82),Z2664,Z2664⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3393,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z719,Z4417,Z719,Z719⟩,⟨(R Z1814 u100 100),(R (R Z5303 u20 20) u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2718 49),Z6836,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3639,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1046,Z4718,Z1046,Z1046⟩,⟨(R Z2104 u42 42),Z5694,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2921 49),(R (R Z7192 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3828,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1320,(R Z4938 u86 86),Z1320,Z1320⟩,⟨Z2327,Z6063,Z2327,Z2327⟩,⟨Z3093,(R Z7338 u108 108),Z3093,Z3093⟩⟩,⟨⟨Z574,Z4106,Z574,Z574⟩,⟨(R Z1494 u95 95),Z5170,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2531 113),Z6536,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3228,(R Z7846 u108 108),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z741 15),Z4492,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1885,(R (R Z5342 u86 86) u100 100),Z1885,Z1885⟩,⟨Z2771,(R (R Z6907 u18 18) u82 82),Z2771,Z2771⟩⟩,⟨⟨Z247,Z3680,Z247,Z247⟩,⟨Z1129,(R (R Z4771 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u106 Z2172 106),(R Z5786 u100 100),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2972,(R (R Z7224 u18 18) u82 82),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z452 65),Z3866,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1364,(R Z5015 u100 100),Z1364,Z1364⟩,⟨(R (R Z2370 u38 38) u42 42),Z6148,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R Z3122 u108 108),Z7622,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z608,(R (R (R Z4190 u20 20) u84 84) u86 86),Z608,Z608⟩,⟨(R u96 Z1527 96),(R (R (R Z5200 u20 20) u84 84) u86 86),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2568 113),Z6619,(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3250 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u15 Z765 15),(R Z4580 u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5421 u100 100),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2826 63),(R Z7004 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3729,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4818,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2204,Z5864,Z2204,Z2204⟩,⟨Z3006,(R (R Z7242 u18 18) u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u106 Z489 106),Z3895,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1397,(R (R Z5060 u20 20) u84 84),Z1397,Z1397⟩,⟨(R u106 Z2393 106),(R (R Z6203 u18 18) u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3175,Z7702,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4240 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R (R Z5225 u20 20) u84 84) u100 100),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2621 113),Z6720,(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨Z146,Z3574,Z146,Z146⟩,⟨(R u113 (R u65 Z856 65) 113),Z4682,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2004 104),Z5563,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7119,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3767,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1288,Z4916,Z1288,Z1288⟩,⟨Z2251,Z5992,Z2251,Z2251⟩,⟨(R u127 Z3057 127),(R (R Z7262 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4036,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1452,(R Z5105 u100 100),Z1452,Z1452⟩,⟨(R Z2479 u40 40),(R Z6275 u108 108),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3209,(R Z7736 u108 108),Z3209,Z3209⟩⟩,⟨⟨Z695,(R Z4294 u86 86),Z695,Z695⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5255 u20 20) u84 84),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2671 u20 20),(R (R (R Z6759 u18 18) u82 82) u108 108),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z723,Z4422,Z723,Z723⟩,⟨Z1821,(R (R Z5307 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u113 Z2733 113),(R Z6851 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3645,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1064,Z4732,Z1064,Z1064⟩,⟨(R u106 Z2110 106),(R Z5763 u100 100),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2932 49),(R (R (R Z7197 u18 18) u82 82) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3832,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1327,(R Z4947 u86 86),Z1327,Z1327⟩,⟨Z2341,(R Z6084 u108 108),Z2341,Z2341⟩,⟨Z3097,Z7351,Z3097,Z3097⟩⟩,⟨⟨Z582,(R (R Z4124 u20 20) u84 84),Z582,Z582⟩,⟨(R Z1499 u95 95),Z5183,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2535 113),Z6555,(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u63 Z3234 63)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3458,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z746 79),Z4502,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1894 u38 38),(R (R Z5377 u86 86) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2781,(R (R (R Z6912 u18 18) u82 82) u108 108),Z2781,Z2781⟩⟩,⟨⟨(R Z269 u38 38),Z3688,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1154 u24 24),(R (R Z4781 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2182 106),Z5826,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2988 u42 42),(R (R Z7228 u18 18) u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z465,Z3875,Z465,Z465⟩,⟨Z1371,(R Z5019 u100 100),Z1371,Z1371⟩,⟨(R u106 Z2381 106),Z6168,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3128 63),Z7642,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4198 u20 20) u84 84),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1536,(R (R (R Z5205 u20 20) u84 84) u86 86),Z1536,Z1536⟩,⟨(R u113 Z2573 113),Z6659,(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3538,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4588 u100 100),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u102 Z1960 102),(R Z5522 u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2841 127),(R (R Z7040 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3742,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1239,Z4823,Z1239,Z1239⟩,⟨Z2229,Z5870,Z2229,Z2229⟩,⟨(R u106 Z3011 106),(R (R Z7246 u18 18) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z3982 u20 20) u84 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R Z5067 u20 20) u84 84),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6215 u18 18) u82 82) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3188,(R Z7718 u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4247 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5231 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),Z6728,(R u113 Z2632 113),(R u113 Z2632 113)⟩,(R u127 Z3296 127)⟩⟩,⟨⟨⟨Z154,Z3587,Z154,Z154⟩,⟨(R Z940 u20 20),Z4694,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2010 104),Z5577,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2891 104),(R Z7164 u108 108),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u88 Z382 88),Z3774,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1294,(R (R Z4922 u20 20) u84 84),Z1294,Z1294⟩,⟨Z2261,Z6008,Z2261,Z2261⟩,⟨Z3068,(R (R Z7282 u18 18) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4054 u20 20) u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1470,Z5114,Z1470,Z1470⟩,⟨(R u49 Z2510 49),Z6312,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3214,(R Z7760 u108 108),Z3214,Z3214⟩⟩,⟨⟨Z704,(R Z4310 u86 86),Z704,Z704⟩,⟨Z1770,(R (R (R Z5272 u20 20) u84 84) u100 100),Z1770,Z1770⟩,⟨Z2684,(R (R Z6763 u18 18) u82 82),Z2684,Z2684⟩,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z709,(R Z4382 u100 100),Z709,Z709⟩,⟨Z1789,(R (R Z5288 u20 20) u84 84),Z1789,Z1789⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6824 u108 108),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨Z172,Z3596,Z172,Z172⟩,⟨Z963,Z4704,Z963,Z963⟩,⟨(R u104 Z2064 104),(R Z5611 u100 100),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u88 Z2900 88),(R (R Z7176 u18 18) u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z390,Z3810,Z390,Z390⟩,⟨Z1304,(R (R Z4929 u20 20) u84 84),Z1304,Z1304⟩,⟨Z2295,Z6031,Z2295,Z2295⟩,⟨Z3085,(R (R Z7287 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z551 79),(R Z4081 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1481,(R Z5152 u100 100),Z1481,Z1481⟩,⟨(R u49 Z2524 49),Z6344,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3221,(R Z7788 u108 108),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3420,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z731 15),Z4456,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1832,(R (R Z5312 u20 20) u84 84),Z1832,Z1832⟩,⟨(R u113 Z2745 113),(R (R Z6884 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3656,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1074 u86 86),Z4754,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2121,(R Z5778 u100 100),Z2121,Z2121⟩,⟨(R u113 Z2952 113),(R (R Z7215 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3854,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1338 u82 82),(R Z4956 u100 100),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2347,(R (R Z6104 u18 18) u82 82),Z2347,Z2347⟩,⟨Z3110,(R Z7480 u108 108),Z3110,Z3110⟩⟩,⟨⟨Z591,Z4172,Z591,Z591⟩,⟨Z1508,Z5191,Z1508,Z1508⟩,⟨Z2541,(R Z6584 u108 108),Z2541,Z2541⟩,(R u63 Z3239 63)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z753 79),(R Z4558 u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1901 102),(R Z5393 u86 86),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2793 102),Z6980,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z284,Z3704,Z284,Z284⟩,⟨(R u88 Z1162 88),(R Z4787 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2187 106),Z5855,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z2994 106),(R (R Z7234 u18 18) u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z481 u42 42),Z3880,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1383,Z5045,Z1383,Z1383⟩,⟨(R u106 Z2386 106),(R (R Z6187 u18 18) u82 82),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3153 127),Z7688,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4215 u20 20) u84 84) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1551 u86 86),(R (R (R Z5212 u20 20) u84 84) u100 100),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2596 49),(R Z6684 u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3555,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4638,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5546 u100 100),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z2852 127),(R (R Z7045 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3759,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1262,Z4894,Z1262,Z1262⟩,⟨(R Z2238 u108 108),(R Z5934 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3037 63),(R (R (R Z7252 u18 18) u82 82) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4002,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1430,(R (R Z5072 u20 20) u84 84),Z1430,Z1430⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6224 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3197,(R Z7725 u108 108),Z3197,Z3197⟩⟩,⟨⟨Z688,(R Z4262 u86 86),Z688,Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5241 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,Z6746,Z2645,Z2645⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3359,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z715,Z4404,Z715,Z715⟩,⟨Z1811,(R (R Z5299 u20 20) u84 84),Z1811,Z1811⟩,⟨(R u49 Z2707 49),Z6829,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3633,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z967 u84 84),Z4712,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5670 u100 100),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z7186 u18 18) u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3823,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1314 u18 18),(R (R Z4934 u20 20) u84 84),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2318,Z6043,Z2318,Z2318⟩,⟨Z3090,(R (R Z7291 u18 18) u82 82),Z3090,Z3090⟩⟩,⟨⟨Z562,Z4098,Z562,Z562⟩,⟨Z1491,(R Z5156 u100 100),Z1491,Z1491⟩,⟨(R u113 Z2528 113),Z6463,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3225,(R Z7843 u108 108),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3439,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z736 15),(R Z4474 u100 100),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1843 u40 40),(R (R Z5330 u86 86) u100 100),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2762,(R (R Z6904 u18 18) u82 82),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z238 65),Z3666,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1086,Z4767,Z1086,Z1086⟩,⟨(R u106 Z2169 106),(R Z5783 u100 100),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u113 Z2958 113),(R (R Z7221 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,Z4978,Z1343,Z1343⟩,⟨Z2358,Z6135,Z2358,Z2358⟩,⟨Z3119,Z7584,Z3119,Z3119⟩⟩,⟨⟨Z602,Z4184,Z602,Z602⟩,⟨Z1518,(R (R (R Z5195 u20 20) u84 84) u86 86),Z1518,Z1518⟩,⟨(R u49 Z2546 49),(R Z6611 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3247 63)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u15 Z760 15),(R Z4572 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1912,(R Z5411 u86 86),Z1912,Z1912⟩,⟨(R u63 Z2808 63),Z6990,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z300,Z3724,Z300,Z300⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4813,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2193,Z5859,Z2193,Z2193⟩,⟨(R u106 Z3003 106),(R (R Z7238 u18 18) u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z485 u42 42),Z3884,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1392 u95 95),Z5053,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2390,(R (R Z6196 u18 18) u82 82),Z2390,Z2390⟩,⟨(R u127 Z3164 127),Z7695,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z643,(R (R Z4232 u20 20) u84 84),Z643,Z643⟩,⟨(R u96 (R u88 Z1643 88) 96),(R (R Z5220 u20 20) u84 84),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u49 Z2608 49),Z6712,(R u49 Z2608 49),(R u49 Z2608 49)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3564,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4676,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,Z5560,Z1977,Z1977⟩,⟨(R Z2881 u24 24),(R (R Z7050 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z349,Z3763,Z349,Z349⟩,⟨Z1285,(R (R Z4904 u20 20) u84 84),Z1285,Z1285⟩,⟨Z2248,(R (R Z5964 u18 18) u82 82),Z2248,Z2248⟩,⟨(R u127 Z3050 127),(R (R Z7256 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4028,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u96 Z1439 96),(R Z5084 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2476 u40 40),(R (R Z6232 u18 18) u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3201,Z7729,Z3201,Z3201⟩⟩,⟨⟨Z692,(R Z4282 u86 86),Z692,Z692⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5246 u20 20) u84 84),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2668,(R (R Z6753 u18 18) u82 82),Z2668,Z2668⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3394,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z720,Z4418,Z720,Z720⟩,⟨(R Z1815 u100 100),(R (R Z5304 u20 20) u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2719 49),Z6837,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z194,Z3641,Z194,Z194⟩,⟨Z1048,Z4720,Z1048,Z1048⟩,⟨(R Z2105 u42 42),Z5701,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2926 49),(R (R Z7193 u18 18) u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z406,Z3829,Z406,Z406⟩,⟨Z1321,(R (R Z4942 u86 86) u100 100),Z1321,Z1321⟩,⟨Z2331,Z6071,Z2331,Z2331⟩,⟨Z3094,Z7344,Z3094,Z3094⟩⟩,⟨⟨Z579,Z4108,Z579,Z579⟩,⟨(R Z1495 u95 95),Z5178,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2532 113),Z6539,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3229,(R Z7847 u108 108),Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z35,Z3454,Z35,Z35⟩,⟨(R u79 Z742 79),Z4494,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1886,(R (R Z5353 u86 86) u100 100),Z1886,Z1886⟩,⟨(R Z2774 u38 38),(R (R Z6908 u18 18) u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z249,Z3683,Z249,Z249⟩,⟨(R Z1150 u24 24),(R (R (R Z4774 u20 20) u84 84) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2179 106),(R Z5788 u100 100),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2978,(R (R Z7225 u18 18) u82 82),Z2978,Z2978⟩⟩,⟨⟨Z455,Z3868,Z455,Z455⟩,⟨Z1366,(R Z5016 u100 100),Z1366,Z1366⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6152 u108 108),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R Z3123 u108 108),Z7630,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z612,(R (R (R Z4191 u20 20) u84 84) u86 86),Z612,Z612⟩,⟨(R u96 Z1529 96),(R (R (R Z5202 u20 20) u84 84) u86 86),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2569 113),Z6623,(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3251 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3524,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u15 Z767 15),(R Z4582 u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5471 u100 100),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2834 127),(R Z7028 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3733,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1235,Z4820,Z1235,Z1235⟩,⟨Z2211,Z5865,Z2211,Z2211⟩,⟨(R u106 Z3007 106),(R (R (R Z7243 u18 18) u82 82) u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u106 Z492 106),(R Z3911 u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1398,(R (R Z5061 u20 20) u84 84),Z1398,Z1398⟩,⟨(R u102 Z2394 102),(R (R Z6204 u18 18) u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3177,Z7703,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4242 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z5227 u20 20) u84 84),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2622 113),Z6721,(R u113 Z2622 113),(R u113 Z2622 113)⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨Z148,Z3575,Z148,Z148⟩,⟨(R u113 (R u65 Z857 65) 113),Z4686,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2006 104),Z5565,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7122,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3769,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1289,Z4917,Z1289,Z1289⟩,⟨Z2252,Z5996,Z2252,Z2252⟩,⟨(R u127 Z3061 127),(R (R Z7263 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4038,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1465,Z5110,Z1465,Z1465⟩,⟨(R u104 Z2495 104),(R Z6276 u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3210,(R Z7743 u108 108),Z3210,Z3210⟩⟩,⟨⟨Z697,(R Z4298 u86 86),Z697,Z697⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5256 u20 20) u84 84),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R Z2672 u20 20),(R (R Z6760 u18 18) u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z726 15),(R Z4432 u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1822,(R (R Z5308 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u113 Z2738 113),(R Z6875 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3647,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1069,(R (R Z4734 u20 20) u84 84),Z1069,Z1069⟩,⟨(R u106 Z2112 106),(R Z5764 u100 100),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2940 113),(R (R Z7198 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3842,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1330,(R Z4948 u86 86),Z1330,Z1330⟩,⟨Z2342,Z6087,Z2342,Z2342⟩,⟨Z3099,Z7412,Z3099,Z3099⟩⟩,⟨⟨Z585,Z4142,Z585,Z585⟩,⟨Z1500,Z5184,Z1500,Z1500⟩,⟨(R u113 Z2536 113),Z6563,(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u63 Z3235 63)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z747 79),Z4504,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1896 u38 38),(R (R Z5378 u86 86) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2782 102),(R (R Z6913 u18 18) u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3697,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u88 Z1156 88),(R (R Z4782 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5828,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R Z2989 u42 42),(R (R Z7229 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z470,Z3876,Z470,Z470⟩,⟨Z1375,(R Z5020 u100 100),Z1375,Z1375⟩,⟨(R u102 Z2382 102),(R (R Z6172 u18 18) u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3137 63),(R Z7647 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4202 u20 20) u84 84),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u96 Z1538 96),(R (R (R Z5206 u20 20) u84 84) u86 86),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u113 Z2575 113),Z6667,(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3540,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z788 79),Z4626,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5529,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2846 127),(R (R Z7041 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3745,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1241,Z4825,Z1241,Z1241⟩,⟨Z2230,Z5871,Z2230,Z2230⟩,⟨Z3013,(R (R Z7247 u18 18) u82 82),Z3013,Z3013⟩⟩,⟨⟨Z499,(R (R Z3984 u20 20) u84 84),Z499,Z499⟩,⟨(R Z1418 u20 20),(R (R Z5068 u20 20) u84 84),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3189,Z7719,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4248 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5232 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),(R (R Z6731 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨⟨Z159,Z3589,Z159,Z159⟩,⟨(R Z941 u20 20),Z4696,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2029,Z5578,Z2029,Z2029⟩,⟨(R u88 Z2892 88),(R Z7165 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u104 Z383 104),Z3793,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1295,(R (R Z4923 u20 20) u84 84),Z1295,Z1295⟩,⟨Z2262,(R Z6011 u108 108),Z2262,Z2262⟩,⟨Z3071,(R (R (R Z7283 u18 18) u82 82) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z543 79),Z4064,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1471,(R Z5128 u100 100),Z1471,Z1471⟩,⟨(R u49 Z2511 49),Z6320,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3215,(R Z7761 u108 108),Z3215,Z3215⟩⟩,⟨⟨Z705,Z4340,Z705,Z705⟩,⟨Z1783,(R (R (R Z5273 u20 20) u84 84) u100 100),Z1783,Z1783⟩,⟨(R Z2694 u100 100),(R Z6788 u108 108),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z710,(R Z4384 u100 100),Z710,Z710⟩,⟨Z1791,(R (R Z5289 u20 20) u84 84),Z1791,Z1791⟩,⟨(R (R Z2699 u84 84) u100 100),Z6825,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨Z178,Z3613,Z178,Z178⟩,⟨(R Z964 u84 84),Z4706,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5613 u100 100),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z7177 u18 18) u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u88 Z391 88),Z3813,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1307,(R (R Z4931 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2300,Z6032,Z2300,Z2300⟩,⟨Z3086,(R (R Z7288 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z555 79),(R Z4084 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1482,(R Z5153 u100 100),Z1482,Z1482⟩,⟨(R u113 Z2525 113),Z6428,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3222,(R Z7809 u108 108),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3432,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z732 15),Z4464,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1833,(R (R Z5317 u86 86) u100 100),Z1833,Z1833⟩,⟨Z2750,(R Z6896 u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z232 65),Z3661,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1075,(R Z4758 u100 100),Z1075,Z1075⟩,⟨Z2135,(R Z5779 u100 100),Z2135,Z2135⟩,⟨(R u113 Z2953 113),(R (R Z7216 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3855,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1339 u82 82),(R Z4969 u100 100),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2348,Z6120,Z2348,Z2348⟩,⟨Z3112,Z7486,Z3112,Z3112⟩⟩,⟨⟨Z593,Z4174,Z593,Z593⟩,⟨Z1509,Z5192,Z1509,Z1509⟩,⟨(R u49 Z2542 49),Z6595,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3241 63)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3498,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R Z4560 u100 100),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u102 Z1905 102),(R Z5404 u86 86),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2796 102),Z6983,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3716,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1171,(R (R Z4789 u86 86) u100 100),Z1171,Z1171⟩,⟨(R (R u106 Z2188 106) u108 108),Z5856,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z2995,(R (R Z7235 u18 18) u82 82),Z2995,Z2995⟩⟩,⟨⟨(R Z482 u42 42),Z3881,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1388 u95 95),Z5047,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u106 Z2387 106),(R (R Z6188 u18 18) u82 82),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3154 127),Z7691,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4216 u20 20) u84 84) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5214 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6688 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3557,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4640,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5547 u100 100),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2855,(R (R Z7047 u18 18) u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z343 79),Z3760,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1280,Z4897,Z1280,Z1280⟩,⟨(R Z2240 u108 108),Z5959,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3042,(R (R Z7253 u18 18) u82 82),Z3042,Z3042⟩⟩,⟨⟨(R u106 Z505 106),(R Z4012 u100 100),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u96 Z1432 96),(R Z5074 u86 86),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6227 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3198,(R Z7726 u108 108),Z3198,Z3198⟩⟩,⟨⟨Z689,(R Z4266 u86 86),Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5243 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,(R (R Z6749 u18 18) u82 82),Z2647,Z2647⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3380,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z716,Z4406,Z716,Z716⟩,⟨(R Z1812 u100 100),(R (R Z5300 u20 20) u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2712 49),(R Z6834 u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3635,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1023,Z4714,Z1023,Z1023⟩,⟨Z2083,(R Z5671 u100 100),Z2083,Z2083⟩,⟨Z2912,(R (R Z7190 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u104 Z397 104),Z3826,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1317,(R (R Z4935 u20 20) u84 84),Z1317,Z1317⟩,⟨Z2319,Z6051,Z2319,Z2319⟩,⟨Z3091,(R (R Z7292 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨Z565,Z4100,Z565,Z565⟩,⟨Z1492,Z5167,Z1492,Z1492⟩,⟨(R u113 Z2529 113),Z6492,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3226,(R Z7844 u108 108),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3445,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z738 15),Z4482,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1844 u40 40),(R Z5336 u86 86),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2766,(R (R Z6905 u18 18) u82 82),Z2766,Z2766⟩⟩,⟨⟨(R u65 Z239 65),Z3668,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1096,(R (R (R Z4768 u20 20) u84 84) u86 86),Z1096,Z1096⟩,⟨(R u106 Z2170 106),(R Z5784 u100 100),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2961,(R (R (R Z7222 u18 18) u82 82) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z449 65),Z3863,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1356,(R Z4992 u100 100),Z1356,Z1356⟩,⟨Z2364,Z6136,Z2364,Z2364⟩,⟨(R Z3120 u108 108),Z7586,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z603,Z4188,Z603,Z603⟩,⟨Z1519,(R (R (R Z5196 u20 20) u84 84) u86 86),Z1519,Z1519⟩,⟨(R u49 Z2547 49),(R Z6612 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3248 127)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3517,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u15 Z762 15),(R Z4574 u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,(R Z5413 u86 86),Z1923,Z1923⟩,⟨(R u63 Z2814 63),(R Z6996 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3725,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4814,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2197,Z5862,Z2197,Z2197⟩,⟨Z3004,(R (R Z7239 u18 18) u82 82),Z3004,Z3004⟩⟩,⟨⟨Z486,Z3885,Z486,Z486⟩,⟨(R Z1393 u95 95),(R (R (R Z5057 u20 20) u84 84) u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R Z6199 u18 18) u82 82),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3165 127),(R Z7700 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4234 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R (R Z5222 u20 20) u84 84),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u49 Z2609 49),Z6713,(R u49 Z2609 49),(R u49 Z2609 49)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨Z139,Z3566,Z139,Z139⟩,⟨(R u49 (R u1 Z831 1) 49),Z4678,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2001 u40 40),Z5561,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7051 u18 18) u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z353,Z3764,Z353,Z353⟩,⟨Z1286,Z4907,Z1286,Z1286⟩,⟨Z2249,Z5971,Z2249,Z2249⟩,⟨(R u127 Z3051 127),(R (R Z7257 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4030,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1444 u84 84),(R Z5087 u86 86),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2477,Z6255,Z2477,Z2477⟩,⟨Z3203,Z7730,Z3203,Z3203⟩⟩,⟨⟨Z693,(R Z4290 u86 86),Z693,Z693⟩,⟨(R Z1735 u38 38),(R (R (R Z5248 u20 20) u84 84) u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2669 u20 20),(R (R Z6754 u18 18) u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z721,Z4419,Z721,Z721⟩,⟨Z1817,(R (R Z5305 u20 20) u84 84),Z1817,Z1817⟩,⟨(R u113 Z2727 113),Z6838,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3642,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1049,Z4726,Z1049,Z1049⟩,⟨(R Z2107 u42 42),Z5704,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2927 49),(R (R Z7194 u18 18) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3830,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1324,(R Z4944 u86 86),Z1324,Z1324⟩,⟨Z2339,Z6079,Z2339,Z2339⟩,⟨Z3095,(R Z7348 u108 108),Z3095,Z3095⟩⟩,⟨⟨Z580,Z4116,Z580,Z580⟩,⟨(R Z1496 u95 95),Z5179,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2533 113),(R Z6551 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3232 63),(R Z7848 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3455,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z743 79),Z4498,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1892 u38 38),(R (R Z5374 u86 86) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2776 u38 38),(R (R Z6909 u18 18) u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z258,Z3684,Z258,Z258⟩,⟨(R Z1151 u24 24),(R (R Z4778 u20 20) u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2180 106),Z5823,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2983,(R (R Z7226 u18 18) u82 82),Z2983,Z2983⟩⟩,⟨⟨Z459,Z3873,Z459,Z459⟩,⟨Z1369,(R Z5017 u100 100),Z1369,Z1369⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6156,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3124,(R Z7638 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R Z613 u108 108),(R (R (R Z4192 u20 20) u84 84) u86 86),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u96 Z1530 96),(R (R (R Z5203 u20 20) u84 84) u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2570 113),Z6628,(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 Z3253 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3531,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u79 Z785 79),(R Z4584 u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5486,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2837 127),(R Z7029 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3735,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1236,Z4821,Z1236,Z1236⟩,⟨Z2212,Z5867,Z2212,Z2212⟩,⟨(R u106 Z3008 106),(R (R Z7244 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u106 Z495 106),Z3959,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1404,(R (R (R Z5063 u20 20) u84 84) u100 100),Z1404,Z1404⟩,⟨Z2401,(R (R Z6211 u18 18) u82 82),Z2401,Z2401⟩,⟨Z3182,Z7704,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4244 u20 20) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R (R Z5229 u20 20) u84 84),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2623 113),(R Z6726 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨⟨Z150,Z3578,Z150,Z150⟩,⟨Z917,Z4688,Z917,Z917⟩,⟨(R u104 Z2007 104),Z5573,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2886,(R Z7123 u108 108),Z2886,Z2886⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3771,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1291,Z4920,Z1291,Z1291⟩,⟨Z2259,Z5999,Z2259,Z2259⟩,⟨(R u127 Z3062 127),(R (R Z7264 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4046,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1468,Z5111,Z1468,Z1468⟩,⟨(R Z2503 u108 108),Z6292,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3211,Z7747,Z3211,Z3211⟩⟩,⟨⟨Z702,(R Z4300 u86 86),Z702,Z702⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R (R Z5269 u20 20) u84 84) u100 100),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R Z2673 u20 20),(R (R Z6761 u18 18) u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z727 15),Z4438,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1826,(R (R Z5309 u20 20) u84 84),Z1826,Z1826⟩,⟨(R u113 Z2739 113),(R Z6876 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1070 u86 86),Z4737,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2113 106),(R Z5774 u100 100),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2943 113),(R (R Z7199 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3843,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1333,(R Z4949 u86 86),Z1333,Z1333⟩,⟨Z2343,Z6091,Z2343,Z2343⟩,⟨Z3101,(R Z7439 u108 108),Z3101,Z3101⟩⟩,⟨⟨Z587,(R Z4152 u100 100),Z587,Z587⟩,⟨Z1505,Z5185,Z1505,Z1505⟩,⟨(R u113 Z2537 113),Z6571,(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u63 Z3236 63)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3462,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z748 79),Z4508,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1897,(R (R Z5379 u86 86) u100 100),Z1897,Z1897⟩,⟨(R u102 Z2787 102),(R (R Z6914 u18 18) u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z275,Z3699,Z275,Z275⟩,⟨(R u88 Z1158 88),(R (R Z4783 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R u106 Z2184 106) u108 108),Z5833,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R Z2990 u42 42),(R (R Z7230 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z471,Z3877,Z471,Z471⟩,⟨Z1376,Z5032,Z1376,Z1376⟩,⟨(R u102 Z2383 102),(R (R Z6176 u18 18) u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3140 63),(R Z7679 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4206 u20 20) u84 84),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u96 Z1539 96),(R (R (R Z5207 u20 20) u84 84) u86 86),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2593 u82 82),Z6672,(R Z2593 u82 82),(R Z2593 u82 82)⟩,(R u127 Z3258 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3542,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u79 Z789 79),Z4628,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5531,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2847 127),(R (R Z7042 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3746,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1242,Z4832,Z1242,Z1242⟩,⟨Z2235,Z5872,Z2235,Z2235⟩,⟨Z3018,(R (R Z7248 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u106 Z500 106),(R Z3986 u86 86),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u96 Z1421 96),(R (R Z5069 u20 20) u84 84),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6219 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3194,Z7722,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4250 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5233 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),Z6737,(R u113 Z2634 113),(R u113 Z2634 113)⟩,(R u127 Z3298 127)⟩⟩,⟨⟨⟨Z163,Z3591,Z163,Z163⟩,⟨Z960,Z4698,Z960,Z960⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5580,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7170,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u88 Z385 88),Z3794,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1298,(R (R Z4924 u20 20) u84 84),Z1298,Z1298⟩,⟨(R Z2263 u42 42),(R Z6012 u108 108),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3074,(R (R (R Z7284 u18 18) u82 82) u108 108),Z3074,Z3074⟩⟩,⟨⟨(R u79 Z544 79),Z4068,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1478,Z5137,Z1478,Z1478⟩,⟨(R u49 Z2514 49),Z6328,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3216,Z7764,Z3216,Z3216⟩⟩,⟨⟨Z706,Z4356,Z706,Z706⟩,⟨Z1786,(R (R (R Z5274 u20 20) u84 84) u100 100),Z1786,Z1786⟩,⟨(R Z2695 u84 84),Z6807,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3355,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z711,Z4390,Z711,Z711⟩,⟨Z1808,(R (R Z5290 u20 20) u84 84),Z1808,Z1808⟩,⟨Z2700,Z6827,Z2700,Z2700⟩⟩,⟨⟨(R Z188 u84 84),Z3620,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z965 u84 84),Z4708,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5628,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u88 Z2903 88),(R (R Z7178 u18 18) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u104 Z392 104),Z3814,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1310 u18 18),(R (R Z4932 u20 20) u84 84),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2303,(R (R Z6035 u18 18) u82 82),Z2303,Z2303⟩,⟨Z3087,(R (R Z7289 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z556 79),Z4090,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1483,(R Z5154 u100 100),Z1483,Z1483⟩,⟨(R u113 Z2526 113),Z6443,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3223,Z7813,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3434,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z734 15),Z4466,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1834,(R Z5327 u86 86),Z1834,Z1834⟩,⟨Z2753,(R (R Z6901 u18 18) u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z233 65),Z3663,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1084,Z4763,Z1084,Z1084⟩,⟨(R u106 Z2167 106),(R Z5781 u100 100),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u113 Z2955 113),(R (R Z7217 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3858,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1340 u82 82),Z4974,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2351,Z6124,Z2351,Z2351⟩,⟨Z3115,Z7577,Z3115,Z3115⟩⟩,⟨⟨Z594,Z4176,Z594,Z594⟩,⟨Z1510,(R (R (R Z5193 u20 20) u84 84) u86 86),Z1510,Z1510⟩,⟨(R u49 Z2543 49),Z6600,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3244 63)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z758,(R Z4566 u100 100),Z758,Z758⟩,⟨(R u102 Z1906 102),(R Z5406 u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2801 u86 86),Z6986,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u102 Z291 102),Z3719,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1174,(R Z4795 u86 86),Z1174,Z1174⟩,⟨Z2189,Z5857,Z2189,Z2189⟩,⟨(R u106 Z2997 106),(R (R Z7236 u18 18) u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z483 u42 42),Z3882,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1389 u95 95),Z5050,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u102 Z2388 102),(R (R Z6192 u18 18) u82 82),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3162 127),(R Z7692 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4222 u20 20) u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5218 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),Z6695,(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3559,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z811,Z4642,Z811,Z811⟩,⟨(R u102 Z1969 102),(R Z5548 u100 100),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2859,(R (R (R Z7048 u18 18) u82 82) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z344 79),Z3761,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1282,Z4898,Z1282,Z1282⟩,⟨Z2241,Z5960,Z2241,Z2241⟩,⟨(R u127 Z3045 127),(R (R Z7254 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z506,Z4018,Z506,Z506⟩,⟨(R u96 Z1433 96),(R (R Z5078 u86 86) u100 100),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2454,(R (R Z6228 u18 18) u82 82),Z2454,Z2454⟩,⟨Z3199,Z7727,Z3199,Z3199⟩⟩,⟨⟨Z690,(R (R Z4274 u86 86) u100 100),Z690,Z690⟩,⟨Z1712,(R (R Z5244 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2652,(R (R Z6751 u18 18) u82 82),Z2652,Z2652⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3392,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z718,Z4408,Z718,Z718⟩,⟨(R Z1813 u100 100),(R (R Z5301 u20 20) u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2713 49),Z6835,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3637,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1025,Z4716,Z1025,Z1025⟩,⟨Z2096,Z5683,Z2096,Z2096⟩,⟨(R u49 Z2920 49),(R (R Z7191 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3827,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1318,(R (R Z4936 u20 20) u84 84),Z1318,Z1318⟩,⟨Z2321,Z6059,Z2321,Z2321⟩,⟨Z3092,Z7334,Z3092,Z3092⟩⟩,⟨⟨Z569,Z4104,Z569,Z569⟩,⟨Z1493,Z5168,Z1493,Z1493⟩,⟨(R u113 Z2530 113),Z6527,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3227,(R Z7845 u108 108),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3451,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z739 15),Z4490,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1871,(R Z5339 u86 86),Z1871,Z1871⟩,⟨Z2768,(R (R Z6906 u18 18) u82 82),Z2768,Z2768⟩⟩,⟨⟨Z244,Z3670,Z244,Z244⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z4770 u20 20) u84 84),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u106 Z2171 106),(R Z5785 u100 100),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2965,(R (R Z7223 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z450 65),Z3864,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1357,(R Z5013 u100 100),Z1357,Z1357⟩,⟨(R (R Z2369 u38 38) u42 42),Z6139,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R Z3121 u108 108),Z7604,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z605,(R (R (R Z4189 u20 20) u84 84) u86 86),Z605,Z605⟩,⟨Z1520,(R (R (R (R Z5198 u20 20) u84 84) u86 86) u100 100),Z1520,Z1520⟩,⟨(R u49 Z2549 49),Z6615,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3249 127)⟩⟩,⟨⟨⟨Z88,Z3519,Z88,Z88⟩,⟨(R u15 Z763 15),(R Z4576 u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5414 u86 86),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2815 63),Z6998,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3726,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z4816 u100 100),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2198,Z5863,Z2198,Z2198⟩,⟨(R u106 Z3005 106),(R (R Z7240 u18 18) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z488,Z3886,Z488,Z488⟩,⟨Z1394,(R (R Z5059 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u106 (R u102 Z2392 102) 106),(R (R Z6200 u18 18) u82 82),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3166 127),Z7701,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4238 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R (R Z5223 u20 20) u84 84),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2610 49),(R (R Z6714 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨Z141,Z3572,Z141,Z141⟩,⟨(R u113 (R u65 Z853 65) 113),Z4680,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2002 u40 40),Z5562,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7052 u18 18) u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z354,Z3765,Z354,Z354⟩,⟨Z1287,(R Z4911 u100 100),Z1287,Z1287⟩,⟨Z2250,Z5991,Z2250,Z2250⟩,⟨(R u127 Z3056 127),(R (R (R Z7260 u18 18) u82 82) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4034,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1447,(R Z5092 u100 100),Z1447,Z1447⟩,⟨(R Z2478 u40 40),Z6263,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3208,Z7731,Z3208,Z3208⟩⟩,⟨⟨Z694,(R Z4292 u86 86),Z694,Z694⟩,⟨(R Z1736 u42 42),(R (R Z5254 u20 20) u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2670 u20 20),(R (R Z6755 u18 18) u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3397,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z722,Z4420,Z722,Z722⟩,⟨Z1820,(R (R Z5306 u20 20) u84 84),Z1820,Z1820⟩,⟨(R u113 Z2731 113),(R Z6843 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3644,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1063,Z4728,Z1063,Z1063⟩,⟨(R Z2108 u42 42),(R Z5762 u100 100),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2929 49),(R (R Z7196 u18 18) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3831,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1326,(R Z4946 u86 86),Z1326,Z1326⟩,⟨Z2340,Z6080,Z2340,Z2340⟩,⟨Z3096,Z7349,Z3096,Z3096⟩⟩,⟨⟨Z581,(R (R Z4122 u20 20) u84 84),Z581,Z581⟩,⟨(R Z1497 u95 95),Z5181,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2534 113),(R Z6552 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3233 63),Z7852,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z744 79),Z4500,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1893 u38 38),(R (R Z5376 u86 86) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2778 u38 38),(R (R Z6911 u18 18) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z261,Z3686,Z261,Z261⟩,⟨(R Z1153 u24 24),(R (R Z4780 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2181 106),Z5824,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z2986 u42 42),(R (R Z7227 u18 18) u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z460,Z3874,Z460,Z460⟩,⟨Z1370,(R Z5018 u100 100),Z1370,Z1370⟩,⟨(R u106 Z2380 106),Z6163,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3127 63),Z7640,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4194 u20 20) u84 84),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1533,(R (R (R Z5204 u20 20) u84 84) u86 86),Z1533,Z1533⟩,⟨(R u113 Z2572 113),(R Z6656 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3536,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u79 Z786 79),(R Z4585 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1957 102),Z5495,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2840 127),(R (R Z7038 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3739,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1238,Z4822,Z1238,Z1238⟩,⟨Z2214,Z5868,Z2214,Z2214⟩,⟨(R u106 Z3010 106),(R (R Z7245 u18 18) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z496,Z3978,Z496,Z496⟩,⟨Z1410,(R (R Z5065 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6212 u18 18) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3183,(R Z7707 u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4246 u20 20) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5230 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),Z6727,(R u113 Z2624 113),(R u113 Z2624 113)⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨Z152,Z3581,Z152,Z152⟩,⟨(R Z938 u20 20),Z4692,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z2009 104),Z5576,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u88 Z2889 88),Z7126,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3773,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1292,(R (R (R Z4921 u20 20) u84 84) u86 86),Z1292,Z1292⟩,⟨Z2260,Z6000,Z2260,Z2260⟩,⟨(R u127 Z3063 127),(R (R Z7281 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4052,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1469,Z5112,Z1469,Z1469⟩,⟨(R u49 Z2509 49),Z6300,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3212,(R Z7759 u108 108),Z3212,Z3212⟩⟩,⟨⟨Z703,(R Z4302 u86 86),Z703,Z703⟩,⟨Z1765,(R (R (R Z5271 u20 20) u84 84) u100 100),Z1765,Z1765⟩,⟨Z2678,(R (R Z6762 u18 18) u82 82),Z2678,Z2678⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z728 15),Z4448,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1827,(R (R Z5310 u20 20) u84 84),Z1827,Z1827⟩,⟨(R u113 Z2743 113),(R Z6877 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3651,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1071 u86 86),Z4745,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2115 106),(R Z5775 u100 100),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2946 113),(R (R Z7200 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3847,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1335 u82 82),(R Z4950 u86 86),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2344,Z6095,Z2344,Z2344⟩,⟨Z3106,Z7442,Z3106,Z3106⟩⟩,⟨⟨Z588,Z4168,Z588,Z588⟩,⟨Z1506,Z5187,Z1506,Z1506⟩,⟨(R u113 Z2538 113),Z6572,(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u63 Z3237 63)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3464,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z750 79),Z4510,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1899 102),(R (R Z5380 u86 86) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2790,(R (R Z6915 u18 18) u82 82),Z2790,Z2790⟩⟩,⟨⟨(R u102 Z277 102),Z3701,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u88 Z1159 88),(R Z4785 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R u106 Z2185 106) u108 108),Z5834,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R Z2991 u42 42),(R (R Z7232 u18 18) u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z473,Z3878,Z473,Z473⟩,⟨Z1381,Z5034,Z1381,Z1381⟩,⟨Z2384,(R (R Z6183 u18 18) u82 82),Z2384,Z2384⟩,⟨(R u127 Z3151 127),Z7685,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z618,(R (R (R Z4213 u20 20) u84 84) u100 100),Z618,Z618⟩,⟨(R u96 Z1542 96),(R (R Z5208 u20 20) u84 84),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2594,(R Z6676 u108 108),Z2594,Z2594⟩,(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3543,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4634,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5543 u100 100),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2849 127),(R (R Z7043 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3756,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1259,Z4879,Z1259,Z1259⟩,⟨(R Z2236 u108 108),(R (R Z5886 u18 18) u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3024 63),(R (R Z7249 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 Z501 106),Z3994,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u96 Z1426 96),(R (R Z5070 u20 20) u84 84),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6220 u18 18) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3195,(R Z7723 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z669,(R (R Z4252 u20 20) u84 84),Z669,Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5234 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6743 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3594,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z961,Z4700,Z961,Z961⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5583,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u104 Z2897 104),(R (R Z7173 u18 18) u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u104 Z386 104),Z3797,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1300,(R (R Z4925 u20 20) u84 84),Z1300,Z1300⟩,⟨(R Z2264 u42 42),Z6023,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3079,(R (R (R Z7285 u18 18) u82 82) u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z545 79),Z4072,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1479,(R Z5149 u100 100),Z1479,Z1479⟩,⟨(R u49 Z2515 49),(R Z6332 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3218,Z7766,Z3218,Z3218⟩⟩,⟨⟨Z707,Z4364,Z707,Z707⟩,⟨Z1787,(R (R (R Z5275 u20 20) u84 84) u100 100),Z1787,Z1787⟩,⟨(R (R Z2696 u84 84) u100 100),Z6816,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3335⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30748 ok30748)
