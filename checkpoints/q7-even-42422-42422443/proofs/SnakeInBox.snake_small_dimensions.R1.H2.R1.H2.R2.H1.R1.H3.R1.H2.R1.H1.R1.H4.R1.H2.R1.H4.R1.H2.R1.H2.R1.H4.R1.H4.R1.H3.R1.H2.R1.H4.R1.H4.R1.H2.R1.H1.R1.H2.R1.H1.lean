import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s39047 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408207) (lf 9002812830075578630164) (lf 57349)) (node (lf 1237135) (lf 837753097467133968) (lf 9003056046445689634876) (lf 1237135)) (node (lf 1663051) (lf 123151745286196) (lf 1663051) (lf 1663051)) (node (lf 68727329415221) (lf 13288333382) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9740205143286557491204) (lf 3416479) (lf 101166210285606) (lf 9740205143286557491204)) (node (lf 61026049810471) (lf 136347495825424) (lf 115462680281170) (lf 61026049810471)) (node (lf 103366625961301253300994070) (lf 1135020364117164096) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153058410180968632) (lf 6789068426640514777096) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12013723795) (lf 107212853215260) (lf 7305739413381651562546) (lf 12013723795)) (node (lf 66524279136309) (lf 1116976278525575192) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876131) (lf 74773166751752) (lf 1876131) (lf 1876131)) (node (lf 8658067521) (lf 8707754990291166740488) (lf 8658067521) (lf 8658067521))) (node (node (lf 828750302635278484) (lf 1116999922454822970) (lf 9002893914660080746552) (lf 828750302635278484)) (node (lf 11806492703664705568800) (lf 7516618798) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8255283307) (lf 12819185706) (lf 8255283307) (lf 8255283307)) (node (lf 3309863) (lf 103363488743436) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204363) (lf 3277145) (lf 9002857866071852417044) (lf 1204363)) (node (lf 15100813469) (lf 85769423388688) (lf 13960249412) (lf 15100813469)) (node (lf 182526178574404) (lf 117655261069364) (lf 182526178574404) (lf 182526178574404)) (node (lf 1135043461982863588) (lf 127557309030504) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5033517067) (lf 10939662403) (lf 891803991590617126) (lf 5033517067)) (node (lf 133603213598867) (lf 900803493190025240) (lf 8707908153360427843666) (lf 133603213598867)) (node (lf 66526963769417) (lf 963880278936961096) (lf 66526963769417) (lf 66526963769417)) (node (lf 9298289549712696230074) (lf 91268592222216) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537312403) (lf 4496818222) (lf 7305793456577180106802) (lf 10537312403)) (node (lf 33539064487979) (lf 837755296490618908) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852630117) (lf 909832137485139980) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 1062924286098604040) (lf 3285391) (lf 3285391))) (node (node (lf 12550643867) (lf 136352529055808) (lf 1062963873617641528) (lf 12550643867)) (node (lf 1630279) (lf 109955995140142) (lf 1630279) (lf 1630279)) (node (lf 7584194667) (lf 12819251250) (lf 7584194667) (lf 7584194667)) (node (lf 3277107) (lf 7748542315054057996300) (lf 3277107) (lf 3277107)))) (node (node (node (lf 565253) (lf 3195235) (lf 8707773011286746021908) (lf 565253)) (node (lf 12282290311) (lf 102258474123280) (lf 909835982286176326) (lf 12282290311)) (node (lf 8781650092566125265038) (lf 100063074844726) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577781975) (lf 127550328922200) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140957189) (lf 136350381572112) (lf 127554489745446) (lf 1140957189)) (node (lf 7852204085) (lf 1134990677303001112) (lf 7852204085) (lf 7852204085)) (node (lf 1126021967331868826) (lf 9298140915524447191126) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 139104664527037) (lf 8707664918298619166728) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12282175639) (lf 109962102112308) (lf 1044949474705473586) (lf 12282175639)) (node (lf 9224227824150620029098) (lf 9150422815860589019164) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274535) (lf 846758100181942292) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 666609716570521612) (lf 3490065) (lf 3490065))) (node (node (lf 10478020865789331144716) (lf 1135020366734786638) (lf 7748515319844572790844) (lf 10478020865789331144716)) (node (lf 7896134315035445444742) (lf 1135020364117164078) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943823) (lf 1044936275599810616) (lf 16040943823) (lf 16040943823)) (node (lf 3506491) (lf 129751768203276) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134560903) (lf 3539313) (lf 9003056024455457079316) (lf 10134560903)) (node (lf 1342130966160039946) (lf 113254932676624) (lf 8707908146763358076998) (lf 1342130966160039946)) (node (lf 16309248211) (lf 1116994970222854202) (lf 16309248211) (lf 16309248211)) (node (lf 113643749955258445950812216) (lf 6124949611188743929864) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1224988445433233416) (lf 963859940656201752) (lf 936856486041649194) (lf 1224988445433233416)) (node (lf 93696104730989123407757334) (lf 1116976278525181976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 140752589668560) (lf 765686709819359240) (lf 140752589668560) (lf 140752589668560)) (node (lf 115457138689183988937637950) (lf 103363220307976) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 48932092846089) (lf 981884785264377910) (lf 7453331383668640809016) (lf 48932092846089)) (node (lf 12685107357) (lf 8265105201110486532124) (lf 12685107357) (lf 12685107357)) (node (lf 66528037642313) (lf 1044916484390510612) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490077) (lf 7231925394598193938444) (lf 3490077) (lf 3490077))) (node (node (lf 270359) (lf 1135026965952036954) (lf 9002920938456868274236) (lf 270359)) (node (lf 12101532535098123534344) (lf 900819985864507444) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7986896947) (lf 945863680263340100) (lf 7986896947) (lf 7986896947)) (node (lf 3162439) (lf 6789167512429386874900) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548871) (lf 3162451) (lf 828743701202665492) (lf 548871)) (node (lf 1318945) (lf 981868287690473488) (lf 108864805060676) (lf 1318945)) (node (lf 129207314800843) (lf 927851479636181044) (lf 129207314800843) (lf 129207314800843)) (node (lf 13724936103172250681444) (lf 114362766057546) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13490004103) (lf 3539325) (lf 936852087726637094) (lf 13490004103)) (node (lf 91277957943849737030778894) (lf 6862891440528599253016) (lf 127557308317784) (lf 91277957943849737030778894)) (node (lf 135804116066455) (lf 1135024762163740736) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615707) (lf 7453151213295266594824) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161436819) (lf 963877533110681628) (lf 8560118010396182773810) (lf 14161436819)) (node (lf 35737953542169) (lf 819740897712652316) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892515) (lf 1044909887320743944) (lf 1892515) (lf 1892515)) (node (lf 8657969249) (lf 8707773004689676255240) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269787) (lf 109964249595968) (lf 108863999754296) (lf 1269787)) (node (lf 680003) (lf 1008906378532012078) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 860288695843356722) (lf 16040960235) (lf 16040960235)) (node (lf 3244331) (lf 936856484028383244) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3391835) (lf 7748515297854340235284) (lf 1597587)) (node (lf 1400995) (lf 100059182383120) (lf 8560235113882099269700) (lf 1400995)) (node (lf 1695823) (lf 1117012562409111604) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 134154378797172) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624254603) (lf 10939121680) (lf 909818390100131878) (lf 13624254603)) (node (lf 1089973376418857106) (lf 83570400280600) (lf 1062977062656868440) (lf 1089973376418857106)) (node (lf 12691900407449987498056) (lf 9298140907827865796680) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 14020102025499227619436) (lf 765686709349597192) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10537312389) (lf 119857706909742) (lf 8560172053591711318066) (lf 10537312389)) (node (lf 67623924949035) (lf 963856087936040988) (lf 67623924949035) (lf 67623924949035)) (node (lf 958565) (lf 12818939916) (lf 958565) (lf 958565)) (node (lf 3350935) (lf 134149546344456) (lf 3350935) (lf 3350935))) (node (node (lf 12550627467) (lf 1008916278633300040) (lf 12348751928) (lf 12550627467)) (node (lf 98531217785703672605851654) (lf 123151745286190) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389533805) (lf 860290895269298232) (lf 8389533805) (lf 8389533805)) (node (lf 3506485) (lf 114358605250572) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000375941) (lf 3178857) (lf 1062963871201722388) (lf 10000375941)) (node (lf 1368201) (lf 117653515960336) (lf 13960265798) (lf 1368201)) (node (lf 15034097870) (lf 9150485880549023481910) (lf 15034097870) (lf 15034097870)) (node (lf 2039929) (lf 15570108479) (lf 2039929) (lf 2039929))) (node (node (lf 85771370446980) (lf 107212584632344) (lf 6936777505910978658346) (lf 85771370446980)) (node (lf 7852171285) (lf 8043600154838469885976) (lf 7852171285) (lf 7852171285)) (node (lf 778331) (lf 1117010363386036310) (lf 778331) (lf 778331)) (node (lf 1153060609606910140) (lf 7305739390291907379208) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12282159239) (lf 123156241842228) (lf 11946098738) (lf 12282159239)) (node (lf 1548349) (lf 963856087936139292) (lf 1548349) (lf 1548349)) (node (lf 16577798375) (lf 891794096455729172) (lf 16577798375) (lf 16577798375)) (node (lf 3195157) (lf 6567788564747913576460) (lf 3195157) (lf 3195157))) (node (node (lf 103914386186381) (lf 1008923977362178134) (lf 8707746011679214305340) (lf 103914386186381)) (node (lf 1646665) (lf 1135024762163740718) (lf 1646665) (lf 1646665)) (node (lf 70926084186217) (lf 114362028621884) (lf 70926084186217) (lf 70926084186217)) (node (lf 3375425) (lf 9003074034455920082956) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355835527) (lf 3309941) (lf 6789203551122010554406) (lf 13355835527)) (node (lf 129205167022219) (lf 7516717072) (lf 1062963874825601098) (lf 129205167022219)) (node (lf 14161584277) (lf 8265105217603160948794) (lf 14161584277) (lf 14161584277)) (node (lf 136905775554793) (lf 7231754255613330292744) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1204243) (lf 1008895936929988632) (lf 9002893906963499352106) (lf 1204243)) (node (lf 135802102669479) (lf 900803495874592792) (lf 135802102669479) (lf 135802102669479)) (node (lf 843877) (lf 828737104602660872) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 7453367386077380771848) (lf 2105535) (lf 2105535))) (node (node (lf 84628054252196339615170568) (lf 1116999922186387510) (lf 103366441533496) (lf 84628054252196339615170568)) (node (lf 138551150198940) (lf 9298167905236374257692) (lf 138551150198940) (lf 138551150198940)) (node (lf 13282196222757368004680) (lf 846767995786592294) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473695) (lf 6936804511016068513804) (lf 3473695) (lf 3473695))) (node (node (lf 778267) (lf 1117015865977405536) (lf 1044949475376562236) (lf 778267)) (node (lf 128107132035271) (lf 1135007169977434164) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577896691) (lf 13154115652) (lf 16577896691) (lf 16577896691)) (node (lf 3293511) (lf 93468420816916) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 9002839851673342902292) (lf 1138821)) (node (lf 6509830173) (lf 1134990677302771728) (lf 7748542345840383574084) (lf 6509830173)) (node (lf 981897982089117834) (lf 109958679560244) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13724936101522781798452) (lf 1044946171204460618) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13490135177) (lf 3441023) (lf 9002857875967457067046) (lf 13490135177)) (node (lf 63225610018867) (lf 8264843990133075312664) (lf 15839395948) (lf 63225610018867)) (node (lf 1108007568553853078) (lf 1117015860944044096) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599019) (lf 81372987424776) (lf 16980599019) (lf 16980599019))) (node (node (lf 29139004497941) (lf 89620667564060) (lf 7305757427780161077298) (lf 29139004497941)) (node (lf 11511308765289750364184) (lf 927827290380156956) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1990851) (lf 860268902083624972) (lf 1990851) (lf 1990851)) (node (lf 17249050849) (lf 13959757832) (lf 17249050849) (lf 17249050849))) (node (node (lf 6107144219) (lf 117660831105088) (lf 936859785516105784) (lf 6107144219)) (node (lf 1728707) (lf 102258876825646) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 882803389875388466) (lf 16040943819) (lf 16040943819)) (node (lf 3359023) (lf 8560172032700990390284) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 8707745989688981749780) (lf 1409359877)) (node (lf 19596607492) (lf 113254932529168) (lf 1044942872669519940) (lf 19596607492)) (node (lf 131405666967755) (lf 136347495825460) (lf 131405666967755) (lf 131405666967755)) (node (lf 7986798647) (lf 14093639762) (lf 7986798647) (lf 7986798647))) (node (node (lf 13624369291) (lf 10939269136) (lf 13960003622) (lf 13624369291)) (node (lf 4094074931) (lf 837753097467363352) (lf 134155988795496) (lf 4094074931)) (node (lf 12691900407449987383320) (lf 1117002666804641864) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 14020088513050675347516) (lf 7231925392399170682888) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1677910023) (lf 10939662382) (lf 8560181060790966075442) (lf 1677910023)) (node (lf 94905178124558541550600218) (lf 1134992876326256668) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638241477) (lf 1098983321835044876) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 6567707499954620760076) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 1117002669690388552) (lf 127555697705016) (lf 15944730714125)) (node (lf 127007486189767) (lf 927851479636181038) (lf 127007486189767) (lf 127007486189767)) (node (lf 138554371817700) (lf 891813887665029176) (lf 138554371817700) (lf 138554371817700)) (node (lf 3506487) (lf 1098992667683880972) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1105927) (lf 3244397) (lf 9932832788) (lf 1105927)) (node (lf 1515657) (lf 136347495333904) (lf 115462009143366) (lf 1515657)) (node (lf 63228026183699) (lf 9150593966940080570422) (lf 63228026183699) (lf 63228026183699)) (node (lf 70926621122649) (lf 15838576735) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 3154255887) (lf 819738699561877528) (lf 7453313361573549899818) (lf 3154255887)) (node (lf 31339772698647) (lf 837753097870065688) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827035) (lf 1117015860944175200) (lf 1827035) (lf 1827035)) (node (lf 1056887) (lf 8560117987306438590472) (lf 1056887) (lf 1056887))) (node (node (lf 1253401) (lf 136347495456820) (lf 127555295051826) (lf 1253401)) (node (lf 33539064504349) (lf 1134992876326354972) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040911015) (lf 114359142178836) (lf 16040911015) (lf 16040911015)) (node (lf 3424537) (lf 7305658327697637818380) (lf 3424537) (lf 3424537))) (node (node (lf 103914386137229) (lf 1135024764781297750) (lf 891816086218522684) (lf 103914386137229)) (node (lf 57730333745223) (lf 123152819290158) (lf 57730333745223) (lf 57730333745223)) (node (lf 1657395039200723052) (lf 1044938474623066172) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3506497) (lf 7231871355800711905300) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 936846590168416294) (lf 7305658333200028598407)) (node (lf 1941675) (lf 109958679560208) (lf 13556711498) (lf 1941675)) (node (lf 14094467220) (lf 963880277192015936) (lf 14094467220) (lf 14094467220)) (node (lf 141303956283577) (lf 630578720528236552) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5570207763) (lf 1116999920173121560) (lf 11409227818) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 8265105198911463276568) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843843) (lf 891817738707189768) (lf 843843) (lf 843843)) (node (lf 2023663) (lf 107761266884616) (lf 2023663) (lf 2023663))) (node (node (lf 101715094462613) (lf 107214866481210) (lf 7305793459875714990136) (lf 101715094462613)) (node (lf 516151) (lf 100059182432302) (lf 516151) (lf 516151)) (node (lf 16712016103) (lf 11140849702) (lf 16712016103) (lf 16712016103)) (node (lf 3195173) (lf 7748461250260765179916) (lf 3195173) (lf 3195173))) (node (node (lf 1319067) (lf 136352529055856) (lf 12617187388) (lf 1319067)) (node (lf 114912455598217) (lf 1008908577555300404) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577880275) (lf 1062957271447494724) (lf 16577880275) (lf 16577880275)) (node (lf 3162443) (lf 7231925398996240449556) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 936852086518677524) (lf 1138823)) (node (lf 4362346513) (lf 85766202163216) (lf 8707773037675025088580) (lf 4362346513)) (node (lf 7315480645) (lf 113257214492724) (lf 7315480645) (lf 7315480645)) (node (lf 16980549875) (lf 13959422040) (lf 16980549875) (lf 16980549875))) (node (node (lf 2885787659) (lf 10939293712) (lf 8560172046994641551398) (lf 2885787659)) (node (lf 11289920815357093109778) (lf 83566373748760) (lf 1099008065410072684) (lf 11289920815357093109778)) (node (lf 53332287348761) (lf 1135043453861691456) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846315707) (lf 6567788562548890320904) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182836931262867980292) (lf 10939170862) (lf 103366038880306) (lf 10182836931262867980292)) (node (lf 136901614297241) (lf 85769423536156) (lf 136901614297241) (lf 136901614297241)) (node (lf 7315726437) (lf 860290892316508172) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 115457848393736) (lf 3187075) (lf 3187075))) (node (node (lf 6107389979) (lf 123158389325888) (lf 945870283305795640) (lf 6107389979)) (node (lf 13490495621) (lf 1008908577555300398) (lf 13490495621) (lf 13490495621)) (node (lf 15772246187) (lf 114361155444786) (lf 15772246187) (lf 15772246187)) (node (lf 3522863) (lf 108861046964236) (lf 3522863) (lf 3522863)))) (node (node (node (lf 106501) (lf 3490145) (lf 8560181044298291658772) (lf 106501)) (node (lf 30239724199943) (lf 7516569616) (lf 129755526299716) (lf 30239724199943)) (node (lf 131405532717255) (lf 927841584031465526) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130775) (lf 1098993770618060882) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944059559947) (lf 117658683621392) (lf 11140792358) (lf 15944059559947)) (node (lf 64324987412501) (lf 963853888912785432) (lf 64324987412501) (lf 64324987412501)) (node (lf 12765696389844703002650) (lf 1117005965339525198) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 139105067180221) (lf 7748434226463977652232) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 5838659591) (lf 100066497314868) (lf 8560199075189475590194) (lf 5838659591)) (node (lf 102816351084699) (lf 837755296893321244) (lf 102816351084699) (lf 102816351084699)) (node (lf 1099008067021611204) (lf 801722103908155412) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3375377) (lf 7305577262904345001996) (lf 3375377) (lf 3375377))) (node (node (lf 85835946946058649289785356) (lf 981897979403911246) (lf 9003056044246666379320) (lf 85835946946058649289785356)) (node (lf 127007083520135) (lf 1117002666804314158) (lf 127007083520135) (lf 127007083520135)) (node (lf 7584211023) (lf 105015709204536) (lf 7584211023) (lf 7584211023)) (node (lf 3359035) (lf 1044912086343942156) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 3441009) (lf 127553281785876) (lf 4764803079)) (node (lf 127555698213000) (lf 102258876825616) (lf 1098987168514900038) (lf 127555698213000)) (node (lf 12470512453668770955282) (lf 927843783054721082) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 70926620893241) (lf 1062977062656868447) (lf 70926620893241) (lf 70926620893241))) (node (node (lf 13892706439) (lf 89620398735384) (lf 846770194340085802) (lf 13892706439)) (node (lf 65424633258023) (lf 963853888912883736) (lf 65424633258023) (lf 65424633258023)) (node (lf 12987084341976450662432) (lf 860264503768612872) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1007727) (lf 7305757404690416893960) (lf 1007727) (lf 1007727))) (node (node (lf 31337759285257) (lf 837769597188259894) (lf 9003056040948131495986) (lf 31337759285257)) (node (lf 68723839311925) (lf 9150485866255372320796) (lf 68723839311925) (lf 68723839311925)) (node (lf 9076870068535266164902) (lf 81370236518420) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375389) (lf 9002758782482003574796) (lf 3375389) (lf 3375389))) (node (node (lf 846764701413228684) (lf 119857707090010) (lf 909830484728037436) (lf 846764701413228684)) (node (lf 48933166948361) (lf 138546787516462) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986913395) (lf 909834889686761540) (lf 7986913395) (lf 7986913395)) (node (lf 3195205) (lf 747678907909849108) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 9002812839971183280166) (lf 40133852274697)) (node (lf 1941645) (lf 1008923970718318608) (lf 127556905664586) (lf 1941645)) (node (lf 16376168596) (lf 1117002666804314176) (lf 16376168596) (lf 16376168596)) (node (lf 9445854497302812360888) (lf 9002641686692668473352) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10134659219) (lf 89620667072540) (lf 134151828045866) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 9150566928849641881624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 114362028195848) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 936857583271591944) (lf 2105473) (lf 2105473))) (node (node (lf 101715094446217) (lf 1008908582051905594) (lf 882806687940509752) (lf 101715094446217)) (node (lf 11806208975238779568160) (lf 113254932578350) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638241481) (lf 882810541734133802) (lf 15638241481) (lf 15638241481)) (node (lf 3326245) (lf 8707691942095406694412) (lf 3326245) (lf 3326245))) (node (node (lf 1269911) (lf 702645106632753168) (lf 127555966140476) (lf 1269911)) (node (lf 936859236700815496) (lf 109955995140148) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16309182643) (lf 114362497622086) (lf 16309182643) (lf 16309182643)) (node (lf 3375437) (lf 801722103438393364) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 90117) (lf 3457359) (lf 6936804515414115024916) (lf 90117)) (node (lf 1564823) (lf 83567178874896) (lf 7453376426261984362564) (lf 1564823)) (node (lf 6107553867) (lf 7516717108) (lf 6107553867) (lf 6107553867)) (node (lf 68727597867061) (lf 1044943978019749958) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9740205143287027277828) (lf 3441021) (lf 9002839861568947552294) (lf 9740205143287027277828)) (node (lf 11142112669538808283150) (lf 702645107840745496) (lf 14094565458) (lf 11142112669538808283150)) (node (lf 103367511432038939215151126) (lf 981902372551442496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 6936642379230459625480) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 900809546141335580) (lf 936849889508655154) (lf 14161207443)) (node (lf 35737953558553) (lf 1134990677303492632) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925351) (lf 12818907144) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 9002902895471056437256) (lf 8658034801) (lf 8658034801))) (node (node (lf 828746454143238280) (lf 1135009371618508858) (lf 7453376419664914595896) (lf 828746454143238280)) (node (lf 565315) (lf 136347495333934) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 11409285162) (lf 7315742795) (lf 7315742795)) (node (lf 3326247) (lf 8560136003903971360780) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335435) (lf 3293529) (lf 7305793440084505690132) (lf 1335435)) (node (lf 15100813465) (lf 1116978477548142608) (lf 1044949475913433156) (lf 15100813465)) (node (lf 182523896823820) (lf 1135024762163740724) (lf 182523896823820) (lf 182523896823820)) (node (lf 2023543) (lf 127557308317791) (lf 2023543) (lf 2023543))) (node (node (lf 9597722763) (lf 136350381572163) (lf 108862791794726) (lf 9597722763)) (node (lf 837769598262853778) (lf 927825091356901400) (lf 15570108504) (lf 837769598262853778)) (node (lf 53332287234073) (lf 9150548940839411433544) (lf 53332287234073) (lf 53332287234073)) (node (lf 2072701) (lf 6936741458422261956616) (lf 2072701) (lf 2072701))) (node (node (lf 86321931657349) (lf 13086752814) (lf 936856486578520114) (lf 86321931657349)) (node (lf 33539064422427) (lf 85766202359836) (lf 33539064422427) (lf 33539064422427)) (node (lf 7315693637) (lf 114362028228620) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 1098953083654438920) (lf 3293443) (lf 3293443))) (node (node (lf 14698127515) (lf 138549404860480) (lf 1098992670636671032) (lf 14698127515)) (node (lf 47834058006599) (lf 113254932676654) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389501035) (lf 1044940128856637490) (lf 8389501035) (lf 8389501035)) (node (lf 3309875) (lf 909804096448970764) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9463472261) (lf 3228003) (lf 114359142121492) (lf 9463472261)) (node (lf 15503646887) (lf 4295393296) (lf 111063962566726) (lf 15503646887)) (node (lf 8781650092016033906830) (lf 1116992771199598646) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781943) (lf 129749620555839) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946296333) (lf 138549404860432) (lf 9003056034351061729318) (lf 1946296333)) (node (lf 4094074901) (lf 819738699360550936) (lf 4094074901) (lf 4094074901)) (node (lf 1126021967331803290) (lf 1008923971792142422) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153060609606975724) (lf 9002812823478508863496) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14429659287) (lf 117658683621428) (lf 1098992670234017842) (lf 14429659287)) (node (lf 9224227824150620029082) (lf 9297996768450533867548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7986798631) (lf 882810540257738772) (lf 7986798631) (lf 7986798631)) (node (lf 3522833) (lf 81373255860236) (lf 3522833) (lf 3522833))) (node (node (lf 10478020867438799912972) (lf 981902377450422358) (lf 882808886963765308) (lf 10478020867438799912972)) (node (lf 8486430125394151096454) (lf 1008923970718318638) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911055) (lf 1062950674377728056) (lf 16040911055) (lf 16040911055)) (node (lf 3522875) (lf 134149814779916) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208302727) (lf 3178869) (lf 9003074038853966594068) (lf 11208302727)) (node (lf 1342130966965346314) (lf 117653516058640) (lf 9003056051943247773766) (lf 1342130966965346314)) (node (lf 14698569875) (lf 1135009369000771642) (lf 14698569875) (lf 14698569875)) (node (lf 113643491687329514818043960) (lf 6567671468958578475016) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1224996691971784716) (lf 963877532842246168) (lf 7748515309948968140842) (lf 1224996691971784716)) (node (lf 101717107957927) (lf 1134990677303099416) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709957996704) (lf 860285394489851912) (lf 123709957996704) (lf 123709957996704)) (node (lf 2105595) (lf 8560136001704948105224) (lf 2105595) (lf 2105595))) (node (node (lf 84626873552489231146975240) (lf 1008913531129298998) (lf 936852088934596664) (lf 84626873552489231146975240)) (node (lf 16980091067) (lf 9150548916650155622428) (lf 16980091067) (lf 16980091067)) (node (lf 108807751488355205487820872) (lf 1062954525352886292) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522845) (lf 801717705391882252) (lf 3522845) (lf 3522845))) (node (node (lf 270351) (lf 123156241973344) (lf 945870283574231100) (lf 270351)) (node (lf 114912455614661) (lf 1008906378532012084) (lf 114912455614661) (lf 114912455614661)) (node (lf 8255332435) (lf 107764958036036) (lf 8255332435) (lf 8255332435)) (node (lf 3211591) (lf 6936741465019331723284) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155659) (lf 3195219) (lf 101165002326036) (lf 155659)) (node (lf 2214830105) (lf 1008889885857349648) (lf 8560181070686570725444) (lf 2214830105)) (node (lf 129206509461643) (lf 963880277192015924) (lf 129206509461643) (lf 129206509461643)) (node (lf 112434676557187077582389300) (lf 945866985240674378) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10268778629) (lf 3359103) (lf 846767995316830246) (lf 10268778629)) (node (lf 1466419) (lf 702645109048705048) (lf 129756331606104) (lf 1466419)) (node (lf 1108007568553951430) (lf 1008926169741606976) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615675) (lf 936830095480487944) (lf 8389615675) (lf 8389615675))) (node (node (lf 1220629) (lf 981874339434151964) (lf 8707691962986127622194) (lf 1220629)) (node (lf 66524816023605) (lf 837755296490569756) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990891) (lf 1062954524547579912) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 9002920909869565952008) (lf 8657969217) (lf 8657969217))) (node (node (lf 1946378259) (lf 113260637044800) (lf 8560181064089500958776) (lf 1946378259)) (node (lf 1614019) (lf 100063074762798) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 860290894866645042) (lf 16846266603) (lf 16846266603)) (node (lf 3260715) (lf 7748515293456293724172) (lf 3260715) (lf 3260715)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 882786896731209748) (lf 7158066364012550996100)) (node (lf 1466531) (lf 102258474074128) (lf 8707809066472044118084) (lf 1466531)) (node (lf 12322920488879339945998) (lf 123152819290164) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986896983) (lf 115461539430482) (lf 7986896983) (lf 7986896983))) (node (node (lf 11476787339) (lf 10939170832) (lf 9002920926362240368678) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 1116976278525034520) (lf 1099005860212703320) (lf 8929061901273685835922)) (node (lf 12691792317210438467608) (lf 1008916275210747976) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 114852675792889672658419772) (lf 9002776794681489833992) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 702645114753925252) (lf 123156241842222) (lf 9002893911361545863218) (lf 702645114753925252)) (node (lf 67623924883483) (lf 1008892084880834588) (lf 67623924883483) (lf 67623924883483)) (node (lf 827461) (lf 9396019212) (lf 827461) (lf 827461)) (node (lf 3482023) (lf 8707908112678497615880) (lf 3482023) (lf 3482023))) (node (node (lf 14698111115) (lf 1008916280780783688) (lf 1044936275599753272) (lf 14698111115)) (node (lf 98531217821732469624815622) (lf 7516717102) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429788193594314408036) (lf 846777891391242296) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359031) (lf 13959790604) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 1098992668220751892) (lf 13221601413)) (node (lf 1908903) (lf 119852807651344) (lf 1044949476047650886) (lf 1908903)) (node (lf 123159329751240) (lf 9298059833138968330294) (lf 123159329751240) (lf 123159329751240)) (node (lf 66528440393833) (lf 15570821224) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1171471) (lf 89620398637080) (lf 8560090984400371990570) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 8264961083723387158552) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778327) (lf 1135024762163953750) (lf 778327) (lf 778327)) (node (lf 1139548161054703804) (lf 936849886690082824) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14429642887) (lf 123158389325876) (lf 1044932977064869938) (lf 14429642887)) (node (lf 35738222026805) (lf 1008892084880932892) (lf 35738222026805) (lf 35738222026805)) (node (lf 15638257863) (lf 909832138022010900) (lf 15638257863) (lf 15638257863)) (node (lf 3277077) (lf 6789149493632830849036) (lf 3277077) (lf 3277077))) (node (node (lf 88521223348365) (lf 117658683834454) (lf 9002893916859104002108) (lf 88521223348365)) (node (lf 48933166964805) (lf 1008926169741606958) (lf 48933166964805) (lf 48933166964805)) (node (lf 13577380161132323242088) (lf 105015977639996) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3408193) (lf 6272640663966070390804) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208417415) (lf 3342709) (lf 6936777503711955402790) (lf 11208417415)) (node (lf 1053944578863022218) (lf 136347495432208) (lf 1098992671844630602) (lf 1053944578863022218)) (node (lf 16443400341) (lf 9298167921729048674362) (lf 16443400341) (lf 16443400341)) (node (lf 136905775554745) (lf 7305541231908302716936) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1543675923) (lf 1008913529116033048) (lf 114360618516522) (lf 1543675923)) (node (lf 100617327796375) (lf 9150485864056349065240) (lf 100617327796375) (lf 100617327796375)) (node (lf 942181) (lf 860290892048072712) (lf 942181) (lf 942181)) (node (lf 2056439) (lf 936856483759947784) (lf 2056439) (lf 2056439))) (node (node (lf 84628054252200188107210760) (lf 1135007172595253302) (lf 8560136028093227171896) (lf 84628054252200188107210760)) (node (lf 1564735) (lf 1116978477548830748) (lf 1564735) (lf 1564735)) (node (lf 13282196226605860044872) (lf 882796792805621798) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3490079) (lf 7231952416195958210572) (lf 3490079) (lf 3490079))) (node (node (lf 188431) (lf 1135030262339436640) (lf 1062963873886076988) (lf 188431)) (node (lf 114912455614601) (lf 102258876825652) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846332147) (lf 1044942878508122180) (lf 16846332147) (lf 16846332147)) (node (lf 3342663) (lf 8560054943508725055508) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 7231970434992514236436) (lf 1204357)) (node (lf 2214797329) (lf 85764994203664) (lf 909834882774548548) (lf 2214797329)) (node (lf 1053955576127045770) (lf 1117002666804314164) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13724936103172250566708) (lf 1062960575552520266) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 900803497552822404) (lf 3473791) (lf 936856485773213734) (lf 900803497552822404)) (node (lf 63225475784723) (lf 702645112269930520) (lf 16376266868) (lf 63225475784723)) (node (lf 9076798001593970114710) (lf 1135030259721961536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 8559955857719852957704) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182728842672787832836) (lf 1116982328255512604) (lf 7453331380370105925682) (lf 10182728842672787832836)) (node (lf 11511308769138242404376) (lf 963856087935991836) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1990819) (lf 860280996711710732) (lf 1990819) (lf 1990819)) (node (lf 17249018081) (lf 1044949471886901256) (lf 17249018081) (lf 17249018081))) (node (node (lf 3959644179) (lf 119857706909760) (lf 909828285704781880) (lf 3959644179)) (node (lf 1613893) (lf 900822184887795758) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 891817741525762098) (lf 16040943787) (lf 16040943787)) (node (lf 3440943) (lf 9002893890470824935436) (lf 3440943) (lf 3440943)))) (node (node (node (lf 73733) (lf 3408225) (lf 9002893894868871446548) (lf 73733)) (node (lf 160535408967684) (lf 117653515911184) (lf 1062957271447437380) (lf 160535408967684)) (node (lf 114912858300559) (lf 138546787516468) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986667575) (lf 1044950575089516626) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624500363) (lf 13086752784) (lf 1044949473900167206) (lf 13624500363)) (node (lf 33538661834773) (lf 83567179104280) (lf 134156257230956) (lf 33538661834773)) (node (lf 1794139) (lf 1135017065582559304) (lf 1794139) (lf 1794139)) (node (lf 14020102025498824900668) (lf 7305712368694143107080) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 3691192343) (lf 136350381572142) (lf 8707755013380910923826) (lf 3691192343)) (node (lf 103916399648939) (lf 819740898383806492) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443613413) (lf 747678908379611156) (lf 16443613413) (lf 16443613413)) (node (lf 3260681) (lf 6789068428839538032652) (lf 3260681) (lf 3260681))) (node (node (lf 33537051025429) (lf 1117002671837872200) (lf 129754720993336) (lf 33537051025429)) (node (lf 113812943986823) (lf 963880277192015918) (lf 113812943986823) (lf 113812943986823)) (node (lf 1957999) (lf 114362028589112) (lf 1957999) (lf 1957999)) (node (lf 3522871) (lf 115458116829196) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1044916484390453268) (lf 1006706695)) (node (lf 1908921) (lf 138546787024912) (lf 13288276038) (lf 1908921)) (node (lf 12470512453668972421186) (lf 1116992771199991862) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528306077785) (lf 16376127604) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5301739535) (lf 878301993096364056) (lf 8707691958588081111082) (lf 5301739535)) (node (lf 65424767508519) (lf 9297996766251510611992) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827031) (lf 9298276029010826690656) (lf 1827031) (lf 1827031)) (node (lf 1056879) (lf 8707691939896383438856) (lf 1056879) (lf 1056879))) (node (node (lf 48929945346069) (lf 136352529055796) (lf 129754318340146) (lf 48929945346069)) (node (lf 68723570860085) (lf 7896107269240841109532) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577781959) (lf 945860935041040404) (lf 16577781959) (lf 16577781959)) (node (lf 3490073) (lf 936839991353720844) (lf 3490073) (lf 3490073))) (node (node (lf 6936696433977169445004) (lf 1135024766928781398) (lf 108864268189756) (lf 6936696433977169445004)) (node (lf 48933166964745) (lf 1117015860944044078) (lf 48933166964745) (lf 48933166964745)) (node (lf 1657395039200723048) (lf 1098981670956818492) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3522881) (lf 7305658332095684329492) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 3473785) (lf 801731999043043366) (lf 1122313)) (node (lf 12684976269) (lf 1117002666804314128) (lf 1044946171204403274) (lf 12684976269)) (node (lf 16376283284) (lf 981894675969933376) (lf 16376283284) (lf 16376283284)) (node (lf 136905641238713) (lf 76974940848136) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5570256915) (lf 1134996726496591896) (lf 1044928579018358826) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 963853890657894424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942187) (lf 891787499385962504) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 8560172030501967134728) (lf 2023615) (lf 2023615))) (node (node (lf 101715094462601) (lf 927843788759089210) (lf 7453367412465659838520) (lf 101715094462601)) (node (lf 516143) (lf 102258474123310) (lf 516143) (lf 516143)) (node (lf 15638257865) (lf 1044926379995160614) (lf 15638257865) (lf 15638257865)) (node (lf 3227941) (lf 828739303156154380) (lf 3227941) (lf 3227941))) (node (node (lf 1319063) (lf 138549404860528) (lf 1044938474623008828) (lf 1319063)) (node (lf 128106595131529) (lf 102262098051124) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577880243) (lf 1098986074036666436) (lf 16577880243) (lf 16577880243)) (node (lf 3244363) (lf 7305712375291212873748) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 846758099712180244) (lf 1204359)) (node (lf 6509830161) (lf 900805692213133328) (lf 9002920942854914785348) (lf 6509830161)) (node (lf 5033730061) (lf 1117005965339246644) (lf 5033730061) (lf 5033730061)) (node (lf 16980582645) (lf 1704127) (lf 16980582645) (lf 16980582645))) (node (node (lf 5033271307) (lf 100066497421366) (lf 8707745999584586399782) (lf 5033271307)) (node (lf 102816619585683) (lf 819738698689396760) (lf 14093582418) (lf 102816619585683)) (node (lf 66526426882121) (lf 9298086864632337252424) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846250203) (lf 7231871349203642138632) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182836931263069331460) (lf 100066497314862) (lf 8560136024794692288562) (lf 10182836931263069331460)) (node (lf 16711622809) (lf 1116978477548290076) (lf 16711622809) (lf 16711622809)) (node (lf 7852597349) (lf 882810539720867852) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 9002956938666584981512) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957988797898440714) (lf 10939662400) (lf 114361558040632) (lf 85232590957988797898440714)) (node (lf 125907571875973) (lf 102262098051118) (lf 125907571875973) (lf 125907571875973)) (node (lf 9224444023324234301610) (lf 945860937054306354) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162419) (lf 8560181039900245147660) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 9002902902068126203924) (lf 4630618117)) (node (lf 56628540203047) (lf 136347495284752) (lf 8707908145663846449220) (lf 56628540203047)) (node (lf 8781650092566125297862) (lf 963870381587300406) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130743) (lf 1564760) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957195) (lf 119857706909712) (lf 1044926379995103270) (lf 1140957195)) (node (lf 4094107701) (lf 1008889885857579032) (lf 4094107701) (lf 4094107701)) (node (lf 12765696389844702937114) (lf 8265123247394833252438) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141304224719085) (lf 801715506368626696) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5838921751) (lf 102265520603188) (lf 945870282903142450) (lf 5838921751)) (node (lf 138001260109995) (lf 7379535384781250838556) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892455) (lf 860288693830090772) (lf 1892455) (lf 1892455)) (node (lf 3408145) (lf 7453151215494289850380) (lf 3408145) (lf 3408145))) (node (node (lf 10477894764999764770828) (lf 1008919579315667022) (lf 9003074058645175894072) (lf 10477894764999764770828)) (node (lf 127008023109831) (lf 1135017065582231598) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584210991) (lf 12348547128) (lf 7584210991) (lf 7584210991)) (node (lf 3391803) (lf 1062926485121859596) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617368583) (lf 3457393) (lf 129752305074196) (lf 2617368583)) (node (lf 1400875) (lf 963872580610506768) (lf 127556637229126) (lf 1400875)) (node (lf 14698602707) (lf 963872580610555962) (lf 14698602707) (lf 14698602707)) (node (lf 66527500640313) (lf 1099005865245966440) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 113259295359110) (lf 107212584779800) (lf 8560136020396645777450) (lf 113259295359110)) (node (lf 65424633159703) (lf 981868287690801176) (lf 65424633159703) (lf 65424633159703)) (node (lf 1585337444088922144) (lf 860268901815189512) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 974959) (lf 936852085713371144) (lf 974959) (lf 974959))) (node (node (lf 48929945329673) (lf 100066497396790) (lf 9003074055346641010738) (lf 48929945329673)) (node (lf 68723839311901) (lf 9298059818845317169180) (lf 68723839311901) (lf 68723839311901)) (node (lf 1908841) (lf 12819005460) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 6567806579146423091212) (lf 3391773) (lf 3391773))) (node (node (lf 846763051944411276) (lf 1117012565295038554) (lf 111063291478076) (lf 846763051944411276)) (node (lf 57729259970569) (lf 1135043453861691438) (lf 57729259970569) (lf 57729259970569)) (node (lf 8255348851) (lf 909834883244310596) (lf 8255348851) (lf 8255348851)) (node (lf 3260741) (lf 91269397528596) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9739988966106397196292) (lf 3219847) (lf 6936804525309719674918) (lf 9739988966106397196292)) (node (lf 15906349197) (lf 1117010363385823248) (lf 129755928952906) (lf 15906349197)) (node (lf 1761367) (lf 1135017065582231616) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 6124985639985762959368) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10403094675) (lf 819744752848519196) (lf 9003056036550084984874) (lf 10403094675)) (node (lf 1515577) (lf 1008889886931681304) (lf 1515577) (lf 1515577)) (node (lf 1925349) (lf 114358336872456) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 891787498916200456) (lf 8658067577) (lf 8658067577))) (node (node (lf 101715631349897) (lf 1008913531397734458) (lf 107764488110136) (lf 101715631349897)) (node (lf 11806492703664705601592) (lf 117653515960366) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16712016073) (lf 882798991828877354) (lf 16712016073) (lf 16712016073)) (node (lf 3162407) (lf 9002839847275296391180) (lf 3162407) (lf 3162407))) (node (node (lf 1269903) (lf 83565970915344) (lf 129754989428796) (lf 1269903)) (node (lf 1044945627757707400) (lf 113254932676660) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9224480056519836713138) (lf 945864779774967878) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3391821) (lf 97866467393556) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155653) (lf 3490127) (lf 7231952420594004721684) (lf 155653)) (node (lf 1564815) (lf 900803493189845008) (lf 936857587298123844) (lf 1564815)) (node (lf 7181393995) (lf 136347495432244) (lf 7181393995) (lf 7181393995)) (node (lf 66528306044981) (lf 1044943972181205062) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10268778631) (lf 3473789) (lf 7231970444888118886438) (lf 10268778631)) (node (lf 11142328850567594852366) (lf 702645108243398680) (lf 1098993771758911570) (lf 11142328850567594852366)) (node (lf 103367511432038939215052822) (lf 1008923970718318656) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615731) (lf 7231790284410349322248) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013756563) (lf 900827138327379996) (lf 828760193877082162) (lf 12013756563)) (node (lf 66524816023607) (lf 9298275989428408090648) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990887) (lf 9127583752) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 909801897425715208) (lf 8658034785) (lf 8658034785))) (node (node (lf 828750302635278472) (lf 1135014320964337722) (lf 936857586492817464) (lf 828750302635278472)) (node (lf 581699) (lf 138546787024942) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 1044940128319766570) (lf 7315742763) (lf 7315742763)) (node (lf 3162411) (lf 9002857861673805905932) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3342681) (lf 7453367392674450538516) (lf 1597579)) (node (lf 123156108116120) (lf 1134992876326060048) (lf 1062963874422947908) (lf 123156108116120)) (node (lf 182526178574348) (lf 1008926169741606964) (lf 182526178574348) (lf 182526178574348)) (node (lf 8121147507) (lf 129756332286060) (lf 8121147507) (lf 8121147507))) (node (node (lf 10403029131) (lf 89620398407696) (lf 8707755006783841157158) (lf 10403029131)) (node (lf 1089973376620322978) (lf 963853888912736280) (lf 15838576728) (lf 1089973376620322978)) (node (lf 66526963769369) (lf 9298122893429356281928) (lf 66526963769369) (lf 66526963769369)) (node (lf 70926889558125) (lf 7231889363602151653384) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537345173) (lf 109962102112302) (lf 882803389405626418) (lf 10537345173)) (node (lf 67624059232299) (lf 900805692213329948) (lf 67624059232299) (lf 67624059232299)) (node (lf 893029) (lf 945860934504169484) (lf 893029) (lf 893029)) (node (lf 3318163) (lf 127552476479496) (lf 3318163) (lf 3318163))) (node (node (lf 12550627475) (lf 138551552344128) (lf 115461069619256) (lf 12550627475)) (node (lf 98531217821735768226848834) (lf 117653516058670) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68727060930661) (lf 1044932977064927282) (lf 68727060930661) (lf 68727060930661)) (node (lf 3391797) (lf 111060070252556) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000343173) (lf 3309923) (lf 13959856148) (lf 10000343173)) (node (lf 1035927981061849222) (lf 109955995041808) (lf 8707773038774536716358) (lf 1035927981061849222)) (node (lf 123709085573321) (lf 1135007169977516086) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577650871) (lf 129749620613208) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537246859) (lf 138551552344080) (lf 9003074048749571244070) (lf 10537246859)) (node (lf 7852236853) (lf 7379517368183718068248) (lf 7852236853) (lf 7852236853)) (node (lf 9224371956382669815962) (lf 9150593984532266614870) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131196) (lf 6936804508817045258248) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12282159251) (lf 117660831105076) (lf 115460666966066) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 900805692213428252) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6912794663) (lf 882786897200971796) (lf 6912794663) (lf 6912794663)) (node (lf 3391763) (lf 8559955859918876213260) (lf 3391763) (lf 3391763))) (node (node (lf 86322065875085) (lf 981902379597906006) (lf 107764756545596) (lf 86322065875085)) (node (lf 8486466154191170060422) (lf 117655261069358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407344877774) (lf 1098983324787834936) (lf 131407344877774) (lf 131407344877774)) (node (lf 3277117) (lf 8707908114877520871436) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13355786375) (lf 3195253) (lf 7231889380094826070054) (lf 13355786375)) (node (lf 12550758539) (lf 119852807749648) (lf 114362766000202) (lf 12550758539)) (node (lf 8929206034056095482002) (lf 9150485882748046737466) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445145505848) (lf 6789032397843495747592) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1224996691971784712) (lf 981874339165716504) (lf 882798991359115306) (lf 1224996691971784712)) (node (lf 101717107957911) (lf 7896107267041817853976) (lf 101717107957911) (lf 101717107957911)) (node (lf 140752589668512) (lf 801715506838388744) (lf 140752589668512) (lf 140752589668512)) (node (lf 2105591) (lf 9002857859474782650376) (lf 2105591) (lf 2105591))) (node (node (lf 84628054144109948558278664) (lf 100066497790006) (lf 7748479288848530505784) (lf 84628054144109948558278664)) (node (lf 139100906021021) (lf 1008892085954936860) (lf 139100906021021) (lf 139100906021021)) (node (lf 13282196226605860044900) (lf 1062930883168428052) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 97865930522636) (lf 3359007) (lf 3359007))) (node (node (lf 221207) (lf 123158389456992) (lf 114361826476092) (lf 221207)) (node (lf 128106595147973) (lf 100063074762804) (lf 128106595147973) (lf 128106595147973)) (node (lf 8255332403) (lf 107758515585092) (lf 8255332403) (lf 8255332403)) (node (lf 3227975) (lf 7231889370199221420052) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 9518817189505810874372) (lf 3277139) (lf 8560117993903508357140) (lf 9518817189505810874372)) (node (lf 2214830097) (lf 83570400100368) (lf 8707755023276515573828) (lf 2214830097)) (node (lf 129207314768011) (lf 981894675969933364) (lf 129207314768011) (lf 129207314768011)) (node (lf 13724936103172250681396) (lf 13556768842) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 110511187370117) (lf 3383707) (lf 103365233573926) (lf 110511187370117)) (node (lf 32439284441139) (lf 7379400274593406222360) (lf 134154378182744) (lf 32439284441139)) (node (lf 999917328870719638) (lf 1135026961187029056) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255135803) (lf 7748299118475156291592) (lf 8255135803) (lf 8255135803))) (node (node (lf 29138736029715) (lf 1008895937198424092) (lf 9002839868166017318962) (lf 29138736029715)) (node (lf 66524279119897) (lf 85766202310684) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925315) (lf 1062924286098661384) (lf 1925315) (lf 1925315)) (node (lf 8657838145) (lf 945870280084570120) (lf 8657838145) (lf 8657838145))) (node (node (lf 1946378251) (lf 113262784528448) (lf 8707755016679445807160) (lf 1946378251)) (node (lf 1630403) (lf 1116992771199516718) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 846774592856358962) (lf 15906726091) (lf 15906726091)) (node (lf 3309867) (lf 882782498684698636) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3539291) (lf 107762072190996) (lf 1089541)) (node (lf 19596214276) (lf 4295344144) (lf 9002956971651933814852) (lf 19596214276)) (node (lf 12322920488879339913230) (lf 1117015860944044084) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986896951) (lf 115455096979538) (lf 7986896951) (lf 7986896951))) (node (node (lf 13624270987) (lf 100066497314832) (lf 945870282097836070) (lf 13624270987)) (node (lf 3825639475) (lf 1134990677302951960) (lf 1099008059235991640) (lf 3825639475)) (node (lf 12691900407449987498008) (lf 9150593976835685220424) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 14020102025499227619388) (lf 6789203534629336137736) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1237015) (lf 123151745310766) (lf 891810588660383794) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 85769423585308) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15906709733) (lf 1044940126306500620) (lf 15906709733) (lf 15906709733)) (node (lf 3383707) (lf 9003056017858387312648) (lf 3383707) (lf 3383707))) (node (node (lf 14698373275) (lf 109962102440008) (lf 1062950674377670712) (lf 14698373275)) (node (lf 98531217821735768159698950) (lf 136347495432238) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16980484331) (lf 1004406083345154104) (lf 16980484331) (lf 16980484331)) (node (lf 3408183) (lf 1044949472155336716) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 115458653700116) (lf 13221666949)) (node (lf 12416508041) (lf 123151745187856) (lf 1062963874557165638) (lf 12416508041)) (node (lf 15034097864) (lf 9150512902146787754038) (lf 15034097864) (lf 15034097864)) (node (lf 66528440295513) (lf 15570108511) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1140973579) (lf 107212584681496) (lf 6936804527508742930474) (lf 1140973579)) (node (lf 1499191) (lf 819738702581776408) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 9298276023513268551766) (lf 778319) (lf 778319)) (node (lf 1153060609204256956) (lf 828737104132898824) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 14429905047) (lf 10939662388) (lf 1062947375842787378) (lf 14429905047)) (node (lf 35738222026781) (lf 85769423683612) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638257831) (lf 909808494965243924) (lf 15638257831) (lf 15638257831)) (node (lf 3293461) (lf 6936723446222775697420) (lf 3293461) (lf 3293461))) (node (node (lf 103914654638229) (lf 1117010366271782998) (lf 7453376421863937851452) (lf 103914654638229)) (node (lf 57729259987013) (lf 119854284357678) (lf 57729259987013) (lf 57729259987013)) (node (lf 13577380161132323242088) (lf 12617244732) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3440961) (lf 6567788569145960087572) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 7231925408891845099558) (lf 13355901063)) (node (lf 1548459) (lf 138546787123216) (lf 115462277578826) (lf 1548459)) (node (lf 16443285653) (lf 1135009369001164858) (lf 16443285653) (lf 16443285653)) (node (lf 136905775456441) (lf 7453115184498247565320) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1812111379) (lf 89620399128600) (lf 13960036394) (lf 1812111379)) (node (lf 135801968418983) (lf 9298059816646293913624) (lf 135801968418983) (lf 135801968418983)) (node (lf 827459) (lf 882810539452432392) (lf 827459) (lf 827459)) (node (lf 2056431) (lf 7748515291257270468616) (lf 2056431) (lf 2056431))) (node (node (lf 84628054252200188107194376) (lf 1135014320695902262) (lf 8707709980683172020280) (lf 84628054252200188107194376)) (node (lf 532543) (lf 1134992876326748188) (lf 532543) (lf 532543)) (node (lf 13282196226605860028488) (lf 91265841168422) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3522847) (lf 7305739392490930634764) (lf 3522847) (lf 3522847))) (node (node (lf 778263) (lf 1135030264486920288) (lf 1098992670905106492) (lf 778263)) (node (lf 128106595147913) (lf 900822184887795764) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443662547) (lf 1044942872669577284) (lf 16443662547) (lf 16443662547)) (node (lf 3424585) (lf 6789203541226405904404) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 7305757411287486660628) (lf 1335429)) (node (lf 4362346521) (lf 85765396856848) (lf 111063828348996) (lf 4362346521)) (node (lf 1053962173196812426) (lf 1135017065582231604) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104933028083) (lf 1098989372571549770) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1138699) (lf 3506559) (lf 882796792335859750) (lf 1138699)) (node (lf 63225878470707) (lf 9150287705672744402968) (lf 1062977069367787624) (lf 63225878470707)) (node (lf 53332287348809) (lf 136347495825472) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980598971) (lf 8707529810309797806088) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182836931263069331474) (lf 1116999920441557020) (lf 936852088531943474) (lf 10182836931263069331474)) (node (lf 12416639129) (lf 981870486713909276) (lf 12416639129) (lf 12416639129)) (node (lf 8929278100447367282850) (lf 860285394758287372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304157634784) (lf 1062963870396416008) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 6107127827) (lf 119859854393408) (lf 111063023042616) (lf 6107127827)) (node (lf 11953940559313576148996) (lf 927843783054671918) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846250187) (lf 909832140035276850) (lf 16846250187) (lf 16846250187)) (node (lf 3457327) (lf 7453376395475658784780) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 891794095985967124) (lf 4630585349)) (node (lf 160535408967684) (lf 119852807602192) (lf 1098986069003272260) (lf 160535408967684)) (node (lf 131405666967751) (lf 1135043453861691444) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712130803) (lf 1044950569250971730) (lf 16712130803) (lf 16712130803))) (node (node (lf 7453250302387237781643) (lf 109962102112272) (lf 1062963872409681958) (lf 7453250302387237781643)) (node (lf 3557187605) (lf 900803493190074392) (lf 9003074085033454960744) (lf 3557187605)) (node (lf 67626072694811) (lf 9298276015816687157320) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067245805) (lf 7453286321284087955464) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5838675991) (lf 136352529055790) (lf 9002902918560800620594) (lf 5838675991)) (node (lf 103916399648923) (lf 9150404801462079504412) (lf 103916399648923) (lf 103916399648923)) (node (lf 15906676933) (lf 860280997248581652) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 6936642381429482881036) (lf 3293449) (lf 3293449))) (node (node (lf 18143888187405) (lf 1135017065582231619) (lf 134152767569976) (lf 18143888187405)) (node (lf 127008023060679) (lf 1008916274136809518) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211051) (lf 114361558097976) (lf 7584211051) (lf 7584211051)) (node (lf 3178809) (lf 8707809035685718540300) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1543577607) (lf 3375473) (lf 1062930883168370708) (lf 1543577607)) (node (lf 1908873) (lf 100059853537296) (lf 1044943972181147718) (lf 1908873)) (node (lf 12470404365078690807826) (lf 9298276005921082507318) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528306077753) (lf 16375513183) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301985295) (lf 837753098071392280) (lf 9002839863767970807850) (lf 5301985295)) (node (lf 65424767508503) (lf 900803493190172696) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827023) (lf 1135043453861691504) (lf 1827023) (lf 1827023)) (node (lf 1056863) (lf 9002839845076273135624) (lf 1056863) (lf 1056863))) (node (node (lf 31337759301641) (lf 138549404860468) (lf 134152364916786) (lf 31337759301641)) (node (lf 68723570860061) (lf 8265042150715703230492) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 945837291984273428) (lf 16577781927) (lf 16577781927)) (node (lf 3522841) (lf 7748380185467472363532) (lf 3522841) (lf 3522841))) (node (node (lf 720662262378037388) (lf 1008926174237950042) (lf 8560181066288524214332) (lf 720662262378037388)) (node (lf 57729259986953) (lf 1135030259721961518) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657395039200706664) (lf 891820491177246788) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3547567) (lf 936839991890591764) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13745036271623) (lf 3506553) (lf 8560090982201348735014) (lf 13745036271623)) (node (lf 1548429) (lf 1135017065582231568) (lf 1062960569982320714) (lf 1548429)) (node (lf 134154513055892) (lf 1008916274136809536) (lf 134154513055892) (lf 134154513055892)) (node (lf 141303956185273) (lf 8559919828922833928200) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570453523) (lf 1135014318682636312) (lf 1098971775352111146) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 9150548914451132366872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876611) (lf 909832137216704520) (lf 876611) (lf 876611)) (node (lf 1958079) (lf 8707745983091911983112) (lf 1958079) (lf 1958079))) (node (node (lf 88520954912905) (lf 963877535123947578) (lf 936856486981173304) (lf 88520954912905)) (node (lf 1564859) (lf 4295393326) (lf 1564859) (lf 1564859)) (node (lf 136904835899593) (lf 1062940778773078054) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260709) (lf 101164465455116) (lf 3260709) (lf 3260709))) (node (node (lf 1319055) (lf 138551552344176) (lf 1062952873400926268) (lf 1319055)) (node (lf 128107132035209) (lf 1116994970222805044) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846315731) (lf 909835989198389318) (lf 16846315731) (lf 16846315731)) (node (lf 3260747) (lf 7453286327881157722132) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1335431) (lf 3178841) (lf 103364025614356) (lf 1335431)) (node (lf 6510092321) (lf 963856087935844368) (lf 945870284111102020) (lf 6510092321)) (node (lf 7315480589) (lf 1135020364117164084) (lf 7315480589) (lf 7315480589)) (node (lf 16712114405) (lf 1704031) (lf 16712114405) (lf 16712114405))) (node (node (lf 5033287691) (lf 10939293760) (lf 9002893904764476096550) (lf 5033287691)) (node (lf 133603213631667) (lf 837753097467314200) (lf 127557442535506) (lf 133603213631667)) (node (lf 48934106505241) (lf 8043744296414825070664) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846250171) (lf 7305658325498614562824) (lf 16846250171) (lf 16846250171))) (node (node (lf 86321931657363) (lf 102265520603182) (lf 8707709977384637136946) (lf 86321931657363)) (node (lf 136351858475160) (lf 1134992876326207516) (lf 136351858475160) (lf 136351858475160)) (node (lf 7047258181) (lf 882782499154460684) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 9127526408) (lf 3219847) (lf 3219847))) (node (node (lf 10537361555) (lf 13087146048) (lf 13960151096) (lf 10537361555)) (node (lf 15369543813) (lf 1116994970222805038) (lf 15369543813) (lf 15369543813)) (node (lf 1941613) (lf 105015306551346) (lf 1941613) (lf 1941613)) (node (lf 3195187) (lf 8707754992490189996044) (lf 3195187) (lf 3195187)))) (node (node (node (lf 172037) (lf 3539297) (lf 111060607123476) (lf 172037)) (node (lf 1324114368627269638) (lf 138546786975760) (lf 9003056050843736145988) (lf 1324114368627269638)) (node (lf 8191291231262545068174) (lf 981884780365217846) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880279) (lf 778328) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946263563) (lf 123156241842192) (lf 1062940778773020710) (lf 1946263563)) (node (lf 33538930286613) (lf 83570400329752) (lf 33538930286613) (lf 33538930286613)) (node (lf 1126021967331868874) (lf 981902374027870294) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304224719037) (lf 97865662087176) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10268893331) (lf 10939269172) (lf 114361155387442) (lf 10268893331)) (node (lf 138001260109979) (lf 8264979100320919928860) (lf 138001260109979) (lf 138001260109979)) (node (lf 7449944167) (lf 828743701672427540) (lf 7449944167) (lf 7449944167)) (node (lf 3440913) (lf 936830095748923404) (lf 3440913) (lf 3440913))) (node (node (lf 10478020867438799962132) (lf 113260637323342) (lf 7305793462074738245692) (lf 10478020867438799962132)) (node (lf 118211393151111) (lf 1008919572671741998) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449960527) (lf 12819300408) (lf 7449960527) (lf 7449960527)) (node (lf 3440955) (lf 1098955282677694476) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 134150351650836) (lf 4765048839)) (node (lf 32438747488267) (lf 1135009369000722448) (lf 129755660517446) (lf 32438747488267)) (node (lf 16309215443) (lf 1008908577555349562) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445950943320) (lf 1099008064269221996) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10035172900632860393480) (lf 900809545872900120) (lf 9002857878166480322602) (lf 10035172900632860393480)) (node (lf 93694038668630720082395158) (lf 1008889885857677336) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12987084341976450662432) (lf 666607518017028104) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 974943) (lf 7748479262460251439112) (lf 974943) (lf 974943))) (node (node (lf 48932092846101) (lf 963870386754863158) (lf 7231970454783723536440) (lf 48932092846101)) (node (lf 68723570810909) (lf 9150512887853136592924) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642343) (lf 9932890132) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440925) (lf 6789203536828359393292) (lf 3440925) (lf 3440925))) (node (node (lf 846764701413179532) (lf 1117012567442522202) (lf 8560199080687033729084) (lf 846764701413179532)) (node (lf 57730333745161) (lf 837769590141796404) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852679251) (lf 114362363404356) (lf 7852679251) (lf 7852679251)) (node (lf 3293509) (lf 8560036929110215540756) (lf 3293509) (lf 3293509)))) (node (node (node (lf 79791760533807327459983364) (lf 3375485) (lf 7231952430489609371686) (lf 79791760533807327459983364)) (node (lf 129754989936780) (lf 1135024762163740688) (lf 134153975529546) (lf 129754989936780)) (node (lf 48934106587207) (lf 963883575726948416) (lf 48934106587207) (lf 48934106587207)) (node (lf 1121531563521933496) (lf 6272559592575707807752) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013707411) (lf 837759151358033948) (lf 6936804531906789441586) (lf 12013707411)) (node (lf 35737953558581) (lf 9150593950447406153752) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990885) (lf 945830694914506760) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 108860778528776) (lf 8658067569) (lf 8658067569))) (node (node (lf 6789122479188201341064) (lf 102265521045562) (lf 8560172056890246201400) (lf 6789122479188201341064)) (node (lf 96718788228421268288241696) (lf 119852807651374) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1117020816129425608) (lf 909832139498405930) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211559) (lf 7231970430594467725324) (lf 3211559) (lf 3211559))) (node (node (lf 1564827) (lf 83566373568528) (lf 134153036005436) (lf 1564827)) (node (lf 1044949476249747592) (lf 117653516058676) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2007157) (lf 108864469663814) (lf 2007157) (lf 2007157)) (node (lf 3457357) (lf 8560090972305744085012) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 155655) (lf 3539279) (lf 936849887495389204) (lf 155655)) (node (lf 8191210140627507527822) (lf 963853888912556048) (lf 891820484265033796) (lf 8191210140627507527822)) (node (lf 99740291233317385788735498) (lf 138546787123252) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727329300533) (lf 1098987173548294214) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 110511187370119) (lf 3506557) (lf 7305757421183091310630) (lf 110511187370119)) (node (lf 11142328850567594819598) (lf 6715317487938654404632) (lf 1704024) (lf 11142328850567594819598)) (node (lf 118211661586583) (lf 1117010363385823296) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615723) (lf 7305577260705321746440) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161240211) (lf 927831143905607708) (lf 101167015591986) (lf 14161240211)) (node (lf 66524279136281) (lf 85765397004316) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892547) (lf 1044940126038065160) (lf 1892547) (lf 1892547)) (node (lf 8658034753) (lf 111059801817096) (lf 8658034753) (lf 8658034753))) (node (node (lf 828750302635262088) (lf 109962102112320) (lf 891813887195267128) (lf 828750302635262088)) (node (lf 614467) (lf 100059853537326) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 1098983323848310826) (lf 7181262891) (lf 7181262891)) (node (lf 3195179) (lf 7305793435686459179020) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3359067) (lf 936856484565254164) (lf 1335443)) (node (lf 1368227) (lf 3490037776) (lf 1098992671441977412) (lf 1368227)) (node (lf 182526178525196) (lf 119854284357684) (lf 182526178525196) (lf 182526178525196)) (node (lf 8121147479) (lf 129756331606111) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476770955) (lf 89620666875920) (lf 9002902911963730853926) (lf 11476770955)) (node (lf 1089971177395601554) (lf 1008889885857529880) (lf 16375513176) (lf 1089971177395601554)) (node (lf 66526426767385) (lf 981894677446475848) (lf 66526426767385) (lf 66526426767385)) (node (lf 68727329366077) (lf 7305676339897124077576) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10268876933) (lf 117658683621422) (lf 107764085456946) (lf 10268876933)) (node (lf 32439015923739) (lf 927827290380206108) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564549) (lf 105012756414476) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 129751499767816) (lf 3326211) (lf 3326211))) (node (node (lf 14698111123) (lf 963880284506996808) (lf 8707809059874974351416) (lf 14698111123)) (node (lf 98530627489893313900199942) (lf 119852807749678) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194661) (lf 1098983324385181746) (lf 7584194661) (lf 7584194661)) (node (lf 3424565) (lf 8707773006888699510796) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221568645) (lf 3342691) (lf 1044949472692207636) (lf 13221568645)) (node (lf 1515687) (lf 113254932578320) (lf 114362497564742) (lf 1515687)) (node (lf 14027440328) (lf 900819988549009462) (lf 14027440328) (lf 14027440328)) (node (lf 9150697582724241866934) (lf 134153237332056) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537246853) (lf 89620398587928) (lf 6789203553321033809962) (lf 10537246853)) (node (lf 64325524299797) (lf 7600878297068635340824) (lf 64325524299797) (lf 64325524299797)) (node (lf 794719) (lf 9298167937122211463254) (lf 794719) (lf 794719)) (node (lf 1153060609606975676) (lf 7231952413996934955016) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14429642899) (lf 119859854393396) (lf 8560235103986494619698) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 927827290380304412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040927463) (lf 891817739512496148) (lf 16040927463) (lf 16040927463)) (node (lf 3178773) (lf 8707529812508821061644) (lf 3178773) (lf 3178773))) (node (node (lf 103914386186389) (lf 1008923975214694486) (lf 8560172059089269456956) (lf 103914386186389)) (node (lf 8486466157489704943750) (lf 1117010363385823278) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856946281) (lf 882808887433527356) (lf 62129856946281) (lf 62129856946281)) (node (lf 3350935) (lf 9003056020057410568204) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3277173) (lf 9002776811174164250662) (lf 11208351879)) (node (lf 15772115115) (lf 123151745286160) (lf 13960298570) (lf 15772115115)) (node (lf 16443400389) (lf 9298059835337991585850) (lf 16443400389) (lf 16443400389)) (node (lf 113643749955257345633878072) (lf 6936606350433440595976) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1224996691971768328) (lf 981891931351760920) (lf 8560172049193664806954) (lf 1224996691971768328)) (node (lf 135802102669491) (lf 8265042148516679974936) (lf 135802102669491) (lf 135802102669491)) (node (lf 1153045214564843680) (lf 860288693024784392) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2105583) (lf 7305793433487435923464) (lf 2105583) (lf 2105583))) (node (node (lf 84628054252200188107210772) (lf 1116992774085738550) (lf 846777890921480248) (lf 84628054252200188107210772)) (node (lf 16980091037) (lf 9150593952646429409308) (lf 16980091037) (lf 16980091037)) (node (lf 13282160193960349040712) (lf 1098983322371915796) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408159) (lf 8560090967907697573900) (lf 3408159) (lf 3408159))) (node (node (lf 221199) (lf 1117015863829921888) (lf 13960183868) (lf 221199)) (node (lf 110514274869385) (lf 1116992771199516724) (lf 110514274869385) (lf 110514274869385)) (node (lf 7718199347) (lf 13154902084) (lf 7718199347) (lf 7718199347)) (node (lf 3260743) (lf 765693306419363860) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3293523) (lf 8707691946493453205524) (lf 1106053)) (node (lf 4362346525) (lf 1116976278524854288) (lf 936859786321412164) (lf 4362346525)) (node (lf 1053962173398212802) (lf 1008916274136809524) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13724918087124272316468) (lf 1044946177043005514) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13490004101) (lf 3408255) (lf 8707709970787567370278) (lf 13490004101)) (node (lf 30240126951443) (lf 7895909108658213191704) (lf 15570960488) (lf 30240126951443)) (node (lf 1108007568553951382) (lf 123152819290176) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599027) (lf 666607517547266056) (lf 16980599027) (lf 16980599027))) (node (node (lf 29139004465171) (lf 1008913529384468508) (lf 7231970451485188653106) (lf 29139004465171)) (node (lf 66524816023577) (lf 900805692213280796) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925283) (lf 1098983321566609416) (lf 1925283) (lf 1925283)) (node (lf 17249050873) (lf 114358336815112) (lf 17249050873) (lf 17249050873))) (node (node (lf 3959660571) (lf 117658683621440) (lf 9002902921859335503928) (lf 3959660571)) (node (lf 1663171) (lf 1135007169977434158) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 882810542271004722) (lf 15906726059) (lf 15906726059)) (node (lf 3326251) (lf 107761535320076) (lf 3326251) (lf 3326251)))) (node (node (node (lf 872488965) (lf 3318163) (lf 8560172037099036901396) (lf 872488965)) (node (lf 19596607540) (lf 109955994992656) (lf 13154058308) (lf 19596607540)) (node (lf 114912858300615) (lf 1135030259721961524) (lf 114912858300615) (lf 114912858300615)) (node (lf 7986798679) (lf 14094426194) (lf 7986798679) (lf 7986798679))) (node (node (lf 11476885643) (lf 102265520603152) (lf 114360350081062) (lf 11476885643)) (node (lf 31339638579221) (lf 819738698689445912) (lf 129757942218856) (lf 31339638579221)) (node (lf 12691900403601495359512) (lf 9298167929425630068808) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14020102025499227553852) (lf 6936777487219280986120) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1677910035) (lf 123158389325870) (lf 108863597101106) (lf 1677910035)) (node (lf 94905178124558541550665754) (lf 1116978477548339228) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443580645) (lf 1062954524816015372) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 6124985642184786214924) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 109958679560259) (lf 1098979471933505592) (lf 1286173)) (node (lf 118211393167559) (lf 138546787123246) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980484325) (lf 882806688410271800) (lf 16980484325) (lf 16980484325)) (node (lf 3424567) (lf 1062963870664851468) (lf 3424567) (lf 3424567)))) (node (node (node (lf 882786900221427845) (lf 3342697) (lf 8560235087493820203028) (lf 882786900221427845)) (node (lf 15637733513) (lf 7516618768) (lf 1098992671576195142) (lf 15637733513)) (node (lf 1728595) (lf 8265105215404137693238) (lf 1728595) (lf 1728595)) (node (lf 66528440295481) (lf 15839256684) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1140973575) (lf 819744752580083736) (lf 7231952432688632627242) (lf 1140973575)) (node (lf 31339772796967) (lf 9150404799263056248856) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843423) (lf 9150593986731289870426) (lf 1843423) (lf 1843423)) (node (lf 1056891) (lf 101164197019656) (lf 1056891) (lf 1056891))) (node (node (lf 7896026202252887867526) (lf 136350381572148) (lf 1098976173398622258) (lf 7896026202252887867526)) (node (lf 68723839311931) (lf 1116978477548437532) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911047) (lf 114362028294164) (lf 16040911047) (lf 16040911047)) (node (lf 3326229) (lf 7231871351402665394188) (lf 3326229) (lf 3326229))) (node (node (lf 103914654638221) (lf 1117010368419266646) (lf 936857586761252924) (lf 103914654638221)) (node (lf 40136939708425) (lf 1117012562409111598) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657386792662171752) (lf 1044940129527726140) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3473729) (lf 6936723450620822208532) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13356032135) (lf 3424633) (lf 7305712385186817523750) (lf 13356032135)) (node (lf 1400973) (lf 963880277192015888) (lf 8707809069770579001418) (lf 1400973)) (node (lf 16376283332) (lf 9298276008120105762874) (lf 16376283332) (lf 16376283332)) (node (lf 141303956283625) (lf 7748263089678137262088) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3422724115) (lf 1116982327987077144) (lf 1098992669697146922) (lf 3422724115)) (node (lf 135801968320663) (lf 9150512885654113337368) (lf 135801968320663) (lf 135801968320663)) (node (lf 942183) (lf 882780300131205128) (lf 942183) (lf 942183)) (node (lf 2056383) (lf 882780299661443080) (lf 2056383) (lf 2056383))) (node (node (lf 84122774184073) (lf 102265520652346) (lf 9002857885863061717048) (lf 84122774184073)) (node (lf 516155) (lf 9298275991627431346204) (lf 516155) (lf 516155)) (node (lf 136904835915977) (lf 12819152934) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178789) (lf 936849886958518284) (lf 3178789) (lf 3178789))) (node (node (lf 86441664369572614215221262) (lf 136350381572208) (lf 115461338054716) (lf 86441664369572614215221262)) (node (lf 128107132035269) (lf 963872580610506804) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443662515) (lf 1062957277017636932) (lf 16443662515) (lf 16443662515)) (node (lf 3457353) (lf 6936777493816350752788) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 7453331363877431509012) (lf 1597573)) (node (lf 6509830169) (lf 837755296490422288) (lf 8560199085085080240196) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 1008919572671742004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712114419) (lf 115462680338514) (lf 16712114419) (lf 16712114419))) (node (node (lf 1812045835) (lf 3539327) (lf 107763280150566) (lf 1812045835)) (node (lf 11289920813158069854226) (lf 9297861658262689251352) (lf 1099005866386817128) (lf 11289920813158069854226)) (node (lf 66526963769431) (lf 138546787516480) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315739) (lf 9002677715489687502856) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182836929063844724740) (lf 1134996726765027356) (lf 846774592386596914) (lf 10182836929063844724740)) (node (lf 16711622839) (lf 1008892084880785436) (lf 16711622839) (lf 16711622839)) (node (lf 1876069) (lf 860288693293219852) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 1098992667415445512) (lf 3162371) (lf 3162371))) (node (node (lf 3959644171) (lf 123156241842240) (lf 9002920936257845018680) (lf 3959644171)) (node (lf 15369576645) (lf 963872580610506798) (lf 15369576645) (lf 15369576645)) (node (lf 16846250155) (lf 114362028539954) (lf 16846250155) (lf 16846250155)) (node (lf 3506479) (lf 891789697939456012) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 108861583835156) (lf 1409392645)) (node (lf 1368103) (lf 123151745138704) (lf 127556503011396) (lf 1368103)) (node (lf 114912858267791) (lf 900819985864589366) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712130791) (lf 1062964968028889170) (lf 16712130791) (lf 16712130791))) (node (node (lf 1155085) (lf 113260637044752) (lf 1098992669428711462) (lf 1155085)) (node (lf 7852171315) (lf 927825091356950552) (lf 7852171315) (lf 7852171315)) (node (lf 12765696389844703002698) (lf 8043744299713359953998) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 139105067245757) (lf 936846588155150344) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3691175955) (lf 138549404860462) (lf 111062620389426) (lf 3691175955)) (node (lf 138001394393267) (lf 9297978754052024352796) (lf 138001394393267) (lf 138001394393267)) (node (lf 16443547845) (lf 860285395295158292) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 7231790286609372577804) (lf 3326217) (lf 3326217))) (node (node (lf 33537050976269) (lf 963883583041880142) (lf 8707908139066776682552) (lf 33537050976269)) (node (lf 118210990497927) (lf 109958679560238) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584211047) (lf 945860937456959544) (lf 7584211047) (lf 7584211047)) (node (lf 3277113) (lf 9395961868) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617319431) (lf 3408241) (lf 1098959680724205588) (lf 2617319431)) (node (lf 15637880969) (lf 1116992771199516688) (lf 1062958370959065158) (lf 15637880969)) (node (lf 12470512451469747699730) (lf 900822184887844922) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528305946681) (lf 1062977068226936936) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13892706443) (lf 878304192119652376) (lf 7305757423382114566186) (lf 13892706443)) (node (lf 30239992635415) (lf 927825091357048856) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843297) (lf 127556167467103) (lf 1843297) (lf 1843297)) (node (lf 1007735) (lf 7231970428395444469768) (lf 1007735) (lf 1007735))) (node (node (lf 48929945346057) (lf 138551552344116) (lf 8707908135768241799218) (lf 48929945346057)) (node (lf 35738221977629) (lf 900805694897848348) (lf 35738221977629) (lf 35738221977629)) (node (lf 15503777959) (lf 105013293285396) (lf 15503777959) (lf 15503777959)) (node (lf 3244315) (lf 747674509863337996) (lf 3244315) (lf 3244315))) (node (node (lf 846764701413228692) (lf 1008926176385433690) (lf 9002902924058358759484) (lf 846764701413228692)) (node (lf 57730333745221) (lf 136347495825454) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990771) (lf 891820484734795844) (lf 1990771) (lf 1990771)) (node (lf 3178821) (lf 7748380189865518874644) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13745036271621) (lf 3539321) (lf 8707664934791293583398) (lf 13745036271621)) (node (lf 1941693) (lf 981902372551442448) (lf 1098989367538155594) (lf 1941693)) (node (lf 134154513055892) (lf 109958679560256) (lf 134154513055892) (lf 134154513055892)) (node (lf 1153058410315284712) (lf 8707493781512778776584) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 82814444134824463330082835) (lf 89620667023388) (lf 127554758180906) (lf 82814444134824463330082835)) (node (lf 9076653869361651826838) (lf 9298122867041077215256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13060808272824844976194) (lf 909801897895477256) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 9445859000902036996286) (lf 9002893888271801679880) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 101715631349909) (lf 981886984287633466) (lf 7748515317645549535288) (lf 101715631349909)) (node (lf 1564855) (lf 109955995041838) (lf 1564855) (lf 1564855)) (node (lf 16712016101) (lf 1098969576328912934) (lf 16712016101) (lf 16712016101)) (node (lf 3309861) (lf 8560117989505461846028) (lf 3309861) (lf 3309861))) (node (node (lf 1564833) (lf 1135043456478969976) (lf 1098981670956761148) (lf 1564833)) (node (lf 1044949476249747652) (lf 1135009369000722484) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16846315699) (lf 114362498408518) (lf 16846315699) (lf 16846315699)) (node (lf 3342667) (lf 936846588960456724) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597575) (lf 3211609) (lf 8560136008302017871892) (lf 1597575)) (node (lf 10805813401) (lf 1008892084880637968) (lf 114362363347012) (lf 10805813401)) (node (lf 7315431437) (lf 1008923970718318644) (lf 7315431437) (lf 7315431437)) (node (lf 16980549861) (lf 1827024) (lf 16980549861) (lf 16980549861))) (node (node (lf 2885902347) (lf 119857706909763) (lf 7453376409769309945894) (lf 2885902347)) (node (lf 133602945163411) (lf 83567179055128) (lf 129756465823826) (lf 133602945163411)) (node (lf 66526426882073) (lf 8265105225299742343240) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846119099) (lf 936839991085285384) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268876947) (lf 10939269166) (lf 9002857882564526833714) (lf 10268876947)) (node (lf 1531963) (lf 819740897712701468) (lf 1531963) (lf 1531963)) (node (lf 860261) (lf 891817738975625228) (lf 860261) (lf 860261)) (node (lf 3227907) (lf 1044909887320686600) (lf 3227907) (lf 3227907))) (node (node (lf 10537361547) (lf 136350381572160) (lf 1044949475108126776) (lf 10537361547)) (node (lf 1026930679425286276) (lf 1135009369000722478) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68727060930667) (lf 97862910935090) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227955) (lf 936859782563315724) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 8560199058696801173524) (lf 4630683653)) (node (lf 1324114369164140550) (lf 100059182432272) (lf 9003074065242245660740) (lf 1324114369164140550)) (node (lf 8781650092566125297806) (lf 1008906378532094006) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880247) (lf 127556167467096) (lf 16577880247) (lf 16577880247))) (node (node (lf 15944059559941) (lf 10939662352) (lf 1098969576328855590) (lf 15944059559941)) (node (lf 3825639445) (lf 1116976278525083672) (lf 3825639445) (lf 3825639445)) (node (lf 999919527894007962) (lf 9150566962934502342742) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 141304224653501) (lf 8560090965708674318344) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10268893319) (lf 4496818228) (lf 13960101938) (lf 10268893319)) (node (lf 7010609527555859234970) (lf 837755300114546716) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047274567) (lf 860290892853379092) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 7748299120674179547148) (lf 3457297) (lf 3457297))) (node (node (lf 10478020867438799962124) (lf 1117005970372755534) (lf 936856487249608764) (lf 10478020867438799962124)) (node (lf 8486466157489772093634) (lf 1117005965339246638) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449731119) (lf 1044940129259290680) (lf 7449731119) (lf 7449731119)) (node (lf 3473723) (lf 127552744914956) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9597689991) (lf 3506545) (lf 8707908119275567382548) (lf 9597689991)) (node (lf 58827831894059) (lf 109955995140112) (lf 134153707094086) (lf 58827831894059)) (node (lf 14430134419) (lf 102262098100282) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445950943288) (lf 5460866824533992112136) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10035172900632860393480) (lf 927848735823216664) (lf 7305793452179133595690) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 83570400428056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 141302345375905) (lf 860280996443275272) (lf 141302345375905) (lf 141302345375905)) (node (lf 909407) (lf 846751502642413576) (lf 909407) (lf 909407))) (node (node (lf 48930482233353) (lf 963877534855512118) (lf 7305757431078695960632) (lf 48930482233353)) (node (lf 11658900734477227950108) (lf 8043744272225569259548) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 66528037642341) (lf 1044940126843371540) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473693) (lf 6936777489418304241676) (lf 3473693) (lf 3473693))) (node (node (lf 270363) (lf 1135026963804553306) (lf 8707773033276978577468) (lf 270363)) (node (lf 12101532535098123534404) (lf 100059853537332) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7852679219) (lf 945863686705791044) (lf 7852679219) (lf 7852679219)) (node (lf 3342661) (lf 8707610881700160389140) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205138888510980100) (lf 3391869) (lf 936849888703348774) (lf 9740205138888510980100)) (node (lf 25841409253391) (lf 1117015860944044048) (lf 8707908148962381332554) (lf 25841409253391)) (node (lf 65426915254355) (lf 1117005965339246656) (lf 65426915254355) (lf 65426915254355)) (node (lf 1153058410315186360) (lf 6567707497755597504520) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161191059) (lf 89620667170844) (lf 7231952437086679138354) (lf 14161191059)) (node (lf 31339772813337) (lf 9298167903037351002136) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876163) (lf 105012487979016) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 8560181037701221892104) (lf 8658067553) (lf 8658067553))) (node (node (lf 720660063086346376) (lf 1116994973108994106) (lf 8707746009480191049784) (lf 720660063086346376)) (node (lf 11806492703664705601568) (lf 123151745187886) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925227) (lf 945860936517435434) (lf 1925227) (lf 1925227)) (node (lf 3227943) (lf 846753701665669132) (lf 3227943) (lf 3227943))) (node (node (lf 1826971) (lf 819738698689216528) (lf 8707908141265799938108) (lf 1826971)) (node (lf 1044949476249731208) (lf 119852807749684) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68727597867123) (lf 13289119814) (lf 68727597867123) (lf 68727597867123)) (node (lf 3359055) (lf 8707664924895688933396) (lf 3359055) (lf 3359055)))))))
set_option maxRecDepth 524288 in
private def p39047 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f1618c93c4a633134c98c41dd84560772994c37726514bb602592eca7c314bc31053df82ce4f7641a875190e21d429edc1e703714f66092817e8ecf1d9c0f753d7807e0e529eac5050c41206641d88188f5f21c43d753d38342074a434c60f072a1f7443453d18e9a21a29e7c22303094f360d59308a797018c03783faa79301bc2ab83c6a78f08ac34a868f05550e561c18394a78b0ddc31d814105e94b260d492c8a7871a4c36353c182864ec29dfc20f069a063c0de53bd842220f40de87638faa1d8a26cc21d09b14eee34a834089bb131c26e53b986ee050417853b7906a21be438886ea76b1b9437586c2a767067c06281d2a763134c32083b509214ebe1fd83ff085e0f1a26cc4c70e1a13649a7837ea75b0e3c2cc851489cb133c111871109c90d0e1ba8342a75707c40fc817ca753088c272478f8f8e1e3a9d3d3a5043e07e40eb45558aaa154437b53a5843e05f29d1c6950685213629f80590ad202044268735905e1cd297cc5d30f234be43c853a181a20a1a2f0c5430bc20b6427b823f0e52211a1a2c37506894e7e1ba869506894e760d081d8a7371bec30186aca43316142c39218895f11f425753998132098a9cbc3ff07f610d41e35395a72a48c41ea9206a72b0f6c1e79254993f129c64f4cad893e126424e8caca7274e4c0b0815b1e654e4e7b981591e813f067d28f8f08323f029c8c3db0a3a0e52557cacf155e4e445ef830f17cd4e46181830718092abe5678abf155e0c14559538f8dd61b8c33f538d8dfa1ab29c5c143091d48e620d9238a71307c40fc817ea70f0dd42f585ef06814e1605082628fbb20bc3ee484383e207e40c24789a62a045a3a6c82f0e991d3e3e3874e8d4313ec27e86a08e7f086c38484c70b760dcc068831f106220dc446885d0eca1e44445873f10b64e0c14380e301ca17442e9825b0a82015c04c802f0b0a1464131878d0f1220bc436872310861dfc00684f7047e04dc31681ef0dc206243418344a70716ec1b980d10509215e37e86890b521abc2e8887f1102215a9c0c70106f94dfe263870909b51b3606286cd00ce00aa9bec52100664cba9bdc7850edd40169b0870f0ded19d60b0815b200919b633686750ded4de60ad811684c30284130479b90f21e6a9bbc5290a4a48fa0c3c5150c2a16c20c1c18303e6061a9bac10908c90b7e1b882dea69b0db49a6429f80564b7414f82f4a6e702a420853718f924dbe44687908377131c26d81bb26db20cc9b5c8810eb54da60a18184a6cf1c2426385b9085a4d962e99363a5f21ffa9b0c6910d1e1452934c5910b893ebe05484129f133ebc9128f89241d3ebe934841b08323eba934d269083e3e7a9afc1e701c54d7634986c8a6b7064425d4f89883a10647c45359815210529abc69708c213029aac3670d954d4e7d59291083e48829a8c4c7043a4d3426d934f8fa220e641d8838a69b08741c0534b8d1a06641975349899e13929a3c4d106ea1a7c37b5345809a0e7a9a1c61b0d8d07762fc8109054d076e0ed81f103b94d0615c80ef023108ce28f8232a67f151402e83aaa67b08c499dc07f26731dc4398c87b0e614cde02180c88d031f5c1ca467d8d021b9433e53358e321f5a999c4ff09f20fac1e15331807208d2997c2c504694cb610f818090a321b4428532b858a1a9c30847258fba1c943bb82308e431c844338610a65319140a682f4a647029499153278852111a3f8c7f110f21dba992c03b0a5608c2991c0190022028c049932182ea05bc103531f8bee1a7c154531d81e2046298dc529059208d298cc645029a123a98bc119262b1dd43a5c8530e954c4e334866f0ded4c46025839ea61f04d4313816b261b1994985c753107621d2984c6930981139e26784e6a6070e3c9815307a60a05dc0955305a5ea081c0b8812aa60716640598412a6031a741a052f581f603e4103477b8ad24bd43bd52bf87160f8c217839f09f6104a366c1c50396031410380f9257d1b2e36586e30d994afe11380c90056071495f52ffa5b6061295fc1cb257d4b5e11592d68f07177c14b443f89aa10fa394c7290f054bf63c087e9905e1fa297dc6e10ba6222c97cc88d10a91f8643c87f08e331c643f052f78fc24bd643c88488ffb21743fe478590f21e12979c143040d2036390880ca5e314fc1d4484b8ad21c7638e884aa5db14c497647a18e421e823f1c71d0fc54bbe37e85d28efb21ec3be52ed87160fbc1cf52eb90f21dea3dac77b10f21ed23cfc79f25d321b43c452e78a8215a2972c0e725c720dc970c85d0e7d4b7e0a3814b00554b760a4814500554b6e09f813d00554b6634981a309811cb606880e486ff0db41bf472b8b761c2426480d10436136c41888370e5a1cac413873f10b612ec071841d0ba1310e07e82a6959f2b3c621830d06022b0a621cacf18860bfc5704acf86160bf41848acea5af03f42f782a6a5ab07cc0fc81d8a5a745ec20d9194a5a307d40fd81d8a59f0b148da52cba3f6107c7c04efb879a0f6c1eb8efaa58f089c282829d04894b1696392cb25894b0e96182bb055a4452966cf5f056e3e12965c2c1055a447a964c6e90dc609941a252c785764b1a962d2c5258f0b14158910ca58b43f415b916ea587440c1589162a583019c95fc06b040d4af618a814103054aee019803d0072397a95cd2a5083e3eda95bc21d06f9) (q (ReplayFast.packedGroup 6 0x51d60c7868b06614bce26992f2a8e71c04a38c37f28df1abca36c8670f950476091811d00552afe5288abf06ce301410c83491862505461a85a90f9e216c37e85d10b762e0aa35c219180951a603c80e4a8cf04940c15465843a501a9fbd3f70ba1516610d80790946502626e93dd02d54e8638493a127c92afe6188a51165e5164a048c2d0e220d246028abf09c15026a048b2ea8c7079ca2254618ef21f7aa2fd2e309b951769b78738a7e71a3420184ba98374b7417b4c1381aa10b255fd4170fa21d04385820f27e6030ca2280d318361114609807927522afaa2dd32b01c5516661a8b2f180a2e0c618834928af16eca1fc7010b5250faa2ac20f280d514e34f84c4a8a3062c0de544f831e0844419936b018606faa26c2f717cd500e2dc9402a897034c21683d50ba551260689444a88f0124064544586fe504407154438d3206941508346a88316eca1fd417287b4fe42e8543b8b521bf40c8868908061abca0e84ba8ecf4dac3b354398d5e1d8e3b18888a86f4d5c9ac5435833212eaa19c1f5040205faa18c14105ed50be9d084daa6bf4d7c0df542d826a05aaa15c70106fd50a611084e6a84f068c26154258b7210aaa11c557078950860c8941f8d1212eaa0ec7c7110d502e108940aa837087c09281d4a83307ac0b1482d835a1a7c26145d58eaa20b22e7c5d50da6173aa0bc20f282950261a4821128115056385837ea8271abc36c85d0a8231d043e8540f89a6116c96c540d8e1a0dfaa05d3e526da06faa04cc05280f1c341bf9405a69e136aa01c0d30855500697080e4a7ff216c2e953fd837e4db426d53fb8d26130a9fcc7d310c14fde9f784dca7eb1d4c3e853f38186039a9f8c4db27df20e442f53eda65603929f5c5bf050d4fa640687daa7b31a2425c53af840206129d0c6af2723219c4195381a7ca4de697180e4a6b71e3c3b453518056047c0c0534380be018410353418e461d92972d2e527c94cf60f78840a65f038c2e8932b8e862182434c52710d14c6e10f93d8a61f0ebc24852f1829a191498c845d05f2042415452b7821217e4154523990ce1aca44bc6ad0a421aba39fc3750e7d1b3602486cc8d03149c3404895871e4eba14fc377053d061e2998186909b0f5442641bb842206ea449c0332679224624f930e911f00c49bc488d8a524caa445c36d26a1220620e923890ff00d49c8487b86e64e8243cc36d270109862c3826090e313249ad486d870a4bc242ec03d263520ee294932e905f00fc9a0482b8e1e4d0a1c0c36d07010a161b98284880f0e1c203472d84321cb226dc4c709b50e961c283a487570e141d542e186e20b82143c373050d0a0e1b9828285bb0dc416e432d86de0cb2144c37305111f561b692b686fb0db41be437b86da0dea1bcc36d06f1115e1c48456874f0e141d343a9870a0ea21d6c3850759114e1c4845288ab0e2422a44bb899212ea215c4cd085512de26484b68e8b1f543a247d38faa1f4a3e1c7d50f851ece3ea87b28f331f543cc47558faa1d523a1c7d50e8507be41d81ee8ec320ec3b04805907620123e3c83b10551d0641d87408ea720ec3a9400d8f8e00323bcc7c70ef11cde3e387368e4720bc3914823905e208a407c82f101d216e42e885a9007217440147ef90ba1fba3cac85d0f291e9e43887a6902b21c440a47ed90e21fb207bc88101ed219e440887e9053220441447fb91021fea3ddc8810f751e9644087a48edb22343b64727911a1c9a413c88d104d204e44688128fff22343ff47b9911a1ee23d5c88d0f55214e42988669043214c41047c590a61f123dbc8530f6d066e436819a8fe721b43f9481f90f6207a3b5c8790ed51c5e43c8716901321e440446e191261b82423c8970dc1211644786e090832254370483f91221b823b6c88b0dc113de42084f68ed720fc27b4769908e13da3b2c84509ed07be3b581ee8eaf1da40f747458eda07ba393c76503dd066e3ab819a81ef1d1407b400d8e4e0032391c72300191c7e38f800c8e371c6c00647178e2e00323adc211098e136c41988810eb6063c0de887f0d161ab4418888d0f720ae419753e78a424cba197c36f065d0cc61b783308973132425c44838996120a240c4cb090112162658484885b13342164459871211629e6c4d127994eee1ba93baa613134498453a9899e4ea29c5c4d327154eb611493aca7470dd49d153e584364dfa9a6c70d26994e162c39384a6e70e3c9b953758bf24dd29acc38f26b14cc62929330a7c708849a4533380ca4cca98fc22b263d4d2e1b7934a9f5f0e3c7d7533f870a4cfa9a2c38b26894c461c59310a6af13449ab530186ea4c02221c4d508850e7e1c5839e897b134425e4417871e105a208c38f0821103e1c7840e988708ac621443d89aa10f221dc4d50875110626a844085e70ddc17942f786ee0bda17cc37705f10d1e1ba834686830dd41a0433f86ea0cfa122c22704890a8e11582a2854f08ac1534465872211921e2c38d0789124e26984928923134c248448f89a6123a178c37705e10bd61bb82f4855708ac15542a584560a92154c22b055109ae114826a878f0e341e343c3871a0f0a1dfc38d077d0f061c683c088270e3c2094415871e1052245c4d309151236269848c898b134426244c189a2130225fc4d1097d130e26884c289c7133c27144e1899e13829e4c38d2791) (ReplayFast.packedGroup 6 0x336468983d5056a0164209823308521dbc38c886c9beb116440787769b2b1dbcaa28231056a147c6d14d7d9a9637d46be8cf51b2a0e1404c8059056a03bcad195449a2734b46888d1f1a2a348466c8d13070a0ad40778059014208ccad1c7230eed568637781fd08ce1302acfc3772b3b155c0378244ab37566cace8e470caa38faacec65b0cae396aacdcdb91b7e194c6e2559986ee103c208850300320912acbc58d26b1565629883ef2689564e049959180320322ac7c1610101563629f83a4ab1701941e255898ca6183a305c77510a6182aac3cb87060e2a7aac2c74b0eea5512ac1c37506ee04242fc82aaab0316342d8557f87e62146023839e8b5721442d5557d80060014131879f053155ee64a8307188155e62f782a497ef0d345fb55778b0a4e62abac3d907292c865918b21069e2cc298ac117262a08caab9c649063955c61ea853f2adf01641d5555f807a557aa89c0412a2555b62a583c4aad7179c07a8456aad31ba4379867eaacf2f8455a830317f1559637486f30cf5558e307956190a61dd2aafc1172abb1d2c3ba8234aab7177c30755598a52177c307955790d61de411a55558b761742a8cc49f2a31554e1ac8878aaa30dbc345876caa9f553c5fc834f17d9553e1a9835918ad55361a7813b0c660a3417e82df10f2552e3d587c8aa931c2ca22c219288952462fb9490aa8f401c16491a2aa8b00f41165543818608340df55418a6e4c42a9fd3490dca1242a9ec62709361972a9dc5bb0ba554e62c785b0a92b0354a4a5537883e40aaa9ac14302fd535610d80d329aa1372a99c0812a634ce411a552f835a1a7c260552d8e1e186c33d552b8e2619ea616c21700f230b2a94c71327c5549ea088380aa4b063c345832eaa470d8c9cf55218c860be2a8fc71326915476386951b84361372a8cc1350c4e120aa8bc7af0f7954563dd88448ed31de43b455138a560e529c8d3910d6550e61aa9438aa23129424c8cccaa170c1c0998cad8c520b8264fcc9f236e195c95a4c9f8ca6196c8dd4af1993e2bf4573849b15e1327e6568c9f19892b96a858ae4aa1f128c2508a94aa17128ca854493829a124aa86c689285d2b96a868ca3094a2b92a86c49709322baaa85c4a1092a2bd290ac6270cc13f060ce81d291033f044409215083e49ea083c1070206081a93ac497151d3eee93a8fbb083648ca95cd2b9245d50263828217094a5022a84c21506b21c04184837ca8e31c043449470aa0f0dd40d08206aa0b06841a2495180f225427f0c2b51fc1531609d94c4aa0715f412c5501839a4bd2a7fd4cf258952a61b294a8a81b0874a0654fd8d1a50d2a7dc1a1274553e617e8a56a9ef08649c1870b26de1f241c054f5841a1bf40618b82a6bf08343a0876126bd53c606194f0a9e7034ca78c20d28fa53be97180e2a9db04ec31981ef0f620b7aa75c11f024e00aa4a9c95301c553a622d848ea9b353640d382a2a9cf14cc31054e580ae08faa71c07902d553660ee94d90549538602b9340a9bf044410581bca9bb0844a3e54db8d121abaa5dd4bb037953662fb84c0a9af011404954d58856200c41b54d3833a04840ea534b851a4d2aa68c28d065d532609d94c8a99f03f415154cd829a1242a65c14309215326265836f0c660a3416f87b3108d50be37f942ea98f0e441c784bea98b18cc16f5351a6a206140c1812725b54d46042808b25b64d42a61c01b0255530609d8633267952fe03980e4a97b1d8c0df54bb8ec21f02a1cc18f0d1650e40df54b980ae15049a054b78e3a13daa5ac45b26311e3613180570e461e32a28c10f28a1516617f9458a9671c743ec54b18442138aa57c69d04ce0d12a49c375292552b60229343005552ae3a887cd0701526e38884e0a90305040c0546b8346076255fc265157d518640a8834986b4b8441b84da986320a44194c2986fe06fc602c7610fa12fd606980e297cf51841ca4b838b525212597c71128512afe14d802a94a306740cf802a92a304cc0b5494f94a251ac6189481170630c4597895114a230144a78bf492a74b843ab494f8b7603441b98abf12a6253c05b80c7018a09e499780e30b521ce49708c3526de1f3c388935d0d9221ec1c08c290dd61a0c11b82fb09921db41698c1b17cd2fd64a88b2f044230c46028abf273a2fd4a4d9489186920064148800a95306849cf54a7843e04940c054a58dca0bdaa51c19d0242075a616c4dd27ba05b24a8cc2d1862294410d8b2f170603446028951016e513607192e1106e4f924a8cabf25aa16ec1b987090436131c55f895127ca222ca0388310e7e0bec9b78bf5270621ec19282370eda188c169944c8e570664346872aa9431b9437586c8a93f09ac13e549d88061ffc215549b8e1616a4345834f28e1526631e86f6a92f100ca4ac5bf0855524e34c8343292317cc37b548f8ad2523638e8770a9171f4441c84dca90f165c13554838d3a0d12a40c70b18092cbea409487186a1c446188a51165e030c1068abf17060344071873b26d630143859483290a2fd42ce86950d9152263889348a90f30c45288b2f0186083437e85a91706521606885bb265d520e0c7834d037d50ae1ad942aa90329445978c2d1862030c10693e5106e4b8407180d11705513e1aa944ea8ff0344071547d8dfe136aa3dc69528f31c44364545586b65152a3bc25b2705))) (q (ReplayFast.packedGroup 6 0x1756ac18d5300820e0c05e854106ea0ddc2ee82a3054a0084285826b1a6a1754340876b0b0a21c613c8d628467010411987770fba0e542eac3d71aad101668d8041070602f42a095831af208cc3b787770eea1d343ee88531a4a21fc1ca83d71c56202407885dd263a045c3b5845708b2183c308820b026a101434488710caa17540b54d25808208cc3bb87dd0e9a0e0cac1837506ee350c6928d3101e217bc43f8395022e0aac66c83c902a235fe009801b0125350e02082330eee1d346a1826f2b060dd41bb8d7f1b0e03c42f781191bbe0aaa6a1c04104661ddc3a68d431c1637be07481191bbf06bc6ec4d438eee1d3405e854106ea0ddc0788119035e350c1558dd9802600840644d438bae17bc6a14d799a36010405e85412b060dd41bb82c905460a9407480210bae142c2f7826b1a62361c71c82311a870e0c3b788090ed611642c2858709663974acb8e149a370a2c1ba83771a36533c6c082c91a85346eac18ddf0712346c05e854106ea0ddc15194cf054a03a40108d430bae142c01e826b046635e43b788090ed611642c28587096637bcacb8dd899db0dd42c78cecab3f1de4117557d87aa368aab9c65b0ad155860198230a96f0c84abe535b8a7e159a985d3392a8935be01e803319b502f66b7824b0179391e61b830718f138be0788e0b86ea0ddcac182ab0bde38e2703c2c10469380e3f487649bff1c643eb83948e431c843f34dfd8b0e4d6c9c247258e6a368a05ec0bd0e4a37ae28f852b1bd537ce28185b08e4b35bc05e87249007200c40b4de381ea1c5a6eac135242a4c2c0b34dbfaaaa1e4443d4da380b202026cec655129d366e28586209b1f0544ab94d8186ea0ddc6f995791b1d1c963928e4a99db029c13547258e4a36041248cec9b030104acf824919e20f346c04d93885221b2392d59f0e4a37541ed8d85808236065f3823099bf140c12247258a7e0f5402c80330e4a08c43b787770ee21c6439a871d075602042b4849f1bc51c9601983850e4a21fa632c779046123461ba82958b3202cc13540bd817a0e5c6b7959f017a145c29885370a6a0ddc27c824500c60dd427d801904d613f400d82ab11a2014414a8e3f1bfa0dd41358d8107aa00cc723853f070a31946ce82b704661dbc38c876b10da161c2c284290826384a632c5df1b3923466878d0b19e2341c66f8ce30b0a0e1429f85df056e1dac3b7822e852b0dd4135959f052a343c6858cf11a0e337c6718585070a14fc1e886530bbe2136a5b8568852b567c37982030922364c71783d30dd21bcc33b837504d6080c0fb837719462ee46328c4908fa0a547198d851b4600cc234825d02fe357c0ad88d0852b0f4c1c2837504d614fc2b48849109a369c72e8d87052a356e2c2876a909b0f4c29f8569109e1de41bb8033109a08cc0a88161056e356a6c9ce031b26381c01985df056e194c30795610465356e18e8d8895eb00c40ad8d12911f140c20940bd9ade09246ff80bd1a051cce1ba83772af102f605e839f049256a41f78e0b2b42366c57a8d5b00b20f241bb80312b62056c04087330e962084ad5831d02b60ddcacd8dbf095e2b3c719888f2b0603bc6d155ab8062056c6ca95ab2b06344c6d355b180b20f2471f8e470a7e56c428d884f0ad238be123959a95eb56a41f78d9b2b420f2437481f708ce4d2457a8e2f1c7556c601883770e6e02040ac831d1b7138be018805902b602043978719101238bc719847d01e256be1d584ef08ad38be29f83ab08fa38ba57ac6f32b3e080c24883771abe355c6a9847d15ea196c18e8d3a9b3701641e483750dd20ddc37986490cee185c23382a51b36357c6ab8d531a6e14fc23e80f50bce0eacad6c4572b4f20343f34d9b879200c46cd8e3f1b3a14fc15a95a58a3e523c1194d9b806201640ad80810e6620842578e331a26366a6ffcd6f2b3e37fa705c0bd073e0924ad083c92b3e11b42348d031bfe38ec0fb86e9269207f437784c11c96016437486f30cee567c101849106ee382c71c847d15ea0c74acd5599806608ca705c53f0a36194c2b488490e3221b41d5842908fa5664705840315f2126466755a18de6567c10183750dd207dc1bb815102fe11b42348677299e569cad08d072b4a33faad0c3c900b256b471f8e471b3a0adc01995a0ab5b00cc02c80810e621dc4ad58e5b1b4614a415b8234ab570164040872f0e3214fc6ca83ab08fa38e2ad3c6e90de619dcad38dfcab53567c12583fcab4b343cad28ce2ab4f380c6c98e072b4b194c15b894eab4308cc662d33901012bd657a8cc5190e0584445c70d11154c9e24f84a514f14c5653d8a0f093229fa6cac51b0ca6213246ac4cd01aa07ba468c0ef06ea0ddc040872f0e661c5c3a588d111aa0a3408b4d7d93fe0c145014d4f8102347e39887710461344e07782b5262902f6acf837506ee003c0088013005a0134023804b0732091428185050a7615341558d131bfe02f46af8d4f19b6147c1ea805904621dbc38c9327075102f6681838506ea0ddc155826b00b202f420a8d7d0136347c1ea8e4a9a3f01641c2837506ee0aac6ca87190e2e0eac07880ef08f611946cd40bd840607dcad0817f017a1ba437986771b4636746d383dd02b6194c57540bd856a03bc05e8233046a14a472d40bd8ede1ddc38b874d017a0462689c37504d634b46888d1f1a2a) (q (ReplayFast.packedGroup 6 0x8440de41bf842206fab07c30506062bf2b06c7052429582e41e87d3269958261e693d6ac0f11b40ea560588fa55aab01c5ed08c958062f786209c7f00f471f55ff857e08d2afec00107294dee42e937b04c157ee3f48776abf300cc72e55f78066579eaf3884e9ca700f47294117807a045aafac091030957ce01980571a9d57c639b87eaaa67015ca9955b3abe256cc55d55f1892e129455c55ef85c60a92af6c53526214b9610d92e49ab714646ad55eb854e0d1aaf4c16727ea0df22b1c59f0ac5387e010812a899f133c70f55e78a3e3192af2c0fd025552cea598394abc711f465155e1859a08faaefc805085521964258864abbb0d840ec55db8bde576607e82a8abaf010c04955d58e32202422b845509de100c1d255d380ba15141d455d1a76e1992ae7c135042e126437f93dfa7be1372ae6c3f110a1572e0598599082d57262f782a8ab8f214c30453d185f20c7226ac11727a21842267c4cf09aa1122ae2c24905ed570e10895c1ab72136aadfc4ab103e1f62aded3ff070156ee38493e52b734fbc2e955158d1a54549a555b78e160dea9ffd3ff0f9d56d6a3686ac8107347c04155b3893e307a9bac39126e956c62c6840eab5701941e054638e224f8a614c0c3041a1bf41ad9463185156a634f81ad068956861ad835515a1508e0379422ab274edc3305573862a0bda993c3d70a3a55ca98ad3272629562628d9588ab071074783555d80ba08f2a3ac2b7059239fa998c76f046119b62d885030b161624336836aa62f1494118480f8a960f0a3a3d31d08b220243a347a3901e1e8a755c6930979397628f82309ca70b0c0db8e3fa62e08d271cc58d0825377e3048dcb8b52158a6dcc5990829369ea4682309b430e2407980970e2d360619982a89acf14fc1ea80590751358e2a094e49aaf14fc1ea85689a6f1df438d4d31856a0b0c7618ee505520c7c1998d311d5534d617182a69a6316141188d2fa6f64e6268cc7892661345e05880b30689124e32284929a2b13ec27c842f0786344600c841299ff00e40198e6899cf09940d4833e97bb03d415882991c7208d23d0c03d064203bc131878b0f0a1e843b7829909d608d2417c52b008208c22d1c77d0ee108ce04e8de70b4608cc6948da1105e0ac415a8d3e905f36842958041105e34fc11a80ef0eee1d343ee8119022e0e540d781510792372c1ec8e0b19d520be6d0852b00820e0c05e8377046a1ddc3a687dd072a0f2441782cf17ba03bc08c8117035e0544673831d0ce6344471f887f1c1633fa688c3c907ae0f646ef4bdd817a0b3c020852b046a1ddc3ee83951a76355c1eb83d91abe095c66d48d1894e2d9a417c1f703fa20ba119cd371a2208cc6d0482f83ae36023cdc17f04ae0602119ce53017a0dd41bb879b1a7e234469a82330642357c5ee82cf1aa51e6e2ef852b008202f41bb80ef105e08d43b787770eea1e6c3a68853052e045c30782cf02a2192418e8da8905f03bc2ef852b008220bc11a4d119a6e14ac0208d151a22346469880ef046a177c417c76f0eee1dd43cd874d10a60a6441783550c21168e6f3809d0b4614ac02082751a2d349e29580410469339e0d78db907920f647058ce69a2f34546888d1701de0ad411a87770e9a045c0ae8d268b47379c2958041013a09d468a8d1101de0ad42d18d312aba39722d1c2b5069214ac02080bd04ee34bc2d182348ebb38ac33045a38bbe03bc1c1876f0eee1dd43cd874d0fba214c4178117072a18442d1876b0a821d746b34d379ac634dc1648da69cbb0dd41bb8119022e06bc0a883690c360c7272dc5290bbe08d414b8e398f361dba719c4191a5d38be1078c289acf177c14b82990c22183c16782d928ea1a94253866510de1ef23aec5df01de1dbc3bb87750f361d343ee8853052e0a644178117072a184430782cf05b20c9c10584a70df606fc332886f0eb908ce29582329ac70adc15a8d669a9703d42f3845899db056c04048d191a233b46a584191ac538ae3e988769bdf1c1c33088771b6f1f4c1c04d878e0e0e026c0c37506ee2f745ef834d163d335e38b874690e310bc223447787d215f2202d2eb04790276145809d0a5614a46c0409d880a350c6f3809d08ee1ccc69844779a8611da04ed58310e2361c7198db7059203c466b8041046a02743bb874d0fba045c08c839502a205640d783c91bbf382c6834db78e66396a6c3cd870c9236dc3998e529b6f01041ba8377059208d43bb87750e9a214c30785d71bde0aaa6c3c0412b060ddc1298d87059208d43bb874d1bbe06bc98e811b1b6e05445574ddf86ea0ddc6ec82a29b0f01041ba83771b0e377c11a87770e9a1f7408c8395035e0f246ec82ab1c2b141427e857c9c17010cac94ddf86ea0ddc15f82a50bde3712438cd5f10e2354e1298d3a90e3560c6a9804104ea34fc15d82350eea214c6ef8d670bba22344384ddf86ea0ddc2f782ab0042004c06481f703fa075a6c3c0e91c5d11de2fe958308ed35e62658456813b0b2404e823486d714b42be409d8bba03c41c480bd06d61dbc3bb877510121d34429845708b24c7408b860f0c22127c31381350d12064410586fb0cca224443a80570f8e07bc38b809d0975350e1ba8377299d3496182830f1535346e2d4932e880b0dd41bb94cf0809175632a860e880b346c2028d1106ea0ddc2ea95791acd) (ReplayFast.packedGroup 6 0x2ad24d3c9b313565c4424b89a6936726cc4f45711894226aab87c30b18915c36383870b19614e5e9cb854f07f52ece25084971765070e1ab96db180a070a4d9c9cf092a26ca4d5c9c9093626aab85c52d2d8d5c2627d85c4ae0f30cc1ad8b2cae0b0d5c1ac8b6eae070d5c1a58b40ae032c1c1ad8b84adff5bfc596834d17e55bfe1ab834b167d5bf61ab835916395bee2b08f2524b60f3c91b56f9814a028c10356f7801e004406d56f5820a0cd415156f3851a5312b57c2112d5d5bc623884790bda1882b77c391071611bab76c5f908dd05360a685f905f15bae1ed8e70add3195495356e7845208ac4c9930d12dd5b96b64895aadc704b417c481990321f42b70c49b15715b7e030814eacdb04cc314966cadbb20143e856db841e0d5c1be56d98a0a142c2e24829899a4fcc3468828adaf0c244a756d58c424b123aec30f2a12180c3ae56d38c4e5542b68c1f926115b3e2279518ad9b0ebc24556cb809204aab64c22704560bca414c829108952eea358355031e52eab63c5470af94cee019933b2bf1585e2e19616a7bb4f740b2446188c258eaaf4c21502220d5caf456c587220e3424545f984560e442fc8514ad871b9c378807f8af619fa029c05300fd54de96f849088bb11749c54667a0aa54dc7a046638cce1b4433156c188ba122ab5fc1a303a95af61088a18a80b08741ab9404ad774a2490f83cd248d20069f98801292d1d8e34481910d5a1d8c0de432d8d160cb2b2fc30f2cbd5ae63d782deaa2b1324a8a56b782225abab5ac70509b95ace0a682f8ad6304441ae94dd106a20cc3a8936b02ca0794b0856af86ba4db281dd06120760f5474b5391a9ba0d749c8551586e254529ded3bd09b53eb67d686551f61059e0888166ad5b0adc75f56ab83e21302b54c30f0606314a81ad02b206a0f3482956a783f20be238dc7310e355a963869405a80a1f52b51c62709094e5638484dc8e3f4e5438f56918a7e569278ad6911e295a8625184a518f1020e0198082a47348e43e5569f8d4e46d2b4ec54507595a6e0788456ad33053417b4405880a1dbab4bc5e50ed55a56251951aad273cac91d83cf24c11dce1b286c88b5716ac3b95691a44a0f3c926568fa5c6037aaaec5452ab95a360f98490ad170f4c925527fa4fe3f1420d923aa0e73f6415a9072ad13414c15a914aace30414b385687841e0d6c43c5685a5523ee4b41c41f24615a0641487caacff3a5415a8ec0a97b0644a5e94daacfb59ec7908f0107963bd2b3dd67b241a0f4c919567b879e0f6492b416d894e05b274cc2b51d3151d608881629d2f51d474b82b51d8507860f08e92838307040ef81c28ea700f411841e1856a3afa0b6c66710ea1d4c0b4c16d03c205a29b6d4dd26da070a3adc6ff0eb559e66688b0109323322b3bca550602290ab3acadf061a3252b39d2b705f157460238092ab271c14ae8530d835a0d1a4a8c629261a2542a85c707042a542a77dc6032b26137238fcf1f1df63bba0cdc19b0e3d59c619a82a8acdf085cb37545982665162b37c4a50c5204cc38284dd106a59b63a887af10de59040b382b90cc159ae37d86030cc159a631481332679599e3828217094a1372b32c6890ed9598e3c087e9267d596620e842aa85b127ca16564f843a5962aa5c0112c9d542ea85954b06f921ce38c83aa8fdf1fbc439565f842a597ab30c44509cd597e2529658acbb4bd4095565b87aa0f6c90656598e1a522c3ea56578caa4ab2ae8c4a12ba21372b2ac3ed00ca203ab29d3b709b959464378858ac9f0064049564d82020a9a68cc06507851b3608282a68d03089c366438387061a0203dc03300f52f762f38bdc8f4300e468c42b385661e826fec3871bf9375624f8dd4a9db132ca76429f8a220a7a2eac51b0ba958a610c96289cb70adc72d4d13807a344a616c4a3185936fe2dd8dbe92a3084c4a854418e165102a24c21928911d6e1a9875aac63151cb18544d84365132b16c039046157fe01e95feac131474b0453278a824c9a46ac37311a9525e06a9496a7e706649f9547f843251faa03c21b280d55ce0a4962caa4b0504ab94cff808233faa35c3552a4950ae107942aa6d30884a3552d984464da243fc38310fd1f5638687d489a3134496c564bac9659344c1834d122d59361a7835b11f9592e4b789a306aa23fab24c1a1068d591e2939574a99b1914a6656458a8e152437b557f8a6255fab21c5312621590631482deac7f116cb1d563d8e1216a49c894dcac77068c26056399d920afc743563780da0f02b1ac1f903e60752b19c591082d58c62c4852d0a2958be2a783c280d301a4103562d84820bdab15c2c305623fe2b14c37926e221ea68fd62b1a3e58a41ea92229a3f347c775562bac56347c773562bac52481289ad135056a0b248a15135a0960adc7fb503ba26a0adc15a903aa26b3fcc1649134a0c341848ac82c91ff9418615b82b520c158a61ed83cf2495347e78983cd1df101ee68f807aac4f52441545625842a059a471c227071a155c9b048e191c2238c28a5623841e086410a89f8ac1b125cb065621939a12644f3561f97a6034453f561d86960d34595561b86960d345945619851a0b2aa25c5b901a61f443e78741100a216ca2580e4ac2f170428a544d81a25132216c0d30b7210b2b0ac6e70dda1b0ab09c70f0ced06fe0c881beac23)))) (q (q (ReplayFast.packedGroup 6 0x111427058258aa61bdac11d6450af96066aa79818b0434e240ea4bb18b7216ec5d8581f84325fb2b01c4792c0611c2c0ec5bb2c1d606e10c837eb03331ec1a58c668f2316ec14387912c1d605e2dd85d10f220a1ab07c7032c1d6056a9380e2b02705040be5503844e14242809502b023152c2be580f824a075ac06c5b90235602e1ac87012b6a5422bd0c7cd0f921ebc3dc97a105bd602630d86caaf9f1c0cbe75807848e0be2c02c0b704f9600e30d9612a9171c1c10e934d0942522aa1ec2230e26139a08dc70b287a0dea08ac11b000a0452ad1c0572b4608b2ae1c7092b85600620185b90dfa16a434485cb10be1f1c40284bb2fff079c21557fda5560f5492c4c598a6a16c25a3cb4718b20d546404b6d869e2db2bfdd17507ae467aabac0312ae95d5e3829756af17084cbc557378e065cdab60c63d2d81304e2df8c12ac8f00d4b2344618d2e118222ec63d08b95a663229698a9f70d94a7d4d31807234c2336c52d0cd94e5ebdb9396afa75f4c9ca562f886a58babfcd1a11ede107c8ba57f7a45e3edc20d9270a7bb085c9ee5621938e588447749c7afee23a424f89c6afef129424b88e0829b053498c524ba49648141e89222a4970f5c1e5924a8a8f151c2e257f5875e5332bf9d3f506f15fc60fc84c0afdf4fc4be4d7c919214fc638493f10ba15fa6bf497ca9b6f36dc43057258a9e10d42e25721ae4a5c82bf6d7e928295fae73583cd1ce95fa69fc97c4afcf4f3471c57e580ba4d0299cd33904592f9e693852b00822f9aa98c0332a6201f2bf1c51f25695f8628f85250a5648eabefc5df0c215f762ee861080f7015c03d575b869a5d6aae0c7092b815f6e76d91e907b646fa563c305158d49a621c9268afb340ac0ac9178afaf016402b8f50afab00f474257b58a4a08d2af4d7b52bd15f4e38495b8a7ff1c2c9ff9416aeb7063c7174c39860e30e259ad75b16695f4610a830f2f9557a6b9795e8aeb70c3cbad57cfa72a1584adc560f8ac2174a5b7d60f16de0c3c56557cd842a083c54657cb8e160e02be4cc85093e2b72be3c49115c95f1638585d0a7df4fbc2e757c3879e3e6a9fbc70927ed5f0625284a718e9173638585ccaf7f056c80157bd8e161734bddd3f928295ee65aa84a515195ede1c6838b07f55ed6b978215041e2a42bd9c10908e92cd659a830315295ec63fd883298df0d2c6374b6fac1e31425a0cb6f069e0d6c5a04b6f96de0d3463756618446598291cc35924725b6abd7c5332c011b361a286cd06815eb63d396189df71c1477d57ab8e0a125cb29960caf53285c53657a783f2080405a92daaf4b1644218840eaf475904bd0c1e5065d5e7e0d1941aa7fb086c9fe53f3ad024fcaaefd5df0fa14ff606193fcaf3b38acb354169894e05a27cfc4031f3d2116536835d14851eee14688450f7651aabcdc05d047d05a603c816898bf0d6462f579981863e024d9c49f1365285e50b8a1906aa2962bcbc1f326912d461a8835316a145868ae916d08324582bcac35906a63182babc7072ead5e4ea9b8ae4838704440e157918df650e250bc34f06b6285abc7c6030df6086418595531c564852bc6c2c320955e2e10a820b14315e268cf86532345466e8cd9787a51a195494457858b1216c2bc1cc0706023112bc0cbaf16ea0d4c5c8577fa0060ad487e577d843a1372bbdc1a106c20d0a62fc35318bd5de62d78514aeef219c35457618e1a5012b47d68f09b55a76bb08ad4ad1b5a34b4e8a6b061a280ab4ec3090616283ab46c94f14860c3c4fe567786160c145b854f985fa2e32869d0d32cee29aa869d0d306160c1451f50d3a9f2253a868d68d09cd35f686890cf0832434a52bc05d2d39295652b8d7d061e0c1c52a4a5794d6283c1818a56aeeb086cac95773aee60d641ad8a14aee728941ab8a52aee307c4273576f8b522ebabb6c499178d5dae252849f17854c560a89314aed303fc2375767a56e576c2385765802a008c0645763876601c2ac8c00f2b215d861868bf8aebf07cc17b571b9e1e5c6c8cd575d88d217ea144c0d505115d6e5458305150d5d6601c8f40aeaf1bec649531780724c5a8d5d18723560f348bc5755868a0aa2ba9c35118c15d461a88c56ae9f416415a9150ae9b099405a574ba36e3ddc20f917cae93129425389a8936326c44f384a311dd5d1e383837cae8b0ac48a15743a22a0adc8f642dd82660b72ba0c34f167559e6b3c97432e822beaba1c4a5093e330aba0c49715e55cfe2a783c6ae7b106c818573ba5d6358aa17c5a9285d5ce62f782a6969b5bfc6018c5f06a22d32b9bc7050e0e323ab9ac2b71ffd5aa6566830515bd55eeb54957aa143016402b90a0ae67117c24752479e1e491c1ea9288ae6331dc658830f15d15cbe10e8211042e2a2ab96d22f1e3a0f3c929572bacf63c82b94d37508e55b4e26596d2ae4f48d415b9124ae4b5c941eb83dd1dad5c968e383d91dc55c8e1ae8c98ae4347cc8e183db1dbd5c7e787921f079e491ab8ecf0f243e0f6c944571b82b2410ab8cd4cd15c959d6b3a8c02ae1313e4b845717803a0064007824125ba01c264bcc97169a0d5462f4af195662a2c1ae8ae295cb2b945785715a4a64a8c1ea8f1cae2747cc8e883d51dbd0a7eab9829eaa6f5b14a9b4b4386960d5c1ac8b42ae23150485055e995ba082c5a549b3826a57a24d5c30f0616) (q (ReplayFast.packedGroup 6 0x377e217985a9b9761e43f34d93815a10cc2084863abe2368a3a7c8631b26372c3a78ffa9b974d1429891509b27364c3a78ffb1b960f448a44dcb8a3211b423491552292158c8a24863a27e1d3c7fd83ef0792364c236915522a24524290856308d245122b1c47d0a7e0e1432985dd10c6001c1d587e70e321f8c429884909ee158c3044d93883a372c89b912f227e345668a842f073e003c008888f07851d3e20e8d9300221d3c6e5839f31f244fa6e5d8f5227d218e2ee853f0a4211f432984571016202438e88631bbd1d3e6c98011227e372c8aa853708ce0e7c6fa91490e9e45126e5c521257e37d429891510592217429f87750ee2214c38e914907a2194c6e552bf80b245240ad95309b2710746c9850331f663dc2339137227e45548a4815b257e44bc02c953187a61484a9852bf87c663fc95f58f7a27e45148a498fb1b2613ec281841d0e9e0e7c007807d225e0f0c217913680fb056c0788389006e01641e9807c8e9f056c0788389006e0f241f1912f00b201f623e98f709de0eac3f5874f0e6e003408980b900f963de0ad80f1006e016423e845731ee2042c7fc00f31fb10bc1e158fb9b2613ec6fad13f2b9a3af26c9cd93227e57346fa8ebcb13f0fbc2264df5883a37d489f9137228a104c2339155085e14848a4912f02b60f4c02c953185922174a98877701861d3408a4df59b2610740789137227e105420995cd096610a42178ebd225e452402c83d308fa627c22a4d938a6e45541c5839d0a0237d40158051072e14c420e913f10ba1dbc38c913722a24524c7c841307a2364ac7cd1371a2a44ba6fac537083a03a4c7c841d226e45548a284150bba21742598df4b1f3118c20a91368f430b243d058f78e9e1cdc08980c300f963d61f1912e8e4b1c943bb58f3b0ce10a46b34dcb9b96184a88fc2b7058a0b247f75001a0020ad4161911ea00340841589000abeb088c0a083152be9610e31d9842b1e3504407058ef841a030ca4252f98b764be49c158ed86ba180c3595417869a505ac75c3032fd130c6108937f186212e259cc09113f92c865908b4316a22ce2c74c6ef0dd21b1aacfd59f10d5639e29685b0a9330a3487e44d389a6526268dc6fd1a3561d627e85b0891312241e34747aaf62c020f1c0f11ca60b0c275874681cf0114c3a40e181c2078c07358318e061f343e7886f10b660c433258e586e204cc3a258e383ee080c0bf58e18e020644717549781a6552236bc6d7065d4fbe9f793e48f570d4c3d55363a6c6525ac6fc27903b1637631d867eb1b7128c26e58d98b7656e638495b92a35635ec6b8fb0a9570854a55429781ea0a5ab84d7092f09635e913841f253163562c68414b1a715c42bb8514a4cb4a2c932841d1f51634628785010b61633e28684ff0b61633627c83c4b197140c27d857c9a6f02440c1423d9a6e08f2c64d5770f0a1dbc98b5655885e5952c63c5410acd63161c99352b187085410c8a0a8e2f026438b58c187924d12c5fc47d2ae1555e29495572fb962f629a9580a91b147cafc948d1aad101620282308f57180c34586fb051a0c043d5887d0d595e8e11181808f571eac3dc97a2af5b5eb43de58bbaa364d3cbe558b9834608840eb58b781a2254ac5ac61d0c2e1452c59c54b077d5fc622d97f129d1069e0d581a6b10b010cc4258b1828662be10f817eb15b62943554c3d8d7662aa564cc3d061e0c145644c3d95b60c1c61e58ab8a6616c2c54c6970a2a10242614789aa8a00f40778788b14f06b434f8342b14b22243e9837e83870c240e158a38a96562ac50ce2b0cbd62661c78533313160fe37386e5307d069e0d3802a92a30c1c4a8546fa8de0df2a29c1ad28a51a6e388977127f51a5e34b869b0a29627ead383a6b13b1c4c270589b8ef22092c4cc58d0a29625e34998958e221b1ac49c4cd099202842c38406b123012c064588f8e2661021c1d58d0e320e0ac46c2c92b31622e13c8e58b0df010cc3758898bba13242658452b10f1de442e5885815200aac41c80d30ed620626584c702b612acc3b987f90122072c3ec8210fcd61ee05180a9087d563626684cb2b1961e641084aab0ef132426580f108a961d607f802ab0e71c64ab8587180b20e9ac37c0a9019161b63c2809f04c6064c38b42978bce0a5ac35c65b07ba15b2c34c01b04820a8ac33c7eb0ef257e2a30d39528c21212c32c71327515a9610e96a4b0c70ddc31d86f692a3129c4a84db9816636e2c2dc06f30b5618611184e2a5834b04122585f9f1a3e5c1e68fb8b0bb3efc7cc83d5079a39ccae88f8eb0b7155c1e15859929e5b8625396e08beb524415245f18bea17c437b47a38a6a0e7a2f4c5eb0bd21bda3c1c5df01ea1e0c3d18456b0af1a541a35855a6b2166634e859906894fae06a93eab0a71b6c33258518c6e18d428a584f8e161cb4995953ab09b0e040f587cd0ea2538ac25c5bb10f55de62d69778b09318e4a9658478b721742a93c2192a4d6116313849f0cc9610e18c9430b08318e433b583f875e4c3c1008440aa4f549c072583d851e0b7ab51c135093e5a8ac1dc3af07f9538e10994e2a7eb4fd4be558378ade60daa8dc7092a3560e612a867cb06f15d49b058358e1e1b0ac19c7032a3620d441b886f10b61974c18c6db0ba560be187934cab37566c4a7582da20a0adc8d7582b8c721242c14c713304f) (ReplayFast.packedGroup 6 0x1e7c484850711ea27241088391071611c44a2810b08de144427f89cf0c421c1475589c5032226749de48f587220e2c237851109fe513a3cfc79f0a0d23862dc97ec8f3f0e2c1c8812508e1141e283879f13923e7ca3193308f3f3e7c3cf89bb28c648923cfc01f323e0e2c1c8846f2a5217f430d88eb13ae252c3cf89ec8a0f0e2c1c884d708de17f42838499136e3e7c30d991f11ea2334b9586ff003e08741ac979b110e143641c84da8a0f0e441c5846f0bfa144427f850d0a0e238425289cf1f3e186cc8f9213128926ee475849f13d126de24b849911e1237e4dd89b711bd61fe1ad98e0a49b110c22442998bce0a62915c21f03a648460fc818088af61fc22b520d81224932901c31b1a6d24be1b9892e9f431c2c2e94f958b7624ba7c5c38b071a0e447d08f95240610749068f8a9f430e341c88fa12422106c7da847d1f39483623e8f86a4070e2c1c6838f0722480a7cac41f08323e527d0c38b071a0e44915847d24193e561c6838f07223e5423e8fa0919316fc464526f8e1a007a8f0c41b23c149161ad94df180a5422909d213003d48461c6838f072249bc23e9244a407484423e9202b19f030ca26493591aa24d2bcdc6890e021ab2b95c8e70932275a909c51109fe143428388e1138a274c3cfc6893015026e04d858704c507fe0ff86f68f3b18ec1794297859e0a5c3ce877d0d350a6607a832105321e7c9c24fbb83420cfa480d1d1079a47ca3b4c5250b061da411a48b392020e2c1c6922f24a60f3445992a297ef0b14161905696872fdc5a149899f762624909841d1f19513e27298650c414cc6b77851109fe3e8ea948620934b0d6c00f49a186320a9a4cec357003d22ce12a88b2931310644c4499988363ee24c4c41f1f4522ce4c48999059a0e2c1c689010e3e092c1298511005222cc1e79179212a0b3c153912493330e2c1c689010e3e092c4c4899d2e562664459499d93120e2c1c689010e3e092c12988b304ee00cc1e791c322f2425415d869b0b4608b24ccc525071600cc1e790950d364bac998498987160e34903838f2482240420c841b2e5609e47cb4923848a0962480cd85071648ba46dc6eb0dc619ea459c38b071e3bbc782841908363c8413c8e708d371514bcd40258dd61b1200fc69b134a22cc4cc801f004a005ca3180c89167007c05b899d12465134459401f803e1a6c4d288db133222cc06194631201007e46d899907160e347cc8f8f003e3eac222898907963eda46dc8b30436248c4ce85bb0d3626941c58391289e16749fb88db08de186c4d0567b81a253be10d80e2931b02dc071469b931a167434d89990dfe248ca2780b729de22ca23fc47f097126364c6899ca9df034493dc21b29de136a4c6c69b131a26624cac5bb27e1263649185bb137e22ca34dc6a332462674c6785a9289e02dcb3d8901323e2654491838f24f6100c4c68445133a22cc4c486fd2aaa1a6cc9359238d462674c6789918b524a4246dc497094a2644c9588daacf7267449194f51165513e1c5838f1101447e88f9000a52b160cbf249bf84364fc24dbc4a5093226fc4b889b6a49b15ecbdb476782660dc43b394de93e349344f4870913e14936381870513c9489628884ff07160e44310846e9f4f10649334fa58e0648527cfc0290716005c1c8812b08e13aae1c783911d553c562dc93f6965f513ca6e49718c725b1234dc38b071a59ea00fc8b3131a26740128017071e0e4400f992d0d36518c48080c912e23aac4ca49719166030c1c784031f491a6e4c6899d134a633c37e85a90d3622cc0128017071e0e4448080c9018650e47d389710806648a34dc99d0b5226341c7991f132a100c93d401f931a267400f84ff0716141c00b838d088e262434d89a5319e16a478a924d244a024c1e6943d0afa4a5234dc8b3004a005c1c78b2f0d362404064899501863e7ac96c38b071a0834109890111b602441fd94630ab62694c00991f13295f3e25097ceb2570e341c8992982861232c93c85f0e820382c92c61b2ddd648ea298994b24307e40f981d6b23f068ca63591da46e3bc41ea9208aa1b08741a7950cb237572495b81052611520618c9480b23316a49f85917843e541a5fbc35b16412d0e5908b4317ed5afe10f96beb22b468c15d91ecb2270b14800591197e6300c619834f2d491fbe3f784a709422aea3f7cc0f094a2ad21f0c7ef07c1643e2178e38ac9f1284185964ea7a70d849e9590d886e5bdac85c5530c8a562aba6c1a92e99642610893bc9c27107c20d8e12b20f154c31c958a8b1316242c586f69b0b14ac6c25905876a0536322814c992f0b0415d91f698db18eca964b6d8e1e19fa59fcc9716da2cfc1ad8c6c96db0d345b64d9b89f6366ac7dc1092631464620c9190a8531c4ca144acd959a63ec18182ff1805640e0a395f0ae6718e4b9959018de21b9c33f440b81ae102ab2bd657255163fe571835315a163ee55e82fd15bd63e61ae8c62959b2f945668309188163de0e896ca882f140c20b58f58c760be2c3cc38d076a117428a415388f6115a075c15301d6045a205c40b087d5ad695b9328ad67030c5915637828657c631c848eab1f0644618553184365ad2241c42b1006120aa8bc6452d654afe1a9828d2696545ca62514582c2368a89bc0572b1d449e2ab8247265209123a7c41f0e9e449a6fac42f2c6d))) (q (ReplayFast.packedGroup 6 0x44623eac2b9123e24641ab87d50222231c272892b280e22a23eac91f12320d5c10789310e16274c1be87d10ec20ae425c93bf123912e6115822906c64eea15cc38d123e24dc3ea88f7041e24644e287d10f921d843dc84b9125224d448e836928d6275c08582b9136d12e648f820f138a1f2c43387d10f8e1d843e687af13a60d6c11381910d125e6c9cd9245037a12e449988c70572113cc2196371236531449349d7a77e247a3eac7d51232274e48f822706120c2c17e88c71266610c48d47d58faa1f2c4338937123e249448e834f126222a44e994071255274e48c868b123e0d3c38595291266180c4e7c5a90d551f5649b891f124a24741a795b712610e36498838d0fa9222644487d328551f5649b85fd123e144c1158501044e246431083590faa24ac389952911ee083c4e287c90f961ee4433979b125224d448e934928d60a340f998f512351f5648f893712320d642fe821d0faa23dc492891d0d1627143e588672719272618b879c938b247c1ac822b044e21e4a8482fb05fa231c9dc891a924b08ac11483611f751f5648f9455126d0e3648f89310e161f544e489d311ee083c4e283630d7a247448c934912560e3446389cf13ae24924e7c91f2c9e273a4ebc9190bfa089c04889d71266277618d857b04b1275e48f822b044e0c2c1be87cd0f4e21bcb0689272a2e54d448d810b2c3127164e98931115223dc1158229277624740c7891f041e2724385981b0fa21f3c3b0885b2eca030c13e8f5f037216744e28d130b9d274e49888a9123e2724385981b0fa220e49f294631255272648f822b04520d249dd89d312391f56498891f045608a40f89857123a272449587d513a70d2c48c47d5923e1f5447b821f118e597c4e7c61b12651f56115822903e2615c48e891f0e16063c9fe88a8871b17f448f822b044e0c244e287d50f9a1d443d3838d2c32249ca8b891a939308ac11481f130ae2474104891f1262088c11088c711ee22a40c7834d282e1f443b089c5018606e24e2c111123126ee11582b71fd91b5e36b82de936f08ac8004935835a24d24d3c7072a4d1ace11081d48d631acc36786b0934b005c30d86eb306e584a06ec213283203721c6c49907192676884910d0ca644124c2c0a9288d2606a11990b286125ee2a0851f0ad125d637886e70ced25c631b855892a31c04ada837a92975c7c4a8894b07963be24b6c26d068d25a694285e72285258e2a297e492af3c441e9924892a33bac4a5c3d307b248124a3c355180d2516108820f041a299a49ac22b04521a7c1a3492f841e083445849158422030cb4741e3836e078a487d62306f1242638595bc920b241476b83d5238d24161e783cd1dc523d6a2597ca91e308549fa962491d7149c1ca48e787aa45c2283c70d0a0d237e76483cd1da1235e1e783db2315234e1e4844c919b16ec9b197c490fb16ec43e48c98e261132462c72d28ba21ea459c6ed0d8d01fe389807e90fb08dc14346878c760bda342c6870d0a13da414c26f2a091eee9698f748f631bac363472186de1c0c390471b8e3602023d6c7030ac225423d2c5bb25f51e7e10a97ca8e4316e44144511860a4d32283d60b2ef913fe10b93de8927146c390886c88ff0d9c1c8c27903b50af69fe80c3057a06ea1c7c35906161f521c6c1352c490e2e10d9378805320143e384032ffe507a00fd7771065005e45980290716005c1c8801f325611c4095801f12e2489400f992b12e20e341c884930a2200a415394fb155e11fc1c68391003e12340f996c50dca4d24c9586f1071e080422188df0dd612f4096862312e2124c27f88f112d227744a78981042e066414682df126a1ec227fc47f071a0e4400f848d03e65b14372934932561bc41c782010886237c26686eb097a04b43118493094a1c1446988e7119a235c1b8868d051a59043d788c9107d11fe1c68391003e12340f996c50dca4d2409686eb325625c424980290716005c47589e912c60c1c23784710bfa042c96b847f13da04ac4a594fb12f60a34b2087ad0f4a58641a486c904f24b5223fc3910716007c4b8846f0a2213fc3518620803f141c462801f30ca27944628507003e6194c9289ed129624bc3cf890f1212132c2888029071e0e447ca86fd08fe514c25e897b05521a0c9e289630c661eea23fc8c50a0e007cc32992513da1bf47ca879f121e252c1ae8391071611bc2fe892f1212132c4eb81910d124e34443887d0f8e11fc3b6401f918a141c00f88f51295007e48489050c4e23143cf850707160e4423788f50bfa243c4d380912f6e156c4f8801f041e0d5c18598a12e8d2416462850711ea27a2462c9090f3e144427f838b0722125c462891508de11c4085894f0c423aac4ee899d0322007c3869908918b242424a879f0a0e23149068904918b23144d2801f06ae64944ab48c5928a0e441c5846f0bfa11c40858947032258449b58833324a27d49f288c4928f084437f8762928b5bbc937861b0bfa141c1c5839108e2042c4a2894692bf5ae43de4947842224244f0894726da4e4405b859d1f15251608585fd071e0e44a2994c7097a576c0c48683278a58443ac87610f72221c3568957130a53444b649098f3e141c1c5838f0722242423784710bfa042c4a288f5139208444db861b13a61bfc1ae8763138a514c4ba95db29764f14146895e936f) (q (ReplayFast.packedGroup 6 0x3abc88d90c9006601e4ad2489b8f9e216c3e88741057208a4be289ed28fd077e09c82b9045608a4458899b0b76077c44d8189067e25bc0c7819911fe264c4f4827d26d216749f88996913704e40ef899b0dfa0ae42dd88b101a20b3c1b9822b044e226c4ad951713920c544c7899f11b2132c31381352679226e49e813903be266c15c88b101a20b3c1298251045608a444d88ff06ba233c4b789350682264c37184c90ece27c446c93a9132d233e167889d05720dcc11587ab051a43244cf8d8d0f820c6c0f7813311b1226e37e82cf113a0ae4114892513d225bc13e83530b3a43243df885b2aa9077e458892f042623fc46c8925062a0c6c4b7895b127a1eac4cf413985720dcc1158227119e274409c88b1133624f44c780d10b761bf49628f9f09961e744ad86330276077c167933d125e086c47f8927132d0b3e34186890d165b9a0efc6fd057216ec115822903be062419f896f0d16063ca6488ff05fe27a4a0d88d88273274446782b90456089c1148701123e04e44558943129a0864c0d84cb0b761f443e4936f059e06246b4833f05e6275c49d42cf857222ac06883730456089c96989e503dd04e64e8891f0e02233c1158227258a3e7c2fe879d059e273c09c82fd1f460dec6d687d10f924cc46d5820f043208540fc81fb114e22bcc8b88a482731c0415c8373115a226c4b2895d01a20864c0d85bb0fa21f243e581ef26de219c09c938310f64334444892512b143363dc85bb0d160cbcaa8825f0d5616942f049cf844e08ac7cf879d059e4b142fe89d1123e1c0411481df03120dfc19f87c90f96219c6d5895912ca1a2c4e74dab845608a419f92c50e020ae41b9822705fa3e8c87e907b219a5dfc14082d908d61db43418689098225da4e8c8cf05720dcc11582270452268c4aa89f3118627447cf80d10432132c3ce896b05fa04ecbe587cd0fa21ebc0f796f303120cfc4c148cf8456089c1149517244a0b3c9228189067e233c4aa896b130625861a58fa2919f08ac11482272a2e4894167924503120cfc0ef82b90e02247c1bf87c926de35a47cf8dab115a25644b29383064e066487e89610612116cb1b88ce9b5708ac962870105720dcc01382270452005417e90fd20f64334bbf828105b211ac3b6963724de04aa6b4d36f045608a40c4833f05720dcc4558939129a24ec9c185bb0d160c9c3b6887b05a643f2167c22b044e4d3448f8d8d1ad236ac16782ad12714d3626484c7045625544b589eb13be4b1417e8927126a592c6d55245a44a08ac113951705720dcc114924512aa27cc461896b0b761c2c10c82fd2f961f443e4921326621db41a586830682260a922d2250456089ca8b82b906e6247c922820f28561f443e487cb26de219c96992c51f3e17f431c979b266222b44b080d129d204b40f7533185720dcc115822704520bf487e907b219a0b5c13f81eea5a70ae41b9822b115624e44a680d10b7607bc14382d705a243f2922d225123e1c0411582272a2e0ae492292c5115624e44a688f9303616ec49287c92426554449d491f86b2247a922d2250456089ca8b82b906e6491447c88a711f64814068821905fa1f440f790fd05ae41ea922c5fd0e02249449392450f96219c969526f8d061a2493752d38e021ab4bcd868324df1a2cb1f8976a48b5034c0d88bca44b08ac4d188b1133624f49628f9f0c72489447f8925124e25bc4cb83530d1627c2912c22b044e545c4ad893d004e00540d7835d244a050c46c812b05fe5dfa912c35d04564b14247846b055f5dfc88c82af2039484e3e4936f0fa20dcc068821910f6483616d81eea40b1c04c0d942b114d22264b59205111223ea902c9592f3624d44b049e98dfa0ae405b8b8286630cbc4f48330a2871114c1d50c9857208ac1138229051a4324835911b065e3abc12f82392bf200ccc36876ea00300ccad14fa385fa52627cfc51304561404b6a491f923e24941ac835b11f12726115822713913e5610f980e9f171f44402949497bb179ca5b8bdc9d5708ac113822906820cfc37596a693eb167413e49f1857208a49d0944d13db1674c0249e984be17824f2c12d05e1278611582272a2e144c280850f0a124ee43ce962093bb186c33e49d78c4655424e9c5d300e627162ad82589373089c4ee49b786520b5c16c933c92e708644844937932e236424c898e926722c4457834d114d17362e693f92b6d24c62328472925708ac114964891eb086438588f492530864be549278a2614047d1491f927a25541a7893a923b509c37193e2918f1a2c20194348da708a413e83490a1e008c209891d117e26f44cd891101a6086406180e3288a1ce436987010ffe27cc21588c70806276248ec22904fa0d242878023082623dc4638919116e230c45388b10b7250fa48cc919120e245c47f891b8b52238610c88e09233030c10689190b72034ca4b8d1b134524664e08c29131523de1a4891b06c6247447b80c3041a24644e089b931c2262a48ec8b7118622eca1d88a69237246c45b88bb114e22c4457892f27e6505248dc8f70186083448c898b12e61c2cbad49198b72034ca4b80e31326527439c48f7920e242c47f85b901a6100c10c95df2829231e3888693110212f423386c28fab0d3cc0d438d8d1651ca15cc38d057212e448e87d511ee0d9c48c891f069608ac454d1fd056e) (ReplayFast.packedGroup 6 0x13244cb863313252266288822b22310b5e15c85bb26de21ec9c180d111360dcc193872705ae22644ad489b845208ac09c93bb113602dc15c88af01a214444be954912dd226e115822902724eec4578511057209f42ce897d0b76607c4b7432991b20ca44cb48998572034409c83730456089ca5096e312a5144628886078502518c09c45118c0e04e415c889906962524455894d043a0b842dd889b2f960bec4f0893906061444465894f1266250424a984912852266303822b045204e49dd82b9115e25f449d82190b76226cbe5830b05fa249a303c139133622c414086071132518c4cb48998ab60ae42dd80d1045608a409c93bb12de0dcc26387090436174c42f885526de4e0c43d832506464bec0f782530c460b6cb724607845604e449e88b10502518c4cb82e10c0e049444c9913131e186c24b899e926702444dc4899845608a409c93bb12de0a0415c940f0e56264a303c99711b224dc252899f0c72600a170c21b05c10ca6272813885c30ae42dd80d10452546c9fb88370b3a4b844c6827c85030a0445382e1057224442dd88ff043225e2170c22b045204e49dd828111fa23e41a588fe85030b84115822902724eec45788bf1162505c3e482b90e1624cc2dd8607031e226414088ab0662233c1948fef04a20ab4bbf48cf804e0054272812a8663044427288a486531ee415c83730456089c1148fe31a823fbc7e7901f1d060ca428f805706621db2303c2e1050204e41158027002a181c45584e5114a04ac0888fef055a094cbbf460785c208ac1148139277624ca170c2b90c0e233c10680d102720a04115822927760dcc11382e12a2e275c4be89cb031e132c4f287270f92273a4f2c22b044e545c4e5813509ca23b24e7d81b06f21c1c17d879d13dd0b8630388cf045608a409c93bb139e0b844eb897d12ca27bc3468707060a18a4c0d97a1051a25324ebc20d13a30ae42dd897991365052170c9cf0c0e233c14082e10e1625e2170c2b9041a04e4388822b04524eec4be896513de27640c78707060a18a4349981b0d8e1f343e885fd10de1d0432f855b2692088c396807305c1273e4e78279119e5e624e7c1390d96186c09c46338e224d72303c8cf041a0ae4068813905021c4411582292776247c4cd860704f21b2c36494a10bfa1a0c3498993099218cc4ad89cf0c36267a4e7c99309920ae42dd83730e0659a436ac4e511b118ce11582272a2e18cc4e482f32a4a263c43a899f05f6236424f8fa48c0f083415c822904fa1674c7780c30daa1c0c303899f1392256a4bcc2b9045263bcbb289f492b31674c7748cf845608a409c93bb12b2233c4b74959869a25e2140c95911fe0a04115822902724eec4b7897986a224f24aed3b911b12566140822b045204e49dd895911fa0d2c47c4959845608a409c93bb05020d34467c35712750b66a069371050d0a0646788bd119e265c486822b045204e49dd897905b20ae411380c32eca3d3414089e31136505a319c13905720dcc115822703de04b431948cf919e08ac11481392776519448fc96f031e23fa467d46511fe266c38493fd11611b7e2dd97ec8c67528417c4607857203441b9822b044e3d347af82d712a5168e15b955885b30b642d18997121a0ae445e89e327064dc4a0b45a385b20ae411485a3116223fc4cd80d1041a1c249c1879726de1d0442a80e313da55522d1c2b9045208742d188a7122203442dd93830f2e4dbc3a0885501c627b4be245a3869a519216cc22b045204e49dd82b912f222bc4be93830f2e077e41c93e4832f1f441bc4139832e04e44f988c313460ae42dd870b05f6086430341978272077c0cb820f0432085445388a5124a0c5418d88af115a22ac3d588c0832f077c380813905f608ac1148381032e1a0c36c868b068225f444d88ae832f077c380813905f60e043e482b906e6144c2808197062a0c6c48f862105b21b7c31988ab0b46230236fc2b9044e08a42dd89ef129a180c86e8281212118ce3e4870105720dcc44d89ef129a168e31486031ba61db216cc7c90e020ae416c89650b76226a0cbc1df0e0204e417d83810f920ae40cb82d90b4616ec17d860791360e022d1c8ed0b46259216cc2b90456089c45f88ad0b76545c75589c9117222bcb6988c0832f077c380813905f60e040cb87d104a6094416c8607114a22643e487b90fa21d840ef813904a6094448f88ab219222bc49294df114d181e1c0889b05c30ae406883810fa20dcc476813303de235426384cb137a278c4e59527228601e44d642d985720dcc36f85bb117e23b4068813303dd065e3e487b90f9a1ebc0ef813904a6094417d82b9045608a40f28189067e0b6436d85bb12fa22fc45088ed069e064c0cb85a312ca0b84864828120023a8a2d1c22b044e545c4e489cb13de253424f978e85b308ac1148189067e07a40f387cb10ce1f249b781df0e0204e4129825105720dcc14382850eda150c16c88cf0c66189c48f8927064e3abca7285a30c0d249e4ac89c912fd181e3808033045a08c41ac85250c0e1aaa467c8b91136272a16cc7c926de079c15c8285013e0a1c115822903120cfc3dc82272a2e0b6444c88af115a0d3c0c983272192400475742d98456089ca8b87c926de079c15c828706e61c040f4876d0a8608a40c4833f0f72226c4b2897d114223b431482d9069e))))) (q (q (q (ReplayFast.packedGroup 6 0x24d425c88bb0d12230a287c649116204e41158227114a0c74a8b88b90c4e127c3ae872b0da6229a280c1390a261404287862106ce04e428085130a1e188405f8349120624bc2df890d117a5194458490d82720d244c5890d28ca23fa4c5c2b901a204e41a4898b018655244cb498bb19e0ae2497c4452935240e09c82750a02144c28786210a1215f42fe8349045600741138015131624bc46784e52e9e024c1cf950305f60c74a8b83c5130e588c1bc87d1120626a445f93811221240e09c8349116a4e0448149a9802a007404996fb30ba23040618912930f267c4c385611335262e09c834928ca267c4c3899b116215842509832925f0ae445e89e713c626a44cb85610b7625ca48ec21f2836049490848f78e12174a287c50f0c36247409c450f8a1e278c45e861b057216ec09c834911ed24761a494651162266c10d82b90b7664644d1491981a24b72287c0bf30521c4c09c827727c65d9428749078b525fa2287c71302721404011850f002a4f8c1cf861b06d224d420a888083bf1c4c21f81bd83ea139a05fc139069202fc0de8907123251940ef491984361c243ff883109b5077e48380bf1316500c0de82b90e12077c42f9555083a5132286c7090a19241e45881bd027222de1a49464866316ec10d9918837b0ae405f85bb02720d2419881bd116e23de4cb86ad13d522de0de8331017e04e41a48919037a02fc19888b7057203442dd8139069227044d1870b303e5524c0d841d1f1522de28780bf0046104c09c82b9066216ec1a488b710ae24744c948b7857216ec09c83490d591f5615c85bb02720d244aa893d0d5b16a4c0f41bd837a04e43568367120d1ab615c833101a202fc0de85bb02720d2435688ff0e16607caa4981b0fa2201420e9402866306f405f8139114e0cc4369c36711850cc645886fd057216ec45583310f9e216c2d497c4866304e41a4822b044e0deca8482fb05fa22949dc88ac837b0ae405f85bb0faa1b4c45b88bd115e06f446186fd0661235624f8627061a59aa198c18f057203542668139069208ac113892f11620dfc3e887c911aa4dbcaa8812d050e188c16d82f9115906f60c78139069224bc45888ab0e160dfc19887d10ec206f2369c2b901a202fc09c83490da6030caa448978ad2363c04046d3827209d413b81af0da6265a36ac1110da91f5605f8935035e23dc09c46af926a12e44ef46ad86ce04e205fc0bf0b7f278c09c834928ca266a05fc7d5137a4fb44a689f3117e244410682b90b7e1334450813906920dcc1b4899b126a1c0490289d928921f443e487cb0d1202e405f87610f8e20149b788670eda1ab43579451112e508460993eb0a86176494a53ed937a1f54488813906c625f44a6899b031e139445f8911041a0ae42df8139069223b4184890f2c521f443a0880511aa1cb46098135026601e42b653df87963e6a9dfc0c330fd1f56287802302720d9c2098361117e26f44be89f313361f543e887c7123a231c4ec53bd8b7624229cdcb8302fd4e46231812108e101a60368068a703030c9af46ab8dfa180c18586ab28da56da4b9c30b12e54dc652881d4a6db565c20a85950d914d8e10f93ab03a54d8615492c4a6bb20f43e9982ea6a35eb49a5534d81b200aa998c1eb02d54bfe1829746a5f7068c7ca52df88b65b44a7452dd84364e0231ec48b299a18f415345d58a520b04acf85d4998b01046628d269c07380c1d4445981e2116296dc5090a9a152c969c071005549be18a965c851316fc14440298b7200a2922c6fd0b52536a91cd34903e653a2912c21300f24fb4b07512786ce076a2b6d6630d3515ae2b684e90ad533b60188ceca1bb153cc1250cd86165e74aa94017802e5de2073c01701cd432600b98d2a00b005cc5a4fef802e62127f1c01731511a5e00b8696834f005c0d34a51802e29427d2c017306d3e8e00b98509837005c60d4fa1802e4bfa7cfc0172f4d2afe00b8abe9d57005cb8b4dd3802e585a6d6c0172c61047600b811c9b57005ca754d8d802e52b26b4c01726a11a0600b86809a83005c8024187802e061a698c01726c1345600b92dc9707005c96d4b51802e4b7a015c0170055145600b851493eb1584a9e45cb8b961b6c32e46a98b7216a437e86890052221c35446d78f9a1f243d787b90dad27c6ad9894e93db005c9898597316927a628985010a1e1424b1048fd827212e41b388fc93cb00f42d1488992b604e41a48369063e22224aec22b044e25744ad49e186c204aa4ebd30906d107fe0fe81fe93a31bf45c149cf84320e023eac7010fa9271e1ad979a937316ec7d049b3842e636a4c6c06f224d25e634986c292930874c5d4137826e60f23aec7070eb90a7e289829e8aa71c34bbe44898aa612224a1c51f2bfd250610e98c2927702a4c48440b8b82102a49cc3e31a2924de28f8d3091971c0491c489b860259b244cc2112d611d7618789b2838708540e1429f8c7e0a7a395c7010eb9181e10596b686e30dc4a76451186962d42194c0d92ec50b86181950a85030c34b3741398a2204e4458860728ca22f209cc1390502181c28882d7a8ca278a140c2190a22274209cc99b0272086c109832882730ae444d82810272144c280850f0a120b5c30389970e560b844c98693034620acb1f941b138e267a16bc2b901a204e405b827901c61ce444c82d7098e) (q (ReplayFast.packedGroup 6 0x8ac114813b134625ac4c182190e1656dc49286af0fa21f2448b84c90322484c0f7876d02661a0c4798347063660e4421413b857202fc09c8349027625bc167d5b705231f3c42d823b8dfa16a4aaa413b82c6007449a8925047604ec1488993032223fa148c29104be242a148c2b90b7604e41a488568477256c12f88fa82770ae449289350dfa16ec0f480bf003a0344280813906920dcc09d82cf132623fc264820d29821d9c4c788d90c720c6c16b413b857216ec09c83492b6e04ec36e9212827704e41a495b70f9a1ebc15c85bb2c5208ec3e487d129ee1bf4068813b03da132416f890b113e5124c0f93ff2a4e1694148413b84321bf415c85bb01a20dcc0f7876d026604ec34489c311ca242c31c831b28aa54ac4ea41e982c602fc004801d02720d2415c837313de259c2dd81e905b625fc49a89db0992267c25c870b2b6e27dc3e492132cc90b6e0f481630012259c4f780bf003a0a3415c85bb02720d244cf870b2b6e58a43e486d703da0b6caa889f706ce244c12fc70b02720d2415c825d818651220f4c2b9001227bc2dd801d02720d244cf81e912fe063c48983670d5a27da0f4c935124a276c0c889128327027c0f282b904560a340c9825f05be44347ae862d0a5200e49a04163817e002415c801d01a204e41a483730456089ca8b8275139207a44f788a3139a267c2dd84cb04321c2cadb94f72c521f343e887c904ba097c3a887a705ba07bc0c48327031e064c19589130eda188c2a1862b2a4a0be447781f303aa042c16581630a5200cca7042dd844e08aca8b89c9139a04b409a82f1062a23ba0f4c2cd0572272449389ef124a12e448994f513ed02fe004822b044e0bec05f879d277223bc184899e817f02fc17f830912b502fe05f82fb00120074280813906920ae413b82dd0b7e16ec27883670bc2256c4d1828d0dfa0b3c33e855b2a7621549b787b910f60cbc16981e92aa1178615c85bb05f6007409c8349044e086438594150fa21f3c3a0885b13a61cb22dfc99b05fa2592278c139063e0da400482dd05f614049da952c85bb259c17e899e817f02fc17e82fb00120ae400e80d10a020dcc4cf899b11b225bc2dd8935124a12e44c988ff1346132410681910dfa0b3ca60898f0c720b5eb1b952b089e30c44cb42938c7219ea05fc009124e0b0449284b91111002600482fb06160c04186895c80130ae400e80d10a0202fc09c82dd04a2094c13b82750b7e0b5c2dd8703001213c414992ab0ba659442f042938e060ae42dd822b044e08a42af85610aba0a4c32690f51f7a4ab48a790bf0523015c14844f1914a3cb2004c2b90b76034409c8349113a58a44d3897309e213b400485610cc1178638182b90b76034430285e10cbe157c2ae8293114b192415c80d1134e3c5c4c3844525ba265a149c293112f015c330429385720dcc11582270452419c83c90c5050e35dc2c295f90f2a1dbcb4b86e0852300bc04c85850526358c147829126810a4e3c0877d0e460a4c27b4661abf200cc3b787770ee24bac39a871d1ac60b3444b45e18456089c114864d21f64ad479691590bc2430a302c7030572034411582290ac21e4487d92b51e5a45642f0865e85af0ae40688139069222844cd870730361f3443786050cc2197c16b89ad07ba269a16bc2d71396127c24b88ed13c61cae222986085af266c09c834922860b5a330c22b044e18a431389652a2e272a302c22b044e08a487a8f23255a453c85f86610bc314942c280570bc116fe09c82dd04ea09dc129822b056e16fc3a78f670ca63d8a2dfd1570ca6453216ec2dd027208ac13b82750a1f0adc885874f1eb90b7628082dd017e04e41158227221a420c13b827523763dec98b876f0f0a4bacabb841d051a465c34d918f085e468a16ec22b0452431c15b90d4803b08ac113850f003a230416e88ad2a2e0bcc9dc88b90c46229424f830d0b7e229a16ec2dd117622fc00e88c10e060ae42dd813906920c043149515115e04e41a484b91162230c301868912a10b7600e88c10a1e24d416e88ae8b7f04e41b388b10e56230a16ec5010456089c16e88a50b7e0c3445695171172127cc1642dd8a0208ac1138151277222b4180828d221a41a44ce860504aa01ec756401d8a1e14044e488ad05ba24d445785bf126622d446d867d04aa210c0c1801d0a126194260845b08d20f14226894a8b7f0a3411588a505fe441a16ec50f117616fc26489c9115a140409c834905720dcc115822911b619f44958255115e0a349a581990f7a1f043d79467114a0bfc09982dd1d5a431c882827f02be07ba2dfc8bb139222b428785010b7e095445e88a711b6240a453c8a70a02009c00a88a5025604444dd9010920704e41a4822b044e08a40a8884303060d1c08588af051a4d4475690690a5201ea45ec9c9115a0bf445845bf8a1e140433e450f917e04e41a482fb04a622c4adb82770f9a1f443e487cb0f5e1d84433850f1182272418d88ad114a16fc457893506c222ec45386d38322537a2dfc8a502661f243dc87cd0f5e140409c8349051a4d2cb7986d7117622e40c788a70a276104371963e8a1f22c438582fb057216ec28081390692143c18a88ad0c52144c45c85bf11860d8c4579515117625e437292de8b7f04e43d58603115e24d41b088bb138e229a289c2b906e6132cb79876d115e) (ReplayFast.packedGroup 6 0x4c543ea51cd834e130a8cbc5950ded45ae9ee89b2a2b30ad488548f98cd619c437b414f8042053a479c8f3039a071c6d348a191f2310a35fc8a118e91ae635c86bf0ded453661b830118f141e61838adca0d341e40b09068a21b3b148ae83d922cd437686e910d2402195c8f9510d8caa196c8fb4b8d971a0c0c5555105a20a471c1e891bca20b0f2c1eb91d49d530f6c75450f5ad26596c77a83cd1e0136367d18678920b24146c691bc9f5b3eb47b74fb99f725bac7c650dda2de45ac3299166a1ab156469850c7870a0e1c8e650c382c2056482a50799d06057476f506982b2406a801cec52f7e459a7f6c237017a23e417685890a293f1638786c49f1707ec0fa81d69bfb1bac37186789b4f053c1034d8f8a82421a6c6d1d507b63b626c0d16f0592400a6bbc53510a10a861508514937b26f48f64d419f46233a626c6bb0bd105ce0bd8173040d30c62aa8244982729441034c0b81fa00aa5eec51f0a4a3f12544d5c9054a05144ec49ff9a621b0a4fbcb83265927ce52881d684d30a6c134802a93df0c0461f49ed860a253a4f5c7ef129d279e05a802a93c7099c2cd49df8d2e12f23a3d57b2d521d1a4edcc7f060631324ecc68705ee15242be49d58dde130a4e9d52f052927365a8848c939761f425449c99156253a4e1d0051171270605880ad11f90ce619a833904f926f6164901893770b248fb49ad91f20a9a4d4c49d198d268e34b84c2933f4adc4169374915722ac250849b183d267637b86c306ea0da24cbc99713370afc1568ff6932f401c15a9102932706a44c7c1a50055262e33d8635054d261e24a8bfc93073b7c1e791d092cb01240b781751216259406481c511b125fe058841492fb492cb5d49778946141a4b9c3770282081a4b7d35d2ccd25b606b844a92d7116ca974967a9b650749ec49658012242c024811d01912576111895b82860602033c06b00ce081a4aac51b25cd2546a90814508c9253629393d6927b07141034935841e0c24a3a49338636060a495c4130822165426044cf840e294448b4069899e01a2493c4cf24dd249626790dc923f133c4f645f5899e17d248bc4cf2cb9162626785889227133cc8b4911899e589a486c4cf3045242e26796f88be3133c2f845e9899e17a2481c4cf258123fe267986291fb133c99048fb899e5912336c4cf0cd923e6267949091e7133ca8048ef899e541a083c4cf020d23b62678d8c91cb133ca4948d9899e4d0a2aac4cf0aa91a062678680919f133c6a048c3899e4c4a460c4cf264522fe2679306917b133c98248bb899e4bd237bc4cf0ded081e267820691733e8c33d48b5899e0714b2e4865899e01a41e141b18a362194307411981da06c408c48b18a3a0e52457c5ef1b0122b62528c868ac70f4428d85629157303c24b8c0a914f1dc438e935a914b0644c84478388fa1e0a451c47d074d2286638849915a9227e0199532913b17746ad48979b4e15a2444c3d71b09215e1ec8d848ff300cc02b80808dab0f4436a47d59416281c24b8a0e8f87003ca6147bf93fe0bf450147bd808a0244af247b98f0a55da08bd585022d1d9e96b846e8dbb152c1e346d588fa18c4ad3956a8d5f0bfc61f46ad808a04aa346c96d06d11a0e657854315d919361908bdc8c7b147c44b463188fa4cfa315c529056e5f7a302c0332aad17861908dfc8b7f008423242dd85ba2d6a2a1c49909463292289c3cd17cd143e02b8cec8a03087424b8627219913c609a84fe89731cd4676423980b208e2215c61b27690cb60c8840308461fe43ff882708561b6425d42ddae822d1216dd5a115120d3c54542d785925cd215cc30b0c06097e2d488ca83871c0406181c2847311f40ad80f10956207438c88092b5d07a606b80d91b55064e31e8147091904ee2dd97bc8013002409d88aa82c71dbcbda413b801204ec09c895506ce24f447c825f129904ee00488ab0012253435180090fa902fe1158227062a4ee200ecf7b056e3d72004c01d0276064c488816312ca07a405f80090a0204e4115899b04ee09d411c82b9051a143c88642b992fa24d425c89d9277e27ca11cc22b004e00541288253063623b40958e9720c201e4afb856a8327058c09d8965114207a405f801d0a0204e41a482b9133609d41b0836704320de44be89f32a9a1f343e4828d0d16272c3d787b92f420cb49a5832f0db618c44ec96290472064a0f6c2c91fd904ee0b18139045609dc13a813b03da1c2438586fd132e256c4d1828d06ce23fc46786d51ffe1d3c79841ed827604e415c82770b7607a40b180bf003a14041a4822b05ae256c14681ed06ce268c34585a910ae5324885899309e2263a0f6c31f02720da4387891f11fe25e410689930d1a0ae4068813906920dcc19787bd0f821efc3e187af0f2a21ec16d81ed0dba0b7a16dd20d108d0b5e09d8139057209dc0f48163017e14041a495b70f921f3c3dc885b05ae0b6c16e823b12d50b7609c813b003a02fc1a495b70f9e216c14682dc8327064c278c2530a250b7609c8349057208acaaa874f28910b6e09c834906ce1c3c47d934b12f2242a16bc25f003904ee09c82b904ee16ec0f480bf00120074280834902760d8c47e870f124e25bc38595b705ae25e44bb42d78f920ae41b984c90322484c3b686830d8504ee15c85bb03d2058c05f801d01a2140409c834906e6))) (q (ReplayFast.packedGroup 6 0x499e2dd85b9162143b694190ed24ce0a6489f56e785ca0cd410356e5858a0ac4895565d8b5a5972b6fd6df1f1d5b8e5a08b4eadbf06dc81656d98d761ad499156d78e2a1622b6acad9092e2b82262c1a70989073e37986e90ced07260e781c9040d4d76378935ca7ab13e49ea566d85525b64488553d820254f28dcd1b9056e44228d5c6b50aaa061a8c5c71331b919e637986e90cf13cee15f8f3aa04b59b4802500da31646aa7a3d00d056a442279dcf3b1e8e107420f9024ada729344fe849914915b466158abd0932308244bc51f112d5b162c49196ad77164420756b7981e141c5fc5451820a0404a2882a4ad6b0be4ae496b1a56e11bab54c59108295a9eb1d8368ad43061c33e51978c3662aa2c8c591232d5a5e30d98bcad27366cc5555e7abce25eab47c30f2dad59be07e97b2acdb165c2c988f8acd70ddc31d85889be713e46f956218ce258828c5d66b22fa0f2c8c5566b87a20f5c8b8564f8082593a83bcf490e9e41daa39c6d928e536363878d8c911f10bc4478d18acd31c3c363566587d649329efd3df09a54c8e1bb9322acc7479c7d581b72089597e5f3917d0ca64602b2ec5af298d596e7db81b720a1595e38198eeac9f00e401e8f36ac971bac3718676ac9336e4c538294ac8b410c7d481b723c9590637886ed0bf6374a4b1c58512c5315e1ad8c56a98f1c3ca63563f9ba61102b18c6eb0dda1562b15d205183549ce2859874a237446c16182b11ff9446e88d82b5203d266693989992461589e5f39230a197432c15a8feaac4319ac2c4900484d308a4134514587a64512278c49909e1584610a9610823300dc08c49f58e0627d2a61c5f7298558761f698a2ac330fc46bb4147828e5cca244c06d0911585e04780892c2700240154555846e155249bc2c9126d237646e9792ac2316ecc75560bb20a53320f1c03d03c557de37d98ecabd7087cc104abf84562afa808c2c3058a40428c8d19123410a860d282a0abbf087c9d989f6ab7b56a49ba559f9fa20ad48365547815602bc47e504ba096551a5b4cb692b3e0d641ad8b2aab6b0bd4b648d14a497492c11382f088431084bd884daab5f2b540888b44ab4f5c8c5a74289a6de1ffc144949504b610042cd55a5836e2c8aad1cb91175e0d5458655a19b0a45d2acfcc0106ba2d2a5b4cb6919260d5c6174c1bad92306a2ead29b25464a9c2ee85d4ab2f10749384beb96ea2fac5ff880117f556161b192b708e155ee1848aeaa29b453417e970e93632feca4a8b7491d30f4c8b848dd93625d2447484a111b941e66c291788a2745ec8c4851323612dbe5b79078aab32f9c8bc4acb84ca0d1a357c6af2ab22aec17e8acaaab30c0c1848be2aaaf559c17e83091589554e20c9194854304e41508344aaa351b4103553d820a081aa8ace3b2a2a379a727ce4f083e34a2a99c021035257aaa90c41d23292cf659e952118020d4462e5521ac3a0d5c5f84b3d9696587459e546f841e1c04a37551587b233aa602cc050381542eb15901b056a445a081c20702065b7aa83cbd517122f4c5bf87ab1731540e37d86030cbd540656e849d19092d86548849d16c153b6ba9894e8543099c1508342928f251c5f554eba4ce488420d8faa8a231444c7c54dba9b63b82a70cb51091d507e1a68c669e135a84a0f8ad49cdb3c2473684191ced3c2620f841b1e1109ae057826a820f11c40839602a9bf2c945fc835b1829536e8fc948d23a5007e37f801f09b5134e26986f6a9933e8cc0154c79f464efc35a86f6a9870cdc15254c181621042a5dc337122152de1078380a95b1bb4364549d80226352a4cc70706f53b8e77183d11db1525e76d91e507a6473a2aac0bd0aa91da6b1a812929250e1e1c3876893ab07f44ea549383f202d468a5491868a06944d68340a8eb0ddc68a802b040e041417c546d834e25fa6d3c8d91b4d51ae1fe9718a8bb00641e354538c821562a0bc147282d51461ba8206a89f186cc1a544b876e00aaa22cb83005622ec0c0508780b2015c8434963870a258aa1fc537073d3da68b68f69083e4572323c5490c8d2a5e16d8a969c8f01c45284c4998922bac562830515a931267238303061e3122a1acadd2f823242a0fc4a115c1412e15f82c12095492e90282f4a41b492c906541da40a0be2a0cc59b0a2905f60fb820302f9505e22f848ca81f2a9cbb58bd28ccb1c0c33252c18a5e1adc4864699868e1a6496053ff8a5e17a431053f98152110a9facb4f16460c0459953f38de21b9c33d53ed8d321a7486453ebb1f64ca29efc6f3040612429eec3d922e94d76375935ca77f3e8c33b53938de6080cbe38e3aa6bb166c902530d8d3e4c329a8c6370489053e00c814ea69731ec5fc860318f14d0eb5a9318a68301a41e2532d92562202991d2050ded3e1e7c397eb07b65f0a8acd159201d4c86790923307b64aa27c3cf871f220f54734419383ba064a357cc010d5e2b7298ac58b0d321452269c4d30c82145248ac1e7122927be4f78c90a62718a41808efaa60f290c4fe8303147d4c169828f8707a23e42982c3d727bd41e661f907919214bd663a807915b94b9e10b8a02a5831a7428a5295a1863a540ae8f20a4df327cb2b524ba726397c0ae8e70a427417c81883db1d2948369c98e64a0833dcc3298f769e8f5cf48204f3b9e6e3d1c20c8f3aa40b190c31f85148fab) (q (ReplayFast.packedGroup 6 0x548c0d29738adcb0944bf2414d8bc2526c0a65227a52e489c1ed8f16ace736141629226a5fb3614910414d85f609e412885e104a65f94943847908de09dc3d882470b5a16bc138859d029a0c740ee812527765d0c4a7974509422cf4bed414daa4a2b940a694b52b6253aa0a6cae52e320eec0a6512b937a5764ba145e18b5a16bc12882770272178430c86bb04a644ac272831d06ee5b648708dd307f6111a895d12b21c9486e6e98446a2574bf422645e184ee44ac46985e0a2571394388948908de1ec418e86c703e61a5412396728bc3094c23785ad0b5e1a8c1288277027209c413c8247089a11241fd92fd085e005c2fc85d70bc2349e6c296e5301d22ce37388b28bc3349cbf58be70eea425c91b88530a82184489590f9243617848e555bdab7a4adab72cd852dc961262838c2b2f962dfab9dd73b0fad3df66c28f7cb07b2d3459e850727ee16ec5ba8b9106a22c323d8c6e50f6160eeb1197e8afcf5f9cad854538776514ac1cc555002d608e6f38e3b07b20f5c683574596ee3044522982317f147868f08f84ae875d14ba157e584a60ffa14cd7e51b0a0a62c1bcd851bcd60ce22489e7876610dc21789e6b05f035c05a58258a821012c11c2192f952f8655a8b7718222fe4b088be0b04304e42d798199a621b1ac07d10f056e472abffd4cf18864f362fb950497c730045f18b7f1576584461550d5827216bc86a51bf9b0a46fa19ec207067a5cca68acd1505f1435636386ed21a9069e34993cd261212f468a81a7065238e2bb8c341067e1b8cbb857eb8a5614a428f923cafcb2f9c8df4d2799fe349c11a851f246d5b8e1a0833f0dc607c49a4481990325a8aaa7cd852389507ea0f8c7aa63f4c7cb1d4c6badc6553c1ac834b18d55f7e0a1848f2f831b94be04ab195622b041a78ab2adc75b8c60057cb8b765fa2be1c1a3097d4bf61ff92fd07f55f0637586f109a54bf61d88448a43b310c153813d02fd483e0ed939d2bb122a6bdb88a8a3830dccc5b4e75949e2cb46198bf3041a39d280bc0c301c1346e2dc8d1a9e6b3cd420d9016a2474bf434d50e18c321ad4492801685334384891920f0532487236ad1c3210a46f48e3910f0daa4702bdfd4f516555ef633596c488eb11d40ee911eae8b0b14ba257b7858a0ac48aa514faf6e0b14158914eaf6f47dc15b9116addf1bac37886f309a525fe2c6897ea8a3514415355518b1a10ccaa849bdadde26f22cac5951f5d2ade4a78ab7061e2feabc8c2bf20395e0e5ba8bad061a2a7a9d2c12526c74e949b15763af0632620d8c5dd0361594e15f81169d9333e41ed8e209433086c50c4c51881248124f7c9ef129e30041828be28cbb1c14b2987050cb923964728ec921e92196034820710ca035c01549ef93de0bf41858c50aacf2e0c038545da40a50c29d2c0c7018a2e0c9d24da9af6e36a28a6d14d129e2f841828bf8a1eb2394bb14fb981fa24427c3c6390cfd39d606197908f7f1efc9834d11a1ea3e1c20f991c87830efc1e085031a21239e7dc88e71cea0f5c73448e787b20f747c848df8816517246bc8e711ae237a76aced507b24602aabd2d51c8f07649688e46a30f23a4766cecd230e45e206dc01b01b654f261bd5672aae2b5417f8c36af6f0ac46c45723887e5c8c06c83c4af6701e410d93791365363e29f8d8ead3f5a7c8d9577398f62bb41818c4aad3b1c04c56557b883e3bc24d5d69d135655ec4a753f981464fe2b7dc2c52301461e1e79186908b5dcc4228a18a9bf5beca6f4b35966a2ccc5458307169d5a76b4e8c7891cf45f44738ec6a9270804a4957a7815a081a57ed7a72f662bf456e57b3861a0c2464857b1a2f65eb67ba841f23654b2e96591c4af4f253c600830f15752bf61858afcaaa746ccaa9917aaa0304840e2806900552b661068a0a8d7f1afca8084a3092a2b62bd0caf715fe125c582579d8c66580a879cdd92d95439630c861f0a293aa68798ea921c94b4e06380c5183548ce48580c89d033b541648e80a35f0b041568ec2a32343fc15b91809d93099c28a48e99d9223a476349839306470a803cd8524652d565b08b549f3f02d47cf92d28b5716ac1184c61a32245d254bd37505e10b6e16d8a9715c60d345694b4196823182765cecb02b6401a8d1cd8522b9440e8d19102992f325c8d74ee787ba3b9a7d0c04d1f415e4e924847d25055e3e2a58442923f08a448f578d83ee080c0c253af83ea4ebabbfc3b700e15df60938f9eaef31bdc47d85c4aeef481417b5765883249c2bb1d4830a29334e0f89482998f481417945978a3a148c8db45938b26165c461461399a6127c663460d8c2613ac306575388021092820d0411ef55d261629162ae8f46ec16482b7201e310c88551a3856e468aba0c5bb2b853b261ec83cb1d915cf62dd93f6ae6b04141a251afa2ce0b148d75733aa7a0aa2b95c2a703ba640aa1ad52f03ba629a784cf0928695c8e6e9843aadbf5b7c8e2571faf960e04b9b8cd0adc72fc41a78c2e98c35b8c630835519315beeb7d8c7b06ba2d12b8bd7172055481e90395d321295c5e15a9124ae1f452415a9050ad4f54bcb535141856a4502b7dc35906ae2d6a986d30d04da629aa37c35b28dd553e62e835319253026aa79819182923366068bf916ee30444668c08adf311f42b656f3a22a0ad480c56ef858a5e32b75d61521a9) (ReplayFast.packedGroup 6 0x60ecbf7586d933e11cac31c43f087a170c1e241df888a077ac06cc33180e603460e4b619cbe0b2473c4b5596c22d545a98499151961768f291e90ca647b2c0cd433317a296c111953502fe04f44984a5b94b6113250cca1911165cdc3848c94aa7b088ca9e4a198842222c50c57fda69a374c21f547583ba11ca038d483260207c40fd81a905ce01c4a3a57e5a59200aab6bd2b708e5586eb6b85b097df1c44c0c4b6b97de586c5fe4b5d87c65332470ca23169e2dac4708b5cafb700241f197e5089149365b5926730762d3a8e1c529113d43e6bfe8f2294c70c7498c8ae494b70f8c926492786ee1ec400482f914b607e40f982012fb607644934a5b916643e250ed1c3093e2874531834d14b5470e5008a03069a27e287cc7b10ab243e2882c33506d1240688289012385615e5fc8c11164a51045bb555d839a071c46c42618f0a4bac13090df2aba4192c28c2e7066e1bdac1ed34d0881608e9a68448b01f0dd415157eba24a0ac48e157db801243cc0629500aedb40bc15a9128aed75dac596460b8c1608ba4d3c0d1134d394e28f8e52a1c31aec870576b960e2c8c5429611163d571eae38774aed30f3475952cd88de4b34232571d949a27f42788a48ae0b27ec50689f92882280ab79c71129121a4c0fb88faad8b3aaca3a550183965402ad3d11f13e1503ea0796c52b4e2aaab62d40f2ed65db2b5ac94f149a12944fe55678d6a1aec48652cdaed211e27fbd5670055292e5f692cc947f5bcc16182b11fed1c8651f8a471482293c3908a4aacaf1b649f856518b762dfaaf0c7030ba1569e24b84a5154952764a78b7f165630acb2b8a4c9197180c46551e1a3c2472a135c22103b24e74135548f8a3e523cafc49518a0a4dd44a8541fae7a300a889c50722254f4606280c700554e6e06280c7043e04749cd4475a4e637cc23a52cd97f25a946075227967a141cc1e821116452fb65f68bf9069a2c92911d423237f4c64ace5113956613c45fe449380b2124a50cc945143143e600b8d310bf50ece1d9949ca1b7366ca0e831c83a707ec0fa81d2a1af0ffc21b83fa8cc3147c3304eeb83d20ecc217974d1b5538e60568e389a4f4adc62bd5db08dd23be2b085cf2ca219921aac14d0186234a0d5cb290186292204dc2510356094c1aa8a8f04ee09e404d952927c6088496892d503b6048447786e526360c7412396b4951f5c7454783d707ba3baa547d22307b23c4a469c4a709362a3a0a6c4a70936281a04dc251029a094c1aa982304ee04e46f99273013611d6b1094e6813709dc138814d04a206ac12983552e421444b71846f03ba0b9c04d87130ced026e13b8271029a09440d5825306aa5c8428896e308de0774ad49375299a0c7c13c88e707920c542238845085e030c06097f72fd608c43b7878501360b144a784a71509026e87c809b24f90d5623a81ab029a094446983ff2962537a16ec2dd283e0d5462b48d388ea06ac0a688d30e2654a469397bd20670dd42884d278356234c23a814d04ee09c438986770c7625d4b2581cf2a52524428848d391a60534b494355863e0d5416e47218c521c825a3cc7719660d6c5ab4b218b7216ec5a3926706b62f024eac3a10859234e23a81ab029a0944138827704f2167417d927311a6091cba28445129e11e467f97eb17ce08c43b792eb13aa1444ad496e32b62310cbfb9237212e0b343298d631ded234e0a6927308ea094413b8279048e234a569d7052b4d27569f18221024a4b5490786e527a1234e46982c51b0a48f2469ccff058a0b0c6c28e5d1a4e3bdc819909d0ede310c2a0805725d6578223ac2530356234c38984750cd660dcb6248d384a6053493994e708eb094413b82471b0a275484280571dad06ae23a825304a2234c13b97db03560c6c18b814d02725c74c11859d05f637ccb109227058a2f8c251888b1565234e12881ab04a611d41ff8317029a09c413b827911a6537c6048fbb2ffe076a469c47504ee46fa23ac8d308e9251ec7f834b06b22b4a23ac44d306e06ac23a86712f7911d6129825107f606ac18b814d04ee09c413c964b08ea49cc2248479076604e4621949d0682144223ac3fb0c9249cc224842f08ea11e462192cc88eb11d462191128a23251c5908b430a213a8e86d8ea3291a435ab39d1e91db652348e74b6196c2128c24a8a8ea59b33fc96649479686251c5905557a5ae0774238549d8252048452889e6a59b2f9c8e585a3221d444e966980f0836478415b911293ab5fac6c291c7210a3b5c2a086608357053493994e704a627540d5825104ee09e4a4e81db024a4a1c4f5955730a25f6aaabd673237d52760a6927329ce27540d5827704f21674aab831d24e6539c23c846f250e03fc57294eb025652d4a4e5557862a0bec23c928718865d0c4a797450942555ac28c2c5244d5f969a68442af7f0eeca6649d58356113245ec5bb108106aeb728449029a094c128827704f249cc1fd8437085e0ecc1d7813929ce11bc23c80ff08ca267c4ea97f72f7e4bec0bb8dab024e06ac45e57bf915227c2aabcc2f149a30acbdf8b7e99ab5d5c37f870919a94d3606b934ca5fb555c09481da8bc31624b9286f6829b094c13b81390b5a16bca6485e1029a4bf2764cd85243d053613b8139029a1aec2f0825104a6347c8708ec91bcd4eee092912696770d2c59d41a5a776)))) (q (q (ReplayFast.packedGroup 6 0x5764b9447218e221674004894f2912526c5f786c703e607dc22285730dd61bb4349869521ba41045b58fb905ea5dac061872096d711cc95b82f52ed62b4e0db900a95470024557920529122fbc0f98a9384860bda52ec57304860962512c94f11de1c0c4de98ef142f5e0c1878a98937b2c8c1878a8493771c0c12c8fad046e030c6df8b0691df300c1878abc8b9b2fdc4dd43b5876a122a038c1d300e209dc13c809b0a6a232ca9485cc91974d140ed45cd83a601c413b82790012026c0ed822104ee09e4026812525a20764a5893e3063a0944123819f07c61b94b6243dfaf52285c52e834d144901c604d80710a6a0e7c009934503a609c413b859d07be1c4c2e698bd2f0a16c46f992732cd62dac1538511223e6194389839f001e21441298be130820f14a4b8447088607d49a445cd813614d400485ad17d50f7e04d80710a6a0e7c0098851268a074c13882770012094c66998bd2f0a16c46f9927307be088c0bf93890282268c90e981915450f7e123831d013614d413b81d300e24d141cf801319a616c42bf9273317a094c007885104e209e41c9859d05f626f4a8b94cd05520e8418f83df1a5e2b4c2e695a7129d173625397050b9a2c0c5498adf11962af22e6c56111de406436d85cc95a7569cc2b43dfa9be0f7c3f6cad3129d0f7e4228db7108a158447785cf0db62164c1d87ed15e2129c1ef49bda4e637cc2d897850b3a0bec1e28e751f5226f488f84470552110c0fd94829f535d144a796e12e2539d628895a91261334e38886c72912139466986eb03e629aec03831c9447288c5408a3b288229aa697cf7f21b234bc80d4db79b6e01e42538f1c9b6f2c0c549835b15bd23be47785610e0640642e796231b6d23be25388ee99a7002438886c717de526c34993c708e6111cbdf93748f070834061932e80e31e0c18a807095474c049df478384e201c455181d30446054493983c904ee0944123921d2dc61444454912b23f901c6551809b0a6a16c4bc298bd0792074c138827700e2192438981df16d61444128824704a61e0c7d483e329b51e0e38986770c7219246f987c3078e536a038c09b0a6a2a8c2d881d304e209dc18e824700e24c645ae951709c6334c95b407184e20c7413c800901362a8cc5e827703a6091c1cc949304a201c427086e505f25794c364071801262f417d839929260b3429a85b10b3a0f8c22280710a221e0c23992b7223e47c44a78605301a39d424f8ab313fa505e6148a848f0711a4af291f111521e0a8fbd4f516e9394e729904282371b6408d512ba11a470c770501ba03621748fb5019953e2a2ca7a8ae29ca74a040788e529f5340648f28edb02b6505a729cfa91ca64a223c1d11923de47f43c191d2a1ab63bc54f4aa383a61c4413b809b0d8e526c37583ef07c6091c86a49a18b7216ec55141d384f2074c13b89a103b544565319286949714d49a2912683a726840e9844d04ee09e417d89bd1496479c5b490451f56222cad24a4b8136074c22689a104ee26f413880090a6a16742d6885117d60bec129894f30ba292ca91938913d64a1a525ca4b167a12849134beb84a653224d0c09b03a60ca629a934483a709dc13c89a103b6026c29a83290b62162c13882771342541493983992256074cc5e80090b3a049409095d9284e5ff4ba182fb062e2f8c4458bea9343026c29a83290b62074c895864904e209dc4d08473222a0c5c0ee5115a602144488a49a1813609dc13883292256074c1cc92730a6a16c4b0580fd13425792b05d3010a22479a88ad019222a27948f655a7a03a0b248fe41d3a256192404d8329317a09c413b82790a6a58641f783e318b21124bc2844303f6520c1cc97db2b4e074caa855a78242554628894daa82f26f4c3e512b84ee09e489581db065209c438a809b0a6a5e142d88b6b0a22094c93998bd277e58642248a5b040a50cc2c4831d23e20b9cbfa95a6a2570ca41299273013614d42d897850e2a62f4138827705f601342348b6b282e0494090831d2fb64c6489589f1250d505e93985350b62162c6f99785317a1674a0b93be96d7162c1ba930116d652429dfc51122564efaa0bc04d001211241f18a5b2fb607a415094170a225fbc8f853bfb0ba253a5b5c37705ce1622194c009013614d42d6825306521c3c9df492796462dd45218493b19e300a194c2770f6209442d6827104f2002404d85350b3a0bec19481db09260c549c4939f28ea447c4a7949d0bf2125c3029879299518165fe8b7b18422daca208b288bf3489c8f8449384ee09e419481db11661ec4129824704a216b4351809b0a6a167417d831d2bd2582c24989bd13e26124b228b22892711cc1e4800908920f8c21485590a2a17e42eb911f13e2124a194c27704a6091c12883c901360134302815102ee05c408f8329252642c48f3928f1e22146c162889e865322cc3d8800908920f8cbed832921aa1ba4aa84605813614d4234804d04ee22cc129824704a216b435182710b3a0bec18e83772c16249c07e95e529522444aec86f90bae1814b3c940f0faa555442f886110721f4c4e793e52f9118161e4860508920f8c2148492a4a714fc02c8660892747c495392531e3a4a8c16284928c0b4a3478791e525020b14302587d9db647b48e19088b0eb2dd459198ef148526ee4dd901aafdf57a4b3c940f0b76) (q (ReplayFast.packedGroup 6 0x4f8c96280fd25aa0bdc12481290b1d2d7609181ab17de09e4939859d16ba088496a920f17d5285e50b894e97df0aec16091fc87230e440d54beb929e2abcb4688ef05e21c0c11b8dbf142d2f86c248b75283e3002491c923202236025b3c5bb137d2d764a78afd2d1a23bc10d93ef137e195436c85bb003e2e12091c07102452d060048279024a087c9b193b31f820234267c087005511fe37296ee824706aca3181ab02460a7e0489466824706ac091894f2e6e0a7c13c859d17c2042c02684690f624b4496a848f13e211fc557911317c511fe4f88e3b00120bdcab98237099e08245a091a8824706ac14f8271295209e42ce92c508fe0cf464b94cf02460fc41f78b5d06ee22cc12c940f2cf21f547dc82370df236fa14fc1ab28c606ac13c829f024a09c413c8b67053e06aca5483c90f624b5469382f5155e5684224930f13e2556214fd1270355048e091821f2bb2533c14f819f03b12d064a7973715fa5a344778b411b7e25bc5ba4be188fe06aa5b5c21b14852d9e0d5827129525ac4962433d867a0b04c8a4b43b19e2a525a0cabd2e7a2a622f0c3e90885124e8cd82db2f111086ad4897f2a450cf6ba4991485b7195c32d929683a7481428a8dd30ae6090c1d88558835706ac16d81d309264b1419e8b412fea09c4ade8472867b06ac16d81d3258a1084112849306ee57943de804d168613f42bc85af04b20ffc1fd871505d60bb422485e1086e0cf25a1c49305b6074c0d592c50f7a297421095e5009a0ddc5a192732c36576413886452b522fba5a1c5ad2dd9289610d96bc93774b3c8b444218926024495e81ab05b6074c96280fd04f209c442184210af214d4093858e8843124c04892bd03560b6c0e992c501fa297413c8271028206141048843275e00242ce85d50b5a4e7ca2e98690496049c6d5858f016a0e4c20098210df2108459e90dd17a629fc5b398ef19a1175693987152f0a2394aec41ab85b6074c249859d04f206ac512949d0baa141c7b996b314851756a4e894f13e25ad425297f52d322af42248249049626ea0d5c2db03a602440c1849305b6074c13c82710b3a52744a785d5035646a2590d315068906ae04888430012125c59083c92cbe4104234931903551756249809105b6074c13c82710b3a0024a4e894f16d617542bc85350b5e4374bc383fb0a223bac22445d5828202440e9818504125cdc2ce800904e209e45b584dd106e216c4218b43023e049c2c784690ba92d0e138859d0ab6092c2e7945d180616b4a418b4309b12dae04888430012195c32d8497023e049c5b58b218af2092c5904b6b8b1e4a5c7e38b5d03552c86b4c945d29061812512ca252d19288e061947e89270b6c0e9849304e2288ca3a92c494474b1451181dd2bca01342374a238122060c4218a2289270b6c2ce894f293a124caf48aaf11162acc5ba8c03094a5cf2249c59d05b652744a7827103a60f24004809103064ebc4218a23067e124c5f084970c0a2c842888b6b0af243725f0d22722cd2dae28897852b02458c52d91a289270b6c0e98091030609c44218a23067e049c08f93af0b3a52744a782790012124c32b865b092e18145908511240247b42bc824b07d256047cf4b418892412a590d3c108ba005a511cc43299e4e7c9394923857e0aec1609020892752744a790d30436248c18293f509262dd2491cb712e7a2f92390d58129d5163e00483fb30660ffa1efd3cb04890e6e0618b0c85b701c416d87210012163c13882790736023c12483df08f10e6e3908a2300e20b6c2c78279124609c40048259048211e4c5e986d26324fac1cc92b7073600aa511c7210af256042c7807105b6092c5118aa385e60bc454bc6e52f2d288eb4c986c8b1f0b6c5518721155e163ca3a89228b1f095403892731be60f242bc98e70b16163c12582a1223e4c04288900320f645bc8e18ec485430a9c15082a4924701c49628271129e5b8c5f048e187f60ffc22283c687bf0fc4c5e84e1292652921cdd2c92b524d2427081f5088a56c4ba642db85b601c455187210f7a1ab407d827104aa0cfc5b542db80e22a8c3908df30f862a5c491827104b20b6cc5e8895228652d4ad842db846e16741cd86f90dca0b6c27183ff03e60134af282f485b743cc1e482db2dc65794026954f07be21121cdd0f31be60f242ce8009269213840f884452e122c8486e894f1446238496280c32bca3fb41cd8f7c96430024422851121ea0e5c1efc3df0f75248e3e180711be6248a54bcaa321e601c439092730b3a15e4c7395810b16163c5a0824b152e1b9417b82f303f203e4baa4a97ad320b349a484e103e207cc1f78b2109862a5a5a0c07124e6310c55796e3167f14448b44b2187920fa4590968d144a0f7c16091e0964336145f543df8576289216dc44505b62d04470979914450b6e86e83df167e0b6c5908dbf2bc221843e997d12b4536de7cc8fbf291a39ca697d1b52352194c8d84cd394aa030c59a4bf784965a625f7d37508dd2fae8bc917120fa5be48bb4be18a2243725b5d2c50a2243744a74aa3abea0244111872124e601c40c193af2f1a210c45d82a727521b8c1a1851101224ebcbc68183117649cc153818500124b144a790dd0af2639cac0858f04f25df2390c4e50b5a16bc038827915461c440048721258a52245f786c703e6141434986952762) (ReplayFast.packedGroup 6 0x10524d6d80f13592d2649584be967f071c0954af586c2576a563d6231515292634c8368943b2b1c56b4a1990864ebc05a45138a26253a4efcf29056e3af24decf23056e3aea4ddcfbd056e3d8a4c7c277011d245648a93fc922f1b040384913a2d20ac488346d58aaa0912302c35917a917e65b58c008ba30cfc673898e8adf2a4493a8a948a27293424b8a4888eb124c19e894e887304840d54421937a253a1dad5471b550ece72991e4876316b46a043999f4619fc2b789c2865b4464156916883a72fbc4dd4123876258fa047c08f013601c4236853504a2094c13c800903b610e42d694c902460ff48708377034f638c18e4123811e01c404d84670012094c128846d04f2076c21c85ad21ca0ed430c853529920e4c12382fb04e216741e483e3034e0c7408281a509ca50cc2248dd314b610040e9832d0766048a196ca191679074e4a78605293a125c2fc41a7811e026c1f1807108ce0024129825108da09e40ed84390b5a43941da86190a6a53241cc85fd0726091c17d82710b3a0f2418a96d903a6069c2d98449291208240f89523065a10848f881231f023b848f7807d23a5048e091901e88431b545a695e10e0660ec42c886f0842485424f8a1d21aa245a196c94f08ea293c60c8b2d184e034c061832c88eb1c0cc1d9874887311d471d90330e66362c6758dcf15ea34fa210cb4906a2316a1d9c2b52231048e80a8e8324a63f3a081c51f1c7d023e04781030a6a0fc40488047049209e413880090766048cb4984670b5a186480d83f7955e46721d9c08f02060f9c12a853507e2011c124827904e20024c80904112e25a5c2e8938f0c2e119c150838da58639d20efc07d2349040e004810302465a4c2d690e5203215cc12c4103811e14d413c8271001215ecab4990120824e3cb2e846d317a37ccc5592730732076c08181df05424c0459f41df83b64e3cc80863b11fe55cc489814f167d040e047857b2ad20024c80965d317a14d482084671be6277c13c846d03b60e640c192733156096411b938f0c9209c42ce81032b3a0a8498095508207076c9c79901001218ec47f918b263255cc48986f9029e040c28897910719053e14d97e4820714448f8408f83be41ec00496930b5a023c2b990e4811f002483d81df2d26406412c808f012216b4299827904e2040c6688aaf0f75040e004907b03be5a4c80c8259011e024404485ad0a6609e4138859d07921084a3683b302061bc437a83f7081e5f9c71c846325be646c2358cc7224e2abc6d391a30a2608245be8b4c82070ecc004907b03be5a4c2d6901904b20224047946d04e2108404880730d761ad429982790b3a0f24b6c8aaf233a0fac9ef8439002e04142ac86f32346144c0a7846b224e2d340818449291208245bec6d5122e3614b6f4917a4ce5fa4545849f16911b56926970329d9040e2228433044a040a0a7c59d2fce4c24222814f041259e4a0787d50b760344bf492dd2f91144e6c297ea887317bc6d48c4c876741ec0ef969304e21084004901904b202442d6853307661bd41fb840f21c2646c6638aaf0a250fde21c843107ed0eceb49853300125b64557919d07d6144a0efc3b3011e0224124857b2ad20024c80965d271e41ec299827904e20f246f998ab24e656042e882a12602245c38993e31816077c28883c723464d240f881f5016a585c07486d508d62df248bd8ab260214ccac099010792245c23581db0a22468ca7580092cca11249a680e916fb5fdc5be815d2ca5245ec8094eb079259941f592d10a221b566c286d48ba3524c34343b38af64e3cc80825907f6567447f86f9231618ec9e583ff2ad20024b2e864920f609e4138844907664f149018eeb2bb50ece1ff844907f60ebc299958100120ecc0278471239a4dd448943b3a1ae0ffc1fd859d079200241d98225122e00b46c292371cba147c3b8871d0ad615a429e85d110be20e48e2884527ca2da25becf3520250e36b68838d2da636fc5be8b8516ea54345b9507b824641062bd867ca04309e4390501b99a2074cbf350198c321ad435d983897d70aecb7d438d949a2aec1098c2f18022fc4635838c93b72fac4ed48b583fa22d216dc2db2f0d4046a7f8922911f0fac4474fa98dc63ea21dac64107693e1e2e1945298171c4c7c349b78456302a1b7c36f136d2a262f78a888ed308043b44e03870a380a7f6c6bd25813f06251916a916b07c445a4fad81524db2355c3590d551936158864c9f531bb4a5d4f7d85f649ba4f9c08713e539d687691e69c3f0b048ae4d818ae61452668d4932eed30e698a950497d70c3c61c4b8d971a2eb25f1c0111c3d2d9e094812100552d76153973505492d061868ad692ff0484b0b4913a9260bd22c7c15d02c23a2a0a7c58f029e6352082c2a7054a04149cf468180e6175611b82588b1f25fcbd398d487230c54c0941d9abb2310c0a08912824701c409141ab846e02f4340412383562d0413c858f16ba06ac09193690442253c0ec897f0f7652c41f78d2e8247163c4a78b5d0722042c09192730356167400497570baa57645f5932917c6222cc888b7516ce290a5f5d5b32e3a2f844a0821b1801175613c8271129e37cc1e4859d1f7606842ea85350a5a0764104965f17c1163e091927307224b14aec8df3001206ac1389505262a14d437181a12906639c37582791886))) (q (ReplayFast.packedGroup 6 0x5e0c1858309155522ce1b381ff2942040c09c912725aa04a417a814f1a4d178696992d505ed108e31d92d325aa1a1a10bd765254907fea31898f089a09e489381ff0492263caa58103020a026c2d685af06ce04e4022962b233a2abc30d8d8c83ff09e41b38139020a16bc2d68103013609640ff823728c6263c226859d25a2406419e84230df2253c10b89eb17c25a3450b8dbf11dd108e1b388b3020a040c04d82590b3a4f0cc1085571a3e110446641ff8e1e46ac6c641038206263c525410386ce04e49aa853703fe178406393113242040c10f89f32635040e1b381ff26aa178429b8467262204140d7842307c6040c9aa85370bc2186c1b3931108460f8ca31846703fe6484a50848f1a7e27c2081d04325124a048f280f10586040a211c36703fe4d542f08f8b0a6e119c26894a10c32454c98881050272108c1fe844126e609bc12485591a625062211d3550bc2119c268836703fe6484a50848f0c3617f4a318e4708023eb437c84228e7759e43ea944d281d108e05b83930e7629fc4a084dd084620ca53fcce715fa481490a8a7f141629e425a8a66a42b339c07180d117522a9cb0f84b51785481639e92e110de1f3cb8f8c91242a321239dc3930faa503c06888dd0e76108e3fd84229c8f0d9c0ff8f8b22a6518c52d491384de52a22f0d12703ff11b49aa410586ce07fc08286ca887f178421f410583fe0d9c082827d224e11ac2688db903fe0414893846d11010416129810491bb038ca778ce6820b0d9c0ff94a104964b4c0828e470272237406280c70af6518c5578913240354dc5b5944a922746a448989f0820b092c0ff8367294217bc137825325a60412723c3670272237406280c7012231265c1931a91bb186c297857d0a9615342a498cb06ce518c46e92d527765f1c09c82532eee2abc8d448dda8c61134b2180c5018e14bc2be854b0a9a15241b3825304aa23749698e47024a252c624919c9c8f648490081d691bb152c2a4821f11ba4a1a0ffc367027216bc2d68e470d761ad4047861506d65c2c486854903fe07dcc6f46158c2a4322723ce47018e04a48935015955e36ca723ce4706ce16bc2b890149c8f09e41b3808f21da026c1b5854b0a9a518c22685ad0b5e04e496a977704aa391c10f83f6804b1b940124a4babda292a383c7070cbd48060fd819d25b516ae29285aa8ee71a543b94befa0b62fbc81651e19d560c728e6cdfd0d8545ae2dc916aa0d7424415b906aa38b3dd41608fc2a0af0ddc0e7831ca01327acb5b4d9da012415c829867d1b3943460ee952f29b122761c4889c837b43440de51c3888e138a8e0c4032805466e41b81eb280137be09a849d29c512d610a849f0c4e0c3c6f7419b81a216ec912416b861e1c0c313849f0b7603441098373026a132cbe894f70f9a1f443e48751102a07bc3b6816b2a32027c25a80f3065601d403b819aa2f31bf42d49846837b11141d7983f037a1102483c5b9120d45de1098079094e1c1c187984d2a4d45ae0698213061e5f448add7e90fa21d04402965901c5434622283af0dce1bc4868480f87d2203a89dd6c905e617bc28a4e338b225de2709c58504c53486bdd89b88c1f384c7198d208c1714a4305422f8a5208bc3ba88530c1e556c2ee913a95f32b2457c4163a5d6058a8a9c6e72959452697180e09f43060c1118fa09a8314b46a0836a9a9f152c1f498fc94cb116c91c93490dd65aaa2fac6f705ce17d2530c085108529660198d4e9003299452c8a61100228b285dd0bb2e2249528a1c3bb09213bfe1ec8efea25f12745b14eff87963bfa895d12b07a20f74781512daf722d62895d26307a63cb288fc1d121e5085e10b8abb042a300288cc80908a9444e02690ec98631bdc1748c30a20f16a495250f5acb647c2878c6db2b2543b6298839ea1b363341cf454f8a9e49a210bc217043a2aca86ac2e328a12d4e5ac8b53093e2a3285dc53f0a8a42ea83dc6c3276a5baa831c541047d3b06731874f1d813146628935ca08b30542d48c109f9f1a54362c7110d892fb649283c496772fb47e78357167539b615b907696fb39b45be44bda90e12f2332d3b70cc93f1634a8fc4a067144448246638ac2198a16bc2d722b60ad4831501f8a564dda80dc22700de00aa590c1391641405609c8d312cd1404e1de94cc9f9f5d445a241a5834a4e1c3104ec385620b147614c53951e55b44a549ed85fa0c2c629441793da2f921dfc417077d3d8e7b18ea4885710acc014f6387ba439a79acfbf255e107c91b4e83970636ac0c04d19ab563464320938a93af54bc4eb4e538cb65ba271fce531c7d182628d86089ca7394c74183d31ce938fe87c8e3f056e3aec1ea912c9dd700bc6ca4ee39806222c6154ebda1e247c48a492a5253619362c2864c9d075ab47964e75a4c60adc8984e5387a20f7475982b71e0538fe15b914a9c734ac415b9150930f261c5fc4dcfa25e0adc92f4da9a2920adc9534da78ac260c26c5c88b18f518263298608868f07e41b48347045209945c14d3fa3ce0b0c8224ceb9dc60f741e991d4969b416c15a9152928325045a64ce79282339c1098a6695b3082c56c4ce792822d3456e4cd1842647023a4c7e30e91316e82f841f1e8931367ef841f1e5d2fbe20c903c96fb3bd4774841d1cd12dae010845f29c1064ea668192969b086c97345bf8b7e) (q (ReplayFast.packedGroup 6 0xa1a0bec2790a5a092c08285ad0b3a04e49a290ed002605f4c748253124619342be96c7129e1524328871109ca625434a891105e62abc569976a8ca31134b318b25165a2c8c5958b07142a0864250973c8c9b04e42d6817d0e1e15c498a417d8a5a4d146bb919721ca1934129854b03ee05f4a4493928c9b465c93146118a7e0f442b445df8a2a34c42c486c88b57054c947893924b5160e292864c846b02b49a6841282a74a8c93c928f083248dc20e8fbf0a4a08d423692b104e63c940a98151223e47e49be82c50d4e1dd442997dd08d24a72139c9652429054e93c8419246e08d4947841d1f7e1494139815324b611a42c1929c82a757cc860846d25620f8c2ab8469253a17740a94273806611b4958804b0a4a0f241e9931124b613e427e8469253a08c42ee876f0eea1e144048853111a47e40e882731bb20324ac890f7012a0f14709847b26320c7cab582ab22a1054e019823114b21dbc00380511012054c1e24583a4f2106491b823508da4ac42ee8033083a3efc02c83d308fa4d8c3b793e70bbd08d693c9059083a3efc20c9237251e08d495885372a82119cae683c907c64a7479292fd24b508d682c823502b605747928251236108d682c9279083a3efc9b68419246e012c29282c9007a39247268583046a1ddc3ba874d10a60454308860d035e176c2ec86510192029c87b85ab0f4a4dea9b6d279083a3efc35385df84ea47e226ac0ef0bbe13529b1c71910120e9c2018452a6af640c98c82a6a5fb00c4078847d02b657543978da2a42b0fc45b694d69143350c4505143827248526f1c3891bc52db604e8b6c9a3f00d468f4b6b80262daa4b2c09d12c922d60fd88b484730f4c11c48c1813a23023c8c6f10f2136360238d8c82130bec08446418c82450a565c1a91595339e673894189ae250256cc21115b13ea63778fa8927b072c04e893c944b087451250dbac02436a1b7c13925f90c9e193836ea6a3374cb914a898a5e2a2299cc0492a01239609c88e4a65f0dd4a4848cba622232a98ad8210d954c0629996d8a247448cae952e7883a53f2639c31718d91d8e3b18c72a5bf1c4c33f918b26a14b760f393fca5b7466ca0452cf824a27da963c31b0cf936062bc8d80a5831c0c37e8cb4a537082c106820f14054066963851504860a9a569d16915a63dd209dc219027524d610a83572fe624d22bac61d0aea19f266bc0ed19ae0462808d01920853cb60ad8f2c9c53086ca2f88dc9bef0b2491e4dc98dc61a326cbd38f3202166a558d3571fc52946004804700ca43646c684370286088c9798a512465229e1ea889380b200cc52c82311126523445382130ede1c0c6ea98729497058452c408f84ee023c6bb49e9855a45524a3c947156126760fd81f503a91ceeb63978f0af91b160a482f0878764a40a1848f07861bc4c3d467988da5d72273d4a122a6233a04ec2751bee0dd41bb809d04a2095480886792b35027639d8275013a37dc37782790d8a139c1ba98370a22545239dc09d0dd24f8a04ecdf709ce379c05b827904ea20bc3ba8853013a11342fdc3c91b09027604e8e291b2e38946e486a70c55139e27382511c3617ec27386f5040a1ba40fb93490e76261452d473b84060ddc98d831c8bf7139c6fb86e90de6094c33b44e79bee55942738df704061bbc1ba86f50dd207dc1bb86f3016e11a471d848f269217ec04881252bda533c4ce92c5139117ee71d837715ca0fc439d8b6f1b65139e05e823704b214c410181f7030a4bb437484e71c7637dc37786f5040a07f43798469091e130457289e90ae60f9422093731a8617ec28a86ef0dea09e45254df788da379c94d8e3b07ae392c960846d1bce38ec94d83d9079611ac0fb86e92692080c379848f1a0658742268df6a5830f2494dc46d306d4a5eb4f91688ef71dec6b15275980e0d9c591526f929e2fa41828c06a4d31454933c24328b9498e2999566899f00249cd41d7843e0024046808726e1067610f800903ae076c9c480a5033a010c2675255843e049418d8181043e00241b093d32766031c5c14c7d98fa1aa46415253824a62bc09f821f00124e6c9e9433f83425ffc19f45478b26247c21a8546967f03ec59f524db202531a91cc0392bcd489e491894ea44b572449149e181fa2784a67521d8a0613e4b6c93d4a42b264c9cf47918dca0b9c4d646818ac20344c2786810f2137f68648dfca40b02dc12d827ca35711bc9a28472a33f5f04245519583ea08040c0501985864792796c5252be526364c694229c8f0afc0ac87889c0f14a40198e069b7f150431e4d8d80ca0f9c0494d3f84ee4b12693d3390ff1347e1ec9136914f147cafc83d5114d2f8628f83d500b229625b6c7c300be003c45a81cb11b129fe53f8f2d1dee0f5c7914a7f94fe0f641ed92aa94ff48f41ee9234942f1e2c3e2835e916711348cf445f882a4652015c109235207fc1b394631166031c0628a1714fe04e4a50953729c2117c01583b7089929fe084919c942f07fc1b394a1142d292e137859a942f22cc05b810903fe040c082946316da2b943ea9553233a112421c967900e627cc97297c893e763c449448b3821207fc08197b088730fec21783fe82130424557836703fe6022084c1ff02060d9c09c86cb0c3e5284ab985e1048634c436488b3018e031421c95b50056042423848cd942e) (ReplayFast.packedGroup 6 0x212a68ece3d079638021c1c3cd070520ee99a958c8fe309dc138898f04f239546c1883b0a6a0e7c01687f11ca920ee13b82710836347401c883a883734ac20d8e0c9b0709dc4c78d831c3a111c04d842f03a637a47008be7079638f26c1ce1d0a6a0e7c00898d5089a625cc5e47f19c1a360c3f88dcc907735ec6ed8dc70fe31fc441d512d8e260a4a4aec96512b943de1e6958ca1e31fac3bc9324a1c3563438c87d72a251fc63f898928557175c15550c1899a132c02c83cf074d42d629f84cd0996017411895fb0759415ec5c844c842f085c917498392ca031c4c15025897e10cc5a4502384ea62e280acf2917c2497a7f8c9292dba10b20cec12503393fbe10c98149dff408c1e8902e982700240458085182504f6267825102793b9e09295ea899f0494c5795eb027e133a38fc71f1dce0f5c77f4ee79dce0f4c1e88ef29dcf3b9c905413d8012087ca5893e3024a256c48e86e30dce060c0c08043027e04f47418fef284e580c1f891c321b24fe27f6c6fd28711e2615a87889f731a4435b949e9863090c1208d311861177ea5085590bbd3e9e12892ba91a7234c5a941ed955e07b482e8f2d856a45520f6c2b703d93b168978a949caf092472b4725ab3200cc3924e57aa4a024a727c1112039223620f90b4807700ec44645df8076177a0b9c03b02e5151e01d854694a300ec5284e4b80764932273c03b09cd392601d9262938300ec4e04e3b80765572719c03b233d389601d8e329a8300ec6a045f5807617d25f6c03b17d9388601d96e6986300ec6184e1b80764092707c03b30a10ed601d83b4876300ec1d84deb807648ca6f3c03b2671371601d90e09b7b00ecbef4db3807659726c4c03b2f7935be01d8fb890cb00ec4324d5f80765cca48fc03b123d164e01d85929aa700ecb544d47807659b20e4c03b0391164601d85909a8700ecb5d41078076041a35cc03b0d7134ee01d962089a700ec2694d2d80765112694c03b1fd9348e01d93409a3f00ec9ff48f3807623ca47cc03b11f1019e01d806680d300ec0344925807624922c4c03b0b11244601d8910921b00ec486490b8076242a2f8c03b0be117a601d85e8920700ec4814d1380764bca47ec03b11f923ee01d88fa8cdb00ec33648ed807623b246cc03b11b1233e01d88ce918700ec46148bf807622fa45dc03b11751bde01d86f6840f00ec1034d0f931e09f2685c3dd2d15341e8ae916710ae3b12681c2ad057e3ff47f883cd1fe533e615682bf1ff933d6160905c81b700ecb36802101b533c6109946899c708642dc80d322b624a22c7c58f2e35035e06b8b6699b75f3c2b090f099b3147cc124c458cfe15dc4e14c138076087c6094b37844635a2563d04b2af2265a548c63929d1296e009829b2b69292e21783c08aab14cc11385ef2f5e145435a86bb0aa92876b808b7493b7194caf149838012577a468d59d26324f2245ec6172191227e9108fa725211dee4c1877b07a60f2c76b477ba37a0f6476c4733800a392237ad5712afa127c6ab46f3809a5792377c6ef0de62f7c1ad8be88de70d741ab8c448ddf2ccc58f8359166d1ba61b18fce8a1f0dcc45e4377807654f46bf43758a821dea119c0850116264a101c153256907f6b49807083ef4fac80d41cf80660f74af341a7a956589205ed12d2a1e2344548403b9c3600ec37481f72692113204ec9db143a2bba01dc1fd013a0f2401d820303ee069c1f9817f017a43041298d3b05920ad46e287331b1102f60d381cf00760fcc67c81fd039e02f413c8e24817b069c71d81fd013a0f2405e820502c2056c6a941a7839e1ba41bb86f3034e0244128867f2029069e05e823704b207f404e8d6f079202f41bb82332bce19240d34233839e3882102c525113d07f60fe81cf040a094c05e8057079238842a08660840b07f40e7898f017a015c1e48e3b1c4a36cc2928a4a83fb073c67c8d23039e00ec1f98e211c760f2405e82511b66196c91c41cf840a09d40e7850f04661bcc01d83ef06ee600c18e41cf8076143c102823307de0ddc18e803b06ea07dc0fe81cf2c0e0da2287c03b07de0fc468f4205931e00ec1f183ef07e20f2471d803b06ea1bd410286e903ee143c04e827d052a4d2452d450f817a143c72b8d071e5a357a287cd6f017a150472e88970ede1ddc38c87350dde127c99f8cf10a1e351a377cd6f017a150444b86530a3e57cc66d8d0f0e66344c67142338076080c1f783f107920dd40fb815102fe02744c7823304fa0a5456386ee846707dc01d83f1040605fc2368232958f02f428f95f319b233d420e8d0a8ddf395c696841d1c1d08ce4c7803b07e25e340fb820302fe350c1f786ef03fa2b1c119868c958f1bbc37486c28c1f4a6cbc58ac68467080c98d9056807700ec13b803b04ea393c6f3403b8c1e00ec04d8dbc8077340c7258d031bd6379c11980bd007638ec99383d72965347e2ea80bc8c1f379c3078233846634a2307c375016e601414a860e9a07347c12a8d029a3f094c6f3852b017a010411887770e6a38ec68f8dbca1830ddc557857b186d08ce04e82329c9356b4ab7488d91f619fa3d2c70b296d13560c995bc887b3c9c95783dd25490c869a6843c847b056c01884d481430c840508e128173150411e400d817201d400646c9841e361a328d1d50ca6475a326d67d1de2107c73942878b76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd546f08de5049e37b41e8958d0fce20840f187e50fe6212c07f8d6b0a3e00f485a40ff83c6132c26380ff1a8a12ac0ae824d1b5d093e1c1841b078217b41278e270e53263c291c5230d8209ec09c8dac8a4763446f9825684f7392435a88c2849f0e0c1e085ed03c61ca4127827b027236b412b85030a9237cc61e86b50ded095e6d6852f06d61fc428a424f883639141d28df107960f0426584c70a4634341278d7513961f9c41088b11aca12ac0ae82568a47106c722852307811ca61e0841b07ea263c7228d0d0a4722c452b8d648783106c1aa83c0883709541d283550706106c6f08de509d333bc2358a571a89106e291841b06aa13a401a83950fae1c648608d0489df3574274c38308d638c207fc0ff0356511a20dc3a5083637941e98cee88370f3c1e58d008783078c13c8e36874b0e941d6c3830a6e4c440f143a587060d541d283f11b810e961c1835508da119c6aa8e2d14ae33f21aac1e30706113c1d283550a6e386423693111ab257341e4893d1a010d561d283551bc90e961aa81e30996131c1d2880b0fc6207c4e583c1083637746a28d6b14ae0eb467784ab2b1a010c03181511bda0fd4049441b874a202c3f181e3070614dc20d92ed262257341e488ea88370e0c29b83a50782202c3f181e31aa2295c67d93112afe0f24ac68e228783202c3f18355070611b44e58d6b075a56346678dec875b0f4c1e88cef049e37b21d2c355099a1324265987710d21154229800701d213bc2eb83ad0fd61f9c3f2872910421fcc1d283d10782078c02483d3070611b46c8884b14ca33ba1e0c1e31a8a35449768d60874b078c1c184cb098e12a41d28d451aa234e429b92ed1ac2573432d8cdd1a7a5ce469a82cd074f358c69943a5870611b46ee8d9125ae2d8caed4355899a132426583c107960e9422a8453000a0d521d2c4cd0996202c40687e30fb60e941d384e92bf90f0620d87d70e320f0220dc4c90996106cc3b886908aa114c00284eb072a0f241e781e31ab234046cf8049118229964b28b6d136d106e40587e3078343044e590f71a0235b41278e4086ab001c2758dff074d078e1aa8d5d1592106c60f8e1d03c60e0c6278c870b1a30f472683cd1c0210bc1e08a652b61313e20d8383190e00240c34c1f9c3a1134564c98f190d2586406886886ab0d5420dc41b03c50d561aa8c8689a729943728dd086ab0d541c1846b070638742c68c3d0a66078c1c984c90996131cc55809b232e1b0435a97e7131e243409c8431085e4c042698961193a32ec65f900d09ca2b224b0c3830d82132c263952f261207c4a448c1f189e31a44b08c8486ab38741c192d72bb60d545b14c8783c634ac20f8e5096c70e0c26684c90996131c235952f263232ec65b844519390d561c192d71c3a078c1e4846b2632292c68e41e39af237a40f18e3d07920e0c29b885106a929ee9a4822306390d5672683dd1a09078e1c18de91af20f240f190ed002a0d5433786690c2e164486443559af20f246f48d2b03c643b400a8011070614dc233825508da132c70e893904a615f4c658e330306105471e8ae51b065bcc1aa8ccd14f62d8c6438c291991078e70683831bd211b46958467099235746e681e31c6138367068d2a90770e0c29783c90afa19cc33786690b22270a0c3c52f0b1a20ecac0866f030e1ad447d4dd18dc65fc26e5c1a30d6535e66f48d791ba2372a706ce0d083a09dc7284e55b10237ea49ec93d14ae1f9cc418e2c9ba30e0c29b95cd08ce357471e8d05310238c26e5cd791bba372c70c4dc39b8633ea6e5cd511b9633ec12a8e231ba21dbc4a18db584a236d26e8c383101261dc6e04dcb9aa20e0c6e1d8811b83119c70b4d79870611b46f44d7188da375a667c9cb127a35ac1278cee94a311b41c148ebab1a24f468448b188d60e0a434c5e701ea35e241dc58d1c92639a408c3d711610f361e6883b2c111fc62c588c2870723ac6958e3d1b821fc41c18d5d1caa35c4412877931190e0e72a8dc110d2194c70088111a0a0e0c70e83e3262213e497684c9098e3634999958b258e294422d8cce9b8338741c192ed1c99295e26584c702b60f4c6e5893c902311cc3f8ce1d070609cc976804b0fe2395452b8d051b863964c4488110ef2381c9be8dc11ba2074488f890b819205c40bb890a9b870e0c70e827314ae341472a98891016207c71e8d718996131c8974a57870611a4718493d899a132cc3843839bd20e0c6e1893d0fe2395472884191c1a26140e88dcd058a2f9c1ec8e3c927b37a41c18e551aba295c71e4383870637a2476c06100be24f21c1cdc300121fc47288d050706357420c8e0d015226140e281cb024223b21c1c7f11ca2387472a803f08323834054888f1c020e0c726824f1ae2272cc4387ea9b8723ac695484b8152029c4254035806a00fc66e4a578996131cb23815b07b256fa475ce1d11d6107c6e18de908d2357472a8a571bd2383442e876f0e3238f449c8e01099a132c4348e4d2afe341402c83d3074d44be32983dd0951370e52b8e0d1bd224e47008e5508e638f4aca8dc29b8f14c42a6857c9b8721a47264d83844258ec3719348952f123454b848a94af107447549cb899a132c52b48698996131c1e8886884af095c6e148eb8fe23942434c65313965632425cd7b0fb3624c6ed45278a4e23ac43487d909de) (q (ReplayFast.packedGroup 6 0x132c0a992a8899742ec78e90b921421982263c4c71f6e132c73596f91cdd132ebeb84cb0f021fa439a8ced1e7218c479f44cba0c61a6c7cd44c79e5e39847ab8f5504723d4222ad3192e7e16cc37882f7046e11542638ecf2312469411c900a8993469c8c68ed30472403a263d1ad1ee610748c94455919a5a34068887b0f2e1d0407180e50186114c0ac816120a1114e54a8a8b06162a121dcc5ef06c60a94aed85370d7a1adc0a7822b0772374c12a80db08a60fbc30d890c88a71af427092bd04490ee62f78363054a1adc35e855b2bb6053c47f85f51a520fbc69b949b256e4c641a4860f250e09a6a07841b1a4259e20ecc26d12564d720a7c3670c3e186c2f7845525a2076c96b95db03b211ac23684d1263200ac0ed812929521dcc0a7801925a207648a994a128c608ac123825104a609a41338515082a0ee42298988829f08ac0a74269845647842ac82690a2912b60708477a5c6546a22ac9132bb64adc081847088a7049457241ff84f24eec0ff4437a74e64847c58c1288375f24b6a849911590016002850e87eb00146684327800a0c9a1f6c00526790f3600298e4878700144a943ad800a20fa1d3c0050ead07be00281ee874b00143934383800a1d12171c0050dc1095e0028846849b001442041e3800a1db20bfc6bd0d6e1bda08ec9b72b6903feb1a821f02fe07540fd8c1281cf0184a6b403f98123eeca6f40358a5e17a428a40059c7a00fc08e80e7000a00d41c184cb098e14ac07f8cfb1a12078c674815d049e1924aff989b0959078e07f803f023a094c684403f800a00d401f88110fbe1de428e8752823b039c0f1811d0152223c12a8005006a388c1eb824d02ba36d208ec25501ce01940f18043006a04747118e0907ae10641268e2702a2263c049411d84aa078c073803504f6054412683d71c221064c4540e781ce047407f8cf3006a0f5c12a8e04823b039c07f8cf3000a00d4126815d04a236c207fc005006a0f640ad824c806b001407381e3070600d46eb8df90a6e4c44ae683c919e6119c72a4035806a37740f180ff19de002413d8043000a042c12882551b5e37b44a1876f0fc2212c4fb933681ff00d46ee800503c60e0c018811d1bda152c12b86731b5e0afc13c8547001237c46bd97b50ede03fc3f0883b0fb1095e1c1824f1bb904761ee95f901ff00140ad84cb098e1ddc41184aa806b00140f183830a6e01b41d683c907ce370a002c0e703c60e0c00280351aa235146a4853700db0f8c9884035800a078c1c18035039601b405480a717c605d40bb8a51109633bc6d78ddb1af61fdc019878f0ef24e14116831f055a576c6c8406d83c6072ca234035800a00d40f1806d001203fc12b81c500d2047212bc00500da078ca2380ff83c60e0c05180a9014a344c23580ff0992132c26384bf16be29dc65d9349197a1c446418c29198103fe1c1846b0992132c263813d2f8632ea036c1e300da03145f1406d80da43cc0f1406d806a078c0e881391bcd00d60738d7107050016002844f09dd001607381e30992132c263806d1aa235546a4803504f6054412b8d6107ae03fc25580052232207212bcd5101ce35241f5854b2caa58746a6963708320dac6b2403580da355401a8cdd04ae0f646b080ff02c2094c69e425780da337401a8d5507ae03fc12b81611a7909ee1f580652bad095e1c184c9099621fc3eb92eb1012115443480e91a725ce416682e3074d093e29783a480db01b41ec95130fae20243f0838304ae14bc127815103c6012407384cd0992132c004827b1c2e37e422a845310d2152c00580e909e6175c6cc88b531ee101c28a95db0b32382213dc38304ae14bc127806d07b2054407384cb098e544c3eb87db10122084254864904f637ec1d2c54b08ed09ee26484cb08aa114c07485d703c60e0cb65810527c1095e127806d07b2054444481e300920e0c26684c9099638d4a8988b50fae1f84404845508a621a400580e909e63694c7b96cb080e576c98f98551c2101b644480e704ae01b47028e2307d60e92036c2571112039c13d8df907da01b213dc25711120fd403642579112039c6848cfb19e60fa4036c0e703c60e0c00483a51a1233ec679854b00da353cb178cf70832343413d927304ad01b600c806c849f22240f1804901ce09341e483d9049e388c6fc8cfb0a960194b0e809307860f060048daa849f093c1e083a51a110f0607381e307060e9467983c1003202a4053956d19ee338498c989325ae1fd44b08ce48783039c679854b00120e0c29781e3009201b46a7956d101e2d44af884370e7501b6004944700da006c02481c5039621921d2c1e306ab23044b2933711da535a127c1e30092039c6fd8cfd00ca23040048dab0125093626584c72b7e544a07fc4cb098e12ac26484cb103a208440487db08a613ac1ca40e787420d541d2824f01ce03fc38f88eb0e321f5c1268cfd10fe38d2126c8b101fe039c01a824f074a0e8438f88eb0e321f5c1ca851d1c82358452b8d0881ff093c1aa838301fe093471a846b1ac10936073824d07964382126c0ff06aa0e0c716846b1ab103fe073824f01fe0f3472040ff81ce0f341e5824f2a261f5c38c89cb049235ca073c3a51bca0e0c1aa8de109d20e946f2824f1bda0f44ac687e50fe6078c42583551bc2002499b80ff1a8a23b407340ff874a) (ReplayFast.packedGroup 6 0x24388898f0a8e11e21d1c21f024a54d2076c2a101da211450e8b6931b25c1a076c4d901da2cac1068a4c8543290c6018b7531b23002076c4d916fe3484615400b81da627c38983ef0a62094c1cf80150ae2270c285800b07de14c41cf80152435002e1f780ed0ae2002c22380ed313e1c4c1f78531073e094c9a28293002a270c28580132a3e11cc0f88fe308c9002e1f7853101da15c4c4f952900160e7c00a92ed0c36247c46193ed06d209f20f6c70f12f10636a328aa71a422bea08acaf7092a2bfa077cb01196201e454040ed87de14c41cf8011089a05f41f78531073e0054129801125da4d140c6844d166e03bc223968d01da402c42282a1022a294a0c6c3ef0a6238541cf80110c4211340bed8cb0afa5bcca448447082a07d439d40ef87de14c470a98cb00160e7c00892ed089a05f41a4949f01de51ec31040ef84a60fbc298800b25da632c1cf801102fa0d24a4f9345089a111c0768015166e1ba449194df0fda03bc5429177164503be29892ed07de4d141cf8011089a111c076817d04a621442be854d0016632c1a4949f0dd2537c4918015166e152c29d8e15005a004c06180ef054e5a64c2c90f482fb0fbc22685311c2a632c005839f00224bb40be86211a5251eca4f417d84a60fbc298857d0a9a4bb49a2839f0022113422380ed002a2cdc70a98cb002605f40c68cc703d906361539699031a0a948d4838591a63b145a941b78542402a0c6c0c3238905f612983ef0a6221442be854d25da4d141cf8011089a111c0768015166e183c2a585490a765b1c70a98cb001600b4009855b02b2030c07782a705520bdc37482010e7610549a386f9241a2a6455e81b5290903be6638aaf1e6639948da8f791e963db47ae80ef0f1201642928405070a396c8008133031a0fd20accb23160e2cb408bc2191a4104565278a43059e289a076c57d0a06372c359841503f61cea005c25307de05f400583ef0a624d1480580ed0a4641741cf86a5005a004c4288c5931961134324952b0c760a9c2d182c1045a3fcc7fc8e7f0eee1cd48a240ed87de14c41cf80150d4a003c2a5956d0afa145431c88c90b11002e3a2815907de14c41cf86a50a461674009800f10a24d149768c590cda62f42bf98cb0ce61924499844d2a561c4c31c863b09d20a9c00580ed13ca46d40ae8f2281db3ab40ae8eba801755143bb874d0ede1f843c48ab51572045c08a8ac1157a3acc7318eb5001603c407686fd074606dc4b3840685430b2415291b482b30fbc0be81590a620fbc138839f002a1a946d68523005a003c62c866d1be6632c2c58277089a19242d188cb2a561c4c31d84e9265e0a842889111222e183487e415987de14c4291839f002a00443a2866d236a09dc2268159057e232c59b8a8515662b0455e8c2913f91d161f7817c8d4b0fbc2918e150c6a49cc347844d2a56245cc4a460d807a0afc98591448bb738846af45d982a64aba2e3c2a3279a0a9a19bc6f7066e24422b2c2c3058a4172290c2c113d1117e2338a9688af115c25444598122210a11fd2a5254e148475e41b5957a16a456041199e7a409c20f904880b7016cb0c83f100e6402c08c9541236a0b2413a86cb252e301c61989f314a5046602d8f7481d714dcae6405ba016116423391b5059214a412482552c3246cc42e876f0eee1dd43b892eb0e9a214c38e811908be06d48d88dbb210234bc8d485412b122794306856501d6176c2ec86a50b8e0fb412b805b0f660b7c11f445f8e9a04548d48151236234bc6c686112311116680595cd0a6e46d4b0c91b32b9a13ec1f891a50bba03c442e87a10ede0544404954b08b21074259845e8973557c3bb80070971148e291861924e505f613b817c8e4f1aec37b46e1801213e428192668d8b62fc97b86108d4f3014a1546978cd2164401a4673854a3a02330c30d18fd17d694886a7252517c60ff94a08bd30904362420b971a3494ac3416784160c340b34489a7da4e3a03fc31b287a111c048807f240615ec82093cf08da12241fd4599892e546a2a3c39713fd14760f892108a1f4524a9841c9ab2201840e444f3a59e4cda277c46f0be24b32275c4eb07b20f5c79544eba4760f7477a44e98dd618e45f644d19ed60f5c7bb44cd80be110a220c4410402124207fc12501fd132e00880191382024a263c6f70d2e354a22ac049121643ca1dcc0332fa9072602f81c8854b0afc67a422b9ce23c1420e8f2083b3088c4b9417b929e2cac24b8b2881b71b0406d83632bb6561206dc5ef06c60aa400985370d7a05ec06d84e1088a0e7a06dc5ef06c60a9406d817f05da1af435b85f5077209640ec85372b9a4a1a0ecc5ef06c60a9406d817f08aa01cc0bd85370d7a1adc47f822b0bea4adc98c82a900360084009814f2b9a076222ac3e7321507661a4963f03ea3a0ca0796790faa106c307872d282250520bdc5ef06c60a9415480db02fe14dc0109671256e08ac0ec40db8a6e17bc1b182a9002608ac6e9839f0d7a036c15292b72632006cb9f86f1077204040a7845509c20ff4ae2817b0449115613a85370bde0d8c15480130456374cc8d80212c660e7c30d83c90d7a036c10482a5256e4c6400d973f07720b3408095db029e573422484d709ca1154af784c709961334268841d20b64a7c03e925c89a349b481e807d24851336ac18f268997))) (q (ReplayFast.packedGroup 6 0xfcc094812705f601140268049001e00540ac8a8f18a6156c12586392d3254b456680ef2a561abc0c380ed094606d49f7418785f60cf4160827731ad056630782fb186e18ec63994df01de54ac33e855b04963b2433696990d7e0c240c640ef8c3a1c849a9401582fa0fcc09382fb008a0054009800f088e11343898159049615c42bb89c30b8203bc61b863b11fe1e7433d869d2b9103be1f9844705f600540be800f008a11340ac85710e2615dc4e185c102520134077827104ee59ac29183b10b164cbc8968bed0a221dea077c00f008a0bec0ac824b0252049c026804901dd05f61f9812705f6011402680490022003c4d58409030e22041f9800f002201240268045024e04a4b468409089a26ac13b817d11ce5c8406182bb084105f6c65852d02fa639a0c3c44d088e04a40938045009a012400a8011085e1c7c12580ef030e09c413b858d321e6354ad4989731ce40ca204c9ab155e4d4ca7598d5296a314a1f9c04d0092263c9a9804505f6049c0078049009a263c1f98aaf14ba04a40088409088a220420894b511c2092c0774409809201340938129131e003c02282fb07e65a344668449155e5fd43b992b887e715ec1ff8159089210e44404159a5be0962077c55b002a003c44093532f62353c0ac8447089a0fcc218864d01de15c42bb87131386164434b84090c7213ba077c60f2d1a233403c80d108a6030c071874110be19644a780ef15c20aec6904659b03a2af41858ade82b3220420097b126a6156c307857b2d1a233455792b92d321dcc222930304fa0d243d986590fb6030c0ac830d08a51f6e06880e328921ce43ff89b1292a2d023d9c0d1129e1e8406180e30e721ffca4a8cb91a4231fa3d0ca9506122d3a3b9cafd13e2106cb3c830b06122d0a1f9c015002230dc4d58447089a15c431d85770e260fca3abc0150022003c5b3466d97f230446908b76898f18ec2bb88ce87e710c4263417784ce0d020b8c521220505be0b88177040d00060008033007239ca000c25504a2000433e846d008200e47c740e782de039a016c98f0899000633692bb04aa00047d3964f005a0f9ea1f867c80033e9c01e80392c9e4aec000864907920f9c1f98f390cfa3d1429f851f0ad2212438c83ab08fa119c79f466d807a5d62331c9750b82170c80244bd8c76306a230c6171ba6230a0fbd69903ee54da21dcae523510ed64c7844686a71c04c52979a865f1a2c1468353065d0c861ee8988852b180c33141b1831e53420d4ce1527c103ae1aa897f288d021e128808704aa06c4075867c810f06c404382550cfa119c0d483e70f4106a612a81b10cfa11b40d4901c83630954190846d21ba0a541f883e7079211a48e791ed23c647a419e853f03610a5614a8321011e0ed4a6b429586420d5404382550272011c190846900ca00644e6808f08da09f421d952f052a12f221dc27d2b961dcc3f143b5827202146d583b5118209f2190c08704aa011c19083e700ca1e3c2338d1901250c8612a804706420e7c29b878e8643407412a83c907e21d5a0d4d1cf23d247941e88756810f06a4043901d07e20f9c1f983c904a21d5a043c1a9072e0f9c1f88047027211b42348087064210ec9a6983d2c7e170409584611b724d64687443b8272011c0d483f107ce0e5c23684690642048407e8dd92c92343a190c43b064203f4b204087810e047c33683208353011c09c87db2afe214427d84fd0a6e1f943d9811f03d223f40bc867d21ba253c9b081a9035a264c20a84cc8f67214429b87b28fcb214427d87db23ce1f9413995d71c16552c266905708291f9642885370fb6023c3d9846910a213ec02380932a96133420a952f293d1f6e8f387db2b991dce8fe91d323e21dcc4ed91ee8fc747fc7c1841d23b91f6e8f385370f6614dc29889750dce1bc4023827304a211349d493e3012655cc7c08cd322d11f66042866c8f670954128878e8f4334646c64757a3ca1d5c8f491cf22c60afc01e96908f1f437433e92268f130c6c6c64773a3e20f448e944cd80ca13323b6c1e923291d5e8b1865b23d11d161ee89548e4f14a416086572ac6381a374d73b10fd163eb8d858f1d951a9635a87268ce70f2cb0293e92a2519b64e08daa811b021c04689928c1b28944a28b4a8b475fec8d445478dca1bac3789505122113a6236900a88bf117c76644ab8a4a45fa243d0792016056c6c28ec688bf0f24ab688e887d709dcbd841c7838e073410343b78af6462a10bd51f09d2151c4c78217076e0fac2358bee87d74c649a486e527160c7498c93490dca4e2c55783b709d2151c4c79552876f0fd426981bd1b36103a10bc4e309d2134c0de810b042e53046c98207090e117a10bc4e909c60fac2a3803d131e0edc0de880f2fc2135c23d83c9042e12ac0ad8d851de112ae2558c651049151e1f184e289d32a5ca9f8143299a134c0de898f08ce547c2d1445f89c62a5c1f1847087eb151c22f948903e64ec41fa898f0012187c698947901b6186c27284d3037a13a42d1caaf063a1626bd893732aa5117ea4481f32762151c1fa949b07c6117a2a3d48903e64ec400484e528c6134c0de898f17c61f0c20885470c3e11ac8728d31091e51e4378826d0b35151ea4481f327620024a4d8711037a263c4ff93b5072e1244407853889d34ca43229806880b2abc18e900a87eb) (q (ReplayFast.packedGroup 6 0x110a465cedb23d20f748f248c9ab16210c69143cf879e5da475f43cf879e0f6c89848c584aa060a21bc125086d148e4c7852290c70f4c4318630897314940ad84b92f6920664c797f884f7263c13d4759842a20646c344bb8322030caa18e2f0eb21b3c41384ba89df13bca3f48b581a20834a15835b11631f442e08741297d102610680c3081122b69b79205050922a62dc870929a913366bf94d71c761ab2049c093099a112a449c5252fc52226834900290fb0d14b188b208f6304e43728549006a1ec2434c52d156121760e387c28f1b152c1b5478982723712374c54906d5194633e894e8b0f30d480b456784a62fda279c6392d9907561ae81d48143083406180a089ab086435586d92fd10cfe08583493171076642193af03b10cbea159681284108fe43d878d0509075637f92dd29e106660ea80090332010c062825109e507560cc8009018a031c62441cb824a480a0ccc125224e04f448e832f027a066448e8c0119265e7c64581d503960bec092821f027a1eac95f8c91190a050ca9a982b0f1211e20eac13d024a07548938c9283ab04f410f812503aa068462e823f1922247460087ab065f0c5461f423f827a247460082fb024a087ca4092550c3630fc62e8c9303aa5afc0c48c8b065e4afc3e08c850f8e58d464595f1089e4f620e5c36118b9066609281da8297140c46f40eb93a636e2033c247018a074409c8de70332031403381d10272072c09280b705f613543248317089a263c2bd86e929462d9c075885d02960fec236846904de0cfcbff823f11525b4cb6894db18d6222ca26978089ab0664062806703a204e40e581250092528c5b380eb063a608c7554199818a074409c81cb024a0124a9493490dca1b8c137950503320c7468a8de709aa315a0ccc049018a074409c81cb26921b94033825110d2111c1f19537079211b4371826f2a0a518c13c82530df254a40e28125016e042c17d831d08d23454b628b67169224acaec80cb00a2175c0cc856723f2147c6c785870ca2194c4498ee48b0f431c751884d0b0e16148ef4567816e17644a3887d093e22242ae8566911320ec665487d929e5e544a78c6f1931159e4a385d90ace21f4794860b8ca60b14305487d907616a479345678a3e57e4019933b0ee2225c7f7871d093e194c2b38c7d1911066617d90bb03323b7c8f9863d211506664a3887d11125e046448373026a0662444cfef034e04d453e487da20e20ee62f883a90d354a406281d10272072c09280492946379c5b3831d269a3aaa42ec1d102720124c1146e98be2600a033c2532962074409c81c50396049417d885d059a0c5c12880c516ce379c03383fd28d6491c78790af2512402437483c308da487a42ec1d10396528c09c81c510ba23649e8485d824a0c7432482532962074409c80c51bce0ff4b39826f04f20cfcc048c0918d6251c251924687874a3416291e4833332345368c8118c6066410980d30785212e739957b1e4d211e8e390851b7e3b5a0dac1b505ed210680a92b0907f241415d88d69077300c1a78bf2904b240c5308244904349bcbb182fd0616315240fc50b0c8e1642407cc9f1efa46a2406c5db054d202e18d90408fef34a40d447e78a4260b20d8c35103611a7634e89e28da70d74369414b82965dfa01dc637007502fe05f87e6824713e409141778d3a05da0f6c61b03d91fd606d9600829f07fc0a743b980820ee23f9c02114b5009e0138b6a8dc30c5437047f1844e40623f6d7db08991faeb90954e812f025c66b44758cfa11d2284c50924391f9e18a92688fcb14848c847e3861224d23edc70f23991ece1e48c528ea744ac87c4721827230e21ccc5750731174609c85d08247141409143b18b5e0ec234dc2291c3519ee4d682ed066d0076290801c875708ec4e88855016e4dbca3b827c870f51ccbf6437191ca0236046884286ab0ab47f042b38b762312155c445296109fe0ff86ca84f72694a27426182b6402a0b9c2391ed9029eabf858e814b14a42929298814704947c540a18b523fb202ed86f04aa09e402e825102a646da02ec05d079219ec28f855b00864cdc6ec959101260d5404a80a7014602940b9900b201a168c8d4803d0ea60f5c3b79173219e1e142c39385063e09e48bf827504924574226907d05860acc4ae8541070e43fc4c082aa80bb19ec99b80a3014a017413c81732aa50176124867b266e552c4c7872104f6029c12882750c1e45846be8d850a3e45cc8bf907d22e2150402e87b30ede1e1438c92eb04c202849c283ab0d3609fc19183708f671d4c879900a8e430944630467ba66e564405180a50e42010c33d472184a2467233dc27307e2016c0b980928cdb402c161916c8cb34c14c2f464d81a215dec6c951b0ab615dc41845c181a20864385981b1a421f242ad8577a6de21f412c44ef8b761ce43a0936f10be0a1c2e982371389105eb3a968f157a0c2c58044098b7603444e880e30e82217c4dc85d30e0632620dad3b90c7e57620c6c18d03690fce13e8d0f06d509ae135967729f2253a135cb8716ea0c045d641b59882300c1808c94831b27b420b418794aa082c3a38b35319e2dba0bec26d04d505665b2823b162d03b610782191429005617d8045009a0124007812702520fcc0be801501da05645478c53049618e4b4c952d260e03bc0c340ed82fa) (ReplayFast.packedGroup 6 0x6c6c4e827503620fa2273cb031a422ab21f4c57b088d06c62b885230cde0024005888108621a5a01ac3e90c0215cc12985710a46081429784e72a5200d45428ac1156622d454c40358c2a14bc291857b0ae2180427395290496160c2b98035040a156c0d8821905fa1bbc6908a9a89cf04e427341b18af6092c30a8583040a2b0c33786690b2218042b985230ab62b8ca9486fd15162bc433987c110be05ec2e981b10b661a745684673aa524e045454615827222f2300c03504a615c41258669040a14bc300913b0f7d180601a824b0af608143df85838b26094c29789d90f3a07e4a418a888ae700d42b8824b0af60814225c66904a614bc56689d90f3a44ec0fc8a890b26520a01ac2530ae2148c3348205006a2b7c5068aa901a254b458187011fde10d405b85b3123e09f221ac0d1139e3fbc45687c8806b15ec102855b006a2b545028aa104324ef201ac2050ab600d42d98435121254a43074435806a16cc09c82550af6148c102855b14062a7c21a827d04b6164c9c1861526de1dac571443584a63b3c8d49643230e4f7421a8446806b094c12a857b027215c429186690cde081429788cf0d2e247c01a869d04fa590c4a3910c87d3081457d85230c362bfc5058ce707562a9a196c9a12b810a6676782612351081612988c504aa0cb42b9812507d215c4102846b2c6e56441e24205840a1bb42b9852f065a0fa4125984325ae002413782750532118422542998dda0024297846d1296118423586690cde11b41298e2525860a62102c57308d614bc19683e9049615c4291984325ae094c4218009024a09bc34c93af0cd219bc23681510d2e233c22182750896252c16e92c30ce60814844444bb0ca112a2b9c32d0a5e092c09283e904de002412998cb0afa09540d48e491a5251742a4854b275e4b5ca6584e508d615cc22589850e7515ce96189c90b050fa6129852f07d20cb42a5857d04aa060c334866f0012401430b846b27521644b1b844d26a262ca1f4c253118a15cc236852304960fa4849888d1ea5166ec65869111850fa61f4832d0b350fa612a8253108604941968009049606a4c21879b11861af41f44573865a094c11b857304aa060c42181250c0206a4c2186bd0f371bb496b80090d1a15c4291827d0b26401235ec25304aa06a42b8866f275e002434b8443088d180619685730b371394226457384a609540c1846d0a464d4a1f4c5710a4619bc23686ed0d2e3e22196c79b08da0cb214bc0331a4d08161028ed91d5e0a5c76e4205a10e081466291c8865b0024297832d0ae634c4291879b07d2049430c90e522a618042cd898504f9180613793ad11010fa6129845904da15ec29787f50f3609d4129824b277209549d7832d08d61af435b88fb0d82002408f812721ca18041f49929103e3e7a3e2c6290e0d0cb62bd879b024a0024129852f0ae61164b00832d04da2922196c52f0af658042bd879b04a61f14196879b0af61f1412582550a460f240a88ee1211a08148fd47c584a61164092852f0f73188428885eb068519ce8d4916521fa4574339915e8f37094c69b465f8e0a197c9db84da832f4e040cb47078e0e38ac6c3476b90aa4bba2c1d13d21d64a04945858323c91b5e6638aae8da308641078a208d9f16e49b294248d0b3a1415a8eb08d07034c714460184ea4d4a204ca55166a1d1c204820a8b874f846cd9436840308040fa810526a6094c12582750f364674a5082f7030d16f67d7889e8a5716ec38185d2895714ac25545a786c651ea28dc51b0c02213208ac751102a21bc3ac942d00b204522a1c21b1366466c7e04509ad9e58ea0fec18f0612083c1ab8133051a1b5c1be86cf0da2257c0d8417b8d9e1b642e941158e020db4c2296a3096a189c28d935b0a7e17fc424871d0e321dac342886d0b7a095a06cce0f1141035e06c80d71339026e34181150a8626a2038c98f00e2026c23695ed0a4614cc2d380090a121ee418d831508ce03fc0fe8dc50d8216b41cf8e332cc60ecc00985c302f507f63dc831b03f91ee603887b90ce236223dcc0710136119c2d3850922291e2e28880868e8b194c3a24787964a128459545c3ae7228fa2d3c509089914c65d0850717691426284989d293607f2284c277131e04e422380710a1237cc69d81fc8a1316b4272861b21ca0c742e1850889eb0d7472744858a620f94c08416582ca186c038861b00120d7c1b3966889030f4c8d4435f8d221a3c6fe4327824a48aa0b2c61b26a903ce3858327060605943e7981b026a08641b680d1074e0c8c079416581a21c2c970879510b633c439682872aaa26e42d3837481e70c9c18487b902ca204c39e80f282cb0c9c3858751102a03cc97087410f9e217c0b2981a81e70db410c80d1026a0c243dc83a5013e4dbc14387ff060633c4a3f872d0182058403a835f29ca1e043bf92e904c64e1427a94030e46448c079848086bf18bc2a28484836716a450b8e1282cb0db410c80d1026a0c9c18487b9074a027c9b7828706061c2caaa823b1372169c70985410f161e1c3e2877d0e3a0d7c6b18569036612740b247b98e161ce43e4885528fe606caaa823b0186285cabb432781a21c2c2dd821912525fa4a7b8fef2a4e24243e687c90b4e01e43d7936f050e15041ba8569298a212419387b882d714642b440b38eba05aa055c0ab0166)))) (q (q (ReplayFast.packedGroup 6 0x263c0c38023006a092c129813903e6137c09182f70de2528468f4123804604e426f807b07de11c42f68445014e263c01a86470246580c6a18dd91101048e01a807b131e061c31981228273008c03d83ef0a5e00d4a4496f0820f01ec1e48be700460fbc12a824b04a63b3c83e8487052d029e011807b07de061c0a28221014e3e2cc5c8106814f14bc01a824b0046093c1028255030e0514110836f00f6518c1f7898f0272094c0e285c3014e554a0a2c0d500f6263c0c3820504aa00d4129855b083659e438587d5281e4be4902870b01a213ba06ac253235201ec4c78187040a00d406a814528f60424af4855b082e2bf4be985bb119905160c3807b131e0354a508253235200d41258205155e0bcc17b81452b91035612991a9030e04e4102852f006a035203dc0230016094c03d91a9006a08140118255049e5cb44d5407b806a081403d8aaf040200d4297824b04a606a203dc201041600d4297824b04a601ec0d4c9d903e652240d4420b806a518c0d4407b80f6094c102802304aa3b3c01a824f0bfa156c23688e90416057c1148cb118f224242dd8bb88453094c01182551d9e057c01a824f08da23a4c658187027214bc2fe855b093e08a4638846b1c6508a638387c50db62424623407b84a608140118255006a093c2fe855b00f6082c005918684172b545758ac52f9a1f12100c0350a5e15f42a498cb030e04e4102802304aa093c12985fd0ab63c24b8c8ae52f8e38cc2358467324257a4100807b11d20fa45754201ae322aba0c3c1870402008c1f7898f04ea4ae2100c201040a339c1298035049608a4b4c820b155e080401a820504a6092c114969900460fbc12a85fd0ab63b3c196900b02b62b745708ac30c52197a196c20504a6447c1f5420b8046094c01a824b04525a641f7898f040a082c3a3832c8417008c100820519ce094c01a824b04525a641f7898f0692156c690820b065b09d4bd8422984020d2401a82050ab608a420d967919ce0a66690940e845300d4114820106920814673829909b22bf214cc201040a00d457e80350a5e1fd412582530bfa156c14c8c952fa616ec5d642998cba188c313862905e630ea114c201069200d410282530ab646a420d96792b6e1f3c42d89b9281d080601a852f0fea008c125820504a609d45518523155e061c1f797b0830f00d43fb4147956627f454c85c11579048e2f693e0819300248724023a50e08140a38255065a042401a949b0496094c011846d01925a640c340c98836163c57e89f108a602761ab9464804708140a3825500460cb408480353196526c1fc83a1013a1f543b988cc813b002412a803504960814129855b2d320a64114402384a64674291800908060274011935304fa119c0754023804602742098523028e002420191530f620814084949b04aa14bc01a824b04a6511c49d92870532061c1008ae5024644ea04ec523028e00242019153040a0424a4d8023006a0274a2380c92b22012c0c382010b7a159c21f9862813b08140a381090a4609549a9926508da598c04e44038a5e00d4125820504a61fd436b41478012051a0f7c1ef0f2e0a1a0a3c14706590fa63e28ac4853300d4297829907f2632cb63847f08810a662a583af0af9067e2d493ee828f00d410282530a5e035612580a7ac02366c36b409d84a6163c01a820504a62cd42b3824b036215ba011c461065a008c01a820504a614bc04e824b07d2360204ec4090532081412a846107f2119c23683c9065a00d4129852f0ab6140c205824b014e02740848afd082e2334ba08452813b02741668146813b008c04e8b6f0e8e082c2dc858f19aa570c06a8b350d9e067c200840313462be2204c205065a00d4129855b293652c412581b10811118601a81a90042008c29780351c2a092cc65832d040a094c230890d0d2a0aa436b4461840a0cb401a8d290a5e092cc65802304a62abc66392c91511112e1e99184865b094c8ce4299806a094c2428523065a00d4297854b0532081412980230816092c28a83e98bde1b5a14cc0350a96006436e85670a4614bc2be848507420814129855b04520a6440c432da2ea468420f8f6f053302a46304229813a29543a385b901a610b49b387ff16de21542e986f909c106c627084e30dca5d7a0a3d0b1250e4924bc9856c80f7094c14c40358cde19a400482530ae231142c8807b006a09542918205028e11b40d88275110106c62bd846d0cde19a400482530ae231142c8852304fa43cca94844d113d051e30d80090af6094c297858f088e1134230952927da0da4288888881df05dc288407b8ae219a433782530452164c6224035806a00241f4832d036201ec22586a3049615ec1298147151203ba225c2050ab656ec2dd8a98828f086c9f688c30b66646203dc03503620fa419686a3049609542bd8523040a094c50289fd00f612540778a070ace051cb9c407b9e1e42bc94585a500f50cb60d88009006a15c4125857b0cd219bc10282530ab60cb430d8a111582086c622859301de2a249f6950515c60d24273432d806a0814b9783e903620024125857b0cd2094c297855b2a5a2b040778a8927da118419640efa586265c236827501dd0fa61028adf006a15ec2b8824b28ca222c1a4844a836315ec01a84d7089900d61298205006a06c41a4825515f62b7450585c1154d) (q (ReplayFast.packedGroup 6 0x32aa1fecb57042a1c043518b4706fe1f449c08a70871b0e345ab42df8fea1a1cb9c41e3826618b40f185e505bd0fe686e865087db48941fb43eb8116088c0428d2c845b08b492343e78a6e1fd21d8c2770f110e361c6835718210e36b868a71018651245db42d181862fd2157c21901a222c41bf425780e6060a11ec0d104ae0fb43cc82d110f500d60618034845b342c77c83d11e2505de07e867a820f14141218c4281df03bc4c781072bda1a8c0388177055e14d46bb92bb13ba253c2d6823d23523674116877510a60e3432a91551c8e3c8a1c6d2ab0c56452a11ec9dd129e060c35187ef291207cc9258aaf201646d432985291da208f4884410781de01c40bb8009020e236c9f9870f00760ec2083c00b131e57b40778071055e5c2c37486b903b6041c2c7966303062a12077c98f2bda01c40bb838d0016316413b81db01de1e3a1c6c98f2bda0abc13b81db071a598c50a8b2b04362cb42ce8995160d0e36083898f2bda09dc0ed8071055e598c5968a15164609c4bb88b070a221702083c07102ee09540834177931e051e23395ed055e008c0a386c103fe186c4a7817729360eccb31878682ef051c30c86b508ce002429a87a3089a111c00894891ba607c40fa84c131aa37142214147abda0abc038838d18b258640c1827702ee076c2888889028d0e3613898bd08ce01c413b838c855f0f9c03883eb04ee0aba1f3c46d07cd0fde15783eb85760b0c80543e780e234fa134c31b07ce480c1f3857b04d10f9e1f3804d008e060a1f3d0ed07cd0fa6294889282634504823412f825e04c439143e5acae007a17cc207038e441417c43c596ea2a7c0888b0c876b5bf450e436fab5e2fe2196c3631f890bbe355811b86b2046a14cc905186e468a14bd7bb0b9d08be1ad8386844f25b405a41d1a4ee10747de41cf9f2e107492041b1af4254443094187a31618ec011952a8297054c93f413980f2150a052c125021101be035922100de444c14b406f80de11b4038846923ce094c2fa80a5216e42bc85990ad0bba1824435877904a257e474f40a588da01c48f385f504a211b4129846923ce01c417d9287014a1b2c09c8057006655843b8871d251e0f740e78cd9318e29d438185bb086a31ea09ccf171e263c342ee860a80df091c2368139067a01bc4a741398c9204e2035d221030e01ac94341399b8e124a035c46d048e01ac125849280df11b4037406b80d609241e484692446255a037c24b0cf901ae123806b08d211b4037867d0af6488a037c06b08d2488c0358469237e11a40358397027208bc23682770492052c471806f0de606c20a5d6791e224a448ce85a902c22c12037d3c9072e155c0378227009a07440e694d316ce4d340a581c711e6145417782eb0cf108be27084e329621b940f986f305ea5672035c13908d211b4124824b0cfa0ff403594b1293631e45ac8a73196230a465a406b87fa51ac572848b091a1b94375806b0da906c6117929282730924234846d04960a640d89319027106c608f804d2036155c037846d044e0f140a583970a2a175c94981b11e210a66c94867d07fa5e4c651426988da19f20c3d221250e42c413482990ca6073c0c3422fa27e0adc117418788da061c1288f10830f061c33e894f0582467214cc26908da061c196849305310cb612782511e2d0a6623682690532073c78b429988da09dc14c926b08d24a141c4929904d21504026827504da3ec4877931724721dbc1e483d11ab6493c265896900ca26da14cd299083a09d47d84269a51e061e0268269030d06c6393919c830f4a1c0d8825308da095423481510ab63c4414c81870bba4a4a14cc32d06de0ed41e98298876b1c9c927429985321c9c85b436f8e4e4a12196d07f2332112c8c2829988fa1514399886284d30f9487641b184a64a1c02683490362339c134857b21d909a62ad82690ace0fda0d8cb3f03621384a58949b13c2372214bc46d08e9093e2a083dd0c7906ce04c81b284532bf420b8035119a633cb46420b8016263c1b5949b1be508161858aee8403198455b41c586d21e2a0d4d00d04aa461a091d19d0f76048c0d483c9088e10bc8c341a9af62263cbd8919d0f7616342238429085e06a4c73844d0e2210c40048d4111f61a5413b9169020a2cea0d4c12303523dd48c491b11d9e43c46b34123af6246741da97b1233a1eec12a858d131e11342178431001240341248277024625c4b50412380e607142658123082a006c04293690d5907160ed8ad314362d145ac89a7161d048e09194d683531eec8ce8ec722fa111cc338429085e359c8b84193857e0ab47ff4187a53a002c941414587aa1c9209cc45d0306047c1538106824705d40228179001227042198d2c820f19f42498171129d035637b854f0985029e03396ca80f701ec5918a8506062c7a03dc07b15160bf4543407b86120bfc59940358842114c18687a0804700d4053802300f6263c0c3824f2d824f8406a94a10915035603d80a7006a008c12783ef04a6263c102824b2d322abc25582551d9e064c06a83c908d610140ad8d85020e57ccacf40a781aa00d410281232cf2106c053860f0ab627c409c968f121216eca074139acf2106c2b783570531048e03d8023014e0fbc4c78187040a14bc01a824b04a6048c09c8aa321e62abcbd84139ac0251ecaed412380f6) (ReplayFast.packedGroup 6 0x2564a318b2485530a8c1388009020201c41fc82a7011604f404285d109ca1442153c10100e219f4151894f054e46a42538ab313fa2af43408a98854f253c03888cd2d1a105c340819b15650a8e0388101001234fa14cc009065203ba0a3cf8d246248e484a4101931e002408081470b5a14cc03885230ae600b400486bb269207cc92584e5155e09e40914147ad2600b4a9485330b62162c004953904ee0d04288827900e249cc3948c0b131e56046f99785028e0a64323958b1aee10240918c3700fe17942214299ab3a0914124800f00320e7c2c98298828f01c401692732d261ca48c5410188da051a004c00902020a9c939802d0546002408082a70a0a01c417b822310490a8e0048101054e141427e827105465ce413b8721055207741d942f780120404b9c81dd28c60eca154c00902020a9c2f984fd0a161414b9c82a303ba01c4294802d131e54ac111836b1192096411984fd04e209dc43e41018202092c01681010036002403892df131e004c3d1801b19be1554b37410181fa01c4080898f055200240ee864708e50aa6038802d2f4635fa004c98f005a01c41d8918b00120aa413b838a855317bca7385550a06005a0a4c9ab0245002601680710762002415484750dca0bdca18814904b2535c6bb847885530fcc9398071005a0ec40f881f303ea0bdc375825906ee0aa41388277068911d69a4802c87e700b4a44807103e60bdc31f83f2801300b403883b1231617bca73949b088e00241f9c643002d0ece23786f308e50ec6038818700e20dac37498cb0a9a0bdc0f9948931cd0e2e0e98515129d02f61c5951a805b00b405e8071076619f4296898f089a0ec481043b3805a09e44c7844d04ee09c46f980bd00e20fcc23a402d805a0eca28acd2f1ca64ac432b92a2876702f403885ad0b5e0ecc38785de8767263c1d89221017a01c413b833d076609543c6894b17cd0ece13b80bd00e211d21d8c02d0a6a02f4038859d131e023c13b865d268a060c2c7847515762af44fe855b27dd02f603885330046263c22685150cbe07fc360827907624d142338d772cc602f41d943b18cbe263c226802324420ec44be8d848cbf1454b4940bd830602f228ac98f089a008c2998071320209dc13c851524e6197c9a2814708ce35dc0ed9663250e4d5c0c18b548cbf14cc01180713202263c2268515204106ee0dd81e724f5197603882770679191e01182588c7b09a41fd462d84ea3eaa1c1c37301a20e0a315cf2f1e7e5be479c4623804611e230ac235117d184e16182bf22d1182e5a6860b0e9e107c15a902c8c173d9415a8f4289772c946068bf9097629122e7c219143d10168a985ce83930724aeb4009801210121e7c009079d035e00480d687d700241f5460980124802046c009011909ee004827a86bf00241af460180123fda0fbc00903ed131e00484c68beb00243ec45ed8012198a2f2c0090ed90dc600483708913002424445df801222e22eec00927a1173e00485de8b87002483d45bd80124e922d9c0091861164e0048b36846700241194235801208d22c6c0091b01160e004941c8afb00244c945738012392a2b7c0091a2915b60048fa08a9700244ff4549801231422a2c00916cd0e660048398898b0024262454380124d32297c00921b514a60048dbc8a2b00246d944ef8012279a273c00910c9138e004932289c300243b444ab801251b20f4c00903d1124e00489a4802f002400b448d80124322245c0092009121e0049898890b00247d2447f80123e8a230c0091ba511560048d6888a70024698444b80122e0a220c0090a29080655b8309040110fe1649180886309d4bfc4421aede2eaa052c0a52259102ea908f7481d703ac13e4193832645621e5d0351dfe0f2c1eb90388813021c4804025804a0bda202c53329ce374c352406780ce1152201c51f2bf258b473343fda3760adc88543cfa74a00aa1c6c3cf225244841ea8eb086cb09d44254353a5b6599a15eca05093e29ba08ad49906f2086453940a58046302a01dc0a5007605946588115195631dc445830b182100ee01d807314e204546558c770e1a08742c38b56814b32cc05281151956519463b40a5881231da01dcc77022a32aca32840b18ee0454655803b194e51941a4888b14e21c340528b5703220af460840a585f6042405293a6867f53ec1b2814f0d950cbe30d832c822b045463b832f16ae32c419f8cb309ca5cc436487d10e8229c4061947f176d0cfe63b832f16ae083c08a8cb10076329c1ad83530c063042197cc77027a2ba401d8ca728c632cc344811519623044301980a85274a8c6df90b8834f083cc3f832f06b61074a384115aa5261945748c77022a0ff465941158c361c4c5388c77313a6194a948b570076030c08a82fb00e21b2c1a4935f0fa2243a08ac61b13ba54b4149800b0c6a4b3201dc0090806045465986930e22069ca27951f0c36526c03881f10cfa111c01d8868834f31dc20181151966518c5ab838d15d2134c6508cb10eba304208ac38d0806134c6508a71080a54a463b8ae91962127c37d8135061e045419f81a6880b0e3457483fd18ed0e362019865027a0e3463b411599621bec5748213135e31dcb98981b0f9a1f4c08a440398ee100c202840b996610261ac8c10880b100c1a48cab0d2620ac658896f15d24bec1c64403a8ca))) (q (ReplayFast.packedGroup 6 0x75e0d180ab00ce01c444041a3829602ac03880af044604f40a8934508da0134272811f0a2e13f48e183690a8620340b7857d00a229644ef90451e4d052e055806700e202bc111813d02a2068c9a2846d009a047c28b84fb2386052c2a18ee102de075c255805114b1075e7c091fb083a476a0d1c0ab00ce04f40d184e529bd068e03892ca82972cec7e794de827f0ab41c640abb0ca088c0578185027e00240ec9861088e4b6409e814b268a013486c856d09ca4ea427e86e30dce59341a380ab27f209f20a5c4e5044602bc0c2813f03b24ebcc30844725b204f49d486e70296110c0d18985229a048a0a5d3a90dc6088c05793af1176210c0c292d9119237d427c850527aa130c23291aa822f045c0a541a380120a9cb3e818d0b5220820cdcd111102292c9a940af815e23f40bc82230bca470a057c17903f60fac057823312ca04f4004827d09ca0da2087c10f0371058e068818f031608fa069c2471fb5025e52181631646083404b8429180611d4061819b07e6034c603419b890a058e04b84290012300c0b18c07033654a422489908337025c214894f08ea066c0eb8ab3012e300c52193e30dc6509cb1d84010906200ca01419b9486300c04b81d715663004b338835102a12944548401085211d40d18483097d058e52181d71566084c04b80091806518c60082a10e12058c4a784a511523c5420e868282c7124ca27409797f6025c0b198291806290c60085f916ea16ecc679919180e49d41a0416398062fe41b5816303ae61941db416382c6290c1b58c07180654a423b416394862fe455980791806300425183f8812f025c5fc894f1806290c5ba80d1303a066c42f8ab30e82075c591820d0186038a04bc0971806253c3818bfb14860f242638ab304260c1c0f78c01037a2ff43138b7506e603442dd84ff2aaa14ac2af855d079a039403a826302c61e4c3ca881505c65464b5185810bc6380a131c0d106e604d431382132246358cb51877f102e206c40a92e90f2a0e0c1d68285013e16041958262879b1cf41e6873889ff216442a83cd902a4dbc1e641ef929e025c5fd84c715660c1c55783c905f6599c41a8831102a4dbc0f78bfd079b5a8c89181639806058c52141ef9806290cb4c823702c7612c5ba409797f607bc4a785231566058c6008b752cce20dc970883126de20d440a8a4304260d4c03a883d18062fec2948703127e03442dd967b10f614b41e68133012e13fa296c3c917f62f7c89196a32fea2ff20b1cbfb129e07bc2918ab30a52290c222800923524a2c128831d04a6091c78782cd251242bc03b81631ac514a6252849f180206f45fe452383de131e0eb872b090b249c600447fab724e5436d866483df253c6018a4317f211fc55981d703de0834591447f8ac21c0c253847f10c221dcc29960e88ff1d0c3aa8cf103d6538a0f7c1d71646253c5fc81ef18061c0c52180c308fe300c2d484e5180d07be60181ef1801075e09e81d68907113c22d951917f90d0e346834288ff52145ba4477a3ee2c8a23aca4318062ffc5fd91c10ffe215423a9179180d11d65218bff18062fec8e087ff10624f9460088070e86518c1688b2281a7034c68d445f84ea18ca0ebc45f17f2075c13a819c83af117c5fc891d03ae3b9a22fc125180203fc23a825708bd11d607f83c9024a087c4ad898688bf290c6008c0307f302f40688b7485430a845fc43f387e60dac4a743f38012290c38893a91566300c349947907e62fec4978bf903362dd21f9c71127522acc2698bfd093e189c09a94631486034c2dc948903e24fec4eb8401089e120a1e7c4970c4e51840f580ee8543300c600836b129e12842b082a0876f2dd45918c011486301ca6e883710b64b8438480d1123254ecc0e8cf100e60f744a78ab3063615da1bbc31b06ed0ec636d8908873f113431643778c361c3c00488db0d850dae004861b0e1e4ed4c1a86770d1e1a44246435f8c361c3c36184850fb50d061a0861b00e21b2a1a0c61b0e1e0d7c363433f8612222a194c73f09b50c8647f86f7265e099c23f42f7a5ea299a15ec12511e505360a682bc85a3083416842f3861e1d6216ac317076d036606c8d6e85a701c413e42a986ce0f3a0ffc1ff067d0a9e22f871e85471ad47dc400d80ee00320bec26f02f90a664c185bc812f00dc04b41d782f2075a138c35b0d4d08b60fd902483ef19140fb420b8ae2131a07fc25301fd07be2fc8cda81ff0f2409e821f024a11341289389316208b403480ff0f6608b402590d8827716a456f411786422df2080c37305a60b540f740ef88ee53ba01fc945144a173c306401794320f02004c02d0532156c080800900e2263c13b8271258a00fc46d93f3030e54ac389932f0c6a18dc00b80ef00762fe45bb8a451812045a077c009053214b44c78101007e01c4077912d027655b423c81a98032164ca9487c28277002414c852d131e04ec077d34501dd04ee14c803f00e20404a95863704aa18d400b82710e2609dc0c393f311b64cbc3bd95290a2100fe14c898f04960024038836b0f1a1ba4179803f1be6082c0d484e5155d00fe0808299131e00240388277258a253c138855b0b3a00ec5fc8b77148a00fc09d4299931e09dc01682a304e20024080807107f20a6433e894f007e0a9c15481d904b2567438f403f80762ddc522803f0e06) (q (ReplayFast.packedGroup 6 0x9e00487110d861a3c3488027091a10aa013c711269207d40f9949b03fa1114361868f0d221b2c2d39615276a25e4272946304ea09b411e8027259a002c11f842f1b1a0964535899f0765009e388934903ea07cc0f8949b276a12441dd83bd004e10bc2a580b52c260e74440423d848e08f412b8491077a4d0c1224257a84608fe22184150b7e2f8c239423d89f219042ab91ab0b7e110a0fec7110d861a3c348897909ca526ca318447081e0fd424992cd00160f8c1cb85c30a9607f41238243155e102c4079747129d07f66ec90f31261078e2309632820316ec0688373020208f20cac163032a0f240f183f105b5078e15281e30cae196c5f3923c83c70a940f1865517ce48d20f1c2a52c4d06560b182a50ca106460398153072610c48b1416380e605162fd81528267054c2cb93d7201504be6fb902e80a70a1c43d8052821b03fc21b40f7856e4402059c0e70902460a04fc09f15da0614657986518f602cc65a830b182902ce63d8a75007624a43e8874101660614657809f15da04f45ad80af04ae405a071c145054d037606190171fde033406780330e3502ce5dd8c7b14ea00ec17d89290fa21d040c28caf013e2bb409e8a2316b5027e04f8c7b0612305204fc0b3013e319a059c0dd01660c5c6258c7b182a0614657871303fa4f8c5ad409f80762eec2dd8c7b0e1603740388a75063e027c5ad83610869027e01d8a7518f62eeca7b80dd01660c5c625813312521f24109836d01a20e9404f85bb182a4dbc38589b50fc6062c03b823f0b0a63ba059c0dd02a232d418e80b3093e32940c28caf09a632a453a803b18f624a43e4936f0fa21d041b682130c8a533401383a11fe2326c8098bbb01a20a1c11b92f101c6055c1d2818903222d6c11085dd2bb9038e3968a7481bb29d401d8c7b12521f3c42d87c926de1c2c1b680b3042626d406e8ecf00ee055c0718b5b177616ec06894f7074a027c0b185852aa9038e07b836101c503de53a821301660374767815701c60c7c03b803b18f624a43e7885b0f924dbc385836d136a2eec2dd80d129ee55542d083a504b6027c11f95a9032a32a2071ca75007631ec3858c09055e2eea06ecc15001229d401d8c7b125205440398d7f02a6038c60480dd02160fb413a97ac81bb01cc0a9839302a21f443a087cd0ea2402c06e84cd016e3da2071c1511afe30540c28caf01c6402c35694d70442068446c40e382a20614657810b02222d6c11081a127a62364aeb40b3816629d401d8c7b0e160f32059cc7b00762eec2dd8a7512521f249b7887b0f9a1ebca7b870b06e6084c4da89092fd214642a08585016619241ba81e3109902ce01d8a75177653dc10985bb2fd2161449487c926de21ec48485410a3203443e8874101c6026460a82370f961f34385807500ee061465789b5196a226c0598c4b1ac632943c0877d09a6545c391812f09ee32a4145810d032a114407b418598f606145768a750076362c17d9773056601cc0b0864d17750ace0c2803b14ea135c159809b017a03445dd42b394ea00ecb4c823705662eea0c2ca75030a01cc01d8919177506160c282fb1b150616a33803b0e1229d410d89b518f651941a482dd06522eea031c3193086050431d81852902018c0228e5683d718a4a9880ef106a07acb5c43cd842a0e043e687512662549a1dbc4a71b4d0eb68118dca871b29ac0154347960e5d6c5b9432b985e16a461543078afa0c1a09dc13b15c50c1ea2194830881001e23e84570952001c439881c829b0534539429385263c7211ac2352e290a1620591b2846b0a1411a925a85c73b0c77042a7819e0392018cecf0062184c25c42a182a60f748d44199953e0664586428587ba0f4477e42059e920ad4797420184022adc1028ad684e716ac90542639272498211acf2507a64a8a01ac0352d1908b618491a883df00fca338ce683bf048c0058faa82a745ec073d19d00b73b3c1f8805b01ce09cc04781530996573423484fb0bea1054ae8822d2a5e2174a4f41539d9e016c0a982730815068e164900a808f011ca1f41539d9e023c8d9414ba33a102c236893908ce402c0ef9188828b015402b8cac805f02bc4c780671102052c0d1802f015e05140a8846d03de1074c30927d07c60fbc9218d9502a507be23681a3029602bc0a2898f02a261841f183ef0bb2497477592b28347052c05781450346098c11a80af131e019c2368fc902a23efc0198d9503de3e72131c0af131e019c44041a3815e019c4c78881015e068c11ac3ef30c1068e05781a303df0f8cc3041a382a602bc0a2806708da3f0c7cc856308d23eca0a5c06702f239cc057898f02f23c9c0bc9582828b263c0338fb72b2e4a92057c0af015601c40a5814500ce068c88985d903ae0f747db95970879075e73995830879068e0388253022d0516c3080ab03de04f44c284e5029602bc111815103464d14234846d009a444c49c811f09f613f430a82350162105430081ad2d4e435428891f91c7e3b84675814523a1068e038822323864ae4425842f07b20f4c904414b89ca052c055806703ae068c057810b00e2094cbf085fd05f6088cc3091c310963cd42178233914e3614904414b827a02ac0a5806706d2075c20081a3069201c4057822302a261848e1884b04a610bc2198f3502de06b419a84bb17c2373a0f7c6e32751) (ReplayFast.packedGroup 6 0xdfc3e58867004e034c55d844d005a30bc1958c29248a47ac5958c2504ea5e7a013ca4d012e0864615870b004e0dfc3e7885b014a30bc11d8b7e814b025c526821918561c2c013837f0fa21d043b080f305f600b4052836706c62cac5f880c3202e063c03981b906be042c0c18afc814b30ac04b870b01e60bec526834115fa10dc5bf825d1655009e5268097043203cc17d8c2b069202941a089ef15fa116421b8d3716fe2cf400a8173004e4e7c1208abe814b0d241958b6918d603cc17d802d086e2aec57e86af014a122431d90c32a0a55cc3ab8265023905ce69b809102821b840da95250dca1bc412c855b0af234841a48370829b0d241a08b6924aa31aa079cb7f029a2934615809712521f443a080f329ee51fc12d80b705a6293419580c306ce2caa0a6ca4d1856025c49487cf10b61c2caaa8b7e81e730ac52680f316fe16ec04b8219125224243e4855b26de175443d414bb03a2dfa079c07302c6054c1c9814d029603cc0698aba8297052c0a6c1631856253c0398a4d235222ac4f58143294e2cac04b80c313e5052e01691a9029601cc0b18153181e0f5c0a689dd065646da0a6c255029746a48058ecf0306056c55d40f381e6049404b837702962934615809712521f2c4338c0f11ea305c5b48c2f165640349c7867d0b4617f421789c7184a05342e08b7e829b0114032846b0989052e5268c2b0ab60494595820d2ca22422079c57b012e30ac52680f303962cac4ee8c29185d03ce8d48abb02c6293461589290fa220140a2802d01e6056c33e83a1201610b42368c170872554a079c67d028a058c31e83fb1576056c27440d396fe29346078c2b012e45dc4a7836b0041029604b8c2b149a084c0a8814515fa1abc052873925c24dbc3e7941506920d045b48b7f0b7621ec11b8422814b025c526872d16fd023622d8a9103f212fa03dc00f2bea208201bc00f011a00dca948844806f025c2dd8219006e16a4a7a97e905aa54a403d4037812e003c3248ac105aa2fa4181961129ee338c01b81bd1839023604b870b001e16ec04680d13036607caa487d10b52030c20e88051662500ca148445183902364fe8a53042a16a436f4021812e1c2c010986500fb025c10c80d10e1616ec226831b00fa607cbe294850f060d2442f80b710720c9c598947d165501f6068832b04d2488420f927a804303442dd802100b601f482297b3065501f604b821300fa607c607834932320d0404f405b804203442dd800f012e016c03e8c1529ea54a4592407d99e24cacbe2405b812e1c2c00780210c920344822807919e2549c39c82fb26de02949c180378b5203cc61140218b76025c1b5821915826464a7a8abb2a522a12009c013004235fc22580ab030100d62d4905e804f02349d1400fa8c61394013861b0c3e003c4979489001208240f9803705f62abcb4680350402016c35b80db1546492c17a82370de22334144873917e9016e27280270c3600dc55782fb291207cc004861f28f252845498452806f003ca4481f1004e00241fa892f09ca518c02d803700fa11ac0698dd904ea5e72069c027001e0fd4a3184e50e2224bc004948903e201f4235861b14f607cc30f888101a60084b0186930c66103406d80c909c615442c140d3801e24bc01380091102094c95c83f528c61394a4481f100fa11ac1e484110826118c281961711c2212c02897e11b0a29640ad902c80fb11c48798be3265900de013861b001e016c3888a7b04a652240f88009125e187c30c949b09ae0f8c2339309006e09d48a985b3080900de1f8825300120f2401b92a51f6e10749388d4305d20a4a01bc46707c611b416683c9006e40dc82696f901a500de23383e307e2094c004803700fa3e747da82391ced01f6793815b24ba01f45f092a0806f0f8c1f883930792052c01b841d029a05cc139924324a214644958d43081e0e24078809500421e44174857f0e9e428c2f394b882e7056c01b83c900fa368c94e87310ee257e20a6c2cd1dfa3c6478396f91a860ba4750414b9ce63e6411c8fb280b7009c00780092936135c0b191a91d9e016c23683e308ce402c264814d029605cc7b8414d801e46a40b1802700b611b480584670012135ca4d83e309920f2413a803080b7003c004892f0b12117c091400f8e22003c02d8009029a048caa982750c663eb20a6c02700b600242d397670e224d240f9800f0c32187ca4d844708c2186c2729463155e00d44d58aa32652492c17a94230b36528438f81c90cb1016e00780270c3e186c272949b28c611b498888510012169c307814d167626ac02d91a920160dbc0ad8a8d032e28120a6c00900160e4c2238235085e17640eb82a107ba00d47db400f804e186430f949b088e118430d84e50e22518c03882530b4e05fc2369311287e119c4289349063a003c008931903e207d42d982a3261251e45f683490886100411a860f05f612ec0a68a8d140a065c56a414d863a0b3498c8293070a044431580c3029905fe013825300e25f8417d86190c3e526c22384610c3617f4272946304a20c74123823d0692036c13a826d02fe0d94a8b88811e6a15240cd8401085e12ec305810b046508f6013861b09ca091ca31831d00e2094ca4d84470c3e186438894790c661014229842f1f0e254444090f308e107f66c290e71b7e419205ac3d922f9))))) (q (q (q (ReplayFast.packedGroup 6 0x1d0403e8005001e009c01281011661034e03d968f129e016c3858025004e00841e48005006e034a03fc7d10e8200940138021000a003c03f8b3105a260a460e407f8042001438987cf10b6016c013807d22f2609c593407b80420014007807b129e1c4c09a807f158104d602d807b129e009c012941730ca0012069cb29037a2c9a03dc649004e00840128005001e016c0698ac1166201ec3d287d10e820406061947f1709034e02d8027004a505c02d80050042009c03e80d30e562c9a069c027004200940028ce3060a57d458f407d80b630a4012405b804e0094002800f18662cb41ad80ed2855009e01080050556009a01bc21907021f3443788150ea2127c09a942d308a0bcca8c88f100b201dc2ae83a90e924c72013c005027a003c0138ac101a63072013c005027a01f40138c190b520402013c037004a246c01b8701004a0864002813d00fa253c477837d0fa21f1c3e68815004e2fcc4638c27000a04f455e93e309a61b8c2848c20804f0d840134037800a04f4010800f00b6306460e85a9020200dc5bc4101804a306410c82012fd216ec5bc405b800a04f4007805b1582034e002800f186600948b58ce3129e0bec181818717d1016e1a780250692001409e8021001e009c4a38bf322d6338c4a78303006e0b545b84027800a08849f186e3004d00860108005001e034c080894f30ca016c5c240218202253c0698005001e00940a68021004a30a4583414d820201f44a7405b804a016c00241018c9200940698219000a003c080809f22ee1584560813d029a0ed42dd984f121201cc17d81d910410536002800f0202034c04f856101a60094002800f043234845c2410181a6009410c8101029a15842d48296829b034c012810116ee1c2c148981a8203192401280d304320014007835b02022c9409e89ab208a5f2c5bb410186b600940698219000a003c8bb8561020204f41da85bb309e242403982fb060a076458f410186920094069800904320eac54c40d38076034c4a78101157a45dc012410181a6040418a8141000a02bcbd14101929e2f94002800f186604f4596802504320d6c97f80eda7021f42069c00530ca00140078c3300fa2cb41ad802500762af403c870104322e04068981b0fa21d04072407daa520012012c005012e01f410a8a4f001e294c2d48025108a0e1a012c0052a52009203fd66100fd01f6012800530ca27f2013c82927390096012809701da00140078845149e294c2d48386804b001409e968d13fa025c4a78a4f0f3e0edc5228005027a27f410a800f14a6293c1558907148d0016002802500fa2852012c097004e0844002802528aa294c069894f12de27f4a32888b06920d3417d90d314821a5451385bb2f9e291469b845902e6049c08f834504820994b0940d3800a009ca2a8a53116e0d0203ec005004a009c03e816514a6289c2dd8097043a646203ec94f000a01f44fe802712de025a03ec025000a289c2dd894f004e054404b821d2f9e291459c829f07460bec2898506800b0094013809700fa034c4a7896f000a0d9c08e80b7018e03140808a99086e112c128931a823b0d9c13f814f0be24eec96a838c82031c242dd80d12cf63fbc07787410cb6217c47b4005804a025c01380d3129e25bc03e8709280e222c1a482fb000a030ca26834725ca06ec54c869500e6042c9d583451a6e11341378faa800b025c01280271116501c10d8005160d034e03e8097004e0d041a4940680fb025c013802500fa5154c678b8480fb040403e80d28203009c10d8025160e2cc4079c5bb323101f6013821b004a087c09280f305f60a7c4ad810100fa16ec4a789c92f9e4114b9e4101889a0094013802d170a2ddc5bd85a9092a4a2a069c0d301e7025c445802681a7009c10d802505f6034c36c85bb119a2e142d4801f27de17f42ad867c81a7034c04b80270436009426c94150fa21d0407983310e5a058456040f3804e086c079802481a7009c10d802501a603cec8c8b8481a7009c10d8025000b4dfc418936f107220f42dd93f12b821c24a268919270621ec0d98323064a0e0c002810102aa193c18887b51ac5009604b80d3157a009c0128c3328aa2cb4079940d0fa220e408e40f3869220ec0d08f94804b03cc0698abd004e1c34527821b005a51941a4814d106220dc41e936f25c21f4c1c082fb031a05045c0947f0e5a02dc03983272dfe210c5278b8101a2548c12d8283046e191c012414d8e1a293c10d84da82970d9c0ce40f381a62af401380f3281a1f4441c811d06d630ca08eca4f043651f2079c349068230cc1ad883b24aa2cb2069c0270e1a293c10d815101a6253c0798c212da2137441b883d25c2141c3e9813502a21c34527821b05f62b345c080d10e5a606c1c197b300e60d240c4803b068230cc41d94af2082297424540f382a2009c07994b5159a222a079c0d3129e0544013870d149e086c0168c2709b620c44138ee305f62b3463694cd26325a649a18c33089e155c344824b096e640433e84010d3a122a069c96f004d023631c94e908b65fc404692d52d9a1652052c143294d009e07982fb1856293404b8219004e303c0698abb014a0d240a6894f0ac210dc5bf8b2b01a226e4061945a814b009c6078a4d012e0864615870b06fe1f3c42d80a506d6052c4a740a5812e293410c8c2b0e16) (q (ReplayFast.packedGroup 6 0x221442d888310de15842e5403781022e7406280211732031c585813d153a2e7c5cd870314562e441879177172645ac2d48b9505de06f401b8b96818f28ac5cd80c5173e30a45c840c581022e740078b9917220014185888a810302041b58b9e810303140408004818b003c5cf80c52a522c2a062cb91173630a45154081973202045c840a580b62f6a00cc34101390046008801904ca450a04ec02b013a2ee40528b1b06ce0432052cbad014a0d5c00240a5a8ca2eb204ecbad0056024400284cf013a2c6a015c8cd000a042405281430e0a2a7c2529667050220d44188b870ea21ffc0158b0d078a059c2788c2d025a2e945d0864517564c3c5d189d5299900ae007802d06ce00ac123827f023a52840a780c5018e15ba0a1cbad0213067c0848143163504260078108833f003c0cf8109805604241238507281e07fc978831c833f25bc5418143800a2334bb04021814a016c5d78bd902860084002414380b62ebc4b78aad0942125c04f8bc90122050c002931b06165d8458e40a594760014516830b014a5d8450940ff8942154a052ca3b000a28b4185821d00b628f451c84d7005a336c6c3811d06ce28bc3e680c5018e09fca50886f0c1217f4b068a3280b7016c05280cf843a28b2052c05b1476001451c937f107a1f4c1c78a2c80b7016c5d6800501030d64a32405b80b60204554896f1755020602d821b09ae02044908a9f094a599c41a883110de1ffc00288cd2626235466d835308fe3bec2988b87174a157c2ae86db0c4a4fdc2cf87650fd255bc21697f51745020610d85a9033e222c32a83e480b7016c10d8125014a033c04091952a3620f43e980ff034609ac6c341a381fe02045c39313000903fe092821f0282304cc0940cf84360bec07f80050c065eac4458ba1174a02441d140a59756029407f80050076140404883a317890296092821f043602040528b8b0282604c0398c1301964de4a8e40a5843618a4866800481030a7c0528bb280b7016c58686a3076a519202dd45517561bfc0d194f10066033c06680c329e606ec0ea821b28fa20cc3fd8835102a16a40cf89bf07ca109c212805b0db216d44a687d70fbe149c38c87e110121cdc2ff886d080e0204b51969b2b1d08fe64b8004847b2ab46148a8284770134c3095e4845b4a341e182c900d6410a005c0230015082e0b082608017094c00541b9854a46a2005c0050726002c0dc41159d9e02cc01d809f17624b0494b92ef06922164430886f0fa6045463c8ad5308a31c2059d1a901660f4c7b6841d231906e60dc833c813715ec129802327e6236c12a855b0ace082c0c388ff0df2001404d8ce7045a08ec25191a9057e5f4c18481390b7628b211dc23b06121afc17b82c11e4508ee8d48ecf093a01e453c422d8476330c647849d045908ee25191a9057e0c2409c8a688137026c57d8af315be08ec581409b804a026c57f8add154e0d64157409b804a026c5568a9f154a08ee1ac849509b1026e673953b31b2218435f809b0fa60d64a0a42398af6094c01193f3000a156c01d8c370ace082c0c3809f04720c240128ae706622a8211cc03b14be2e8463a86bf31b108ce2e385470bc108a61f48230844309942a2421184fa171c2a392d282fb0884137817d0a16483a106c02d0d9508265ec8359175507ee51e8359145907d623096f683e711349a940fb83f603ec300413f827e235a0f8c11f0c01062618a8c4280b30f2402c810d0a6e07cc0f89389031258043dc405983e607c402c800503ea080680883dd05863a2a0fac2c3208d07ce0f8805903e6232a02cc25300b107ce0f98ee123f20f741ea8f7f23a2002449c91f5083a47620f9cee103e20f240c1800504a647e41ee95410b9907c61e480af07920e4c037c44d00dd07b677083dd23f107461d8870683930f2407f88b2837f4acc1648e94836f0a940db41b980d6412a0dacadb15be470456b40278dfa16a401341b3856a3aea0d3c39b1459068e10d8586833b220400585d882d71b6c31797d302d64fda0cdc2b51d6d01a603483c680b3008c03f40558e36015402c9460832f074495640b59d9e02d48d4418d80de41220c4c00f0899060674483db207d05fec838d03201905ce275932082ab0f6c1ee9716829b14841fe4135854a068c8dd411b87ee0012080cd97091503ce15f82ad1ff5034e5eb8bd917361eac5c54097ae72262a03fc923000901f60a794fa80b70f5c1ed84ac804f4e0442f888728250096501802500fa282c02d888b004e08a202dca0d00fa282c01289f915b226544fd402780b6284401289f900fa2b645068a0b26fe20cc9b58831104e00b40138a090682186c196834914024b9c0df407d801e284402dc027141200944fc81a71405009e5068027142227ec01289f914060d6ca2b4027801e282c016802513f207b450180052d1a5d82012c02502ca28440138ce71416283407989fa804b0014507805b1422009c5058a03071e1f4441c802480f717f41b3827e80b704240138a0f19ce280c6c387d11072282c9bf8a0c804f009c0078a11000a28345019529141e16a43554027801e284450685a92a525a34002811b140500965068a0b19ce4dfa010c30b1291001604b807d00b61c2c012807b004e0084002800f1252606cb47830305aa1bba03ec05b00f6009403f894f00fa45ac069407d8fa2) (ReplayFast.packedGroup 6 0xc7405282a90c0901ee046801902a2031404280d3146e45dc5da803f162e5a3c3cf87cd10de0014bfa8bc311aa12d403d810c814b023400c8151018a24b4069886f0f5e5a3c002831d17120aa4314813705c22f5405c9502807f023400c968f010a1e7c3e887410ec205440628215000a0d5c088803f146e030c9ed88dc807f0234042800f007e037451d403f801e00640028111011a5a3c042879f0f9a1d443ae803f147a2f240b48bbb037a338c5e0403f800a0ae40424019811a021400c803f004a0314553800f047900fe00c803f01fe03b400783b5000a02145098b1d014a2c3cafa8b090f56033c01b40ed803200fc00783b5000a03fc082800f147a0214385830b01da0dea082c085003200fc00282b901ff003c046808514762c6c06ecc2917b500fe046803f01a72f4c04e8020807f0014185888b000a0064069830b007e021451b892d162e24a43e887410e1603740c589290fa21d043b083570e16030c08780dc81a70c2c01f808d010a1c2c1e4856101a65b6c3e8883901fe28dc0e885fd014a0434061839f0419034ea458b1680330014046808501a604f4084810d06ce041400c830b025a15840e4401980322f4a096c13d000a0c2c096888b176904b6046813d0212052c086c02117a90426092821f027a001404680850d46016c5e98a37014a2ed4048839124a6541a069c005011a0214466802515560314553800f155a16a426a40a584320292062c02b0041023604280c5043a034c0b2806324aa02349bf883d0fa600141ac9509280e0092046c0d3018a05940319255011a2ab44bb83090009034e06284d7005a034c1978109147a51545094109818a135c01680d3065e0ed4a0340d3818a0dac031408d818a135c016808d145e034c5879455030a186c1968b3b280d034e04680c502ca018c92a8aa1067e0012062c0c501a628dc04281092a52284a084c5a9041e08ba069c0c5010a16a4046821901a600b4226800506b2607c8f586d904ea5a74c6282c90319034e04280c5185202340699529161d034e04280c506d654a4c32823d00f2021461482190b521c2c00283b5061251c41e68b15093a134c58940c5811a0dac04280c5147a2f5404f8219282a61943e88aad0e8201e480b9529163903161a4834117aa54a41a48341076902360628341021204340468bd52a520ed4069408d811a0434002808502120864062834106b250543e58867025a54a4069412da48a2f2a046c10d000a042410c80c50682263c042812d039654a45538bd5011a0c241ac85a9178645b418b8b89286a553401b412d821a02140848219018a0d041da94150f9e216c0698bd5004e0562086c0850212086408689290fa220e49bf8084821b03141a080630af6001417d8309208215d4b61938f0c2e043431d957311fe1fcc0968aad28aa4b2454185450bba076a096c459295e02fa086c00506120bf4062834115362e3c0e59455161104260628341021228dc10e8a3d010a04b40a181cb0219050e0628341147a042451b8a1306b658f4042412d821228dc10e80c5068228f404285fd1016043601280052a1214343e84109818a0d0451e857b0e260b54514800503f604342fe988f101619dc51980250c6a54a4bc58a132a9a13d40848a2b1886629c51a410d85aa28a400282fd0e2603141a08a3d021a4f8c509410d84be0212062c349018a501c1a4827b018a018c0428a3d06c2284cb52963d05f617f482040c5869209ec1e48649010a0314a9480d3147a284c2d4820f070d042604285a90d1250eca378a310606598401240d3810a1c2cc0d87cf10b6034c58e917930522c42069c0850e16606c3e8874118520b44c148bc0819f0214385981b0f96219c58e9245162a434498640c5869202145ea8a37125a16a410c82972fda1b642da85b72d3a146c0024085810a2f641b5808517b2003c5e8870d147203141a4836306ce00dc58c80c7831e4ff2062c08517b2003c5e8802b018a2c6409280a381466484609931a818b2f5c0428bd9001e2f44002870d06165012042c0c7163203140428aa90d4654a45eb80050412542430187cd0f9621bc43388d5178a134cbcd8bcc818b2f440628359000903163518063018e2c641b081a1295e016c0428aa90e0228e40678b8b062e18ec0029573018a0c2401d8163073222249648544819f02145548a3904320c0c43c87d1107251f2063c085155228e40e18004810b1a8c0638b8b062a033c0108bd103b2031c5c586a3019e00845e895f5010a022c9d486e51cad031e08480c717ae0c14351802117a204f458c96870f96219c3e687af059a001430180d3138e2f3434f81ad09a62f14a62828b068504263518a39043200ec067802117ae2f441828629027a2c64b4387cb10ce001430190cd138e126c5e684d31789033ec3286a3019e2c64a2a8bd0819f495409e806317a1031e51c92030396042c58c80c304e102962b0860306160742031c03700c62ebc052834b000902960318baf280e28f2031c03700c6029451c8b2f163102965128037014a2c343ad8004814b1a2c0524063806e1a2c0318a39145a033c052c34f285d018e01084d7043602945d5947d107a1f4c0318aa92a120012062d695269e5422052c21b006e1a2c0529781285d02961a7946480c7087c18d81cb024a018c002844d158d008601080a48103))) (q (ReplayFast.packedGroup 6 0x6a430e861712e24b5c9d680932585007e1248d7f04a20954015801f04de09d470582330235007e00497e100e6593c11887770fba007caa58009000a0afc4d58f3b0796223c08c402b8492552c6bf825104aa00ac00497e100e6593c11887770fba00fc00fc153003e46a201fcd7f0012001415f80370e26462c33f809702fe30da01bc44d023100b679b903131923f92015c04304de09d470584bd0b8e046a014c2bb2f21009e67c8f468043316c9938c4c803f2044ba540199ebe107c88e401186f256dc368400d803200a45d6800d001e108400f8bab175e1bf451684d7000a180c0088ba10ac20084afb819900f20c340b64021803200a45d6800d001e2ebc3018421003e2eac37e8a2d09ae221c0408761094e009c0cc4011803200a45d6800d001e2ebc0028603003e2eac37e8a2d00222a7c46682131baa2e9426981bd004100a600c8a2d175600340078421003e2ebc37e9865153e084c0028029161a069c050835d004e00dca5e875f174e1ff4ba9882c805354a4006402781860d740e04021974e1aa45d1401f80322eac006800f175e1bf40088a9f00422eb4013807100562e8400f802d174a134c0de8ba717461a242dc842100521aa432586531c860932016c0190216004454f8021175a009c0158ba1001a003c5d78bab145a00141e288d505560eb443a8ba3174e20148e0401f8032042c0088a9f00422eb40168ba5093e007a016c01900222a7c0108bad004e00ac5d0800d001e2ebc5d584d3037a2e9cc008ba280570bec00c8a2d04262eac006800f175e1bf42b084a700f21eb44488b87174a533400283a107c20a52013c019145a2eac006800f0842009c0108bad0216004454f802b17421584253807925523c7c6f9927304f2023c4cc848708f100ae08583c9131e00ac0ae929525160fc4803402ba352056c0a240278016042c31140218022006400695290789007e951800b0c45004600c8a2d001a135c0a881991756003c5d7800506ba009a006c019007e00441a48a2d17561c24006802106ce0d8c58680c7006d003600c800d06d62eba006c00d007e00645168bab0e1200441a486a300c60d84586801f021624cc0398914803f00fc00c80110d46018c1b08b0d000a069cb57400d807e00645168bab0e1200441a48a9f06d6018c1b08b0d078a64240f397b300320dac5d7803f145a2eac008806306c22c343848349078a22945d38005153e24845d0896b174a537441b885b1066219c384990903160794303864904361264ae7889905f60034820884f0bfa05ac358938d28c216946ab817a802300fc008802b003228b45d5821b016e1a8c031805b000a007c54f9255161a0d74a6e96af281620dc08581e725c2037c0398932803f001400c8a2d043602dc351806300b6181c586801f0c760c5cab987f30bb900ae01f80110d46018c02d802b005a01540ed863b062e55cc24482212a090156351806300b600640028a2d153e0c5c31d87f30dfe2c341e2835d09ea04e409586ad174201342bd87ea805b00fc008802b1282006454f801f805a2e9c00c8005145a2eaca3e883326d61b4c58688310ffe1a2402d86ff170e51645d082ff0af61a8c03184212742007c8e082c70bfa2e8cae7964b174a5dec1d796c12e5500b6351943500c500ae01f801100b6006418d8327161a0044002835d00321a8c016842123f5004601f8019002200dc5168bab175e1c241a080050056047403b402b8032004401f8baf000a0d040158bab0e1228b401b8055024a01de5868351018d015601f8019175e0d04015805501462c3202ac019002202dc01f8005175628b401b8351031e502a008c019175e004405b803f068200ac00c802d0d9617f430f8619294201545c38315028202fc17a8339295d015600c803f000a0d0404e802b175628b410d802d059a18a418080552f562e8403b8ba480ab1584bba4011807e0d040158019002201545c3831500f62e940fb808b024e4af203dc34100560c5400c8005013a00445d58a2d0436125c2cc83cf01de143c41a83a1019601cc4378eab078234dc5d08cdb058227d202ac03f068200ac0a88019000a02745d58a2d0436248401682cd0c520c0466d8ba100ee2e9424b81eb01de143c14780cd0066015203bc69508ba4f0436682670b1a110406483970a7100fe5d48019811a0064b478005010a1e7c3e6886f007e01dc007807b14262c6c58e917711aa2c3c58981bd22d62c4203dc08d00325a3c042879f00f6029451d83b7145d029603b800f003202340528bdb22ee027a052c0a500ee023400c968f010a1e7c3e588670f9a1d4400285a9248a0bbc5e78bb909a637bc5e3407b80ee023400c968f010a01ec51d8ce305562efa03dc077001e023400c968f010a085403d8a3d120e0aac518407b811a0064b478085000a01ec2d482ee80f701dc007808d00325a3c03d8084814b01dc007808d00325a3c0028085076a0d640fd8bdb22ee2eec03dcce305562f0203bc08d00320544062808501a628dc8bb8bb5007e2c5cb47879f0fa21d043e687af042a01dc05b80c1017602e403d831d1712058c07180a480f7023400c8151018a28dc042968f19c601ec5de40b9811a00141ac811d021901de046801902a2031451b80852d1e338c5de803f162e1e7c3e887410f9a001407088dd00e601dc03a80cd00f6) (q (ReplayFast.packedGroup 6 0x1ddc3ee876f0f0a0bec1a48369063e00b404f951300be00fc00881fd2696632491f401180221f343d382cb0c0629cc0618b58805b1dbc3c2817311ce107c02e401786d20a74af28715044a03640fa85da802b005c0168019000a002413680151886533c70a831f0792008c6c282750089005600a83c9002e001400480231b0a015200ac017005a006407e8e152bb2008c0028009002609d41b0812305820054c6b812b03b2113200bc02d0032004c12c8107002e0fec1ff93cb00c2036c96b8d9b05d60bb4b92846b091e05dc470871480c3005c1e48d85000a002402ac27504da011418f96b0808b0114160923f1f26632487440178032005c016801304b211ac911871f1b0a576c18f80fd115e002413a8045005626aa00bc019009e00b40048d85002e533c18f8333229a09d40224017809e002429c801304b20064016827504da005c0928148802f36140048013002e003c0ec836913560c7c022401785da09046c28019001203f400996b1063e1fc41b180450e2a26ac2c88016809f00140098a7f05823b3c8d483dd01690116867917f31923daa016c02d069201140ee802308dd01162bd824b0ab6004cb4c81873086026c0f78239007646a435f8d21001900b600c800901fa004c12c867d020e4b5c4578241030e09d401680438cfa04042359319112900b600980092fc233fc11887770fba0154016403f9cd2010c77a402daa2601ba00cc275007e555c009803f008a094c136802d07fe0fec02780db0032366c9ea87f50bde59c4bb3829b09de01842e2806480c31c5426f821700d100b6022825304ee004c01680611b0900b601f802d2aad01760b988e72aee3d8c754402d807e036c0098277008a094c12380191b3601743fa806500e6027c01d86ed257a0ee4bf082310ede1c649ea826d05f60d2400685c5085201dc18f836100c600b203bc0db2b920da4978801b27c62b945f6920680e72a3cb92871e80cb0b9c70783370dee0da49c886a080bb01141728013257a00fc13b8253009e036c00c93d504da0bec2f7967106921c543598369001a0c7c14d802d00ba00ec04f8063859e0dba02eca8f0e3e137c2734019808a091c01f826d04a617bc13b80130c920c5c33897392af20774a61972b00360c7c47c939717da1c7c6c2827500260ee4bf082310ede1e1438f805f028e0064abb90df21c63a9436290e6808b09d400280450792361402e4045807e09dc13680130046191c02781830bde59c41a480452aae5d9c120829b2c260524547871f1bbe60bcc2d404580260ee401197e104621ddc3ee876f0f0a191c02781830bde018c022918b2af230dc18f8d85219e45fcabb8f6a808b004c0c180652a260112032cad528ca2b9a031ca8f0e3e508c6ef8c0b2e56089c0fb405f80263e447348dbf1e9d017609182bf205901160228ecf1dde0574742403f84ea00fc6c2805e807f017402f825300e200fa030c173083e239a02fc05d000a017c129812f00c236fc123909d05923f42030c05d000a04bc00983b900e2407c118876f25d6017c123806105923e4c84e805720c60b340ee922d04da0e24078871721d101860028247025e004c1dc8071203e08c43b7805f242641747e892eb00ae150483182cd03ba40a4136889d1fc9017e0098e8505923bda02ec005054a00248058135059210fc20f8f7a80ab004c547801304b234446ef8116808b19d4bec4043aaee3a9201fcf3500260f6c425403d85923cb200fd1550ca644a200cd0312476426c01e95e680270944002801300e6051400f80290576021c1e48089003200fc6c28042807f02243de80fd0bb900660028073028a0aec04382c1131e00647c292b3083e472a00cc00500e6051401480450576021c156898f1a1e008400c80428043576c55f92d6803f004c00f839307e2008403583f1001600140398145032a0f9c4cd4021803e002c009867d04da09d4124846d07e2001403981451336002c33e89dd000a01cc0a282bf00420d84b1a86872af100864c781c5063e00fa00fc0130122015400f8005002601cc0a282bb0492003420b8acf2d1a5a64068805d00422a8c57e8709017a0abc20d405d800a14843de805b86c25ac202ac01f002615ec33e864904ea00140398145055a0f2412480211b0a011e8948f61247241b2010caf50f79007e13a964f0026263c0398145000a0a9401197e104621ddc3ee82bf0792092400f8395205e196c815401fac9e5f8411887710e3a007c0108666803f3cdc81792391fa1004e0098393003e00ac1288013000a01cc0738047054900fe7a1905b31923fa2009c01f002605e40ba803f11821152021c00500e6054c15d82ad221d00fe00f801302f2002401bc0ab03e500ae057806e8027007c009827504a20014014829900b9004e128964f003e0024002851d232a0954bf082310ede1ddc3c287dd0056088c0098973006e5ce41fb819304da00fc09e800f06d20c7c1f580951c2500fe1aa874f1eb500de0028073054a04d40dc81530266107c268402b8012001401b844d057e0b0c0c8401f800a01cc12a82511afe092400f8d8d01ce574415d82ad057e018402f808710ba0a9429b82df05e2009c7fc8ff307a230da00fc24904a20954004801f099a535c0328b6d04fa00ac0918005057610244d5402ba9ae019402284cd2a96001433e9901097a) (ReplayFast.packedGroup 6 0x91c18b95792e72530c8689533063e006c47c85ed03c65cfc2ec80132576147c72e876f0ee21e1438e80150c2200fc7358f012aee3a9a00ac013045652340e79256800f0054008800b000e091c02292b1001600bc0858013009e014c7948017801601c41f482fb114e093c8538939002d0116008800b000e00541238049059a001400982c51dc247e4201876f25d6358c022908a80930044005802f21a2310ca67850b0bee0124958804f00a6345c20a405380e2014c1278f59218a1074855405380264acc73c841d1e15013e038800b002642fc79181971b7e4a3449c87528093004c00282c51dc200cc00591f909fa00bc0388229008a422cc608dbe808b1dc438e8745211900be00280130aca40742e68ee123f20b240f68dbf21210056003824706920044005807107d20bec002828b005e0054085804d01fa11a44f0812b167e3ea42609319059a0b9418b8103039a0d840e395d90196035c282850b09fa351c03486f90e2a52c402282cb0f521e9c3a088050f9a0dec2078197033a20040da821301ca229c12790a2808b01c400593450792103c0ce8071002600e4329803f008a213c3bc962d1b6d0116009897b0c223a7201fc071049e52347a890a5083a427a01cc013045657e43b792eb1ac642f4854841d1ead005e00990b7049e3c5a00ac00728ea01c4008800b00264aec114876f25d609b41238005002e0054b6b4017800e51d416680710022002c00992bb04521dc438e876f25d609b41238005059211cc95b831f005a00e400b98c91f963f9c1278e7c80730b2400981bf1fbe1d1482a402f800e0c54b7a8011007e04f401c816f047643446c9802e807f001c18a96f500220e4c01c804d01fa05bc2a1844900d500e6003831528e90056166801100160c7c14d829d002900b67a28feb3192417a00bc013005a2d8200ac0151f8e4ad4c6490fa802b41740098015002e632449b8d6320cd00b66b18f2e802f004c5b08d631eb1005600981bf1ac64312003c0110016001c33e838a800f0044005801304b200140db8107000e005411181d910490056008800504ee06dc234800b002609640038151002e0fa400a86a306c657642eb802d238a145442095c72c5900b600281b708d20e4c91183e300d500560099467002211a49d7815100160964026867d01fa00141b4871502ee471428a80392c5a1ddc39a8823005a210411a8015058212bc8c4402da036153cba6401780160e4c00991a905823c8c9558be124b208b41f19222800f0044005801304b2001413b81b7009a19f423480fd06922784095824105d64c64081854506c2071caec80ad01ae175c6a388d10e2a135c00b83c9000e0b041424007800a00b4101801307d2001c01995f90ede1ddc3b887190e6a1c7437a925e800f3b3c7818f1b0cb614fc0034017800a06dc01684690016004c12c88d1001a19f401f82c101ce04540598653002d00fe00281b708d2002c009825911a219f43a989ab236900b68d482c1032d00862dd8052802f00ec0098a730b8231e2008c01704a6091c002802d004200fc162801125ae36140204011800a00fc1628017004203f40168253048e01c40088315014e361416980410092576a020c013246a48f477b824f213900fe016801704a6091c0088d8500310086016801704a6091c0088020805b005c0388253000a004400983c92e4205cc547871f058a0b0c53f85ef005a03f4aed92d703121e441728317014e0b4c19c94af06765c9437b803f00fa05f438a403fabca643422684df040d00b6009871f151e00b4815902f07ba3a12016c3c9002610644388180804300140098d8500320b0c7e8902f1b7e3a1200cc013108d005e00c8011002e00b496b80130022002400b80fd0c8e06ac13e824102520082016c011002e03f400980190012001411f802d008220bc3bb803f04960844027826f05760b147bd841f2375006600c8011008a4b5c02a8019008a4b5c01f404580320044022802300ab092c002802d0082002480f823f002608c43bb804f05760b14767908323763b54af9841f02a243cc0ef404f8fba1cd4770964707b2424489b916e808b006401f80092bb6004c12c8241048603f4008804503b25b2c13e804988d654bc6dc8880808b006400480050022004c022804f009226dc05487eb0576554a027c009002209f40938020808b002400295db05d603f40088013044a5b2caf2833908d6081ca5793192dee122c86b9223087620fc4d5403f802200140278d85005b2fac70f91ca8033004400bc07f0046004c00280291d9e402c161915d23f20f6c8d140159e32368c9284011803200440ee87668023005400c801304a600441fd96e5062e0c5400b80db2bb611ac9ea8d9b06c24c64b9287c311c21c5406c401780b6002400a82530a72011400c8013002a094c00883fb2dca0c54af2990d04ea0f241238d8500be33fc00497e104621dbc3c2826d062e0b9407e8fa90f22005c1b482f9063e0cd426f803f01b203540fe97a524324e62008c01504da004c00c827519fe001400482532fc208c418b831501fa3ea417d810b06920a2c00885fd01b617bcaed846b059659c418f836109821e9c016860f0f9a00ec04f890f25821d8c5a2401180b600541368317048e094c00c827502160a2c008804586c65ac2008c01319fe001400497e10462)))) (q (q (ReplayFast.packedGroup 6 0x33fc03897e1000608c43bb8735003e015c1278ced18b65db200fc01319fe08c43bb87dd0006567caba8c4c8037000c1ec83dd2ed9004600280032d12055401740078002091c129801104ea00041298247000e004623680050006542c01c911a801f36fc0164007800211b400f800108ce091c03880050006004c00380250036003c00b802100224c5c014ce5f056a398a008c76f0e3218c400883e30055008600180131d1a0ad475c40178006004cb3f400f800a091c003801b04a600a401280132576007c0008003002e579c324800e8037000c0098e991cf5003e233853714c6003c310852f0bd607e4b1a868c802f0014003801300064e24a0d8017089a00aa003c01f0002091c129801b005e119c0028003004204c41f1826d00e2001400190cb00620ad40ad914720ea03c4003403180264aec0018ffd1e8a413c82f8fdd207202642f380f50a4a258a010c0132576001428f824f1cba1dbc3bb87710e321cd438e86f500620f8c010403180063f4c15a906e8043000c83882b51fa9006e1298247003e00bc01d834900e20bec01880210036003c04f86fd001a16ec2e988610fa656dc56a815b0069006e0108253000a000c00d40218062094c123801f005e00ec00992bb0692000423382fb000a000c1278e5d040a1dbc3bb8735001a0dcc010936f0f2a1f24adb8ad514be056c0af815701a201d47eb8da1074d00c61298247003e00bc01d8349000a000c00981512712506c00b800d2e9e16ec17d851f049e020cb148b45319e31d2017c00500065a246df9072803f007c1298013000200142368025005200ac03883d1002224e40eb402b8006004c0cd8e8a8053000c00981e0804b000c00981b31d1d007e000846d04a601c40028003003e5a241e981310b56098c2ec401f800211b4002800307ba5c3a00dc44d0261005e0078dc92751005600180131dc20b0c1588e7e8023000c0098e87056a3aca003c013257601c4002800300ae36fc3fc95f321961cbc276871717b900060028007048e094c00180130002004413a82e323f241acb908dbe8023001403882530002091c00880171b0a00140018014802f004c00183c91c7e2a3c53f817311ce111c20e82b7085e44e41ee8eb4802b010415b801f008d004603880050006004c4de89bb2e4e107cb4281731b7e42f2000c005000e091c12980030026000413a8010800300140038253048e000c0098001002347e4171906b049e453a003c0032f6d00061a48253048e001c234804d072601c4002800304da005400d8025039a00440158975062e54a4224806f000213cc11480290ede1c641c9806f07c60f24224842908d2013400280030242035c3f682bd00a200bc00b8e7511464a72015c253048e0014001831d2a2e00ac9a486e514d61384014802f002e38e2017c0030026277a00bc005000600f40388017049e39b2015c00d05f600a420d81b1059e59e2014c0031b5100460088006804b2cfc129812b0d1a03e4375964b14d5006e038836708564ed45f1856f063900561298247002a0d8c0018007024a01341c98005002600ac03583e300364ea4371868d159603ea00dc003002611244ef8e3931e6373a00ac007024a0da40389615001e01341c98013023e00ac00884490fda0f8c0f488bf016207c2008c39300d5001e0028003007a01c40098e9705ae418482e82b71f9a3cc46df903b226a24e420e8ff480070044003802508da14dc00280150006002c01480e72352402c10582c323f22f848af806d22c5000e0088007004a14dc025800305ca0c5c18a9601001e053c1128dea800700940088007002a14dc23695792e7200bc18e866b0c92006c18f82470bde09e40258005001609bc5ae83070dda14ec2ac806d00620b0c82c82c30026147c01f8569112e212400180330f0a3a547098e7c807f004c100403180263b848fc88cb291d00be29b831b04de0692012c005002a074c00a8011000e002c1238067005d005613a8007800e0044004801308da001400580250052005480591a90cda0b0c0f68030802b0094003801108da0014005801523f20b0c82c4015800e0054008802508da091c0028039802600e477082c31d2100e6002824f005b3f6c161908c802b001c0088537004a17bc004827d005a5804324869b0ce20c5cabc90d106760994190892503c60052016c0130022001c23692bb0012009472e87770e9a43d412384670c3600b416680eb007100b600880132e720c74074815100b2044c7ec8dbf1d1d00960098011000e11b495d8005001609dc06d826d007e0094022804f041600b4ae4836901d206bc02982bf022646dc7bb874b0eea4c5a029c00b20b1013e0098ecf057e3a4a016c00b000a09dc18f802d057e46c2022d1a9057e414a012c011000e11b413b826d000a00fc1f3800b01b664049c7801304b224cc32483492576147c72e87710e3a011412188ff001a040437c804f0c2200947679639057e24e474540259cba1dc438e87771046002c0098259046e192410583dd004a225c258856b01a214f416c813b302d013e0028049a3520afc82840458026004423692bb000a39743b8871d0ede1e1428f95792e720c7c00d80450c220124ace963880930f7444b853b048901168d482bf1fce3d04abb9054807f001c00883e70bde119c9ab853708da192413682770016) (q (ReplayFast.packedGroup 4 0x147c00185210fce1bd40b8800f01ee463a007c3e31319001e000801300160964afc87710e3a1ddc39a876f0e3200cc28f8005001e012437a8006801f0ab415a900a800f000c0028007131a0f8c4cb400780063fcc15f91008003091c1298005000e000400b800f00ce0052007c0050006003c033911a801f00140088067001e001200bc2750003001c123825300e2001400180130002005c77082b11d81005e03880050006005c8fc82b100333d9c894841f22ad005e002801100e2000c6df801720ee0ac47a6841f211d005e002800300320ac483640118006004cb9083db07ba0ac48924001800e01c4009884b04a6001c00080711e690006129800700e2004c67f97e104621ddc3ee887f04a601c400382470002004400b8dbf212d005ebf0801302e6239cb16876f002e006c20f8ef28037006c404800300260f5c7588e9b0a821074774846b1dda0e242f38d4b1ab612cc6dc8ea48037004c20f8eee802f5f841e4801311ce58b43b792eb0f0a1c7c5478173000a005c00d83d92132015c00191291012004c67f841d242e10bc23592291bc655ac6a5809508f612cc1df401b80265a0c47340178006004c1ee83db224a42546b1828d04da0172008c071000a000c0098011002e006c20f80288037000c009868480230044002801b0026) (ReplayFast.packedGroup 3 0x96400b8011001209d467f8e5d0ee21c74136801b0c922774a46856b112e14ec00e93cb00860f7a00ec003131a027c2d491328037001400080070ab6004c12c80170022002413a80030246006c2f493290486007444a8880803b00142ad8017001200dc4d5401bab3a0fec8a640178006004c1e4898d027d0056001801d029a107c3f24011800a00040038275000603cc091400ba3f20aec1589108800f0014001800b0002001c013846d000614848dc400f800646a415d82ad222d001e00080050006004c0038ecf235e0ab415f846d1cfd001e00380010026002c12c800508da57e43b8871d0eee1cd43b787190066))) (q (ReplayFast.packedGroup 2 0xac41568d06801b00cc009855b04b257e43b787190eee1cd428f87710e3a1bd43ba87b7002e0034001801b0576196c0b0986b223a444404185c9055e567416683128037000c42b90fe802300240008013000a000c13a80111d9e0ab47604011800a0004003827500220ab40914011800a0004003855b0026) (q (ReplayFast.packedGroup 1 0x1c96280230015001e0028001001a0024003800304ea0054011974b055a0062006c007000200140088009001a004c77082bb1d9d00360078013001a) (ReplayFast.packedGroup 0 0x40028003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39047 : (runProg 6 (evenMask 217) (s39047,get4 s39047 0) p39047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h38 h40 h46 h82 h84 h86 h88 h90 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s39047 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3682,Z7106,(R u1 Z3 1)⟩,⟨(R u79 Z751 79),(R Z4739 u72 72),Z7731,(R u79 Z751 79)⟩,⟨Z1871,(R (R Z5538 u90 90) u96 96),Z1871,Z1871⟩,⟨Z2972,(R (R Z6587 u46 46) u110 110),Z2972,Z2972⟩⟩,⟨⟨(R Z165 u20 20),Z3875,(R (R Z7339 u46 46) u110 110),(R Z165 u20 20)⟩,⟨Z1142,(R (R Z4901 u72 72) u120 120),(R (R Z7818 u40 40) u108 108),Z1142⟩,⟨Z2211,(R Z5731 u96 96),Z2211,Z2211⟩,⟨(R Z3123 u108 108),Z6736,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4148 u96 96),Z7569,(R u65 Z446 65)⟩,⟨Z1398,(R Z5054 u120 120),Z1398,Z1398⟩,⟨(R u113 Z2529 113),(R Z6011 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3268 63),Z6854,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z614 u108 108),Z4508,Z7651,(R Z614 u108 108)⟩,⟨(R Z1631 u24 24),(R (R (R Z5428 u87 87) u90 90) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2705 49),(R (R Z6334 u46 46) u110 110),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3505,(R (R Z6988 u46 46) u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3729,Z7127,(R u65 Z28 65)⟩,⟨(R u79 Z788 79),(R (R Z4765 u72 72) u120 120),(R (R (R Z7750 u40 40) u46 46) u110 110),(R u79 Z788 79)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R Z5574 u90 90) u120 120),(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨(R Z3013 u90 90),(R Z6642 u40 40),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3963 u120 120),(R Z7365 u108 108),(R u1 Z213 1)⟩,⟨Z1280,(R Z4956 u87 87),Z7840,Z1280⟩,⟨Z2259,(R Z5776 u120 120),Z2259,Z2259⟩,⟨Z3175,(R (R Z6775 u46 46) u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4327 u87 87) u96 96),Z7588,(R u106 Z492 106)⟩,⟨Z1452,(R Z5103 u90 90),Z1452,Z1452⟩,⟨(R u49 Z2546 49),Z6070,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,(R Z6876 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z647 79),(R Z4548 u96 96),(R Z7671 u40 40),(R u79 Z647 79)⟩,⟨Z1765,(R (R Z5454 u87 87) u96 96),Z1765,Z1765⟩,⟨(R u38 Z2756 38),(R (R Z6434 u46 46) u110 110),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3559,Z7010,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3767,Z7150,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u84 Z951 84),(R (R Z4814 u72 72) u90 90),(R Z7771 u108 108),(R u84 Z951 84)⟩,⟨Z2028,(R (R Z5605 u96 96) u120 120),Z2028,Z2028⟩,⟨(R u127 Z3061 127),(R Z6679 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u38 Z260 38),(R Z4042 u72 72),(R (R Z7392 u46 46) u110 110),(R u38 Z260 38)⟩,⟨(R u18 Z1303 18),(R Z4978 u90 90),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z2344 u110 110),Z5856,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3221,Z6816,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z544 79),(R Z4382 u90 90),(R Z7615 u40 40),(R u79 Z544 79)⟩,⟨Z1495,Z5136,Z1495,Z1495⟩,⟨(R u49 Z2598 49),Z6127,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3397,(R Z6896 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R Z696 u46 46),Z4646,Z7691,(R Z696 u46 46)⟩,⟨Z1813,(R Z5487 u87 87),Z1813,Z1813⟩,⟨(R u127 Z2846 127),Z6483,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3595,(R (R Z7032 u46 46) u110 110),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3832,Z7171,(R u65 Z116 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z4851 u72 72) u96 96),Z7794,(R (R Z1046 u17 17) u22 22)⟩,⟨(R u106 Z2115 106),(R Z5661 u96 96),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3094,Z6715,Z3094,Z3094⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4098,(R Z7446 u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1366,(R Z5010 u96 96),Z1366,Z1366⟩,⟨(R (R Z2501 u108 108) u110 110),Z5971,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨(R u63 Z3247 63),(R (R Z6835 u46 46) u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z585,Z4450,Z7635,Z585⟩,⟨(R u86 Z1534 86),Z5179,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2664,Z6159,Z2664,Z2664⟩,⟨Z3456,Z6961,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z727 15),Z4708,Z7711,(R u15 Z727 15)⟩,⟨(R Z1843 u40 40),(R Z5511 u90 90),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2927 49),Z6547,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3642,Z7070,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3697,(R Z7113 u108 108),(R u1 Z11 1)⟩,⟨Z758,(R Z4746 u72 72),(R (R Z7737 u46 46) u110 110),Z758⟩,⟨Z1911,(R Z5543 u90 90),Z1911,Z1911⟩,⟨(R Z2986 u42 42),(R Z6603 u40 40),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u84 Z177 84),Z3879,(R Z7346 u40 40),(R u84 Z177 84)⟩,⟨Z1155,Z4909,(R (R Z7824 u40 40) u108 108),Z1155⟩,⟨Z2235,(R Z5742 u96 96),Z2235,Z2235⟩,⟨(R u63 Z3127 63),Z6740,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4168,Z7575,(R u65 Z452 65)⟩,⟨Z1406,(R Z5089 u87 87),Z1406,Z1406⟩,⟨(R u113 Z2533 113),Z6019,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3272 63),Z6861,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z618,(R Z4516 u96 96),(R (R Z7656 u46 46) u110 110),Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5439 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),Z6402,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3521,(R Z6994 u40 40),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,Z7131,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4800 u72 72) u87 87),Z7756,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,(R Z5579 u90 90),Z1977,Z1977⟩,⟨(R u63 Z3025 63),(R Z6650 u40 40),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3990 u72 72) u87 87),(R Z7372 u108 108),(R u65 Z227 65)⟩,⟨(R Z1286 u90 90),(R (R Z4963 u87 87) u120 120),(R Z7846 u108 108),(R Z1286 u90 90)⟩,⟨(R Z2263 u42 42),Z5782,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z3198 u46 46),(R Z6788 u108 108),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4350 u87 87),Z7594,(R u106 Z503 106)⟩,⟨Z1465,(R Z5109 u90 90),Z1465,Z1465⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z6086 u46 46) u110 110),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3328,(R (R Z6880 u46 46) u110 110),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z658 79),Z4574,(R (R (R Z7678 u46 46) u108 108) u110 110),(R u79 Z658 79)⟩,⟨Z1788,(R (R Z5460 u87 87) u96 96),Z1788,Z1788⟩,⟨(R u38 Z2767 38),Z6450,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3569,(R (R Z7017 u40 40) u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,(R Z7156 u40 40),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4820 u72 72) u90 90),(R (R (R Z7778 u40 40) u46 46) u110 110),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),Z5615,(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨Z3071,(R (R Z6689 u46 46) u110 110),Z3071,Z3071⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4064 u87 87),Z7412,(R (R Z295 u72 72) u102 102)⟩,⟨(R u18 Z1308 18),Z4986,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5860 u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3227 u110 110),Z6820,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4406 u90 90),(R (R (R Z7623 u46 46) u108 108) u110 110),(R u79 Z555 79)⟩,⟨Z1500,(R Z5142 u96 96),Z1500,Z1500⟩,⟨(R u113 Z2622 113),Z6135,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3413,Z6919,Z3413,Z3413⟩⟩,⟨⟨Z705,Z4680,Z7695,Z705⟩,⟨Z1818,(R Z5498 u87 87),Z1818,Z1818⟩,⟨Z2870,(R Z6506 u40 40),Z2870,Z2870⟩,⟨Z3614,Z7036,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3848,Z7320,(R u65 Z127 65)⟩,⟨Z1069,(R (R (R Z4856 u72 72) u96 96) u120 120),(R Z7801 u40 40),Z1069⟩,⟨(R u106 Z2171 106),Z5694,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3099,Z6721,Z3099,Z3099⟩⟩,⟨⟨Z406,Z4106,Z7452,Z406⟩,⟨Z1376,(R Z5018 u120 120),Z1376,Z1376⟩,⟨(R u49 Z2509 49),Z5983,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),Z6840,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z589,Z4464,(R (R Z7639 u46 46) u110 110),Z589⟩,⟨(R (R Z1549 u90 90) u96 96),Z5189,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2671 u20 20),Z6251,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3464,Z6971,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z734 15),Z4716,(R Z7715 u40 40),(R u15 Z734 15)⟩,⟨Z1850,(R Z5520 u90 90),Z1850,Z1850⟩,⟨(R u113 Z2940 113),(R (R Z6555 u46 46) u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3649,(R (R Z7078 u46 46) u110 110),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,Z7117,(R u65 Z20 65)⟩,⟨(R u15 Z762 15),(R Z4750 u72 72),Z7742,(R u15 Z762 15)⟩,⟨(R Z1919 u102 102),(R (R Z5548 u90 90) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2990 u42 42),Z6619,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u84 Z187 84),Z3883,Z7352,(R u84 Z187 84)⟩,⟨Z1239,Z4917,(R (R (R Z7828 u40 40) u46 46) u110 110),Z1239⟩,⟨(R Z2240 u108 108),(R Z5748 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3152 127),(R (R Z6744 u46 46) u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z471,(R Z4178 u120 120),Z7579,Z471⟩,⟨(R Z1418 u20 20),(R Z5094 u87 87),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2537 113),Z6030,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3293 127),(R (R (R Z6865 u40 40) u46 46) u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4532 u96 96),(R Z7660 u40 40),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5443 u87 87) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),Z6411,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3536,Z6998,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,Z7135,(R u1 Z37 1)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R Z4805 u72 72) u87 87),(R Z7760 u108 108),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z2006,(R (R Z5584 u90 90) u120 120),Z2006,Z2006⟩,⟨(R u63 Z3036 63),(R (R Z6659 u46 46) u110 110),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4006 u72 72) u96 96),(R (R (R Z7379 u40 40) u46 46) u110 110),(R u65 Z238 65)⟩,⟨(R u18 Z1293 18),(R Z4967 u90 90),(R (R Z7850 u46 46) u110 110),(R u18 Z1293 18)⟩,⟨(R Z2268 u42 42),(R Z5786 u120 120),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3202 u46 46),Z6808,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4358 u87 87) u120 120),Z7602,(R u15 Z517 15)⟩,⟨Z1471,(R Z5114 u90 90),Z1471,Z1471⟩,⟨(R u113 Z2570 113),Z6098,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3352,Z6888,Z3352,Z3352⟩⟩,⟨⟨Z676,Z4582,(R (R Z7682 u46 46) u110 110),Z676⟩,⟨Z1797,(R Z5465 u87 87),Z1797,Z1797⟩,⟨(R (R Z2800 u102 102) u120 120),Z6459,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3578,(R Z7021 u40 40),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z88,Z3813,(R (R (R Z7163 u46 46) u108 108) u110 110),Z88⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z4824 u72 72) u90 90),(R (R Z7783 u46 46) u110 110),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2102,Z5648,Z2102,Z2102⟩,⟨Z3083,(R (R Z6695 u46 46) u110 110),Z3083,Z3083⟩⟩,⟨⟨(R u15 Z308 15),Z4071,Z7426,(R u15 Z308 15)⟩,⟨Z1349,(R Z4991 u96 96),Z1349,Z1349⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5869 u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3233 63),Z6826,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z565,(R Z4415 u90 90),(R (R Z7627 u46 46) u110 110),Z565⟩,⟨Z1506,(R Z5147 u96 96),Z1506,Z1506⟩,⟨(R u113 Z2633 113),(R Z6143 u40 40),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3434,Z6923,Z3434,Z3434⟩⟩,⟨⟨Z714,Z4690,(R Z7700 u108 108),Z714⟩,⟨Z1826,(R (R Z5503 u87 87) u120 120),Z1826,Z1826⟩,⟨(R (R Z2883 u24 24) u40 40),Z6523,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3618,Z7058,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z139,Z3861,(R Z7325 u40 40),Z139⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4865 u72 72) u120 120),(R (R (R Z7808 u46 46) u108 108) u110 110),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R Z5711 u96 96),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨Z3110,(R Z6726 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u1 Z415 1),Z4116,(R (R (R Z7479 u46 46) u108 108) u110 110),(R u1 Z415 1)⟩,⟨Z1388,Z5043,Z1388,Z1388⟩,⟨(R u49 Z2516 49),Z5994,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3257 127),(R (R Z6844 u46 46) u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z594,(R Z4472 u96 96),Z7643,Z594⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5418 u87 87) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u84 Z2682 84),(R (R Z6279 u46 46) u110 110),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3489,Z6976,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z742 79),(R Z4724 u120 120),(R (R (R Z7723 u46 46) u108 108) u110 110),(R u79 Z742 79)⟩,⟨Z1857,(R Z5528 u90 90),Z1857,Z1857⟩,⟨(R u113 Z2952 113),Z6563,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3661,Z7097,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R Z7121 u40 40),(R u65 Z24 65)⟩,⟨(R u15 Z766 15),(R (R Z4757 u72 72) u96 96),Z7746,(R u15 Z766 15)⟩,⟨(R u38 Z1930 38),(R (R Z5563 u90 90) u120 120),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u106 Z2997 106),(R (R Z6635 u40 40) u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z200 1),(R Z3895 u72 72),Z7359,(R u1 Z200 1)⟩,⟨(R Z1260 u17 17),(R (R Z4952 u87 87) u90 90),(R Z7832 u40 40),(R Z1260 u17 17)⟩,⟨Z2249,(R Z5752 u96 96),Z2249,Z2249⟩,⟨(R u127 Z3163 127),Z6766,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4314 u87 87) u90 90),(R (R Z7584 u46 46) u110 110),(R Z484 u42 42)⟩,⟨Z1430,(R (R Z5099 u87 87) u120 120),Z1430,Z1430⟩,⟨(R u49 Z2542 49),Z6058,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,(R (R Z6870 u46 46) u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z634 15),(R Z4540 u96 96),(R Z7667 u40 40),(R u15 Z634 15)⟩,⟨(R u106 Z1753 106),(R Z5450 u87 87),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2745 113),(R Z6423 u40 40),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3543,(R (R Z7005 u46 46) u110 110),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3762,Z7142,(R u18 (R u1 Z41 1) 18)⟩,⟨Z934,(R (R (R Z4810 u72 72) u87 87) u120 120),(R (R Z7764 u46 46) u110 110),Z934⟩,⟨Z2015,(R Z5600 u96 96),Z2015,Z2015⟩,⟨(R u127 Z3050 127),Z6670,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z249,(R Z4026 u72 72),(R (R (R Z7388 u46 46) u108 108) u110 110),Z249⟩,⟨Z1298,(R Z4973 u90 90),Z1298,Z1298⟩,⟨(R Z2318 u46 46),(R Z5835 u120 120),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3212,Z6812,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z530 15),(R Z4370 u90 90),Z7609,(R u15 Z530 15)⟩,⟨Z1490,(R Z5127 u96 96),Z1490,Z1490⟩,⟨(R Z2593 u82 82),Z6119,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3392,Z6892,Z3392,Z3392⟩⟩,⟨⟨Z692,Z4630,Z7686,Z692⟩,⟨Z1801,(R Z5471 u87 87),Z1801,Z1801⟩,⟨(R u63 Z2814 63),(R Z6474 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3589,(R Z7028 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3828,(R (R Z7167 u46 46) u110 110),(R u1 Z92 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z4838 u72 72) u96 96),(R Z7790 u108 108),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R Z2108 u42 42),(R Z5655 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3090,Z6703,Z3090,Z3090⟩⟩,⟨⟨(R u79 Z344 79),(R Z4078 u96 96),(R Z7439 u108 108),(R u79 Z344 79)⟩,⟨Z1356,(R Z5006 u96 96),Z1356,Z1356⟩,⟨(R Z2477 u46 46),Z5954,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u63 Z3238 63),Z6830,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z579,Z4422,Z7631,Z579⟩,⟨Z1513,Z5155,Z1513,Z1513⟩,⟨Z2645,(R Z6151 u108 108),Z2645,Z2645⟩,⟨Z3451,Z6931,Z3451,Z3451⟩⟩,⟨⟨(R Z721 u110 110),(R Z4698 u120 120),(R Z7707 u108 108),(R Z721 u110 110)⟩,⟨Z1833,(R (R Z5507 u87 87) u120 120),Z1833,Z1833⟩,⟨(R u49 Z2914 49),Z6538,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3633,(R Z7063 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z159,Z3866,Z7331,Z159⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4890 u72 72),(R (R Z7812 u46 46) u110 110),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R Z5715 u96 96),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨Z3119,Z6730,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z434 65),(R Z4134 u90 90),(R (R Z7485 u46 46) u110 110),(R u65 Z434 65)⟩,⟨Z1393,Z5049,Z1393,Z1393⟩,⟨(R u113 Z2525 113),(R Z6002 u40 40),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,(R Z6849 u40 40),Z3264,Z3264⟩⟩,⟨⟨Z605,Z4498,(R Z7647 u108 108),Z605⟩,⟨(R Z1627 u24 24),(R (R Z5423 u87 87) u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u84 Z2689 84),Z6310,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3496,Z6980,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z747 79),(R Z4733 u72 72),(R (R Z7727 u46 46) u110 110),(R u79 Z747 79)⟩,⟨(R Z1866 u108 108),(R (R Z5532 u90 90) u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2958 113),(R Z6575 u40 40),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3671,(R Z7102 u108 108),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3684,Z7107,(R u1 Z4 1)⟩,⟨(R u79 Z752 79),(R (R Z4740 u72 72) u96 96),Z7733,(R u79 Z752 79)⟩,⟨(R u38 Z1873 38),(R (R (R Z5539 u90 90) u96 96) u120 120),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2978,Z6590,Z2978,Z2978⟩⟩,⟨⟨(R Z167 u20 20),Z3876,Z7342,(R Z167 u20 20)⟩,⟨(R Z1150 u24 24),(R Z4906 u87 87),(R (R (R Z7819 u40 40) u46 46) u110 110),(R Z1150 u24 24)⟩,⟨Z2212,(R Z5738 u96 96),Z2212,Z2212⟩,⟨Z3124,Z6737,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),Z4150,(R Z7571 u40 40),(R u65 Z447 65)⟩,⟨Z1400,(R Z5055 u120 120),Z1400,Z1400⟩,⟨(R u113 Z2530 113),(R (R Z6014 u46 46) u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),Z6855,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z615 u108 108),Z4510,Z7652,(R Z615 u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5429 u87 87) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),(R (R Z6335 u46 46) u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3506,Z6989,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3730,Z7128,(R u65 Z29 65)⟩,⟨(R u79 Z791 79),(R Z4766 u72 72),(R Z7751 u40 40),(R u79 Z791 79)⟩,⟨(R (R (R u38 Z1946 38) u40 40) u46 46),(R Z5576 u90 90),(R (R (R u38 Z1946 38) u40 40) u46 46),(R (R (R u38 Z1946 38) u40 40) u46 46)⟩,⟨Z3018,(R Z6643 u40 40),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z221 65),Z3967,(R (R Z7366 u46 46) u110 110),(R u65 Z221 65)⟩,⟨(R Z1282 u90 90),(R Z4958 u87 87),(R (R (R Z7843 u46 46) u108 108) u110 110),(R Z1282 u90 90)⟩,⟨Z2260,Z5777,Z2260,Z2260⟩,⟨Z3177,Z6782,Z3177,Z3177⟩⟩,⟨⟨Z496,(R (R Z4328 u87 87) u96 96),(R Z7590 u40 40),Z496⟩,⟨Z1455,(R (R Z5104 u90 90) u96 96),Z1455,Z1455⟩,⟨(R u49 Z2547 49),(R Z6074 u40 40),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,(R Z6877 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z648 79),(R Z4550 u96 96),(R Z7672 u40 40),(R u79 Z648 79)⟩,⟨Z1770,(R (R Z5456 u87 87) u96 96),Z1770,Z1770⟩,⟨(R u38 Z2761 38),Z6438,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3560,(R Z7011 u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R (R Z7153 u40 40) u108 108),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),(R (R (R Z4815 u72 72) u90 90) u96 96),(R (R Z7772 u46 46) u110 110),(R u84 Z952 84)⟩,⟨Z2029,(R Z5606 u96 96),Z2029,Z2029⟩,⟨(R u127 Z3062 127),(R Z6681 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4046 u72 72),Z7396,(R u38 Z262 38)⟩,⟨(R u18 Z1305 18),(R Z4980 u96 96),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R Z2345 u110 110),(R Z5857 u120 120),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3224 u110 110),Z6817,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4398 u90 90),(R Z7617 u40 40),(R u79 Z545 79)⟩,⟨Z1496,Z5137,Z1496,Z1496⟩,⟨(R u49 Z2609 49),Z6130,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3399,(R (R Z6897 u46 46) u110 110),Z3399,Z3399⟩⟩,⟨⟨(R Z697 u46 46),Z4674,(R Z7692 u108 108),(R Z697 u46 46)⟩,⟨Z1814,(R Z5495 u87 87),Z1814,Z1814⟩,⟨(R u127 Z2849 127),Z6487,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3596,(R (R Z7033 u46 46) u110 110),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3842,Z7172,(R u65 Z117 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z4853 u72 72) u96 96),Z7795,(R (R Z1048 u17 17) u22 22)⟩,⟨(R u106 Z2116 106),(R Z5662 u96 96),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3095,Z6718,Z3095,Z3095⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4100,Z7447,(R (R Z377 u24 24) u40 40)⟩,⟨Z1369,(R Z5011 u96 96),Z1369,Z1369⟩,⟨(R (R Z2502 u108 108) u110 110),Z5978,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨(R u127 Z3248 127),Z6836,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z586,Z4456,(R Z7636 u40 40),Z586⟩,⟨(R u86 Z1535 86),Z5181,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2668,Z6162,Z2668,Z2668⟩,⟨Z3458,(R Z6966 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z728 15),(R Z4710 u120 120),(R Z7712 u40 40),(R u15 Z728 15)⟩,⟨Z1845,(R Z5517 u90 90),Z1845,Z1845⟩,⟨(R u49 Z2929 49),(R Z6550 u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3644,Z7071,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3699,(R (R Z7114 u46 46) u110 110),(R u1 Z12 1)⟩,⟨(R u15 Z759 15),(R Z4747 u72 72),Z7738,(R u15 Z759 15)⟩,⟨Z1913,(R Z5545 u90 90),Z1913,Z1913⟩,⟨Z2987,Z6606,Z2987,Z2987⟩⟩,⟨⟨(R u84 Z181 84),Z3880,(R Z7348 u108 108),(R u84 Z181 84)⟩,⟨Z1235,(R Z4910 u96 96),(R (R Z7825 u40 40) u108 108),Z1235⟩,⟨(R Z2236 u108 108),(R Z5743 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3128 63),(R Z6741 u40 40),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z459,Z4170,Z7576,Z459⟩,⟨Z1407,(R Z5090 u87 87),Z1407,Z1407⟩,⟨(R u113 Z2534 113),Z6022,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),Z6862,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4522 u96 96),Z7657,(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5440 u87 87) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),Z6406,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3522,Z6995,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R Z7132 u108 108),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4801 u72 72) u87 87),Z7757,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2001 u40 40),(R (R Z5581 u90 90) u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3030 63),(R Z6654 u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3994 u72 72) u90 90),Z7376,(R u65 Z232 65)⟩,⟨Z1287,(R Z4964 u87 87),(R Z7847 u108 108),Z1287⟩,⟨(R Z2264 u42 42),(R Z5783 u120 120),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3199,Z6792,Z3199,Z3199⟩⟩,⟨⟨(R Z506 u90 90),(R Z4354 u87 87),Z7596,(R Z506 u90 90)⟩,⟨Z1467,(R Z5111 u90 90),Z1467,Z1467⟩,⟨(R u49 (R u18 Z2551 18) 49),(R (R Z6087 u46 46) u110 110),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3335,Z6881,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z659 79),Z4576,(R Z7679 u108 108),(R u79 Z659 79)⟩,⟨Z1789,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1789,Z1789⟩,⟨(R Z2775 u22 22),Z6451,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3572,(R (R (R Z7018 u40 40) u46 46) u110 110),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R Z7157 u40 40),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4821 u72 72) u90 90),(R Z7779 u40 40),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R (R Z2081 u72 72) u120 120),Z5616,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨Z3073,(R (R Z6690 u46 46) u110 110),Z3073,Z3073⟩⟩,⟨⟨Z300,(R Z4066 u90 90),Z7420,Z300⟩,⟨Z1311,Z4987,Z1311,Z1311⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5861 u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3228 u110 110),(R Z6822 u40 40),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4408 u90 90),(R Z7624 u108 108),(R u79 Z556 79)⟩,⟨Z1501,(R Z5144 u96 96),Z1501,Z1501⟩,⟨(R u113 Z2623 113),Z6138,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3417,Z6920,Z3417,Z3417⟩⟩,⟨⟨Z708,(R Z4682 u120 120),Z7696,Z708⟩,⟨Z1820,(R Z5499 u87 87),Z1820,Z1820⟩,⟨(R Z2880 u40 40),(R Z6514 u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3615,Z7053,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3849,Z7321,(R u65 Z128 65)⟩,⟨(R Z1075 u87 87),(R (R Z4857 u72 72) u96 96),(R Z7802 u40 40),(R Z1075 u87 87)⟩,⟨(R u106 Z2172 106),Z5704,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3101,Z6722,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z408 1),Z4108,(R (R Z7469 u40 40) u108 108),(R u1 Z408 1)⟩,⟨Z1381,Z5019,Z1381,Z1381⟩,⟨(R u49 Z2511 49),Z5986,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3253 127),(R Z6841 u40 40),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z590,Z4466,Z7640,Z590⟩,⟨Z1553,(R Z5190 u120 120),Z1553,Z1553⟩,⟨(R Z2672 u20 20),Z6255,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3465,Z6972,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z735 15),Z4718,(R Z7716 u40 40),(R u15 Z735 15)⟩,⟨Z1851,(R (R Z5521 u90 90) u96 96),Z1851,Z1851⟩,⟨(R u113 Z2943 113),Z6558,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3651,Z7079,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,Z7118,(R u65 Z21 65)⟩,⟨(R u15 Z763 15),(R (R Z4753 u72 72) u87 87),(R Z7743 u108 108),(R u15 Z763 15)⟩,⟨(R Z1920 u102 102),(R Z5549 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2991 u42 42),Z6622,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z189 u72 72),Z3884,(R Z7355 u40 40),(R Z189 u72 72)⟩,⟨Z1245,(R Z4918 u120 120),(R (R (R Z7829 u40 40) u46 46) u110 110),Z1245⟩,⟨Z2241,(R Z5749 u96 96),Z2241,Z2241⟩,⟨(R u127 Z3153 127),Z6745,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4182,Z7580,(R Z481 u42 42)⟩,⟨(R Z1419 u20 20),(R Z5096 u87 87),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u113 Z2538 113),Z6042,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3296 127),(R Z6866 u40 40),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4534 u96 96),(R Z7662 u108 108),(R u15 Z630 15)⟩,⟨Z1712,(R Z5444 u87 87),Z1712,Z1712⟩,⟨(R u113 Z2739 113),Z6414,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3539,Z7000,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3759,Z7136,(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R Z4807 u72 72) u87 87),(R Z7761 u108 108),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z2007,(R (R Z5585 u90 90) u120 120),Z2007,Z2007⟩,⟨(R u63 Z3037 63),Z6662,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4008 u72 72) u96 96),(R Z7380 u40 40),(R u65 Z239 65)⟩,⟨Z1294,(R (R Z4968 u90 90) u96 96),(R (R Z7851 u46 46) u110 110),Z1294⟩,⟨Z2295,(R Z5787 u120 120),Z2295,Z2295⟩,⟨(R Z3203 u46 46),Z6809,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4362 u87 87),Z7603,(R u15 Z518 15)⟩,⟨Z1478,(R Z5116 u96 96),Z1478,Z1478⟩,⟨(R u113 Z2572 113),Z6107,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3355,Z6889,Z3355,Z3355⟩⟩,⟨⟨Z677,Z4584,(R (R Z7683 u46 46) u110 110),Z677⟩,⟨Z1798,(R Z5467 u87 87),Z1798,Z1798⟩,⟨Z2806,(R Z6466 u40 40),Z2806,Z2806⟩,⟨Z3579,(R (R Z7023 u46 46) u110 110),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R Z7164 u108 108),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z4825 u72 72) u90 90),(R (R (R Z7787 u46 46) u108 108) u110 110),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2104 u42 42),(R Z5650 u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3085,(R (R Z6698 u46 46) u110 110),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z309 15),Z4072,Z7432,(R u15 Z309 15)⟩,⟨Z1350,Z5001,Z1350,Z1350⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5871,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3234 63),Z6827,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z569,(R Z4416 u90 90),(R (R Z7628 u46 46) u110 110),Z569⟩,⟨Z1507,Z5151,Z1507,Z1507⟩,⟨(R u113 Z2634 113),Z6146,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3437,(R Z6925 u40 40),Z3437,Z3437⟩⟩,⟨⟨Z718,Z4692,(R (R Z7701 u46 46) u110 110),Z718⟩,⟨Z1827,(R Z5504 u87 87),Z1827,Z1827⟩,⟨(R (R Z2884 u24 24) u40 40),Z6531,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3619,Z7059,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z3862,(R Z7327 u108 108),Z141⟩,⟨(R u86 Z1110 86),(R Z4866 u72 72),(R Z7809 u108 108),(R u86 Z1110 86)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z5712 u96 96),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨Z3112,(R (R Z6727 u46 46) u110 110),Z3112,Z3112⟩⟩,⟨⟨(R u1 Z424 1),Z4118,(R Z7480 u108 108),(R u1 Z424 1)⟩,⟨Z1389,(R Z5044 u120 120),Z1389,Z1389⟩,⟨(R u49 Z2518 49),Z5995,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),Z6845,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z599,Z4482,Z7644,Z599⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5419 u87 87) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u84 Z2683 84),Z6283,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3491,(R Z6977 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z743 79),(R Z4726 u120 120),(R Z7724 u108 108),(R u79 Z743 79)⟩,⟨Z1860,(R (R Z5529 u90 90) u120 120),Z1860,Z1860⟩,⟨(R u113 Z2953 113),Z6566,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3665,Z7098,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,(R Z7123 u108 108),(R u65 Z25 65)⟩,⟨(R u15 Z767 15),(R Z4758 u72 72),Z7747,(R u15 Z767 15)⟩,⟨(R u38 Z1931 38),(R Z5564 u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u106 Z3003 106),(R (R (R Z6638 u40 40) u46 46) u110 110),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z201 1),Z3923,Z7360,(R u1 Z201 1)⟩,⟨Z1273,(R Z4953 u87 87),(R (R (R Z7833 u46 46) u108 108) u110 110),Z1273⟩,⟨Z2250,Z5767,Z2250,Z2250⟩,⟨(R u127 Z3164 127),Z6769,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4318 u87 87),Z7585,(R Z485 u42 42)⟩,⟨(R u84 Z1440 84),(R Z5100 u87 87),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2543 49),Z6062,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3319,Z6873,Z3319,Z3319⟩⟩,⟨⟨Z643,(R (R Z4542 u96 96) u120 120),(R (R Z7668 u40 40) u108 108),Z643⟩,⟨Z1754,(R (R Z5451 u87 87) u120 120),Z1754,Z1754⟩,⟨Z2750,Z6426,Z2750,Z2750⟩,⟨Z3553,Z7006,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,Z7144,(R u1 Z42 1)⟩,⟨Z935,(R (R Z4811 u72 72) u87 87),Z7766,Z935⟩,⟨Z2024,(R Z5602 u96 96),Z2024,Z2024⟩,⟨(R u127 Z3051 127),(R (R (R Z6674 u46 46) u108 108) u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4030 u72 72),(R Z7389 u108 108),(R u38 Z251 38)⟩,⟨(R u18 Z1299 18),(R Z4975 u90 90),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R Z2319 u46 46),Z5853,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3214,(R Z6813 u108 108),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z531 15),(R Z4374 u90 90),(R Z7612 u40 40),(R u15 Z531 15)⟩,⟨Z1491,Z5128,Z1491,Z1491⟩,⟨Z2594,Z6122,Z2594,Z2594⟩,⟨Z3393,Z6893,Z3393,Z3393⟩⟩,⟨⟨(R Z693 u46 46),Z4636,Z7687,(R Z693 u46 46)⟩,⟨Z1808,(R Z5472 u87 87),Z1808,Z1808⟩,⟨(R u63 Z2815 63),(R (R Z6477 u46 46) u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3591,(R Z7029 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R (R Z7168 u46 46) u110 110),(R u1 Z100 1)⟩,⟨Z1023,(R Z4843 u72 72),(R (R Z7791 u46 46) u110 110),Z1023⟩,⟨(R u106 Z2110 106),(R Z5657 u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3091,Z6706,Z3091,Z3091⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4080 u96 96),Z7441,(R (R Z349 u72 72) u87 87)⟩,⟨Z1361,(R Z5007 u96 96),Z1361,Z1361⟩,⟨(R (R Z2478 u40 40) u46 46),Z5958,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u63 Z3241 63),(R Z6832 u40 40),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z580,(R Z4426 u96 96),Z7632,Z580⟩,⟨Z1516,Z5156,Z1516,Z1516⟩,⟨Z2647,(R (R Z6154 u46 46) u110 110),Z2647,Z2647⟩,⟨Z3452,Z6933,Z3452,Z3452⟩⟩,⟨⟨(R Z722 u110 110),Z4702,(R (R Z7708 u46 46) u110 110),(R Z722 u110 110)⟩,⟨Z1834,(R Z5508 u87 87),Z1834,Z1834⟩,⟨(R u49 Z2917 49),Z6539,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3637,(R (R Z7064 u46 46) u110 110),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3868,Z7332,(R Z162 u20 20)⟩,⟨(R u86 Z1122 86),(R Z4892 u72 72),(R (R Z7813 u46 46) u110 110),(R u86 Z1122 86)⟩,⟨Z2189,(R Z5716 u96 96),Z2189,Z2189⟩,⟨(R Z3120 u108 108),Z6732,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z437 65),Z4138,Z7487,(R u65 Z437 65)⟩,⟨Z1394,(R Z5051 u120 120),Z1394,Z1394⟩,⟨(R u113 Z2526 113),(R Z6003 u40 40),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R Z6851 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z608,Z4500,(R (R Z7648 u46 46) u110 110),Z608⟩,⟨(R Z1628 u24 24),(R (R Z5425 u87 87) u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u84 Z2693 84),Z6311,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3498,Z6981,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4736 u72 72) u87 87),(R (R Z7728 u46 46) u110 110),(R u79 Z748 79)⟩,⟨(R Z1868 u108 108),(R (R Z5534 u90 90) u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2961,Z6579,Z2961,Z2961⟩,⟨Z3672,(R (R Z7103 u46 46) u110 110),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3686,Z7108,(R u1 Z5 1)⟩,⟨(R u79 Z754 79),(R Z4741 u72 72),(R Z7734 u40 40),(R u79 Z754 79)⟩,⟨(R u38 Z1879 38),(R (R Z5540 u90 90) u96 96),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2980,Z6591,Z2980,Z2980⟩⟩,⟨⟨(R u84 Z175 84),Z3877,Z7343,(R u84 Z175 84)⟩,⟨(R Z1153 u24 24),(R Z4907 u90 90),(R Z7822 u40 40),(R Z1153 u24 24)⟩,⟨Z2214,(R Z5739 u96 96),Z2214,Z2214⟩,⟨(R u63 Z3125 63),Z6738,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4152,(R Z7573 u108 108),(R u65 Z449 65)⟩,⟨Z1401,Z5056,Z1401,Z1401⟩,⟨(R u113 Z2531 113),(R (R Z6015 u46 46) u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),(R Z6858 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z616 u108 108),Z4512,(R Z7653 u40 40),(R Z616 u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5430 u87 87) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),Z6338,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3517,Z6991,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3732,Z7129,(R u65 Z30 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z4767 u72 72),(R Z7752 u40 40),(R (R Z810 u72 72) u96 96)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),(R Z5577 u90 90),(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨(R u63 Z3019 63),(R Z6646 u40 40),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3974 u72 72),Z7368,(R u65 Z225 65)⟩,⟨(R Z1283 u90 90),(R Z4960 u87 87),(R (R (R Z7844 u46 46) u108 108) u110 110),(R Z1283 u90 90)⟩,⟨Z2261,Z5778,Z2261,Z2261⟩,⟨Z3188,Z6783,Z3188,Z3188⟩⟩,⟨⟨(R u106 Z498 106),(R Z4330 u87 87),(R Z7592 u108 108),(R u106 Z498 106)⟩,⟨Z1456,(R Z5105 u90 90),Z1456,Z1456⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6078,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3326,(R (R Z6878 u46 46) u110 110),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z656 79),(R Z4552 u96 96),(R (R Z7674 u46 46) u110 110),(R u79 Z656 79)⟩,⟨Z1786,(R (R Z5458 u87 87) u96 96),Z1786,Z1786⟩,⟨Z2764,Z6439,Z2764,Z2764⟩,⟨Z3564,(R (R Z7012 u46 46) u110 110),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R (R (R Z7154 u40 40) u46 46) u110 110),(R u65 Z63 65)⟩,⟨(R Z969 u87 87),(R (R Z4816 u72 72) u90 90),Z7774,(R Z969 u87 87)⟩,⟨Z2061,(R Z5607 u96 96),Z2061,Z2061⟩,⟨(R u127 Z3063 127),(R Z6683 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4048 u72 72),Z7397,(R u86 Z281 86)⟩,⟨(R u18 Z1306 18),Z4981,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2347,Z5858,Z2347,Z2347⟩,⟨Z3225,Z6818,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z550 79),(R Z4400 u90 90),(R (R Z7619 u46 46) u110 110),(R u79 Z550 79)⟩,⟨Z1497,(R Z5138 u96 96),Z1497,Z1497⟩,⟨(R u49 Z2610 49),Z6131,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3403,Z6898,Z3403,Z3403⟩⟩,⟨⟨Z702,Z4676,(R (R Z7693 u46 46) u110 110),Z702⟩,⟨Z1815,(R (R Z5496 u87 87) u120 120),Z1815,Z1815⟩,⟨(R (R Z2855 u87 87) u120 120),Z6490,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3602,Z7034,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3843,Z7297,(R u65 Z118 65)⟩,⟨(R u86 Z1057 86),(R (R Z4854 u72 72) u96 96),(R (R Z7798 u40 40) u108 108),(R u86 Z1057 86)⟩,⟨Z2135,Z5670,Z2135,Z2135⟩,⟨Z3096,Z6719,Z3096,Z3096⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4102,(R Z7448 u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨Z1370,Z5015,Z1370,Z1370⟩,⟨(R (R Z2503 u108 108) u110 110),Z5979,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u127 Z3249 127),Z6838,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z587,(R Z4458 u120 120),Z7637,Z587⟩,⟨Z1536,(R Z5187 u120 120),Z1536,Z1536⟩,⟨(R Z2669 u20 20),Z6163,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3460,(R (R Z6967 u46 46) u110 110),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z731 15),(R Z4712 u120 120),(R (R Z7713 u40 40) u108 108),(R u15 Z731 15)⟩,⟨Z1847,(R (R Z5518 u90 90) u120 120),Z1847,Z1847⟩,⟨(R u49 Z2930 49),(R Z6551 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3645,Z7072,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3703,Z7115,(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z760 15),(R (R Z4748 u72 72) u120 120),Z7739,(R u15 Z760 15)⟩,⟨Z1917,(R Z5546 u90 90),Z1917,Z1917⟩,⟨(R Z2988 u42 42),(R (R Z6615 u46 46) u110 110),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z182,Z3881,(R (R Z7349 u46 46) u110 110),Z182⟩,⟨Z1236,Z4911,(R (R Z7826 u40 40) u108 108),Z1236⟩,⟨(R Z2237 u108 108),(R Z5746 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3140 63),Z6742,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z462,Z4174,Z7577,Z462⟩,⟨Z1410,(R (R Z5091 u87 87) u96 96),Z1410,Z1410⟩,⟨(R u113 Z2535 113),Z6023,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3274 63),(R Z6863 u40 40),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4524 u96 96),Z7658,(R u15 Z620 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5441 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),Z6407,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3524,(R Z6996 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3741,(R (R Z7133 u46 46) u110 110),Z35⟩,⟨(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),(R (R (R Z4802 u72 72) u87 87) u96 96),Z7758,(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22)⟩,⟨(R Z2002 u40 40),(R Z5582 u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3031 63),(R Z6655 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3998 u72 72),(R Z7377 u40 40),(R u65 Z233 65)⟩,⟨(R u18 Z1290 18),(R Z4965 u87 87),(R Z7848 u108 108),(R u18 Z1290 18)⟩,⟨(R Z2265 u42 42),Z5784,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R Z3200 u46 46),Z6806,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z512,(R Z4355 u87 87),(R Z7600 u108 108),Z512⟩,⟨Z1469,(R (R Z5112 u90 90) u120 120),Z1469,Z1469⟩,⟨(R u113 Z2568 113),Z6090,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3341,Z6882,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z660 79),(R Z4578 u120 120),(R Z7680 u108 108),(R u79 Z660 79)⟩,⟨Z1791,(R (R Z5462 u87 87) u96 96),Z1791,Z1791⟩,⟨(R u86 Z2788 86),Z6452,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3574,(R Z7019 u40 40),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R (R Z7159 u46 46) u110 110),(R u65 Z70 65)⟩,⟨(R u84 Z1004 84),(R (R Z4822 u72 72) u90 90),(R Z7780 u40 40),(R u84 Z1004 84)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),Z5630,(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨Z3079,(R (R Z6691 u46 46) u110 110),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z302 15),(R Z4068 u90 90),Z7423,(R u15 Z302 15)⟩,⟨Z1341,(R Z4988 u120 120),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5862,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3229 u110 110),(R Z6824 u108 108),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4410 u90 90) u120 120),(R Z7625 u108 108),(R u79 Z557 79)⟩,⟨Z1503,(R (R Z5145 u96 96) u120 120),Z1503,Z1503⟩,⟨(R u113 Z2624 113),Z6139,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3418,Z6921,Z3418,Z3418⟩⟩,⟨⟨Z709,Z4686,Z7697,Z709⟩,⟨Z1821,(R (R Z5500 u87 87) u120 120),Z1821,Z1821⟩,⟨(R Z2881 u24 24),(R (R Z6519 u46 46) u110 110),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3616,Z7055,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,Z7322,(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4858 u72 72) u96 96),(R (R Z7804 u46 46) u110 110),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u106 Z2182 106),(R Z5706 u120 120),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3106,Z6723,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z411 1),(R Z4110 u120 120),(R (R (R Z7470 u40 40) u46 46) u110 110),(R u1 Z411 1)⟩,⟨Z1382,Z5020,Z1382,Z1382⟩,⟨(R u49 Z2512 49),Z5990,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3254 127),Z6842,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z591,Z4468,Z7641,Z591⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5191 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2673 u20 20),(R Z6275 u108 108),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3467,Z6973,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z737 15),Z4720,(R Z7717 u40 40),(R u15 Z737 15)⟩,⟨Z1854,(R Z5522 u90 90),Z1854,Z1854⟩,⟨(R u113 Z2946 113),Z6559,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3654,Z7095,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,Z7119,(R u65 Z22 65)⟩,⟨(R u15 Z764 15),(R (R Z4754 u72 72) u90 90),(R (R Z7744 u46 46) u110 110),(R u15 Z764 15)⟩,⟨(R Z1922 u102 102),(R Z5550 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2992,Z6626,Z2992,Z2992⟩⟩,⟨⟨Z194,Z3885,(R Z7357 u108 108),Z194⟩,⟨Z1248,Z4919,(R Z7830 u40 40),Z1248⟩,⟨Z2247,(R (R Z5750 u96 96) u120 120),Z2247,Z2247⟩,⟨(R u127 Z3154 127),Z6746,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4184,(R Z7581 u40 40),(R Z482 u42 42)⟩,⟨(R u84 Z1428 84),(R Z5097 u87 87),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2540 113),Z6050,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z6867 u40 40),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4536 u96 96),(R (R Z7663 u46 46) u110 110),(R u15 Z631 15)⟩,⟨(R Z1736 u42 42),(R Z5446 u87 87),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2743 113),Z6418,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3540,Z7001,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R Z7140 u108 108),(R u1 Z39 1)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R Z4808 u72 72) u87 87),(R Z7762 u108 108),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z2009,(R Z5586 u90 90),Z2009,Z2009⟩,⟨(R u127 Z3045 127),Z6663,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z244,(R Z4010 u72 72),(R Z7381 u40 40),Z244⟩,⟨(R u18 Z1296 18),(R Z4969 u90 90),Z7852,(R u18 Z1296 18)⟩,⟨Z2314,Z5788,Z2314,Z2314⟩,⟨Z3208,Z6810,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z519 15),(R Z4364 u87 87),Z7604,(R u15 Z519 15)⟩,⟨Z1479,Z5125,Z1479,Z1479⟩,⟨(R u113 Z2573 113),Z6110,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3357,Z6890,Z3357,Z3357⟩⟩,⟨⟨Z682,Z4587,(R (R Z7684 u46 46) u110 110),Z682⟩,⟨Z1799,(R Z5469 u87 87),Z1799,Z1799⟩,⟨(R u63 Z2808 63),(R Z6467 u40 40),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3581,Z7025,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3826,(R Z7165 u108 108),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4827 u72 72) u96 96),(R Z7788 u108 108),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2105 u42 42),Z5652,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3086,(R (R Z6699 u46 46) u110 110),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z320 15),Z4075,Z7433,(R u15 Z320 15)⟩,⟨Z1351,(R Z5002 u96 96),Z1351,Z1351⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5872 u120 120),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3235 63),Z6828,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z573,(R Z4418 u90 90),(R (R Z7629 u46 46) u110 110),Z573⟩,⟨Z1510,Z5153,Z1510,Z1510⟩,⟨(R u113 Z2635 113),Z6147,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3439,Z6926,Z3439,Z3439⟩⟩,⟨⟨(R Z719 u110 110),Z4694,Z7702,(R Z719 u110 110)⟩,⟨Z1828,(R Z5505 u87 87),Z1828,Z1828⟩,⟨(R (R Z2885 u24 24) u40 40),Z6534,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3620,(R Z7061 u40 40),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z146,Z3863,Z7329,Z146⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4867 u72 72),(R Z7810 u108 108),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5713 u96 96),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3115,Z6728,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z426 1),Z4120,(R Z7482 u108 108),(R u1 Z426 1)⟩,⟨Z1390,Z5045,Z1390,Z1390⟩,⟨(R u49 Z2519 49),Z5998,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3261 127),Z6846,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z602,Z4492,(R Z7645 u40 40),Z602⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5420 u87 87) u90 90) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2687,Z6287,Z2687,Z2687⟩,⟨Z3493,(R (R Z6978 u46 46) u110 110),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z744 79),(R Z4728 u120 120),(R Z7725 u108 108),(R u79 Z744 79)⟩,⟨Z1863,(R Z5530 u90 90),Z1863,Z1863⟩,⟨(R u113 Z2955 113),Z6570,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3666,Z7099,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3725,(R (R Z7124 u46 46) u110 110),(R u65 Z26 65)⟩,⟨(R u15 Z768 15),(R Z4762 u72 72),(R Z7748 u40 40),(R u15 Z768 15)⟩,⟨(R u38 Z1934 38),(R Z5565 u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u106 Z3005 106),(R (R (R Z6639 u40 40) u46 46) u110 110),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z207 1),(R Z3931 u96 96),Z7361,(R u1 Z207 1)⟩,⟨Z1274,(R Z4954 u87 87),(R (R Z7837 u46 46) u110 110),Z1274⟩,⟨Z2251,Z5774,Z2251,Z2251⟩,⟨(R u127 Z3165 127),Z6770,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z486,(R Z4322 u87 87),Z7586,Z486⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5101 u87 87),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u49 Z2544 49),Z6063,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3320,(R (R (R Z6874 u46 46) u108 108) u110 110),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4544 u96 96) u120 120),(R (R (R Z7669 u40 40) u46 46) u110 110),(R u79 Z645 79)⟩,⟨(R u106 Z1758 106),(R Z5452 u87 87),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2753,(R Z6430 u108 108),Z2753,Z2753⟩,⟨Z3555,Z7007,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3764,(R (R Z7148 u46 46) u110 110),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z4812 u72 72) u87 87),Z7767,(R (R Z940 u17 17) u20 20)⟩,⟨Z2025,(R Z5603 u96 96),Z2025,Z2025⟩,⟨(R u127 Z3056 127),(R (R (R Z6675 u46 46) u108 108) u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4034 u72 72),(R Z7390 u108 108),(R u38 Z256 38)⟩,⟨Z1300,(R (R Z4976 u90 90) u120 120),Z1300,Z1300⟩,⟨(R Z2342 u110 110),(R Z5854 u120 120),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3216,(R (R Z6814 u46 46) u110 110),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4378 u90 90) u96 96),(R (R Z7613 u40 40) u108 108),(R u79 Z539 79)⟩,⟨Z1492,Z5134,Z1492,Z1492⟩,⟨(R u49 Z2595 49),Z6123,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3394,(R Z6894 u40 40),Z3394,Z3394⟩⟩,⟨⟨(R Z694 u46 46),(R Z4638 u120 120),Z7688,(R Z694 u46 46)⟩,⟨Z1809,(R Z5484 u87 87),Z1809,Z1809⟩,⟨(R u63 Z2820 63),(R (R Z6478 u46 46) u110 110),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3593,(R Z7030 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R (R Z7169 u46 46) u110 110),(R u1 Z104 1)⟩,⟨Z1037,(R Z4848 u72 72),(R (R Z7792 u46 46) u110 110),Z1037⟩,⟨(R u106 Z2112 106),(R Z5659 u96 96),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3092,Z6710,Z3092,Z3092⟩⟩,⟨⟨(R Z374 u24 24),Z4082,Z7443,(R Z374 u24 24)⟩,⟨Z1362,(R Z5008 u96 96),Z1362,Z1362⟩,⟨(R Z2479 u40 40),Z5959,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3242 63),Z6833,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z581,Z4446,Z7633,Z581⟩,⟨Z1519,Z5170,Z1519,Z1519⟩,⟨Z2652,(R (R Z6155 u46 46) u110 110),Z2652,Z2652⟩,⟨Z3454,Z6959,Z3454,Z3454⟩⟩,⟨⟨(R Z723 u110 110),Z4704,Z7709,(R Z723 u110 110)⟩,⟨Z1838,(R Z5509 u90 90),Z1838,Z1838⟩,⟨(R u49 Z2920 49),(R Z6543 u40 40),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3639,Z7065,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z163,Z3873,Z7333,Z163⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4893 u72 72),(R (R Z7814 u46 46) u110 110),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2191,(R Z5726 u96 96),Z2191,Z2191⟩,⟨(R Z3121 u108 108),Z6733,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z440 65),Z4142,Z7567,(R u65 Z440 65)⟩,⟨Z1395,Z5052,Z1395,Z1395⟩,⟨(R u113 Z2527 113),Z6007,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),(R (R Z6852 u46 46) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z612,(R Z4502 u120 120),Z7649,Z612⟩,⟨Z1629,(R (R Z5426 u87 87) u90 90),Z1629,Z1629⟩,⟨(R Z2694 u120 120),Z6318,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3500,Z6982,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4737 u72 72) u90 90),(R (R Z7729 u46 46) u110 110),(R u79 Z749 79)⟩,⟨(R Z1869 u108 108),(R (R Z5536 u90 90) u96 96),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2965,(R Z6582 u108 108),Z2965,Z2965⟩,⟨Z3675,Z7104,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3688,(R Z7111 u40 40),(R u1 Z9 1)⟩,⟨(R u79 Z757 79),(R Z4745 u72 72),(R Z7736 u108 108),(R u79 Z757 79)⟩,⟨Z1897,(R (R Z5541 u90 90) u96 96),Z1897,Z1897⟩,⟨Z2983,Z6598,Z2983,Z2983⟩⟩,⟨⟨Z176,Z3878,Z7344,Z176⟩,⟨(R Z1154 u24 24),Z4908,(R (R (R (R Z7823 u40 40) u46 46) u108 108) u110 110),(R Z1154 u24 24)⟩,⟨Z2230,(R Z5741 u96 96),Z2230,Z2230⟩,⟨(R u63 Z3126 63),Z6739,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4158,(R (R Z7574 u46 46) u110 110),(R u65 Z450 65)⟩,⟨Z1404,(R (R Z5088 u87 87) u90 90),Z1404,Z1404⟩,⟨(R u113 Z2532 113),Z6018,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3271 63),(R (R Z6859 u46 46) u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4514 u96 96),(R Z7655 u108 108),(R Z617 u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5432 u87 87) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),Z6346,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3519,Z6992,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R Z7130 u40 40),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4799 u72 72) u87 87) u90 90),(R Z7753 u40 40),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R Z5578 u90 90) u120 120),(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R u63 Z3024 63),(R Z6647 u40 40),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3978 u72 72),Z7369,(R u65 Z226 65)⟩,⟨(R Z1285 u90 90),(R Z4962 u87 87),(R (R (R Z7845 u46 46) u108 108) u110 110),(R Z1285 u90 90)⟩,⟨Z2262,(R Z5780 u120 120),Z2262,Z2262⟩,⟨Z3195,Z6784,Z3195,Z3195⟩⟩,⟨⟨(R u106 Z500 106),(R Z4346 u87 87),(R (R Z7593 u46 46) u110 110),(R u106 Z500 106)⟩,⟨Z1464,(R Z5107 u90 90),Z1464,Z1464⟩,⟨(R u49 Z2549 49),(R Z6082 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,(R (R Z6879 u46 46) u110 110),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z657 79),Z4568,Z7676,(R u79 Z657 79)⟩,⟨Z1787,(R (R Z5459 u87 87) u96 96),Z1787,Z1787⟩,⟨(R u38 Z2765 38),Z6446,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3566,Z7014,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R Z7155 u40 40),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4818 u72 72) u90 90),(R (R Z7777 u40 40) u108 108),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),(R Z5614 u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,⟨Z3068,(R Z6686 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u86 Z290 86),(R Z4062 u87 87),Z7411,(R u86 Z290 86)⟩,⟨Z1307,Z4983,Z1307,Z1307⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5859,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3226 u110 110),Z6819,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4404 u90 90),Z7620,(R u79 Z551 79)⟩,⟨Z1499,(R Z5140 u96 96),Z1499,Z1499⟩,⟨(R u113 Z2621 113),Z6134,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3412,Z6899,Z3412,Z3412⟩⟩,⟨⟨Z703,Z4678,Z7694,Z703⟩,⟨Z1817,(R Z5497 u87 87),Z1817,Z1817⟩,⟨Z2860,Z6495,Z2860,Z2860⟩,⟨Z3613,Z7035,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,Z7306,(R u65 Z126 65)⟩,⟨(R u86 Z1058 86),(R (R Z4855 u72 72) u96 96),(R (R (R Z7799 u40 40) u46 46) u110 110),(R u86 Z1058 86)⟩,⟨(R u106 Z2170 106),Z5671,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3097,Z6720,Z3097,Z3097⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4104,Z7450,(R (R Z379 u24 24) u40 40)⟩,⟨Z1371,Z5017,Z1371,Z1371⟩,⟨(R Z2505 u108 108),Z5982,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3250 127),Z6839,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z588,Z4462,(R Z7638 u108 108),Z588⟩,⟨(R u86 Z1546 86),Z5188,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2670 u20 20),Z6166,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3462,Z6968,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z732 15),Z4714,(R (R (R Z7714 u40 40) u46 46) u110 110),(R u15 Z732 15)⟩,⟨Z1848,(R Z5519 u90 90),Z1848,Z1848⟩,⟨(R u49 Z2932 49),(R (R Z6554 u46 46) u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3647,(R Z7077 u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3704,Z7116,(R u65 Z19 65)⟩,⟨(R u15 Z761 15),(R Z4749 u72 72),(R Z7741 u40 40),(R u15 Z761 15)⟩,⟨(R Z1918 u102 102),(R Z5547 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2989 u42 42),Z6618,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u84 Z183 84),Z3882,Z7351,(R u84 Z183 84)⟩,⟨Z1238,Z4915,(R (R (R Z7827 u40 40) u46 46) u110 110),Z1238⟩,⟨(R Z2238 u108 108),(R (R Z5747 u96 96) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3151 127),(R Z6743 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z465,Z4176,Z7578,Z465⟩,⟨Z1413,(R Z5092 u87 87),Z1413,Z1413⟩,⟨(R u113 Z2536 113),Z6026,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3291 127),(R (R Z6864 u40 40) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4530 u96 96),Z7659,(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5442 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),Z6410,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3525,(R (R Z6997 u46 46) u110 110),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,Z7134,(R u1 Z36 1)⟩,⟨(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22),(R (R Z4803 u72 72) u87 87),(R (R (R Z7759 u46 46) u108 108) u110 110),(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22)⟩,⟨Z2004,(R Z5583 u90 90),Z2004,Z2004⟩,⟨(R u63 Z3035 63),(R (R Z6658 u46 46) u110 110),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4002 u72 72),(R (R Z7378 u40 40) u108 108),(R u65 Z237 65)⟩,⟨Z1291,(R Z4966 u90 90),(R (R Z7849 u46 46) u110 110),Z1291⟩,⟨(R Z2266 u42 42),Z5785,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3201 u46 46),Z6807,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4356 u87 87),(R (R Z7601 u46 46) u110 110),(R u15 Z513 15)⟩,⟨Z1470,(R Z5113 u90 90),Z1470,Z1470⟩,⟨(R u113 Z2569 113),Z6094,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3351,Z6885,Z3351,Z3351⟩⟩,⟨⟨Z671,(R Z4579 u120 120),(R Z7681 u108 108),Z671⟩,⟨Z1796,(R (R Z5463 u87 87) u96 96),Z1796,Z1796⟩,⟨(R u86 Z2797 86),Z6455,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3575,(R Z7020 u40 40),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3800,Z7160,(R Z87 u82 82)⟩,⟨(R u84 Z1006 84),(R (R (R Z4823 u72 72) u90 90) u120 120),(R Z7781 u40 40),(R u84 Z1006 84)⟩,⟨Z2083,Z5639,Z2083,Z2083⟩,⟨Z3080,(R (R Z6694 u46 46) u110 110),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z305 15),Z4070,Z7424,(R u15 Z305 15)⟩,⟨Z1343,Z4989,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5864,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3232 63),(R (R Z6825 u46 46) u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z562,(R Z4414 u90 90),(R Z7626 u108 108),Z562⟩,⟨Z1504,(R Z5146 u96 96),Z1504,Z1504⟩,⟨(R u113 Z2632 113),(R Z6142 u40 40),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3420,Z6922,Z3420,Z3420⟩⟩,⟨⟨Z711,Z4688,(R Z7698 u40 40),Z711⟩,⟨Z1822,(R Z5501 u87 87),Z1822,Z1822⟩,⟨(R (R Z2882 u24 24) u40 40),Z6522,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3617,Z7057,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,Z7323,(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4862 u72 72),Z7806,(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z5707,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨Z3108,Z6725,Z3108,Z3108⟩⟩,⟨⟨(R u1 Z414 1),Z4114,(R Z7473 u40 40),(R u1 Z414 1)⟩,⟨Z1387,Z5034,Z1387,Z1387⟩,⟨(R u49 Z2515 49),Z5991,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3256 127),(R Z6843 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z593,(R Z4470 u96 96),Z7642,Z593⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5192,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2681,(R (R Z6278 u46 46) u110 110),Z2681,Z2681⟩,⟨Z3488,(R Z6975 u40 40),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z741 15),(R Z4722 u120 120),(R (R Z7719 u46 46) u110 110),(R u15 Z741 15)⟩,⟨Z1856,(R Z5526 u90 90),Z1856,Z1856⟩,⟨(R u113 Z2947 113),Z6562,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3656,Z7096,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,Z7120,(R u65 Z23 65)⟩,⟨(R u15 Z765 15),(R Z4756 u72 72),Z7745,(R u15 Z765 15)⟩,⟨Z1923,(R Z5562 u90 90),Z1923,Z1923⟩,⟨(R u106 Z2994 106),(R Z6631 u40 40),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z199 1),Z3886,(R (R Z7358 u46 46) u110 110),(R u1 Z199 1)⟩,⟨(R Z1259 u17 17),Z4920,(R Z7831 u40 40),(R Z1259 u17 17)⟩,⟨Z2248,(R (R Z5751 u96 96) u120 120),Z2248,Z2248⟩,⟨(R u127 Z3162 127),Z6747,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4186,(R Z7583 u108 108),(R Z483 u42 42)⟩,⟨(R u84 Z1429 84),(R Z5098 u87 87),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2541,Z6054,Z2541,Z2541⟩,⟨Z3317,(R Z6868 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z632 15),(R Z4538 u96 96),Z7666,(R u15 Z632 15)⟩,⟨(R u106 Z1752 106),(R Z5448 u87 87),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2744 113),(R Z6422 u40 40),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3542,(R Z7004 u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R (R Z7141 u46 46) u110 110),(R u1 Z40 1)⟩,⟨Z917,(R (R Z4809 u72 72) u87 87),(R (R Z7763 u46 46) u110 110),Z917⟩,⟨Z2010,(R Z5598 u96 96),Z2010,Z2010⟩,⟨(R u127 Z3049 127),Z6667,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z247,(R Z4018 u72 72),(R Z7382 u40 40),Z247⟩,⟨(R u18 Z1297 18),(R Z4971 u90 90),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R Z2316 u46 46),Z5823,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3210,(R Z6811 u40 40),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z524 15),(R Z4366 u87 87),(R (R Z7608 u46 46) u110 110),(R u15 Z524 15)⟩,⟨Z1480,Z5126,Z1480,Z1480⟩,⟨(R u113 Z2575 113),Z6118,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3359,Z6891,Z3359,Z3359⟩⟩,⟨⟨Z688,Z4628,Z7685,Z688⟩,⟨Z1800,(R (R Z5470 u87 87) u120 120),Z1800,Z1800⟩,⟨(R u63 Z2811 63),Z6470,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3585,(R (R (R Z7027 u46 46) u108 108) u110 110),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3827,(R Z7166 u108 108),(R u1 Z91 1)⟩,⟨(R u84 Z1016 84),(R Z4836 u72 72),(R Z7789 u108 108),(R u84 Z1016 84)⟩,⟨(R Z2107 u42 42),(R Z5653 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3087,Z6702,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z341 79),Z4076,Z7435,(R u79 Z341 79)⟩,⟨Z1355,(R Z5004 u96 96),Z1355,Z1355⟩,⟨Z2454,Z5943,Z2454,Z2454⟩,⟨(R u63 Z3237 63),Z6829,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z574,(R Z4420 u90 90),Z7630,Z574⟩,⟨Z1512,(R Z5154 u120 120),Z1512,Z1512⟩,⟨(R u113 Z2636 113),(R Z6150 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3445,(R Z6927 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R Z720 u110 110),Z4696,Z7704,(R Z720 u110 110)⟩,⟨Z1832,(R (R Z5506 u87 87) u120 120),Z1832,Z1832⟩,⟨Z2912,Z6535,Z2912,Z2912⟩,⟨Z3632,Z7062,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z152,Z3864,Z7330,Z152⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4889 u72 72),(R Z7811 u108 108),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z5714 u96 96) u120 120),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3118 u108 108),Z6729,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z429,(R Z4130 u87 87),(R (R Z7483 u46 46) u110 110),Z429⟩,⟨Z1392,Z5046,Z1392,Z1392⟩,⟨(R u49 (R Z2524 u17 17) 49),Z5999,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3263 127),Z6847,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z603,Z4494,Z7646,Z603⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5421 u87 87) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u84 Z2688 84),Z6291,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3495,Z6979,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z745 79),Z4730,(R Z7726 u108 108),(R u79 Z745 79)⟩,⟨(R Z1865 u108 108),(R Z5531 u90 90),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2956 113),(R Z6574 u40 40),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3670,(R Z7100 u40 40),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3726,Z7125,(R u65 Z27 65)⟩,⟨(R u79 Z785 79),(R Z4764 u72 72),(R (R Z7749 u40 40) u108 108),(R u79 Z785 79)⟩,⟨(R u38 Z1943 38),(R Z5573 u90 90),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u106 Z3008 106),(R (R (R Z6640 u40 40) u46 46) u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z211 1),Z3955,Z7362,(R u1 Z211 1)⟩,⟨Z1277,(R (R Z4955 u87 87) u96 96),(R (R Z7838 u46 46) u110 110),Z1277⟩,⟨Z2252,Z5775,Z2252,Z2252⟩,⟨(R u127 Z3166 127),(R Z6772 u40 40),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4326 u87 87) u96 96),Z7587,(R u106 Z489 106)⟩,⟨Z1447,(R Z5102 u90 90),Z1447,Z1447⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6066,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3321,(R Z6875 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z646 79),(R Z4546 u96 96),(R Z7670 u40 40),(R u79 Z646 79)⟩,⟨(R Z1761 u102 102),(R Z5453 u87 87),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2755,(R Z6431 u108 108),Z2755,Z2755⟩,⟨Z3557,(R Z7009 u40 40),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,Z7149,(R u1 Z44 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z4813 u72 72) u90 90),Z7768,(R (R Z941 u17 17) u20 20)⟩,⟨Z2027,(R Z5604 u96 96),Z2027,Z2027⟩,⟨(R u127 Z3057 127),(R Z6678 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z258,(R (R Z4038 u72 72) u120 120),(R Z7391 u108 108),Z258⟩,⟨(R u18 Z1302 18),(R Z4977 u90 90),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R Z2343 u110 110),Z5855,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3218,Z6815,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4379 u90 90) u96 96),(R (R (R Z7614 u40 40) u46 46) u110 110),(R u79 Z543 79)⟩,⟨Z1494,(R Z5135 u120 120),Z1494,Z1494⟩,⟨(R u49 Z2597 49),Z6126,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3395,Z6895,Z3395,Z3395⟩⟩,⟨⟨(R Z695 u46 46),Z4644,(R Z7690 u40 40),(R Z695 u46 46)⟩,⟨Z1812,(R Z5486 u87 87),Z1812,Z1812⟩,⟨(R u63 Z2826 63),Z6482,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3594,(R (R Z7031 u46 46) u110 110),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,Z7170,(R u65 Z115 65)⟩,⟨Z1038,(R (R Z4849 u72 72) u96 96),(R (R Z7793 u46 46) u110 110),Z1038⟩,⟨(R u106 Z2113 106),(R (R Z5660 u96 96) u120 120),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3093,Z6713,Z3093,Z3093⟩⟩,⟨⟨(R Z375 u40 40),Z4092,Z7444,(R Z375 u40 40)⟩,⟨Z1364,(R (R Z5009 u96 96) u120 120),Z1364,Z1364⟩,⟨Z2500,Z5970,Z2500,Z2500⟩,⟨(R u63 Z3244 63),(R Z6834 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z583,Z4448,Z7634,Z583⟩,⟨(R Z1525 u22 22),Z5178,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2658,Z6158,Z2658,Z2658⟩,⟨Z3455,Z6960,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z726 15),Z4706,Z7710,(R u15 Z726 15)⟩,⟨(R Z1839 u40 40),(R (R Z5510 u90 90) u96 96),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u49 Z2921 49),Z6546,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3641,Z7066,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3874,(R Z7336 u40 40),(R Z164 u20 20)⟩,⟨Z1141,(R Z4899 u72 72),Z7815,Z1141⟩,⟨Z2192,(R Z5730 u96 96),Z2192,Z2192⟩,⟨(R Z3122 u108 108),Z6735,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4146 u96 96),Z7568,(R u65 Z441 65)⟩,⟨Z1397,Z5053,Z1397,Z1397⟩,⟨(R u113 Z2528 113),(R Z6010 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),Z6853,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z613 u108 108),Z4506,Z7650,(R Z613 u108 108)⟩,⟨(R Z1630 u24 24),(R (R Z5427 u87 87) u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2700,Z6326,Z2700,Z2700⟩,⟨Z3501,(R Z6987 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z750 79),(R Z4738 u72 72),Z7730,(R u79 Z750 79)⟩,⟨(R Z1870 u108 108),(R (R Z5537 u90 90) u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2966,(R (R Z6586 u46 46) u110 110),Z2966,Z2966⟩,⟨Z3680,Z7105,Z3680,Z3680⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39047 ok39047)
