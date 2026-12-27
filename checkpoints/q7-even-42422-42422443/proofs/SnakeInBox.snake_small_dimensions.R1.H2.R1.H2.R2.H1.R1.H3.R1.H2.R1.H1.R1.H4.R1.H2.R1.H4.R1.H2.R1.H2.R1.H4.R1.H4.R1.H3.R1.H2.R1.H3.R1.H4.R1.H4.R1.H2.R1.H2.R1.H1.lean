import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s30626 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408207) (lf 7453331373773036159014) (lf 57349)) (node (lf 1269903) (lf 123156241973344) (lf 1269903) (lf 1269903)) (node (lf 128106595131529) (lf 117655261069364) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484331) (lf 122609640308818) (lf 16980484331) (lf 16980484331))) (node (node (lf 40133852274697) (lf 10939662403) (lf 909828287583830072) (lf 40133852274697)) (node (lf 1941693) (lf 1008923970718318608) (lf 1941693) (lf 1941693)) (node (lf 6241804357) (lf 9298122893429356281928) (lf 6241804357) (lf 6241804357)) (node (lf 66528440295481) (lf 8117414143935113560072) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12013707411) (lf 1116999920441557020) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 85765397004316) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555816989) (lf 105013292859412) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 747678904554389524) (lf 2105595) (lf 2105595))) (node (node (lf 1946378259) (lf 927843788759089210) (lf 1946378259) (lf 1946378259)) (node (lf 139100906021021) (lf 1116994970222805038) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852564549) (lf 990896933328093234) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 828753594659684388) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335431) (lf 3162467) (lf 828755797709619242) (lf 1335431)) (node (lf 6509830161) (lf 83567178874896) (lf 6509830161) (lf 6509830161)) (node (lf 1663173) (lf 1116992771199598646) (lf 1663173) (lf 1663173)) (node (lf 1657386792662171752) (lf 6789032397843495747592) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5033271307) (lf 117658683621392) (lf 8117459208518689669180) (lf 5033271307)) (node (lf 63225878437907) (lf 927825091356901400) (lf 63225878437907) (lf 63225878437907)) (node (lf 1761367) (lf 9150593984532266614870) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 990866692597579784) (lf 8389615675) (lf 8389615675))) (node (node (lf 86321931657363) (lf 10939662382) (lf 86321931657363) (lf 86321931657363)) (node (lf 66524816023605) (lf 85769423585308) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103322218653) (lf 1062954525352886292) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067577) (lf 7231871355800711905300) (lf 8658067577) (lf 8658067577))) (node (node (lf 8043618171440365453450) (lf 119857706909760) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 565315) (lf 1117005965339246638) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 105015709433912) (lf 15638257863) (lf 15638257863)) (node (lf 3195179) (lf 97864319909924) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483200005) (lf 3441009) (lf 7231970451485188653106) (lf 2483200005)) (node (lf 1315106069256880132) (lf 102258474074128) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1695823) (lf 1135009369000771642) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 666607519426314248) (lf 16846315699) (lf 16846315699))) (node (node (lf 1206973497100812292) (lf 83567380529176) (lf 8117513256112264724548) (lf 1206973497100812292)) (node (lf 33538661834773) (lf 819738699360550936) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120967255) (lf 1004384089891045384) (lf 8120967255) (lf 8120967255)) (node (lf 68727732084845) (lf 828739301008506892) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10268893331) (lf 109964249595956) (lf 10268893331) (lf 10268893331)) (node (lf 67624059232299) (lf 1134992876326354972) (lf 67624059232299) (lf 67624059232299)) (node (lf 843877) (lf 122609640030244) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 801722105317441556) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736230924) (lf 981894683016511560) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 47834058006599) (lf 963870381587218484) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196226605860028488) (lf 1004418178778546244) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3178809) (lf 103361878130724) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4765048839) (lf 3539325) (lf 1044932977870307378) (lf 4765048839)) (node (lf 1908921) (lf 123151745187856) (lf 1908921) (lf 1908921)) (node (lf 1728595) (lf 1117010363385823296) (lf 1728595) (lf 1728595)) (node (lf 7986896983) (lf 6936777487219280986120) (lf 7986896983) (lf 7986896983))) (node (node (lf 13892706439) (lf 1135014318682636312) (lf 1044950570056351826) (lf 13892706439)) (node (lf 93091568025198314593337364) (lf 8265042148516679974936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133398278219) (lf 860280996711710732) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606910140) (lf 828739305035202572) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 2214797321) (lf 138551552344116) (lf 2214797321) (lf 2214797321)) (node (lf 9224227824150619963546) (lf 109955995041838) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 1044940128051331110) (lf 1990887) (lf 1990887)) (node (lf 3326221) (lf 8560172037099036901396) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615890572) (lf 1117005970372755534) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 40136939708425) (lf 7516717108) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 1062972120894373958) (lf 16846266603) (lf 16846266603)) (node (lf 3522881) (lf 120954064437284) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286727) (lf 3359067) (lf 882796794214907942) (lf 286727)) (node (lf 1564823) (lf 1135030262339436640) (lf 1564823) (lf 1564823)) (node (lf 58829979639883) (lf 1135026961187029044) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941733) (lf 120959097798748) (lf 1941733) (lf 1941733))) (node (node (lf 9740205143287027277828) (lf 83567380201488) (lf 990893080876646456) (lf 9740205143287027277828)) (node (lf 61026049810471) (lf 702645107840745496) (lf 61026049810471) (lf 61026049810471)) (node (lf 5570600981) (lf 9298140907827865796680) (lf 5570600981) (lf 5570600981)) (node (lf 8121032761) (lf 7305793433487435923464) (lf 8121032761) (lf 8121032761))) (node (node (lf 12013756563) (lf 102265520603182) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 927827290380156956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389402717) (lf 860285395295158292) (lf 8389402717) (lf 8389402717)) (node (lf 2105535) (lf 846758097832935444) (lf 2105535) (lf 2105535))) (node (node (lf 6107127827) (lf 1008913531397734458) (lf 6107127827) (lf 6107127827)) (node (lf 532543) (lf 117653516058670) (lf 532543) (lf 532543)) (node (lf 15638241477) (lf 97864320016434) (lf 15638241477) (lf 15638241477)) (node (lf 3178789) (lf 91267250044964) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3342691) (lf 882798993238163498) (lf 1597579)) (node (lf 15100813465) (lf 981868287690473488) (lf 15100813465) (lf 15100813465)) (node (lf 14832722117) (lf 900819988549009462) (lf 14832722117) (lf 14832722117)) (node (lf 1990771) (lf 8559919828922833928200) (lf 1990771) (lf 1990771))) (node (node (lf 10403029131) (lf 123158389325840) (lf 8707773033276978577468) (lf 10403029131)) (node (lf 133603213631667) (lf 1116976278525034520) (lf 133603213631667) (lf 133603213631667)) (node (lf 65426780905495) (lf 1117012562409291866) (lf 65426780905495) (lf 65426780905495)) (node (lf 8255135803) (lf 666609713080860684) (lf 8255135803) (lf 8255135803))) (node (node (lf 85772108734610) (lf 136352529055790) (lf 85772108734610) (lf 85772108734610)) (node (lf 11511308769138242404404) (lf 9150404801462079504412) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 778331) (lf 105014769303588) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 6567806583544469602324) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129237069837) (lf 10939662400) (lf 51129237069837) (lf 51129237069837)) (node (lf 1614019) (lf 1135024762163740718) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 990896933999181884) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 909828284765110308) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000343173) (lf 3539313) (lf 846774594265645106) (lf 10000343173)) (node (lf 30239724199943) (lf 119852807602192) (lf 30239724199943) (lf 30239724199943)) (node (lf 13893198023) (lf 9298059835337991585850) (lf 13893198023) (lf 13893198023)) (node (lf 8389599349) (lf 882780298319003656) (lf 8389599349) (lf 8389599349))) (node (node (lf 10537246859) (lf 927831143637172248) (lf 8560280149878373056580) (lf 10537246859)) (node (lf 64324987412501) (lf 819738702581776408) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120885273) (lf 860290892048072712) (lf 8120885273) (lf 8120885273)) (node (lf 68727329366109) (lf 990868890009763852) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159251) (lf 119857706909748) (lf 12282159251) (lf 12282159251)) (node (lf 94902964506261946789871642) (lf 9150485866255372320796) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 876647) (lf 127556167467044) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 7748461254658811691028) (lf 3318163) (lf 3318163))) (node (node (lf 103914654638229) (lf 109958679560259) (lf 103914654638229) (lf 103914654638229)) (node (lf 118211393167559) (lf 1135007169977434164) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835899593) (lf 1044957722250641476) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391803) (lf 1044942872669356068) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355786375) (lf 3473791) (lf 8560136028093227171896) (lf 13355786375)) (node (lf 32438747488267) (lf 100059853537296) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605361377491) (lf 1117015860944044096) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 8560090965708674318344) (lf 16712130803) (lf 16712130803))) (node (node (lf 10035172900632860393480) (lf 837759151358033948) (lf 1062977063193772136) (lf 10035172900632860393480)) (node (lf 31339772796967) (lf 9150512885654113337368) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 882810539720867852) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060608667254972) (lf 846753703544717324) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 101715094462613) (lf 900819991971561526) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738222026781) (lf 136347495333934) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 882810541734133802) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 891794097865015316) (lf 3490065) (lf 3490065))) (node (node (lf 221207) (lf 1008923977362178134) (lf 221207) (lf 221207)) (node (lf 7047028805) (lf 963880277192015924) (lf 7047028805) (lf 7047028805)) (node (lf 16846250187) (lf 990902975072010314) (lf 16846250187) (lf 16846250187)) (node (lf 3227973) (lf 6936741474914936373286) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 6789203553321033809962) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 138549404860528) (lf 2214830105) (lf 2214830105)) (node (lf 12175328513094792527882) (lf 136347495825460) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211023) (lf 127556167565416) (lf 7584211023) (lf 7584211023))) (node (node (lf 10268778629) (lf 13086654480) (lf 7305793462074738245692) (lf 10268778629)) (node (lf 11142328850567594819598) (lf 7379400274593406222360) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 761877) (lf 1117002666804641864) (lf 761877) (lf 761877)) (node (lf 140754200477880) (lf 8707745983091911983112) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 29139004465171) (lf 109955995164718) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515577) (lf 1134992876326207516) (lf 1515577) (lf 1515577)) (node (lf 15101305051) (lf 891817739512496148) (lf 15101305051) (lf 15101305051)) (node (lf 2056383) (lf 945837291111481364) (lf 2056383) (lf 2056383))) (node (node (lf 10537361547) (lf 109955995140131) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 136347495432238) (lf 1564859) (lf 1564859)) (node (lf 7986815079) (lf 846777891391242296) (lf 7986815079) (lf 7986815079)) (node (lf 3309861) (lf 93466273333284) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3342697) (lf 1062942978333311018) (lf 1089541)) (node (lf 319523) (lf 1134990677302771728) (lf 319523) (lf 319523)) (node (lf 1613965) (lf 9150566945342316298294) (lf 1613965) (lf 1613965)) (node (lf 7986896979) (lf 6567707497755597504520) (lf 7986896979) (lf 7986896979))) (node (node (lf 11476885643) (lf 878287699444989976) (lf 8560280145480326545468) (lf 11476885643)) (node (lf 1089971177395601554) (lf 83567179104280) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1108007568553951382) (lf 1135030259722092640) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980598971) (lf 6936642381429482881036) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237015) (lf 102265520603188) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 8264979100320919928860) (lf 16711622839) (lf 16711622839)) (node (lf 1827035) (lf 105015977410596) (lf 1827035) (lf 1827035)) (node (lf 8657969217) (lf 8560054943508725055508) (lf 8657969217) (lf 8657969217))) (node (node (lf 51129237020685) (lf 136347495456832) (lf 51129237020685) (lf 51129237020685)) (node (lf 1613893) (lf 1117015860944044078) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 105015977869372) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522863) (lf 1062950674377408548) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 8117459203021131530290) (lf 13221666949)) (node (lf 12282290311) (lf 138546786975760) (lf 12282290311) (lf 12282290311)) (node (lf 131405532717255) (lf 927851479636181056) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389566565) (lf 1062924286098178056) (lf 8389566565) (lf 8389566565))) (node (node (lf 1286285) (lf 981874339165716504) (lf 1062957271984472132) (lf 1286285)) (node (lf 31339638464533) (lf 900803493190172696) (lf 31339638464533) (lf 31339638464533)) (node (lf 991305) (lf 990896930509520904) (lf 991305) (lf 991305)) (node (lf 114852675792889672658419772) (lf 6789203536828359393292) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429905047) (lf 123158389325876) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124557991190806554) (lf 9298140883638609985564) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 942115) (lf 7785406500) (lf 942115) (lf 942115)) (node (lf 3211529) (lf 7231970434992514236436) (lf 3211529) (lf 3211529))) (node (node (lf 121506572181645) (lf 1135017068199903304) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489772093634) (lf 102262098051124) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117020816129425608) (lf 107764958265412) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522875) (lf 1044943972181000228) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355901063) (lf 89620667195420) (lf 7453367412465659838520) (lf 13355901063)) (node (lf 12550758539) (lf 136347495432208) (lf 12550758539) (lf 12550758539)) (node (lf 981902380672499858) (lf 1135043453861691456) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880279) (lf 7305739390291907379208) (lf 16577880279) (lf 16577880279))) (node (node (lf 1543675923) (lf 900827138327379996) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 9150548914451132366872) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675210) (lf 945860934504169484) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056863) (lf 882782500563746828) (lf 1056863) (lf 1056863))) (node (node (lf 101715094446217) (lf 1008913531129298998) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570860061) (lf 1008906378532012078) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 990885382885965866) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 945837293393559572) (lf 3424537) (lf 3424537))) (node (node (lf 778263) (lf 1117010368419266646) (lf 778263) (lf 778263)) (node (lf 13490512069) (lf 1117002666804314164) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930667) (lf 111063493148746) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211591) (lf 6936777503711955402790) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 7231952432688632627242) (lf 1335429)) (node (lf 2214797329) (lf 83565970915344) (lf 2214797329) (lf 2214797329)) (node (lf 13893197963) (lf 900819985864589366) (lf 13893197963) (lf 13893197963)) (node (lf 131407344877774) (lf 129750157590623) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 900803497552822404) (lf 13086752784) (lf 8560172059089269456956) (lf 900803497552822404)) (node (lf 63225610018867) (lf 83566373748760) (lf 63225610018867) (lf 63225610018867)) (node (lf 7852499013) (lf 9298276019115222040654) (lf 7852499013) (lf 7852499013)) (node (lf 2056315) (lf 8707754990291166740488) (lf 2056315) (lf 2056315))) (node (node (lf 3556974613) (lf 123151745138723) (lf 3556974613) (lf 3556974613)) (node (lf 35737953558553) (lf 900805692213329948) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832853149) (lf 990896931314827284) (lf 14832853149) (lf 14832853149)) (node (lf 1958111) (lf 81371645378580) (lf 1958111) (lf 1958111))) (node (node (lf 14698111123) (lf 113260637044800) (lf 14698111123) (lf 14698111123)) (node (lf 96718788228421268288241696) (lf 1008916274136809518) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986798631) (lf 945860937456959544) (lf 7986798631) (lf 7986798631)) (node (lf 3227943) (lf 891810587452260388) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3309933) (lf 8117396152626348228658) (lf 4630585349)) (node (lf 1400995) (lf 900805692213133328) (lf 1400995) (lf 1400995)) (node (lf 15906611397) (lf 900822184887844922) (lf 15906611397) (lf 15906611397)) (node (lf 7718199347) (lf 7748299118475156291592) (lf 7718199347) (lf 7718199347))) (node (node (lf 1155085) (lf 819744752580083736) (lf 1062952873937961020) (lf 1155085)) (node (lf 31339638579237) (lf 1008889885857579032) (lf 31339638579237) (lf 31339638579237)) (node (lf 712777) (lf 107764958093380) (lf 712777) (lf 712777)) (node (lf 16846250171) (lf 8559955859918876213260) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838675991) (lf 13086752820) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 981870486714056732) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695200) (lf 122608700391460) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018081) (lf 7231925398996240449556) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127537679366701088780) (lf 927851485340483656) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13490495621) (lf 1135043453861691438) (lf 13490495621) (lf 13490495621)) (node (lf 13282196226605860044900) (lf 909834889686761540) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424565) (lf 909830483788398628) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 945853786067976242) (lf 2617319431)) (node (lf 1368201) (lf 109955995041808) (lf 1368201) (lf 1368201)) (node (lf 1843407) (lf 1117002666804314176) (lf 1843407) (lf 1843407)) (node (lf 2023543) (lf 7231889363602151653384) (lf 2023543) (lf 2023543))) (node (node (lf 3154239499) (lf 107212585173016) (lf 1062958371496099910) (lf 3154239499)) (node (lf 64325524299813) (lf 83570400428056) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510157849) (lf 105012488208392) (lf 6510157849) (lf 6510157849)) (node (lf 114852675792886373586534460) (lf 801717707270930444) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1677910025) (lf 136347495456820) (lf 1677910025) (lf 1677910025)) (node (lf 102816351084699) (lf 9298275991627431346204) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 846767995786592294) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 8707709960891962720276) (lf 3178765) (lf 3178765))) (node (node (lf 8117288054694580748428) (lf 981897979403911246) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486466157489704943750) (lf 113254932676660) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 990900782491205702) (lf 7315742763) (lf 7315742763)) (node (lf 3408193) (lf 990907372917112868) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13745036271623) (lf 109962102112323) (lf 8707746009480191049784) (lf 13745036271623)) (node (lf 1400973) (lf 109958679560208) (lf 1400973) (lf 1400973)) (node (lf 761939) (lf 9298086864632337252424) (lf 761939) (lf 761939)) (node (lf 16577650871) (lf 828737106011947016) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422773267) (lf 1008895937198424092) (lf 3422773267) (lf 3422773267)) (node (lf 93694038668630720082395158) (lf 9298167903037351002136) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956382669815962) (lf 1044940126306500620) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 8560280119092047478796) (lf 974959) (lf 974959))) (node (node (lf 828746454143238280) (lf 1135007172595253302) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723570810909) (lf 900822184887795758) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047258149) (lf 860288695843356722) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 8707908119275567382548) (lf 3490077) (lf 3490077))) (node (node (lf 1319055) (lf 119857707090010) (lf 1319055) (lf 1319055)) (node (lf 13490512009) (lf 1008919572671742004) (lf 13490512009) (lf 13490512009)) (node (lf 1639378441600868458) (lf 1044957723190165586) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3195211) (lf 7231952430489609371686) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 90117) (lf 3457359) (lf 8707709970787567370278) (lf 90117)) (node (lf 1564827) (lf 123158389456992) (lf 1564827) (lf 1564827)) (node (lf 15638012041) (lf 1135024762163740724) (lf 15638012041) (lf 15638012041)) (node (lf 1941739) (lf 1044956072647655516) (lf 1941739) (lf 1941739))) (node (node (lf 9739988966106397196292) (lf 136350381572163) (lf 945857084602859576) (lf 9739988966106397196292)) (node (lf 1941645) (lf 1117012562409111568) (lf 1941645) (lf 1941645)) (node (lf 7852499027) (lf 8265123239698251857992) (lf 7852499027) (lf 7852499027)) (node (lf 8121131113) (lf 8560136001704948105224) (lf 8121131113) (lf 8121131113))) (node (node (lf 14161191059) (lf 1134996726765027356) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 837755296490569756) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369947) (lf 860278798225293332) (lf 8389369947) (lf 8389369947)) (node (lf 2105591) (lf 765693303332306964) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 963877535123947578) (lf 3959660571) (lf 3959660571)) (node (lf 16980091037) (lf 1135009369000722478) (lf 16980091037) (lf 16980091037)) (node (lf 7852564517) (lf 1004423675128807474) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 846767993437601828) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597575) (lf 3195235) (lf 8560136020396645777450) (lf 1597575)) (node (lf 6510092321) (lf 900803493189845008) (lf 6510092321) (lf 6510092321)) (node (lf 1810635) (lf 1135007169977516086) (lf 1810635) (lf 1810635)) (node (lf 1657395039200723052) (lf 6936606350433440595976) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 2885902347) (lf 117660831105040) (lf 8560181066288524214332) (lf 2885902347)) (node (lf 92487031301390908245950482) (lf 963853888912736280) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839151175) (lf 9298167937122211463254) (lf 5839151175) (lf 5839151175)) (node (lf 8255332443) (lf 8707908112678497615880) (lf 8255332443) (lf 8255332443))) (node (node (lf 86321931657349) (lf 136347495284771) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524279119897) (lf 1116978477548339228) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980353181) (lf 105013293514772) (lf 16980353181) (lf 16980353181)) (node (lf 8658067569) (lf 7305658332095684329492) (lf 8658067569) (lf 8658067569))) (node (node (lf 1286173) (lf 119859854393408) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 1135020364117164078) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 882810542942093372) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 846777889042399268) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630683653) (lf 3457393) (lf 8117414167024857743410) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 4295344144) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12322920488879339946054) (lf 7896107285733515526202) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16309182643) (lf 801715503818375176) (lf 16309182643) (lf 16309182643))) (node (node (lf 1206980094371930122) (lf 107212584779800) (lf 8560235113882099269700) (lf 1206980094371930122)) (node (lf 64325524299827) (lf 7379517368183718068248) (lf 64325524299827) (lf 64325524299827)) (node (lf 6510272537) (lf 105012487553032) (lf 6510272537) (lf 6510272537)) (node (lf 68727732019293) (lf 846753699786424332) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10268893319) (lf 113260637044788) (lf 10268893319) (lf 10268893319)) (node (lf 32439015923739) (lf 8043681221830785957916) (lf 32439015923739) (lf 32439015923739)) (node (lf 876645) (lf 120959097602084) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 6936804515414115024916) (lf 3219847) (lf 3219847))) (node (node (lf 103914386186389) (lf 1008916280780783688) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217785703672605851654) (lf 1008906378532012084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915977) (lf 990899676537126980) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277113) (lf 891820483057057828) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9597689991) (lf 3359103) (lf 1062947376379822130) (lf 9597689991)) (node (lf 1908873) (lf 7516618768) (lf 1908873) (lf 1908873)) (node (lf 6107619411) (lf 1117012562409111616) (lf 6107619411) (lf 6107619411)) (node (lf 7986896951) (lf 7231925392399170682888) (lf 7986896951) (lf 7986896951))) (node (node (lf 113259295359110) (lf 89620667023388) (lf 1062964968565866578) (lf 113259295359110)) (node (lf 93091568025196665124454420) (lf 900803495874592792) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 67626206978123) (lf 860285394758287372) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153060609606779068) (lf 7231970430594467725324) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 3825410057) (lf 837769597188259894) (lf 3825410057) (lf 3825410057)) (node (lf 9224227823600260169882) (lf 113254932578350) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 105014501474342) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 8707745989688981749780) (lf 3375377) (lf 3375377))) (node (node (lf 270363) (lf 981902377450422358) (lf 270363) (lf 270363)) (node (lf 7047028807) (lf 136347495432244) (lf 7047028807) (lf 7047028807)) (node (lf 15906726059) (lf 108859436556358) (lf 15906726059) (lf 15906726059)) (node (lf 3547567) (lf 1062977062656868388) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548871) (lf 3391835) (lf 891803993469665318) (lf 548871)) (node (lf 1826967) (lf 1135030264486920288) (lf 1826967) (lf 1826967)) (node (lf 50033081278475) (lf 123152819290164) (lf 50033081278475) (lf 50033081278475)) (node (lf 2072813) (lf 120954064461916) (lf 2072813) (lf 2072813))) (node (node (lf 10268778631) (lf 89620666875920) (lf 8707908139066776682552) (lf 10268778631)) (node (lf 11142112669538808283150) (lf 702645108243398680) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7852417045) (lf 1008916275210747976) (lf 7852417045) (lf 7852417045)) (node (lf 113643749955258445950943288) (lf 7453367386077380771848) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161240211) (lf 10939269166) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 1008892084880785436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321693) (lf 860290892853379092) (lf 6510321693) (lf 6510321693)) (node (lf 2056439) (lf 882786895388770324) (lf 2056439) (lf 2056439))) (node (node (lf 3959644171) (lf 102265521045562) (lf 3959644171) (lf 3959644171)) (node (lf 516155) (lf 119852807749678) (lf 516155) (lf 516155)) (node (lf 15906676933) (lf 105015306780722) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 801734195516096548) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3178857) (lf 8560280135584721895466) (lf 1335443)) (node (lf 123156108116120) (lf 1008889885857349648) (lf 123156108116120) (lf 123156108116120)) (node (lf 13624713357) (lf 9150485880549023481910) (lf 13624713357) (lf 13624713357)) (node (lf 7986913395) (lf 630578722407284744) (lf 7986913395) (lf 7986913395))) (node (node (lf 11476770955) (lf 10939662352) (lf 909830486607085628) (lf 11476770955)) (node (lf 133602945163411) (lf 1134990677302951960) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804116164807) (lf 1135026961187209306) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599027) (lf 6124985642184786214924) (lf 16980599027) (lf 16980599027))) (node (node (lf 83572884127876) (lf 138549404860462) (lf 83572884127876) (lf 83572884127876)) (node (lf 11511308765289750364184) (lf 9297978754052024352796) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 778327) (lf 105015306240036) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 6789167512429386874900) (lf 8658034785) (lf 8658034785))) (node (node (lf 18143888187405) (lf 13087146048) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630403) (lf 1008926169741606958) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 990895278490615868) (lf 15503777959) (lf 15503777959)) (node (lf 3408175) (lf 945857082320945188) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221568645) (lf 3277173) (lf 8117450195821876772914) (lf 13221568645)) (node (lf 56628540203047) (lf 123151745138704) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714439) (lf 9150566947541339553850) (lf 16040714439) (lf 16040714439)) (node (lf 68727597867061) (lf 891787497707962376) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10537246859) (lf 927848735823216664) (lf 990899677946413124) (lf 10537246859)) (node (lf 33538930286629) (lf 9150404799263056248856) (lf 33538930286629) (lf 33538930286629)) (node (lf 794697) (lf 882810539452432392) (lf 794697) (lf 794697)) (node (lf 68727329366077) (lf 1044912086343516172) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642899) (lf 123151745187875) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665770) (lf 9298059818845317169180) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 942183) (lf 129755190755364) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 8117396136133673811988) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682645) (lf 1117002669690388552) (lf 121506840682645) (lf 121506840682645)) (node (lf 127008023060679) (lf 102258876825652) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712016101) (lf 1062957277017636932) (lf 16712016101) (lf 16712016101)) (node (lf 3440955) (lf 1062957271447273508) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 8707709980683172020280) (lf 11208351879)) (node (lf 58827831894059) (lf 1116992771199516688) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605092909203) (lf 1135030259721961536) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130791) (lf 801715508247674888) (lf 16712130791) (lf 16712130791))) (node (node (lf 1224996691971784716) (lf 89620667170844) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339772698647) (lf 9298086838244058185752) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733439179) (lf 882782499154460684) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056891) (lf 7748515293456293724172) (lf 1056891) (lf 1056891))) (node (node (lf 101715094462601) (lf 900827140072210486) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723839311931) (lf 138546787024942) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 882798991828877354) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 909808496374530068) (lf 3522833) (lf 3522833))) (node (node (lf 221199) (lf 117658683834454) (lf 221199) (lf 221199)) (node (lf 4899512329) (lf 981894675969933364) (lf 4899512329) (lf 4899512329)) (node (lf 15772246187) (lf 1004423676739420234) (lf 15772246187) (lf 15772246187)) (node (lf 3293509) (lf 7231889380094826070054) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 6936777505910978658346) (lf 1106053)) (node (lf 2214830097) (lf 1135043456478969976) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519691862294538) (lf 138546787516468) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584210991) (lf 127551134302303) (lf 7584210991) (lf 7584210991))) (node (node (lf 110511187370117) (lf 100066497314832) (lf 7453367414664683094076) (lf 110511187370117)) (node (lf 1466419) (lf 8264843990133075312664) (lf 1466419) (lf 1466419)) (node (lf 958533) (lf 1135017065582559304) (lf 958533) (lf 958533)) (node (lf 136905708339384) (lf 882780301540491272) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1946329107) (lf 113260637044782) (lf 1946329107) (lf 1946329107)) (node (lf 35737953558581) (lf 819740897712701468) (lf 35737953558581) (lf 35737953558581)) (node (lf 139103322218715) (lf 1004411578487455764) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023663) (lf 990873288056274964) (lf 2023663) (lf 2023663))) (node (node (lf 12550643867) (lf 109962102112320) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 138546787123246) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 882806686598291512) (lf 7047274567) (lf 7047274567)) (node (lf 3326245) (lf 828760191729549348) (lf 3326245) (lf 3326245)))) (node (node (node (lf 872488965) (lf 3178861) (lf 6936804531906789441586) (lf 872488965)) (node (lf 352291) (lf 85764994203664) (lf 352291) (lf 352291)) (node (lf 1941725) (lf 9150593966940080570422) (lf 1941725) (lf 1941725)) (node (lf 7986896947) (lf 6789068426640514777096) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624369291) (lf 89620398587928) (lf 990895279899902012) (lf 13624369291)) (node (lf 1089973376418857106) (lf 900803493190074392) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1108007568553853078) (lf 9298276029010826690656) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846315739) (lf 7231790286609372577804) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677910035) (lf 102259078152244) (lf 1677910035) (lf 1677910035)) (node (lf 136901614297241) (lf 9150422815860589019164) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827031) (lf 103360468844580) (lf 1827031) (lf 1827031)) (node (lf 8657838145) (lf 765693308298412052) (lf 8657838145) (lf 8657838145))) (node (node (lf 51131384569877) (lf 136352529055808) (lf 51131384569877) (lf 51131384569877)) (node (lf 6778593349) (lf 1135030259721961518) (lf 6778593349) (lf 6778593349)) (node (lf 62129454243913) (lf 103361878417468) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162419) (lf 101162854842404) (lf 3162419) (lf 3162419)))) (node (node (node (lf 882786900221427845) (lf 3539321) (lf 8560181060790966075442) (lf 882786900221427845)) (node (lf 15503646887) (lf 100059182432272) (lf 15503646887) (lf 15503646887)) (node (lf 113813078204559) (lf 963880277192015936) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329300533) (lf 74774575611912) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1171471) (lf 981891931351760920) (lf 7748542346939895201862) (lf 1171471)) (node (lf 64325255864357) (lf 927825091357048856) (lf 64325255864357) (lf 64325255864357)) (node (lf 598041) (lf 1004423672310235144) (lf 598041) (lf 598041)) (node (lf 114852675792889672658288700) (lf 6936777489418304241676) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1253401) (lf 10939662388) (lf 1253401) (lf 1253401)) (node (lf 103916399648939) (lf 9150593952646429409308) (lf 103916399648939) (lf 103916399648939)) (node (lf 106994141370981130044981282) (lf 14966226980) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 7453331363877431509012) (lf 3227913) (lf 3227913))) (node (node (lf 121508719730837) (lf 1135017065582231619) (lf 121508719730837) (lf 121508719730837)) (node (lf 7896134315035445444742) (lf 1116994970222805044) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 107759924928580) (lf 1925227) (lf 1925227)) (node (lf 3277117) (lf 108859436351524) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13356032135) (lf 100066497421366) (lf 7748515317645549535288) (lf 13356032135)) (node (lf 15772115115) (lf 138546787123216) (lf 15772115115) (lf 15772115115)) (node (lf 1089988771729391762) (lf 7896134315027861192776) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880247) (lf 7453313342881852227592) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422724115) (lf 927831143905607708) (lf 3422724115) (lf 3422724115)) (node (lf 65424633258023) (lf 9298122867041077215256) (lf 65424633258023) (lf 65424633258023)) (node (lf 8191345281055680184474) (lf 990896930777956364) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007735) (lf 891789699818504204) (lf 1007735) (lf 1007735))) (node (node (lf 6789122479188201341064) (lf 100066497790006) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738221977629) (lf 100063074762798) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315726437) (lf 1004423674591936554) (lf 7315726437) (lf 7315726437)) (node (lf 3375389) (lf 8560280123490093989908) (lf 3375389) (lf 3375389))) (node (node (lf 86441664369572614215221262) (lf 1135024766928781398) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 128106595147973) (lf 1135017065582231604) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930661) (lf 111058459811914) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293511) (lf 7231925408891845099558) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 7453313361573549899818) (lf 1597573)) (node (lf 4362346521) (lf 83566373568528) (lf 4362346521) (lf 4362346521)) (node (lf 15772377291) (lf 981884780365217846) (lf 15772377291) (lf 15772377291)) (node (lf 62129856946281) (lf 129757338304620) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1138699) (lf 109962102112272) (lf 8707746011679214305340) (lf 1138699)) (node (lf 63225878454323) (lf 837753097467314200) (lf 63225878454323) (lf 63225878454323)) (node (lf 6241689621) (lf 8265123247394833252438) (lf 6241689621) (lf 6241689621)) (node (lf 8389615731) (lf 891787500795248648) (lf 8389615731) (lf 8389615731))) (node (node (lf 29139004465157) (lf 123156241842222) (lf 29139004465157) (lf 29139004465157)) (node (lf 66524816023607) (lf 927827290380206108) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766813) (lf 1004423673115541524) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958079) (lf 6272640663966070390804) (lf 1958079) (lf 1958079))) (node (node (lf 12550627467) (lf 113262784528448) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705601568) (lf 1117002666804314158) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6912794663) (lf 990896933730746424) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 990889780730806308) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3342701) (lf 8560118010396182773810) (lf 1409392645)) (node (lf 1466531) (lf 1008892084880637968) (lf 1466531) (lf 1466531)) (node (lf 14832672909) (lf 1008908577555349562) (lf 14832672909) (lf 14832672909)) (node (lf 16577880275) (lf 8117233999950018412552) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944059559947) (lf 878301993096364056) (lf 8560181070686570725444) (lf 15944059559947)) (node (lf 31339638579221) (lf 83570400329752) (lf 31339638579221) (lf 31339638579221)) (node (lf 991319) (lf 120959097626716) (lf 991319) (lf 991319)) (node (lf 16846119099) (lf 666609718449569804) (lf 16846119099) (lf 16846119099))) (node (node (lf 3691175955) (lf 109955995041827) (lf 3691175955) (lf 3691175955)) (node (lf 33539064487979) (lf 1008892084880932892) (lf 33539064487979) (lf 33539064487979)) (node (lf 17248821469) (lf 108864469516324) (lf 17248821469) (lf 17248821469)) (node (lf 141304157634784) (lf 7305712375291212873748) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 85837127663781805736280084) (lf 927851487487967304) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15369543813) (lf 837769590141796404) (lf 15369543813) (lf 15369543813)) (node (lf 13282160193960349040712) (lf 909834883244310596) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359031) (lf 990895278289027108) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 8560280139982768406578) (lf 4764803079)) (node (lf 1908903) (lf 113254932578320) (lf 1908903) (lf 1908903)) (node (lf 15101190345) (lf 1135017065582231616) (lf 15101190345) (lf 15101190345)) (node (lf 8121147507) (lf 7748398197666958622728) (lf 8121147507) (lf 8121147507))) (node (node (lf 3154239495) (lf 1116982327987077144) (lf 1062960570519355466) (lf 3154239495)) (node (lf 64325524299797) (lf 1116976278525181976) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120967193) (lf 74774576095240) (lf 8120967193) (lf 8120967193)) (node (lf 139105067049149) (lf 6936804511016068513804) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 31337759285257) (lf 138546787024931) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010609527555859234970) (lf 100059182432302) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 1004410480183771174) (lf 1876163) (lf 1876163)) (node (lf 3195149) (lf 846758101591228436) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615939732) (lf 1008919577168183374) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1646665) (lf 117653516058676) (lf 1646665) (lf 1646665)) (node (lf 8255266859) (lf 1004423676470984774) (lf 8255266859) (lf 8255266859)) (node (lf 3440961) (lf 115456506216484) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133315338247) (lf 113260637044803) (lf 882806689819557944) (lf 40133315338247)) (node (lf 1941675) (lf 1117002666804314128) (lf 1941675) (lf 1941675)) (node (lf 680005) (lf 8265105225299742343240) (lf 680005) (lf 680005)) (node (lf 9150697582724241866934) (lf 7231970428395444469768) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570453523) (lf 1008913529384468508) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855654) (lf 1116976278525575192) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 1062954524816015372) (lf 1810525) (lf 1810525)) (node (lf 974943) (lf 990868891620835340) (lf 974943) (lf 974943))) (node (node (lf 828750302635278472) (lf 102265520652346) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11658900736126696718364) (lf 927843783054671918) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7852630117) (lf 846774592856358962) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 1044916485195890708) (lf 3522845) (lf 3522845))) (node (node (lf 1564833) (lf 1117012565295038554) (lf 1564833) (lf 1564833)) (node (lf 128106595147913) (lf 1117005965339246644) (lf 128106595147913) (lf 128106595147913)) (node (lf 1639378441399517284) (lf 1062964973599031378) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3293515) (lf 828753598686363686) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 90119) (lf 3490127) (lf 846767997195878438) (lf 90119)) (node (lf 1826971) (lf 1117015863829921888) (lf 1826971) (lf 1826971)) (node (lf 1044945627757707400) (lf 1008926169741606964) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16980484325) (lf 1062970471157170268) (lf 16980484325) (lf 16980484325))) (node (node (lf 9740205138888510980100) (lf 83565232717840) (lf 8560280143281303289912) (lf 9740205138888510980100)) (node (lf 129754989936780) (lf 1117015860944044048) (lf 129754989936780) (lf 129754989936780)) (node (lf 6241804309) (lf 981894677446475848) (lf 6241804309) (lf 6241804309)) (node (lf 66528306077753) (lf 8707709954294892953608) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013723795) (lf 10939170862) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 85766202310684) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241869853) (lf 860280997248581652) (lf 6241869853) (lf 6241869853)) (node (lf 2105583) (lf 801722100888141844) (lf 2105583) (lf 2105583))) (node (node (lf 6107144219) (lf 981886984287633466) (lf 6107144219) (lf 6107144219)) (node (lf 138551150198940) (lf 109955995140142) (lf 138551150198940) (lf 138551150198940)) (node (lf 6778560549) (lf 1044940128856637490) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 882796790993436708) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1204363) (lf 3228003) (lf 846770196219133994) (lf 1204363)) (node (lf 10805813401) (lf 927825091356721168) (lf 10805813401) (lf 10805813401)) (node (lf 1941707) (lf 8043681236124437119030) (lf 1941707) (lf 1941707)) (node (lf 1657395039200723048) (lf 7231754255613330292744) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5033517067) (lf 119857706909712) (lf 8707755018878469062716) (lf 5033517067)) (node (lf 92487031319406406267060242) (lf 1008889885857529880) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 7986667591) (lf 9150593986731289870426) (lf 7986667591) (lf 7986667591)) (node (lf 8255332411) (lf 1044909888126124040) (lf 8255332411) (lf 8255332411))) (node (node (lf 702645114753925252) (lf 136350381572142) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524816023577) (lf 1134992876326256668) (lf 66524816023577) (lf 66524816023577)) (node (lf 1135030266232520860) (lf 122605479559188) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067553) (lf 8560036929110215540756) (lf 8658067553) (lf 8658067553))) (node (node (lf 15944730714125) (lf 123156241842240) (lf 15944730714125) (lf 15944730714125)) (node (lf 614467) (lf 1008923970718318638) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 882808887433527356) (lf 16040911015) (lf 16040911015)) (node (lf 3309867) (lf 882806686598234148) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 8560136024794692288562) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 109955994992656) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12322920488879339945998) (lf 900822187572265018) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727329415221) (lf 828737101985251336) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1206980094170578948) (lf 900809545872900120) (lf 8707809066472044118084) (lf 1206980094170578948)) (node (lf 29140480991253) (lf 7896026202248525037592) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120885321) (lf 860280996443275272) (lf 8120885321) (lf 8120885321)) (node (lf 68727732019261) (lf 882782497342259212) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12282175639) (lf 117658683621428) (lf 12282175639) (lf 12282175639)) (node (lf 67623924949035) (lf 8265042150715703230492) (lf 67623924949035) (lf 67623924949035)) (node (lf 942181) (lf 120952655151140) (lf 942181) (lf 942181)) (node (lf 3227907) (lf 7231952420594004721684) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230805) (lf 109958679560227) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821732469624815622) (lf 100063074762804) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712016103) (lf 1004423676336767044) (lf 16712016103) (lf 16712016103)) (node (lf 3326265) (lf 945863679390810148) (lf 3326265) (lf 3326265)))) (node (node (node (lf 10134560903) (lf 3383707) (lf 7231970454783723536440) (lf 10134560903)) (node (lf 127555698213000) (lf 136347495333904) (lf 127555698213000) (lf 127555698213000)) (node (lf 63227757748243) (lf 1135026961187029056) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986798647) (lf 7305712368694143107080) (lf 7986798647) (lf 7986798647))) (node (node (lf 9346855575561) (lf 89620667072540) (lf 1044956067614490716) (lf 9346855575561)) (node (lf 93091568025198314593222676) (lf 9150485864056349065240) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 51133398212635) (lf 860288693293219852) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445872513899808129212) (lf 7305757406889440149516) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 84626873552489231146975240) (lf 100066497396790) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1548349) (lf 123151745187886) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 91267250511910) (lf 1892515) (lf 1892515)) (node (lf 3408145) (lf 882786898610257940) (lf 3408145) (lf 3408145))) (node (node (lf 270351) (lf 981902379597906006) (lf 270351) (lf 270351)) (node (lf 4899528713) (lf 138546787123252) (lf 4899528713) (lf 4899528713)) (node (lf 16040943819) (lf 1004418179181199434) (lf 16040943819) (lf 16040943819)) (node (lf 3178821) (lf 127551134302244) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3473755) (lf 1044926380800540710) (lf 155659)) (node (lf 1564815) (lf 136350381572208) (lf 1564815) (lf 1564815)) (node (lf 12175328519692063694914) (lf 1117015860944044084) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211051) (lf 122610311397468) (lf 7584211051) (lf 7584211051))) (node (node (lf 110511187370119) (lf 10939121680) (lf 1044936276405190712) (lf 110511187370119)) (node (lf 11142328850567594852390) (lf 6715317487938654404632) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 761925) (lf 9150593976835685220424) (lf 761925) (lf 761925)) (node (lf 140754200477928) (lf 7748515291257270468616) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 14161436819) (lf 13086752814) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 85769423536156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057693) (lf 882810540257738772) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 891794094777729044) (lf 2056431) (lf 2056431))) (node (node (lf 6107389979) (lf 1116994973108994106) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 123151745286190) (lf 516151) (lf 516151)) (node (lf 129757943210180) (lf 97864320278578) (lf 129757943210180) (lf 129757943210180)) (node (lf 3227941) (lf 828755793682972708) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3211625) (lf 990885384295252010) (lf 1597587)) (node (lf 1335331) (lf 83570400100368) (lf 1335331) (lf 1335331)) (node (lf 1810629) (lf 9298059833138968330294) (lf 1810629) (lf 1810629)) (node (lf 7852679251) (lf 666607514057605128) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476787339) (lf 136350381572112) (lf 8560235109484052758588) (lf 11476787339)) (node (lf 837769598262853778) (lf 819738698689445912) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108007568553951430) (lf 9298276025712291807322) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599019) (lf 6567707499954620760076) (lf 16980599019) (lf 16980599019))) (node (node (lf 85771907383428) (lf 100066497314868) (lf 85771907383428) (lf 85771907383428)) (node (lf 11511308769138242404376) (lf 837755296893321244) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 778319) (lf 105015708942372) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 7231889370199221420052) (lf 8658034753) (lf 8658034753))) (node (node (lf 33537319477261) (lf 136347495432227) (lf 33537319477261) (lf 33537319477261)) (node (lf 1663171) (lf 119854284357678) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 1044940129527726140) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457327) (lf 990893079265738788) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 8560172053591711318066) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 7516569616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893165199) (lf 9298167921729048674362) (lf 13893165199) (lf 13893165199)) (node (lf 66528306044981) (lf 990866690986508296) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10537246853) (lf 963859940656201752) (lf 8707908145663846449220) (lf 10537246853)) (node (lf 33538930286613) (lf 837753097870065688) (lf 33538930286613) (lf 33538930286613)) (node (lf 991329) (lf 891817738707189768) (lf 991329) (lf 991329)) (node (lf 68727329235005) (lf 76973598867468) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159239) (lf 123156241842228) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 8265123215508996046876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843843) (lf 129757338239012) (lf 843843) (lf 843843)) (node (lf 3350935) (lf 8707691946493453205524) (lf 3350935) (lf 3350935))) (node (node (lf 121508719763613) (lf 1117002671837872200) (lf 121508719763613) (lf 121508719763613)) (node (lf 118210990497927) (lf 900822184887795764) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241481) (lf 1062957271447494724) (lf 15638241481) (lf 15638241481)) (node (lf 3473723) (lf 107759924707364) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 846777892800528440) (lf 13355835527)) (node (lf 10994736874783047434250) (lf 109955995140112) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605361344659) (lf 136347495825472) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130775) (lf 6936804508817045258248) (lf 16712130775) (lf 16712130775))) (node (node (lf 1224996691971784712) (lf 107212853215260) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 65424767508519) (lf 8265105198911463276568) (lf 65424767508519) (lf 65424767508519)) (node (lf 138003542139091) (lf 891817738975625228) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056887) (lf 8117450174931155845132) (lf 1056887) (lf 1056887))) (node (node (lf 88520954912905) (lf 963870386754863158) (lf 88520954912905) (lf 88520954912905)) (node (lf 33539064504349) (lf 100059853537326) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990819) (lf 1004410480452206634) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 8117513229723985657876) (lf 3277077) (lf 3277077))) (node (node (lf 778267) (lf 117660831318102) (lf 778267) (lf 778267)) (node (lf 57729259970569) (lf 1008916274136809524) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 1044946177043005514) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342661) (lf 765703203903062054) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 801734199945347114) (lf 1138821)) (node (lf 4362346525) (lf 1135043458626453624) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233317385788735498) (lf 1135043453861691444) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 127558315049064) (lf 7449731119) (lf 7449731119))) (node (node (lf 13490004101) (lf 102265520603152) (lf 7748515319844572790844) (lf 13490004101)) (node (lf 32439284441139) (lf 702645112269930520) (lf 32439284441139) (lf 32439284441139)) (node (lf 565269) (lf 9298276015816687157320) (lf 565269) (lf 565269)) (node (lf 1153058410315186360) (lf 7748524298456525225992) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 29139004497941) (lf 117658683621422) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813337) (lf 837755296490618908) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709890977949) (lf 909832138022010900) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023647) (lf 1044916484390027284) (lf 2023647) (lf 2023647))) (node (node (lf 14698127515) (lf 109955995164736) (lf 14698127515) (lf 14698127515)) (node (lf 11806208975238779568160) (lf 927851479636181038) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274535) (lf 882810542673657912) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 846774590507466788) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3195245) (lf 7231952437086679138354) (lf 1409359877)) (node (lf 417827) (lf 85765396856848) (lf 417827) (lf 417827)) (node (lf 1810573) (lf 1116992771199991862) (lf 1810573) (lf 1810573)) (node (lf 8255332435) (lf 6936642379230459625480) (lf 8255332435) (lf 8255332435))) (node (node (lf 13624500363) (lf 83566373658648) (lf 8707908141265799938108) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 927825091356950552) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 1135043453861691504) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 7748299120674179547148) (lf 16846315707) (lf 16846315707))) (node (node (lf 1677910023) (lf 10939269172) (lf 1677910023) (lf 1677910023)) (node (lf 16711622809) (lf 9297996768450533867548) (lf 16711622809) (lf 16711622809)) (node (lf 1827023) (lf 107764957872164) (lf 1827023) (lf 1827023)) (node (lf 17249050873) (lf 6789203541226405904404) (lf 17249050873) (lf 17249050873))) (node (node (lf 51131384569869) (lf 138549404860480) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953940559313576148996) (lf 136347495825454) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642341) (lf 891820491177246788) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195187) (lf 882808885621522468) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1105927) (lf 3187075) (lf 891810590539431986) (lf 1105927)) (node (lf 1035927981061849222) (lf 102258474123280) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092016033906830) (lf 1008916274136809536) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389566517) (lf 747672312719130632) (lf 8389566517) (lf 8389566517))) (node (node (lf 3154255887) (lf 1008913529116033048) (lf 990900777458040902) (lf 3154255887)) (node (lf 64325255864341) (lf 963853888912883736) (lf 64325255864341) (lf 64325255864341)) (node (lf 991257) (lf 1044940126038065160) (lf 991257) (lf 991257)) (node (lf 114852675792889672121417788) (lf 7231925394598193938444) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13745439023113) (lf 7516741684) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399648923) (lf 9298167905236374257692) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 860285396503117862) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 8117414150532183326740) (lf 3293449) (lf 3293449))) (node (node (lf 121508719730829) (lf 1135017070347386952) (lf 121508719730829) (lf 121508719730829)) (node (lf 8486430125394151096454) (lf 1135009369000722484) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255283307) (lf 122608700784708) (lf 8255283307) (lf 8255283307)) (node (lf 3350935) (lf 990902974870536228) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 13086752803) (lf 8117450199120411656248) (lf 7305658333200028598407)) (node (lf 1053944578863022218) (lf 963880277192015888) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1089990970752647314) (lf 927851481917931592) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781975) (lf 8117396129536604045320) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570207763) (lf 963877533110681628) (lf 5570207763) (lf 5570207763)) (node (lf 65424633258007) (lf 1008889886931681304) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956933029675162) (lf 990868890211549196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007727) (lf 8117513225325939146764) (lf 1007727) (lf 1007727))) (node (node (lf 720660063086346376) (lf 1116992774085738550) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723839311925) (lf 1116992771199516718) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852597349) (lf 1044940128319766570) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 8707854076080038838292) (lf 3391773) (lf 3391773))) (node (node (lf 1319067) (lf 1008926174237950042) (lf 1319067) (lf 1319067)) (node (lf 110514274869385) (lf 963883575726948404) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788193594314408036) (lf 122609103437898) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342663) (lf 801732000922091558) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 8117396148228301717546) (lf 1138823)) (node (lf 6509830169) (lf 819738698689216528) (lf 6509830169) (lf 6509830169)) (node (lf 14698504331) (lf 1008906378532094006) (lf 14698504331) (lf 14698504331)) (node (lf 70926084186217) (lf 5460866824533992112136) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1006739467) (lf 109964249595920) (lf 882808888842813500) (lf 1006739467)) (node (lf 63225475784723) (lf 83567179055128) (lf 63225475784723) (lf 63225475784723)) (node (lf 7852498965) (lf 9150566962934502342742) (lf 7852498965) (lf 7852498965)) (node (lf 8389615723) (lf 8117513223126915891208) (lf 8389615723) (lf 8389615723))) (node (node (lf 3557007381) (lf 123151745310766) (lf 3557007381) (lf 3557007381)) (node (lf 66524279136281) (lf 963856087936040988) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980386013) (lf 1044940126843371540) (lf 16980386013) (lf 16980386013)) (node (lf 9445859000902036996286) (lf 6567788569145960087572) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111115) (lf 117658683621440) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705568800) (lf 1135017065582231598) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040927463) (lf 1044940129259290680) (lf 16040927463) (lf 16040927463)) (node (lf 3326247) (lf 1044932977064558628) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 8707691962986127622194) (lf 2483134469)) (node (lf 1315079680977813508) (lf 1134992876326060048) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 15906414733) (lf 102262098100282) (lf 15906414733) (lf 15906414733)) (node (lf 16577880243) (lf 8559955857719852957704) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944059559941) (lf 83567178965016) (lf 8707755023276515573828) (lf 15944059559941)) (node (lf 64325255864371) (lf 1116976278525083672) (lf 64325255864371) (lf 64325255864371)) (node (lf 712729) (lf 860264503768612872) (lf 712729) (lf 712729)) (node (lf 9298289549712696230074) (lf 747674506507878412) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691175943) (lf 109962102112308) (lf 3691175943) (lf 3691175943)) (node (lf 67624059232307) (lf 85769423683612) (lf 67624059232307) (lf 67624059232307)) (node (lf 15101304993) (lf 111063492804644) (lf 15101304993) (lf 15101304993)) (node (lf 3162371) (lf 8560090972305744085012) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280076) (lf 963880284506996808) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026930679425286276) (lf 100059853537332) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196222757368004680) (lf 1004413780731969604) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424567) (lf 1044938474622779428) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 990889782341763122) (lf 2617368583)) (node (lf 15637733513) (lf 117653515960336) (lf 15637733513) (lf 15637733513)) (node (lf 1843401) (lf 1117005965339246656) (lf 1843401) (lf 1843401)) (node (lf 8121147479) (lf 765686711228645384) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301985295) (lf 1116999920173121560) (lf 8560280157574954451026) (lf 5301985295)) (node (lf 64324987297813) (lf 1134990677303099416) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120770585) (lf 860268902083624972) (lf 8120770585) (lf 8120770585)) (node (lf 141304224522429) (lf 7231952416195958210572) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1677893641) (lf 138549404860468) (lf 1677893641) (lf 1677893641)) (node (lf 9224227824150620029098) (lf 102258474123310) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 945860936248999974) (lf 1876131) (lf 1876131)) (node (lf 3244301) (lf 7748515297854340235284) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615939724) (lf 1008919579315667022) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4899528773) (lf 119852807749684) (lf 4899528773) (lf 4899528773)) (node (lf 7181262891) (lf 1044943978019749958) (lf 7181262891) (lf 7181262891)) (node (lf 3473729) (lf 1044956066809085988) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13745036271621) (lf 119857706909763) (lf 891813889074315320) (lf 13745036271621)) (node (lf 15906349227) (lf 1135017065582231568) (lf 15906349227) (lf 15906349227)) (node (lf 958547) (lf 963880278936961096) (lf 958547) (lf 958547)) (node (lf 2039929) (lf 7305757404690416893960) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 89620667564060) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 1134990677303492632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321755) (lf 105012756643852) (lf 6510321755) (lf 6510321755)) (node (lf 909407) (lf 1044912087149379596) (lf 909407) (lf 909407))) (node (node (lf 828750302635262088) (lf 107214866481210) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12685107357) (lf 1008908577555300398) (lf 12685107357) (lf 12685107357)) (node (lf 7315693637) (lf 882810542271004722) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 1062930883705405460) (lf 3359007) (lf 3359007))) (node (node (lf 1826977) (lf 1117012567442522202) (lf 1826977) (lf 1826977)) (node (lf 15638012101) (lf 1135020364117164084) (lf 15638012101) (lf 15638012101)) (node (lf 1639378441600868452) (lf 1062972121699680338) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3342667) (lf 7231970444888118886438) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 155655) (lf 3539279) (lf 8707745999584586399782) (lf 155655)) (node (lf 1237135) (lf 1117015865977405536) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 1117012562409111604) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 1062970465587028060) (lf 16980484325) (lf 16980484325))) (node (node (lf 9740205143286557491204) (lf 89620398407696) (lf 8707854095871248138296) (lf 9740205143286557491204)) (node (lf 25841409253391) (lf 1135043453861691408) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852417093) (lf 9150566955237920948296) (lf 7852417093) (lf 7852417093)) (node (lf 8121131065) (lf 846751504521461768) (lf 8121131065) (lf 8121131065))) (node (node (lf 14161207443) (lf 100066497314862) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 900805692213280796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 1004396185324437524) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 828743699055018004) (lf 2105567) (lf 2105567))) (node (node (lf 3959644179) (lf 1008908582051905594) (lf 3959644179) (lf 3959644179)) (node (lf 1564735) (lf 113254932676654) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 1062954527366152242) (lf 15906709733) (lf 15906709733)) (node (lf 3522847) (lf 891803990382395428) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335435) (lf 3309923) (lf 8560172049193664806954) (lf 1335435)) (node (lf 15100813469) (lf 963853888912556048) (lf 15100813469) (lf 15100813469)) (node (lf 1663117) (lf 8265042165009354391606) (lf 1663117) (lf 1663117)) (node (lf 1657395039200706664) (lf 8117197971152999383048) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9597722763) (lf 123156241842192) (lf 8560199080687033729084) (lf 9597722763)) (node (lf 102816619585683) (lf 83570400280600) (lf 102816619585683) (lf 102816619585683)) (node (lf 5839052823) (lf 9298167939321234718810) (lf 5839052823) (lf 5839052823)) (node (lf 8255266875) (lf 1062924286635638792) (lf 8255266875) (lf 8255266875))) (node (node (lf 702645114753925252) (lf 136347495456814) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11511056563710617616408) (lf 819740898383806492) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 794719) (lf 105014500835364) (lf 794719) (lf 794719)) (node (lf 8658067521) (lf 8707610881700160389140) (lf 8658067521) (lf 8658067521))) (node (node (lf 33537051025421) (lf 123158389325888) (lf 33537051025421) (lf 33537051025421)) (node (lf 680003) (lf 117655261069358) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 909832140706365500) (lf 16577781959) (lf 16577781959)) (node (lf 3326251) (lf 891813885987192868) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9463472261) (lf 3506545) (lf 8707709977384637136946) (lf 9463472261)) (node (lf 1368103) (lf 113254932529168) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339913230) (lf 9150485882748046737466) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679221) (lf 846751500763168776) (lf 7852679221) (lf 7852679221))) (node (node (lf 1206980094371930116) (lf 900827138058944536) (lf 945863681672626244) (lf 1206980094371930116)) (node (lf 64324987412517) (lf 8264961083723387158552) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839069209) (lf 860285394489851912) (lf 5839069209) (lf 5839069209)) (node (lf 70926889558125) (lf 891789696731217932) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429659287) (lf 117660831105076) (lf 14429659287) (lf 14429659287)) (node (lf 67623924883483) (lf 900805694897848348) (lf 67623924883483) (lf 67623924883483)) (node (lf 827459) (lf 122610311200804) (lf 827459) (lf 827459)) (node (lf 3293443) (lf 7453313349478921994260) (lf 3293443) (lf 3293443))) (node (node (lf 121508719730843) (lf 109962102440008) (lf 121508719730843) (lf 121508719730843)) (node (lf 98531217821735768159698950) (lf 1116992771199516724) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257865) (lf 1044942878508122180) (lf 15638257865) (lf 15638257865)) (node (lf 3359035) (lf 990899676335603748) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208302727) (lf 3408255) (lf 8117414170323392626744) (lf 11208302727)) (node (lf 1400875) (lf 138546787024912) (lf 1400875) (lf 1400875)) (node (lf 63228026183699) (lf 123152819290176) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986667575) (lf 8117369107938839773192) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143082815497) (lf 819744752848519196) (lf 1062970466124005468) (lf 18143082815497)) (node (lf 1499191) (lf 9298059816646293913624) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 860290892316508172) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548160517701820) (lf 8560136003903971360780) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 84122774184073) (lf 107214598045750) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738222026805) (lf 7516618798) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990891) (lf 860288695306485802) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 8560181044298291658772) (lf 3457297) (lf 3457297))) (node (node (lf 778273) (lf 1008923975214694486) (lf 778273) (lf 778273)) (node (lf 57729259986953) (lf 927851479636181044) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 990902981514461258) (lf 16040943787) (lf 16040943787)) (node (lf 3195205) (lf 129750157590564) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3490139) (lf 1062940779310055462) (lf 548883)) (node (lf 8191210140627507527822) (lf 136352529055856) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175256455500754599946) (lf 1135030259721961524) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211047) (lf 1062977068226936936) (lf 7584211047) (lf 7584211047))) (node (node (lf 13490004103) (lf 10939170832) (lf 1062950674914705464) (lf 13490004103)) (node (lf 11142328850567594852366) (lf 702645109048705048) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 958557) (lf 9298167929425630068808) (lf 958557) (lf 958557)) (node (lf 1153058410315186360) (lf 8560172030501967134728) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1220629) (lf 109955994992675) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 1116978477548290076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 1004410478975811604) (lf 8389369885) (lf 8389369885)) (node (lf 2056415) (lf 909808493555646484) (lf 2056415) (lf 2056415))) (node (node (lf 10537361555) (lf 1135009371618508858) (lf 10537361555) (lf 10537361555)) (node (lf 516143) (lf 7516717102) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 860290895269298232) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 846770192460890148) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 1044928579823796266) (lf 7158066364012550996100)) (node (lf 303139) (lf 1116976278524854288) (lf 303139) (lf 303139)) (node (lf 1941701) (lf 9150548930943806783542) (lf 1941701) (lf 1941701)) (node (lf 7852679219) (lf 6272559592575707807752) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624270987) (lf 138549404860432) (lf 945859283626115132) (lf 13624270987)) (node (lf 1089973376620322978) (lf 837753097467363352) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 999917328870719638) (lf 1117015860944175200) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599003) (lf 6789068428839538032652) (lf 16980599003) (lf 16980599003))) (node (node (lf 85772108734596) (lf 100060054863924) (lf 85772108734596) (lf 85772108734596)) (node (lf 12416639129) (lf 7379535384781250838556) (lf 12416639129) (lf 12416639129)) (node (lf 1843423) (lf 103358321360932) (lf 1843423) (lf 1843423)) (node (lf 8657969249) (lf 8117333085738890510356) (lf 8657969249) (lf 8657969249))) (node (node (lf 33537050976269) (lf 136350381572160) (lf 33537050976269) (lf 33537050976269)) (node (lf 1728707) (lf 123152819290158) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 1062954528037240892) (lf 1908841) (lf 1908841)) (node (lf 3506479) (lf 1044936275599491108) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 882803391284674610) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 136347495284752) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16040714383) (lf 9298276008120105762874) (lf 16040714383) (lf 16040714383)) (node (lf 8121131061) (lf 1044909887320260616) (lf 8121131061) (lf 8121131061))) (node (node (lf 1155205) (lf 963877532842246168) (lf 1044942873474957380) (lf 1155205)) (node (lf 64325524332597) (lf 9297996766251510611992) (lf 64325524332597) (lf 64325524332597)) (node (lf 794649) (lf 909832137216704520) (lf 794649) (lf 794649)) (node (lf 68726792364093) (lf 747674511742386188) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642887) (lf 123151745310772) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 981870488190664732) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 12818743332) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 828743703081713684) (lf 3178761) (lf 3178761))) (node (node (lf 103914386137229) (lf 1135017065582231587) (lf 103914386137229) (lf 103914386137229)) (node (lf 118211393151111) (lf 1008908577555300404) (lf 118211393151111) (lf 118211393151111)) (node (lf 16712016073) (lf 1062972120760156228) (lf 16712016073) (lf 16712016073)) (node (lf 3506491) (lf 990900775847247908) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208417415) (lf 10939293712) (lf 7305793459875714990136) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 123151745286160) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1089990970954113218) (lf 138546787516480) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130743) (lf 7231952413996934955016) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 900809546141335580) (lf 1204243) (lf 1204243)) (node (lf 65424767508503) (lf 963853890657894424) (lf 65424767508503) (lf 65424767508503)) (node (lf 120410684874907) (lf 909832137485139980) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056879) (lf 8560172032700990390284) (lf 1056879) (lf 1056879))) (node (node (lf 101715631349909) (lf 981884785264377910) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723570860085) (lf 963870381587218478) (lf 68723570860085) (lf 68723570860085)) (node (lf 8929278100447367282850) (lf 1004418177033715754) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293461) (lf 8560235087493820203028) (lf 3293461) (lf 3293461))) (node (node (lf 188431) (lf 1117010366271782998) (lf 188431) (lf 188431)) (node (lf 7047028745) (lf 109958679560244) (lf 7047028745) (lf 7047028745)) (node (lf 1941613) (lf 1062960575552520266) (lf 1941613) (lf 1941613)) (node (lf 3162439) (lf 6789203551122010554406) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 6936804527508742930474) (lf 1204357)) (node (lf 6509830173) (lf 702645106632753168) (lf 6509830173) (lf 6509830173)) (node (lf 14698537163) (lf 9150422830154240180278) (lf 14698537163) (lf 14698537163)) (node (lf 16040943823) (lf 129755190820972) (lf 16040943823) (lf 16040943823))) (node (node (lf 13490135177) (lf 10939269136) (lf 8117450201319434911804) (lf 13490135177)) (node (lf 30240126951443) (lf 9150287705672744402968) (lf 30240126951443) (lf 30240126951443)) (node (lf 958485) (lf 9150566958536455831630) (lf 958485) (lf 958485)) (node (lf 140754200363192) (lf 8560181037701221892104) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1946361877) (lf 119857706909742) (lf 1946361877) (lf 1946361877)) (node (lf 66524279136309) (lf 85766202359836) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353243) (lf 945860935041040404) (lf 16980353243) (lf 16980353243)) (node (lf 2023615) (lf 1062930883167944724) (lf 2023615) (lf 2023615))) (node (node (lf 12550627475) (lf 109964249595968) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705601592) (lf 963880277192015918) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986798663) (lf 909832140437930040) (lf 7986798663) (lf 7986798663)) (node (lf 3211559) (lf 882803388063301668) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3244397) (lf 7305739413381651562546) (lf 2483101701)) (node (lf 1368227) (lf 85766202163216) (lf 1368227) (lf 1368227)) (node (lf 1941645) (lf 9298276005921082507318) (lf 1941645) (lf 1941645)) (node (lf 8255332403) (lf 7231790284410349322248) (lf 8255332403) (lf 8255332403))) (node (node (lf 7453250302387237781643) (lf 83567380430872) (lf 1044938475428446268) (lf 7453250302387237781643)) (node (lf 33538930286643) (lf 963853888912785432) (lf 33538930286643) (lf 33538930286643)) (node (lf 794711) (lf 105013293342740) (lf 794711) (lf 794711)) (node (lf 16846250203) (lf 8117234002149041668108) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691192343) (lf 4496818228) (lf 3691192343) (lf 3691192343)) (node (lf 136351858475160) (lf 900805692213428252) (lf 136351858475160) (lf 136351858475160)) (node (lf 1843297) (lf 107758515421220) (lf 1843297) (lf 1843297)) (node (lf 17249050849) (lf 6936777493816350752788) (lf 17249050849) (lf 17249050849))) (node (node (lf 85835946946058649289785356) (lf 138551552344128) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15369576645) (lf 138546787516462) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642313) (lf 1004411581708681284) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375413) (lf 891816085010481188) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 909824989048946738) (lf 1543577607)) (node (lf 1515687) (lf 4295393296) (lf 1515687) (lf 1515687)) (node (lf 1695945) (lf 109958679560256) (lf 1695945) (lf 1695945)) (node (lf 112434676557187077582389300) (lf 6936741458422261956616) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5301739535) (lf 89620399128600) (lf 1044943972986585158) (lf 5301739535)) (node (lf 33538661720085) (lf 1008889885857677336) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120967241) (lf 1062954524547579912) (lf 8120967241) (lf 8120967241)) (node (lf 114852565098911132447113276) (lf 8117369110137863028748) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 31337759301641) (lf 136347495333923) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001394393267) (lf 1134992876326748188) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925349) (lf 860288695038050342) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 8560136008302017871892) (lf 3326217) (lf 3326217))) (node (node (lf 6936696433977169445004) (lf 963883583041880142) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8486466154191170060422) (lf 109955995140148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742795) (lf 909835989198389318) (lf 7315742795) (lf 7315742795)) (node (lf 3375425) (lf 111058459639844) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 10939293760) (lf 8560172056890246201400) (lf 1122313)) (node (lf 1548459) (lf 1008916274136809488) (lf 1548459) (lf 1548459)) (node (lf 8929206034056095482002) (lf 9150512912042392404040) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 8707691939896383438856) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422740499) (lf 981874339434151964) (lf 3422740499) (lf 3422740499)) (node (lf 65424633159703) (lf 9150593950447406153752) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029609626) (lf 1004423672578670604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007711) (lf 945832895347048460) (lf 1007711) (lf 1007711))) (node (node (lf 828750302635278484) (lf 1116999922186387510) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723839311901) (lf 102258876825646) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258181) (lf 105014769909802) (lf 7047258181) (lf 7047258181)) (node (lf 3473693) (lf 990873289667346452) (lf 3473693) (lf 3473693))) (node (node (lf 1319063) (lf 1008926176385433690) (lf 1319063) (lf 1319063)) (node (lf 15638012103) (lf 981897974504865844) (lf 15638012103) (lf 15638012103)) (node (lf 1639371844329750628) (lf 1004423677276291154) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3162443) (lf 6936804525309719674918) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 8560118005998136262698) (lf 1204359)) (node (lf 4362346513) (lf 837753097467133968) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 100063074844726) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242088) (lf 630578717038575624) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 2885787659) (lf 113260637044752) (lf 7453376421863937851452) (lf 2885787659)) (node (lf 32439284424723) (lf 900803493190025240) (lf 32439284424723) (lf 32439284424723)) (node (lf 7852302357) (lf 9298140915524447191126) (lf 7852302357) (lf 7852302357)) (node (lf 8389615707) (lf 945830696323792904) (lf 8389615707) (lf 8389615707))) (node (node (lf 83417800140907063963435012) (lf 123158389325870) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953542169) (lf 1008892084880834588) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101304989) (lf 1044957719029415956) (lf 15101304989) (lf 15101304989)) (node (lf 2105473) (lf 6936723450620822208532) (lf 2105473) (lf 2105473))) (node (node (lf 14698373275) (lf 117660831105088) (lf 14698373275) (lf 14698373275)) (node (lf 1597507) (lf 1008919572671741998) (lf 1597507) (lf 1597507)) (node (lf 16577798375) (lf 1062954527768805432) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 1062947375842476068) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3375473) (lf 828760195756130354) (lf 4630618117)) (node (lf 1315106070263537698) (lf 3490037776) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1062970471896088716) (lf 1116994970222854202) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846315731) (lf 8707529810309797806088) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887580933094851559428) (lf 89620398735384) (lf 891820486144081988) (lf 9887580933094851559428)) (node (lf 33538661834789) (lf 1134990677303001112) (lf 33538661834789) (lf 33538661834789)) (node (lf 6510272585) (lf 860268901815189512) (lf 6510272585) (lf 6510272585)) (node (lf 2072701) (lf 801717702841630732) (lf 2072701) (lf 2072701))) (node (node (lf 5838921751) (lf 109955995164724) (lf 5838921751) (lf 5838921751)) (node (lf 33539064422427) (lf 1116978477548437532) (lf 33539064422427) (lf 33539064422427)) (node (lf 1153045214564941984) (lf 115461539381284) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3187075) (lf 8707664924895688933396) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663780156267462668) (lf 981894680869027912) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630279) (lf 900819985864507444) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044872) (lf 945863686705791044) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3506487) (lf 1062952873400696868) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617434119) (lf 3506557) (lf 8707908135768241799218) (lf 2617434119)) (node (lf 1515657) (lf 119852807651344) (lf 1515657) (lf 1515657)) (node (lf 15034073288) (lf 1008923970718318656) (lf 15034073288) (lf 15034073288)) (node (lf 8121147447) (lf 6789203534629336137736) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 1134996726496591896) (lf 990907374527807570) (lf 13892706443)) (node (lf 93089501971846011145191444) (lf 7896107267041817853976) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1794139) (lf 105012755988492) (lf 1794139) (lf 1794139)) (node (lf 1153060609606910172) (lf 8117396131735627300876) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3825410069) (lf 138546787147828) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029082) (lf 4295393326) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 1004423674323501094) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 8117450179329202356244) (lf 3293453) (lf 3293453))) (node (node (lf 8117414155484147122316) (lf 113260637323342) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259987013) (lf 123151745286196) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 1062958376529264710) (lf 16040960235) (lf 16040960235)) (node (lf 3506497) (lf 1062970465587003428) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40133315338245) (lf 123156241842243) (lf 8117477220718175928376) (lf 40133315338245)) (node (lf 1548429) (lf 113257214492688) (lf 1548429) (lf 1548429)) (node (lf 679957) (lf 9150548940839411433544) (lf 679957) (lf 679957)) (node (lf 8121147497) (lf 7453331357280361742344) (lf 8121147497) (lf 8121147497))) (node (node (lf 10403094675) (lf 1116982328255512604) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 9298275989428408090648) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 76973599350796) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 1062926485658894348) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269787) (lf 900822190994817082) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 102262098051118) (lf 16980091067) (lf 16980091067)) (node (lf 7315693605) (lf 1004410480989077554) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 801731996492808228) (lf 3408159) (lf 3408159))) (node (node (lf 1269911) (lf 1135026963804553306) (lf 1269911) (lf 1269911)) (node (lf 13490495625) (lf 1008923970718318644) (lf 13490495625) (lf 13490495625)) (node (lf 16980484331) (lf 115461539659858) (lf 16980484331) (lf 16980484331)) (node (lf 3359055) (lf 7305757421183091310630) (lf 3359055) (lf 3359055)))))))
set_option maxRecDepth 524288 in
private def p30626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeac1eb44b58a6612d2259c533096512c629984b0860f0e4c183430b87260c2a15ac23b05690abe11d82ae856708ec1594275847209d21ecc3ab07b10f561d583d487a30eac1e843d387560f4a23ac3af08e912b629984ac895f14cc257453f8a5e14fa27cc53109f113d629884f489e714c427944f78a6213da8fac3ab23e947ce19991f28b530ebc2d4476d8a661db20f0c23b03c145461c99150a3f7074c094477190a21dc23bfc77f03e51ef642887bca3f3064c0eb51f7845205ea033c06700e610128fac0730b560f628f9c3930cde051418550f7833643da8f8c47d092e124c7ae4473875e11ca8edc14723b547be10a836923db060c0dd51eb842e207c0dd877b8fc61dea8f4c18d0d52118c27351e78d620d721dec04b0779479626a84cd09762bb28f1c393028a0c1a427c851109d389e8f18e27036606d470e4e279c7606bc71351e39c6a388c0d88e80a3c33d9423f90c6a3bf1c0c38586de88e7190c23951dd832203240eb51db8a6619d41e584b288e7043423951d98a5e08a439b853e86bf0e441af51d783ea07fc0b951d5845214fa3d3c7d50f4d474e8e6822503fe076a8e8d1091936118c65051cf820611d22d4c5310a6611ba2d2c5a90b4a1c72151c235054547361128172a3970ebc0818472a3931ac41af51c78bb208cc8af51c5875e11ca8e1c59300b616f404391c1905e1d564098754a28318943d4d1410f5146fe06a82908e9b166431982f30aa6093c3a6882886c30e441b051bd87221ac41b051bb832607728dcc7210c961b4a8dbc5770b7946d6119809f04dd46ce202844b07b146c68838404a35f137463d51ad8992130c2638c8c978f44f43ac4aad95822ab48d68bbd064a2f1a8d6c319063a2f8a556cac1157a2ab418d8ab0a3571c2c3808694a3531c8c36951a7828e12c2899c3a50bba44cc8d151a583ea07fc0ba51a38466029413747eb90261faa74ec1f503fe05ea3b7c8130edd2096412849d090a3a7a412ce9d09163a8235ec55f0ac21af23d1c11d03751d9e110872f0a4e184c1c780d50672205440c8865108a1df43d488630ece210c8d0829101d603b4311862504ce165402c809f006617642b9826f0f4a1e8c409884d0e8e20943cc80110aa6093c09d866303e61bfc0bf869906c14686309838f01aa0a3a8cfc72707314676293872f0a71458e2bd9162a33715fc2ec8233013e09141369199a27a1e228cbd17f0e6a1c728cac0a504d91ece42a87b282fb05f42c1857f21a105f67e5857b1f9905e60bc81f702f9464e086847685fb0e3417e51918ea21f9a8b7c38922dd463e01c83b4855700bc88782ab061546363eb918b90ca1ea28c4c5270a7206e48c3c817230b21743ba5183828e05ea8c0c62522821ffa8bfc6ad0d5615ba8bec5e50c3145ee0f580eaa2f3061427451778c2618928bac3830dcd45ce293822322de14e48b8c7df1037207440d516f84460e728b6c6a9031a0d320f0c643021a0ac20efc1df03ea07828afc55322be17ea121c579048545ae2cd8061078945a604288578f161d4642b87508d2f054c04346938d2e1c0c3495167906e1e328b2c6c90bf5458e36585faa2c3156c2aa83f907a9457e4198855104108fe117823e848b08bc01e8244a2bb175c2fb515b845e0b6412251598bb217da8abc22502ed45561da85fb229b1fa441bc84d106d1e7e8a6879e8e931fac3a491538f2209028a8c67902a20c2a8a4c0a92291453e11782448fef1fdc8a6c8550fc9452e3fb88550f11452600e8015014e02648a3c16d02ce083a8a2c58305ba09123b6c67902a212c22fec78f107a1db2097c0c50fee21543ac4129825e005c09445f98bfa150c2fc513f8bae17ea3cac0ff01fa083a374c5bd227e1e52373c6e70e021ba23ced10d02f51d363a6879c8fe7204c3f95129a2521e7a8a1c6ff0c4a218c8a0c865107d1fbe42a87f68e7f1cfc3f7513f90aa20aa89ec8550f3d44ee012812ca2731fc43fc51358bb244d289bc147041d1f163a687c4905b16f43a1c74310591fc63a187f08f6b0ea41de47978f2e215c3da5135906617ea899c41122631fec3d2511f807200dc0198031223e3b14765912f87520ff41de512d8bf644ae3fb912990aa20ca893c7230c49449642b8796a247040409647fb8e921fea890c79710ae1e8288fcec50b123b2a88ec8550f291f063ca88550f81446e42687a2a23316542de5117820604b288ac819222721143b351118296053c017510f829a0524017510d82860504017510b81aa03b21cdc38907352b2e08082b095832b2c8858323062e2b02885cacb18420c5456d4acb86420c4c18f8acaa213133c26684b715e1441e1eb845707b144160fb81ff03b9440e112814502f5008e11b80230ac60952880c1f90402077287fd08905b23eb2120c22f048143ee11b85610552095287ac2b721f643d2769ced31d860b1c77450fba1f63f0415c9048a1ef1c24380827106c10ade87b82cf056e0b2c7d050fd8e121c040c9835ea1f70af41698f94a1eb43dc87a50f9820200bc2b582b2a1ef43dc16182d91f2543de7d982bf207d43d67d19033058e41b2879c7090e0e43c6035806f041d3276197814502f1326e64e84cd0976326a64ecca5096e3272877c04d025943b623d848d1ed943ae87590ed006600dc75450eda1d638b401e8e1ca1d700d401d80411c3d) (ReplayFast.packedGroup 6 0x148c8828abd23424a361338284a5171c0c38586e4a51317ec5e9c7611075256613a828492af30346088a6516d22f8c284822102b225644ab91ff22e21d9c5e952878ce21c72942c61508894a0e35a835f250318f438e527f8c2a0a3a93ec5bd24f71d0c3c552798ff61e1293bc03f018949d635c836097e31cc4591822714ca05645f8851f073646ec5e9c36b17a52af63d7918b0ed21f5c076916f00ee0c440b18abd044a05ea939c73d0f12453a8c4c0d50c26462291dc3772475301e06a80ea9647301c59152718a1a49b63928410980f29946038be31822084c0ac873117e2487c1b4837717a6305430586b10e6e14743724c0794ca30345f1821302b225644ab8c1124aa30549368369180e2f4a92ac37724a9301e5b480d50ece47fc0da850101d6301c3b1819f231649be8de8267234149b65328c0d24d7084c2859170a26f14cc89b52698e4e499e1cd86d524cb212c3ec522982460484017415982b230441b28be314ca1cc410f9228a4c7087c5f15261810203b23adc0c50b7a1d0c3ad5229a43e2fc63ee88430fbe20143b48bf082b348a41c18158a4bf1abc92bc1952461491e1119170a4533054606836514ca08849148be282b330440ac8a64a41b184c923415986ca2c8c5f192210fba210c3ef88050ed21cc40ac8c0d04262fc65f8920c82b33044532852717c6495c35f8b2306ca0dfc5e9815916d1491e3989246a4bb1e4c3f6525ba3161d8a92cd10f0619492606e844682b348843ee88430fae462c3ef87690e62060c10a838901aa184c14782912492493429c874b0c4a09ac05e805902b215cc1f785fb010e1d5c41d5257982a2c8c5f18a6516d230441b29255181a48843ee88430fbe20143b4872717e214e292ac2150a1a45c2929c6bb09f149460c081baa42f05141854bfb8c22485a5f8c45d08b22fc45fd8611249f035c22383e70c49493606a924b8736487407552498c26491e9109245a422188a921c77b10c149060de920301d548fe0fc820702e948f60a2830ca3a34744208517ba2f606f291dc727073548e60ca84f6a46f184422252358b560f5a919c1850a0e1a7c274485f8faa217a918c41709ed48be2bf922da3fa48ae8b385faa30f085c8c352298a1245c2913c419016d48964238624a447067c35d84f68ddf045c0dd46278e2612ca310c6270dde1882910c215243f1cc41cd521d8ed21f7a90dc73307354866203843ea30f47fc8c381bca2e31ccc1cd91710821485e06b8444a42b210c31252138c220f0422352118fc22122907c1850d3e118c273520d81da035c22c8bfaa4171044904c81b108d45e68bc80eca40f1ffc3b152058c2a0a42901d1130eed47a634f84e6a3c3081c0bd51d18daa470e4258816a37f47fc88a80ec8f4f1e9c3c3519f80c6019410751958e8e1e128c7c1f3104d4626075862322f31dac4245173879212ca8b2c0d701d9456e086864305654556009801f02594516369857b0da91d9e1c8876685570e4c155513387424552883d1e523a11d36118874ca1f30f9c8e1486d842e4622435d1f123c121a62bd916490cf0e248b94865847643e242ec52923d1216e052913290ab0e3c8df48518712467a426c3a1231d21162ee9194903b14a48bc481380824512407c58322b5090e1178242847b08bc11e439d87120e72147c38f051d09be119826e84db08cc1364415874a105229cc21f221510462938538878b0e8c1e242ff871a0bfa127c231049d0936118824c85230e3c148428b871e0a2a1a5c3a508210bee1c682fa85f30e3417c42a587160d2a146c38f051908d611a82a487330e241cc439787120e5a1cac38907291f8e1d59106876b0e841da43c387460f0a1e3c3a3078d13a629484e8888b14b422247818fc61e023f0c7e30fc11f463f187d08f631f8c3d8476b8fc61daa0f9c81d03e51de640e8778900b207440247d5903a203a3b4c81d0ed100463ea80108f271f543c947618faa1d823abc7d50ead1d1e40987468ebf204c3af4843908a210a401c84510051eb642287ac8f7321443dc484b90ba216a405c85d10151f2642e87c890472194411474b90ca1d2a404c86510111ffe43287fe8f8f21943e347bb90ca1eea41ec83d10951f4e41e87d28f8720f43e1475d909a1d72410c85510411cf642a873c8dff21a437f486390da1bfa414c8670dfd209e43586fe9047218c37f45539046154a410c8210aa51e1e41485528f0b209c2a941f38f0a07ca3c1c78303e51e063c381f28efb1e040f9474b8efa07ca008c74b00211d1e3a380108e8b1d1400847418e82004239ec73d00211dd610b85270a72205c42e8775030606ec42d86a10da6205443287c705920d32900c449083d0d461c5835086930e2c1a4434d87160d321a7c38b069d139e29484e6888714b422144478a5a111a207c3a5081d104e1d28412881b0e9420650ed892a43b28f3c39123cd0ef61d483bca3ab14bc8ea51a78a66469a8e4c3912391473e1d791cea3ff08848ce516f8e6645ba8d1c5dd2345464e3219192a3fb15fc122516180d245828b6c38b22d945ae1d1916a88ab14d422a44f18a6213c220fc3ad083d2b2e11d8aca86130e4c184430d87260c32187c393061d11be1d7846e86c70e441b1435d87220d721adc39106b5095611b8254855b08ec15642b184760ac223bc3af08ed11c61d7847087af)) (q (ReplayFast.packedGroup 6 0x35d4120809f0f121e443c6913d0ebe20dc13680c10bee17ec30987232282215298fc5d90bae35d49b18dec9837340c12c931f1836330c0198cdea63f4e0460d93932739306e60d931f273b10c469a4ce199c24d8c6774c1ba73a337c6a5931f1a6a4d646a48d03268a34ec9d18d290bb2108469e82030e2210b427b8d43013e08cc2b985930726096412b8cc31a5a016c1f393a50e9e1d64415883326f2355c2de913f064a0c742838c1aa74b0e8c39f88210e7a0f14314846501de128423b8d3ea7474d646a48573263e34d49b18d3d014210b46a182771a6206d436793a1818a2f4c89f539f9996016c6da539da63e10bc69a539b99960f9c6da53878f4a1d7c6ab531fa6b235242bb8d03268a09649c383b50fce1d0c12b8d3b1a5a1a2498f4ddda6b2340c9a283ed07c237729aac04126aa32fa9ccc6c9267d4e5e367933ea72b0cec6b45393808a00e4661539198320c7462c538f8ace09d29c6c0f301ea4e2e695932f1a7d4e2604f80a11ad24d8c6dc47a78bba1e9c8d1538787be0fb46665385a70a15e42bb8d34a70b371c2c28d488efb1ef43be538387da46da2dcc7430b714e0612c8d02a6ff0e441c9810105694df698b87a910a94dee69a84931a9d4dc60229371229d4de602d8086a6ef4d040ac53758d0a0562994c15326514dce009801f02554dc63c58743263d4dae1ef83ed26d502ae0558274a6df027c060536d84b2332a9b5c25919994da63a483b4a6cf1e4c1205365806e164c1f3805b07261d3c3c4882b010e090c2de8153064619f419b8d9ea6c70e449b0c5eb016a09d29afc7910f161cfc3aa874326bb0f1404384c90b794a8695085bca6b71764410535984b6340a9abc5dd06954d5601b80351a014d4e2bc927d04854d462c182c7229d215e42b8086a69f215c120534d8aea1a0c87c534b8a5a03740f953498b0638429a3c7470f214d161c993438b5601cc12a5341a6821a243438e10a68336743418da0a67f15fc8a79167227d4bb605092ed01894cf660681baa677058c043533981424cde3c893358ebe0312999c06907ad4cc605285dd082520f605080c48caf1e3c41e8656a65f0e441c9932d821a190c15a4d639ac203025eac36917a9355e04f80c49aab0cec693c5d92369340e6938d031aaa355c1638d629ac31d743c64d579aae09846b0532b83a243ba58acb17162a0dac59253298cfa0cda6b0cd570726358419b93278e121c5c3464d619aae358c6b083350d060562992c3e70b26016c1e25323812e05ea990c7090e2e1a3a98fc3df0b2646da98ec5a107ad355e6ab87090e2e358c348868702b14c6e081812a9abb2efc559831917ad340e1c8839303c24af46ae8d030916358a98cc4010b120ef298bc6130c450e2e1c586a110454c5698a8bd706d62f3298ac36f06ea30e2989c7312497087c92553118fc2218a235c56107aa11ac25a52818c824a0217dc65f052a0c5c17d530f808208f2986c229028e14fc38184b2a50b03749425271828e05d28e1c4ff0d3e1c9410b927106f2470a985c08710ae453a984c19f0d7613d2983c7390d214c1639c92fea43b48741ce530383061a841a651bd86fe46f2372c51d0e6e182c1bf86e4a6031c9427f8410a5ff089c29f4bf184422fc297ec7c910514bee3c98786a35f1844311477790861dda845d1af21161a1c87451af8d061a2484751ada35a2bdc57084c515d946b68d691af19414bce26684cb15c94bc697984d925e14be63088822a5ef054425a52f58d3e4742979d2f318fe136c56f52f38982130c57252f189ae12fc57852ef831e075a083c10b020e083a976c50708254bae34f850323514ba610d83750e4e0c7c1cc52e78722064c10752e583260d8220dc195083613da181d0fb0605489e0c880df244d4ad609f92b4a5c7174413252e1a57a43d296fc05102554b761a787c90fb14a5e94b83b4a437088c90d525f8a2e497a535c19323911eae1898a6a86a346843d58350a5b7087c8d0873123161f5c1ce52d9830a14143d149579046255a8bdc2130ed21de48bd52d781ae084c93892d5a22a03aa532ca6501d54b2e965819905594b4e02c824ea597078496582aea5a3045410881baa59f085c93852cd8a064172965c64109e94b2602480988293052418352c790062062962c0d106fa46ea961c3070ce60aca960c29522d94afe14a834ca57b040415652bb82a212ca95cc1470965470e8e186d2a3a31c948e852b7875e0eb427952b58cce0bf2959c41d033a13da591c6110ec61da43ff884716454ac604c92af803e0492956c13f0cce463a955c07701d94aa690380ec98971a8434f8c4aa54f03b490181ba8f571f243d552a580b216548ca47758a1a1dd28b9c14722e54a8e0c284e6a5431d0c2a95279888e11142c9927908254a7e0c3834ca53b03043b087eca53709bc02c92998e8e1e92928c11124a14a5e2de92958e861f9a949c7110dc94a460f184e6a51f1ae41398360a5070e4494152638092467c01752318d5e48c260ac1950a2a0772608c80b102d30363bc87de97e3035c0754be390b613a25b4c18f032200ba591c44707c61892181c3030561299688987829003202c4004957907e188a0acca6524c630444ab8b2302b203445b48c1517e22f8a5b4c51f157b182c373495792ae30346088a6516462da45f180d5182a08840ac80d10c16) (ReplayFast.packedGroup 6 0x492660c3db279a0f8c6f04cb199820f7c6894c1b848a35b401e820b0af214bc29a84230842306c6e487910fd6117c1ed83b51b8a21a46ea4cab995614046584c1b807a15e460d4d6d848a37e46838df9084610846b98d6d09024ecc6b74dc9807a37926bfc4250489354e08081248fd314bc29887e89a3f084c95347498fde4e02122cdc927ae09143a48d7f1aa602842eb820b0ae6386c35f85fb10721fac68f8df51bf9386e6e493d7048a1d2410585731aa635fc05085d71a3e37d429785310a4a068c06287610fda37f621693d91a71347e29785310f221e343af8d1e9beb082c3a48d531bcb15cc1204dbd87da21326bfcdf5276611f46f24d5b82e204a23f4c7ed0fd21d8468fc837018a17ec0d18d1e9aa700f401f842d1a711d269d98dfd08fa386a122cdc927ae091421c93b31aa509169d982448c7315e49b34245807a082c2bc8439048a18e46ea4245807a082c2bc82450c731d249ee4245841615e411793df087236f46e08d5b1afe0e9431c82c7048a1e2441085dd04f635b29efc43904164f3c13d8d53045e15e401e93db0f121e443f593dd1b7a37546e08d5b1ada0e9431685dd10414f769ec820aa7b700f49cf4d539a72354c2438d40a7b30fa41da45a98b520ed2233c73d08ce20829ebd3d71b913306299853507b60fb41e9806919814f5e9eb842d1a1d4f5e2498d249b93372468d93d5891e34929e9cb490a0232326e4cdc9276611e46dbc48f1c01356e29985350b2a164c6ad91f51b6d4f469d98dc09c2b04041594dc99c1a4ecc23e8df69abf357c8fa8dda8e2b00f412042458af20912097c12f082516a63f687610189082e6e48e1527661c54105853303fa14c423885a9002e15643da83ff02e9441e1f887b49bf314c429a85eb816a17ac20f4d1f8d7e149238ac7070e2a4f443468d1f220e4ecc6fc51078a5e14cc29891069c2b37e423e8e14a7a3125c70a53cf8a6614c48c953cd8a6614c429a83d107a6157c00e841ea7930404095527f81ba49fa6e4cdc927924ecc6fc84871c294f2e10b9209a41210429e4cd1f093e38529e3c75d0ea54f163988611043e4f0e9dd839ca7831cbc8ff9209a41218929dfc75d0e894bf635492fd25814ef63988396a77748543ee53b9a4ca1b4a9dbd34f01114ed62648bfea76714cc29893b1820611c28c9c3af23254ebe03483d2a75b1cdc29092fea7571aec0cf8360a4cf1c9c34f9266a46b01cc91a53a9865e0c322ddd2950b754e9e1f4857726d538c671882c7059238b2718ce3105ba390a31ac6350c720d329d2c5a107a9454e3af9152a737012c028847f27354e8e35784f0a73f15e4120539d814203029cdc47d1c814e4e2ca805904994e0605085d706950f0e2c983e700b60f0a9b6c59525a54d962c983e70b794d7e8928740a3330b1416b8e6b1d0e0acc19c83531cba1764120919923694d6638587030dc14bde33c92f6a25b02842eb912d06954c3e01e80371c49362e892878a9a1b1614022914e815702ac6868d8aa2c7160c317914f05461ecc3c44d8b84fe33a2686c0ab04fe34326bbd23b0e961f5a691c7931a1716140228240815702ac6d18d0b093e36c2055c0ab19d2343666e849f19f902ae9bd8dff015634346ff8d7d01e6010415f8cb9087a08c41c88387072609e46b4833b12662d745e58bbb050e0bc4124930f0f121cf452a80a326b132de174832a8bc7057404340ab8156342424f8d8a81570afc65b80ab093e09e46bb40ab8b0a011468285e3015634842e9914f0f1a20dc8b18d22996f0afc2c28045087a0e441c383930676453c5ae8bcb17761e2414382f1227a125465b828314aa348410f85d904de028c53248538fc2214a9aec72d07394d6610f8a64a68b447412652ed8ac215642e851678b4217428a0c5870ba137fe9978dff1b7e11f46e84dffa65e37fa055c391015537fe249847b1bfd377621e824704c9368602c80869b334cbc6d084871b31376600b801f0131178e1c885e30155375e2458d0c90d317644344db5a2ce17da681c3e726f110f66da8431087933b62fb8c1ba6ce20ea21ecddd1b6a450460d843d0af2340c9a28421085a09049ac87890f221e346768dd71bb21fbc3af883725d94d6668182591bba450460d843d0af209049ac8cbd0f1a20dc3c8875f0f121fbc6da842d0842450460d843d0af2334466792eda27e175c97653599836450421e857904821e2c3a187910eaa1e2439f8ddf8b260f9c02d935c9bbb37748a08c1b087a15e468193451bbe164c12c8cd707ce016c9b2935f048137762178db5a282306c21e85791a064d149ac807704821e243c8878b0e7e1d543f587431bba36d49cf939b0b264d729acd141183610f42bc82412282306c21e85791a064d143c887eb26b24db4681536b8d1216f29acd36b076945066818259183600dc01e8045199610c465e443d9a0609649ac8cd5228210f49c98dc71bba1fb43c9938118354e4e2189140887b306c9ac93850afe10f47075141a6b24504707939326b210bc9c25393a6b245047078c1b19aa00dc12093590f221fac6ee842f1b8d377660d80371bb945069ac8cf91836335401b857f263e45046f680a127261e243c8878d0fde1d7c3f58837082603142fd85071c0610b46e38ddd9bba0ed29c9cc1b0afe4e0601b8240a2834d6498f8c1b19f215fc66a803726c6))) (q (q (ReplayFast.packedGroup 6 0x527659d8c3b06e231aa17cc13705f1526e1b58b2ea9333c5c1648f9ea92f1cac3968c66a79b04749e65495858e3cfaa32c52b28c93a0e74183e907de39ea741d09907d63a0aa49c37918e1524656f84bb15c92bc626984d109722bc22f3c5e704e9508ea118be0a91f0b0481f52f1a0da3d0c164903298cb2d042808c64a35b4bc48d642aba7c20aaaa01d45928052cd61b3837306ea2cd2a46c32506422acaa3dc321185551e6a3c84bb28f546ce8d985a30809522e26b84c118a551ae10a837328d630340db548986e60dd45ac548796020ddc5b54b5786e60dd4588471986e60dd45ab45a58e361c3438c87050b49521686590e507be4352a41c013002a038aa40c10906aa0ab2a3fc06d07a951f614a92b4a7cb1c1438992b927ca14faa3dc4b918b151e663084d118a54f962d193e48b4b169412a5461936e266c4cf88ed12fa1c84324852d0cba5182549ca93023a2ae2a3bc4cf09a63232a3ac239047626848c8897aa8e706140f95471898a2adaa37c8c3063a259aa36c37325b150d640287dea7cb50d49f2546b842a0dcc1cc54698ac2159c30c5467863e0562921c50f2485519632e838aa8c708dc11d8308a8c30e2c350837110b21b4aa2fc52b241e1a7c40588288b3b16742e85169806e45a46e7545d809a049aa2dc4b1095a053c1ea5459875e0eac256545784760ebc321856ea8ab173c34a5403a22212ca9f2d40307a20f54938801f27ca07140965453832a0762a28c217146d513e28b84f6a87312cca1c84aca89b32543278bf2a897046408b8b00a8931a7c0c292438da6490c0dd54478c9219540ac42a58d420a92a22c7bd05f9510e08b81bea883065428c84f68a37146c91c53bfa77e0312a1fc65f25fb14a497e543d82a20c3aa0fc11702322c82a0ac7050e261a3297ec38d25f947ae8f584109e7b3cf4a0f943d1fc938c67189414a87b0b2416e8f9c9cd3393c1638e68a87713542698c90a873052c23a4f69804a06447b4543783fe0c3a3a8c13727e91d063a88740a86b004c1ea541f9e7a3c5279dcf3b283d4ede01b93b687930f2430c54338d9e1b2c84454318d82208aa17c19f032e11d2a16c0371b9e0f9c02d9168a85705441865345a68a1e2231bc63710414da60229368a22b44540745429842a0ddc428536f90161f6285ec03d22a64dba001c03d22a6000a74cd0bd1d320f7474850bd87d60f9485e4e319c6239041628e6a8383452c20941bf837e078c0e054278caa04647a047758e4a1dd2a12ca69062e295aa11cad9064631b2a10c2c91e05507e7e98f0d05923e62a0ec04b0131506e28b86dea833197c988541795b6133c6345191833e0d8a044d191011150567188e52a8273a6c75283df1d254bce26792f2a8231c34382851d0dbd503e32f8137231d3dfe1648f7ea81b1d543d2540b8d3e208a890d121049950263cd87f322d55016a028e4907ba392aa02c3e507d63f0a9d2c0152809031e01a8e4881871e540924003818e000c0614085807202121fdc3fb00d24e92042c085280f46444264841909e2102a02c01d0131500e03483d4a7b3078425845bb8b760ed29a7c037269d35b62bb8d6c8f4f0e943d342ab8ad60aaa899c57d22654df610f93d8a2c70b1c8b152f589fe4bd29b8c61326f949362bb9370860701bc18151e5843e49323bac36f0ee9177e2ce85dea2134794884535b84424d6a9d3c595274d50062be913ea6970e3c9a54c07843e301a8b8c22122e1483e282920e9963161465853e1829a4f829d4c14527514c3e022930ea6070dc498146e58d621b9220dc519083548ee10a923a982b089c60a52318a2e48c29ffc2292305495e28c9256908b08cc4224813845e204a9fec19306c536f62bb8dbca7f7027c2ec826ca7f31e5409652bb8cf24aea9fbc59d0b3e1c7265bc2b9196d4fd632f82fca7e710449638446a7e3065427a53ef85a20b5472953ed8ac6156c2e844698d6611a29f5c07107a54fa60ff81f703b111a60ca84690a3213d2235c01f029611aa2efc5df0b0e15ba9f3c5a307a94f9638d87130a66053c25993e380da083a9f0c25106194f7e9ee8c8f09a62be29eec4cb099e2b9a9ecc395231a21527b4c12b03b13cee79d82c7058a3da279dcf3b05ba415279ed3d920c20b7479e53d9858e0b147bd534fa69e020a467d2810565233646688cf0add4f5e10a821f0436285a9e6c119152d4ed69da811d022e2ac29daca8f02322c5a9d7c36706d22c7a884d10915ee442425e8ca0a6cf0a54170524f8c22035c3ef87dd0ed22014421924f01d94d6e06a92d523fd219e3998866a617035c3088446a54f1c1438686dea52b1cd434651b78c224f0270dc217037537f610b81bc9beb156400b87b49bc337846f2c495092e37526f0c42d0922125c7064dcf806e4e7a6e4c639106135fe01b80591a834d3c0434d398a6614d49d74d07806e01649854cc199824ed455c4cc18982136c55b4cb1808a0ed2655c04f0f69306e119857326b51fa66558b56848b091421282450416330460d8d391bf2341c2b984291a1e00fc65887e9076934e660d82451a36349424c84211a1d306e60d82450846351c6a084211a7135069d984811a811fa62ec809f007e1fa26b7d295236d35b61f492969a9b00cc87c4cc19a9a306e122820b1afe306c2bc8cc1007a09043c887eb076a10846e74d13804a) (ReplayFast.packedGroup 6 0x2a0e39c853e9283120424c90e090af087ca7f4023844e147c068950d258a117422c853f0e721c0c38f93ad02a6215c0ee83651896008c4a08a87097632024a0cc77128251e419083970fae12ec6398a7518862e5c2968615071619fc9e28c7c928354645f74023844e147c068950d275a14fc38f87030e72116422e92c510ae312c0ee836500460564a3c84c51931008e28f93ad044e14fc39c845908ba4b14068871f0e06215c0ee83652a1a312c4a081210e121c0429780230116096412f914702ce038c18692b3055a51e42688a8309720c4c6174c4b844e147c22e84590a7e1c243808703189644da011c86509a2008a625d2b9234e51fc036856101c64acc8e74c318c26529a432c32f2205008e28f82270a7e1ce422c80d1275a1c7c381845d258a215c0ee83650caa09dca86812302421c041568c63189608dc12b90f300461e748c1817b07a64acca6588651506108418994850a0630c2631c65527da09848c192e302f61e74a6593eb083a1084a028a8308e20ae482c847920b9312e32a80d1044e147c0ee836508b214fc39c87090e021c7c2978265062205a41078a83256648e4071842100da504c5f5c3ef07d6433a541c655189621941cb87d910961b4c2818ca91506325c10f924e90cb195461f8c2118c60a549664857aa1a04840a981ff03860654432817b06220cbc1308257055a215c448894109a25304a8d494189a22a1a448c4d102b1215e42b815914b22fbc5b08bd717e62f345f58bbf071e184c10f839d0d4214a4a0c485790ae2a1c6498c49173a32246168c4f0c2650fa42bd3151da631dc3258fc1200a42dc743803d1b9e016442b48658322070c0ff81230116096412f886521ea0c340ac88912a4248a42688940aa4324d44a9892d127a250c18d85b7278954360ec93e92a1a4692a8fc21f0735546698a951916c135868d98d611aad31de62c8c9118ee2e6c53d87270c26087c8f294ff073617cc3ef87dd0ed220144218539249235343125519aa322f345f4861328ca1f5a64ccc0114ba547c5fa4c4f98b60d9c6244a8782b2313c5438c71192a326465a83672a3b087ca8e551b8caa546c7748e8718c6325c6548a8301ce5476398951caa3f087ca8ed24f0735546e32a8503216554665eb8a59043e487a3d4c61305221ea4a5355178c26188c3d48290a94f1ca4a5355158c2a4a14a698290aa27140c23190deaa234874075550f828a05ca2fec041229e17f408f52e3846e15942ae92e2aa1b097c0bb550b8c2253fa448c88f112248a2a84c0d72625533611d8141028a5332a83c383157954161ba872727724ba2a64c7db0fae1ef43e394c905f9540e12b830ea9e30cbc90b54dfa4fe4a14a69c8050f5d49163989245072d52f61178059268f4d1c11e53cb8e5e4f2aa4ed4d329390c0e0828302a9531614a7854978bde537aa15c72b29514f9e10c94bc8ea31ca4a4b431d863a1d42924c615249111ae338846aa36715fc38a451b8d5e146a535c6792855106e35b841a87030e045355199807a4662233c3a708cd46c6a6a91b098ff53548d94c7b98f6323425b8c7e9ee3112c9f34c7b899a31ea435c86b23e2125423d8f70aa03162c1de44ef816613bc0d0520b8e5e482c31154fda9fa538a80dc5d70bb2406a30cc5a308961862a7fd21f29fb4844a6b5357814a4d5aa7dc47f0922437a7b6c497091e11f47b654f980c24652a7bcfd91e26122c7f054f588f63f6a7c3c05900b63e1a7a4cf451e9e121c7a4525d9a1a497465854f38af243a2a78c57d0aee3f8aa77c5790afe16148664489a9de127c2449082a9df41ec245907298f712ec63d54ed80b24d3aa75c4cf15a153a663d84bd15c14826397920888a311448be54e788f6124c74f4089909a00e404450c5a9ce434423e90c4a9cf11ec24990e2821b190c08654e5808238da944c5d9013e4a2406054df8afa05f2a48caf129214eee39893bb2441505ea0b84d529bd041e0838470a94f16dc3125491a922135425e8c7ea8df51bca535477830a140470d52f3a5e651dc57084d115ed538e398839ca9c316149b454df899a2b5aa55c4b3235951bea55832528dd5376a3b92f315ad536e2ca93528c3f1cc430f94d9a422487aa6bc7310c4553561d583a90809534ea69836b06ee2cc2a69cc4d06d22d52a68c69f030a141c27354a7a94e2372599d4d106d60ddc59954d196b20da462754b18e2652c21e4c5a30791533e3dc9366a99b0ac42b5910ca99707fc10380b722194fd69fa94c983d20d32539ca7306f2295aa63d15b25ed5316030824e987b0dd461e46ef8a1e1bbaa61c1f70a7d2d061b6836f168148e628a9238a9830dd41b78c3ea9531cb4a5454bf81ae03545cf54bd8436084451b54bb97ca0c5c6114b3989fe2ce2901cb9316be0dbc5bb4c3d86de30f2303c6070add445688a841081d3480c07454ada95a2b42086c10d08e952e628986dea96b52d4a5bd4b714e20c8c51054b7863e0c8451754b582b2295c1928a1aa84b0c8418d8b5a96eb0c4c5ba47ab8f56509453847ab8f560c8418d8a528f571eac0ac54b38e4a4fca51eca3d06ea0ddc51a4a3d947a0dcc53343cf879e01d2a58c44b257152be2eb915ea8ef1354a3b54ad86462f5aa55d46f063622eaa54c72118d5529e4d9831912ed52961b68c3ea9470db461c54a184e202daa4fc72d0731)) (q (ReplayFast.packedGroup 6 0xdbc566531195760c4c56c52a9a5523d4496ec4931eb54aa624a8497213931061bc8c40a50f41cc23e907a95932f14564831f183d48b67b2848f1ebd466e2d3866d07b144ae7d786831f6544a68ad91509e93051c769c66d0961383635192a29bf3085c2808410880718bc15e84029bef19e4a1e4d6f87da35bc6de46338c663f32275c4eb021937ae9c38d269bc316549b54ddb80b24cea232c05b074e1cfc39e84652649375e2d5825722a209526e8d2b308e9372e16382d905ba3cda6e3cdc7058a0b5c8244dc79eb60afc7a04dc5a166127c84b444581ae08541c4852d29c64f143ef9473088936fe1148145065e4c8a3bec66f1da511163ee88430fbe20143b48731043e46bc30880d70ae6111407585d7017617ec8958412863b04dc3be831c9b730da49104db58bf644a48d14da3a98e45426cac09714352cb62fd94c110752c5658a8b3516822cb26c1c0d103b935566aa82bf227a1e248fe4d7d852a40ca6b9c533250d35a687a81589abf1dd40ac4d4783060d2269ac355056933a6024947699970e3409b87809823035c954930a89d3104460884e899730da4910818325b92eee379834c92ab0dbc9fa448989123d2249bc579047d24ce2e285cb0add24be11c82848c673ce482782c51ec917d62c2857920ed0ca623d84931ded0c9e337830a85472da40eb424d812e05e205fd35f0499003e2ec91fd0f1244f4137878d106e1e3c3e187910ebe1ecc8cd8287051215fc01e85d906860d1431782e90546003c00380f70e9a0ca405f821504220c9a05fc0bf043e2c9a194c1f30fbe209c1948c23243e17d2194c7270e420ca2041cd35087a08c465c8391070e0e4c6b980830c66368c15f8b5d17762f2c49982e905e60bc41248d9504c2097c9c28ccb14aa2f4411f8037043e0354a71861325b61cc43c487df0fae07cc41185db28e118ce0418d3504ee09fc1408d6919d2372c19ecd27227a1e248d940839ae634d419e8ce9007a020c1638dd0867b09e413f8d46810735cc69a839101060cec6b4936104f609e46dc8dcb19d2175c2bf91fd271248b43c883712669020e3198393070e10f465c8d351ae60cf46ca82311b4609dc13f82811ad233a46e58345271247f48cd87890f220a243aa892f05e6092439e893704c2097c6e38ccb12aa18749888082925f34d413f8ce9271210f41c9892f1abd18ce1c98387087a32e469a8d73067a3654118800f053e0a845ad86331b4609dc13f82811ad233a46e5826b0afe47f43c488210b2a09846e346339ae60e4c14f8bbd0e221c241b2833b06d635a45e4827b0dc10cf6174823d16b62ef43c4911d0f66294c5e2821f01aa184c39886330546001c0c380f7049e07cc3c085990fbe218c19e951e8c67035410f854b0d4a18cc12786ff1046218c02f87d70f5a1e04a8f833f051d35ce1c883931afa374499692bd1bae36fa6afd4bd04be332a6a3d3951b4534e622483fa9a3715fc6da91b299ef0e441c982ac99a71e5402493f9025607148a345358436087c51544718bb217ea201c59505d216f4415911d0f66093c00382a2848b08cc04f873c81df03bc6a3420b846253e2077c20b1b8a10c4077420b84164da4669420b8b0a0114122820b04821e443f583b507b60f7c69c8dda848b14bc29a840308bd03be67b80ef19a611c46e28de126320912238ce0d093e121c9b28d1a81df33dc01e822f0a6614c46af8e0d0b06360c6f58df91ae6027c1208789084237141d0873d090e03bc2388df6a53b4a744264d839c1a160c67b80a1074a357c01e822f0a5e14d412093690f12371439e8d83279e09126afc5330a6a016402d8d5eaa4f128c99253cf87fa117a9b4c58526d20f6c299853507da0f8410595191bb54d969d98df69b0703d40798d83279e37da9a2c58507d64da2890c09f268a150c2a0912104d94d1612093450f12152489e826ca4f715e46e7927b26c94d169a28240a7eb0c5c14a86a10e42192c9fa87b710b24d9c24886d2a7eb1eec3e393f4a99f533c3e552a38a0a4a8aa8cc5a107a106760ce9518aa4b051ca91c22502e9527e3699265293d54860cf86bb06bd546e43087e1073554660cc802ea4a7067c92946b78d661adc2b7551580a21ed2207c03f081e1fdc1da44158a5a14a405285dd082954360e9812caa0f19b434654c18f2646caa42d12d0caa47f2915c5d92455103e29685290142103aa3bc103005d51c689e80a304de061c39e4083aa3e0e6c10d8082a8b71a241f785c0a89b148ca8344138bae104a9e5c6110a164f2aa1fc0dd2a2950e61c9866f0e39508641186c50c454fb60399420a1e343c412a4f39a7da0b741638f389daf3b241638ed6a84316ac1ea54198cea12caa09c15909ba51c29f6cf0b05923e5a971d281055d4b36a23944c92c3511c50a864f12c14ace31f863b0e3912d6338871d0c7e12d291cc4831f893f662438fd8a43b126424f8f12a40b037490250f386ee51da870d1850fb20e5282cc66b0cd215ba303c61310a9180630086068b93087c2e44f8b8cde0ccc9834ed3866648f22e4d21d01d9170e2e185c89953098c34945c98b9245fa64cc7350dbd325e75482c91d7d31dea108f8a98e719b4259446d88da13e2631c5890f69313e2aa855928b650e423a801f07a9312e2d3871c98874c546274b97a34a0762543c6110c262e522c5c58b0f69) (ReplayFast.packedGroup 6 0xca61948eeb08fa3bc24bbc8ed12ee266e1d7899e93131efc47683af133626244bb899f88f6124c8574989896e281c0dc836906ee26244cf8a0a933713ec4f889e90372266c1b48377130627cc4cfc6b10e6a182c370499b83721ccc4cd899f13ca061499d499f842e0eb41d792531306060c8f5499b87520ebc23f8495212925de1d483ab075e4254251909092534cf4a8f47bf87560eb41d792f728b212bca2994a10cb21c2c389813103fe081c27c845528de22ec17e87bf12ee23744fe89e1133624041088185269624a24cdd45329422374267851f140d25de26689772942265e26a88d492ef25dc458d4a109aa147c4584977875e528401683a90036068c093886a91770eac1d794a128a64bdc45d84d512ed25f6a50945312fa2374266851d11a925f6a2984d5099e14745034967842a06140dd49398d3e1c9c369490d8142177413748ed805a0ea400d83af2a1a21aa461c66f0611226688e84668fef1fdc9c0487583260d6a074c1bf042603a2414c22f007a0284939481d845e15fc2eb92fb229d20365ea8b34901700f489047c9806e15fc676477f8afa21323bdc61312511d96a0380868a431c2c38086908a271cd434844678b3653121cfc51723e106e623389b7121a0e3c44c80d513560e7c05c81b923e2268c2948513134e14844768213030a116422e80eb14ca266c4cb8763101a1ffc909452181a20e7a289c467136e06e48f889a3073e02e44d5890d11324d6c28080d111d906e61cf80b91356226448684fb03724d6c4d3439f88ce26dc1cf89a70a3a54bc233860b136d06e623389b70a26268c486889901aa13ec29088ed042606140758765230a06e408e8938873f26ac44c890d0efe13ec9ad8467136e0e7c28b89a2873f22644d58221121a184c27d920b0ef647fc23393c10ae644b440a918b10aa16548d085d9101226dc43a839f0a46457c47686a310391dfe4d58467136e47c4a9789a30bde13f43bf477b913208844d5872f121a184c06a8467136e21d41cf84fb241647fc9e093f3102a20642b9859323161ffc4049113234248dc076809f0bba00cc8af85fb0a46145c41988ed1346119470644a9844203aa233c4a911da230c28c89a310521dec4d38725113208842088819222620543e3918b121a03543e484670af61b2c29384a910160e3c1cf89ab0c2617c49ad91a101da208c42a803300b21d348b68dea91871f2446188298ef6269c25488ed09f613fca6044678f9217bc3bd89a70e4a2434414877b134e1c9440588990442104440b884b0da620644219113102a462c48680d50f92149c25488ed071e21d41d483af1356184c2f985f126b64684312942101da215404f8595298e00cc02c85191ade355c4d190c708ce1d62461c5ef0ef6269c392890d105354bc05c882911311f263e489aa90530354401c22125aa10423e4c77b134e1f2427d877e8f931dec4d384a911da4f3c4d184ff0eff2434309952b11311dee25488ed121a1dfc011877b118626ac39187c90bde226498b884708ba1da493089968f9312a4476851f01a254ba3bfc4a911da008c4618219113112a62548213113112a64be84a913661c844058803121a0e3ca63877f134e434c41487c926060a4c43181830ef60eb41d78781101a267c09c813f1186259c95b89a30a2213c438594f0a56f24341c784a91366531c390880b10061dfc4d390d310c625f40c1877b0f024adc406833903461afc2839460a56f1dfc22c89a6a1a714b422c899a92fb434c10888c312fa52844cf497d895226cc3908803121a0e3ca6383af075a25f4929945f1345434e40583af075a25f492989a3030a12a44d98721298e24341c788030a52218c3bd8781101a517c4cf480d826253e2405c3ad075e1a84a1e477f89521dfc4d94803921a184c4d5477f8982136c4cf94a111851dee48680d5113112a625489a7096e514c4cf44a99356514c4cf877b134612a444c477b8a224adc0fa8a828953141c34f81850a52084c48680d50c261c8c1c783ab075a0ebc907846328be2034405877b0efe1eb4401837109524684985885b21a5144e28991f0aa5f0ea41d6843e9b97372c6e3552d8bae082aa95c221241553562e794d4aa530eac1d7852b0a5a232ca3b89d6a9f30eac1d784aea9df53bc503872f141d53be394872b14054e8e7f08f9b057a3eb276bced71df547c61d683af27452166287850911f51dee1d483af102220243bd8859037646a408791f0900348dc400881ca98f0eac1d7865f0cba259c97b899ea9834f3c4d15243823a195492154a9a15a42c42409098a9430eac1d79477828e12baa39c2291505484e909899ea8a719b4a2c543d92fa1a7c92989a2a83f07fc0fb81daa7eb0ebc26584d309a212e446a8a071e9227a29e7c195256d4e565f8925b24fd4e2611292e697ab0ddc58a4b35962a2cd45ea5387844a514a0d0c017002a071c0d053699eb23efc16e90b885830b0416c8dc685830b0478c82c31e090b0616082db1f414d969b284dd09ae2ae29b2cbed09b62aca8fcc37d23f119e618685a70cf24cca9afc19b29414cee10b850123d54746286821723a102ce059841e9e73169c33693328c673ce431953358c12180c2b74a95a83e2a5408e8abaa62319bc39a869495932b249888319062a2f82991c14b1da53f2ea7794a91f9615cc7e44acd95ba)))) (q (q (q (ReplayFast.packedGroup 6 0x24141b9821512421cc44cd83990fbe1de48f7846109f60e0439b82810dbd118627d8abd07032484485892b111a238c10a8377120a21443ef87d70fba1de43e388430702245c46c8909070a4c0c23089771226246a230c10f059225f21c0c90b042a21443ec884b0fbe1f543bc87db0f7a266c1bb8237030a141c34f89ab23720e040dd84e7124a22cc16484610efa3d2448392b51229244e4858377042a1cc40c181b7017224bc22c85ef235e244a446c88d120a266e4858237063e0c8418988b3124a1df4483488d92562484482899b04fe26cc3ec884b1256242c4d3890906d6248444689b7123614248b849b7920a1a84485836b00560064113865525d646a448b84fb032a0764011812a936724ac48589a712120dac9de89209337242c4d3890906d64ef44cd89a712121a84485836b0e621f6442586550da1218643087e1247526ae283893890a3242c1ba823b046e21449748311062622cc8f18906934f08ec11c837d10e9268e19a85cf04c9267e30580d1125d266e11c85ef01a20a124cbc23b1e6a0b1c783498988ba1ed24c1cbbb05f925f611d8dc71f8123660cf88d892ef0ddc2868217005a43cc70d8909122e05fc46c46d98e5a172236bc6d90dd61b5a4b8c2a706c525ae81d8683207d25866478b450a0e320a4a3c5950af216f248fc72727720e5a480c27706c523ee01c913291eb124c23e90c091e3123c2468479218d1416282850f0a16329a476c37117c9237610b8215042629ba46cc23b04721aec1b148d3842a084c44b48cd8036081c06f80e102f633a40bb48cba7ae0e52458c731278522a692794e2914702042e448598a3a51ca408c45508bd15a630985688f7f0d9490d456b8e7251522b4c2470521156e1c481851aed13c6337830c875f00e43b243ab8d3a1a6c2a943a98c22529a1cfc741010d06e610d94e283131da429c41279e063ca41638f32805b0dc48f64029831247a200dc02900365284a2988d280530eac1d7801b095e07dc01494590e0614fc454401b8052049c1cf947309e200b400d8a0a805b13c40148127073e51cc2ad88fb03720ea41d791f113ee118c28290c10926437a00dc029024e0e7ca39855b005a006c42c812d0ad10e7e0dc88dd08ba13c41cf81b889e312dc0dc43ada88a1f2a0dcc55b11ea049c01483ad075e23b44f482290a7e06e4541871f0e021cdc10a89f109e227cc4f283770a1e1924a7d94488ad300a41d483af0ac743b47af847f2181156e2ad812700524c143df8029260a12dc25c88108ab7049c2ad84b700524f3c1d784bb140e27f48ec8a1512c2544a2adc1271196008c4f44127805215ac2ad85690ac622c445188cd13d2049c98288d8824f228c47a85690ac6156c2b588cd005200b41d4801b075e049c08b88e1a1da3d7c23c8f5c9147228c4d348dd897212ec4e64029886a00a246cc4d513e1231e943849308f6420a3dfc7bf118d235611281d703fe05da469c4cf1305232e26689f0918f4fd44de48b18a6e15ac2ad85690ac6269c26788cc9153514ca508997140d227619a824c90231efc4e1477b8e4e17221cfc4bb140d00a6408889d00524fd44e140299022232c463889d11a61dec295802905260ea41d5840508ae01dc45489dd01ae22c450589ab073e084c4d389f70976061450391f301da25c43b1813f0e9522c606b881111a622c43bd852b00520a4c27d872311aa23ec28c89a713ee12ec231869f140e47cc4b886671046209c3b187d5252203b246ac21301ae03b488987dd128d234e1c7891e919720443bd84b71405231e2d78811113a247c21988c7107e21248c587e1037222a439891a12a3e099c1b28284918f22c40dc88bb8e621892458c613123d227625b877a902311743bd88a300520a4c25c852b0a3a147c28889d51162262490784bb030a20444e691f312d611641c6813f113a26ec10980d70f0122c625c88f09147117425e84b9118d1dee451945329421dec45d88b1120122ee45d84d5099a235245dca07099e23723bdc3ab28b21c4c1d683af095e081c22a81ff0e1613e445d838d0cb25284a29897d12ee232ca7788d3140e27f450a8a0f0ef6149c34f8827103637e2469c21107560eb422a838d09b627dc4ee8a03141614a40c286110d3e503c06e891e9197235446e88d3119654a4470872b0d3e37e446c92f9102925de22e89769307133446e4977a8a625dc26a84d3139925dea50945311ba134446348a391da27a4451851f11e9228e47689e908ba26f44f6851d08b227cc45189d70e46084c9278947a47606e2476c56b0ab615a42b184cf099a132c46689f1137a1efe04b94d487030ddc9688c0d25d100a63df897711da23d4014838113e606e41ba894692a342bc23d909c870306e427d851f13d245c4451402989f64eb44f481b9248e15a42b1855b0ad64eb44f484cf119a13344f881b90e6a089401680290036251c1b3898307020ac4a66866f06661df40bd825d0d2923b64bb88ed133e26cc4d18951133526ce25b89ab8a4623ea4d3c4b7097a23524d1c4b7141525460dc8375096e25424cfc51f0972117447849018a3e24024c4c4b9138125de4bb84bb12ee1efc4c484cd13d12626268845d137925de3df88ed131225dc4cd899f0371266e1d483af1336425423e909c933f0ddc28e89f292ef26244bb81b906ee12e428e845d13a9) (ReplayFast.packedGroup 6 0x20fc07589bb29ad078e07c8349047608dc11c836903063fa4809921b0fae462c3e3834f0dea1aa435386a5051e035406d80d910de22940f1901705d2182c28b889325160c2214fc23b047203e48f3834911d2261c4bd8217112a03544c5861323421ebc4a2881b0ed2486c8ff81b501d5078e11c8f8f0476404c11b8fe9045a098412f90231cae16542bc80370f0a154c3a39125053e4b4a0c5c1e30a1a062a0f1c8f709fe23e20c5c50713e903e61a481e3062203e44da8a11115e184c398821f0df903e60f1891501f2085410f821b1116221c4d3832f066a2254449888f12aa22b207cc9150e4e078c188823b04720e7407c86990dea1a841ae898b128a225207cc9150e4e078c188839d0fae0d241c780f9065e0cd4471818b138225f444782f3115927061a482370472184c50689530c964094144900492fb1f5c3938349071e2514506895305e7197c3258db31045062e3eb87270692062c4b98613128903e648a872703c60c441ce87d7069203e40c582f30c260c4437ec94507390bce46b82f312e5062e1a4823b046e22ac44986131bee27044e688a1112a519445640f9922a1c9c0f18311073a03e43ef818b0dfa221c43787d70f8e1f7c3bc891503c6098412f88e3111e278444a88d9134e229444589638a0e4b4237ec39d128a0d2406a839d0fbe0e3c46b813703e64d2c29389df1402172422d8081138d062e1a4838f0dfa184c45588d701aa04dc0f940f98fae1f1c3ed87bd122a078c130825f06220d2411d823903d205fc1ad80f90df2184c4c5888111ae0dac0c3818b05e625cc17f89e105123e3c4ee8e5685e708ec11b8df7139a27ac2648a0c81f308ec11c817f06b607b40f587d910961f5c8c589150e4e078c130825f06920e3c148828f10461664179897d0cce197433088e301f21e5c1a18e6125a6362c4ea479792c627344c640f98476391c7ca92d30f2e0d0c07c823493ab1c9c01b823d04820dd42bf86530da125f6450894513d50bce3eb918b03d60d2414780a3052208ec11c817f06b61f1c11b8df705e621bc44a889306d6061c1a189e11f2a277473042f3847608dc6fb87d7231607ac1a48291071e1c9c0f688230b3208e40bf835b0f8e25144b9898b1102235c32f82f306d63e54730904513c200dc0409352928b1f7442187df0ed20d2411c94d71376301a48ac1e3069208ec11c89a90c2625144be817f06b625ec0c1818d11d626840688285182a17bc48a497d83c625144d487230692184c44b80d5125a0e3c11d823712fa25946fb89cd065e26744d788bf0a56197409c918e92fb24d40f1894513521c8c496826104be25f447589a386f2490a4bec723125a21dc1a48239134e03444bd828506de17bc4f087cd10864c5a4a2c89711a6086447588bf134e0cbc19a897b12ca24d44aa89ae83c708ec0f189f0925b1a6434f86a128e9078e4fb81e3069208ec11b82390e4e238c4ea888f128a254c10f951f0a56184c3ef87d72316268c0bf892d06b60c244be893093470d2444780d5071e08ec11b89fd134607ca178c7c70c261a841a6838b04d61b442f9874c83c708ec11b82391bee27cc50182f102fe0d6c0f1895d12f2263c4ebc36713ad078e11d82371bee27cc50182f103c61c9c471839b0fae43d4496d18b047608e40bf835b06920e3c447892d12a624c48d086130d420d0c411885505da40ca501c23b046e27dc4718d7b1ab2364469982e9057224b24fbc23b21ea2572178c9f3047608dc6fb8349071e08e44fb895d142222bc4bc86130e62087c18994e30fbe1f5c4f682f110460d9c34c835d131d27de4f9823b046e37dc47189f7042a48ec3ef87d7231643d44fe42f186920e3c11d823704720c4c8198ff7202e0bc414381f293fb0d241c7823b111e24b44a980d50c2607cc14882f105d640ca4fbc9f311c61c9c11d82371bee0d2487a888f125a254c472951f0c26269c3eb89ed071624c2471c37511c527ce11d89f1a1ea24d24f6c7d723161f7c1c780d5043e21544f4c2f703e52796393951f2476222a430c97913ca218447349e591ce258c4d588d912dd245648a89a493670d344d9834e93c30d2411d822d046e08e414a90131f2a3fc4822834d1cc209ac1248dcf006e51c43c449dd806e52f24ebc3131af9275611d90f491c7238c4d3837506ee23924e6c23b046e0cc446149c3807e355a4e0c23b046e08e41ae835b0e1650da4dec183248526ee2f789b781720a124d9c26b0e99268e09883069337051c639497d8cb20e2a4bbc62500ee16bc132492f846e268a495c34505e20bcc8c74925843e22c2490c0d70b91246e2859246922f225c44a836911152456284920a92271424923490b847608e49fe48a9843e1cc445449098e62087c927923a920f087ca7149058a3e4402471c93512ba0dac49848b3843e542a2edc36b2a3d11868e293f0870342cc7dd82c720850d261c08349289a238a1a4c905023a242c4828373042a2484398899b07321f7442187d70f8e1f6c3dc838110a224240c186bf08c251ac1a682df05c20d2437a85db0b06027c136913d106611c4a6b4851847608e41bf91e688c3242c4828373042a2484398899b07321f7c3bc8381047608dc8f7829509f6241c428891b0e6e1184385888da9860c3a428c23b046e37dc48a84fb0702130c459860b028a477c18744619216)) (q (ReplayFast.packedGroup 6 0x1e943a383a3261621ea088c2210a4e0d2406a80d906ca0e3c43b899912f6185446c8851134226d44a481850a024b3c392892d02224bd208dc8d910a227fa088d4b323862054274933b0bae208c329864512fa102c08d81110b2e082a36ad285249249fc90283e526621ff43fc87570fe24de4261916a8c5718ac36a88fd135228044658a1101b20d9448948cb8706036236ac62b140203641b2891b135118ae67489df1196254c50888ab11fa084c1a486150a5a220406c8365071e0e144d488d90e4e27944fc91e50fbe1f5c3ec869f0a0e02ec05e87790faa20148c5884b10461b4c36a9251228a48cc92492050b3218aca9648cb8e6e277c67488fd01b20dfc4c589531352060c465851d23a9232e45588fd04260d2430a80d906ca235c18f88cb26fa1f7c3b48805269614e49248139026e02042df4a0f81e6283a4a4c3490c2a14b4472821312ba03641b2838f070a24d419c88d90e4e48ec4a487df0fae1f6434f850724ce1f54402918b1046212c369857b2466492493f85970c560d12674c0d907060d2401188d7115628444a989a901aa1c9c18f85c9010211744e34cc1810238c264bc9bb02e9312e03893e28da31c8c32583210da249949de4925864224925eac9fd03b107be0f581ef13052eee11291d703ad2da6a6792c096833f041648f94966b038401749bd8d4226f2274c185042e13a2541c221237d12b625692bb0ce20ac250acda327da29aa507c22f268d282e07680eb00b600cc0508087278e0312503d179294d178e1c181de8b83014498d45bfa812119a2a0c5c10a8216fa01ac0350bc528162d18c4a8037006c99a460180361802501c01b19d124ce00d89328d6f006c35b419d80360672151c01b054527f600d8b688b87006c2e149f7803641624f9c01b24b11e7600d879c93e3006ca6545df8036177a4f3c01b2451278600d926293bb006c8cb49d5803645fa4e0c01b221d26ee00d910c9357006c888402f803600ba2b7c01b0add267e1bb942924ca1b5a4c1c7db0fae1ef44c147bb83060a5416f87b70f76260e3e38982930f33040ac4981992e3b32474c0d910a20e0c474486192ca03641b28385067221824bec23b046e0b747bf40db847608dc06d896492e3195428486d2928b04b40bc4931843e0e722edc7270bb524be1bb89aa91eb123c47a48bb8c2622ea160c3650581245e0398dd6885708a421542ab8ada0aaa48ac19712e1238e0848d348a6b1abca27446d844614d20ccc19908d921c60808cf68f4f15e48cc4773842e47aa3a2c22122291bf628394488ddf0844377442ba9624f92155c67305550d1611987a68687125ca7d42f586ce2d0207cc21528d9036606c899f01f10a7e8c588548513025c49741e58cda4a520f1c613116106f601580190259036607c80d9037a0a0c28e86e6837b03e411c81e481b306f406c88eb047608e407c91e7134a26a41a4860b050a02e448b850b26b506f611d823901f2479c06c81bd06d20dcc49841bd81b208ec11c80f923ce23a41b388e481b7478c45f40d9837a0a7c06c89650e6603e41a482390c160a1405c91e51125036614f877303c608ec11c80f923ce0a2447482f512f60d2406c82870e6608ec11c80f923ce182c14280b92496225206cc34924361e143ef81eb01aa036c06c87790df90bd611d823901f2479c1a4861313150a261a4823b046e0a247f8829505ea184c4a942f5847608dc1448ff1052a078c1a28343069209ac14f87730a4e0e3c21582910e8a1ebc3d681f305ea1bfa215c0f90c1608dc1a481e301ba3e0c07c86bf04720a14801857f0bf620cc41d87ef0f264d5c686900108563ff23c2d21b231a0a42144c1e3069209ac14f87730a4e03e435f838f047608b4144828704961e147ca88e30e66486c3eb891503060d1c30588711046411c331857f22bd245690d87df04760d2412487730a4e03e41c781f3026e0bac819860b04763e54823857f04720a1405c873304be3984925934e91c708ec11c80f923ce23ac17988971352182c14280b90a16461a3c2c349050e0a24293838f06861d1449547738446085c47547458e661cbc4d4429f853e0d244d288a714020354989429f81f208e405c81e58c160a120dec1e5134a23e411d82371bee279c2958215047203e48f3898703060d2430582850172229c06a81bd0fbe547c1ca872d0622230c50241bd81f20d241c7823b046e1de40f981bd02620a7a0f2c23b047203e48f381e502fe0bcc30582850172486c3ef87690e8a23a4445818d17e223dc91888f28e8b05fc11d823901f2479c0c18185112a26145f8923113010bce4bd818311d507961a482f301aa225c1a482f301aa222c1a481e305e6486c3ef8779050e036406d80d503ca1bf611b8f8304763fc407c86bf045a08e43058285200602e42ec857f036e21bc2fd80f300821a9e41b874485e703e430580f904720a1405c82f309f61b9a179c2f30d4e23ac8b8888a8d4f149c11d82371bee0d241c78217037a1d2c8c281310fb20c1c90d832f133a04e445f42f38ee61f5c6fe82f2869f184ca7f42f3a43623aa14fc30f09f64a2a0f1c29f03c6269447c8349114e28048d0918d1b71078e14f83490472078c44b88eb13520354109872f23421ebc8c58769107e03ac4dd931683c70d2411c822303c6222c47e80d50c2646843d7918b0ed2) (ReplayFast.packedGroup 6 0x2294497888a863b19f411d8237110e0cdc134cdf709922282105c221042623e20c5c9af132616dc4d441118e5e1892010c0d51505000606c836506920e3c31586130042149c39781110316035411081b70002215c989921b0f0a1f7c3eb87dd0ed2462c4218539234222ec01980590bb215cc2ca83ef0bf620cc41c8835227a44743aa875f0e86349c9b680871aae16f40c1892b063906de11080d50e5e149c30988070ffe1ec43b5883f23420a4407680eb262e189402c80330bb215cc1f785fb106620e489e911d0eaa1d7c693936d010e355c0c18cca800318ac088818b1332008411083490e5e149c3098bfb261606dc000920b09c613941a240018692129c204840b074a0354116800123fe2a0c9ad91b7102a00cc02d85730b2620242fd915f10661a8ca38846509cd00061a484a70a02138c272820b04420d2406a83bf0e5e149c1a48613071e08ec11b80010c4a450c423883f0cb212949a5918b026209a414840018ae6164c1f1913f106620e441a873f0ebe1d0c6ab85bd000213041e244a78816088406a872f0c2646849ca87af2316206c3b4883f1bf203b498b8625006615cc9d04345877e0d24309838f047608dc9b8862312ae211c32c84a5269604c4134c2f7061e12cc4b6420b84420d2406a872f0a4e184c1c78bf114ca1d8c59184a72316208c14882f70b7d06de0c5862b022226645fd802106921cbc30981b70f5e211c8d093170c4a15cc09741b78692266411080d50ed203ac076872f17f64c2c05083e5096e035430981b7107e462c8d08291266244e48b541b78c264c5c312841322724c920c5c897022222bc44f8021069218ac30980d906ca491c90d822329fe1f7c3eb87dd100a462c421928524fe22ec2b988cb11161404097d3310fde44d2088c02101b20d940888913112d044631580210e5e0d2430980d906ca0354110818b0222188c8c492f5108e20fc3b48805231603b401983490daa2662088c99906920354097850d1506184c967881523160a4402c87c704421cbc40d81a30be6149c06c8365071e4fcc1d1892d104e04440c189b2825f0d2430980d50e5e26640979225069203543098221025e1ebc14891a10be217cc39785270416201c3b580ed01d6016443b81b684170d2406a8613025e1ebc14891a10be217cc3978527071e08b45fd930b074a0294030820b07ce06dc5f8935b0ec613fc361882324f2198c33085be84170d243d791a117f602941d2930b01aa184c14885950be217cc3978527071e08b454183e309fe1b0c9989279104e1fe432d882c836f1f3c06c836506920e3c11680331bd6355c3508759104e51c44d9412f8be2088440d8769100a4c0407680eb00662fec050812e83170d24315861300420354397852701b20d941c7925510ae4c4c923921b0f0a17cc36187df0fae1f7441187692316210c2cc8539234222ec01983ef013e19fc3ad4021869218ac30980d906ca0e3c116818b036e0354274802113b621fc4d28a090a5a1cc442b9313043e547ca8e85f10fbe1f5c3b48805231614e45fd930b23420a44505803300b2028410580c50aca07ca010c1b70c56062c06c836500420d14479402188ba008c27480d906fa06dc315818b047600ac0108019013209a431888bf126a02040958e308c630d2406c83650e62547ca8e87df11921da4040853884d30d2406a861301b20d9411689d1132626e44bf893d118a21e439188572626547c29686a1063e17cc2f887d725b64df42e487c7071609a40198059018a26cc2b2d4710eb113a60c580d90aca13a41c188f28acb03641c188f889d306dc315818b01b20d94465834591d6547422e88ee836f062c31580d91116227c45381b7070622ba0dbc8970e460d24309855d0032223c0db87df0fba2014421928529ae101c2f7851f01a2262421f41b781b20d9411d8237072e4ba41888313110e478c449418b869218ac309818b068a227c44a81b7115e1c8c0c1834901ba14b406c8365047608dc469889707361f7c3eb934b23160e2c09882910cb20bdc1878892836f060c43781a30692184c06c8365047608b435f88d3112e223c0de93bb0e6248341cd811d0ae61f7c3eb8779100a462c0db9285249249fc2ee85932512457c01e829b1e090d161a480d50c56184c06c83650476008411b8565068a1afc27493bb0e62215c989951f0b5e15cc05e87df0fae1da48c5853923420a4403b80590bb211c42ca8265106620e441d8835227a44743aa87930e8646d412791b305ce165c1ed951d07ce0f544a182951f31165e2de9329010d13a61a281a3134a06f449a8999047600842b280190a3a11741ea89931e760f044ce930d117e026466043458316068c1c280d8841704dc09c85be8317068c31580d906ca062c1a288510416046c4da87312a3e1f7c3bc80f8868b03641bf88ae8317062c447818b0d7e068c105c9491285062e315872311b20ce41a4861301b20d941c788d30316227c45288970a5a03740c2869f0a0e499c1cd88010be61f7c3eb87d5100a462c41191e9249249fc2cb8344831723640d180d906ca082c0c5850713422764a8e845d137d082e39188d9067203641b2820b134224b40c29242868b18c41a2420b86920354391861301b20d9411688572626547c2f880bb017a1f7c3eb87790ed220148c592510a7246841488059236a))) (q (q (ReplayFast.packedGroup 6 0xd949de87db0f7a0d24309937d04961f5c3ef92db0e460354116813f03e214a417e88f710fa479442b93bb0b9217cc14b413f843e1c8c1a4861301aa0e3c0f98823026e04fc34f89e311a223dc336833524aa4c1c4fa407f8272036c005816101b20d941a4838f141a25d4309807f04d6263446c89fb0a5226bc4288731277a284c3eb89ed281509ae03f8139001625d450680db02c2000414a83490c2603641b2855d00320a0413f89af0e624ef49be87d713061f1c0f882f725820e2c4fd8a13082e145c0c3c43f08ae1ed203fc34900162834309813912ea220c06d816101aa000406c836503d207b40bf826b135e1cc49de92db26fa1f6c3eb87dd04961ef4421828913de061c4c6829503060bf432c866322e6272c8bb91e510ae172460d807f05331d646ab428986920e3c11d82390cce208ca3e869906c62632135c3490c2625d444180d906ca09fc4d78337277a4b6c9be87db049609243de80a3131a061e46c89a713f6061447f40a3814607a41a4823b045a0a540c3826b05fa40fc7c98ed10cc6160c01e91948273036c005834902c20354000844101b20d941c7823b046e37dc4e68289141a27bc4d786130a56087c39893bd25b61f7c3eb813903e60d1c4118659275212f446d4139846e08ec6fb89cd13de04c409c8307065e236a144c2e701b20d941a489cd0f2e28344d788d9134e21449de92db13f623fc50981898fbe141c0c2869f0faa2f8a06dc00b047608dc18880db1186478c46d831f135d036e06d8315063e259206dc0db0622002c0b080d906ca0d24140827f05320a2414e861303120e0c17c8965136a0a54391892d0d2616bc8bb883f23161f1c42a834d05da07b41c542f98692184c188816101b20d9411b821f0e62487c3ef87dd0ed2210c4bb8538853b26a41898972851322fc18988b883130a7406c8339070a1afc005829902c208ec015855d00320a243da812d0c66062411d823912ca264c14a811d07663ca47828f3f05f63ab20c4c3490c26084c06c83650626487c9dd89690fbe0fb40c4429d91d60c4c473429992ea0c4c4d740db81b60c4c0b080d906ca26a44bd88d9134e21444d088eb136a084c0c28723125a490a0c5c66d0d21036e005879701b6269c428886081b723644b7831102c203641b2823b05a60af416a8281134e21447cf80db11ce25e436386c9043e0614494400b80160c4419083170646036a005c34902c2035400080d905f2097c130828104fe193c20586130e52002c0c582990c4a210414e42998e520d2430985b50b6e16c433f8298852f016414b418b83163a92005c3490c26035406c836510ee4df436c89250a9a151c00583a3074216dc43c84a71f9a0fc47e9429d8e520d2430980d508c2102434585b50b620a640c5c67d0692035436c845703150a6614e805905310a761a4838f047608b411b82391fda3fd47c4900f052235942ec8dcf0f5a1e2431b86fe853308ec1168239094e3e847668fe71f220a5e019809f0bb20a749b682970532465214ec79b224a1d1c14e8552894f373c01b87890f221e2c88e8755094b1d0c9b682e70b2d102611d8237047219fc81790e91d4a41847f2840920191186394834901aa08ec11c85b70f5240bc8748ea520c23f94204868a88170d2406a80d906ca26a4396951f0fb6213c205868b08c2271c1f786d888c3116c2668a00881708ec11b865f0cba25cc6fb89ea881315fc2ec80590e990be606c823b04d20be4325864d0812102c1408344881709fc06c440981b2102413f8ec088130be4326864b01b210241408fb0881308ec7c982371f0209a40008441225a3ea42388833227a4474693829508ce11247d34345858e40f476882fba45646ca17cc2690002110406c823b046e40fc7d98ffb050209fc8478ee123661e2489e911d0fde349c9c082952102119c224907c84d308ec11c90111f1a0b1c8104161847608dc17d8161115a09a44498df723c62284264888684d309a445288ab02c222b439483490c2603641b283170cbe4bf444a80d906ca269c4288897111622bc325869f0a0e247a134c161115a0bec46c8895047608dc1a2888705f209a44494345847608dc0a991e311260c5c14a903f1fde3e4c4b5864d04c653b472f416185f600ac00c89cd1126058446c889505f21484349826302f204b40bc80d90ada00ac11281d32306118217cc29501b208ec4438315094a40fc7c982dd132e0a041c181d3207a22bc364903882c30bec45283450a52273444980d906ca0d241c7823b04721484349890b0b9e098c44a889b052a4b040c687cb0f9e1ef42048887062a04dc17c8e5f20220a1c0b081f2881308948c184b911410d1645289cd11260bec1a2826308121294290840a894b222c0158019110e049408a89971e9d102e06c8365047608dc11c81531d3a05e41b1810f112a0a545b48e5f1fde3e4c2c194ec88132734449802b00320c544a28886868b1a4c17dc8ab01b20d94188825f112e4ef43ed87df0fb21ef4427877910960bec45689cd066a224c4438345112a2364428837d114a22bc445818512c50d16443813701b20d9411d802b00320a544c1818311160e0c457831d8256509a17dc8970e620c441a480d9063a0cbc449865f068a22bc1bf8895052a0bec124864f04761a2c7d08e6b0b6e45a21a2c0d912aa192c44a88d906fa) (ReplayFast.packedGroup 6 0x12ba3fcc03d2739107620e81588383175c0e047d186aa0d6414247cd8b320ac2007c09f001d1f2e2638ca2883f17a420f47bb8d9e17e23d4c5d91b691e8e35b84f68983456c9119192883b130426b84c517fd06760ce841d016d1e5e29886df07220e123cacec11f5a06c4783475b8a1a13fc5a1419b8336065c017474d8d2219a4158471d897e2f6a387c393028a083a383c0df08bd1c166e58b411e111bfe29880ef1ee11bee39b851d0a7d1b6611486d5828e05da037c44923e901ae037806b041d1b1e2ba91188d870094095414b8962469c0a5812a8187012406146a98162083a351c33502f11a661fc84b282bf057c0b1815d1e0d057e722815f1c5903be0778c4a8cff03bc502466581de4b8a061c0ef0185198e0778dd08cbb03bc9c4465381de334a083c0ef020d12d607784b48c9b03bc467464581de4aca31bc0ef21e118c607794388c5703bc9fc461f81de451a2ffc0ef27ed166607792808b2f03bc973456d81de27822b2c0ef25051536077919e8a8f03bc4ee454181de4522299c0ef0f2914c6077871c841f03bc10740f9842a0dcc87080f88a5f08949f4817689d327dc34844e781de312c1ea44e588be0f44271c7392a0d118e01e803b1e0d03be077846289832fb42608be8895b133425d8bfe88c737942318dd51a4a11ec9d98e0088c73794249847d27a2343a230d4e9081712dc2678ade8813314c2618ad08767171c2b743518c5a306a1a6c3a5295d0d2601b8da0868f1b2c89941fd80264aba077c1fd085a03ba1a2ca1d0626288218ec049012e354a17cc04902590bde44c878885e70c5460e42f180920492152c90107090a76647826b15cd0a5e9e98c868513128c8b541bd837a2d2a135c4c309b23202134c059006907f6383870f09f607f413486de83fb07f429785310a0a09ac27e850316a909ae298852f0a0a2d442848b4c84d30a2413493b304d612749ea426b9a4a126c135428989061204135c42f1ba909a67008499085e3702102c057073d07f613484fb03fa081406881d884d309ac1c193b3052e140c14482691b6d0a5e144826b09f607f410280d107060764298852f180a329c32a93b308f23802144c26b0a1213f425b85330a620e0c64f426b89f607f41028d8284d314bc29985311946118c653422d8a3e4c12105c6550a1e1b4a0f8c7130e0a1a420ded49b166d0586a4c82dd292904e62ff860513ed046e26684cf1551036e256814b095d01fe0f092528017184c30f40018016223c005807f0692035400080d906ca25741c1893511ca087c4a986130e6248843ef87dd0ed2210c22b862501da0fbc49e407f8016000422c888f00fe087c116820a80ff002c4a9800b0e4601fc40d894d01471424208407f81b20d943ef921f001624d2015cec11dc20b1c768400b82c2046c05188fd042604e44b9807f01b6002c000844101b20d9411d89a9050209fc1ca87db0fbe1f5c3dc87d50f8e00ac13481bd052a4c0c81f8f930b060d120dec98b11b221444fc8a1110b648ca015c8fd01b20d9411d802b0472006412f8261066a235c0928137022a38c479e8127010215044158831227a1e4c6e782e5293226043dd8d26814704e408d8973110201fc06d816101b20d941a4823b005600644d4827f06fa0e0c10f8395131628443ed87d7052a1a843de87c729920a941a686f90cca4df412480a3066a0c7446b4187a5f646ca09fc2dd1e69046e09c81610692036411d828104fe046c19c813f0dd61cc43918965136a0a541c182f311d606f41a8811d1e7e3ab47a08f050af60bea09fc11b01b20d2413f82810c2601fc09c80db02c2000409f8965052a0ce406c818707061cd417988eb0312084c4d086a903e1061e14a833901b2157400c8385136a1a8411681f1031a061c4d041f18692035406c8365071e0d343e587cf0f9a1f443de87ad10aa09ac0f886fb05f909ae4f48862845b088410c89a5004622fa09fc11b067203641a4827f0502184c03f813901b6058406a800106ca0e3c2ae8019043e4ef496d937d0fbe1f5c3ec87c7109604fc116838504d621cc4bc86a1030e25bc294818d03e60e2c02f89b30ca60bc2135c0d902360ce40b080db027201fc1a4828106ca4ef43eb87c7027e08b41c287db0f7a184c9be92db04fe000411d802b0aba006414a824b04924b040c389ff10fa1a841a680a3066a0c7446841878a32105c0c3422d81b20d941c1873511ce4b040c488f6827f036c06c8365277a1f5c3e387df0ef2058410f8339050204e40d183850e6a04fc0c492d912dd04fe0c180d906ca0a541a686990dbe13ec3d1411b81b20a0403f80db02c20d9408d837f11d21cd44bd93bd027e26140c4c6af283504fe3ef8779042603641b292d882370d24309807f0272036c0b080d501b20d941c7823b047204fc4da8979131e087c39893bd134e046c3ef87d7120614a40c289ed03e6208c09b869911be0d8c19a8ca91d3904fe06d816101b21c8c09f897b070a068c116413f8272036c0b08001088223644d38189027e09ac4d0818511d509ae13588f724aa11644fa426b8e460614116c34925b6184c06a80d906ca479442b85c9006637aa0c4c0d906ca0d244b2896f11ce4ef40c492da827f269c46c872300fe036c0b080d906ca04fc49688eb0426490a09fc3490c2603641b293bd027e1bec4f6413f81b2)) (q (ReplayFast.packedGroup 6 0xed249ec20712792b1656289ed968227b456b4b4186460c7c6344ad585860b6c79a4ac582b22f7c1928ab893db0c8457b49618072011472244098812258426c84bf15a925b64b5896d13da136425f8313158925d606680c912e92ce673c82dd1c652cce322846e96633e5c15e8fcc95cb2b9416982bd1c852b9673582b91ca52b7e81a8fa5058e41ea563d49d099a26f24f7c2730add25be4f7896f1cdd12b625681589587056426684d515712a2683294e11f4526f659989bc87a34fb41e84a13820a0ac2508c0510c5528361f78e88920324042024a0b83f608240bd4a0983f24782502c5a111ad2806309878487a329ac1e893eb0b4e0c324ffc66d07ad27ee93a856e93f31684a0249f7892612547a7451391021c2c28949f580a2318a4f9c4d502b127be1f583dd1ce127b625f84d9156d21e643c8fa293d704141594751a6120784a90439da9c60e743a88cae92071414284890293cb2f3c1b58c0e937b26f461f837118e126e64f28c5b06f22cda093c12713720b1416e901493d30e144f1852493cb0dd41b98b4a93c7239c13b952086df30ec1b78c6a93c34c546218bf28b7f13f42848c888947128c2df49dfa97e17224eec47d092e3c424edc4b7099e2bca4eccca3097a2be24e8cfc7139b432c163904a938f271c16c89cb857e413a4e3cfcd05863e5a4dfcfcd08fa3f124cec49308fa4252382c2c10e0906ce4ce8eed03663aca4decb33167d26760da81af1ebd2596a908524839b07fc4ce41c7839a071c10748e98e2623a2470c2b328d21932299c02f020b04144b2412b8a6604aa467d08d058e40ea2b1c56311c2127446749b998ee3e42492c57924fa09022f4c109020a249415745e58bca17a24a3cdc9128d189e1929466896b189c25a49a7808a269a4dac6f524d126be39a86e286b3471443542b586b24e3c15a49a98a1614245a5492b807e24aa4d3c03d00823aca450c70b0e021a322f5d3612a4217aa386c3771871126e450925d243a126c78c45ad8e161c342d649a581e6156a422c84522624cc24d0c2d924b926760fb81d689ff14dc27f499986de26f2105c379041525c63928970919b07e44664551842a1542151c0d905451ace1ff950083331acc0cc408f812a023c4cbc001005d003e15e800e8f4f0b743d349938a564ab2494c213125102fe11880be905300e494e455b874a20a22a8c5290ab511962a88464931f08cca38498d844a2e5a4c5c2d705b23d3a450c8a1245926269d5919292f34cb4139945692ef25dc4bc837506ee2c7a4c2c2d905863e6a205c4cb081525fe1859463138125f65688115166d25eea498b3e919f121446790c692f32f7c1bc8b3a92ef2d546358373181d1c86390949e92eb518c4f94973863e2b9244cc899062651ea4b7c3e520dd0bce179896d92da2ae41898ac692db0c6418f8bc292d73574189831f158525a66138ae1063231524b2c109041d258e4b1896517be0db461d4965a75e0dcc5e7496396764ebc598446b855a11ac157496195ae131c62f45e7a94a05622d2c5e7003a16924aec4cb099a3162476c8ed17950bd617a8c4092af26ac258495386d231224a6cc951692357c6234949816209d24a2cb1917ae0ddc5f943fb9336051c1fd817a8ceb19d429849438e5a0e5a40ec3a5103924f60ff80b7138124d6239886a832f0d840cb87cd06b912d625a94190add24b60228ec09257010c75449258722083a3adc9610eb6142c5a5490b9e6240bc24e902a920713f45a8490180e2051c1ec48bf917e4c2247fc9bb005e14cc0bb48fd80b601647ff48f991f22b94561831b15a123e69c88319064a30aa47bc0510b1523ce2558530917f078447346b5a8962a2408e8a988b0316042c294971fcd0d8e1b186b5117d1fa624c8f4489ff1fa428684ff169d1ae635a86b9126523be38b8209096523a638588e891d7143459c48e98bda19da473c6bb2321239632291c491bf316c5eb864b18b1236e8fa88d9a2521db246bc0ef07ad234e01280e2915f1b6c45748d18e160d5c18542c99f663e4c1648f0681b7078406d449b8936127c7f048cf89362382179cbdf05e62b5a2f0c5e10d6a15ba33acd730cea15ba41cc83918d1232e52b8a1b0632294a464c8c91f860f8c7e448c987d20f747e848c598aa020456b421d843a288245fc6b90add0f867798ef107c238aa45ccf791ec60fb471f48af8dba14c2456cee11d5e127476f48ab9156126c24e907a915741d424f9088914f12647a548a596b214245a948a1892a125c24890ca913f19fc1ea46778cee19cc2b745e98bd214c244dc6331c620fb479e44098812315244ccc19062e316244bce6d07d6419244ac0ad01c5221e44386890d0e42da449c22503ad223e447909907c64242447c3dd07d2428a445c08319920fb46d64887a0da1a0c83444038d0a15d42014883893242da440c7350dc121fe8479087093a3d3243ec20103f2076a43dc225226d21e683682dd1e8521de4fb85468b7715dc2dd48739f7a0fb4723486f85ba3ba22efd4690bbd218635a835e90b70b547e0485793fa083a428c101005d213e4278a1b023a285a427c117023228d2420c9bb22ad20e618b8c1c906b0c6c0ac4833a6ca056201dc03b03620284168933704791746278830d0b3e1742416c57f0b063df23fcc03d22a61fe2404cbdb156e0c645e048019356) (q (ReplayFast.packedGroup 6 0x1b461ba86d0871b0e344c9490392062d32306c60d0c1e20825f8c2d320c90ece2c383b2933b26742ac91ca89db1174305873b04f610bc07086090c0610dc21980011aee02540678129220a2b0c88490f509da2fc49ec4d7788ba2b0c42d93c921e935ce42d8acb21e9357e068945c870307fc10383809abb3adc77d848b1de92f1e10091c884db027c6ab8bc704d935664fe81dc9a2700546894d3582022b2c61782ac819f033c029430b927a0c2a699c49329e9197670a8acb028a1972674cfb329c241ea652cca502b121e67dd82d32165216e43c8ce91a66216c7844d33859e0b3478c487990f2262e4c58fb305b63c1a692c093005f02340174b59896e2d62687c22114ad33de110945099db43fc83345e18bc20d82674c2d105960b4c7ad4cd38e0a332e0f0886a93f727ec9784cc9880a116c1ec4cc1a1121a0c8424cb384b629aa480c22908b62402656c88702b12406480817a89db13b48a84ca78b8e094c1324ca596820c9454c4ca1962e0c945454c9f820a0ab2643c42f01c125ee4bd815899031bd492249dd93ba3f6c23f8f1898ef3d547dd82dd2165311e19b8c472211317e70f8e1d05ba38aa629c47f092e42ba623c3f1257526769d8819512a519c64ce910100e9052e338814a9003040c400454d8392070c2a64c279a8606c4680467587220ab232bc7030cea169c3f1423f8c5e0b1c32b823e97c73a4c1638e6280ff01fc157406d80da038a5dfcbbf1966140c65248a5914a142c2878cb2979b184c5b2499d81b2309c4c642c39f3a3ef41618fe492a326744a848d3a2aa18ac469812c879319141e44b35844e147c9624949844e07748dd8948965f00e40218e2c962b0324066802e959f0324066822513ce325a566cbcd17ae0da458c4ab7a46a1db49a14953a3964ec42b087a283af08040fc81d68e1b113420241bd837a254c386833906e206f24e5cc5719260ddc5a3497ba91225ea4e0cfbd0d063f02476cacd06ce0dd456742f591da2c5440682f491db20344768b14904f184c41348f3a8561c943978cb481bf037c59a46c386ce2cba31fc9f102e913f626884b9194106660cc82ac89df05a410741cb8396071410744ed89de1db224dc0150d850f268e784ed11e6311a1c0c0b713550b0632b914e81c310cc07041b38e760f22070c2810366098413d831108f630e447a84ef01c20cd498288a1135e0dbc1c082c0879b132c4f043819872272c1c042c1899e2ac45f18abe81c30a0c1408257036611ec13d84ef0582077c081826104be036419b8225024607741e6819513fa4ec4070802308bd0b068828df7061e1c0c31f41b38936098412f827b05020a0c23d8c3911ea13bc27e8335114204a44d782c1138206ca27ec28104f611ec47a8c390c1622ac26889bc893709ec14083db09fa0cd4094847b255213bc160849a89fb314c12b827b050211ec95484fd09de0b0419b8df702b212ec26a8ab698a704a427ec27b050211ec47a84ef08ba0a0461c84fd12c60e04621c4cd02b10f3622e840522020364305873b0c7e0f3401789fd084a02da61ccc4318713136966866498973ed482082c7213930be32092e48c7f077c06c93b1239606542b085590c7e07743d1925703f645f46234c2b8c9e40124e0cb15101a143c5f241b398562c540d988aa9283270418741b39c4e25040d983ed1ee606bc77c46659f82538484e4481985e1204625444f855a19941578105089e51a2623c64523952506740909707da42c2478c941188d11ee478847a989748e47e64c47a186120c8674883910642624a9c95318b530be7f08fd91f8d302687290c9090e437227ec281188609ec14189cb186621d411281dd032a182c1b784fd0a1230224e5c48d091e272c7e6436f985e0dbc1ba83671899310e246848f213931060a384b10e0619d261dc76d22112abe5578abf06d62ac2617c9e517bd23d69d5810d185d11ee47a90cb08f6437a61cd0b30926425a619cc330a1614243058b2498672c7c287860b181d30be1ae835b0c7e50ba615cdc51ea92d560ca84f2969b2d542818b4c9023109440846758e161c4c33a4c2783ba06444f34c1d95960ac40a0817489df13bc0864c1983be46ec70a44efa756456a1e4c60307960f242cc801a870326141c0410b821613ba240c49909023f6a602ce530586390a5ffcf1505b63f924c2c9851fc20afc82e4bf18e161c4c38b86748bd317a41584be38a12219a5e1c9e723992eee0ac8ab5064a2f625a0cb5f17220c8c54e45f7968217da5a7cb4f177513e635b84f88ecb00e402c8764978352ec6384469991a0c8462a441b883611a42b74bbf8a1213f46564b97907205645ef831b178527ee4fd82d5057a3cda4fdcf5b057641222b2c56513de27ea5b4c2292a1d27564ea86e096b330bc1898c6096a703bc10780ad005d20e641c8313064230ca5a8c67724792d3e06680c91376473244cc899169d1aa605686a8969f05645df831b17ad27ee2b289fa968719b434a4345868a232a539ca731c520fa47124a7387d60fbc7774a3d9cf20fac83d49ff803e038c082496b8cd627fa366cd5d12d62b4418a8c18829f50cc84786cd210d03860a780e0946f332466c86cb19ad25ce5a1948d12e605621e7c2d920f5038607083ce928b28f45398a36915726e44a248a791563d144538f4e968752b462c4b41a29a) (ReplayFast.packedGroup 6 0x1ba64b684088a974c7c707414f829e41b483386c920d515161f7854b0a8a4daa352c6e926d90a8635282a1253d15b60ac8bc906362f9211dc25316a1071e06d8472831f0004567416b8ae643e20a5c2250002024c046816b038e2f52054c2250002224c9778d25234900be112800103b6077c8d280a9031e011c017406b844a01ac19a8177014f0894000837d23f2477406689ba80d70cd4091812103260e44112806b015a052c30f80a706fa44020a5c14b22060df444a414b844a0e440c98121024609c4056c0010ada1e72035c1230242064c1c882250002074c03588950a420d7c0f082b102961a4c0f880ad01be115c2cb8a05028608ec22a40ad83a622540918225000202b46258596815b28240568e1c912b064c69a835a80d7048c090819307220894000877d22061c3c03580df112a09746c6d1ab25c9355607f8d549b13375c7fb4d639cf20b1c72f4533807a358c8d9423b84764d8c05a8532996300f44a34bc390b60562180c703060219d24c3c9332355245e05c928c87eb07e410381768787245c91a42c1807a0b4c160854f245d0d2603483f5013108f67d0823d0f221fac1a4904f19620f0c1f58e6a878708f43c887eb1f420d248278cb104c60fa48304349930e0d248318fa10afe08f43c688370f121fbc210842d20ae4174050913f1c9e141c2094349885e413c1a4906117860f0c7fa8fa1069241841318e6b008a08f43c8875514cb0fac6ed4349847a1e2c3a187910eaa0f0c7fa8fa1069239ac12f93a7207d0d262ca83ed069213549c1423d94ca41847d08d891db246cc831803d1a1608f482783fd11ee3d041688bc29b133e842188d0b209d2f0e130903e94cb3e842bc8d0b0e2a413c4c3c4311db10f0e734825b20c23e841e1898720aa245c91a81b31cce418a4c3cdcf0f121cfc93d8d0309924c921e1c25704b6418476c828320c609e480a85d904fe3e846e787890e7e00dc6c68d89207e43d44c390550746016ca168d030786263c10c80d702ae29924c3cbc304b6245c91a91f508b61a4c4c34d038af20f9c02d8d409787054c12d9061046e3e8412b82591cd600dc6e787910eaa340c82a80732686245c91a8145242e06cc38590631cce3b6413f827920924d641ae82f501922f0a733c91723ea11047334e6984b239aa733d23507b601bc1f89057209e1fdc3bf475d8362393a2dcd1b31a361e2c2a485b886e3027c88d875d106e349c062837108e12fae5f58ea507d23a4a732d15b1bed11ae8ad92f708d53296350837123a12b5656a948f1e9d2d066528b4106420c7c5544e6392ea441418649d581b21cd42e285cb13a912a607584a9138d1a2e396868a9caf1b7c72b8e588fd31fa47a74e61aa060cda72cd1ab0dbd395e35686ab1265393e01e93390e290b062c182d305812f4e6ab8bd308e1392e8028f83058e3fc2721d12b0d121a1c7f24e3da38a11ea371c7090e221b8a719c1e126124b2a1a8c3a706a138ae4f391088ad719bc2b549a787a24aea137c5d904dd16a601f85a89257269c4954e29a9b222ea713c8bb2422486a6dcd31d1b71389628a92fe98f7022c74e44fd98f6132c27e4d41806e350270ec06301c5386e1f583dd1d2d35f670d83e307de3a6a33dcd7d0cf6393a70dd0d707ca3a92706d24929a649fa187c8e9061d34ce1638ff290df3ac44378ec28b47393c0ae8f1488a3168c228467b87ca3f4231dc595049d107e0c4841f0dbd12ae25585a70c7619ea277c1c309dd2d665cb84ad099a2d625f1d4e117c52cb62bf8b2c937f34cc4df4e018cfe0f5a6e8c3eb07d2393a566cacd0d8737441b986c288fb11f47464dfda7560ad26fcc57f1b65379636e873a9baf016473648818d622202509c0a1082516060b090631fce0b147be417d8b0205f22f0c0d90bc11dce2858772820b04145094dd5980a391a6e8d4a3166d372e3849292980b301415f82d91cd527466c889d107da328261ac313064230d241ac8351789372672c91a31d15284e50994690ce9371e16a93749b83370472c4dc59c920fbc7e44dc187de409a6dcd23504c936ce6d18fe30af63f926d1c5790aea15cc7f34da19b4236cc1f28da29b6f00cc9a64db596ca50fc5fc4db39cd23a926d1cfd121ae0b1c8294da187c60fbc6be8e65058e3a6a6c8cfdd21ca0b1c82d471d8e3a2f5a6c5d0511f9e0b1c86a4d8390ce316a6bec3ef07c6392a6bdcea51c7a0b747274d7787c60fbc9cd8e9498cb083c08280b0989709c44dd446d8c3650c210ec46d0439271e23689c7043229ba4e3c46d043a2b5a475c8eb18c9036e95d80da8f9b271c625421d8442087233ac6750f9935560e181249a1f4f5c5474ceda0f60b1c81a4ca19c9a3a841638e6683670a040d94c09811a325a480c6891ad923c66878bde90f332840ac45df91e230222cccced10f20b3c1658fe089db0ad46b990f5072216620d9cc870365129e2bc84a6836710bc0d943b386de133c47641b38c16195c27680970c0600040d9826507660004505843308ba115c39d85df0c8a11ea32bc5cf0d2506ce000824704b6096421e80670d26101427685ab2686240430186090cae46c40d99216879f0b2c1e74b4d90b6385487a42b5a5c2216a058c0b10569032e065922691e714dc4794b438e722d0a428c23b10a1003e6aa800e93671bcc4d949938426490217dc57f05f5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb44089411f9a32070468a41138afe02dc21e81b119a2379c02c81130ab5003601e80c51c9e00346cb8d15199e0b4408f415b884200b203ac33b049e00ec03a8035005a33cc672815b13ea33720adc0b700ea32f401b857f005a0b440ad83470bfa143c210933f19dd0d1e07980f519c64cbc678433b885a00b215ac03513ea00b201dc24f00ea00b42c4803504c20ad467d8d9f2a2a10842168d211bde00ec70242b5885e00b2127c0b700ea16bc661911f087a02dc661805900ea337c0168589006a08c4a8a8421085a34046138d3d271a0e9405093be816f4c640164075805a1624655803587b600b421e82310e1207ec1ff83fd07e201d412782b50a7e0a0413f827723f643ac05b8cc31a76337c6948d0100b20e8c04f8035271a1d0215ac0750e2e00b41f8820909660ff49939108849f06cc03a802d07e20ff41ff83db072207ec1018431085a07746e5812905ea34c405bc43d016e383c66a87331a3902de9aa843d0b2a4e7c49287890f221cfc3aa80b7099245ac66682691a2102de9aa939f0f121cfc21e8595124a15e46bf8ccd097645aa03ac02d04120ff41ff83db072207ec0a9817503a206cc03a828526c210b41c881fb040607746e580b705ea34c421e85791afe32f46678cd70382334205bce0f19f2380c6a481c11bd901d613b81b303f600b41ff820902ea0744000820d087a091c1f880750e221c6c38482030e2e10b42108797016e279a121cd5d27ce343a055c1b117a5020e2c2803f04821e443c688370ebe1e2489e90bd1d6a270a016c8f9048600b405581d119f100b647c82b5005a090c66a93851a92020c01f833b1a3a21c412f8d851b3a0ae468687890f221e3489e875f106e093c70782771aea42f475a8d568677020c12188f9093e3842121c02d0486097c6d44243848634b404183e929c1093e14082b484870ad413f824f26f6090c1698cfc849f10f42ca8083007e2402121c43d0b2a020c6ff937b0156011412181d10f1233f4671911d05d2093a073c577252d00b6041803911f210f41c99385005a37fc9bd80ab03a233e467e8ce307da0b1c2018d0729b64ca4672402d810623e49c282b5005a01dc1a3843d07da165402c83931ade4ca41d7402d887a016401c83a11a920cec073827705021c546ba8e0f0f121e443c6809f227a09143af8837018a044c016433b84ee42f46ba42b5810623e415a86cb01c20a0c13d8d2d1b3a359c6c78ce5008a4e7c3c4913d1b3235e419d890d084a365a365c8f906221b2c1c8839312d91b2e18888f926410d1e47c8ddc856b23e4041843d056a37fc9bd80ab008a07446738cf919c633ec67e828505b216543178267103a338215ac8f901060e444db9361056a0d1c7078d4b1c2e335c6d783ed13410d1e041803f068e1b2c44a888b29c1225621e82d91c222abc66c46cb8106343492e878d111620dc3658ded07da333a365c43d280222545578a36868f352469e8d311a9e330c1f685d7068d0ad604188f91416097c1c888f907260ad46b6931f1a9238446d686cb245d35b604188f9007e10f42ca93411ad9282e7078d4b1c2e36bc1f489a091f3098475d8083087a0e4c696826319863b645058a6507d61d3c47c873f223a0fdc69d846705120ba49c54ed99d76098c66182611a5a020c1c985cf1db20fac3664ed984c609845054ebb84c63aec6d4c08309263362371c3910dc60bd46d44ebba68a020a75ac213005b45649fd8d27138611c42878723005a1ddc8bb4eb38bb217da756cdd925bd3a9602c8ead0d063a92756c3ef00693a968e086c69d2f02ec03c80109d2b23cc2084e8d86761ea21e5c3cb08090a463098290822b04541b982e4849f458c003824e99ef477c94a4b538b260f8c2de419d87e20f5a08fc15b023d009e013819c838315fc0e04a65807229922a0c1d10a81271e39b8e8c86031c4c180434980960d22495c3b1125508764e381098a6e0872058c109016123be1118cf68ce30894338439da2de0e72185d463061517de2be85f6847308e45a9456581b215920cbc391032d067600e819c896b23bc25a423f8b0608fa55ec51d15793a3635794b88e8b02e43a24d5981b208946ac4e8b866a1a4a744d1c10069042e085843e9ce3014488b4e6d8e521c8c64a4d5d8422084c10a8a20890b35747368e41090a3bda736c483093a3ad271cc4831c7139aea7b8e6b1e3212147ed4e6b890612747884e69a1f615bc12982b08017087c0054e67896212bc2d383d48e6715fc0ae8d7e8e571ccc395872d18a91cce646873318b118e631c93809cbf0b748674e419c82397c7b294e11e31390672f8f6507d60fa4720408587da15dc0424e5f9e3210847b5842d1eee10bc7be84311d7620b40e044e189c204ba0e0c0a1236607042eb8e4f0a0e2cb231cc6390ff920a6019868902c643e2042c085000a20a2720ce4104c63dea70ec47305d208f2557c037273e1e2c3a185790b2a0fb49c184d51afd0666292842900ff078403f9253033123b64768aae9baf08040fc81d89a4b47d41844c4b880a117a5eac14d060d2b3e18f8a30894b1f943f687e7223a1d5c25248e987d615f41d746e191d2485a0e8c27f159e0744218808309261c441c887091b620a0c37082f4959f10c43888709050609fc36f80830722034417a8db1093236a24b6c2b526ed225670886cb1c1d) (ReplayFast.packedGroup 6 0xedc2ac855506160cc412b832f111a0acc00f845907aa11ac57843bd904a390471c8e3a86171624095871707760edc39b86050a3a396436f86b123be4f841858b6908b22854578430b84b21bfa095c6050a3a1b9c39b86df0d6209fc13b8717254e06241dd83b70b1215642aa8001084204ac18582af04be0ef419b82290c7d0ef622c851d0e6e19f442c84e509c619fc1de8be9097a2aca1dec3bd1cd50c2e2c483b707761c5c210812b08b2181428e873723be062418543bd9e7a38c493d8f3a86170cc41978c4f292104ae22c86050a3a1b9c39b86df0d6209fc13b91df1cb204ac50a830b077a08a4a48412b8c0a147437387370d7e396444c818904ee09fc95391df0e3604ac33f471b9cd61c2638484848e2f0eec9d6812904521c4622c868e8bf311c42fc85b712151c2643f901b16591bfe9d4809882571164627400d801a04aa056c00d0159052e006814a8a9b00342a646a9801a1aa2371c00d1c0113be00684ee8d9700345084105801a0412360c00d193d1a960068c64879300341e441cb801a072a34bc00d18811a3e00688d2889f0034227467f801a2cca11cc00d0471198e00688e48ca700344f5464d801a2812322c00d11c1179600685e48c6f003447f462d801a22ba315c00d11ad187e006889e8bff003443d45fd801a21da2bbc00d0dfd030e00680c289cf003427340ef801a03ba2bac00d0cfd157600686628a9f00343294107801a041a2a5c00d0c99151e00686368a6300343154505801a44da259c00d0c3d127e00685fe890700342a34461801a14c2107c00d041d10f623084d309722bb2201c50512050fee02d83ae87db0034a34864487bb0b4c72043bd801a238401289fe872708649304391802a44ea1c3c04922450d1e006937301c604aa19dc00d0d5223fa174c00d044a215a160c017054e25fa15ac331134d0a8e19c91b4849f521c5af420d882e1152104c493092a3902101c225054507ee0fd83e507ba39ea0fdd09107d639f2070cf0925ba3d440708f59086210842168eb11ea607047aa41d18d0639020b9c723242905863a4878881c303847ab8f0902c238d46e787910fd610bc6de8f5082c303847ab8f090af20a0c758803d04be09641208f431e3e1e2c3a186b3274e3d42070c263085e3d44141892b1e1216140708f431c6a09043c8875504b6299478f415b80a2354a08fc08b02e5044e55f8377151502de05b8113177a0ddc5e4411386f20dcc61140b7964e2c4c1ba8b2a80770e3c413403587f62d0a016cb2301d9009e2ca86a4801f022c048819a801b00b4216802d006a009c006804b0b16056c218800f077a15c401d849d1a9d00ee01d8def0eba33ea01dc49d1be2070467e400f801e340408f8d20801b003401d8ddc804f003401d87090e2e1a3c0078d19001a380c01d8d9b1b8e3822007c00d007600d4016843d0e220e44384838707260744a8a88f7264215c42ac86df26fe009c05b8d431b36380c6798cbb1c12360470286850582003c17486c10b72305c6108cb9165102de013802d006a1c2438888f70dbe07ec29f803b001a4c849a088a4804f00ec00681d1087a091c0fd820303ba09dc132802d006a54542ae855900760034990805103a2082410687171d5a008c27e808b0962279c01391ce80eb00dc1f78946807700ec0898075016e385c0b08cfd049e00b40e0842d1c11093e01684211be101d6089807500760034127825f19aa00dc05b8e0f0a96090403a878d106e003401685fb0d9210b4701424f84be044c01d802d072205841278cbd067632fc40987910f1a1d7c41b82b5007a00b413d8cc50872355c0d88cd0867700f44388cc726a21e3441b8035005a0e442c582b5885a335c66881c110d2333c9b08cc4849f093c089411f823e3372127c037087a01642ca8075001a0e4c99383ef0d0616f441783370eaa1a5a0b0c4310059044e6a7800d1a9215d421e8595007600b411880b71a960cec6a186c9084234f41d285d7090634fc9978d2b0c5e457a05bc0350b1600b203ac00d0af24d2201dc02d00a2012c0278031001a10f41188075190e00ec997815b016e337c6618d011a9634f46a78d491b664e3469583a50142175c31792a4816f056c997802d0096013c018843d016e05840898cd919fa37c411e8059074a02841628a0e82c300b4028804b009e003421e8cfb1c1e335c70b8d8702c237bc6d180591349044e409878d106e0b742c1932f005a012c0278017001a10f4127849d022633e466a8d851c06016407984290ab637b2127d32f0a9e18a431785fb08ea1b242888d80822710f42ca82dd005a00c424e881d085a00b42108de6816f00b40288031001a10f468e8e411a4234242ca862f058e20740ad8d14807700b4643805100620054006843d04620e4401d8d1d1a2e34047208d21105a16549cf83a70c5a1e244108c1b0ba609d4682403b805a10b401680511cd600b402781fb00a2080c0ec8c870e221c6c384871700760b7416b87971b6100ee016804f0062321c2108051007602dc6798cfd273233ba05bc02d009e014464381fb084200ec10181d90e121c4436f83910e361c5c3cb86e305ea07046d34075805a0144025800d006a08240fd8175264e4bca01dce171bf6122c690400d84c2093c01d857f016e0cec03a91b30f221dbc3af82b502b6003408f81b11b36)) (q (ReplayFast.packedGroup 6 0x22be0b4816f041d1e563ca930f1c9200cc76248ad9f9a0b3c7da48a784be32a2452c735027211822cdc1670b35224e000889308bd21ee29c8b628afb21ec2be48a3843e227a1f6c3ed08e9227e393951b127122560c192be8cbb42d477390a7216207047de45b98afe16e22bdc8870d262f0a04cc3ff04be4c6434993190132216c656409980964c6404c92b102e2221c349812d020235a204cc0d100960264045842d1ab102662cd804b0132018c0e593190cba083c113825f0af5197698c804b0f6a1564880865d274a064c02587b50aae162c4ac465d82e2197444386931ad118de31b841988be106422a489381be1d22420c17901b2235402388408f5b0fbc75246c787de1b1a38bc7170f5a0a3a446c08d0126066a445c5cf262121fe09487590abd21f647788dd167521ee18882fb2745152e381870b0e264b942a542cd859e0b3472048778b1244ba43ac3db263a25ba438cd631c89218e0e181c9041d031e210840480870114597404180860104063485795e612fc57c472d8e5a1c9c65a482f843e38a23f4c2dd05a21fa21e9c44d07a520b67898dc71fc1209e1568c2f05610d5e23083570a95209616b82d91c81208e02082d7272d20761888264893f127c2ba84049027025c74e44f392a613ca407c0d501da481c9424203893a080a3fac57f1c9d1fa621690890922157e2af89f7085a3d122afcf4b0fd2157c7578f071e9610bc7a681c108423d1a2afc431114d08ee00085550abe08ea206c40d2a4d1e5e32a8e408f2b00fc01c80451c3d1d763ae82d116711d7672293ef1c591d663ac875d15211e0e8a883d90b4e34923c0c32318b918e600086388d731ae48d5476fa4b64592239c47314d607823aec117023a2aca3acc11702322c623a5c1b305091d2621084548e831d041f583e91d451d0686683ef1d211cce6e88dc48dc71c2c33686e2818712cc11580c287bb00dca7242d185a20f7231fca97151e0c8454544db802a3da2261d1d3283e18fa0f3c4c309b6318201dc1e7007511b60f3846c8e37079c8c7438b83ce0e2a38bc1e70f0507ce0f381f28e13079c3a546ff83ce1e0237bc1e710c51bc60f388228d33522c62a46398e6a395a2ffd3e9044a05d40ec82010909129602c85950949166e03292c88b0b048c174457da1123eb416390388af71a4c979452d9352323c2878b4487a7399c1e9452b93c221d44554529866219d224cc319114510de2ff812301bd10563548284881f4554011937287bf3ce434a43c78a2a065411381d883cf0f7c1e3840f03ce10b42478cf4881f10c41efc3df082a103c6e14415878e10d41ef8cea878f0f1c0f3852d081e10dc2498dc30842351420a8de8886f0f1c0f38493085a10dc2118dba886f14b469b8415a7021ff43c9857b2909103e24781e6878f0f1c1ef8dcd078e079c247842d1c0d103639f882b16a50f7e24981e6878f0a0c0f3828104f610cc212842f07be0f1c675849919e90f1e01e840d093237a46b883c71b5510366b58dbb1b4a0f1e1e3880e87bf34dc24c8d4484bb1ce40c541e79aa2079c70c83df19b610bc6e984251be610dc67f83eb04b90f7e20683df19fd10360f382831c310f7e0f38e1904c6384c1ef8df30d66374c6a883e904b90f7e0f384251c310f1e8a5841484bb161420741e783ce35420f6c03f0afa0ed20f3c1ed1ba653840f381ed07d6374a0f6c40d086233fa0f3ccdb078e33fc01e857f0dee14b40f681e70de20f7c70993191ba609742118df3270244b43fe87610f2620f44d18d0c84bb4c646e983c70bde10fc69c8de304ba53821efc3c719fe0f7c6e9840d885a108470581c11be50f7e1e38cff007a14b42468e0b084618e46f943c7878e10c46e943c7878e109c6f943c78a5a14a42eb840d1a461ff212ec52d0a560f7c709825d1aca01842cd83c71a461fd2293c61301aa17c42f9852726b62a0c8ff8033102a462c3e391a1052237ac6ab805907161d644c789b284e706cc13982848d0b314c070463f90fa1212302c013003a30222fccea11fc2340c86a4571920e50d498544e5844a00048ee8c9689c7087ca88419181de1012054c893032202a224ec0010246059c17444858002024404582e888d711ac1f48e1a88d711ac1f283e31d1d11ae50690ba877b051c34c91828617164417f40ab81561cdc22e87b5002e0c2c305818907790c2e9d6830b08c704a428e834386863db472043d58c16271a1dec7370aba182ca08430b8a3a476217dc2b905a608f2164cecd03623f8209fc2c9027e390411fc2c5047904fe163813e825729645eb8bef2a122f9a055c51d0c0a1cdc185858902561c5c2b880ab23aa1474373827f04ee1cdc9538189275a1afc17d8311066e097c33e84e321d619fc7358485077a08fc1208e410f121ad442793b5152a0b14079807b01024b6c45b824485f71afc72c8aad10fe0f54456846317a60bec3ca43d5a03a408424e8f2a8157147430285590e6e1b7c358830b055e1b9c13f82770b121c5c8ef85710d7e0f5472c846b155a3e4c808903d20723cd4768803d015511ae39b86050b1214742b886e70312477c953871702561b7c18585590d620abc1ea8e59047a09fc13b86bf0db2108433f8e6b090a00f4384824105a61e340ac88370d0a17e482f43d58a3a1cdc8ea868d066d0c2e302851d0e6e1b7c09586b123be) (ReplayFast.packedGroup 6 0x49c427e4121813608940ba84e5019a073206fc99d16a902b6961923c813700040908123015a05a40e781cb01be071499581c302e2026c0118225190e0a1411c842d1895073e05681c302d205c40918225190e4b140688257050a19c4354936104ea10fc2ab9106838702b42778001038608941a580ef13ce02bc091812101be073c0e9802308be0fc40d9843e869702b40008121024613bc06f81710136008c1a580c708bd0d2e1c180ad03a6048409184ef05020cd400080df0386073c0b48171065e026c011837d257a117c21f83b70696000427991db0f450d2e39d815307da12bc256834b1dae362c6508d9100664d342fc434b977e326c25d84cd0a06328a18bc673061907762fc90e4815b026c74580ac82f72f841b58bd08193151c63d8254815b0324056809b02460894000817b2306077420280d1084210b44f8827722090ade111822114e109f62b68bc106260c8461b40c9815a08948c1827d0192048c11281450b56000403989fd0a8d09f6056809b04c903260908123000201cc06491f483bb008c27e40cb889210fa064c0df0b0902b601180970002022c4f387070939026ea2680cb044a025c130918314123a740908123015a2194011809b0b9e0f6c0d980c903ba4af42f4837d04e222d20eec4ad034643d415b81d30b5e12b42be81dd172e0c5c2b784cd0a12389c63841dd805621dc0be85a915bd058630993c0819712140918c630242008c112800108be034406f820f1376032c05a816103a609f421f41618046121411280d103ba10cc00081210246117c06f870f041e26ec06580b526be22bc21b864d028618dc2d2809b09661104a268c630346054c3ca83cd03f605842a188bd06961ff43b08793107a3b0c6858ee2917b39fc854909311fa23a21e6c3cd06dd121610081ff090a0894130817a912b0cd432b436d86da2252445c3311115047e0a1811e859b0b3456a48b7859a262a396c7310e590f7602283dc85830094160423b865e08ea45ad2e5032619041ad4237846e39a2253c059094d19c6882867088db187423648ad85f633b2277c16f09dd0d5e33a830506ad0af615e82d51e090aee720823d057604fa446c28110b500ae01582fb11ae3b3241ac9b529fd15962b287f7911a3a723cfc59325411bbe91d8377181a1bba371c29313c5196e32d86f08c930fbc8bb46458c92227a2efc17926321a4a293c6e30d1911f662c8373169106de1da879f1a4d05860b08fb51f7e3b0c7dc87f707690586a70824121363b8c0b09092814711f4749401982460064051944d099e2a7454c8aab02130dd448940a380a2012409185df106a00643978109289a068c1888613036e028c32280d50ad22184076816311821424293952a8c8b133c4898a20836f042432281b7159e299a0dbc72f0a6e0c4406a81b710c24f7c07685cf080a058c22b83bf26162baa322c4cf15b9028e09180190146035432283751159028e02483110246177c41a80190e5e21841b28109289a028c45680ed02c622f446088ed0a121d9c8ff48ad899e2882051c0490622048c2ef883500321cbc4308109289a0dd40518645899e286a051c37506ca1cbc076816311da22dc45a87670145006602680490246177c41a944d0622191439888ad118a0354430856912160c7c1c989030032303a481c36508ba09ce48189e0803319140248311009a014409185df106a22b4a2688c50ad20dac39880d510c2242c1c9831f06ca0bcc5f68bcf0366173c6538273032609942c6801892170d94476890315f20dd455c456981aa087c398951f1c521f5c2d7918b0ad20992462c21f0e62231454c8aa515560dd422e84592a3e2a7c9278aa0918b0c7c1168b64915b191409185df115a08b451548ad8bbe0c7c1168a608c8b177c322822d14dd191602481230bbe20d4a2683110c8a117410e8b8d15ae31ac06a872310c2058c07646458246191454e84d31709191609185df0c8a08b456b464581aa013402880490246177c41a944d0622005c32288610e46134c62d46458432035418880ed072623143668739044e147c22c92c518a219144618327048e4414a1f82812431218630987630ed2462c423890b052120d641a8ad9099e08b46334835a89a20d418f822d099e302a41aca2d15fa2aec41a872706ea547c3ef881b045a028c57a45df8246177c3c2d4230c4e2aec1908afa8bbf048c5a094b501aa513455683110092014430985df0e62189c4868ac510c216bc132824704a61e14a8b836511da17bc0c9858d251e0062430cac5043e184ca2688ad1c5248241be8ac3091a2182486c7310c26089c28f92c511da547c3eb87dd2316210c42a890b848e09942d786248bbf048c188804900a2177c2d78265282e089c28f92c5155a0c4422e845912e6236c23545df8246004c55683110092014400b9417044e147c96285df08ba25cc6dc846b25da38f22efca6b22a2096c8ad85de9207089c28f91ba915b087c714862711d920d610f821915b119ce8f186731c2915be2b7883490c30b2c4564317862e50945ba8158862f2db45af8317172120d660f8be1062e31b22b7cc351069006600c8017002615bc734886091ff05148fb48f984ee252247bc215043e28d2472c5cb0d251af654b831f167d127e35e849e91c30beca0248d7857a3afa241c66f0b96120a469d4830d1d))) (q (q (ReplayFast.packedGroup 6 0x4f41b98c56827b2fbc08e81a301c204a409e805112a230e410887cd09261992108c10d0a2e0cd4626413d825205bc0b481531ab62fbc0968103066a3244130864f01b23f044a88e87215e340c21683d308f2428209dcc8502760844571413b968e141c34f818518ea1afc4e289c91f1629e4614821301ae272c4c980bb017a315c242889f0aa249a4328813d02761a9c8ae4211990a31d462b8b470422141c0c2872706ee48ec3ef8a790ed2035c494916502aa154221dc50f28850766087815503b110e604d84c286c310b41b0441381c2125c7e043619f76123c7e042b9838239fa06cc41301b24264741836081b30ae4210842d017203648348c870cb90ae615c8ee68827036420942b9857210c484c40d9816a0c442bd40b581b2020c05a90b1085e220a06cc28301b242c424790b6857310d415c441384be41a21b0d4e11f790ae624690b0816b3ef46439069016a411415c82e3910e0b8a06cd0b7010610ec2499098816b04049958ee701063ef401e90b70b06321c83482d3229e1e243f784392132121c85684eb021a429c26f933104f6408a041cee7021e3ef485a83610106408c05a842121325384741888f01b2108c0348a032951020e8d9878d106e043c0419099216e21a421490b086c346cc3c688370f221d7c3c487ef0afe00f485381c10142175c9ce883d270245742fd84130426061430881bb0eee449a023c001008e09e41b043998a460e622ddc5f70a9216ea215c051085507ce6458bef03e62d1c035820313c2244c64941f399160dcc48d41d9817203940ec817f03e512ce10f80d509651c5e1c787168def1c9c10f839b0fbe20143b486112a1222cc8b2930b277602f42f990f885d7035437b871b0f620bac42a434789360d1a25ac001235a4e944d584b49103026c9c3435782020d5a43cc56104a62b2a43bc28121e90b3616689fa8bff026c2ff44b38966547a432c1e106851fa63f4855e89df160c27748638136177e115868e8b130cd434985cf0d261624a8a85de826b04cc09a874683af13ec06881d690bf1d6407048578fa2083a429cadf07d621c2127cb57049d19ce3398867276921364be8bd690830dfc4404801825219cc2af46d18da20dd4640459791b64d0a181c52b1156278418185968ffb133c64544918922123c72047cf8b8a1a4a3e5c4971fcd1cf64ed89d888cb19bc98340298bae164c1d185731042016c1d187ef0e7a119401484128f871c0415247a392ca2b1a13ac27513de0aca253c59507de129a3cbcabb0b4a2c823c0c79b25a51d1604f929927f51bee5fd92c723fd1bb61908ae88dd7082478584971f991b1e3c08bba8d5b253464646a990be24e223fc55f08fe125c841468b82321e5a16dc17104c61a4c0b3816d0092026c00086fb025a0f4c0e584fc85af0b5c72082d91c590b5e16b82db1ca518fe31f8b1715160c64589463f8c7e2a3c1898a8c8c7f0c7c18a8b26864721e431f83230d7913ce39884f2894307cc3d78290887b035449884e309421f5a205c40b087919ce549811702322c7a32fc65f0ce31a2c429935c8c6f035c2f1c611230248da020c0411e150eb630987290c49047e8aa811e85f3051c04882f907a6072a054c09b01510e6606885e286db060c18f821506e604dc14a898307321bac37683ad06d9181637586f50c490a7632a8fe084d709ac14e45ff89b60d1a135c85704d61f2a2fcd2cd1c8117a604d91228b83170404d8e708bbb1a0c363436183360d82073c59501cd16b6252884c87e716241f99166840716b464382028b5b000429185ad070626ba2d6c6ad0d56261a2d2c09b11a9080e29191748127026c4c6408d811a024c101459f813654922c2c22924e10f4e8aa8531025a040c1e9457da6663a74315456d81361a8a2abc09b044a4774420454d83c2456c535898882c313ec0b042f981360be22a1c42708a914be0f987ce89e703544308c0689671f7c2b48769255512868c58917051d1006891809b279109d62b382a904e908ae0b7822a87f3026ca9143b59bb24b242a682f0867716542c9900a812b0ed421690e7012a12447204095876a4c64874840107c6436412f908b06923a2c000809501360fe4259833b001e42e437389bc87f311348b09514867702541da931921d2100412c83e321b2097c2cd8679069205b480785952116423c21090db074a054c000806907f23bfc7f384ef009608bc259833b20624f6c2ee87890f1e20843e18629196e238c11e44019fce0fe477f83b5263243a412f908b04b232c480743f988620ed686883b507d20fe21dacfe721a201140be83b50fce1d0c12f826304b2423c8748de1201d02567f38097012a0fe613190e8812b1004868825f211e16bc1fc908b21b212549268e4105f602549e4440184be423c1ed83490802422c86c90e909de2d4c415873f223a0964807916b0512119c2508e1d21c513be2bf94f289cb0d842d685e083fb218c0fe44ad8b42450224ec59f228110ae08092df013604b2171c69302b10af621583c8857709846594235846a0b8a09fc13f05760b4c15e4485a4764dbc919443790aa4a6c14741398e6a148c346813923bd0f3604d8b4e8697026c44e4239813614ba0ebc09b0bfd073e069874503ad05ee61e817a8147539c05141cb804a20020e2c595094d070e0008604817f02fc17f4123844a) (ReplayFast.packedGroup 6 0x2c643852103e217f413d825b001e230c03485ef0ace13a4140871f21ea0d7421781db14c229545318a3f14ae299c111836b069d076e0078c8721ea002c14185ef03b6304c5b38bd118162f845e280d5194a12643cb41db801e321c87a82530b5e17bc31088490fc2076c5b58b5d0bb62d7a0edc5ef04a616bc31088470ed2321c06a839303b60bd42ab88ec83b717bc9b8861304a616bc310883f001e321c87a88970ad22ef45f28bcb05da0e2a0cbc00b190e14840f885fd04f601a400780f9050243d42958a5917ae15a45b0400b84a616bc0078c8703660a0413d90f5001614840f88465260e1ce40cb86690cd612340ed80f917ae2d8452c89e1105d076e12981b30016321c9838669085e09740ed931d003e103c1ac41db84a6321c217826312de094c0058c87260e19ac1318669091a09ec39c828108ca07c4290819704ba003c87a81fb05ea155c40484c711d9002e005800f190e094c0d9825b093a0c2413184ad04f60a0430581db096a1c041ae842f12de07ec55683cd05e9002e12981b3001e321c14090f504f616bc2f780f917ae2d8452c83030015076e129860b001e321c0d9825b093a0c2414090f502b2098c2569141050609ec0fa81f70452089c1ad9419155a0bd47fb8d891f4641b476d90172826076c46f880b0ad203e2129c1b30502094c13d800f190e0b8c15883038c1614aa158c253190e1a4c4484253990e003c43b40c985f6214a007cc8704a6078421282b1055a18f4007847f03664c1c12d80c904f610cc14081ff085e12c491a820103ea096474e846b06062ab454440c988fe003c12984250562158464384630452032223fc1b304a6109464382b1001e096c3498069055a11fc8d68e9d086715642b0843288ff003c129934301b5003e1298425056215842ac847f04f60ab4140800f0366078431e85e103fe12c4205447f801e094c21282b10c7a158415681e1190e06cc9839141155a2cd413282f108fd118e12981e1275a118a007c253084a0ac431e85590ace158415681e1190e164429f81b3260e08a48a0857d04ca003c2ac827b0502139229fc253084a0ac415685590ac2321c0d980691d3a10ce13d82810bc110960d980170b16040466582538366094c643842f084a10cc22c89a7098211ea25ac4330a7d094e64386030c121524129825b0ba229ac91e81ff03ee081c32691ad03e22042129c60b0c12180c1408069190e1a4c25a82530036515c154876d156e10bc8d6846b0aae278444386ac896b321c13280698c1618243018c870b32098c349873b00d22234419406980924b2403484b48b33321c219828304720a04304860304c6096474585830b32182c140827b190e30cc6fe84028b3316640ac865d99821a2434390e4868b21b40f58802862b232c1a2831f062a29a2328c3611f690be633682f8819f0ee4067460d8b12101221ec38f01aa1bfa1eec8ab022906460c88cc884eb087c51d40438c2610f2020c04307ba0102000c00104e9180600087f6839700040e540df8002037a09cc001027117f600088a4890700042414565800215922fdc0010d7113a600084e88bef000458a43cd80020f32174c00105d1003e000800e833700040cd45d580021b822e1c001128116fe0008e2a861f0004187438180020e022c8c0010d2d106e000841a86c700041b1458380022d4227cc00109f115fe00089568af7000449e4549800219da2a2c0010bf9130e00088cc8037000400d448d80021802243c0011265121600086b688f300044fe446d8002170a1d0c0010f390be6000940285732eec18f86c6846b3e9416e907a842338cc20140558a3e21fa004ce871c8e00242498e7a801310c4217842d0842388c74282b91d01001e2d783b11d06538472385af07623a0c0a98573075e016400384932009001e0bc85af02a60ec474194e1007e07b43f6875726f23e8c2b983af00aa001c00480890fce1d0c3e287e50f660e840878d2f1f6e1514344890128b616ac12a860d0a92164430e82e7065a0caca8f91330fb61f5c3dc838b08da08d20f9d08f058e40f20edca23099229d2091c09b024504f62bc85731f7d04ee2df8c830a06323a08ac12910bd03e609d8ae3022a04f407c825d097a31f209dc115027a008ca3981db19261164288813a83b7045442c813c822b322c08a813d03e6315a09ecc91042204f45f781db168e315c1148c9101f2000408e83210976157c63e82f927fd076e6488211004604f62668c8a822b133c57140f981f2322c26687fd19220cd457140f998ae04f40ed8479168e0c4408a8ae328e62fbc07c85111909045609e83650622076c23c8b47042a0e543ec884b0fb61ee46438bef01f2321408a89c7192504565a387270a1e1bbc32a820b133e07ac08a85d514f21f243bd447980464eb41be8ae31926315c6228bef0d421954a8284fb2609076e0ed8023042350ec57141db83b632445f7864f027a0d941888b47023a315c1c2894301f21f6c64287b90dc60b820edcbef190e0c449d68b4718ae03e44e38c84827b04f45a382110046322c04d822517de0c4462b916f0fb2212c23c8c930a46097c8d281da88f3008c645837512e213343508c9100d63112108c13d168e2fbc5718c5708f2324c068821088f34eb43fe4211843619541ba84cf191630549d68c851926140c44f413d97de)) (q (ReplayFast.packedGroup 6 0x40642ec81b1018246d419c915a818341cc83a87a5227a1fec3c491fd058a40d408684eb09be0d7202ec1cb071a3e942fa800b20f2000c04e8edd0142157c0d781a5035641dc07a805c80bf027c3c48791227a1fbc3af93fb2702030430a876f10a901761d3906504ee40642ec8fa5007a08bc6c982590e2a3fe419e87890b2a2084122863500ba017c29740a1871a072c7d285f5001641e4001809d1dba0314211812f20ca06b412c81cb1dba41c4050800b20f2175c1d28fa50bea41dc1178ff90b2a1c5459685331a361e24391873f0fde20849c08a130c52035c8b28c1109be473c5918392825f072c1c6800b20f2000c062842320e2175c27d810f1f4a17d404e8edd06ca09dc80c82591ff21c5485e8789227a46d49fd8183050e347a062cfa50bea002c83c809d1dba41d40da906504ee40642ec850f1659027613c827f20324194213843520e241d441186cf0abe138474687a9025e41cc81a833909be040c996864304b229ac23b400383960e340018edd086a09fc13c901900163e942fa907704b23fe42ca842720ca41e483a86cf1f4a41c41d2913f0f52471c41d83390c521e4c5a689368007072c1f29075083209dc83281cb001641e43678fa5007a17d483b871500061e443c7878d0ebe1f4c41b80c50f76027430e85c9079e0dea20ccfa5007a002c83c8d6120310f967d2800b084641e43fa907087270a24839435d942641c20e5c421085a072c7d9848f1f59072e216843103963b842478ede83970e3421683932632072c8d987890f161fbc3a183e5210a197483f85b916a61fd43fc835d27010f960e0848f21010e4e1c686b3085a421c2478094871b0e347378393085e39da1c9ce45071a39bc2188e21071a39bc21684211cea0704739438d892639e21b8d165278a340c2b8435d84263042174c6170bd90af6a39873918e60af4769427b91c209ea150c57d0b42169c34a42998b8a19ac34a41d584a624d208fc45b023d070e4c78299031f03540c18181086d05062ec809f0066021c1cf874f0ea644f44108371054209ba08fc19f012e08a4011858502961412054c1b3193211b4450402f8cda1ce42e7868c805b00bc0168bde805f295c0178b1704262f840a0861101ae1cbc266850b27e6133c25b8159077e2ac44cd8bda805b11740548be517ae295c0178b1704262f840a08611005a449c4238769100a45941f2930a805b2f840548be50e462f5c52b802f162e084c0a080d707de00b2054cbd7005e2c5c0a08be114ae030c0ac85b701524f2c5ef40a994ae02a45eb80c302b205045f087290b6e02e400580d70156147421f84070bc502a60e180a90a3a47645eb8a570152030c0ac84dd156102a65eb818f02822f8452b802f162e084c5f287230386184406b8441045202a4a3987391f160cd42888bbd023e14845ee861f0d3e06144cd838d17b5070e0178b1714ae2f840a080d717be1cbc2858802805f00bc55881c3099e2f7a0e7c37d2a41070e116802f13e62ac20a0cbd90282115c5f08a5717ae030c0e1802f08b20d720e1cbd7031f134c558414197b2115c054c0a902b100be011802e819b0a941af40a989a22f5a017c39317ae02a4066827f005d03360548bdf03aa03341ac8c42819b02a41c98bd7013608940e18bdf14ae2f9439281d509f6026c2fb80cd031e05041748077039d02a65ef839317ae23c4054808d09f60e0c5f2872524da205c425841909f60d9436986a106fa2f2a20cc0a907062f9404d889d288d023604d82391bae0234049439397be07dc1ed809b044a1b5438e435d96be2c5c5ef8a5717ca4b3c40c88430a1a1cbc324802083cb1cd4a0d40e99d963b347548e1f0f5a3af2061c20301d204a40618c870e6a06241ae82610e6a0794a0a867f10d50d760618c8706ba4a5421691de86bb0984061418b8df222c2074c3350187030c1ae80770e6a1a4400585210dbe07c41ed820302f228248aa896b0606108c22a40c380161cd429086df06ba07d42c484fb0d2219a43378693031621640c4846f118e11bc101800b06b20d9435f886b014643140878acb018626fc24380d305f6174c59680e909962c7a1aec7350d2219a400585210dbe062c1018129031211bc216886a86b70a6c8af435986b2321c9ac89d525290d6600585128613213c9da86b500871cc402143038a3a117a03ec07d1bd507fe18f886683eb07d40ff820102ee153c74e41f98ece1042056c1450159052e0fc88d2811b052c04642ef90e61942176c3310ad50b8e02492b08563321c142402f813600ba141c0d121dd072e2f78df8802f005c0e54095812a3a9a13dc87508d509d603e8e9684a704043a641fb84f223e20a5c1710295050e0258d7682472b9443841078b8a120a053c225013648fca9280930a32041c053858910d5029e05380230245029e13083350126148c011873b0126146404d95250a460fe40a1842d2362029c24f41f784c2097c0fb80230136549419a83db083907de112809b01a247e40fb81fb01363cf20fdc225013603448fc81f701360fbc12f8e3083ef097c112809b247e0cbc36041ef852a07ba0edc09b02f1065e383841880d30e3c17682ef0941003e46e800e803727e4399400f91de09d443e400b8366002c1298587190e01a4007859d095a12744088207141252aa007cc870f9e006c0cb82530b0e) (q (ReplayFast.packedGroup 6 0x2fe46da840726160efc9af8405077221420e1c24d012e051411d831727521c0c38982650b5e173471483650ac90506530802d043e302c0a08e8b0b5e38a45b2414186ca0d644bb806b06dd04d609a8b648267241c3ef880517f6175c01993c50ae2164c02d857301ae1f5c3e3874504da21140a081330aa2111209ac28714c2302c01689070fba210c3eb87c723161f7c3b4821f0712084c1ed894b129e184c06a853925b622ec42a8c070066027c2ec85730b2a01640a081c30e1204dc09a87808387215402c809f0066070a143ca61181600b448387dd10861cc498b8b648427084c6058a61005a1cc414385c884272fb41098c0b14c2020455c8335057e0562109c2c5057a084c55c82eb0cae27ca109c2eb07b60b141c68c0b1296253c530815304260564394802d120e1f7c3eb87dd0ed2462c3e3884316ca184c45d92db10aa301c98b85b50b6201640a042eb94c20b141c68bed01022ae4109815914c2302c15fc02d120e0afc3ee42c5845e2fb4448822f058a157c10982d5a6e64b22162c077021e030215fc84318622d9215ec55f071a05e40ae8ab8842700b43498a61181616bc04d8b1f04262f34458421996ca29845f68c0b005a13740ac80c30102086429c87632226462c3ee91a1243e099c1b2897713ca148497242b9805a302c530821902a60adc56285cf05721d8c889918b0fba487c1b2835912ee27945b291a104ce363215cc02d14c214e45b242b7845e0e32143c0d516c90a061b2835884f718048e440258a3a00920c7c3091529009655e8281004902be0579490815730c40c740258e6e4eb436f89c70d5602ac22c827f087e107c012839108ea158a0c7d3cd02b105fe1f590768127024c6388a7118da09ec634817f167e4b3c40c8843102e461440a918b0a1a1cbc15b89b1135a2e4430980d500424d6c1479317006602ec2ec818f067207e421b836524a200b20c7cc6d1722184c0498c7114e209ec634817f167e4b3c40a918b0a1a00844d689b126b600cc05d881910861cbc98b80d5051e17640c785f3052201643e38c3f137a26cc1c5417f84f614640688881282d024e13d8c69056e29c4636851702fe2cfc92f851b18ba101c06b8bfb100e1dac0759165017201dc049941682ff31b413d8c690e5e00b4143817f033e179c08e8772850f31b413d8c6914e214d4918840718ba142c37d427b84f62b6c22e84d318b109ee6368a7100462cfc10983d518e21c8c13d8c3f1332056213dc6e5033e1aec28884f7080e0ce46388b3504f62cfc473828705ce38ca143ca71042631b43918b9101aa116462e8bfb0c6e203ca1f94df100e1ffc9b6876b107e1e6407591af2236349a13dca7118da099c5c891a10f5e20145fd845918b901a630980d5071e01a417541a78172069c3a582670e2d092e2b48ada84933c5416a8fe4845f01dc01e83db09263ecc03b94e10079089672f8f608167179422b80b283ef07dc21c41ef858e40da0c6c3350319051e0a382bd0b09063611487391f1601f414c801d19524ffc2be858902f2094c13d84b9180501f60de8c8f00fa2b9c62d818d03de3e2c616831317e50076009801d01160e820f7cc5b031a32541908bf2831b316c53e80f9037a323c0c693c508b231e20c6c5af18b629f407c89070fae462c1128077031a29f407c81ef04c9089662d8a7d01f2241c3ef87690a722e720c6cb9d18b629f407c8311120e1f5c8c581bd191e01f457380230c264b6c42a8335065e325461688ab049609240c685b518b606f4647807d15ce008c5a589d314fa273c07c87d70f8e1f7c3b48539180e0504906418d992a316c53e81bd191e01f457380231696084c966865e80fb01f462d831f17e501f653e80f918b6241c3ee88430fbe1da43988225045e0cc46168137173a4b6c0c6828718f214e46039317088a01f20c6c225045e0cc4616813714fa03e462d89070fae08641c48b9d01aa1c245f981bd191e1ce41b6818d169638946444287837a1164647422f89aa3252112c22f18b606f46478225166a22aa112c22501f108be4f080f918b608963988a7d09662e720f7c2470c0e2e720ded3dd14fa03e40de807703de00845ce41ef8a6e14b40f784fb01a208e20f7c1bd00ee08bc616822501f21cbc53e83111352316c5f9806b22de172462489e103dd06f60de84fb050e26a404d83f904fe507a143c1bd09f614dc049852c837b06f41888d82837b076c07c872f14fa08844e989cf18b6491c1b281bd03f22e72117c2250a6e0514199817718b614b44559246844b133464a4177844a026c0bb416ba59e206442191130a1a1c8c30880d725ae46dc9f99165235e02f40b541ad845219b41de41ab87de165402c8e890b79060e15f823c825f121427a842909f103ce13b8f0280db36840b8806c818b301400440c193ee00f2057ce650ed9028615c8bbb0dda2b4a04ec40508d603e2037c1c9068d01b612f885a80c3003c0ed821c80bf02bc036405d889201bc3b683f700ce13ac3c1403f807e24b201ec00304c60e32001c1cb071a002c83c8fa50bea000c04e8edd007a02842af81af036206ac83282772032017481a80f3058a47f43c487910f1a1fbc3af8837018241c49ce938122ba017c2ad806118210306211907480bb072c7d2838d0bea002c83c8003013a3b7402e90730142157c0d7906504ee) (ReplayFast.packedGroup 6 0xb600c8a1714420ddc0138a29145e090c3228029804e28a400c8a170a02141c51580251461009e00e8019142e009c5188379005228ac5168a190c26137c44288891442090c91d920d1c521f7c3eb85f30be220148c587c70a22116451280dd24fe4a1420380a5244649e450f829b260500a60138a310032285c92a8a20804f0094515800b0d5e079401340198052080c5188019005900a600c8a2b004f13345174019804a28c400e8a2106ea00a403480190caa009c5148503123e0c4446c8314804f14540128a31260a009a014c02514621a840348a1e804f28bc00c8069143e00744aa8a1d08b203440ca822702a2083c28a83c709b6103c0714019945a03445138069143e00a4510845d08b2288c51283c10c22007432a808f1452305401383c7080e110c40387e100de00649de408f8a061aa442e4069966a00b60148a21122628aa014ca2106ea0072013c3c70a2a037a00ec02d011e009c00e8159045a00a4067873100d204d406b8081016e5474a8f87df0ed221ea05bc0d702a604d405b8029003a056403480cf06ee2c6c45484c70c7e0ad40a040d7804e00740ac8739004a035ca398f8b0b12044c1b282f5066a17ec0fa808d03aa0d7a089c027003a056406b94730a2213ec09a80b70052033c3988069043e5474a8f8b1b17ee1f7c0c288a30ef21f540dd848b29a1035e09a8029019e01a40138025156a044ca8e40b7804e009405b845917f902de03480cf003a05640148027004a063455f815701021cc410f80d72a3a131c608849918060efc95d80b682af08b40134029805204d45f34029804e0094067873100d2087c30880d70052189442388490ed21f84075951f01720d9413988aa805300a4559893b127e009c0128bf3003a033c39880690256547c4558147966a2782095c0d70c221cc410f83890fbe1f5c3ee8769100a210c8b28447235e01e42c985f30be24a842de869b10561bc439f8661078900a6013802517e600740ac8069019e087c0a9802328e62c6445584fb247620d43ef85f30ed220148bd8459017a2f9c30880d722ca111c87c93ba803b01a4067821f004e009409a801d09a224ec5f3861101ae051c0a98023163222ac91d93bb116604ac3ef80bd01761da43ea880522ca48dc22393790e9e1fbc01485071425051e034813509a22f9c0678611127624fc00e867d0e62087c1c489731566241c49088b10ae253f43eb85b50b6217c426493250fe20eac32d8552828301a45fa89091639007609a867d00d2033c013802500fa2ff426e88a9098a2afc13e801d1805033e067889101f104d622c8026803b0cbc114876d27fe269c46c801d098602440cd870e819f009c0128c1301f201a40678023164248ec5b387df0ed214e403b814709723002067c0f909a62aea034c069011f1174013406994b2134c0348a1b066a01a40138a1b011e29740d6814704c62d0a047c02700d2286ca39851100d2009c50d8f8b14a6199c0118a35005a0e24531802514ce1c8c52f845928be184452d408d84521ce40d6899b0cda15da034c027004a299c034808f1436008c046408f804e056426e845d14b102362878a3480d300b40ac8027004a299c046894511ee01a4a23808f062212ec3908a5d0d3e1a842688a5f14aa047c52c408f82b2009c047809727fe12ec52e408f805a23dc0138025128a298c52c85b71c5228fa046c027004601a64f98a1a807703444404027804e310c034803b147d01a6046820300d2009c067802d0446467440f87e10076002c8b8890706ca0c445b5836b16ba01ac54c831916b619bc16093e10bee0a141b2866f06220b049f085f703264a3c138899700320734186832704b208dc1dd8052811b04d4580803b807601a601384cd02b2132c267850909f604d40468b2501a201a2046c20301522c62034cb25157e02340de403b819e184c09a8027005a088c43392472412482c8ce831106ca16bc40a881b231601a451a803b051a099c047835914ce0dac6c68a54811f0c440138159296a135c1e6809714b100ee2d78027005a091c40e803b02b2189c26b8d9514b100ee1b28311004e00b4067872f00160d64533836b0d8a295401d80d100d61964142831504e20b04278808f0b360732034d19d102a462c40d881f0c26482c904872f26b600848d08855006637ac19f8341087a00ec03481570d020cac3e0936c826b009c285813502b205040138217019e46740d1802d248e49541b28359128a257c4ad87671019050609a8159004e085c067850b233a207c3f0814106b21efc0164141804e2dac92a802c826b133401340cf805a033c6218026819f033c55d8a63004e04d492384fb0a12304c06180a901f104d61b2835918260ddc0bd806b1641033e2678027826a0c446058a61005a050455c8ac505e6086415c8325063219bc1ed85cf00ee4f845b2802706ca0d6434a897706de43dc16089970032033a013c613043e1cc41cd834f1c521f5c2b98027053d05065308c0b026a0c440a08b9716ca0354309814502b200b410f817703862fb461885b7140e20fc714807723160d944b189771d3a49ba0e1c13502822e5c0a2831102ee302c5b2861302b22984016821f012e093450481c3048e094442a918b0fae20fc90f83ad06ca258c4bb85af04f6115c0168a6116ca302c30988550f5e1da460380b9100a))))) (q (q (q (ReplayFast.packedGroup 6 0x4c1408f81f5033e01e400e865506fa04241a5802d0e620d94a8f87db0f722a9418f8119097a4d9c5d2828d16e101e622e811f00f22dc41988895154a007418f880080f3047c0fa819f06ca0f6c33e88951616246448e802d0e62547c3ee88430fbe1de43ed87bd0ee2087c552811708761bbc18c813702ca02ec05e818100f209d405f874710624eec3cd814083eb06cc012888b112a080c4208b71154a2c2c00e836d0211067e08f845d1765047e1b285cf0366047c8b884fb0a12142c2678cf715560d2c588411f912a03362678018811b1334143402d805a2edc0128baf149a023455384cd176a030c19a865701f102360168bb7004a0332016c02d154e0234066c4cf175d02360168aa709a6117407c402d805a2dcc35f808d05162ebc6df82c101f102360168b730d7e3e2c17b402d811a00b41a58b0d08ba0baa016cbb506361afc1458baf00462c34a1487d910961f6c3de808d05ce0074325802d125e2eb435d819f023e2e9c95a82930199023607c82c101f21afc19a82c505f21ce4114808d02120b9c00e8385089e275a046c3350bf651cc19a81f5011a12e45d342f98d7e0bde1628b0d05d749545d742c580d6008c14d8bae858313445da42b588b20ad458442bf8b6e192c190817e856b11645ca8023154213741168ba085370a6c0848b93056a2c4414584cb00fa0d2c15ec4cf15550ad6528836924d50a6e14d8109057a0ad4582877500390ad628482b4857b290c15cd25514650a6e145829b099e00641a584cb14890a6e084829b171e0dac489429b821214248ff881710960a6c15ac36b22e10a7e2678a9c85370424350801d240625c2146c33111b10a2e266828a84a311645ca410982122e042668b7d04a22c0c0118a9b09ba11745bc425194822dfc1288b8316ee0ddc0848b81099a0a345be425182122e0401284cd16f9042614d82511706042400e425184a2080c581429b804a2e0c14d822d16050a6e5bb8b7f14820ddc146c45d16f2547422c8b7a84a32ddc520802504a22df2084cb7d02122dda145c1d717710a1e1ac827d84fa2e441438b0f0a1645c41b9801c850f046c140c09b0731075e0eb827d899a293a0ebc4cd04fa2e4408d801d06ea075c8b84273a61609ca13ec27d099a2c3a13ed25504f713345c8427388ae2e1a138d1c3171509b6342882513b909ae669801c84a30d641b2926a84930daca8e4217820234d42a58e62829b0ff40a64207a4761f7c3ea877906ee143c34f889f12ce122c951414d885a085c13081f113ea01a412d886509e229ac3378207029a4c74983874908bd085e13089f5263201a41f980db02f25242106c3811da5014e124826103e20f6c131845f00a6150c1038a09032f31cc205405384c207c41ed8263032e25bca02800b02fa096c3ca805304821e2400e80db227a0b4c1f0820d020e1ba2106c96f003a085ca0282d307b6117c0f8800b1d321df450481db04a64af422a820d0e6a0ce41a984030846349c816405382f2014c17c840a84930f6c13081f104c6108422f8455040e31cc22f84551412102a083c5cf04c207c429082630b5e0aec08384650c621c7c00e824909b2094418f840884a30e342638081150109261248af5097e2bba124c01904922be456b8aa506ea12ca124c249097e2a8a124c21d22ee2124204826b0fc20dd490f423b93361df4005801d02f2026c2c4852103e23a740be823b0206078406782a50e6a198a11dc58902a6088e05189bf05a635046bf805b201501c62e7825b04c60aec27880711b7108661098217842e0b2c1678fcd07d6394a10bc00907d61944169909c84271624036420f801629dc07c896918aa010c5cc4205a8561cb44798c6883f70a2c93f828d01aa184c53f41f785a6090480482f7217d07ce277824083cb0a14413854b12e90756113827903f6159c60c41cd802600540008254838700740e181c5185624920e1c6511f82193c6b741c194a20dd452141a186fe145c0d041ad976212ec5d2418b84fe01340c54195889a51fa07fd4e11f0e0eba036c06d032a03fc0d68025004600744bd817b0b6e1c6459e837918dd06b607f806d032a10b4210800b0dce07dc00e897b05ea25dc412817b0b6e488c32784ff1fc10656130802681ff10bc218806d06c203842168421003a0b7463b886f26d20704855406d87b6026c028806d045210bca8a89f50aaa065400480d906c20f9c22c842d084210c40d684e701fe04b20d6d0a5213e3b940e090a0832b01b4012809b09a225ea036c3db13ea026c028819302de1004431801d0d961134036419380a2062e20080ce830b00241f780d882ff062c338417b904a2ffa04ac0951c7e0b74728417785a21fa20acc12b2789055e00580ca82ab132ca75403b8a3200ea078c01d098238c2072c0e50e120554078820482a310b42024141817e188c2b99393061616f205fc6f90c1e02fa09ac0ef07b1044e0bf838c81c7108478740df85a2092206ecadf115a2cc2065c0cb08bd035e71883ef1e79033e87a801c816f11645d040a585f607ca047c7c5065901a609f801c80bf105c22f402d976a2edc5bf895516e500a6229805e804f216c00e40198032285c0138a29030a28b451082430e6200a40128a310d3e268c00e4029945600b451080290032285c92a9247050228c2016ca2f005a28c401284cd1455) (ReplayFast.packedGroup 6 0x1d40b8818b00d201d40b6859b001600ac03dc03b02e2012400e808b00f3214487a402b80d209dc03a82630016007416d802b29c205c4024840101b900ae04d8385067205c4024801d08020bec01580a501ba0cf41f4901e80eb097c0354069803a01dc12f806903965074165806500c602640fe82d080d30b54034406b803a0b4403b80c080d3096412f801d00d20b4423984888077150420a4035914e4bca017c6d9126a01a2016c0db2211008630980d52a5600849ad91ff0be200cc40a918b05220a3c02c91b5281a021a008c02d002200bc22e8b84805f00b400884d109a612e45c88a9d171208a419a8459006900b6008802d04f60044521803b066a00bc5c9865701862e12017c02d0022290c5c7802f0d7e0a6c1be8b05259e20543ff803b00d62e142e780970c1a0efc139406b899600b201dc011053e00b2017c02d00761afc14d81d7002200bc035829e805f0044016803b00ea290c05c8725160a01e40178a9c80f300ec01681d700ea1afc14d8279002223d47a4807880eb00b403a8011053d01e625b8b8880eb00b401d81d70d7e004419a829b0b4a2c1403a8011003a195413895210ea2108c03f4075807600b400881d7066a16945828b8f14864b3c40c8843102e212c11081530cfa1df400e825906f225c4004860502d60fbc5c38457170900ee0168011011a2e4a017c50b022e0d12016cb8d00230044017803b00ea00b458784dd017500b603a845d005e004401684d3173500b605b80750a3e089c03c8025007600440178627005a06e43ef88050ed21f6c3dc821b003a0e2426e8b9d04a2192c459950917f645942f9807a816f00440178a4f09ba291203dc1d91c9e0b9203cc075004a00741278367166a042201dc03b00eb004401784d5017900ee00e8373002200bc313802d0372009401d8a4f1246249c5dc8459174254740ac403b89aa00be00e8011005a00ec03a8079004a093c05b802f042a01ea017c025003a00b45198b11005e02ee22e8b0680f701d403c8025049e01ec0128a51005a11645d1845d2a3a01f203dc07500f20094127801d016e00b43988321072e1f74421845900f6291c1d4845d148901ee016873106420e5c32584590fbe1da43ed87b90fae0e24017845d121e24445ca950922ca0dc403d80ba816f0094008802d149e2c3c5dc86f7016d01e60088079017b2ec413e828a80f3133400e807509a20c84007802d0e620e24525891d12322e64585890706e61f6c3ef87d70f721da403c8bb30c9601ec22b8b9f13be54241b880bb817602f407282e480f707ac3258321120e1f6442587db0f720dcc39886d102fe138c2f885f30b6206a40d291b905ca1a6c0c340798d7e01d4585801d09a22e645258321005a01e40f48445017d01e600e807516160dcc2688b99012e01e4084837f00121afc190802d1496246448e800f00f602fe22b8b9e80f7241c3ef87690fb61ee43eb8373071254242228371017602f4072805705be03dc1cf40798d7e0074190802d1496241c3eb87c70fbe20143b4807516160dcc2688b99123224740078457173e22cca848bfb261645949e281330bae164c2da835b1a8d01d603a8011004601e4140828b176501e6011801d002200b40eb8bb1149600bc5cc80970b3e06b203ac01d002200b401dc0191552046c5528025155600bc54f8011023601d2017c21f057d004601784cb002100be008800b005e291401d8b0724aa06f44208acd24d500ee0178011040601f4284802f0022080c14d806b153e07fc00e40118022068c01680cd00f200bc33e803b1732243c4888023166a116454f8109056a2a1c2ed812b02e61f7201dc07b0076134c552403b802203440668079005e02fc19a806b007608e45d5801d06de13ec32a88a280f700440668079005a008c2698459166a2a841248108802300b4066802f017e00745ab801100f62c1ca8e8459161101ee008802d019a087c01780bf003a2d5c90f87dd10861f6442587df100a1da43bc80790e62047432a820b0a1e081c36b869d0d3606fc0dd85f3017607ac37a860501da0fbc487891124f20942008c02d019a087c01780bf003a2d5c90f87dd10861f6442587df0ed21de403c8731123a24645cc8b0b023a1954105850f0dae1a7434d860522f649440dd85f30b6602ec05e81eb0f0e03b403d8010819b0074525802f148a01e405f81c1019a134c00c40cd8e7200b4398802323aa28cc288811d0caa085437e8a4880f300bc03c80bf804a292c0618b9880f300bc5d9807d031a134c555402f8b9e00bc03c850910ce0c443494079912a01e41ac82bd005f00b405f821f00f20d642e78731005e025c44e834b0c1a043c1df845d17662c2c1bb923b0a1e24a406c88350fbe07ac22b861b100a111c5cf402f805e01d622e8aa4805f00b405f807906b2007418f8119097a241c3ed87d90f72212c0178bb3174a0dd432a80e105c24bac09482931756073c084828d052a2dc2017c0bf005a007418f89070fb61ef43dc8771097a046410f807906b2173c33e82ed005e2ea45b783750caa033409b80d905ca1bcc0b2807505fd033600e83752a0a038427d9305025102fe22e8a4b017e0d2c06640bf88ba292c03c83590572294203cc079023e11745254079823e07d41b2802d0e62547c3ec884b033e01e41be8109003a1a8432a91a909f6)) (q (ReplayFast.packedGroup 6 0x1142268016808b00c40b7805101361a3c22b84fc80630074009806b005638c479e8e41058e3c7406b81c48027004c018804f008a014c200802680a701140098031009e053412b840100a5011613f80318062004c0a6804504ae10ac029c01d00562094070800901b20b740c281c5200900c6009842b04ee011412b8013029a321c277801d005643ac0f987890f221e2c39f911d0eaa1d0c01882e700a60f6c03a80870146456c1f880951d3639542518e9e812b07146ef900a80eb321c009814d005643ac0f98789223a007416e80751e4a119c1f88f6680eb007416e8c870026053401590eb03e61e2c3a18789223a025404c807522b60ce405d4075803a321c341807480a701140188331190e004c0a6802b21d607cc3c4911d016e09dc12b801d00a6021c0574053808a00c419882e7190e004c0a6802b21d607cc3c587430f12447405b827704ae007416e805322b60ce404e8095013202ee19e8f1b094e38ba029c76d292100c60228c870026053401590eb03e61e443aa80b704ae00740f083370cfa00c41ed807501460fc402940a39c8200ac6bd8269201901d61ed814d005643ac0f987890e7e0b741f880a31ede3c941448f668063011464380b7066e004c0a6867d03c200ac87581f304ee004412b8311014a0ce41be80310176007c39c8074803f5054294801f0a4d02ee7208243005643ac6be80f9109a014c0f140318f161d0c643801d00560b74018809c816f004c05b80510bd102de05b8045065e5204009802b017608a42c28c1d01de15840ce40318062025419e8c5f0bba3aaa04ac2dd005602542ee8f26817701146438013016e0cbc13b807507e2029203ac01d00260ce41bf837d033238cc201807505ba40b4873833d1df500c678d84a7006102de022832f290209dc1b28013016e00940118385067210ac0158045065e08a460e85590ac200940f08335247e05d409880bb08b6041429d83428177036c0f08045190e0c44009814d052600ac3da812f017635f403e80f928f239b41cb87db0fb21ef44258491123e24e437982fd184902ee00e814d05ba4b340a1809c816f004c2158045065e02dc0158013029a07840a88342816f011419781e1002602941bf837d03320d0a052c2ad1bea0aba043c2e70026053419c82a70552021a04eceb91e620cf47bc40998056027462f4087810e3bf4874833d205d021e720802b010e026419e87a726da3fb2051c947124a164c791409da6da3aaa04cc02b18be4db476740878056021a046c3852612100a043c09526da403a029c33b1249011600e8013085605da018c02b1cba38bc2458e5a80430534349401580a2224a009c01d0042004c12b8261008a00540f0808d12a100560298401006200540108101050601141308257003a321c00982b10b1a00042c78087011b0b64a708040810f00ac00481c301b1014e009801d104a4aa2022c02104c20074009802b1d060b645f540418056433c74984a720110086009804104b600740108045001605f401582410f22014c16582d9147a33a2029c7550012124c1f590051bb641b2020c013003a021ca708021879e2fc484e40138082008456585612902078495e801d0016004c1308fcb02020c04188810f06ca0a4c015801106fa0dfc094915502a622bc74591a701a6052c38683d7013a11ac96682e10f6e462c1488d7f01450086009832f008204a48fd837d22b611ea009c04104ee09fc0108053003a004c56592bd25da0ce41ed800b016d004e010801307b6096c02084730202096c015827f261e0074005817d04821e443f58099015a0ce404690c503da0ca204cc0a50251004e010825b14d60b9c0208401002600ac13f930f08e60074005817d263a231c051934503ed0086020802b04ca0084033887904aa0104200827f003a002c2c6802b04ca008403383db10f204040e68099067202dea70808c813300ac46c91b0811b023416990d11de20cf4814402180821004009802b04ca21e412a802b04ca010400e800b1f9609fc98782410f1244f42008013010e03e42c6887900a604041828011039a026419c823706fe0df403e92cd025233a40a988ff08d21cec29680210bca53849db8dc8813301048ad8099014b074c23d409991b200ac09488ff09f9021e00e802b17d60b4c1c683ef0225014e020801d001600ac349825b0b9e172c0be808715964af40f0856700a61004009837d0252054c2c8931d0446231a046d01920f20cf476e405380821a4c04392bd159618f40f08053234e0df4094405380821a4c043810103e219d439c84010026173c98e8052810f173c12d8a6b08ca1df4205407f8e8229cc6938dc080b32b449238ae0808309fc104807f003a021c13082250082071412b900905ba3c82020c07f003a08940158041190e05f41208789223a021c12b808d05ba3bc480480590c760b9c0f090c704ee0e9c07a82452051023600e8257044a00ac0208c8702fa09043c4808711723904790911d00b2165431d82e703c23d7413b83511e59021e0158e3705ba3a4a03fc02b003a1d74168855f268a08d2035c2dd047d012611e8683209900ae12f806b005601dc15b8049010e0072034d04d1daa32c47f9402b8056012c034801d00ee01fc0b881cb010f100417d407f84be00ac00e807705a2072a03aceb71eea0cf4797402b80d2) (ReplayFast.packedGroup 6 0x5a413f815300de3f2c3ca808304ae014c27e801702de055c6f286db0aea065429881a1115d005e25792b9002e1c0c38981890ab9020e009827f004a0e1413b92cd06723f9c7e68f91036e3b32037c029008a05bc0b480510d9610040968201008213f41e98016808310b40204045802601143998045065e00a400e806f0106035c1bf80a48107035c03fc1990422013a037c045065e00a400e85850452004c8d2867b01ae18ac2b08c1c808b011401b405380264b347298fcd0eca3e22022c33500de0cbc12b91a5003a00a403f80131b661afc218845f085a1084029844124620134022864f052d01fe009852d259a3f840cc89e880df004c014802504fe0e1413b858921d60ce49668e411fce3e447668deb085a0b22035c025042622aa034c385117e1d6a027c0131c9a0fbc7ee404d80263f5c8968fe6808b004c0418ec88053097c01480d104ae00740148045009e004c053858d00d60f2c20d804d021a26fa026c0130b1a1174053804d027201ac1e5841b080a115c9b9919b0d1a126c03481d3087e48042b391cf137d01a603490fd076501ae0099373236215848e589be809f0f6c0228257006200a4026867d1f9612540098e491f9206ac7c2404d814e00dc9b9849b066e11742c68c3b0b7e0f2c6fb841b021901161f88029003a11740538c4702720ee422b80452792004c9b98479114201bc1b0835f07650116009815100524fa400e80a708ba311c63990eb018e04e433e89dd002636cc0e380f11e7a3cec2c090f90e7a0574035403180263f2c8758e2d1e023c5c78a8ea91e1612940f6402d865e09aa014c02d0052013422e84570bbd00a60168031009e00a4012822b008a04a40808301080a0cbc60e81e10ac2469c15880b100fe22ba022c031009e095c00e83db1f961e5400987cd1baa0b0c2d68044805300b40948029005a0404180804f080a05bc19a832f183a078495e85610ace19048d387d10322186439d8460805300b409480290062095c19a806908ba1e8a014c02d0252021c016804f006205a40b7832f056200a43524087809e00c415884570bd610fa027c42d005a01442008031003a1b9c009836105ea54844c2845d080500c601680310251011600980448063021c016804f004a08ac0188095040206842984095915e1c340a5403180260254043804f254e477c01889be812b021c0168029115d021e027802d00a200941158531005a115c0a540839fbe44b47ea404f805a04a41c2802d02de0cbc0278101159607841aa83010ac222bc8d3842b080a01fe3868134809f0cd41c2802d04ee239c027845d0e7614941978029115e004c202843f016612ac240404f80260074016838504ee239c0b7815307e2013c20185251fba3b5c0ee8e4d1b6e3f3a027c051009d01d642b8652808b124c7c4403780261baa016c013005a1baa014c405005210fa016c013003a0114382802d066201d2016c01d006e0114382845d07e200b2022c42d0089014e00980e8808b09fc13b8037003a011422e801306220fc406d9109066202a40f0808d0ce63c4a022c01321d636cc1ed85811c622604093808306720e1435f807f00a60fc40224037885a00da041c09f1c623cf413787a50f420fc43f987550e86377c79d4037993a007401b870503c209b201bc15304fe09dc01b86bf00fe078400989dc80ff004c8758db31e7a16047188127002626041f88f3b269a2f4c1648e40806f004c01b807583c2277201bc385234a01044738403006d01ae0098e410d923c4a034c01305de004c1b080d90ca23e0c4e0879501cd010e07c8a3900862cda024c013082501160098db30b46057402280491e0a390478682330bb218bc1d1879e80a7004c2d1815d03a101260098f91092e3c0a022c0130f963c5a01bc0131fc2125c789403186fe18b40854013803a00c401b801280574d0c20288988027004c01580c929c2037201bc01d029a00c401b801305f6233a01bc031003a004c0158123006200ac0a68265003a373c3c587430f221d543c4873f006e15e400982fb1bbe01140f7907c808b0fc41e14041804a1f0c8ea4031803a014c12b8261002600ac018804104fe031402480d8808300c400e8053190e098412b8013005601140208083018a01267258e8303890106130803104ae09dc03a801d002601aca708041058e0124034406b803a01148fd84d300d501d619a801d190e011404d815300564c3c0f98789227a01ac0438beb00ea0e1419c849300fd01d604d801d0dba1b6c8aa8074810f321c277801d002600ac5f194e11afe34cc0204075804a1634009802b07b6368418184fd1ee2108c1e482e90b2101ae015801d002601ac4e8848f17d501ae015930f190e07cc3c68837003a13bc0098be329c235fc7f58041139a21a48034045802600ac319889b29c100c600e805304ae0984009802b006209fc062806b01b100c600e8053190e098412b8013005600c40228083018a01ae2538e4a80a7004c16c8182808b098412b803100a2004c02291fb00a601ac01881c923f6014413b85c1084201d410693050bfe115c20540758842321c00983371bee15ec18783b7292101ae6aa8261024a0a9407e870b11423982029cc87070633dc8ef8d130b860cda027c45b0d1d011613082570062026c0b780510e2200c404d816f066a0144365812d0d1e))) (q (q (ReplayFast.packedGroup 6 0x344046808f002206cc0068005289a005c1ed828504ce117410e8205003a52dc3c289ed01aa184c8d087af2316206c3b4883f1d2a12a488586250c4613ec019807702c61a240ef80290d9e2bfa047c08d01a206cc006822f08ba018400b8005050a099c0088265048e115c0fd918b0fae0e74a0b408d836600740028243002e0034046807707fe08bc56094b70f0a004412c80d52216184c3b1918b051e099c04782f1063a0522047c2cd0a9a21aa046c1b3003a00141218017001a09940088247011a52dc191878501aa184c14887af2316206c3b4883f01d603b405c828504ce115c22e80a113da38343978411022220a40da813c811b06cc0068017000a04a40c7855e8027004c33d401b8026006a044c0131059021e00989be810b004c399407f80262322039c0131c8501be009940480db004c7d2406b80263eba033c0131f5901760098ec080b7004c7d1405980263ec202bc0131f19014e0098ec680a3004c7c1404f80263eca026c0131e1900e60098fbe8057004c3284029802602d400486511f7e3b0c00380850b761a24125400782c60022002c029002e00342ab800502a60f6c7e58097049a204c1328405002200ac17388ff000e02e413c8039009a46f422b8596809b0074102897b05ea25144bb83212756035447588028073004c05a80090ca23efc7c780390d121dfc75987ed011213cc0474007803a025c1ed8265005610141df8011049a3f2c2ab874b04ce383400382cf009e004c35f86e71d9a0174026404f8026390c4bd4007802602d43288fbf000e3b0a014c017001a064c1264005801a005c0148013045e1014008838d02a60f6c7d18faf1f6209947e58fa5268625840448dbd0b760ebc47f80d50fda184c30e800500ae0184430876101d6069c93b4029886200340a9822f07e200a200bc00d0d26005c006822f04b2025c5568a6b005b11748844017802e0dfc006944d04ee09fc0128693005a013c55688d92211013e00986bf07b60e347d88f8d1d82176401991331f4a0fc4094801302be00a2016c00d002e1a4c1bf827704fe1afc1ed815302f20994016804f080a019c01585ab11b21f8a027c693004a05e42e083f128ee01440638401076e17545ac402d80260f6c1c68fb11f1a3b0411985d90066027c8998fa507e201442e08fa708023eac1d1805b1f2603ec1cf4017802e00660068692802f117400e8365001a005c008802d002609941238e43003200c418f94168063004c7d284931f6500b6009800d04fe09dc00b8265080a4d0c008807308ba1cec102836502f2076c74e8385028a2344152891506ae31fc22584510eda10fc1f68e4309f6024c9238caf09662a1200bc3f10026117413f801d06ca003400b8265048e004401685c11b66390c00c803115822b1418f92bb03cd00c6009838d1f5e3e9c2068faa805b004c1b2815f1c86006600c80d515ee2bec5008ada802f004c0a9817903b617046d98e43002e13ec046402980260e347d78ec11f6636dc7d3401f80260e347d383fb1f49005e0a880131c9a3b247ee8d4d1f9d003612f8013006200b400f8029003a1ccc33d800d00b2013a006c031005a007c00b8029003a4bcc0098733044e013c0688051120a0032018c029006200b400f805300d613ec1888331041e219c0aa406b803a00a400f802d0062005c101807d00a601ac0688157220a065a035c01306c2017e1ba815518a9014e018822d002d00c6014802d003e005c9798013004a4b340a38fc0805b00c400b8029005a007c00e80130e6619ec029805989364dcca8a80510b8225ac2aa857f07ad014e1be801306621ccc05280d68063014c0148017005a0d9400f801d04fe017c27d91fb00b210b408c82570061017e101806b002601f421f805f02760a72035c06b09364dcc02885c1132e4c8c205406b86ca1084101807d1142510409d868b00b1014e00b822d005b007c12b8337002e00a41be80ae803f007c0908016803f005c13f80a6802f007c00b801d00a6007c0168359002e00a41ee402d803e005c014801d005a014e027801305de1ccc0ad82c307de3012027c01305de0b5c1f7817a805b0c4408a89b9004a0044021837329b9007e00b812900520074016805300d60cc40278735003d013e1c2827700da239c4f48403009d01b6009807f0e6501ae00e802d00a600a439c801e80a7007400b802d06ca0c4400880130486035c149806b072a4ed40298f1480d7004c3ed87dd0f72210c16f80ab1529014e00983ef1c59007e009867b003e035a016c013002e00a400e802d0cfa1d647168f171e2a15cc02986bf1c82191c12b8f01046216546b7834d01c63c2a029c0130eb203e42b9827f070a01f4754833901e617c48da87a10e86095c2de85951e0100b60098029002e0cdc12b82e70eb238b478b8f151e024db42b98799106e17e435f847101e5005e0098017005a084c399402d866a0c4401480f9003a005c016806b001e014c395816f02a6095c008804300da3f2c03786c306e629b44c8899518aa142c0fc406f8026002432887651f0501b6009836100a21b2c3618401178d01ae012833500a7004c45592cd1f8100b6014801d002e00b41888053066a01b2029c01306c226e41ac806b0022010c1b9804592ba315200bc013005201140b4816f002e1ccc33d805107a5005e19a8029008a) (ReplayFast.packedGroup 5 0x140008589008601bc22f8449043200340028589010a07c403780710b96006c2b68e9d0a42002c13b85ed0a8a00a4152400d802a000400e8017004a008c4dc800f04b20014006805b0092006444c400d801e02440458017004608a4012801500ee0004002827f070a066c00f83f50e1e003200fc023004a096403e80f900ee002c00c889900b200f42f983b1007e020a00cc023070e478a00bc0150002003c131801d00160014045801104b2007c00b80370aae26e4361847d0d6200b40238018805b22641908a6b0d31007e0078001001605b40b3807b002f003c00a80010e560044131800500590056007801d000a096400a8017027e11cc017842d0685005e002800f00ee0004131800304b200740228016802b003c048808b00020074005800502da059c00a803b00f10056000800f002a009404d816702da02440458263070a066c00f83870081007e1e9807e802b026c007816702da0964000826300ee00740058005002a01ec008800506ca007a00ac167060e4ea433c8317054e1c4c00a807e803f000c41c856f0f561cbc26b80d509662a0c2858b3e801f0074046801f029a003c0378001000a3a74019809b04b60534037804322aa4c745358017899620e2007c01f029a0004005817d000a3a740a9800f11fe00cc00b400f803e000412d92ed000a00740078d73008b29ac27e400f811a026c000801f001e004407c85af06ca38a4022401f811a0014000801f010a004c2e08ab704c9007e000800b02a60014047802511fe007a047c0010022001400e808d0136023c01b807308f9023e000800500221cac016c36500e600b2046c00502f1019e07c86131c52482462a4043871a0fac03640378e56036402d8689005900ce11493ff0c9900c602c8031009d007e03e801f11320164027842d00631b24033402d81f231642598a7a803f3f2c132934308d6005a00cc011000a00042af805d035e010a00bc899003d000e03583e90005003644c80c0800b321c130800c800300041318004800300b400c8017000a06cc01980cf04b60404000827903ca5172000c01d005a001400b85cf0366053400c803300622b0406781010b9a171c142849b000100ce00c8017004d00b600b8019000a3a7401380cf0202173412d802d015a4a3c2c1402d802e033c002814d005307840434019800a005c0a6801d003200c400285cf15820aec0164019803a001412d8019029a06cc0be801700520dfc0198103010d00ce0a9814d07b602b4156812301ba0fdc07f4029800a053400b825b1d3a076c2e685c704ee0e141b18473010d0066002814d006d005e1308005800a06cc00c4005811a)) (q (ReplayFast.packedGroup 4 0x34042806f0086003c000800b000e001439c846504ba14840f885cb2a3213b4274844904ee0ba2006c07704c6000c03f800d001f2b0422c83d0801b1ce41ef4007802a003c0088009000a000400b8359001a01f4003805f0039001e02d80070035003600b80050012009c06781011abe005c006814d000a033c00481070b8a2394005828512f2021a00bc00f001208740058011000a00041b2827f04ee005c00c86cd00b20e3402b85d90d2616bc0a6806d009e23ec36480668033002c00c85af029a01bc02180cb05e60c540b08ac8803309949a18012802f0d94004821d00220014000801901f2005c006401b81f2288c2b48ad08033041c34940178b5e0aec7148408802b000400492f2801f00240008034801b00143494009801e003400e80050002005400480250e7208a4011846504ba26e414c8589054214843518e9d04a6151c152823b1511002600a8001001e03e4006801d0016054c002856d002e0d6403e89b9001200e401585f30eca014412d8692802f005400280610022003c006800100160d9400b86930c7216bc27d8066802f09dc1b28015001a0014030856d0022003c0008e8b0b5e096c033877d09f601a200ac00519520032007c00d000a0004007873904520974150858900fe098c037400f801a0014654800d003a) (q (ReplayFast.packedGroup 3 0x1540a7400d8002001400380090006119436680f9004a01f400580590be6003c2f8827f04ee01740068056801f0084036400d813e07b42d487e5034644f41518384800700440048005000200340a6801d0042000c0098265156e170445b875d07de003c0354003800200140048007001a0074010814d00ee0964a0e800315822f5400a83b505c610b40ea8216802b001401380090002376412c800d283a0014003801d0042053403b800315822f5402593a505560acc03280630692002c13f837d00ea01cc06f86bd0a7a0f8c044805303620132007c75d0f0a52dc06f85b70ad2020456d400d800e00240028001003a) (ReplayFast.packedGroup 1 0x40018007000a002400689730016009403e805500610036000800b000e0094001807d0012001423286cd001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30626 : (runProg 6 (evenMask 217) (s30626,get4 s30626 0) p30626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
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
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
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
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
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
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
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
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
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
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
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
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h44 h82 h84 h86 h88 h90 h102 h104 h106 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30626 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3682,Z7345,(R u1 Z3 1)⟩,⟨(R u79 Z748 79),(R Z4710 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1860,(R (R Z5574 u90 90) u120 120),Z1860,Z1860⟩,⟨(R u86 Z2788 86),(R Z6672 u122 122),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z159,(R Z3963 u120 120),(R Z7666 u122 122),Z159⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4890 u72 72),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u42 Z2141 42),Z5778,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3080,Z6835,Z3080,Z3080⟩⟩,⟨⟨(R u65 Z440 65),Z4184,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,(R (R Z5088 u87 87) u90 90),Z1371,Z1371⟩,⟨Z2352,(R Z6102 u82 82),Z2352,Z2352⟩,⟨(R u127 Z3248 127),(R Z7037 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4482,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1536,(R Z5452 u87 87),Z1536,Z1536⟩,⟨(R u49 Z2549 49),Z6434,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3463,(R Z7176 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3765,(R Z7433 u122 122),(R u65 Z26 65)⟩,⟨(R u15 Z767 15),(R (R Z4740 u72 72) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5606 u96 96),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6719,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4026 u72 72),Z7701,(R u1 Z201 1)⟩,⟨Z1254,(R Z4958 u87 87),Z1254,Z1254⟩,⟨Z2189,Z5858,Z2189,Z2189⟩,⟨(R u63 Z3128 63),(R Z6880 u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z486,(R (R Z4358 u87 87) u120 120),Z486,Z486⟩,⟨Z1407,(R (R Z5112 u90 90) u120 120),Z1407,Z1407⟩,⟨Z2390,Z6162,Z2390,Z2390⟩,⟨(R u63 Z3265 63),Z7058,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z669,(R Z4534 u96 96),Z669,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5486 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2623 113),(R Z6490 u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3519,(R (R Z7226 u82 82) u122 122),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3828,Z7578,(R u1 Z43 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4801 u72 72) u87 87),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1977,(R Z5662 u96 96),Z1977,Z1977⟩,⟨(R u113 Z2956 113),(R Z6747 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4079 u96 96),Z7755,(R (R Z270 u22 22) u38 38)⟩,⟨Z1294,(R Z4980 u96 96),Z1294,Z1294⟩,⟨(R u44 Z2248 44),Z5960,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3182,(R Z6905 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z539 79),(R Z4384 u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1456,(R Z5147 u96 96),Z1456,Z1456⟩,⟨(R u49 Z2509 49),(R Z6212 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,(R Z7106 u122 122),Z3319,Z3319⟩⟩,⟨⟨Z697,Z4572,Z697,Z697⟩,⟨Z1770,(R Z5515 u90 90),Z1770,Z1770⟩,⟨(R Z2673 u20 20),Z6548,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3581,(R (R Z7247 u82 82) u122 122),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R Z7631 u122 122),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z4822 u72 72) u90 90),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2083,(R Z5741 u96 96),Z2083,Z2083⟩,⟨(R u63 Z3030 63),Z6807,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4120,(R Z7841 u122 122),(R u79 Z344 79)⟩,⟨Z1311,Z5017,Z1311,Z1311⟩,⟨Z2300,Z6042,Z2300,Z2300⟩,⟨(R Z3225 u122 122),(R Z6981 u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4420 u90 90),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1497,(R (R Z5421 u87 87) u90 90),Z1497,Z1497⟩,⟨(R u113 Z2531 113),Z6282,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3380,Z7134,Z3380,Z3380⟩⟩,⟨⟨Z723,Z4644,Z723,Z723⟩,⟨Z1822,(R (R (R Z5539 u90 90) u96 96) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2731 113),Z6596,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3619,(R (R Z7289 u82 82) u122 122),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3733,(R Z7361 u122 122),(R u1 Z10 1)⟩,⟨(R u79 Z752 79),Z4718,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1885,(R Z5580 u90 90),Z1885,Z1885⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6698 u122 122),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R Z167 u20 20),(R Z3975 u72 72),(R Z7684 u122 122),(R Z167 u20 20)⟩,⟨Z1142,(R Z4906 u87 87),Z1142,Z1142⟩,⟨(R u42 Z2145 42),Z5782,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u44 Z3091 44),Z6839,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4322 u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1389,(R Z5094 u87 87),Z1389,Z1389⟩,⟨(R u42 Z2360 42),Z6118,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3252 127),(R Z7042 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4500,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5458 u87 87) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2570 113),(R Z6445 u122 122),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3488,(R (R Z7187 u82 82) u122 122),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3774,(R Z7452 u122 122),(R u65 Z30 65)⟩,⟨(R u79 Z791 79),(R Z4746 u72 72),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1955 102),(R Z5614 u120 120),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2912,Z6728,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z225 65),(R Z4036 u72 72),Z7710,(R u65 Z225 65)⟩,⟨Z1274,(R Z4964 u87 87),Z1274,Z1274⟩,⟨Z2209,(R Z5866 u120 120),Z2209,Z2209⟩,⟨(R u63 Z3140 63),(R Z6884 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4364 u87 87),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R Z1416 u20 20),Z5125,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6174 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),Z7069,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z680,(R (R Z4542 u96 96) u120 120),Z680,Z680⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5498 u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),Z6518,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3536,(R Z7230 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3832,(R Z7587 u122 122),(R u65 Z63 65)⟩,⟨Z934,(R (R Z4808 u72 72) u87 87),Z934,Z934⟩,⟨(R u104 Z2004 104),Z5671,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u42 Z2977 42),(R Z6754 u82 82),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u86 Z281 86),Z4090,Z7763,(R u86 Z281 86)⟩,⟨Z1298,(R Z4988 u120 120),Z1298,Z1298⟩,⟨(R u44 Z2252 44),Z5986,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3194,(R Z6913 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z550 79),(R Z4402 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1468,Z5155,Z1468,Z1468⟩,⟨(R u49 Z2514 49),(R Z6222 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,Z7112,Z3326,Z3326⟩⟩,⟨⟨Z709,(R Z4579 u120 120),Z709,Z709⟩,⟨Z1796,(R Z5520 u90 90),Z1796,Z1796⟩,⟨Z2687,Z6560,Z2687,Z2687⟩,⟨Z3591,(R Z7254 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,Z7640,(R u65 Z118 65)⟩,⟨Z1037,(R (R Z4827 u72 72) u96 96),Z1037,Z1037⟩,⟨Z2121,(R Z5748 u96 96),Z2121,Z2121⟩,⟨(R u127 Z3045 127),Z6815,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4142,(R Z7852 u122 122),(R Z375 u40 40)⟩,⟨Z1343,Z5034,Z1343,Z1343⟩,⟨Z2319,Z6062,Z2319,Z2319⟩,⟨(R Z3229 u122 122),(R Z6991 u122 122),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z594,Z4430,Z594,Z594⟩,⟨Z1503,(R (R Z5429 u87 87) u90 90),Z1503,Z1503⟩,⟨(R u113 Z2535 113),Z6310,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3397,(R Z7144 u122 122),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z731 15),Z4680,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u44 Z1832 44),(R Z5545 u90 90),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2743 113),Z6615,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3635,Z7296,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,Z7411,(R u1 Z18 1)⟩,⟨(R u15 Z759 15),(R Z4726 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1894 u38 38),(R (R Z5584 u90 90) u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2814 63),(R Z6706 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z3996 u72 72) u90 90),Z7688,(R u84 Z181 84)⟩,⟨(R Z1154 u24 24),Z4911,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 (R u42 Z2149 42) 44),(R Z5786 u120 120),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6846,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z465,(R Z4331 u87 87),Z465,Z465⟩,⟨Z1394,(R Z5101 u87 87),Z1394,Z1394⟩,⟨(R u102 Z2376 102),Z6134,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3256 127),(R Z7047 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4513 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5462 u87 87) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2596 49),Z6451,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3495,(R (R Z7201 u82 82) u122 122),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3800,(R Z7488 u122 122),Z35⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4750 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5645,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2926 49),Z6735,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4052,Z7727,(R u65 Z237 65)⟩,⟨(R Z1285 u90 90),(R (R Z4968 u90 90) u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2238 u108 108),(R Z5870 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3154 127),Z6890,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z512,(R Z4374 u90 90),Z512,Z512⟩,⟨(R u84 Z1429 84),Z5134,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6190 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3273 63),Z7079,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z689,(R Z4547 u96 96),Z689,Z689⟩,⟨Z1712,(R Z5504 u87 87),Z1712,Z1712⟩,⟨Z2652,(R Z6530 u122 122),Z2652,Z2652⟩,⟨Z3543,(R Z7236 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,Z7601,(R u65 Z70 65)⟩,⟨(R u84 Z951 84),(R (R Z4812 u72 72) u87 87),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2015,(R Z5709 u96 96),Z2015,Z2015⟩,⟨(R u42 Z2982 42),(R Z6762 u82 82),(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4102,(R Z7768 u122 122),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1302,(R Z5002 u96 96),Z1302,Z1302⟩,⟨(R u44 (R u42 Z2256 42) 44),Z6014,(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨Z3199,Z6959,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z557 79),(R Z4408 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1473,Z5186,Z1473,Z1473⟩,⟨(R u49 Z2522 49),(R (R Z6231 u82 82) u122 122),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3352,Z7118,Z3352,Z3352⟩⟩,⟨⟨Z715,Z4586,Z715,Z715⟩,⟨Z1812,(R (R Z5529 u90 90) u120 120),Z1812,Z1812⟩,⟨(R Z2694 u120 120),(R Z6566 u122 122),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3596,(R Z7262 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3903,Z7644,(R u65 Z129 65)⟩,⟨(R u86 Z1057 86),(R (R Z4857 u72 72) u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2131 u106 106),(R Z5752 u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3056 127),Z6820,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4152,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,Z5045,Z1355,Z1355⟩,⟨Z2342,Z6078,Z2342,Z2342⟩,⟨(R u63 Z3235 63),(R Z7000 u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z605,Z4456,Z605,Z605⟩,⟨Z1510,(R Z5439 u87 87),Z1510,Z1510⟩,⟨Z2541,Z6335,Z2541,Z2541⟩,⟨Z3434,(R Z7162 u122 122),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z737 15),Z4688,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 Z1845 104),(R Z5549 u90 90),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2755,(R Z6626 u122 122),Z2755,Z2755⟩,⟨Z3644,Z7321,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,Z7424,(R u65 Z22 65)⟩,⟨(R u15 Z763 15),(R (R Z4736 u72 72) u87 87),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1901 102),(R Z5598 u96 96),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6711 u122 122),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4008 u72 72) u96 96),Z7694,(R Z189 u72 72)⟩,⟨Z1239,(R (R Z4952 u87 87) u90 90),Z1239,Z1239⟩,⟨(R u42 Z2153 42),Z5837,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3124,Z6854,Z3124,Z3124⟩⟩,⟨⟨(R u42 Z475 42),(R Z4353 u87 87),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1400,(R Z5105 u90 90),Z1400,Z1400⟩,⟨(R u102 Z2383 102),Z6154,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3260 127),(R (R Z7052 u82 82) u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4522 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1629,(R Z5469 u87 87),Z1629,Z1629⟩,⟨(R u49 Z2609 49),Z6470,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3501,(R Z7218 u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3816,Z7574,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4758 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1967 102),(R Z5653 u96 96),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2932 49),Z6742,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z247,Z4070,(R Z7732 u122 122),Z247⟩,⟨Z1290,(R Z4975 u90 90),Z1290,Z1290⟩,⟨(R u44 (R u42 Z2244 42) 44),Z5915,(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨(R u127 Z3165 127),Z6898,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4380 u90 90) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1447,(R Z5143 u96 96),Z1447,Z1447⟩,⟨(R Z2478 u40 40),(R Z6196 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3296 127),Z7097,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z693,Z4558,Z693,Z693⟩,⟨(R u102 Z1751 102),(R Z5508 u87 87),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2669 u20 20),Z6538,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3566,(R Z7240 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R Z7622 u122 122),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4816 u72 72) u90 90),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5715 u96 96),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z3018,Z6783,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z314 15),(R Z4112 u120 120),(R Z7796 u122 122),(R u15 Z314 15)⟩,⟨Z1306,(R (R Z5009 u96 96) u120 120),Z1306,Z1306⟩,⟨(R u44 Z2260 44),(R Z6026 u122 122),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3203,(R Z6970 u122 122),Z3203,Z3203⟩⟩,⟨⟨(R u44 Z574 44),(R Z4415 u90 90),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1490,Z5192,Z1490,Z1490⟩,⟨(R u113 Z2527 113),Z6251,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3372,Z7126,Z3372,Z3372⟩⟩,⟨⟨Z719,Z4630,Z719,Z719⟩,⟨Z1817,(R (R Z5534 u90 90) u96 96),Z1817,Z1817⟩,⟨(R u49 Z2707 49),Z6586,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3615,(R Z7279 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z146,Z3935,Z7650,Z146⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4865 u72 72) u120 120),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u44 (R u42 Z2137 42) 44),Z5767,(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u127 Z3063 127),(R Z6828 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4174,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1362,Z5053,Z1362,Z1362⟩,⟨Z2347,Z6090,Z2347,Z2347⟩,⟨(R u63 Z3241 63),Z7031,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z615 u108 108),Z4466,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1519,(R Z5444 u87 87),Z1519,Z1519⟩,⟨(R u49 Z2545 49),Z6402,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3456,Z7170,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z744 79),(R Z4698 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1851 104),(R Z5562 u90 90),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6664,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3663,Z7333,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3684,Z7351,(R u1 Z4 1)⟩,⟨(R u79 Z749 79),(R Z4712 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z1863 104),(R Z5576 u90 90),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6690,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R Z162 u20 20),Z3967,(R Z7677 u122 122),(R Z162 u20 20)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4896 u72 72),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u42 Z2142 42),Z5779,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u44 Z3085 44),Z6836,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z441 65),Z4186,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,(R Z5090 u87 87),Z1381,Z1381⟩,⟨(R u42 Z2354 42),Z6106,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3249 127),(R Z7038 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4492,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u86 Z1546 86),(R Z5453 u87 87),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2550 49),Z6436,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3464,(R Z7177 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3767,Z7441,(R u65 Z27 65)⟩,⟨(R u15 Z768 15),(R Z4741 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5607 u96 96),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6720,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4028 u72 72),Z7702,(R u1 Z211 1)⟩,⟨Z1259,(R Z4960 u87 87),Z1259,Z1259⟩,⟨(R u44 Z2191 44),Z5859,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3136 63),Z6881,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z496,(R Z4361 u87 87),Z496,Z496⟩,⟨Z1410,(R Z5113 u90 90),Z1410,Z1410⟩,⟨(R u102 Z2394 102),(R Z6166 u122 122),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3266 63),Z7059,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z671,(R Z4536 u96 96),Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5487 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),Z6494,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3521,(R Z7227 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,Z7584,(R u1 Z44 1)⟩,⟨(R Z888 u20 20),(R (R (R Z4802 u72 72) u87 87) u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1998 u40 40),Z5666,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2958 113),(R Z6751 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4080 u96 96),Z7756,(R (R Z271 u22 22) u38 38)⟩,⟨Z1295,Z4981,Z1295,Z1295⟩,⟨(R u44 Z2249 44),(R Z5962 u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3185,(R Z6906 u82 82),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z543 79),(R Z4390 u90 90),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1464,Z5152,Z1464,Z1464⟩,⟨(R u49 Z2510 49),(R Z6218 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,Z7107,Z3320,Z3320⟩⟩,⟨⟨Z703,Z4576,Z703,Z703⟩,⟨Z1788,(R Z5517 u90 90),Z1788,Z1788⟩,⟨Z2681,Z6555,Z2681,Z2681⟩,⟨Z3585,(R Z7248 u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R Z7632 u122 122),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u42 Z2084 42),(R Z5745 u96 96),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3031 63),Z6808,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4130 u87 87),(R Z7842 u122 122),(R (R Z349 u72 72) u87 87)⟩,⟨Z1313,(R Z5018 u120 120),Z1313,Z1313⟩,⟨Z2303,Z6050,Z2303,Z2303⟩,⟨(R Z3226 u122 122),Z6982,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u44 Z585 44),Z4422,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1499,(R (R Z5423 u87 87) u90 90),Z1499,Z1499⟩,⟨(R u113 Z2532 113),(R Z6290 u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3392,Z7135,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z726 15),Z4674,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u44 Z1826 44),(R (R Z5540 u90 90) u96 96),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2733 113),(R Z6599 u122 122),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3620,(R Z7290 u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3735,(R Z7369 u122 122),(R u1 Z11 1)⟩,⟨(R u79 Z753 79),Z4720,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1886,(R (R Z5581 u90 90) u120 120),Z1886,Z1886⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6699 u122 122),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u84 Z175 84),(R Z3978 u72 72),Z7685,(R u84 Z175 84)⟩,⟨(R Z1150 u24 24),(R Z4907 u90 90),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u42 Z2146 42),(R Z5783 u120 120),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3093,Z6840,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4326 u87 87) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1390,(R Z5098 u87 87),Z1390,Z1390⟩,⟨(R u42 Z2361 42),Z6126,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3253 127),(R Z7043 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4502 u120 120),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5459 u87 87) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2573 113),(R Z6446 u122 122),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3489,(R Z7189 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,Z7483,(R u65 Z31 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z4747 u72 72),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u102 Z1957 102),Z5615,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2914 49),(R Z6730 u122 122),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4038 u72 72) u120 120),(R Z7711 u122 122),(R u65 Z226 65)⟩,⟨Z1277,(R Z4965 u87 87),Z1277,Z1277⟩,⟨Z2229,(R Z5867 u120 120),Z2229,Z2229⟩,⟨(R u127 Z3151 127),Z6885,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4366 u87 87),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R Z1418 u20 20),Z5126,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6182 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),Z7070,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z682,(R (R Z4544 u96 96) u120 120),Z682,Z682⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5499 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),Z6519,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3538,(R Z7232 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3847,Z7593,(R u65 Z65 65)⟩,⟨Z935,(R (R Z4809 u72 72) u87 87),Z935,Z935⟩,⟨(R u104 Z2009 104),Z5700,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2978,(R Z6755 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u102 Z282 102),Z4092,(R Z7765 u122 122),(R u102 Z282 102)⟩,⟨Z1299,Z4989,Z1299,Z1299⟩,⟨(R u44 (R u42 Z2253 42) 44),Z5990,(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨Z3195,(R Z6914 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z551 79),(R Z4405 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1469,Z5156,Z1469,Z1469⟩,⟨(R u49 Z2515 49),(R Z6226 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,Z7114,Z3327,Z3327⟩⟩,⟨⟨Z710,Z4582,Z710,Z710⟩,⟨Z1799,(R (R Z5521 u90 90) u96 96),Z1799,Z1799⟩,⟨(R u84 Z2688 84),Z6562,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3593,(R Z7255 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,Z7641,(R u65 Z126 65)⟩,⟨Z1038,(R Z4836 u72 72),Z1038,Z1038⟩,⟨Z2125,(R Z5749 u96 96),Z2125,Z2125⟩,⟨(R u127 Z3049 127),(R Z6817 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4146 u96 96),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1349,Z5035,Z1349,Z1349⟩,⟨Z2326,Z6063,Z2326,Z2326⟩,⟨(R u63 Z3232 63),Z6995,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z599,Z4432,Z599,Z599⟩,⟨Z1504,(R (R Z5430 u87 87) u90 90),Z1504,Z1504⟩,⟨(R u113 Z2537 113),Z6311,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3399,(R Z7151 u122 122),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z732 15),(R Z4682 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u44 Z1833 44),(R Z5546 u90 90),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2745 113),Z6616,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3639,Z7297,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,Z7412,(R u65 Z19 65)⟩,⟨(R u15 Z760 15),Z4730,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1896 u38 38),(R (R Z5585 u90 90) u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2815 63),(R Z6707 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z182,(R Z3998 u72 72),Z7689,Z182⟩,⟨Z1235,Z4917,Z1235,Z1235⟩,⟨(R u44 (R u42 Z2150 42) 44),(R Z5787 u120 120),(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6847 u122 122),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4338 u87 87),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1395,(R Z5102 u90 90),Z1395,Z1395⟩,⟨Z2377,Z6136,Z2377,Z2377⟩,⟨(R u127 Z3257 127),(R Z7049 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4514 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5463 u87 87) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),Z6453,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3496,(R Z7215 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,Z7567,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4753 u72 72) u87 87),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5648,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u49 Z2927 49),Z6736,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4062 u87 87),(R Z7729 u122 122),(R u65 Z238 65)⟩,⟨(R Z1286 u90 90),(R Z4969 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2240 u108 108),Z5871,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3162 127),Z6891,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4375 u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1430,Z5136,Z1430,Z1430⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6191 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3274 63),(R Z7081 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z690,(R Z4548 u96 96),Z690,Z690⟩,⟨(R u42 Z1726 42),(R Z5505 u87 87),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2653,(R Z6531 u122 122),Z2653,Z2653⟩,⟨Z3553,(R (R Z7237 u82 82) u122 122),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3864,Z7602,(R Z87 u82 82)⟩,⟨(R u84 Z952 84),(R (R Z4813 u72 72) u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2016,(R Z5711 u96 96),Z2016,Z2016⟩,⟨Z2983,(R (R Z6763 u82 82) u122 122),Z2983,Z2983⟩⟩,⟨⟨Z300,Z4104,Z7770,Z300⟩,⟨Z1303,(R Z5004 u96 96),Z1303,Z1303⟩,⟨(R u44 (R u42 Z2257 42) 44),Z6016,(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,⟨Z3200,Z6960,Z3200,Z3200⟩⟩,⟨⟨Z565,(R (R Z4410 u90 90) u120 120),Z565,Z565⟩,⟨Z1478,Z5188,Z1478,Z1478⟩,⟨(R u49 Z2524 49),(R (R Z6232 u82 82) u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,Z7120,Z3353,Z3353⟩⟩,⟨⟨Z716,Z4587,Z716,Z716⟩,⟨Z1813,(R Z5530 u90 90),Z1813,Z1813⟩,⟨Z2700,(R Z6567 u122 122),Z2700,Z2700⟩,⟨Z3602,(R (R Z7264 u82 82) u122 122),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3923,Z7646,(R u65 Z130 65)⟩,⟨(R u86 Z1058 86),(R (R Z4858 u72 72) u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2133 u106 106),Z5762,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3057 127),Z6821,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4158,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1356,Z5046,Z1356,Z1356⟩,⟨Z2343,Z6086,Z2343,Z2343⟩,⟨(R u63 Z3237 63),(R Z7008 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z612,(R Z4458 u120 120),Z612,Z612⟩,⟨Z1512,(R (R Z5440 u87 87) u120 120),Z1512,Z1512⟩,⟨(R u49 Z2542 49),Z6336,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3451,Z7167,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z741 15),Z4692,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1847,(R Z5550 u90 90),Z1847,Z1847⟩,⟨Z2764,(R Z6627 u122 122),Z2764,Z2764⟩,⟨Z3649,Z7322,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,Z7426,(R u65 Z23 65)⟩,⟨(R u15 Z764 15),(R (R Z4737 u72 72) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1905 102),(R Z5603 u96 96),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2860,(R Z6712 u122 122),Z2860,Z2860⟩⟩,⟨⟨Z194,(R Z4010 u72 72),Z7695,Z194⟩,⟨Z1242,(R Z4954 u87 87),Z1242,Z1242⟩,⟨(R u42 Z2154 42),Z5853,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3125 63),(R Z6855 u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z476,(R Z4354 u87 87),Z476,Z476⟩,⟨Z1401,(R Z5107 u90 90),Z1401,Z1401⟩,⟨Z2384,Z6156,Z2384,Z2384⟩,⟨(R u127 Z3261 127),Z7053,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4524 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1630 u24 24),(R Z5471 u87 87),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2610 49),Z6478,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,(R Z7223 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3817,Z7575,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4764 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1968 102),(R Z5659 u96 96),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2952 113),Z6744,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z249,Z4072,Z7738,Z249⟩,⟨Z1291,(R (R Z4976 u90 90) u120 120),Z1291,Z1291⟩,⟨(R u44 (R u42 Z2245 42) 44),Z5939,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨(R u127 Z3166 127),(R Z6900 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4381 u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1452,(R Z5144 u96 96),Z1452,Z1452⟩,⟨(R u104 Z2494 104),(R Z6198 u82 82),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7098,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z694,Z4560,Z694,Z694⟩,⟨(R u102 Z1757 102),(R Z5509 u90 90),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2670 u20 20),Z6539,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3572,(R Z7244 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,Z7627,(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4818 u72 72) u90 90),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2061 104),(R Z5716 u96 96),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 Z3019 63),Z6787,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z317 15),Z4114,(R Z7817 u122 122),(R u15 Z317 15)⟩,⟨Z1307,(R Z5010 u96 96),Z1307,Z1307⟩,⟨(R u44 Z2261 44),(R Z6027 u122 122),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3213,Z6971,Z3213,Z3213⟩⟩,⟨⟨Z579,(R Z4417 u90 90),Z579,Z579⟩,⟨Z1494,(R (R Z5418 u87 87) u90 90),Z1494,Z1494⟩,⟨(R u113 Z2528 113),Z6256,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3373,(R Z7127 u122 122),Z3373,Z3373⟩⟩,⟨⟨Z720,Z4634,Z720,Z720⟩,⟨Z1818,(R (R Z5536 u90 90) u96 96),Z1818,Z1818⟩,⟨(R u49 Z2718 49),Z6588,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3616,(R (R Z7282 u82 82) u122 122),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z148,Z3943,(R Z7651 u122 122),Z148⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4866 u72 72),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u44 (R u42 Z2138 42) 44),Z5775,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨Z3068,Z6829,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z426 1),Z4176,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1363,(R Z5054 u120 120),Z1363,Z1363⟩,⟨Z2348,Z6094,Z2348,Z2348⟩,⟨(R u63 Z3242 63),(R Z7033 u122 122),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4470 u96 96),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1526 u22 22),(R Z5446 u87 87),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2546 49),Z6407,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,(R Z7171 u122 122),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z745 79),Z4702,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1854,(R Z5564 u90 90),Z1854,Z1854⟩,⟨(R (R Z2778 u22 22) u38 38),Z6666,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3668,(R Z7342 u122 122),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3686,(R Z7352 u122 122),(R u1 Z8 1)⟩,⟨(R u79 Z750 79),Z4714,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1868 u108 108),(R Z5577 u90 90),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u102 Z2796 102),Z6694,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z164 u20 20),(R Z3973 u72 72),Z7682,(R Z164 u20 20)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4899 u72 72),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u42 Z2143 42),(R Z5780 u120 120),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3086,Z6837,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4314 u87 87) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,(R (R Z5091 u87 87) u96 96),Z1382,Z1382⟩,⟨(R u42 Z2355 42),Z6110,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3250 127),(R Z7040 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4494,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5454 u87 87) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2551 49),Z6438,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3465,(R Z7178 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3769,(R Z7443 u122 122),(R u65 Z28 65)⟩,⟨(R u79 Z785 79),(R Z4743 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5612,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6721,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4030 u72 72),Z7703,(R u1 Z213 1)⟩,⟨Z1261,(R Z4962 u87 87),Z1261,Z1261⟩,⟨(R u44 Z2197 44),Z5864,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3137 63),(R Z6882 u122 122),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4362 u87 87),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1413,(R Z5114 u90 90),Z1413,Z1413⟩,⟨(R Z2397 u106 106),(R Z6168 u122 122),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3267 63),Z7065,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z676,(R Z4538 u96 96),Z676,Z676⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5495 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),Z6495,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3524,(R Z7228 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,Z7585,(R u1 Z45 1)⟩,⟨(R Z889 u22 22),(R (R Z4803 u72 72) u87 87),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z2001 u40 40),(R Z5669 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2972,(R Z6752 u82 82),Z2972,Z2972⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4082,Z7757,(R (R Z272 u22 22) u38 38)⟩,⟨Z1296,Z4985,Z1296,Z1296⟩,⟨(R u44 Z2250 44),Z5970,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3186,(R Z6907 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z544 79),(R Z4398 u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1465,Z5153,Z1465,Z1465⟩,⟨(R u49 Z2511 49),(R Z6219 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3321,Z7108,Z3321,Z3321⟩⟩,⟨⟨Z704,(R Z4577 u120 120),Z704,Z704⟩,⟨Z1789,(R (R Z5518 u90 90) u120 120),Z1789,Z1789⟩,⟨(R u84 Z2682 84),Z6556,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3587,(R Z7251 u82 82),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,Z7633,(R u65 Z116 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z4824 u72 72) u90 90),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2099,(R Z5746 u96 96),Z2099,Z2099⟩,⟨(R u63 Z3036 63),Z6809,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z354,(R Z4134 u90 90),(R Z7850 u122 122),Z354⟩,⟨Z1314,Z5019,Z1314,Z1314⟩,⟨Z2304,Z6054,Z2304,Z2304⟩,⟨Z3227,Z6983,Z3227,Z3227⟩⟩,⟨⟨Z586,(R Z4426 u96 96),Z586,Z586⟩,⟨Z1500,(R (R Z5427 u87 87) u90 90),Z1500,Z1500⟩,⟨(R u113 Z2533 113),(R Z6291 u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3393,(R Z7136 u122 122),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z728 15),Z4676,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u44 Z1827 44),(R (R Z5541 u90 90) u96 96),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2738 113),Z6608,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3632,(R (R Z7291 u82 82) u122 122),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3738,(R Z7396 u122 122),(R u1 Z12 1)⟩,⟨(R u79 Z754 79),(R Z4722 u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1892 u38 38),(R Z5582 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2808 63),(R Z6700 u122 122),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z176,(R (R Z3990 u72 72) u87 87),(R Z7686 u122 122),Z176⟩,⟨(R Z1151 u24 24),Z4908,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u44 (R u42 Z2147 42) 44),Z5784,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨(R (R Z3118 u108 108) u122 122),Z6842,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4328 u87 87) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1392,(R (R Z5099 u87 87) u120 120),Z1392,Z1392⟩,⟨Z2364,Z6130,Z2364,Z2364⟩,⟨(R u127 Z3254 127),(R Z7044 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4506,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5460 u87 87) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z6447 u122 122),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3491,(R Z7190 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R Z7485 u122 122),(R u65 Z32 65)⟩,⟨Z811,(R (R Z4748 u72 72) u120 120),Z811,Z811⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5616,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u49 Z2920 49),(R Z6731 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4042 u72 72),Z7720,(R u65 Z232 65)⟩,⟨(R Z1282 u90 90),(R Z4966 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2236 u108 108),Z5868,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3152 127),Z6888,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4370 u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1419 u20 20),(R Z5127 u96 96),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6186 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),Z7072,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z685,(R Z4545 u96 96),Z685,Z685⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5500 u87 87) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,Z6522,Z2645,Z2645⟩,⟨Z3540,(R Z7234 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,Z7594,(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4810 u72 72) u87 87) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2010 104),Z5704,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2980,(R Z6760 u82 82),Z2980,Z2980⟩⟩,⟨⟨(R u86 Z290 86),Z4098,Z7766,(R u86 Z290 86)⟩,⟨Z1300,(R Z4991 u96 96),Z1300,Z1300⟩,⟨(R u44 (R u42 Z2254 42) 44),Z5994,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨Z3196,(R (R Z6916 u82 82) u122 122),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z555 79),(R Z4406 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1470,Z5183,Z1470,Z1470⟩,⟨(R u49 Z2516 49),(R Z6228 u82 82),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3328,Z7116,Z3328,Z3328⟩⟩,⟨⟨Z713,Z4584,Z713,Z713⟩,⟨Z1800,(R Z5522 u90 90),Z1800,Z1800⟩,⟨(R u84 Z2689 84),Z6563,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3594,(R (R Z7256 u82 82) u122 122),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R Z7642 u122 122),(R u65 Z127 65)⟩,⟨(R Z1046 u22 22),(R (R Z4849 u72 72) u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2128,(R (R Z5750 u96 96) u120 120),Z2128,Z2128⟩,⟨(R u127 Z3050 127),Z6818,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4148 u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1350,Z5043,Z1350,Z1350⟩,⟨Z2327,Z6066,Z2327,Z2327⟩,⟨(R u63 Z3233 63),Z6997,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z602,Z4446,Z602,Z602⟩,⟨Z1506,(R (R Z5432 u87 87) u96 96),Z1506,Z1506⟩,⟨(R u113 Z2538 113),Z6312,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,Z7159,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z734 15),(R Z4684 u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1834,(R Z5547 u90 90),Z1834,Z1834⟩,⟨Z2750,Z6618,Z2750,Z2750⟩,⟨Z3641,(R Z7306 u122 122),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R Z7422 u122 122),(R u65 Z20 65)⟩,⟨(R u15 Z761 15),Z4732,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1897,(R Z5586 u90 90),Z1897,Z1897⟩,⟨(R u63 Z2826 63),(R Z6708 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4002 u72 72),Z7691,(R u84 Z183 84)⟩,⟨Z1236,(R Z4918 u120 120),Z1236,Z1236⟩,⟨(R u44 (R u42 Z2151 42) 44),Z5788,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R Z3122 u108 108),Z6850,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z471,(R Z4346 u87 87),Z471,Z471⟩,⟨Z1397,(R Z5103 u90 90),Z1397,Z1397⟩,⟨Z2378,Z6138,Z2378,Z2378⟩,⟨(R u127 Z3258 127),(R Z7050 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4515 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1627 u24 24),(R Z5465 u87 87),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2598 49),Z6454,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3498,(R Z7216 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3811,Z7568,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4754 u72 72) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5650 u120 120),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u49 Z2929 49),Z6737,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4065 u90 90),Z7730,(R u65 Z239 65)⟩,⟨Z1287,(R Z4971 u90 90),Z1287,Z1287⟩,⟨Z2241,(R Z5872 u120 120),Z2241,Z2241⟩,⟨(R u127 Z3163 127),Z6895,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4378 u90 90) u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u84 Z1440 84),Z5137,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6194 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3291 127),Z7095,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z691,(R Z4550 u96 96),Z691,Z691⟩,⟨(R Z1735 u38 38),(R (R Z5506 u87 87) u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2658,Z6534,Z2658,Z2658⟩,⟨Z3555,(R Z7238 u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z88,Z3866,(R Z7604 u122 122),Z88⟩,⟨(R Z969 u87 87),(R (R Z4814 u72 72) u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2029,(R Z5713 u96 96),Z2029,Z2029⟩,⟨(R u42 Z2984 42),(R Z6778 u122 122),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u15 Z308 15),Z4108,(R Z7793 u122 122),(R u15 Z308 15)⟩,⟨Z1304,(R Z5006 u96 96),Z1304,Z1304⟩,⟨(R u44 (R u42 Z2258 42) 44),Z6018,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨Z3201,Z6961,Z3201,Z3201⟩⟩,⟨⟨Z567,(R (R Z4411 u90 90) u120 120),Z567,Z567⟩,⟨Z1479,Z5189,Z1479,Z1479⟩,⟨(R u113 Z2525 113),Z6242,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3357,Z7124,Z3357,Z3357⟩⟩,⟨⟨Z717,Z4588,Z717,Z717⟩,⟨Z1814,(R Z5531 u90 90),Z1814,Z1814⟩,⟨(R u49 Z2705 49),(R Z6568 u122 122),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3613,(R Z7268 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z139,(R Z3930 u96 96),Z7648,Z139⟩,⟨(R Z1075 u87 87),(R Z4862 u72 72),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2134 u106 106),(R Z5765 u120 120),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3061 127),Z6825,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4168,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1357,(R Z5051 u120 120),Z1357,Z1357⟩,⟨Z2344,Z6087,Z2344,Z2344⟩,⟨(R u63 Z3238 63),Z7023,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z613 u108 108),Z4462,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1513,(R Z5441 u87 87),Z1513,Z1513⟩,⟨(R u49 Z2543 49),Z6338,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3452,Z7168,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z742 79),Z4694,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1848,(R Z5560 u90 90),Z1848,Z1848⟩,⟨(R Z2775 u22 22),(R Z6628 u122 122),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3651,(R Z7331 u122 122),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,Z7430,(R u65 Z24 65)⟩,⟨(R u15 Z765 15),(R Z4738 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1906 102),(R Z5604 u96 96),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2870,Z6713,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z195 1),(R Z4012 u72 72),(R Z7696 u122 122),(R u1 Z195 1)⟩,⟨Z1245,(R (R Z4955 u87 87) u96 96),Z1245,Z1245⟩,⟨(R u42 Z2155 42),Z5855,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u63 Z3126 63),Z6870,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4355 u87 87),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1404,(R Z5109 u90 90),Z1404,Z1404⟩,⟨(R u102 Z2388 102),Z6158,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3263 127),Z7055,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4530 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1631 u24 24),(R Z5472 u87 87),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2621 113),Z6482,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3506,(R Z7224 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,Z7576,(R u1 Z41 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4767 u72 72),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u102 Z1969 102),(R (R Z5660 u96 96) u120 120),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2953 113),Z6745,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z258,(R Z4077 u96 96),Z7739,Z258⟩,⟨Z1292,(R Z4977 u90 90),Z1292,Z1292⟩,⟨(R u44 (R u42 Z2246 42) 44),Z5954,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨Z3175,(R Z6901 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z529 15),(R Z4382 u90 90),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1454,(R (R Z5145 u96 96) u120 120),Z1454,Z1454⟩,⟨(R u104 Z2495 104),(R Z6202 u82 82),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3317,Z7104,Z3317,Z3317⟩⟩,⟨⟨Z695,Z4568,Z695,Z695⟩,⟨(R Z1762 u106 106),(R (R Z5510 u90 90) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2671 u20 20),Z6540,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3575,(R Z7245 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R Z7629 u122 122),(R u1 Z100 1)⟩,⟨(R u84 Z1006 84),(R (R Z4820 u72 72) u90 90),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5730 u96 96),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u63 Z3024 63),(R Z6792 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4116,Z7837,(R u15 Z320 15)⟩,⟨Z1308,(R Z5011 u96 96),Z1308,Z1308⟩,⟨(R u44 Z2262 44),Z6030,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3219,Z6972,Z3219,Z3219⟩⟩,⟨⟨(R u44 Z580 44),(R Z4418 u90 90),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1495,(R (R Z5419 u87 87) u90 90),Z1495,Z1495⟩,⟨(R u113 Z2529 113),Z6270,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3375,Z7131,Z3375,Z3375⟩⟩,⟨⟨Z721,Z4636,Z721,Z721⟩,⟨(R u44 Z1820 44),(R (R Z5537 u90 90) u96 96),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2719 49),Z6590,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3617,(R Z7287 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z152,Z3955,(R Z7659 u122 122),Z152⟩,⟨(R u86 Z1111 86),(R Z4867 u72 72),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u44 (R u42 Z2139 42) 44),(R Z5776 u120 120),(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨Z3071,Z6830,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z434 65),(R Z4178 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1364,(R Z5055 u120 120),Z1364,Z1364⟩,⟨(R u42 Z2349 42),(R Z6098 u122 122),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3244 63),(R Z7035 u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4472 u96 96),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u86 Z1534 86),(R Z5450 u87 87),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2547 49),Z6410,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,(R Z7172 u122 122),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z746 79),Z4704,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1856 104),(R Z5565 u90 90),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6668,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3670,Z7343,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3688,Z7360,(R u1 Z9 1)⟩,⟨(R u79 Z751 79),Z4716,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,(R Z5579 u90 90),Z1871,Z1871⟩,⟨(R u86 Z2797 86),Z6695,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R Z165 u20 20),(R Z3974 u72 72),Z7683,(R Z165 u20 20)⟩,⟨Z1141,(R Z4903 u72 72),Z1141,Z1141⟩,⟨(R u42 Z2144 42),Z5781,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u44 Z3087 44),(R Z6838 u122 122),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4318 u87 87),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1388,(R Z5092 u87 87),Z1388,Z1388⟩,⟨Z2358,Z6112,Z2358,Z2358⟩,⟨(R u127 Z3251 127),(R Z7041 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4498,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1553,(R (R Z5456 u87 87) u96 96),Z1553,Z1553⟩,⟨(R u113 Z2568 113),Z6442,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3467,(R Z7179 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3773,Z7450,(R u65 Z29 65)⟩,⟨(R u79 Z788 79),(R Z4745 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5613,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6727,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4034 u72 72),Z7709,(R u65 Z221 65)⟩,⟨Z1273,(R (R Z4963 u87 87) u120 120),Z1273,Z1273⟩,⟨(R u44 Z2198 44),Z5865,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 Z3139 63),(R Z6883 u122 122),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4363 u87 87),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1415 u20 20),(R Z5116 u96 96),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6170 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3268 63),Z7066,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z679,(R Z4540 u96 96),Z679,Z679⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5496 u87 87) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),Z6502,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3525,(R Z7229 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3831,Z7586,(R u65 Z62 65)⟩,⟨Z917,(R (R Z4805 u72 72) u87 87),Z917,Z917⟩,⟨(R Z2002 u40 40),Z5670,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u42 Z2975 42),(R Z6753 u82 82),(R u42 Z2975 42),(R u42 Z2975 42)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4084,(R Z7758 u122 122),(R (R Z273 u22 22) u38 38)⟩,⟨Z1297,Z4987,Z1297,Z1297⟩,⟨(R u44 Z2251 44),Z5978,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3188,(R Z6908 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z545 79),(R Z4400 u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1467,(R Z5154 u120 120),Z1467,Z1467⟩,⟨(R u49 Z2512 49),(R Z6220 u82 82),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3325,Z7110,Z3325,Z3325⟩⟩,⟨⟨Z707,(R Z4578 u120 120),Z707,Z707⟩,⟨Z1791,(R Z5519 u90 90),Z1791,Z1791⟩,⟨(R u84 Z2683 84),Z6558,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3589,(R Z7253 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,Z7639,(R u65 Z117 65)⟩,⟨Z1023,(R (R Z4825 u72 72) u90 90),Z1023,Z1023⟩,⟨Z2102,(R (R Z5747 u96 96) u120 120),Z2102,Z2102⟩,⟨(R u63 Z3037 63),Z6814,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z364,Z4138,(R Z7851 u122 122),Z364⟩,⟨Z1341,Z5020,Z1341,Z1341⟩,⟨Z2318,Z6058,Z2318,Z2318⟩,⟨(R Z3228 u122 122),Z6989,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z593,(R Z4428 u96 96),Z593,Z593⟩,⟨Z1501,(R (R (R Z5428 u87 87) u90 90) u120 120),Z1501,Z1501⟩,⟨(R u113 Z2534 113),Z6302,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,Z7142,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z730 15),Z4678,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1828,(R Z5543 u90 90),Z1828,Z1828⟩,⟨(R u113 Z2739 113),Z6614,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3633,(R (R Z7292 u82 82) u122 122),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,(R Z7397 u122 122),(R u1 Z16 1)⟩,⟨(R u79 Z757 79),(R Z4724 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1893 u38 38),(R Z5583 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2811 63),Z6702,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z3994 u72 72) u90 90),(R Z7687 u122 122),(R u84 Z177 84)⟩,⟨(R Z1153 u24 24),(R Z4910 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 (R u42 Z2148 42) 44),Z5785,(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨(R Z3119 u122 122),Z6845,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z459,(R Z4329 u87 87),Z459,Z459⟩,⟨Z1393,(R Z5100 u87 87),Z1393,Z1393⟩,⟨(R u42 Z2367 42),Z6132,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3255 127),(R Z7045 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4510,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,Z6450,Z2594,Z2594⟩,⟨Z3493,(R Z7191 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R Z7487 u122 122),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4749 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5641,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u49 Z2921 49),Z6733,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4046 u72 72),(R Z7722 u122 122),(R u65 Z233 65)⟩,⟨(R Z1283 u90 90),(R Z4967 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2237 u108 108),(R Z5869 u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3153 127),Z6889,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4371 u90 90),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u84 Z1428 84),Z5128,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6189 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3272 63),Z7078,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z688,(R Z4546 u96 96),Z688,Z688⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5503 u87 87) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z6526,Z2647,Z2647⟩,⟨Z3542,(R Z7235 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R Z7596 u122 122),(R u65 Z68 65)⟩,⟨(R Z941 u20 20),(R (R Z4811 u72 72) u87 87),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2013 104),Z5707,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u42 Z2981 42),(R Z6761 u82 82),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4100,(R Z7767 u122 122),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1301,Z5001,Z1301,Z1301⟩,⟨(R u44 (R u42 Z2255 42) 44),Z5998,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨Z3197,(R Z6931 u122 122),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z556 79),(R Z4407 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1471,(R Z5184 u120 120),Z1471,Z1471⟩,⟨(R u49 Z2518 49),(R (R Z6230 u82 82) u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3351,(R Z7117 u122 122),Z3351,Z3351⟩⟩,⟨⟨Z714,Z4585,Z714,Z714⟩,⟨Z1809,(R Z5528 u90 90),Z1809,Z1809⟩,⟨(R u84 Z2693 84),Z6564,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3595,(R Z7261 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3895 u72 72),Z7643,(R u65 Z128 65)⟩,⟨(R Z1048 u22 22),(R (R Z4855 u72 72) u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2130 u106 106),(R (R Z5751 u96 96) u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3051 127),Z6819,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z406,Z4150,Z406,Z406⟩,⟨Z1351,(R Z5044 u120 120),Z1351,Z1351⟩,⟨Z2339,Z6070,Z2339,Z2339⟩,⟨(R u63 Z3234 63),Z6998,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z603,Z4450,Z603,Z603⟩,⟨Z1507,(R Z5437 u87 87),Z1507,Z1507⟩,⟨(R u113 Z2540 113),Z6328,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3418,Z7160,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z735 15),Z4686,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u44 Z1838 44),(R (R Z5548 u90 90) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2753,Z6622,Z2753,Z2753⟩,⟨Z3642,Z7320,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,Z7423,(R u65 Z21 65)⟩,⟨(R u15 Z762 15),(R Z4733 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1899 102),Z5596,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2846 127),(R Z6710 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4006 u72 72) u96 96),Z7693,(R u84 Z187 84)⟩,⟨Z1238,Z4919,Z1238,Z1238⟩,⟨(R u44 (R u42 Z2152 42) 44),Z5830,(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨(R (R Z3123 u108 108) u122 122),Z6853,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4350 u87 87),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1398,(R (R Z5104 u90 90) u96 96),Z1398,Z1398⟩,⟨(R u102 Z2382 102),Z6146,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3259 127),(R Z7051 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4516 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1628 u24 24),(R Z5467 u87 87),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2608 49),Z6462,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3500,(R Z7217 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,Z7569,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4757 u72 72) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5652,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2930 49),Z6738,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z244,(R Z4067 u90 90),(R Z7731 u122 122),Z244⟩,⟨Z1289,(R Z4973 u90 90),Z1289,Z1289⟩,⟨(R u44 (R u42 Z2243 42) 44),Z5883,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u127 Z3164 127),Z6897,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4379 u90 90) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5138 u96 96),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2454,(R Z6195 u82 82),Z2454,Z2454⟩,⟨(R u127 Z3293 127),Z7096,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z692,(R Z4552 u96 96),Z692,Z692⟩,⟨(R u102 Z1750 102),(R (R Z5507 u87 87) u120 120),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2664,Z6536,Z2664,Z2664⟩,⟨Z3563,(R Z7239 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R Z7611 u122 122),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R (R Z4815 u72 72) u90 90) u96 96),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R (R Z5714 u96 96) u120 120),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2987,Z6782,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z309 15),(R Z4110 u120 120),(R Z7795 u122 122),(R u15 Z309 15)⟩,⟨Z1305,(R Z5008 u96 96),Z1305,Z1305⟩,⟨(R u44 Z2259 44),Z6022,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3202,Z6967,Z3202,Z3202⟩⟩,⟨⟨Z573,(R Z4413 u90 90),Z573,Z573⟩,⟨Z1480,(R Z5191 u120 120),Z1480,Z1480⟩,⟨(R u113 Z2526 113),Z6246,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3359,Z7125,Z3359,Z3359⟩⟩,⟨⟨Z718,Z4628,Z718,Z718⟩,⟨Z1815,(R (R Z5532 u90 90) u96 96),Z1815,Z1815⟩,⟨(R u49 Z2706 49),Z6570,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3614,(R (R Z7271 u82 82) u122 122),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,(R Z3931 u96 96),Z7649,Z141⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4864 u72 72),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2135,Z5766,Z2135,Z2135⟩,⟨(R u127 Z3062 127),Z6827,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4170,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1361,Z5052,Z1361,Z1361⟩,⟨Z2345,Z6088,Z2345,Z2345⟩,⟨(R u63 Z3239 63),(R Z7026 u122 122),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z614 u108 108),Z4464,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1516,(R (R Z5443 u87 87) u96 96),Z1516,Z1516⟩,⟨(R u49 Z2544 49),(R Z6346 u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3455,(R Z7169 u122 122),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z743 79),Z4696,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1850 104),(R Z5561 u90 90),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6660,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3661,Z7332,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,Z7431,(R u65 Z25 65)⟩,⟨(R u15 Z766 15),(R Z4739 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,(R (R Z5605 u96 96) u120 120),Z1923,Z1923⟩,⟨(R Z2881 u24 24),(R Z6714 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4018 u72 72),Z7697,(R u1 Z200 1)⟩,⟨Z1247,(R Z4956 u87 87),Z1247,Z1247⟩,⟨(R u42 Z2156 42),Z5856,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u63 Z3127 63),(R Z6873 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z480,(R Z4356 u87 87),Z480,Z480⟩,⟨Z1406,(R Z5111 u90 90),Z1406,Z1406⟩,⟨(R u102 Z2389 102),Z6160,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3264,Z7057,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z660 79),(R Z4532 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1659,(R Z5484 u87 87),Z1659,Z1659⟩,⟨(R u113 Z2622 113),Z6486,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3517,(R Z7225 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R Z7577 u122 122),(R u1 Z42 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R (R Z4799 u72 72) u87 87) u90 90),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u102 Z1975 102),(R Z5661 u96 96),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2955 113),Z6746,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4078 u96 96),(R Z7740 u122 122),(R Z268 u22 22)⟩,⟨Z1293,(R Z4978 u90 90),Z1293,Z1293⟩,⟨(R u44 Z2247 44),Z5958,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3177,(R Z6904 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z531 15),(R Z4383 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1455,(R Z5146 u96 96),Z1455,Z1455⟩,⟨(R Z2503 u108 108),(R Z6210 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3318,Z7105,Z3318,Z3318⟩⟩,⟨⟨Z696,Z4570,Z696,Z696⟩,⟨Z1765,(R Z5511 u90 90),Z1765,Z1765⟩,⟨(R Z2672 u20 20),Z6546,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3578,(R Z7246 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,Z7630,(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z4821 u72 72) u90 90),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R Z5739 u96 96),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u63 Z3025 63),Z6806,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4118,(R Z7839 u122 122),(R u79 Z341 79)⟩,⟨Z1309,Z5015,Z1309,Z1309⟩,⟨Z2295,(R Z6034 u82 82),Z2295,Z2295⟩,⟨(R Z3224 u122 122),Z6978,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4419 u90 90),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1496,(R (R (R Z5420 u87 87) u90 90) u96 96),Z1496,Z1496⟩,⟨(R u113 Z2530 113),Z6280,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3378,Z7133,Z3378,Z3378⟩⟩,⟨⟨Z722,(R Z4638 u120 120),Z722,Z722⟩,⟨Z1821,(R (R Z5538 u90 90) u96 96),Z1821,Z1821⟩,⟨(R u113 Z2727 113),Z6594,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3618,(R Z7288 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z154,Z3959,Z7663,Z154⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4880 u72 72) u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u44 (R u42 Z2140 42) 44),Z5777,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u44 Z3079 44),Z6831,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u65 Z437 65),Z4182,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,Z5056,Z1366,Z1366⟩,⟨Z2351,(R Z6099 u122 122),Z2351,Z2351⟩,⟨(R u63 Z3247 63),(R Z7036 u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z618,Z4474,Z618,Z618⟩,⟨(R u86 Z1535 86),(R (R Z5451 u87 87) u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2548 49),Z6412,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3462,(R Z7175 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z747 79),Z4706,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1857 104),(R Z5573 u90 90),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u102 Z2787 102),(R Z6670 u122 122),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3680,Z7344,Z3680,Z3680⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30626 ok30626)
