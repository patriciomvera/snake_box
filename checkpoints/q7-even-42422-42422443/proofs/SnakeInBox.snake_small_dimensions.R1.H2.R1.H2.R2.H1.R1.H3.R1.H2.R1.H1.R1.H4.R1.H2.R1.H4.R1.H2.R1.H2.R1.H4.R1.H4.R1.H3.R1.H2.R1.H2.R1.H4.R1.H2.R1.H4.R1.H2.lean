import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1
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
private def s41017 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 1044950569250971730) (lf 57349)) (node (lf 85837127663781805736230924) (lf 963877534855512118) (lf 945859281344397372) (lf 85837127663781805736230924)) (node (lf 12953559227) (lf 1116976278525575192) (lf 12953559227) (lf 12953559227)) (node (lf 17248821469) (lf 1117015860944175200) (lf 17248821469) (lf 17248821469))) (node (node (lf 9731907719) (lf 3162451) (lf 828739302619283468) (lf 9731907719)) (node (lf 1351843) (lf 1008923975214694486) (lf 1351843) (lf 1351843)) (node (lf 1908933) (lf 1116978477817331740) (lf 1908933) (lf 1908933)) (node (lf 7449731119) (lf 882782499154460684) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 3506559) (lf 990873288056635412) (lf 13892968591)) (node (lf 103365502861452) (lf 7084333429808762830864) (lf 103365502861452) (lf 103365502861452)) (node (lf 133605361361107) (lf 7822284274044454305838) (lf 133605361361107) (lf 133605361361107)) (node (lf 13872528070710259515448) (lf 1004418176631062564) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838659603) (lf 783715955829489692) (lf 1098969576328790054) (lf 5838659603)) (node (lf 30239992635415) (lf 8264843990133075312664) (lf 30239992635415) (lf 30239992635415)) (node (lf 2040021) (lf 9150512907644345892928) (lf 2040021) (lf 2040021)) (node (lf 8658067521) (lf 1099000916973879352) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1204363) (lf 3309875) (lf 6051198663690790535176) (lf 1204363)) (node (lf 270351) (lf 981886984287633466) (lf 8117477227315245695044) (lf 270351)) (node (lf 1564847) (lf 7084333436405832597532) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 860268901815189512) (lf 1892547) (lf 1892547))) (node (node (lf 2885804043) (lf 3490139) (lf 990868890010124300) (lf 2885804043)) (node (lf 100617059377319) (lf 123156242071648) (lf 100617059377319) (lf 100617059377319)) (node (lf 981897982089117834) (lf 1116992774421282870) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8255332435) (lf 1044957718492545036) (lf 8255332435) (lf 8255332435))) (node (node (lf 87970662170760) (lf 783715955024183312) (lf 9002776810074652622884) (lf 87970662170760)) (node (lf 4362461201) (lf 8043618164838932889616) (lf 4362461201) (lf 4362461201)) (node (lf 64327135158341) (lf 9150422830154240180278) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615723) (lf 882810541465698342) (lf 8389615723) (lf 8389615723))) (node (node (lf 31337759285257) (lf 1008913529384468508) (lf 7748515309948968140842) (lf 31337759285257)) (node (lf 66524279136281) (lf 7084333434206809341976) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139091) (lf 1008911877969543232) (lf 138003542139091) (lf 138003542139091)) (node (lf 3285391) (lf 1004411581708681284) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 8117396129536604045320) (lf 10000343173)) (node (lf 1826971) (lf 1008911880586788928) (lf 1098987168514834502) (lf 1826971)) (node (lf 1630403) (lf 837755300919853084) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 891787499385962504) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887580933094851559428) (lf 3211625) (lf 765693305882492948) (lf 9887580933094851559428)) (node (lf 92919941079177) (lf 8043465042451602014224) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523106831) (lf 105564391571520) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727329415253) (lf 891817739512496148) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14161240211) (lf 981891930814890000) (lf 8560136017098110894116) (lf 14161240211)) (node (lf 133602945163411) (lf 8265069165716397735952) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704470319301) (lf 954863184882860086) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852675792889672658288700) (lf 891817740988891178) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269787) (lf 119859855032410) (lf 9003001997752602951730) (lf 1269787)) (node (lf 12416524441) (lf 837753101091291160) (lf 12416524441) (lf 12416524441)) (node (lf 68725718605853) (lf 9150566958536455831630) (lf 68725718605853) (lf 68725718605853)) (node (lf 3244301) (lf 1099000917779185732) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79187223900077411688054791) (lf 3342663) (lf 6051198665889813790732) (lf 79187223900077411688054791)) (node (lf 6509830161) (lf 1008919579315667022) (lf 8560280157574954451026) (lf 6509830161)) (node (lf 12027736546106338197510) (lf 954848890426392604) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361844068098150) (lf 860268902083624972) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1286285) (lf 3449251) (lf 7748479269057321205780) (lf 1286285)) (node (lf 10994520702000933650442) (lf 9150287701274697891856) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 62127843434513) (lf 117659019477078) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130803) (lf 860288694903832612) (lf 16712130803) (lf 16712130803))) (node (node (lf 117108525670547) (lf 878304192119652376) (lf 9003001990056021557284) (lf 117108525670547)) (node (lf 12416491669) (lf 9150566924451595370512) (lf 12416491669) (lf 12416491669)) (node (lf 65426780905495) (lf 8265069188806141919290) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105535) (lf 1004418177570586674) (lf 2105535) (lf 2105535))) (node (node (lf 15944730714125) (lf 981891932828155950) (lf 945857082321141816) (lf 15944730714125)) (node (lf 103916399648939) (lf 927825094444171288) (lf 103916399648939) (lf 103916399648939)) (node (lf 794719) (lf 1008922873085821012) (lf 794719) (lf 794719)) (node (lf 3391773) (lf 1004423676739420234) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548869) (lf 3326247) (lf 1099000918718709842) (lf 548869)) (node (lf 103914386137229) (lf 107214598438966) (lf 8117513251714218213436) (lf 103914386137229)) (node (lf 12685107357) (lf 819747501627588636) (lf 12685107357) (lf 12685107357)) (node (lf 843877) (lf 122605479125012) (lf 843877) (lf 843877))) (node (node (lf 9731907717) (lf 3342675) (lf 846753701128798220) (lf 9731907717)) (node (lf 1351717) (lf 1117010368419266646) (lf 1351717) (lf 1351717)) (node (lf 127556637982856) (lf 954858789789138990) (lf 127556637982856) (lf 127556637982856)) (node (lf 131407076245678) (lf 1004411577950584844) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1140973577) (lf 107214866432035) (lf 8560235087493820203028) (lf 1140973577)) (node (lf 3154436111) (lf 783705507516235792) (lf 3154436111) (lf 3154436111)) (node (lf 120410953375891) (lf 9150449847353957941294) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130805) (lf 1044957720103157796) (lf 16712130805) (lf 16712130805))) (node (node (lf 12282175639) (lf 837759151358033948) (lf 7748434245155675324458) (lf 12282175639)) (node (lf 101717107957927) (lf 783718704340123672) (lf 101717107957927) (lf 101717107957927)) (node (lf 2039961) (lf 8265096213702441074752) (lf 2039961) (lf 2039961)) (node (lf 8657969249) (lf 909832140706365500) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 8117233999950018412552) (lf 7158066364012550996100)) (node (lf 778267) (lf 107214866874426) (lf 1044942872669454404) (lf 778267)) (node (lf 96718788228421268288241696) (lf 7084369465202851627036) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1597603) (lf 1004393985495842824) (lf 1597603) (lf 1597603))) (node (node (lf 5033517067) (lf 3375457) (lf 9003001976861882023948) (lf 5033517067)) (node (lf 127005875314855) (lf 13087244400) (lf 127005875314855) (lf 127005875314855)) (node (lf 1810635) (lf 954865386858905658) (lf 1810635) (lf 1810635)) (node (lf 16846332147) (lf 860277698713649172) (lf 16846332147) (lf 16846332147))) (node (node (lf 1812111379) (lf 837759150552727568) (lf 7305739405685070168100) (lf 1812111379)) (node (lf 167130062766096) (lf 837748703850086416) (lf 167130062766096) (lf 167130062766096)) (node (lf 51132995510293) (lf 7896071254737473241142) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255135803) (lf 1004413778718703654) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428896601853558792) (lf 1116999920441557020) (lf 1098971775352045610) (lf 10330428896601853558792)) (node (lf 1405189058732695576) (lf 6863008534118911098904) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 120410684874907) (lf 7896161339924160348238) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 107764957970500) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 9002857859474782650376) (lf 11074183301)) (node (lf 1564815) (lf 1116998271643877440) (lf 945866977925791818) (lf 1564815)) (node (lf 1459221260487139394) (lf 8043645193033766928412) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15638257863) (lf 1004413776705437704) (lf 15638257863) (lf 15638257863))) (node (node (lf 1206980094170578948) (lf 3285391) (lf 9002812830075578630164) (lf 1206980094170578948)) (node (lf 128104447402121) (lf 684626316519211024) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929465358) (lf 1008919577503727694) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727329300565) (lf 105013293219860) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 15944596496403) (lf 107212048302096) (lf 8117450188125295378468) (lf 15944596496403)) (node (lf 12416606373) (lf 7896161305839299887120) (lf 12416606373) (lf 12416606373)) (node (lf 16443482325) (lf 981884781841825846) (lf 16443482325) (lf 16443482325)) (node (lf 1056891) (lf 1004423674591936554) (lf 1056891) (lf 1056891))) (node (node (lf 6107389979) (lf 13087604848) (lf 846777890384609336) (lf 6107389979)) (node (lf 136902151184553) (lf 7822284261949826400280) (lf 136902151184553) (lf 136902151184553)) (node (lf 68725718556701) (lf 1117005965339525198) (lf 68725718556701) (lf 68725718556701)) (node (lf 3457297) (lf 122608834707526) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355786375) (lf 3293515) (lf 7748299120674179547148) (lf 13355786375)) (node (lf 12953329821) (lf 113260637421646) (lf 12953329821) (lf 12953329821)) (node (lf 13893165191) (lf 8265105201110486532124) (lf 13893165191) (lf 13893165191)) (node (lf 16712016041) (lf 860278797688422412) (lf 16712016041) (lf 16712016041))) (node (node (lf 5301739535) (lf 3219847) (lf 7453367392674450538516) (lf 5301739535)) (node (lf 11745452171) (lf 837761899331797008) (lf 11745452171) (lf 11745452171)) (node (lf 1513271052884099088) (lf 1117015864165466208) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577880247) (lf 882810541331480612) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295441557) (lf 954870333587488792) (lf 8117369124431514189862) (lf 14295441557)) (node (lf 16443220133) (lf 1008885489690476560) (lf 16443220133) (lf 16443220133)) (node (lf 12618104422856248573974) (lf 8265105217603160948794) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056383) (lf 1004406083345154104) (lf 2056383) (lf 2056383))) (node (node (lf 18143888187405) (lf 107214061568046) (lf 9003002001051137835064) (lf 18143888187405)) (node (lf 138001260044443) (lf 9150539907251877609496) (lf 138001260044443) (lf 138001260044443)) (node (lf 1843423) (lf 8265123247394833252438) (lf 1843423) (lf 1843423)) (node (lf 3359007) (lf 1098989367538212938) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 1099000919389798492) (lf 1106053)) (node (lf 6936696433977169445004) (lf 107214598537270) (lf 9003002003250161090620) (lf 6936696433977169445004)) (node (lf 1548445) (lf 954855490448949276) (lf 1548445) (lf 1548445)) (node (lf 876647) (lf 122608834625599) (lf 876647) (lf 876647))) (node (node (lf 10268844169) (lf 3359063) (lf 7305793435686459179020) (lf 10268844169)) (node (lf 1315106069256880132) (lf 119859854573658) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 58829174300683) (lf 1116988376374771758) (lf 58829174300683) (lf 58829174300683)) (node (lf 8657969257) (lf 105012756348940) (lf 8657969257) (lf 8657969257))) (node (node (lf 44531361882121) (lf 123158389325859) (lf 9003056024455457079316) (lf 44531361882121)) (node (lf 96218744414351) (lf 7084369458605781860368) (lf 96218744414351) (lf 96218744414351)) (node (lf 8043744303020015894674) (lf 8265105211006091182126) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641238713) (lf 860280998456541222) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282159239) (lf 927831143905607708) (lf 7231952432688632627242) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 954855490180513816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398278171) (lf 8043744292016778559552) (lf 51133398278171) (lf 51133398278171)) (node (lf 17249018049) (lf 945860937725395004) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630585349) (lf 3277113) (lf 8117306057544056471560) (lf 4630585349)) (node (lf 1319067) (lf 107214866972730) (lf 9002956971651933814852) (lf 1319067)) (node (lf 1153027620231151776) (lf 819740901605031964) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047258149) (lf 860288693024784392) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3490145) (lf 738671708118220820) (lf 13624254603)) (node (lf 127005338427527) (lf 756688309945827344) (lf 127005338427527) (lf 127005338427527)) (node (lf 14832672909) (lf 102265856688186) (lf 14832672909) (lf 14832672909)) (node (lf 16577880243) (lf 1004396185324437524) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570453523) (lf 927820693310300176) (lf 8560118002699601379364) (lf 5570453523)) (node (lf 11289920815357025861650) (lf 8043645186436697161744) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12544308438262509764628) (lf 9150449851752004452406) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 138004951417018) (lf 1004423674323501094) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 12416393367) (lf 107214062026798) (lf 846774591849726002) (lf 12416393367)) (node (lf 16711622839) (lf 8043600154838469885976) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029609626) (lf 9150539936938691559502) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178761) (lf 990899682979577924) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 9002893888271801679880) (lf 1006706695)) (node (lf 2214830105) (lf 954876376337989667) (lf 9002956974950468698186) (lf 2214830105)) (node (lf 11953940565910645915652) (lf 864776898684125212) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 1004418174752014344) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537246859) (lf 3178869) (lf 828743700665794580) (lf 10537246859)) (node (lf 828755251310133384) (lf 6862891436130552741904) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131405532684431) (lf 981901278274338900) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712114419) (lf 1044957719029415956) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182728842672787832836) (lf 734172511369134104) (lf 909817290051633188) (lf 10182728842672787832836)) (node (lf 12685041813) (lf 9150539902853831098384) (lf 12685041813) (lf 12685041813)) (node (lf 16443416725) (lf 1116992771199991862) (lf 16443416725) (lf 16443416725)) (node (lf 1007711) (lf 860288695843356722) (lf 1007711) (lf 1007711))) (node (node (lf 14698127515) (lf 878301994572759086) (lf 7305793459875714990136) (lf 14698127515)) (node (lf 33539064487979) (lf 864774698855563288) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832853205) (lf 963886876006727764) (lf 14832853205) (lf 14832853205)) (node (lf 3293461) (lf 1044957722384859206) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355901063) (lf 3457359) (lf 6936714439023520940044) (lf 13355901063)) (node (lf 12953329809) (lf 981901280086278228) (lf 12953329809) (lf 12953329809)) (node (lf 127008023109831) (lf 981870488190664732) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255266891) (lf 860285394758287372) (lf 8255266891) (lf 8255266891))) (node (node (lf 9731956875) (lf 3441021) (lf 8560172037099036901396) (lf 9731956875)) (node (lf 1400997) (lf 963862688898400272) (lf 1400997) (lf 1400997)) (node (lf 50033618231379) (lf 136350717149304) (lf 50033618231379) (lf 50033618231379)) (node (lf 2039929) (lf 1004411579561197604) (lf 2039929) (lf 2039929))) (node (node (lf 14295408773) (lf 1008913529116033048) (lf 7305757421183091310630) (lf 14295408773)) (node (lf 1098981675520901284) (lf 756690509505986584) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 9076798001593970114710) (lf 1008908579434659898) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1958111) (lf 1004413779926663224) (lf 1958111) (lf 1958111))) (node (node (lf 51129237020685) (lf 107214061666350) (lf 8117450201319434911804) (lf 51129237020685)) (node (lf 9224227824150619963546) (lf 963853890657894424) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 1008923971792142422) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 120959097602128) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3162419) (lf 6789032397843495747592) (lf 1597573)) (node (lf 8117414155484147122316) (lf 927848738104918074) (lf 8117459212916736180292) (lf 8117414155484147122316)) (node (lf 516143) (lf 92369446633500) (lf 516143) (lf 516143)) (node (lf 942187) (lf 127558314950719) (lf 942187) (lf 942187))) (node (node (lf 1138699) (lf 3539287) (lf 8117450174931155845132) (lf 1138699)) (node (lf 10846928735012479320070) (lf 123156241973344) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175328519691862294538) (lf 954863187835650102) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1990771) (lf 990868890211549196) (lf 1990771) (lf 1990771))) (node (node (lf 720655664502898824) (lf 734172510832263184) (lf 6936741473815424745508) (lf 720655664502898824)) (node (lf 1071961176664260774) (lf 9150404794865009737744) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1744981) (lf 95665834033198) (lf 1744981) (lf 1744981)) (node (lf 16712016057) (lf 860288695038050342) (lf 16712016057) (lf 16712016057))) (node (node (lf 1253401) (lf 963877533110681628) (lf 7305757423382114566186) (lf 1253401)) (node (lf 9076653868811560468630) (lf 92369178198040) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626072694811) (lf 8265123235300205346880) (lf 67626072694811) (lf 67626072694811)) (node (lf 3187075) (lf 1044957721713770556) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 6936804508817045258248) (lf 2483200005)) (node (lf 1826977) (lf 963875884313002048) (lf 7748542346939895201862) (lf 1826977)) (node (lf 581699) (lf 7896044218846057807900) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 882810539452432392) (lf 1892455) (lf 1892455))) (node (node (lf 13624369291) (lf 3195235) (lf 7231871355800711905300) (lf 13624369291)) (node (lf 8486285992611741450374) (lf 7084234350616960499728) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 981890283158061120) (lf 1695823) (lf 1695823)) (node (lf 9224480056519836713138) (lf 1004406080929234964) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 954870333050617872) (lf 7453331372673524531236) (lf 14161191059)) (node (lf 12550824083) (lf 864770301614358544) (lf 12550824083) (lf 12550824083)) (node (lf 14295916693) (lf 8043708257722201391158) (lf 14295916693) (lf 14295916693)) (node (lf 70926889558109) (lf 860290894329774122) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12416393365) (lf 107215269986368) (lf 9002893911361545863218) (lf 12416393365)) (node (lf 136901614297257) (lf 7084387477402337886232) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057755) (lf 963883577471844430) (lf 68725987057755) (lf 68725987057755)) (node (lf 3293449) (lf 1044942872669577284) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3162439) (lf 1098953083654373384) (lf 2617368583)) (node (lf 2214797329) (lf 963883583041880142) (lf 1098993765584617552) (lf 2214797329)) (node (lf 56630687948871) (lf 927827292662120476) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 1044909887320743944) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187981) (lf 3342709) (lf 7231970434992514236436) (lf 1187981)) (node (lf 1044936279962468488) (lf 7895909104260166680592) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1071978770998018190) (lf 116559507849300) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2023543) (lf 860280998322323492) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046450943836164) (lf 878297595049787416) (lf 1098968476817162276) (lf 10182981046450943836164)) (node (lf 16443138197) (lf 9150548910053085855760) (lf 16443138197) (lf 16443138197)) (node (lf 9003002017000365523092) (lf 8265006138411358617658) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105595) (lf 1004410480989077554) (lf 2105595) (lf 2105595))) (node (node (lf 14698111115) (lf 878307492130979886) (lf 8117450199120411656248) (lf 14698111115)) (node (lf 67623924949035) (lf 7896134288639582126104) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101304989) (lf 9150566961834990714964) (lf 15101304989) (lf 15101304989)) (node (lf 3424537) (lf 122609103142986) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9739988966106397196292) (lf 3244369) (lf 7231871351402665394188) (lf 9739988966106397196292)) (node (lf 303139) (lf 116559172206676) (lf 303139) (lf 303139)) (node (lf 13356277897) (lf 9150593952646429409308) (lf 13356277897) (lf 13356277897)) (node (lf 7584210991) (lf 860290892316508172) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222795) (lf 3359103) (lf 909808493958610964) (lf 11745222795)) (node (lf 12684927117) (lf 1116985076229275664) (lf 12684927117) (lf 12684927117)) (node (lf 102157552558725185994768402) (lf 819750798014988334) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926621122665) (lf 90165322702884) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1677910023) (lf 1116999920173121560) (lf 7748515307749944885286) (lf 1677910023)) (node (lf 1098981675520786580) (lf 7084252369413516525592) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 2040023) (lf 7822347334334842257472) (lf 2040023) (lf 2040023)) (node (lf 2105473) (lf 1004418177973239864) (lf 2105473) (lf 2105473))) (node (node (lf 85837127537679366701088780) (lf 878307492667850806) (lf 8117459208518689669180) (lf 85837127537679366701088780)) (node (lf 68723839311931) (lf 981868289972715544) (lf 68723839311931) (lf 68723839311931)) (node (lf 12986944728738600452128) (lf 9150593986731289870426) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227941) (lf 127558314950736) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90117) (lf 3211559) (lf 1044957723190165586) (lf 90117)) (node (lf 121506572230805) (lf 981891933365026870) (lf 990895278289190972) (lf 121506572230805)) (node (lf 106115557187741) (lf 83571206127640) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101304993) (lf 123153624727648) (lf 15101304993) (lf 15101304993))) (node (node (lf 92919001325703) (lf 3227987) (lf 7748461250260765179916) (lf 92919001325703)) (node (lf 1368227) (lf 1008923977362178134) (lf 1368227) (lf 1368227)) (node (lf 1613961) (lf 819750800967778350) (lf 1613961) (lf 1613961)) (node (lf 16040911055) (lf 1004410478438940684) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842263877932630150) (lf 3539327) (lf 1044916484390387732) (lf 7600842263877932630150)) (node (lf 1433647) (lf 7822203192758487072784) (lf 1433647) (lf 1433647)) (node (lf 120410819158163) (lf 7896071250339426730030) (lf 120410819158163) (lf 120410819158163)) (node (lf 13872496543863466164280) (lf 990896932388569124) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5838921751) (lf 878297595318222876) (lf 9002956955159259398182) (lf 5838921751)) (node (lf 65424633258023) (lf 702645112269930520) (lf 65424633258023) (lf 65424633258023)) (node (lf 1745049) (lf 927847084676726848) (lf 1745049) (lf 1745049)) (node (lf 8658034801) (lf 882810542942093372) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597579) (lf 3326259) (lf 6936642379230459625480) (lf 1597579)) (node (lf 778273) (lf 981891933633462330) (lf 9002920942854914785348) (lf 778273)) (node (lf 1581121) (lf 8043564128240474112028) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 1004384089891045384) (lf 1892515) (lf 1892515))) (node (node (lf 5033287691) (lf 3539291) (lf 1098955282677628940) (lf 5033287691)) (node (lf 96218610196615) (lf 123158389555296) (lf 96218610196615) (lf 96218610196615)) (node (lf 14832722117) (lf 100066833432630) (lf 14832722117) (lf 14832722117)) (node (lf 8255332403) (lf 1098983321835044876) (lf 8255332403) (lf 8255332403))) (node (node (lf 87970662154376) (lf 878297594512916496) (lf 801730898994544676) (lf 87970662154376)) (node (lf 7583834159) (lf 8264979093723850162192) (lf 7583834159) (lf 7583834159)) (node (lf 46734814781461) (lf 837769594571014198) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615707) (lf 1004410480183771174) (lf 8389615707) (lf 8389615707))) (node (node (lf 84626873552489231146975240) (lf 89620667564060) (lf 8117450191423830261802) (lf 84626873552489231146975240)) (node (lf 66524816023577) (lf 7822203197156533583896) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003542139083) (lf 1116998268758130752) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293443) (lf 909834889686761540) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074084997) (lf 3440961) (lf 7231970428395444469768) (lf 11074084997)) (node (lf 1237135) (lf 1008913531800387648) (lf 8117513257211776352326) (lf 1237135)) (node (lf 1663171) (lf 7600923335263932383260) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 1004411577682149384) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887580933094851559428) (lf 3260777) (lf 9002776801278559600660) (lf 9887580933094851559428)) (node (lf 128104447402149) (lf 8264825971336519286800) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028197556295) (lf 954876381975183438) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867109) (lf 1004411578487455764) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161436819) (lf 1008895936393117712) (lf 9002857874867945439268) (lf 14161436819)) (node (lf 133603213598867) (lf 927820695592353808) (lf 133603213598867) (lf 133603213598867)) (node (lf 117112149942421) (lf 8043744286519220420662) (lf 117112149942421) (lf 117112149942421)) (node (lf 14020102025499227422780) (lf 1004411579963850794) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 3959660571) (lf 123156577935456) (lf 7231970454783723536440) (lf 3959660571)) (node (lf 16711622825) (lf 9150422813661565763608) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057749) (lf 981897976786665550) (lf 68725987057749) (lf 68725987057749)) (node (lf 3260685) (lf 909835982755938374) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9597689991) (lf 3162443) (lf 6936642381429482881036) (lf 9597689991)) (node (lf 6510092321) (lf 113260637323342) (lf 9003002015344788996178) (lf 6510092321)) (node (lf 12027736550504384708614) (lf 9150539909450900865052) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621361844068098148) (lf 1004384090159480844) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1171471) (lf 3506553) (lf 8117414150532183326740) (lf 1171471)) (node (lf 10994736874783047434250) (lf 702640715028725776) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62128917192721) (lf 1008926174573494362) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130791) (lf 1004403882979688484) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408787) (lf 864780748853870616) (lf 9003056033251550101540) (lf 14295408787)) (node (lf 16443187365) (lf 981863891926204432) (lf 16443187365) (lf 16443187365)) (node (lf 12618104422856248672326) (lf 8265096210403906191418) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056439) (lf 1004423675128807474) (lf 2056439) (lf 2056439))) (node (node (lf 33537051025429) (lf 1008901984982138926) (lf 990893079265935416) (lf 33537051025429)) (node (lf 102816351084699) (lf 8043735262827291246616) (lf 102816351084699) (lf 102816351084699)) (node (lf 778331) (lf 1117009263874408532) (lf 778331) (lf 778331)) (node (lf 3440925) (lf 1044946171204460618) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 155655) (lf 3162411) (lf 1044956066809110620) (lf 155655)) (node (lf 121506572181645) (lf 1116992774085738550) (lf 8560235109484052758588) (lf 121506572181645)) (node (lf 1581245) (lf 837761900137103388) (lf 1581245) (lf 1581245)) (node (lf 876645) (lf 122606552866852) (lf 876645) (lf 876645))) (node (node (lf 10268778629) (lf 3375445) (lf 7748479264659274694668) (lf 10268778629)) (node (lf 160531180961796) (lf 117660831416406) (lf 160531180961796) (lf 160531180961796)) (node (lf 1663051) (lf 981880387553411118) (lf 1663051) (lf 1663051)) (node (lf 62129856913489) (lf 909832137485139980) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44531361898505) (lf 107215269134371) (lf 9002956945263654748180) (lf 44531361898505)) (node (lf 7449468967) (lf 9150368766067990708240) (lf 7449468967) (lf 7449468967)) (node (lf 133605092909203) (lf 864786794288775214) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130745) (lf 1098983323445657636) (lf 16712130745) (lf 16712130745))) (node (node (lf 14429659287) (lf 878304192388087836) (lf 8117369126630537445418) (lf 14429659287)) (node (lf 101717107859607) (lf 819747501359153176) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117015867253227672) (lf 954868681635692608) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8657969217) (lf 105015977574460) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 872488965) (lf 3522871) (lf 9002677715489687502856) (lf 872488965)) (node (lf 188431) (lf 1116994973108994106) (lf 1098986069003206724) (lf 188431)) (node (lf 869299194305118368) (lf 7822239228152575868956) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 133056343589026) (lf 860280996443275272) (lf 133056343589026) (lf 133056343589026))) (node (node (lf 9597722763) (lf 3408225) (lf 6272631656766815633428) (lf 9597722763)) (node (lf 127004935774343) (lf 136350381604984) (lf 127004935774343) (lf 127004935774343)) (node (lf 14832722061) (lf 1008908582387449914) (lf 14832722061) (lf 14832722061)) (node (lf 16443662547) (lf 1004392886789505044) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422724115) (lf 878304191582781456) (lf 7453313358275015016484) (lf 3422724115)) (node (lf 167133283991568) (lf 7600923328666862616592) (lf 167133283991568) (lf 167133283991568)) (node (lf 64327672045589) (lf 8043645207327418089526) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315739) (lf 105014501179430) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330428900450345598984) (lf 89620667662364) (lf 9002956957358282653738) (lf 10330428900450345598984)) (node (lf 12953526455) (lf 7084369463003828371480) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675210) (lf 8043735292514105196622) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3449251) (lf 122608700489796) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 882780299124572168) (lf 13221666949)) (node (lf 1826959) (lf 1116999922857476160) (lf 990902974870585418) (lf 1826959)) (node (lf 1459212463387459588) (lf 8265006121918684200988) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15638257831) (lf 105012487913480) (lf 15638257831) (lf 15638257831))) (node (node (lf 1206980094371930116) (lf 3441009) (lf 6936804515414115024916) (lf 1206980094371930116)) (node (lf 101716168319113) (lf 756690508969115664) (lf 101716168319113) (lf 101716168319113)) (node (lf 100949364644900102929432590) (lf 113260972867662) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 112434676557187077582389332) (lf 122605479264276) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 46731190509587) (lf 1116999919636250640) (lf 9002893903664964468772) (lf 46731190509587)) (node (lf 12416606357) (lf 8043735258429244735504) (lf 12416606357) (lf 12416606357)) (node (lf 14832803989) (lf 981884782647132214) (lf 14832803989) (lf 14832803989)) (node (lf 1056887) (lf 1044940128319766570) (lf 1056887) (lf 1056887))) (node (node (lf 10537361555) (lf 136352529449080) (lf 8117414170323392626744) (lf 10537361555)) (node (lf 136902151184537) (lf 7896071238244798824472) (lf 136902151184537) (lf 136902151184537)) (node (lf 12839366271999406669852) (lf 113258020077646) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3178773) (lf 1004418178912763974) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3342667) (lf 8117234002149041668108) (lf 11208351879)) (node (lf 15100813469) (lf 113262784905294) (lf 15100813469) (lf 15100813469)) (node (lf 15503909063) (lf 963856089681149980) (lf 15503909063) (lf 15503909063)) (node (lf 136355080093864) (lf 1004393985764278284) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 5301723147) (lf 3375485) (lf 882786896194338836) (lf 5301723147)) (node (lf 12550758539) (lf 864783497096069136) (lf 12550758539) (lf 12550758539)) (node (lf 12396716473473078771728) (lf 123156577615968) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577781975) (lf 882795693293994020) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312389) (lf 963859940656201752) (lf 6936804525309719674918) (lf 10537312389)) (node (lf 16443220117) (lf 1116971880479064080) (lf 16443220117) (lf 16443220117)) (node (lf 14430134471) (lf 981886980865081402) (lf 14430134471) (lf 14430134471)) (node (lf 2023663) (lf 882810542673657912) (lf 2023663) (lf 2023663))) (node (node (lf 51129505521685) (lf 1116988376039227438) (lf 7453367414664683094076) (lf 51129505521685)) (node (lf 7010609527555859234970) (lf 954846692208443416) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827035) (lf 981902374027870294) (lf 1827035) (lf 1827035)) (node (lf 3408159) (lf 1099000918181838922) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 1099005867393450088) (lf 1138821)) (node (lf 8117288054694580748428) (lf 864793393975787578) (lf 9003056046445689634876) (lf 8117288054694580748428)) (node (lf 532543) (lf 963862689703706652) (lf 532543) (lf 532543)) (node (lf 942183) (lf 122609103093823) (lf 942183) (lf 942183))) (node (node (lf 11342585993) (lf 3408215) (lf 7453367388276404027404) (lf 11342585993)) (node (lf 1384613) (lf 1117012567442522202) (lf 1384613) (lf 1384613)) (node (lf 12175328519692063694914) (lf 95668786921518) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584161873) (lf 122604942393356) (lf 7584161873) (lf 7584161873))) (node (node (lf 5435957261) (lf 13087244323) (lf 6936723459416915230756) (lf 5435957261)) (node (lf 131403384971431) (lf 7822239221555506102288) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929188018558074372242) (lf 963865985285799982) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712114361) (lf 1004396186532397094) (lf 16712114361) (lf 16712114361))) (node (node (lf 14429642887) (lf 927848736091652124) (lf 828755795293700138) (lf 14429642887)) (node (lf 9076653869361651925158) (lf 963862689435271192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 67626206978123) (lf 8265105220901695832128) (lf 67626206978123) (lf 67626206978123)) (node (lf 17248821441) (lf 1004418178241675324) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 9002749773083725561864) (lf 1409392645)) (node (lf 1319063) (lf 927848738507571264) (lf 8560280149878373056580) (lf 1319063)) (node (lf 1153027620231119008) (lf 9150404801462079504412) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852564549) (lf 1004403881100640264) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 3514795) (lf 7748371182666264117268) (lf 11476787339)) (node (lf 127005875298439) (lf 6420151563962208682000) (lf 127005875298439) (lf 127005875298439)) (node (lf 1613965) (lf 927847087629516864) (lf 1613965) (lf 1613965)) (node (lf 16846315731) (lf 1004400583371014164) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 927831143100301328) (lf 9002839860469435924516) (lf 10134659219)) (node (lf 12550856883) (lf 8265006115321614434320) (lf 12550856883) (lf 12550856883)) (node (lf 14832804051) (lf 864791192335286326) (lf 14832804051) (lf 14832804051)) (node (lf 68727732084829) (lf 1044957720237375526) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10805780629) (lf 107214598897718) (lf 8117414167024857743410) (lf 10805780629)) (node (lf 106115288719529) (lf 8264961083723387158552) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956382669815962) (lf 954876379022393422) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 990899676537126980) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543577607) (lf 3260741) (lf 945830694042075144) (lf 1543577607)) (node (lf 2214830097) (lf 954876381639639118) (lf 9003002010946742485066) (lf 2214830097)) (node (lf 1745093) (lf 7896134290838605381660) (lf 1745093) (lf 1745093)) (node (lf 15503777959) (lf 990866691188293640) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155211) (lf 3195253) (lf 7748461254658811691028) (lf 1155211)) (node (lf 1044936279962468516) (lf 7084252365015470014480) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1071978770998051014) (lf 1008922876038611028) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662549) (lf 1099000914557960212) (lf 16443662549) (lf 16443662549))) (node (node (lf 83418980732527781374738436) (lf 878287699444989976) (lf 945846087204864036) (lf 83418980732527781374738436)) (node (lf 16443220147) (lf 954842294161932304) (lf 16443220147) (lf 16443220147)) (node (lf 134705007206597) (lf 100063880544310) (lf 134705007206597) (lf 134705007206597)) (node (lf 974959) (lf 1004403883919212594) (lf 974959) (lf 974959))) (node (node (lf 12550627475) (lf 837765199141748782) (lf 7453367412465659838520) (lf 12550627475)) (node (lf 67624059232307) (lf 9150449835259330035736) (lf 67624059232307) (lf 67624059232307)) (node (lf 121510733455517) (lf 963886876812034132) (lf 121510733455517) (lf 121510733455517)) (node (lf 3326229) (lf 1098987168514752575) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13356032135) (lf 3490127) (lf 738667310071709708) (lf 13356032135)) (node (lf 15100813457) (lf 1008922871206674467) (lf 15100813457) (lf 15100813457)) (node (lf 118211393151111) (lf 9150566931048665137180) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 1004400582834143244) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731956871) (lf 3473789) (lf 9002893894868871446548) (lf 9731956871)) (node (lf 12684976269) (lf 981877087407915024) (lf 12684976269) (lf 12684976269)) (node (lf 63228026216531) (lf 6863008546213539004462) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528440393833) (lf 909832139095752740) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7822122132367603810436) (lf 89620399128600) (lf 846767994779959334) (lf 7822122132367603810436)) (node (lf 1098981675520901268) (lf 6420169582758764707864) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1761493) (lf 1116994970223247418) (lf 1761493) (lf 1761493)) (node (lf 1958079) (lf 105015709139000) (lf 1958079) (lf 1958079))) (node (node (lf 51131384569877) (lf 837769597188259894) (lf 8560172059089269456956) (lf 51131384569877)) (node (lf 9224227823600260169882) (lf 8265123213309972791320) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 70925010313297) (lf 9150593984532266614870) (lf 70925010313297) (lf 70925010313297)) (node (lf 3522847) (lf 120952655151184) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3195187) (lf 6936606350433440595976) (lf 1138823)) (node (lf 8117414157133615890572) (lf 954865386523361338) (lf 9002902928456405270596) (lf 8117414157133615890572)) (node (lf 1581247) (lf 1116985077034582044) (lf 1581247) (lf 1581247)) (node (lf 876579) (lf 860264503768612872) (lf 876579) (lf 876579))) (node (node (lf 1812045835) (lf 3359067) (lf 9002893890470824935436) (lf 1812045835)) (node (lf 10847144912193109418018) (lf 123158389456992) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14698537163) (lf 963870387090407478) (lf 14698537163) (lf 14698537163)) (node (lf 7852679251) (lf 1004423672578670604) (lf 7852679251) (lf 7852679251))) (node (node (lf 720655664502898824) (lf 878287698908119056) (lf 7453250307880231714852) (lf 720655664502898824)) (node (lf 1071961176664260750) (lf 819734305340571664) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995625029) (lf 7084387493895012302902) (lf 51132995625029) (lf 51132995625029)) (node (lf 9445854497302812360888) (lf 1004403883113906214) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13745439023113) (lf 981874339434151964) (lf 846770193803214890) (lf 13745439023113)) (node (lf 1515577) (lf 1116985076766146584) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 981890279399964736) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195139) (lf 1098983325056270396) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 7453313342881852227592) (lf 4630683653)) (node (lf 1269911) (lf 963877535526600768) (lf 9002920943954426413126) (lf 1269911)) (node (lf 614467) (lf 8264979100320919928860) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 882780300131205128) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624500363) (lf 3309923) (lf 747678907372978196) (lf 13624500363)) (node (lf 8486322021408760414342) (lf 7600743184681767469072) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523139655) (lf 1008911880922333248) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007157) (lf 882810540257738772) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 963859940119330832) (lf 846766895268331556) (lf 12013723795)) (node (lf 16308986035) (lf 7822347307946563190800) (lf 16308986035) (lf 16308986035)) (node (lf 121510330785989) (lf 8265069186607118663734) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727329235005) (lf 1004406082405629994) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12416458905) (lf 113262785265742) (lf 945853783786258482) (lf 12416458905)) (node (lf 12953526441) (lf 7822257240352062128152) (lf 12953526441) (lf 12953526441)) (node (lf 53332555816989) (lf 9150548944137946316878) (lf 53332555816989) (lf 53332555816989)) (node (lf 3326217) (lf 1044957722250641476) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764852231) (lf 3211591) (lf 8117513223126915891208) (lf 4764852231)) (node (lf 4362346521) (lf 981897979403911246) (lf 1044956066809086032) (lf 4362346521)) (node (lf 47834057990151) (lf 927827293467426844) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642341) (lf 1044957718224109576) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10537246853) (lf 3252619) (lf 7305757411287486660628) (lf 10537246853)) (node (lf 1044936279962452104) (lf 8043483056850111528976) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8781650092016033906830) (lf 1008923975550238806) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147479) (lf 1004396186398179364) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046451145187332) (lf 819744752580083736) (lf 8117513238520078680100) (lf 10182981046451145187332)) (node (lf 12685090981) (lf 963849493416689680) (lf 12685090981) (lf 12685090981)) (node (lf 1761367) (lf 864793390553235514) (lf 1761367) (lf 1761367)) (node (lf 2105591) (lf 1004411580500721714) (lf 2105591) (lf 2105591))) (node (node (lf 14698373275) (lf 927848737299611694) (lf 8560172056890246201400) (lf 14698373275)) (node (lf 94902964506261946789871642) (lf 8043708241229526974488) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14832803997) (lf 981901275321548884) (lf 14832803997) (lf 14832803997)) (node (lf 3490073) (lf 945866978798223434) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1188959098322862084) (lf 3260753) (lf 7231889365801174908940) (lf 1188959098322862084)) (node (lf 319523) (lf 116561319690324) (lf 319523) (lf 319523)) (node (lf 1908935) (lf 1008892086760243228) (lf 1908935) (lf 1908935)) (node (lf 7449960527) (lf 846753702135431180) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892706443) (lf 3383707) (lf 7748542319452104507412) (lf 13892706443)) (node (lf 1548453) (lf 92368641425424) (lf 1548453) (lf 1548453)) (node (lf 102158438002440724053245970) (lf 7084387489496965791790) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306077753) (lf 105014366961700) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691192343) (lf 89620399226904) (lf 9002893904764476096550) (lf 3691192343)) (node (lf 1499191) (lf 7600761203478323494936) (lf 1499191) (lf 1499191)) (node (lf 1761433) (lf 7896134310629814681664) (lf 1761433) (lf 1761433)) (node (lf 8658067577) (lf 1004423675531460664) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663781805736280084) (lf 927841589735833654) (lf 9002902924058358759484) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 1008889886931681304) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450695200) (lf 1008926171620704346) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3260709) (lf 134155384815696) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155653) (lf 3227943) (lf 1098993765584617535) (lf 155653)) (node (lf 121506840682645) (lf 1008913531129298998) (lf 1044938474622943292) (lf 121506840682645)) (node (lf 1548475) (lf 1116976278794076184) (lf 1548475) (lf 1548475)) (node (lf 17248821409) (lf 1117015861212676192) (lf 17248821409) (lf 17248821409))) (node (node (lf 10268778631) (lf 3277139) (lf 9002839847275296391180) (lf 10268778631)) (node (lf 1400995) (lf 117658683834454) (lf 1400995) (lf 1400995)) (node (lf 15637979273) (lf 837765199477293102) (lf 15637979273) (lf 15637979273)) (node (lf 16040911023) (lf 891817738975625228) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 107212852977692) (lf 1098959680724140052) (lf 1187857)) (node (lf 3154468903) (lf 7895990169053459496976) (lf 3154468903) (lf 3154468903)) (node (lf 133604958691475) (lf 8265006131814288850990) (lf 133604958691475) (lf 133604958691475)) (node (lf 13872528070710259417144) (lf 1004423674189283364) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10268893331) (lf 819744752848519196) (lf 6936777505910978658346) (lf 10268893331)) (node (lf 93696104730989123407855638) (lf 9150287705672744402968) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2040033) (lf 7896161332227578953792) (lf 2040033) (lf 2040033)) (node (lf 8658034785) (lf 1004410481660166204) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1335443) (lf 3359031) (lf 7231790284410349322248) (lf 1335443)) (node (lf 221207) (lf 1008913531397734458) (lf 945863679390908484) (lf 221207)) (node (lf 4362575929) (lf 783712104586002460) (lf 4362575929) (lf 4362575929)) (node (lf 1990851) (lf 860277697908342792) (lf 1990851) (lf 1990851))) (node (node (lf 2885902347) (lf 3277149) (lf 8117513225325939146764) (lf 2885902347)) (node (lf 127005338443943) (lf 136352529055856) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663173) (lf 864793394311331898) (lf 1663173) (lf 1663173)) (node (lf 7718199347) (lf 1098955282677751820) (lf 7718199347) (lf 7718199347))) (node (node (lf 1204243) (lf 819744752043212816) (lf 6936804524210208047140) (lf 1204243)) (node (lf 7583686673) (lf 837748703044780048) (lf 7583686673) (lf 7583686673)) (node (lf 64327135158293) (lf 7600923349557583544374) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615675) (lf 1004411579695415334) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330320810210796666888) (lf 107212853608476) (lf 9002893906963499352106) (lf 10330320810210796666888)) (node (lf 1405158271937331224) (lf 783709905562746904) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 138003542139035) (lf 105561438683200) (lf 138003542139035) (lf 138003542139035)) (node (lf 3318163) (lf 909834883244310596) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 3473729) (lf 846751502105542664) (lf 13221568645)) (node (lf 1564823) (lf 105564055928896) (lf 9002956972751445442630) (lf 1564823)) (node (lf 1728707) (lf 7822284264148849655836) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 909832137216704520) (lf 16040927463) (lf 16040927463))) (node (node (lf 1206973497100812292) (lf 3309929) (lf 7748434233061047418900) (lf 1206973497100812292)) (node (lf 101716168335497) (lf 684626315713904656) (lf 101716168335497) (lf 101716168335497)) (node (lf 43435743043599) (lf 963883581229940814) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867093) (lf 909808494965243924) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7748434236364146507923) (lf 1008913528579162128) (lf 882795692287361060) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 9150512881256066826256) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470319253) (lf 963870383332311094) (lf 134704470319253) (lf 134704470319253)) (node (lf 14020088513050675216444) (lf 1004413778987139114) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 6107144219) (lf 123158389915744) (lf 7305757431078695960632) (lf 6107144219)) (node (lf 16711622809) (lf 837753101896597528) (lf 16711622809) (lf 16711622809)) (node (lf 53332555767837) (lf 9150593980134220103758) (lf 53332555767837) (lf 53332555767837)) (node (lf 3293453) (lf 1004413780866187334) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134560903) (lf 3195211) (lf 7231790286609372577804) (lf 10134560903)) (node (lf 10805813401) (lf 113262784806990) (lf 9003056058540317540434) (lf 10805813401)) (node (lf 14430101703) (lf 954848891231698972) (lf 14430101703) (lf 14430101703)) (node (lf 16712016103) (lf 860277698176778252) (lf 16712016103) (lf 16712016103))) (node (node (lf 1140973575) (lf 3539321) (lf 9002857866071852417044) (lf 1140973575)) (node (lf 10994736881380117200906) (lf 783718703803252752) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1513271053890756686) (lf 119858042732634) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16712130743) (lf 860290893927120932) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537345173) (lf 878307490654584856) (lf 8117333095634495160358) (lf 10537345173)) (node (lf 16443187349) (lf 1008885488885170192) (lf 16443187349) (lf 16443187349)) (node (lf 12617996332616565440534) (lf 954865383906115642) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2056431) (lf 1044957721042681906) (lf 2056431) (lf 2056431))) (node (node (lf 51129237069845) (lf 1008913530592428078) (lf 1098979471933440056) (lf 51129237069845)) (node (lf 138001260109995) (lf 8265096191712208519192) (lf 138001260109995) (lf 138001260109995)) (node (lf 778327) (lf 116556554960980) (lf 778327) (lf 778327)) (node (lf 3490077) (lf 1044957722653294666) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155659) (lf 3195179) (lf 1044957723861254236) (lf 155659)) (node (lf 121508719730837) (lf 1116999922186387510) (lf 9002956967253887303740) (lf 121508719730837)) (node (lf 12953559197) (lf 864783497901375516) (lf 12953559197) (lf 12953559197)) (node (lf 942181) (lf 122606687084582) (lf 942181) (lf 942181))) (node (node (lf 11342520453) (lf 3424597) (lf 8117414146134136815628) (lf 11342520453)) (node (lf 160535408844834) (lf 1008926176385433690) (lf 160535408844834) (lf 160535408844834)) (node (lf 58829979639883) (lf 1008901985317683246) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211049) (lf 909804096918732812) (lf 7584211049) (lf 7584211049))) (node (node (lf 18143082815497) (lf 116561319460899) (lf 8560280123490093989908) (lf 18143082815497)) (node (lf 61026049777679) (lf 783705508321542160) (lf 61026049777679) (lf 61026049777679)) (node (lf 133605361344659) (lf 927837188266770478) (lf 133605361344659) (lf 133605361344659)) (node (lf 17249018101) (lf 1098968476817285156) (lf 17249018101) (lf 17249018101))) (node (node (lf 12282159251) (lf 864780749122306076) (lf 9002812842170206535722) (lf 12282159251)) (node (lf 135802102669479) (lf 864783497632940056) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398278219) (lf 9150539929242110165056) (lf 51133398278219) (lf 51133398278219)) (node (lf 8657838145) (lf 103360469008444) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1409359877) (lf 3178809) (lf 6936714436824497684488) (lf 1409359877)) (node (lf 778263) (lf 1116999922454822970) (lf 8117513256112264724548) (lf 778263)) (node (lf 1153027620231151800) (lf 7896026204447548293148) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 860285394489851912) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403029131) (lf 3440993) (lf 6789140490831622602772) (lf 10403029131)) (node (lf 100617059360903) (lf 136352529088632) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663117) (lf 102265856589882) (lf 1663117) (lf 1663117)) (node (lf 16443662515) (lf 860278798225293332) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570207763) (lf 864780748316999696) (lf 828752496758816804) (lf 5570207763)) (node (lf 1466419) (lf 7822284257551779889168) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 8265006136212335362102) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315707) (lf 122606687223846) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330428900450345582600) (lf 107212853706780) (lf 9003001993354556440618) (lf 10330428900450345582600)) (node (lf 12416639145) (lf 7600878297068635340824) (lf 12416639145) (lf 12416639145)) (node (lf 8191345281055680184474) (lf 8265096221399022469198) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3383707) (lf 945863680263340100) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 7748515291257270468616) (lf 7231862348606289805445)) (node (lf 8191210140627507527822) (lf 105564056027200) (lf 1098989367538090058) (lf 8191210140627507527822)) (node (lf 1459221259480481796) (lf 864776897878818844) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911047) (lf 122604673957896) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731940491) (lf 3457393) (lf 7231952420594004721684) (lf 9731940491)) (node (lf 128105521160357) (lf 6420169578360718196752) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405532717255) (lf 1117005968560816206) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724918087124272316500) (lf 1004418175557320724) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 15944596496389) (lf 89619862355984) (lf 891802891542118436) (lf 15944596496389)) (node (lf 16443187379) (lf 8265096187314162008080) (lf 16443187379) (lf 16443187379)) (node (lf 16443416773) (lf 1008906379606097974) (lf 16443416773) (lf 16443416773)) (node (lf 1056863) (lf 1044957720505810986) (lf 1056863) (lf 1056863))) (node (node (lf 10537361547) (lf 13087604860) (lf 8560136028093227171896) (lf 10537361547)) (node (lf 9150449853405433495704) (lf 8043645190834743672856) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 15101305051) (lf 8043744303011894837332) (lf 15101305051) (lf 15101305051)) (node (lf 3195157) (lf 990900776048754758) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 9002677717688710758412) (lf 13355835527)) (node (lf 10805780625) (lf 963886881576763476) (lf 10805780625) (lf 10805780625)) (node (lf 14430036103) (lf 963856090486456348) (lf 14430036103) (lf 14430036103)) (node (lf 7449960523) (lf 860280996711710732) (lf 7449960523) (lf 7449960523))) (node (node (lf 5301723143) (lf 3391869) (lf 7748515297854340235284) (lf 5301723143)) (node (lf 837765199679471754) (lf 927833891879370768) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1513271053890756624) (lf 136350717116528) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16577781943) (lf 1004410480049553444) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670533) (lf 963877532842246168) (lf 7231952430489609371686) (lf 117108525670533)) (node (lf 16443023509) (lf 79173159616528) (lf 16443023509) (lf 16443023509)) (node (lf 16577650887) (lf 981886981670387770) (lf 16577650887) (lf 16577650887)) (node (lf 2023647) (lf 1004410481391730744) (lf 2023647) (lf 2023647))) (node (node (lf 51129505521677) (lf 1116999921649516590) (lf 882808886426894396) (lf 51129505521677)) (node (lf 9224227824150620029098) (lf 8043744270026546003992) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827031) (lf 9150566962934502342742) (lf 1827031) (lf 1827031)) (node (lf 3440927) (lf 115461539381328) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 5460866824533992112136) (lf 1204357)) (node (lf 8117414157133615939732) (lf 878307492936286266) (lf 891820483728162884) (lf 8117414157133615939732)) (node (lf 516155) (lf 981877088213221404) (lf 516155) (lf 516155)) (node (lf 843843) (lf 14965932095) (lf 843843) (lf 843843))) (node (node (lf 11342651529) (lf 3424599) (lf 882782498147827724) (lf 11342651529)) (node (lf 1351813) (lf 119857707188314) (lf 1351813) (lf 1351813)) (node (lf 12175256455500754599946) (lf 864791195288076342) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8657969233) (lf 945860934504169484) (lf 8657969233) (lf 8657969233))) (node (node (lf 5435957257) (lf 734170311808974864) (lf 747687703466000420) (lf 5435957257)) (node (lf 131403384971407) (lf 8264961079325340647440) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206032956583854226) (lf 1008901981559586862) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 17249018089) (lf 860285396503117862) (lf 17249018089) (lf 17249018089))) (node (node (lf 14429905047) (lf 954852741669879836) (lf 8117396148228301717546) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 981877087944785944) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 67626072694859) (lf 963875880890449984) (lf 67626072694859) (lf 67626072694859)) (node (lf 141303889002688) (lf 990895278289051708) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 6789167505832317108232) (lf 2483134469)) (node (lf 1319055) (lf 954868685058244672) (lf 9003002007648207601732) (lf 1319055)) (node (lf 1597507) (lf 819740902410338332) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 860290892048072712) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624270987) (lf 3539297) (lf 8117306064141126238228) (lf 13624270987)) (node (lf 6715398561535624495238) (lf 6715299469142098378768) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1810573) (lf 954868685393788992) (lf 1810573) (lf 1810573)) (node (lf 16846315699) (lf 1004403881905946644) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 927848735286345744) (lf 7231970443788607258660) (lf 10403094675)) (node (lf 12282388627) (lf 864770300809052176) (lf 12282388627) (lf 12282388627)) (node (lf 14295916741) (lf 7822347328837284118582) (lf 14295916741) (lf 14295916741)) (node (lf 68727732084797) (lf 1099000915765919782) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 101715094446217) (lf 107214867333178) (lf 882803388868755506) (lf 101715094446217)) (node (lf 136902151184567) (lf 819738702581776408) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810525) (lf 8043744299713359953998) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 1004423676336767044) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 990866690986868744) (lf 2617319431)) (node (lf 4362346525) (lf 954876383787122766) (lf 990907372917112912) (lf 4362346525)) (node (lf 1613957) (lf 8043708243428550230044) (lf 1613957) (lf 1613957)) (node (lf 9076870068535266164902) (lf 1004423672310235144) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10537279629) (lf 3277173) (lf 8560117993903508357140) (lf 10537279629)) (node (lf 1044928033423917192) (lf 7600761199080276983824) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 999912930287337614) (lf 116559507750996) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712114389) (lf 860278799299035172) (lf 16712114389) (lf 16712114389))) (node (node (lf 10182981046451145187346) (lf 107213659242520) (lf 990882084149657636) (lf 10182981046451145187346)) (node (lf 12013838485) (lf 8265105194513416765456) (lf 12013838485) (lf 12013838485)) (node (lf 134705007206549) (lf 7600923351756606799930) (lf 134705007206549) (lf 134705007206549)) (node (lf 974943) (lf 1004406082942500914) (lf 974943) (lf 974943))) (node (node (lf 14698111123) (lf 878304193596047406) (lf 882806687403638840) (lf 14698111123)) (node (lf 67624059232299) (lf 864774699660869656) (lf 67624059232299) (lf 67624059232299)) (node (lf 14832853149) (lf 8265123246295321624660) (lf 14832853149) (lf 14832853149)) (node (lf 3375385) (lf 1099000917913403462) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7305658333200028598407) (lf 3178833) (lf 8117306059743079727116) (lf 7305658333200028598407)) (node (lf 15101075617) (lf 1008922875703066708) (lf 15101075617) (lf 15101075617)) (node (lf 8486466157489704943750) (lf 981870488995971100) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 860288693293219852) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 3506557) (lf 7748524305053594992660) (lf 11745239183)) (node (lf 1548459) (lf 1008898685172187152) (lf 1548459) (lf 1548459)) (node (lf 50033618214931) (lf 7084369475098456277038) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528440393785) (lf 909817291058266148) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1237015) (lf 107212585173016) (lf 7748479278952925855782) (lf 1237015)) (node (lf 1098979476094877844) (lf 6715317487938654404632) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1843415) (lf 102262903799866) (lf 1843415) (lf 1843415)) (node (lf 1827007) (lf 122607895183416) (lf 1827007) (lf 1827007))) (node (node (lf 51131384569869) (lf 878304194132918326) (lf 9002893916859104002108) (lf 51131384569869)) (node (lf 1548349) (lf 981868289167409176) (lf 1548349) (lf 1548349)) (node (lf 53332555735073) (lf 1008923972597448790) (lf 53332555735073) (lf 53332555735073)) (node (lf 3178789) (lf 122610311200848) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3227955) (lf 7231754255613330292744) (lf 1204359)) (node (lf 270363) (lf 954870335869190202) (lf 909834882237677636) (lf 270363)) (node (lf 1564859) (lf 92369446731804) (lf 1564859) (lf 1564859)) (node (lf 106994141370981130044981282) (lf 630578720997998600) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 2885787659) (lf 3391835) (lf 7748542315054057996300) (lf 2885787659)) (node (lf 10847144907794593103878) (lf 1117015863829921888) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893197963) (lf 1008906383364194358) (lf 13893197963) (lf 13893197963)) (node (lf 7852679219) (lf 1044940126306500620) (lf 7852679219) (lf 7852679219))) (node (node (lf 79724123619464) (lf 92369916657680) (lf 765702101975515172) (lf 79724123619464)) (node (lf 1071961176664227982) (lf 7084387473004291375120) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045651) (lf 7822257256844736544822) (lf 64327672045651) (lf 64327672045651)) (node (lf 2056315) (lf 860290894061338662) (lf 2056315) (lf 2056315))) (node (node (lf 31337759301653) (lf 981891931620196380) (lf 8560136020396645777450) (lf 31337759301653)) (node (lf 35737953558553) (lf 92369178296344) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357895706) (lf 1008911877164236864) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3219847) (lf 891820491177246788) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 828737103596027912) (lf 4630814725)) (node (lf 1269903) (lf 981890282822516800) (lf 945864778902536262) (lf 1269903)) (node (lf 680003) (lf 837755300114546716) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 1004410478170505224) (lf 7986815079) (lf 7986815079))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 7748380189865518874644) (lf 7453250302387237781643)) (node (lf 8486322024707295297670) (lf 7822104113566684741648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028331806795) (lf 105564391473216) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727597867123) (lf 882786897200971796) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161207443) (lf 963877532305375248) (lf 7748479277853414228004) (lf 14161207443)) (node (lf 16308920467) (lf 7896134284241535614992) (lf 16308920467) (lf 16308920467)) (node (lf 134705007206611) (lf 9150512902146787754038) (lf 134705007206611) (lf 134705007206611)) (node (lf 14020102025499227619420) (lf 882810541734133802) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12416393353) (lf 116561320149076) (lf 990889780731052082) (lf 12416393353)) (node (lf 12953526425) (lf 8043618169236979400728) (lf 12953526425) (lf 12953526425)) (node (lf 68725718605909) (lf 963883578277150798) (lf 68725718605909) (lf 68725718605909)) (node (lf 3178765) (lf 1098986074036666436) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764917767) (lf 3227975) (lf 9002956938666584981512) (lf 4764917767)) (node (lf 6509830169) (lf 981897981551394894) (lf 1098999263142838352) (lf 6509830169)) (node (lf 56630687883271) (lf 8043735265026314502172) (lf 56630687883271) (lf 56630687883271)) (node (lf 1621357445551800420) (lf 1098983321566609416) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10537246853) (lf 3375481) (lf 7453331363877431509012) (lf 10537246853)) (node (lf 1400875) (lf 8264843985735028801552) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 117659019378774) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147447) (lf 860285396368900132) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876947) (lf 878301993096364056) (lf 9002956954059747770404) (lf 10268876947)) (node (lf 12685090965) (lf 8265123208911926280208) (lf 12685090965) (lf 12685090965)) (node (lf 65426781003847) (lf 9150449853951027707962) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105583) (lf 1004413779524010034) (lf 2105583) (lf 2105583))) (node (node (lf 8043618171440365453450) (lf 954870335063883822) (lf 9002893914660080746552) (lf 8043618171440365453450)) (node (lf 94905178124558541550665754) (lf 8265069170114444247064) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008927827197329564) (lf 1008922872280514644) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3522841) (lf 1004418179181199434) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1188963496369373188) (lf 3293521) (lf 6936804511016068513804) (lf 1188963496369373188)) (node (lf 352291) (lf 116561319788628) (lf 352291) (lf 352291)) (node (lf 1630345) (lf 1116978477548830748) (lf 1630345) (lf 1630345)) (node (lf 7449960495) (lf 1004406080392364044) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745222791) (lf 3408255) (lf 9002920916466635718676) (lf 11745222791)) (node (lf 1351821) (lf 6715398548333900709904) (lf 1351821) (lf 1351821)) (node (lf 102158438020455122562727954) (lf 7822257252446690033710) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259515496) (lf 122606553006116) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5838675991) (lf 107212585271320) (lf 891803991053746214) (lf 5838675991)) (node (lf 31339772796967) (lf 7822122132363240767512) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843413) (lf 8265069192104676802624) (lf 1843413) (lf 1843413)) (node (lf 8658067569) (lf 1044957721445335096) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736280076) (lf 927848737836482614) (lf 909830484191166524) (lf 85837127663781805736280076)) (node (lf 68723839311901) (lf 9150593950447406153752) (lf 68723839311901) (lf 68723839311901)) (node (lf 106390194929471084095471648) (lf 119855089844314) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3309861) (lf 990907379560972370) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 1098993770618060882) (lf 286725)) (node (lf 121508719763613) (lf 100066497790006) (lf 1098981670956695612) (lf 121508719763613)) (node (lf 12685107357) (lf 783718704608559132) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214564941984) (lf 136347764326512) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 11342520455) (lf 3293523) (lf 7231970430594467725324) (lf 11342520455)) (node (lf 1466531) (lf 117660831318102) (lf 1466531) (lf 1466531)) (node (lf 1908873) (lf 864786797241565230) (lf 1908873) (lf 1908873)) (node (lf 16040714415) (lf 891789698409218060) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973581) (lf 107214061027363) (lf 8117513229723985657876) (lf 1140973581)) (node (lf 3154468879) (lf 8264925050528321617936) (lf 3154468879) (lf 3154468879)) (node (lf 133605361377491) (lf 864786793483468846) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710125199416) (lf 1044940127917113380) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10268893319) (lf 878301993364799516) (lf 7231925411090868355114) (lf 10268893319)) (node (lf 93696104730989123407757334) (lf 702645113075236888) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843353) (lf 8043735284817523802176) (lf 1843353) (lf 1843353)) (node (lf 8658034753) (lf 1004411581171810364) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597587) (lf 3424567) (lf 7748299118475156291592) (lf 1597587)) (node (lf 221199) (lf 102265521045562) (lf 990899676335702084) (lf 221199)) (node (lf 4362543137) (lf 783712105391308828) (lf 4362543137) (lf 4362543137)) (node (lf 1990819) (lf 1004392885984198664) (lf 1990819) (lf 1990819))) (node (node (lf 5033385995) (lf 3318163) (lf 9002956940865608237068) (lf 5033385995)) (node (lf 100616656707719) (lf 10939760752) (lf 100616656707719) (lf 100616656707719)) (node (lf 13624713357) (lf 927843789094633530) (lf 13624713357) (lf 13624713357)) (node (lf 16577896691) (lf 1099000914021089292) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675923) (lf 878301992559493136) (lf 7231952429390097743908) (lf 1543675923)) (node (lf 7583834129) (lf 9150422809263519252496) (lf 7583834129) (lf 7583834129)) (node (lf 64327672045637) (lf 7822284278442500816950) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255266907) (lf 909832139229970470) (lf 8255266907) (lf 8255266907))) (node (node (lf 10330428900450345598996) (lf 1116982328255512604) (lf 990885382684540970) (lf 10330428900450345598996)) (node (lf 1405189058732695606) (lf 9150368770466037219352) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 138003407855819) (lf 1116998269026631744) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326211) (lf 1004413780731969604) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 8117414143935113560072) (lf 10000375941)) (node (lf 1826967) (lf 107215269527616) (lf 9003002008747719229510) (lf 1826967)) (node (lf 1613893) (lf 7896071240443822080028) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 909801897895477256) (lf 16577798375) (lf 16577798375))) (node (node (lf 1206980094371930122) (lf 3342697) (lf 8117369114535909539860) (lf 1206980094371930122)) (node (lf 128105521160359) (lf 9150269686876188377104) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028197556239) (lf 981897979739455566) (lf 61028197556239) (lf 61028197556239)) (node (lf 66528306045013) (lf 1004413777510744084) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1220629) (lf 89619862257680) (lf 7748515306650433257508) (lf 1220629)) (node (lf 12685090995) (lf 927820696397660176) (lf 12685090995) (lf 12685090995)) (node (lf 14832804037) (lf 8265123229802647207990) (lf 14832804037) (lf 14832804037)) (node (lf 14020102025498824769596) (lf 105014769614890) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 3959644171) (lf 11275624560) (lf 7453331383668640809016) (lf 3959644171)) (node (lf 106115288604825) (lf 7600923333064909127704) (lf 106115288604825) (lf 106115288604825)) (node (lf 68725987057693) (lf 1008919574550937678) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326221) (lf 108864469598278) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 666609716033650700) (lf 11208302727)) (node (lf 10805813393) (lf 1117005970372755534) (lf 9003056064037875679324) (lf 10805813393)) (node (lf 15503843527) (lf 8043744272225569259548) (lf 15503843527) (lf 15503843527)) (node (lf 15638257833) (lf 1004392886252634124) (lf 15638257833) (lf 15638257833))) (node (node (lf 3154255887) (lf 3187075) (lf 7305793440084505690132) (lf 3154255887)) (node (lf 12550791339) (lf 819747500822282256) (lf 12550791339) (lf 12550791339)) (node (lf 1513262256791076880) (lf 123156577517664) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577880279) (lf 1004406082002976804) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268876933) (lf 927848735823216664) (lf 6936777503711955402790) (lf 10268876933)) (node (lf 12684927125) (lf 9150593946049359642640) (lf 12684927125) (lf 12684927125)) (node (lf 12618104422856248672278) (lf 8043744288718243676218) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056415) (lf 1099000916571226162) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569883) (lf 95668451278894) (lf 9002956965054864048184) (lf 51131384569883)) (node (lf 138001260109979) (lf 954846691403137048) (lf 138001260109979) (lf 138001260109979)) (node (lf 778319) (lf 1117009264142909524) (lf 778319) (lf 778319)) (node (lf 3522845) (lf 1098989367538040895) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 1098999268176199772) (lf 77978150488493595035746308)) (node (lf 121508719730829) (lf 100066497888310) (lf 8560280145480326545468) (lf 121508719730829)) (node (lf 12953559197) (lf 927833892684677148) (lf 12953559197) (lf 12953559197)) (node (lf 827459) (lf 122607895044152) (lf 827459) (lf 827459))) (node (node (lf 92919001391241) (lf 3539285) (lf 8560136003903971360780) (lf 92919001391241)) (node (lf 1315106069256880132) (lf 119857707090010) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 50033081278475) (lf 95668786823214) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211025) (lf 1004413776973873164) (lf 7584211025) (lf 7584211025))) (node (node (lf 1140957193) (lf 119859854393379) (lf 9003001981259928535060) (lf 1140957193)) (node (lf 91277957943849737030778894) (lf 6863008529720864587792) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8929206034056162730178) (lf 954858786031042606) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712114409) (lf 1099000915631702052) (lf 16712114409) (lf 16712114409))) (node (node (lf 14429642899) (lf 878307490923020316) (lf 6936804527508742930474) (lf 14429642899)) (node (lf 100617327796375) (lf 927833892416241688) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626206978131) (lf 954868682440998976) (lf 67626206978131) (lf 67626206978131)) (node (lf 17249018081) (lf 122608163618876) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483101701) (lf 3211577) (lf 738665111048454152) (lf 2483101701)) (node (lf 86441664369572614215221262) (lf 102265521143866) (lf 8560235113882099269700) (lf 86441664369572614215221262)) (node (lf 9445602264933595545760) (lf 8043600157037493141532) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047258181) (lf 1004400582565707784) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 3473761) (lf 7231862348601457147924) (lf 11476770955)) (node (lf 127005875364007) (lf 5756068777307456864272) (lf 127005875364007) (lf 127005875364007)) (node (lf 1810629) (lf 1116994973444538426) (lf 1810629) (lf 1810629)) (node (lf 16577880275) (lf 1004393986301149204) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570256915) (lf 878307490117713936) (lf 8117396144929766834212) (lf 5570256915)) (node (lf 11289920813158002606098) (lf 7896071233846752313360) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12544308438262509879316) (lf 864791191529979958) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16846119099) (lf 1004418176765280294) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893333) (lf 95668787241006) (lf 7231970451485188653106) (lf 10268893333)) (node (lf 12416639129) (lf 7822239225953552613400) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029675162) (lf 954876378217087054) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457287) (lf 1004418178778546244) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1105927) (lf 3195205) (lf 8117450172732132589576) (lf 1105927)) (node (lf 1318945) (lf 107215269625920) (lf 8117513259410799607882) (lf 1318945)) (node (lf 11953940565910645915652) (lf 9150449837458353291292) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 945860934235734024) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537246859) (lf 3482023) (lf 7305739396888977145876) (lf 10537246859)) (node (lf 128105521160329) (lf 6715317483540607893520) (lf 128105521160329) (lf 128105521160329)) (node (lf 113813078204559) (lf 113260972965966) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936101522781798484) (lf 1004423673115541524) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 46731190542357) (lf 107212048400400) (lf 9002902910864219226148) (lf 46731190542357)) (node (lf 12685041829) (lf 954842293356625936) (lf 12685041829) (lf 12685041829)) (node (lf 14295802005) (lf 9150593966940080570422) (lf 14295802005) (lf 14295802005)) (node (lf 1007735) (lf 1098971775352168490) (lf 1007735) (lf 1007735))) (node (node (lf 12550643867) (lf 819750800632234030) (lf 9002857885863061717048) (lf 12550643867)) (node (lf 1531963) (lf 8265006119719660945432) (lf 1531963) (lf 1531963)) (node (lf 123709890977949) (lf 8265105231896812109908) (lf 123709890977949) (lf 123709890977949)) (node (lf 3277077) (lf 1004423676470984774) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3440975) (lf 6789140486433576091660) (lf 11208417415)) (node (lf 12953329817) (lf 981901273039798307) (lf 12953329817) (lf 12953329817)) (node (lf 15503777927) (lf 8265123215508996046876) (lf 15503777927) (lf 15503777927)) (node (lf 7449960491) (lf 1004396184787566604) (lf 7449960491) (lf 7449960491))) (node (node (lf 5301985295) (lf 3416479) (lf 8117450179329202356244) (lf 5301985295)) (node (lf 12684976293) (lf 954855489643642896) (lf 12684976293) (lf 12684976293)) (node (lf 1728595) (lf 11275305072) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 891817740586237988) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295474325) (lf 981891931351760920) (lf 7231970444888118886438) (lf 14295474325)) (node (lf 846777896962130068) (lf 1116971880747565072) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 14430036119) (lf 1008908578629353530) (lf 14430036119) (lf 14430036119)) (node (lf 2023615) (lf 1004411580903374904) (lf 2023615) (lf 2023615))) (node (node (lf 33537050976269) (lf 95668451377198) (lf 7748515319844572790844) (lf 33537050976269)) (node (lf 9224227824150620029082) (lf 8265105198911463276568) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 981902374833176662) (lf 1827023) (lf 1827023)) (node (lf 3473695) (lf 122609640030288) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 6051162634893771505672) (lf 1335429)) (node (lf 8117414157133615939724) (lf 927843788759089210) (lf 7748524331441874059332) (lf 8117414157133615939724)) (node (lf 516151) (lf 1008898685977493532) (lf 516151) (lf 516151)) (node (lf 843811) (lf 122610311200831) (lf 843811) (lf 843811))) (node (node (lf 6198790635083801870468) (lf 3490135) (lf 7748515293456293724172) (lf 6198790635083801870468)) (node (lf 1368103) (lf 119859854671962) (lf 1368103) (lf 1368103)) (node (lf 12175328513094792527882) (lf 927841590071377974) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13577380161132323209296) (lf 1004418175020449804) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 82209907356971112272592904) (lf 878285499884830736) (lf 8117315080136474017828) (lf 82209907356971112272592904)) (node (lf 855780147877691534) (lf 819734304535265296) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206034056095482002) (lf 1116988373153480750) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018041) (lf 1004400584578973734) (lf 17249018041) (lf 17249018041))) (node (node (lf 7896026202252887867526) (lf 954870333855924252) (lf 7231970447087142141994) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 1008898685709058072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033349713947) (lf 9150548936441364922432) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162371) (lf 1004423675799896124) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 6789203534629336137736) (lf 4630618117)) (node (lf 1564833) (lf 954870336271843392) (lf 9003056050843736145988) (lf 1564833)) (node (lf 565315) (lf 7822257242551085383708) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 1004406080123928584) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476885643) (lf 3162467) (lf 9002749779680795328532) (lf 11476885643)) (node (lf 8486322024707362447522) (lf 6862873421732043227152) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 120959836651660) (lf 963875884648546368) (lf 120959836651660) (lf 120959836651660)) (node (lf 16309182643) (lf 846758098034458644) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 954852740864573456) (lf 7305757420083579682852) (lf 12013707411)) (node (lf 16308953267) (lf 9150449830861283524624) (lf 16308953267) (lf 16308953267)) (node (lf 16443416787) (lf 7896134305132256542774) (lf 16443416787) (lf 16443416787)) (node (lf 68727731888189) (lf 860288695306485802) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 10268876937) (lf 105564391891008) (lf 8117450195821876772914) (lf 10268876937)) (node (lf 101717107875993) (lf 819738703387082776) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332555817045) (lf 8265105228598277226574) (lf 53332555817045) (lf 53332555817045)) (node (lf 3260681) (lf 1044942878508122180) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 1044909887320621064) (lf 4764803079)) (node (lf 6509830173) (lf 963883580894396494) (lf 1044950569250865232) (lf 6509830173)) (node (lf 1630279) (lf 8265069172313467502620) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1044940126038065160) (lf 1908841) (lf 1908841))) (node (node (lf 10537279629) (lf 3309941) (lf 9002839851673342902292) (lf 10537279629)) (node (lf 8560118005452542083208) (lf 7822122127965194256400) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1071978770998050958) (lf 1117009267095699540) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136355885498580) (lf 1004393987374891044) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 10182981044251920580612) (lf 783715955561054232) (lf 1044925280483409956) (lf 10182981044251920580612)) (node (lf 16443138213) (lf 963849492611383312) (lf 16443138213) (lf 16443138213)) (node (lf 134704470204565) (lf 7822284280641524072506) (lf 134704470204565) (lf 134704470204565)) (node (lf 115457138689183988937637950) (lf 882810542271004722) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627467) (lf 864786796906020910) (lf 7748515317645549535288) (lf 12550627467)) (node (lf 32439015923739) (lf 7822347312344609701912) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305045) (lf 981901274516242516) (lf 15101305045) (lf 15101305045)) (node (lf 3408153) (lf 111063492853834) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122313) (lf 3211601) (lf 9002749775282748817420) (lf 1122313)) (node (lf 8265006124671490523280) (lf 1008922877850550356) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1630405) (lf 1008892085954936860) (lf 1630405) (lf 1630405)) (node (lf 7584211023) (lf 1004403881369075724) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892722831) (lf 3539325) (lf 9002902902068126203924) (lf 13892722831)) (node (lf 1400973) (lf 92368641327120) (lf 1400973) (lf 1400973)) (node (lf 102158438020456222141603906) (lf 819750797209681966) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528440295481) (lf 1004413778584485924) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1677910035) (lf 1116982327987077144) (lf 882796791798988838) (lf 1677910035)) (node (lf 1098981675118133396) (lf 6862891440528599253016) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 15101255833) (lf 1116994970491748410) (lf 15101255833) (lf 15101255833)) (node (lf 9445859000902036996286) (lf 945860937456959544) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85835946946058649289785356) (lf 864791194952532022) (lf 891816085681651772) (lf 85835946946058649289785356)) (node (lf 35738222026781) (lf 9150566928849641881624) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450695248) (lf 1008926170815397978) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3195173) (lf 127556167467088) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3277107) (lf 8117197971152999383048) (lf 1597575)) (node (lf 270359) (lf 963877535123947578) (lf 7748542345840383574084) (lf 270359)) (node (lf 1564855) (lf 6862972507520915324956) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 1004379691844468744) (lf 1990887) (lf 1990887))) (node (node (lf 5033271307) (lf 3440987) (lf 945832893065330700) (lf 5033271307)) (node (lf 10847144912192639614982) (lf 1117015865977405536) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14698504331) (lf 100066833334326) (lf 14698504331) (lf 14698504331)) (node (lf 7986896979) (lf 1044912086343999500) (lf 7986896979) (lf 7986896979))) (node (node (lf 87970662170764) (lf 107213659176976) (lf 8117333094534983532580) (lf 87970662170764)) (node (lf 8781505959233624260750) (lf 7822257235954015617040) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995624981) (lf 837769593765707830) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615731) (lf 1004406082137194534) (lf 8389615731) (lf 8389615731))) (node (node (lf 18143619751945) (lf 1008895937198424092) (lf 882798990822244394) (lf 18143619751945)) (node (lf 66524816023607) (lf 6862972505321892069400) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439179) (lf 9150593972437638709312) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260675) (lf 891820484734795844) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 7748461248061741924360) (lf 9463472261)) (node (lf 1564827) (lf 981891934036115520) (lf 990900775847329862) (lf 1564827)) (node (lf 1614019) (lf 9150422815860589019164) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 891817738707189768) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3178857) (lf 9002758786880050085908) (lf 1155085)) (node (lf 101716168335525) (lf 7895891089861657165840) (lf 101716168335525) (lf 101716168335525)) (node (lf 61028331806791) (lf 1116998271979421760) (lf 61028331806791) (lf 61028331806791)) (node (lf 66528306159701) (lf 1004410478975811604) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12013756563) (lf 981874338628845584) (lf 8117414159328276348964) (lf 12013756563)) (node (lf 133603213631667) (lf 8043708236831480463376) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510330785941) (lf 954863184077553718) (lf 121510330785941) (lf 121510330785941)) (node (lf 14020102025499227619388) (lf 1004410480452206634) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 6789122479188201341064) (lf 117660831776854) (lf 9002956961756329164850) (lf 6789122479188201341064)) (node (lf 16711688377) (lf 8264979098121896673304) (lf 16711688377) (lf 16711688377)) (node (lf 51133398294557) (lf 8265123242996786741326) (lf 51133398294557) (lf 51133398294557)) (node (lf 3195149) (lf 1098986069003329604) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 9003001974662858768392) (lf 4765048839)) (node (lf 4362346513) (lf 1008919577168183374) (lf 1099005860212703312) (lf 4362346513)) (node (lf 12027736550504854511682) (lf 8265096193911231774748) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621361843598311524) (lf 1099000913752653832) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1155205) (lf 3424633) (lf 846758099175309332) (lf 1155205)) (node (lf 32438747488267) (lf 702640714223419408) (lf 32438747488267) (lf 32438747488267)) (node (lf 53331750412305) (lf 1117010366607327318) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986667575) (lf 1004400584444756004) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 837759151089598488) (lf 8560280132286187012132) (lf 10537312403)) (node (lf 16443220153) (lf 981863891120898064) (lf 16443220153) (lf 16443220153)) (node (lf 47834326425623) (lf 8043708259921224646714) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105567) (lf 122607492530226) (lf 2105567) (lf 2105567))) (node (node (lf 1286173) (lf 963877534318641198) (lf 9002920936257845018680) (lf 1286173)) (node (lf 94905178124558541550600218) (lf 9150512885654113337368) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 9150593983432754987092) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 990902975072010314) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1188963496839159812) (lf 3342673) (lf 7231952416195958210572) (lf 1188963496839159812)) (node (lf 417827) (lf 981902379597906006) (lf 417827) (lf 417827)) (node (lf 15637995657) (lf 85770229383196) (lf 15637995657) (lf 15637995657)) (node (lf 7449927759) (lf 882810539720867852) (lf 7449927759) (lf 7449927759))) (node (node (lf 13892706439) (lf 3441023) (lf 945837291111841812) (lf 13892706439)) (node (lf 1548429) (lf 6862972500923845558288) (lf 1548429) (lf 1548429)) (node (lf 102158438020456222074355730) (lf 837765195719196718) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 113643749955258445950943288) (lf 945860936114782244) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3691175955) (lf 107213659275292) (lf 8117477210822571278374) (lf 3691175955)) (node (lf 31339772796951) (lf 8043483061248158040088) (lf 31339772796951) (lf 31339772796951)) (node (lf 16711950549) (lf 927847083871420480) (lf 16711950549) (lf 16711950549)) (node (lf 8658067553) (lf 1098983324787834936) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663780156267462668) (lf 954870335600754742) (lf 9002920938456868274236) (lf 85837127663780156267462668)) (node (lf 12953559227) (lf 1008889887736987672) (lf 12953559227) (lf 12953559227)) (node (lf 12987084341976450596896) (lf 1117012562677792858) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3326245) (lf 1004423677276291154) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p41017 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe5293dc0f924f50d16143834485db0a141764475888211d228ac4450a2910b620d842c885f106c217442b883610aa2d9c5eb0b6516be2f585ae8b5b17ac2d645b18bd616c2303c5e90c0d4cde2209366a63f111498f46298c524cda953c41f254d1e9614187a4a707069c9c0c8ad0fb323843ec431b856a0aec327831aa6ff0c5c07e80f5012d1fae3f5822ea6fb00ec227537b82b24de6978844ea6ef20a444bc8b3112d209e4708826a6eb0b9c1f553738d9a4dc6227936f90aa235a85fc12b267942e685c90bea6db09a4218536b8fa2235a9b4c6510c961c6a9b3c0730ca611d29b2c0fd01f200a2227c437089d4d8e310801f057145e62f0878d0bf542f63c685c5029e4d2c96593608a27111428950b9a17242f42969178a173149429090b8a6c309541fb935f838607ea9aec525245948be2968525245d4d6e3c285e526aa13c444d889d11f623bc45488930bf6087c2b353598f0a17149a5935784ae22d40fd87e790961f9a9aac1c90e5213c42cd5313a626451c857851f229117fe2f085fea6a7107c0c48390a6a3095c2e2934f8bc21e142fd86fd269b22b446fc8e111bd4d2e2f082570b8a17ea9a4d349171a0e7c5c5534987460e8464a534792aa0e8c4dc50239b1636542788d9aa02b408c9a381f303ea40529a3d02903de407a9a2c64b0cd5408e811901b03e2411a9a1c0670082025a9a0c12310994cfe88792350a46498a99ec4370076055c978844ea67732fc60d83f7195d144e35b8512a6634cc45cd5183839a033c10850bfa17e460c291917aa1cb3b4c80485231f81422e872920d0a4647d2289c1430a25418e84590630a46421a99cc4430c554cde310801f05750fbe20e83eea66b08c411d81bea667010c0338096902720f44095331997e0e74650532f8472091c0df532d82721452995c019003e025a994d31d26414c9e0208173264b007404b53238bda17a42c5532180ce0aea98fc5eb0bda143a98ec6510c9e1dda98dc2e707d90cbe13f832ea63309940df5317864a342298ac4450272144a989d3132166146c85a53138a52148c8ad5311888a144a987c63f00ae197c03e88c50f73229c3dc530da436488c25d922aa6170a0c32582b687e310741f85309839e085a983c26701aa047a18ec42106394c1620d826908554c0e317865ea603043c97fcae515d60c8c57b52fd86324bee342862a889710dc22544338f2610ca97cc62f089d4066089811520314bde3be874090d310ec339886925eb09f405482e490ab229c42a47d1914e1f42979c43703e2114495b92f190ae1f4e41e87d2a0b7416c82f8521209d4bbe30f8730a4ff194c93f52ed8eca1d9c23284d2a5d7106c3c98275085d4ba63c98606a5cf1e4c13a8430a5cb03d408f52e38f0210a2970c5e10f12138c2fe52df84e210c2964c80b0fe921be09187ca903311042f785ed08e91eb613992c88f5702a4171412391ce206208ec123046a0472110c5e1112222543d687ab115221bc2fe822109954b760a18516870b105c1c252db8062113403c92d98f66213a96bc03108994b56220806d020211d295fc4410bde4afc79652d3871249fa968c029030e0d041ca481591f62052967c2370492046a966c5e10bfa07e4965c8ab0fc323bc3f052c981ea048215cc283057149fe141927ea58f106c3c883b508654b1620d84328e231c4433552c384e2048a960c1c50b39135e2f7810109ad4afe0398474a57b1cac28085aea577211c458c8b311614ae62f5841d0e5e1dda10dc2710231086610c823104354ade29692b582560562959c64300be118a958c0b70c46188417681d300514abe14792ad80f64aae3fb87b391d21eca954c89111f61f52146c27905190a4613c8290a54f1bbc0ca839490c7218c473884c852300d414844518c6600ec2968450a54b1494951c12d02b14a8631a8290a53f095c11785fb0fd223ec454529d82b24a6e3fd87cf91921f3a94cc59d252f08bc44e88ef0fd54a560be86db03561c14949c7db1166238a948c23504660c743b5839691a7105c0bd86dd070e1c1441288fb11b91e9632582c7071601bc15d479d8c5a1ecc3dc879d0f4a234c46286cd0c26197a865d29121ca0d8c865529186d20d6c86b52898c561a243548776800f001c0029288a51f04d4099824c89af1a1c26b528d88420c6a945c5ef0d0e136a944c69d065d20262f784d68f531ea4404485f914e217a42cc8e710c51e663cc8858a50f001c00086410539202e473880a910b216c43246cb917e234436547a18f422212004c0090002230631f846091071e7446046cb8cbe184c365481f8f42207a42dc79d10b5219e43388db110521a624b88691021200e4748802862f108418b48698f4a21a2406c80311d22032400c8e710014a1640e880f91b6203a941c6410cbd1f2645788cf0f914a060c781930051061e0c8818d005106160c38185005110c620d8430a4ff01cc15d527d906623ec475527b8ec21d74174831aa4f308cc11d8216a4ef1d7c3ae84410886136a93ac283003e188415e5273846a08f410b428f84f20a3a938c7610eb2073c1f749d9a4da291c497832513b149b693689e906422522937c323064e2bfa936c323064e248a935c06b00de0932585c323064e2c2a810d26b204200ac0179060a04349ac8108035202949ae01680330072405a934c2630851) (ReplayFast.packedGroup 6 0x5166a1c81faa8af1324438c871115d51560708409261105860e581610425514e0708210a8a3170c12e944fa70a4d243a0544d90561d5a9dcc77f2771512e9b2831ca893111422185aca88f040418e54458dbe0e12a21c49f03b216c2a20c49b0eb21d742d8943f847a2022a1ec3b3258a50ae3ad875d285550ee9e081fca8731f9441c53c383861c949e181fca86f18bc2265435a7821d02a19c2e9251950c620a88330f4e0f740ba832d072950be11e85b0a85b220c30e542985420c6418b876b285150ae150831d2853090c1cb53f18fa22042200c40127e14e2e080938aa84f113406294258f8e215aa11c85708995086441884ea83f01dc14b865705b1507623284d2a8374d249c2540b84ae053ca05934aa83307442e78216a82f076c1f75415913a22aaa09c7e5108d4f769ee844ea823195c03b8488a7e34fcc1738431046208d49f8479f846a10c20bcc891115217fa0bbc17902ee0cbc40f879ea7db070c9f6540f8396073401453ed87f64fb2a06c1d1042d502e9c081aca8131b9c3bb54078d021322a02c6b10eed500e32f940191061fda9ffc75d06394ff642393fb916217fa9fcc7970fea0a3a9fbc1c307ee07f29e6c3fb27994fd62e3877f0bf94fce17387590eba0fc411e93c4a7e34f143b283f0a7df070c9f6c72507bd4fae3a188d510814fa645c88950ad14e7e0718227273d4eae0e893aaa7cf17fc9c081aa82db03740b68212a6ab1e249aa92e0a7cb01dc14b82d4a7c718dc9f0c03d27bf112414793dd8ffe215a9edc243037d4e46214939103554f660c38396a7af03bc26553d58e5e16ca9e9c26f078e4b129e8c14f034d4f3e0c18568a79b1c942e3877f26a909b6047826d02314f2e0c48394a7931cb40e9834307e54f1e07a93c585ce4a329e1c74327831f9c47b53bf81ea4c1a9dec189072d4eee03382b8a7734d542fe53b78cee13229dac52524494ece0e285c127631c8c2ce53af88fa04829d6c83d11e94eae24d85b0a753127405e534784d64d1a9d3c1db0e5e16c29d2c46509a94e8e0a781faa743036408f539f87be0b74946539d81ee047a9cdc0f525194e6696581fca72f4aec2fe539584e6181a9c9c39b03554e463ed8846a71f071439184f10b354e362969144a7171a1c94653898f42214a9c3c7230b354dd646a88bca6b74e149aac743269323544554433883610ca9a3c5d90c0d204e40987f0a66322dc45453298f4e22a298dc26925894bf6031806504994be611788baa5e7006c04b52e98c664dca971c72311c14b6e2e39384a5af20ec45a52d1883e4b4294fc5e1253d0c6e141831aa59b1b6c9ad52c188424bf295fc28326514ade12b92cca54310dc96d5291805e4aba365c62d0d9517ee3c285fa91a70e844695269883a4dd2481c5e326a9240601892f890d302a443448ffa68e272a47ec421263523ee9a4933091f317a497448ef88264b8a476c5ed257d23a621b92d691cf00ec97947ab8ce61eaa470c5e32581236e11b9290918310e446048cf80724a82459c635051d229e01d92b6914318c4147428b84f20a2a172c27d05c90b8e13e82e28bfb17842fe445f8872117a231c43908c50e1e20b8386853f09ec14f429b84f60a6a14ec27b05390a6613d8298892f10ec24b430f88320c3a170c27d05c10cc613f83309097104c9344429882610a2226c4370899112621b844889f710f427d44618872118227bc43d09ed13fe21e84fe89f310f427c459d8bc61672264c5e709911fa642587e89093212c424483b909620ea415c84b10551f7642587dc845f22cc11747e591661f92439c8b310e520f645988a08fb722cc3ed400f907a003a3ffc83d0ffd1f1e41e87c68f7720f43dd4823907a208a3d1c8a70f4521f6453887c8f8b229c3e24887914e221a030c8cf00c1233646788cc90e3233c438488d91c2223244ac8e11129235647788ec913b23bc44e483591de20d245bc8fb116d1e9e47d87a6913723ec44d489191f62242436c8fb10d920ce47d8832904b23ec41248c991922352452c8c9114920c6464883090f3236c43c481791b6205a3e0c8db0f8121de4748876905f23a441747f391ce1fca3cbc8e70f2d220647388808eaf240c3ab48bd91fa1d5a45dc9010ead22e647f8756916f23e43ab461d917218723f9c8b70c391fc645e861c8fdf22ec30e422f8fe208ba3f6c7ef045d1fa63f9822e8f5f1fb411747a78fd208ba030c7af00c1003e3d3800e8f471e8c007479f8f3e003a3cdc79b001d1e5e3cb800e87b710541ed43dd882a0f721efc41507bd166e2f1859a8ac717942b145678bca159a2b2c5e50ac915a62f285688997179c26544958876125224cc43b0931124e21d849289fb10f427e53858bc217ea2fbc5e10bed17e62f085f8a2f3098c8bc533385824cca219c27508654c861419320a6cf0a1499c532d888a4cb2969c65325a54b8613092e0a5eb19cc97a52e584e24b9296ec6b725b9114621b8450a56710e495952bd8bd64af218cc42106310c7e210831e89b717bc26d45ab8bd616aa250c443094113562f784d489a717bc26944d98bde13621c9c41f07250e5e20f83968733107c1cc450f888a143a1f9c41d07e50fb620e83ec87d710741f542bb85060aea15bc283056d0af614182bc8a2f111428b4511888a144215ac283056915c62f685708723107c1c84395883e)) (q (ReplayFast.packedGroup 6 0xb241618f7f2ae218d424095772ae638e2abbd571005e12047bf86351cd2107c210864b057a013c14787fd0f72215403d88e92aed55c67bf8e69083e108432582bd009e4c2c16482c32ae2120477455719c4a18ccab7844d10ae1eec03d81151df53dfe24095709ea33dfc1ac8f50aaeb1074210955eaae355c4734841f0842192c15e801b26160b1c16482c3083a38e47b58fbd06b23d5c1b58f83084a557c20e841b01b255d458e9577822a3ea2abac41d08420f441768f3caae355c431b841f1cd2108498582c3059255ceab794e2aae3107c734842126160b0c785841f1cd2108498582c306b23b74ab8836b1dc955c620f8e6908424c2c16482c31c4a3c8477782c71dc210743b98249046e106c21284d91df6048408a8b1d16560f4425d8ed92a3a3bcaab7c03d00623892ab6c12d2ad7107420f94eb068a1ab480354efa9de0dd2ab4c41f08424c2c16482c31e423bbc7128ea91e1600c40d095370f6e1f3cab381570a32148ca778efeaacf04ac0968edd29d63bfaab2d2d9089d558e04e809f1e7a54747d155618062113c96c807aaabf0bb41804f73822a3dcaaaec1992679556e339881325e955660188857109e1eec441807d07424c0a760c07b00fe015c0d08ec0aaaf0b04a625555aaaa18c43178ee8aaab3edc31b8f06aaa7209c3d7555183e60562aa7c37906e2553620e841f2a9704dc1a2554982fa51d4aa3d293034d551619383251a01550e7908eef0c7e19743498efaaa8306dca9fc20b02e554f6291852d1dfe53b4785553b91921b32a9cc52d217d54b601e952d051d54de02b807caa6b00e40d094a8aa671aac09c8545262154c628c844eaa5f0b14a62552d8fee54ae44194d2aa1b107420f8421056a0adc00e950caa53015ca93c1a100f9549605782ecaa47027406255219e42107c21086390c7e0af40338e3eaa3f1ff442a88e8aa3b1074210951b81760bb2a8cc8971175545e01788a0a85b50b432f5515a8021972a89c7d102b15446017802d1d514fee9fd88289fdb12ec7f8858d1fd9543e7f881f11d91543630f8344a80718c4a0188a0aa0f179c077822ea9cb2ad41cf8ab8a53704ac94d4f2b8f461ff2793c7730492136474e8e851d1612ec3498b429e43107c2108ed58ca601cc15e4ead8072068494d4e69aa0e3c847568ed51e4e00d42598e689e4f3caca838f21096612947348f27013e53943fe87c52a17044c06255098ffe0a3aa83cead1daa541631b9503807a538a22fc63f08bd54060548673093153fe34c8330a9fb1ff414754fb90aa113aa7cc099019153de41494f58fb6069aa79c7fd0f8a0322a78c41f0842106c67a83a1174153be38794ed8d561b5aa75c41d083e53a60a186b706895396756828b1da94dae1458f1da9ca031278cc003000a0b9494283309e23368c1d08d2e9d5b0bf414994e91e223ab417d8f1c9e2b1a740958f15065e208409187d111a2055c1d186cc9e2b0e7c1ce815726d61b32756cf191d5a39a411b823f08360fd40f7842504223032788d4e91d5a39a411b823f06b60d2478e82111e2a07bc78e8293083a0bc478883d1181553a61b38f1d06c23c6421283671e3a0d5478a8293083a106c65283d105e23c42a73c09d019153963e087f8a9c70a3ca70c7fd29bf21542265377a6ee5252a6ec1f102b14a6e0ab929b1141536e31f805708c5536601c94d782ae535694d828ea9a718fc98154d18ad64c52a67c6a5026213eaa66c28f0d9a23243fd54cb8d3a1b32a64d3770ad1531e355932ca98b107c21094c380ce0ad2a60c4150e4a22daa5fc825107d52f61428283063152ee2858570a80b1ad4a0254b98e4a1d0aa5bc33d028a1aac1ba543380524d94a1954b580720a2aa59c31d054a18aaa58c2351011501e0779406a8af098407494570bfd52be06b8267042d52b6137842aa95700bc31a94a980fa4aac14754a780aa00c403e92d90895529636d817d0f0a09740d387d50fb6224447185690e0a528e22b94a18cae1222a4fc1db0e5e16baa27c77f289d03ce07880f3005152760e1872507b923e613a88f8a9371dfc2dc85fca933103c218549788a61562a4ac6df03060e1aa45c3c92915524e2e381fca92305f436d8566906f209c41b548f865a1aec1bb548d8b8e3362a45c79125894f0e1fd93c28ea722b445788df119a1c143a98696905720ac45a5489881610aaa43c18700520cd41ca5485881610c2a41c33907dd4b9606c92e48dff1b741d086fea733095c0e285bb27324e12a39c3a128e552061d0817b0dba0e1aa3fc2570b8a1b149a74d5f8e4a1c8c6af547d832a15c2a3dc5b9170d51e639193b8a8ef09740d554758db61c02a39c17b28d951c60e58210827b050409e824ca8df05bc108546d8f0a4f9e12e93e6a8d71c943918d6aa8d30ef40df488f839e101c108488b8a5e222c447889b0fba166c11281a4a8cf36c426f8b509b93370426f8b6082db30142dc8bf682c3176c0b6816100512d165a28e0116d6137c6e44b45968a138c2708dc4968b2d9c26e8b44a8cb1a1c08084d8a75303ec9d440dd81ba05ac10c544583065112a31c83510814ca607e82ad06391f8e2f0817d265217fa0d1c1c3082a094c3f181f7020e043c3d787d903451f8e3f187df0fb21e9c08481a2a8c3015414f54478d0e511aa2fc31704860e62a2ec7230e85516e0d587db1051) (q (ReplayFast.packedGroup 6 0x3b64a758eff0a421a6c00295671d520d2c1a88ee11dca3b0442988c91c9d3b067608efe9c9f393c3664e6d85fa39b41a48e749df7200414e4e6d869e0bc473680090842106c73c8305084a0a4c6434e958f9e214c2284e6983424cf2307cd7f0c1e18cc77482fd1cfd183e6bf94eb083a107c74a8e690d5a0d141ab8359024a3bfc3078ea89cd33c2c17e8ea28c1f148c01d862f0c1e002413d86ad06a60d5c7728f071cca2d0c76c8e690f9612b477980a90f2e015402f8e2508fe3bba734c15903e639a47814e959dd20d5c7de4d7f851235fcaaa86370c6a3ef41a683590d5a3dac75d80391d2252d43fe87d11df6146474a4efb82ae06842438e389aff540c6bf4ec980aa52a2760c521089d3a5638786d69d230494ab64e8b87f6346a734c70f1c63152436b4d7f9c6239fc75d8d7f16863cf26bfc00900720a3c3fa880b1afd38c67188e7f051a1fd44058b431e7a00246bfc27b060a1eac6bf4e31807a38c446cd50911b138c601e835929d638c474a8ea31c6b14849ef4e31826e0d64a758e311c6a4f8272ec03d27ba22ca727c0090842106c212830529e205a46804e35808e146471a90070a3655048074e358a32011c29085272a823ff2718c047007a0d4409b835929d60a3c71a87fb106238c49f085191cba14842938f911c9e3ff272ed3e10a3200f414787fb1062011c8038f9b0a36403c727c20b02e6066421283a89c630d2caa68699065a3d4471886cc9c6b1bc401e841f06960d6414494eb00120a5c20d828f0ffa1ee442a844f1c6238d402a807d03320b4447d4e359c9e148472e4e31869653ac1968f510a423dda715c6fb0d993886291844e9aff12b47d14d0d884a32f25a1c41d08425492434c02f051e1fd43fe87f70f321ee4441863f00ae197403d84e108c1198671888c6858715e436b40099c6a12cc00440458c7e3912004ce3510d20b0c7348f210ee6092411b84210836129426c811f00123a147488e8b1e4e1a4c25d8d7f06423432004c249046e38d408f84a5095e388400488690c6239a4790841f084249d4141823f168601dc033952f008a548414787f50ffa1fdc42c87c5110638ac05e80290cc20274a9194e702263f1c7eb950f0ce604e424c8fed092d19864348f471e6e044c34986609c5738d42578e21083a108417a82ed0132031406481131d812d0e71a8249046e047c2528e21001221a43188e691e4210742108b43021e0a3c3fe87c52a460314715809905d93b067f881f51f1538ae710800910d218c47348f211cda3d047158f4700ae04449574e9d8fd22264a484e57818a392e0898fa89c6b388400488690c6239a47908e351f3a18fc14787f711063ea4722c6930cb938d6710800910d218c4147800910d218c4a704e21801221a43188e2110c238c63ff828c9c4339a44348009005e548401a803d00023c847188f9d1cfe12b47d18e211f5138c67348869001200bca90803500023c8425984a51d0a3a447458e2189761182434c86900120b0c01e80351d823eda434c2c300120a2c3fe8e3110aa3a7471084b310d138c61618e351e96027400480351c6138d621082c30012107417682f701323a7401a828b1c631ff43e280c502263fda710c00905120b0c259955490d311347db400990d20b0c7348f211c423c1c777863f1c62392c256862f1de63bec25d80090d261e6445f865c9c6321a47108e691e423bbc1618f070ee6092411b8e65006e38d47744e219cd2555c7108e311c7f38fc018802b1cfd38fe71c80371c3538c6734955705863c8425292cf1c62395c5a18e1a9c630b0c7348f21005638fa710c4b31cd2555c71048699c6221a472282931c9712cc7744661883e106c3308b35073e2c5a722c86905263b2271fce91022a3c9a5a1c2490ee6136471f8e4b1c8a1a4c08984bb16853b2671882c31cd23c843b98249046e3c1c7778ee91cca38d625284d91df63bcc25d8e2d823e1a4c0898b4290d338c41618e691e42107420f8421056a013c00d82ed10d23c1c7778ed91dd212cc732809d094a3bec77984bb0ce62304442c885092d21a643482fd083a1084734841f056a006c17694c51c56092411b81191d9121a617e8e692a1a53147908249046e046417d8ec91c7e38e47168e35094a21a2764c42108363b2498081151d2121a61e88e4b1c8a12ec4344ec98842106c97f4ec189663a723dfc7bf0f6601ea718c447058639a471895572aaa3c1c226884f1106555caa14ba1864a0c9c5d04e319cd2111c710c2c31e421222161ce69083e108498582c30c960b2416382bd009e3dfc7108e251dc23aa4a8881a100fa1eec42b84811dd21144ab44e219efe39a420f842126160b241618e211d8218dc1458e3109023aea718ce691efe107c210930b1d8218d471886370c1e0b0c1648e2104f2192c15e801d009e1fd43fe8f731d9238e43cb84b3094a386c04f8e449ee71ee4a934e31883e108498582c7059238c47b992ab29693b0620f8e6908424c2c16182c91efe3884760828e9c4300e4a888e209d833dfc734841f08424c2c16487fd10aa3b047108039089a55c2764c12b025a55ac7164ec19cd23dfc3fe87b91ee6107c210930b0586544432582bd009e3c84a9a8ec1022a3b22ab9c12d02ad3dce20f842126160b0ca88864b057a013c1638f7300f555c62408e389eff107c73484212616) (ReplayFast.packedGroup 6 0x3e2473185190bda17ac7a38e6706da057475385110a423a5a7c4c5190a5a148c7538e971eff1aac98f4f478a3217b4144828f0ffa1ee47a38e6306de148c2898e969eef3ce473e862f1a82538c7334f73827214427a8c7d302b135061b083630692398c7538e73007614b434e812b089e213442b885302461f4c6a04f4b888a4b7279ccf390c5e113442b884f0ffe220c79b8f511cee0d6c7a54f518df63a9c1b48f4b851e399a7a0cf411d113d1e2f685ef033206dc70f953700fa3a2402a8f41a66e39aa79cc03d0076399c1b38e629e6f18bc2f685ef29a63a2499b92831cd53c9e3bf87469e4316e462e4f0b8e5e076c1f84f0787fa0fec5dc46a38d461c941984f0384de0f2c9624eff85060a041694ef38bc2170c36285fb269a1c025bfcb7f28f62e02777c3b7072d21be095869d02ae21bc1984edda842197209ec13d0a6e4c423f6c05f0539018603087ec910f2074443882090d719cc04e84992a1221aa76cc1ef25493b060f78ea9a53a0a3a751d401051d3a460cc858a9d0b027c062412f887a04bc04d87969cf306ec0d8824c9ceb07442d94e718c7e015c2304e6587120aea730c64128c1393e31f865e9c4b1f4c0ab4e1b8dde51f26bfc035005e40726b6c2eb03ae0faa402c29d0656205c4024d4191920cc44538c2b87f61b3a407cc2b101e001c690c6371a3b00f428c93de992b10a405087009857203c003860f1cfe0bfc75d94b51f063d5c75d812b007214643fe87d102b207cc7d8854906ed203e4078c2b192933f631a869d051e0cbc09187f4992b0bfc73f4245848a3cf2615c80f000e183c004803d0c6e0bfc7388e61025630ac73a837d051e1fd44008123065e184c14f805500be386c23e8e84988300841764c2ba7c614b41af8ea2903b04c440e4baf8c6e00f4147481d8d4a13f2407c007101e3e0c40e8e78973f0c143d54b43aa0e22ea40ec03d0c6e0a3c3fa8b431e72202c004827b060a1eac2568f88901f001c40795051cfd203e003860f2a0a3aec7ab836f06ee2d0c79e83d10256002420e8421060a52d464287f50786048ca7f86d68ed3003419840af8c6e00f422640a190922392003c60f1dd2399400380a1015d0a666b68d710b763102057cedd015e3aa47838ee106ca3c2c3b4869d0c663b941e88299000a04c477f8083083a106c39d8f03041614fc61b83fd1aad0a661e8869d0662207440782988ed3011c28c85210a4e3bfc7818139037254fa14cd2f5095a3bca057cee51dc23b7411b823f028e0ddc05781df042a1c4c2a48298874f0cc441187f0853300ec0958b431db21b5c1e886990d560cc477f88210a46544a057cee5015e3c1c004841d08420f4414c8305183d0a661e88ee1083a10840a78245173e0f046424245860a0022057cee5001210742108b431db20f4405786a51dfe0c1467e8c1f0a7a07cc78140af9dca04ac5a18ed907a200ec1988821103a1f44407815925ea07cc77984ab1e05028617f8e6481074dc4367405984f6028402c800e800f39940038083015e3bfc29185211d520dac78540af8106146476e800906fa0e6c14b841f084202bca7782f3175d02be28c839b00120a5c20f8421008e082409c817305e63b6418281b705a2320a041c2990a323b74004837d0736107420f841b1dca0dbc1b883a71dfe111409c86ab0a2a020c1228ed88107011c1cd8009052e1da411f841f08360a14a8e80af0b6200a4105842502e6325404182d0874f00241be86a502620cbc40d882f084a0e9a5d7ced905a60c1464142998de2146414c953d1d510a661cd8edd05320bfc1b8429996863b64004837d083a107c20d836b1dca09161e884251a35001e76e800906fa3994003860d0c663c2c5a18ed9048a0a645d78ea91c9e3bfc0988ec0975f04ac01d815710de0cba14ccb431db200241be841d083e106c1d182991a3509165a18ed9048a0a661e882ff1dc9091620e841f1a421b5468e40079dba00241be8e65083a107c20d82451d52001c0cc82991a4e34741d18baf06d63b941fc8d40975f3b74004837d008e0e6c78583710d3a1b3410488d102e6048c092832e85333b741228ea9000e0a647858baf0a723bfa5d7c69d00120df420f841b02620cbc4108123110e234427e86cf0d9a0e8c0b7854b18521704781429980120df42a28eff02623a42003cea900120df40038005001604c477f8539175e389422792d900f9001e754800906fa399400382991e163a44615429980120df434e8d7e800f00241be80012ade2ebc7488f0b000e206c401882f05320e9418284251db20bcc7724e918a8a3bfc352832f268211225d7c41f036e2eba615c41d083e106c6154e4f883a107c20d85451857349c5d78d1d06d6059477283f71855091676e8e6501b2399401d812b00120df4122803f267a393c74847a98f52215a748c1990736002414b80971cdb121c1694e4f809e01a47778643053e53ec40342458012051c1cd8297048a08dc20f8e25037e0b440d08b8a9aff0cbca7d88208c1f53ac6bf860f1cda3ba47328eff1c9e3c2c1ac834d06a63aa47708ee51d22148c5a18ed91e42002420e842108360c142128cfb18420fec6854f219d5200ec0ef937a9e0f2d0c76c4e4f9afe39b4774860f1cca53ac77f85210d362d0c76c8e4f1d8312d42568f031de602a4339858d09fa219c24c4e4f9686)))) (q (q (ReplayFast.packedGroup 6 0x36fc0c1949101d6543644a87aea9ff404c42b87d30a6617b42f5844525ba3d942f48f370bba3b440ef88a6a9a7404c319844f109a220434d881d09fa3d940968ed129a64034a7f853b03321d7c3b6839b0e3654262a59322a9ff3b441a58f7ca9cf05f412e877f27064e12a69d0130c66113c42688810d3613f40968ed1103a3d9442988c90d9e1cec1a88f98a75f01a440c5371909a112294ec0550f2d2ede2968521253a3b4229dcbb70a751f0e09581568a7714ec75085ed0bd61f0c8018f370a223dfc7688125202612d4806852b09663fb47dd47c38a763a8425a900d0a763a849b88fe50b1a1f0c28d84b31f751f0e9b88fe5049617a411c85eb0bde37546d58ff90976137c7e893af169514ee9b88fe50a761f0c80694d31f7600dc5db8f7f2006163474a851b29ce3b42a7dc37d1ec9539e7bf9003089621344408359103a3d925dbc583176d534e2a687c3201a02fc9b88fe5176e092c11c85eb0bde3fe47bf90030b1a3a5476881b708ee396c08d8fd12617044425d8b3e9d2b02fc11c82410bd6051c0f882130b1a147c62e47c3a9a61f0c76880331d2a146429e9003025a4abe98581569d2b00cc2f485eb0bba1f040ef930b02b51f0e5db85e90bd615547cd453b8f86403429d8e95176e17a42f58f9a9d2b14ec0b48bb68a77404c2f685eb1da200cca7894e71d2a111496e853b1eca3eec09592ae9d2b404c76894f10066400c0968e94a9cf3b4401994fb200653fc3e7885329cd53fe09694f1006617a42f5815329fb077c2ee54fba9e217b42f58511024a3a5625781571d2a3eeaa78c52d29a5539e22894d3895e3eea3e1d01326e23f9404f94e729e23b440f880c90f861f3ca6954e7806600dc76894e71f7553c6a7393710b6a53be05f84b6a9cf4dc480985432006114c28e8fe50b1a17ac2f78dab24eb49d47fc45438a863cdaa69c03303e214ac0ad5371a6e2400ca6994e19da2535629c8f36a9a712b475085ed0bd6110c9b8900325ba3d942f784a5095212847dd900d0042239c28b86ab20254dc69b884ad1d4152a62f485eb18ca376c2dd8de0a8fb1f14a7e547b8bd617bc9bdc0bb09414dc62f585ef094a12a47fc84a11f76403404c80370a36112c9a0c8570f8e542a985c7cf2603214c2254ff782222b5a6f5c5490bb92ede5db8ff71bd54abe7eb84509f17157c2ae84c509864be26f5cdeb049608e42f58f8b20064abc750930b1fca4c047e8847d1ff2046c72d8111158213c455e530b89522eda941d28317e54c066f58f8b20062f6c97fc4bb1ff12f6e2f585ef17b613c45eb52cf822212ec55d4f8b9f164abc7504f8b8bd64c7c2f785ed0a2200842508fe50876187c00e88191fa23cdc76886ab2026144c7b2827f024a17a45db85dd03be00cc04f81510f961f3c3cb885300ae11447c58e5aa55f12d45db529d9e6e400a941c4dd17e949d625d84771fa103b62f485ef17ca2f5c26e8be681d703ac0768796a01f1c6c2c540838a42020a5dbd00f201a17a42f58b7f176e08e4120927506ca085293ad00f06be2eda807d00f1da2404c80685e90bd62dfc5db816f06ba3cdc7cc90030e7614745f5500fa02640342f485eb16fe077c5db82390482051c10a834706b63d94784812b007218d4a6a8150a00f17b42f58f4a9ffb0e541cb833717f30aa43154bb7a01a17a42f58b7f0ebe1db45db871b20263df412385ed17f23ff45ff897117fa16f439d8be51f3205bc2069497179e4b741cf839517653ff62f485eb16fe08e412085b90b6e2fac0b780e104252fe680685e90bd62dfc3af876d176e1c6c8098f7d048e17b45f9896f17f22fdc2e1873b17c63e640b7840d292e2f3496e839f072a2ec25dbd00d0bd217ac5db8b7f96fe2ef65de8bf30b8e2fe25dec5bb0b822ffa5dbcf7d201a1d9c123875f047209043b68ffd1f3210bc10a8359072a0fbc2f58bb7179a2ef41fc8bf89ffb091c2f4876d0bd60d4c2068395176e2fcc5d88bcd17f20e7c2e18bf70daa2f8a5dbc5e90bd62edc5ff8bcf176616f41cf8be50daa2ff25dbc5b90b6e2f545db8beb073e1b540b64ff78a3212bc7dd854b0a661524768900320263fc60968fed8c664cf27ebce2510ad3ec67a585589f17120c7dd4deb9bd63e2a7d4c36d1e113e6e0b285dc9bd73fe42f485ed0bde3e6c6f58db71be2138406c8b549f3717b42f78fa91f6236e47cd84df16ad2fc62f485ed0bde2f645f784dd17e13f1e2f685eb0b72171c63347c18a5a148c8098f7f20051ed603c80c30f821ed27cdc24b04723e6a7d8c24b0bda08e42f784dd09c63e6c59e4fa9849617a42f682390bde36dc6f884e116aa3e6e048811a9bd73fe46f584b520193e4602a92a09bd737ac2f685b71f22160c6e84f918bda17bc26e85831b5137ae2f485ed0bd617bc6f48deb09ba36d27c5c5ef0bda2f642f48bef17e213747fc4f778272145a79cc5ed0bd60494096812b1d2e39cc35b85169e6f17b42f58f729a833a8479c8e7d0c5e091c3af82390eda3cdc01e80310076399c70f8e631a8206dc1b683551cee10bc38d83951e8f0a4c47d4f379d423ce473e862f1eee39dc7a3844f10ae213c3e987ff11060a3c79b8e670de21bec753836d06ae398c739812b267a05640cc81f32646152474d4f479d4218bc3af876d0a323e247318f4726461bc438d8f3706da231ca848e669e8f) (q (ReplayFast.packedGroup 6 0x317427ccc6f0b8631d204dc05901363b3c27c8ec68a7700d417a886b1d6113e604f851909f2220429d8eab0c6200d414887fd0f8a2154064844f03ea3afc75c854106a63b342638eb28a7713e4440851906ae3acc26385371d9913e604f87bd0fea0a4475583691d7207d406480370a9a3afa148c6310521131e2c6881c88bb0db477b40a58b1a2134440881d06b23b7a04dc55729dd016604d84c70a9211747dd80591d4200dc04d85190896026c26384f90a6e400c8068ed110ae1f4c05244f98136154426340a788963d4442b40a580b23a8422e8fbb006e026c28c81f1254501667fc845d1f76131c04d85511da200ec2a4900d0a32112c426888110b214dc801812d00b212b47f2858d097613f430c849280b319bc2f785ed1fa24cdc799827b10a62294426888110b2215c29d84f902fa11747dd84c701361544768803b0a92403429b9003025a10dc28c8e190bbe13f430c86a10d3e15a444c889700b23f94249849901d612f405388bb0fd217cc12885ca80b317bc2f693371e6609ec29d84f902fa11747dd84c701361544768803b0a6e400c09684371c32177ca3d8f4d08fa016472d819f00aa1fa4052800e8cdf026c2638549201a14dca7f900289f313e49f744ab84ba1fa425544f988ba3eec263809b0aa23b4401d8549201a14dc801812d0a32163427c87a1260113d628c844a88bb114c04dc4c701363eec7bf9003049608e42f7848308ee396c7fc8fd108ba403425884a31d42046c7f284f3822212ec5db8b3a88bb026c7dd84b30b6a026c7dd8ff9098e120c72d845d1f323dfc801824b0bda08e412085eb1d42085c08d811103ea2b6456d84f115ad1176263845d06d63b4222ec09b1f76131c29d81990bd217b4241858b1cb61c4c0d08f7c8137026ca828f088137131c04d87c12a25026e263845d013600ec01e8fa91da1117626386371e120d8c263853b048e1d7c11c876d1efa11747b2839506da0da47688f99085e068472d84251a4e32d41be82c11e6511761ab84c68137131c7bf9003013604b40988ed106b23d9204dc44f109a13d45398fd1098e17a42f6853b0332162c38988811efe400c21e85eb0bde11746d58a6f1b9a13f4075845b0d421e5c04d84f3014a029ca6944f3898e3dfc80185eb0bda37342ae853b02fa17bc6d5825d1c32177c3f48ff9095712fc2f98756813714ec2f585ed1b9a05f412e8e190ebe08e42ef900d01361fa445a9179258a361a04dc09b014e3a842558fe488bb113c42684f514e63f442638f7f20061174a7084f525fe14ec12e88810f32131c7bf9003087a38642ef8fe528f63d3413e80eb09e613ec30984630cde1a8402e92988cdf17b42dc8dd289e710f493a445d889e213427a8a731fa2131c7bf9003087a17ac2f78a511ff211743cb80992026131c7bf90030b1a027c80684b51d4111762638f7f200617bc2f68da90aba13cc29d817d14a2097421e8e190bbe016c22e87f329c21fa411788b5114619bc2c693850efe36ca337c7271c32177c7f2859d28f617cc7a6866f117553862c894e12019534ea698fe4a9f7017c321846094e7131c2f485ed0a7606642c587131efa091c3b685ef266e11f479983971cb63fe40d080552ac23b4426f835929f634d227ac4c70bd217b429d81990b161c4c7be8f7f200610f42f585ef1baa373c6d68a7309ea49d47e8933708fa396c66981a105ae544e1b68ed0a4eb17ac2f7845b0f2e0264247901389423f92263c4c71f7612cc2638fbb0906404a62ac5eb0bde12ec2c68c54a027131c7dd9013094a3f92809d013098e49d47dd54f18a224c7c00e861f1031404e2638fbb2026396c750824b047217bc7fc811b0222114c59d5013a026544c768852b29e24032a89d013049608e42a190030a3a4034258847709063a847fc811b1fa2396c0888bb70976128c7f24bb78bda17ac2f78b3d09e22cfa263d013098e14645db44c7898e00ec01e8ed11e12544c1b08f7caa27404c263803b1da25354801869b006e3a8400286330a7606643af876d07361c6ca84900d0892213444084fd29ff16349f7c4ad1fc9131e8098633089e214c46493ef0d36131c36654e18b2e53faa69d47b1e99131e29d901327de53840a384ef29a6111c0cc86f12646131c2ac551184ba1e149c288e1a69a1c12263c5b50a761a6c319844f109a220409684fb0db605f442988c910ae1ffc3e98859024610dc70c85df254a1b3c12881c50e461dec2638705073606841d083a31cb60a3c197847d1e123d947fc8fd111c253fe2548fe491c31d7c2f482390bde12ec470929f1afa0d3c21748e18146016c24b861b001d131e0e288e311ba20f411788b711c2028c263866d092d538680993ef0d36534c319844f10a6232442b87c70a76066476894ff0de21b3ca709509201953fe80993ef29f31a6c97454e18bd617bc2c685c11fca12b425094f91d414fbea6990130c66113c42988c9109a048c42b853b1c3217b42ef85eb2006111496e8f6529c2227e34e87d30c6610dc453812b0d9e1b3412881c50d460cc419785c10b360fec0bd889f1146209c41d87e9290201649f754d3a02618cc22788531192215c3e9884d024610dc29d8e190bda17aca699003088a4b747b2827f0d3a53fc80694d51da2229c09586cd04a20794197950f0b8e1b3aa87c5e90bda177c2f585ef1bd2) (ReplayFast.packedGroup 6 0x2645378ad914a23b6c7a48f3f06ce50dc5398f3a95b302fc02c824b0bd208e412085eb006e3bb47da8fab023e0d9c089869316be2d9410b85bb15bd29462f585ef0942026425284a900b2294477e8ff51f560d9ca1b8f8f14e7215c3e38a7294a31294254805915b22944a1b4ad9817e08e41208eed1f6a0d9c7c2821703ea044c05f8059049608e408f869315bd29ce0fa80c894df3ac47658ebf0c5e00dc2268a5190ae1f1c08995228a7b14f47bf47efa8424c0a3e0c3551ecd164e02a929088bb37f42dd8e02818700d402c8631013617ac2f782910ffa1f1442a84a50942113404c950b1f55026e04d80c308ba152c257803500b218c424c82910ffa215422685931f5d1b2e22788570ffe0a4222ec09b0186117401b854b093212bc7d780590b2702fc12582391f56047c34985928cdb3ebc2418e508b27044c2b1c5ed0bd6158a22ec09b018612bc02c845d0c5a12642c98fa71f5e3bb4451843b0d360d9c7c282f11e7e09f4aad83d10f81164e2c980590c5a12647808ef70a42027c22793411df9164e02c862d0ee21d9c125875f047209041b382f108624a341f886cb0b261fbc227866d10ae1f1c06281131f1d1fbe02c862d093202fc12582390a423f74728844d036e11f408f8fef109a4ccc7e587991e5e1c9e25d94fa8cdb01643168499089e215c42987c71192031433681130d363fba365c09f013a3d12336c0c5019230ac36783fd0be7356c1928cfa88bb026c06180590cda17cc22e8fea8be717cc336c4af1dda0db47e045f3813e0164317845d1ff64d04226445d8c5e17cc22e45938c5e043ca134591817e092c2f682390bd63f6408f81130ac5163e32080550539158e5a78b5f09e22d5a22ec5e90bd615542ee81df0192027c22e44998a7e3cda0f6c6410c7e05fe76b93371de104be0dc950881873b1c0618ecb09763b2c05f8059049608e42f78e2c8187026c06184af1d7d030e7618059018618bc01b844d109e220c27985ef0bda4cdc757865f0de211f49918ecb1c4606640888f90818700dc02c862f0a32113c427888309e63914765409b817e01642f682390482177c2f7809b025e3b3c7638e0904263b4c21d809f0c5a07b475f80370a4e113c4268857109e200442c87bb0f8e220c27985630932186c33686710b1e3b0c99b847d1d5e388c02a80c30f2e4c0c03e829f02fe1bcc37d86f914a2069a2c7ced31d9e3afc293862d006e113c4268859013e02fc11c82410426158c24a84bb1d95158e27985270c5a00dc2278853119221343cc843b1c1217b42ef85eb0b1a164c766844525ba3acc13f869d29961bcc37c87f30cda123445d88970b1e158c2b3805d08c1163e2f485ed0bde36dc2dd8c5289e717b42f786410c7e3abc99b8ec283db01640f68ecd0b1a3b2c05f824b047217ac2f7847709063b0c711811b261507b621f809f087617b42f592dd0a6a3acc98f851104fe187c092801d090620647118ec31d9600ac25d80570f36216c738412f813602fc12585e9047217ac2f784f329de150c0f6854f08ee120c08d812f1fde3f2c72884bb02222cec5a085b7167d04be04d84f329de07b4097851d1ff602fc125823908ee120c7ea811b1cbe12ae25d8111176d04be04d84f329de07b42c684ab0a9e02fc02c824b0ebe17a42f682390bbe1db42f585ef1bb237546e68dab14de1c6c1cd81b917c6120c23b825d02fa046c0d38b4b0fb2137c07488ad1ff63f2470a8e4d0f5e17fc22d802b025e1ce436544ab89e6026ca7781ed0de2150c05f8059049617a42f682390bd617bc2a7858b037206dc23b811b0956402472f8ffb1faa163498544ab8bd617bc37d8f791eea3dbc28e858d097636aa0f6c0591fd607b4255858f0df63dc40dc854f264512ae7f585431fba147470980bf04961d7c2f485ed0472177c3b685eb0bde1c6c2a781b91fb211dc2418fc51c92046c0888b3b157a2d345a58b49098205f439385910aba12aa2c7cfeb0a863f7428e80bf049617a42f682390bde153c2c58ddf1fb206dc08d946683db150c7ee8feb0d360164316851d087a04342a781ed0fde217c3dc8fd91c2602fc12585e90bda08e42ef85eb090611dc724811b1f8a00ac0888b4900ae39c42af855d098201e45a68b4b0b22163c25541ed84f209fc77b83551eb904362f685ef0c8218fc79493371f89030e01b81ed021a030a264c873099129463ee8756914717b42f786410c7e21ae79193371f411f061aa8f588f4317b42f78f35266e3f522fac5ed0bd63dda279c4f308a653ba279cf371ffe3f8405f824b047217bc2fa8fb51fea120c23b811b09e517d605f8447096d15062f685ef0c8218fc29dcf31266e3f3a04dc059013614ec2a094ee8be71f1ca114541817e3dfc12585e90bda08e42ef85ef090611dc08d87a11c263f747f08fd91c923f142a081110b22163c3e08b4d16762d242f985f5097e13042ae855f25f11f062f485ed09e216dc5aa47a1817e092c11c8483023611dc7bf85ef0f423ffc7fa84f39caa13cc7e747a1817e092c11c8483023611dc7bf85e90bde15042c68fef1ca23f2c08884bb167616dc5a04541817e08e412087a106d6085c2a047a18bd217ac3d08dd50b8e376a3d0c5e90bd619be2e285c91bf514ee7bf80bf047209047678ec704263b342c6854103ea3ae417d8eab0c6214ea2a0c5e90bd6))) (q (ReplayFast.packedGroup 6 0x34e601d844f109a220409185e90bda04ac99e832f0332066c1c3858b105214dc44b86630ad213ea615c37b07123d6c095832e91db22cc01d8c2b03da18fc32080010c7a18ec30486130c724dcc37c8d391e4a206423e88ed009e185408a95609a7300ec227885311921b3c9b98c5d0bda177c2f793371a7222e44138d4106923d6a6a0c03b089e2134091812b065e520499e4d398bde17b499b873518df0d6c7c34c5d8bda17bc70893371c1930ae30493de916718fc32080010c12195c0618b4903da535440f803d0cc638d43d0483182de2dfa3f8cf25058a019c732479d8f661f3230bc03902ad13ce7c393371e3d0ea67ad93371e2d0006320863f05ca18241d4900709e618540008617005a198c09688b30f3a228c2a08ead06ae07b22a0c4770a811e7609685231cd1198e2f685ef1e5e4cdc7e5461780020ea432b835916910006320863f05ca13cc30a83a9200e182431c86570f42198c04d80c316922edc0f68001005e066414787fd0ff61ee446484b30c2e30ac45185211f95198e320863f05ca1e8437d875f0eda195c38d84f30c2a17a42f68147005a0684997858b0a3222cc005879d00f913ce1d490070c8218fc17286090c2611f47e5883109e61fc43318c5d0f421bec2419373114531761d490070c7e11f47e5883109e6198c3f886090906228c9ee87f10c120d5c14781ec985718243098e2a8cc7148c3314831836e00023f8c03b0cc7120c45143a98c8218fc1728639048e1db41ca87f109e6198c79283a9007200b40f68a6f1c850ea6320863f05ca1fc427986631e4a091c3b683950c720ea40f6883114df0b0499048318fe213cc31f864105ca198c7ad812b0c2a20c4459c1a10c7e190430486130a3239a40ab88a30fa2153446b8e2b0f4120c6320863f05ca1fc4279861503420ea40f688b30cc61d7c3b6865726461c6c2a082931721150631f8f7f1f96148c28f88a3095e1502331c6410c1218e42f685eb0bde4cdc40c847d1e2e38a423b801d02560684451933d0a4614642888f2e87531fc427986410c7e0b9430486390bda17bc14787fd0f720ea499b847d1c52068430b43a98c8218fc1728609051e1fdc44187fb10621ff442a87b90fe222cc2798f5b025629bc30a8ead0342146499186f10cc60ea4193807e94df1824241844d114522ce123876d072a18fc3208639265e11f4792809526411fc6123876d072a190431f86090c72195c0a380c303da00040cc81b70c2a00bc14787fd0f72185c792807d009e0b6c15d46179032013c03e46158bda17bc72193371c51000632b8147018607b40008657028e030c0f686410c7e0b9430486130ebe17a42f6876d0f421c6c37d858b0a32153c451803d26e50b962f685ef1ede4cdc78d410d895a043453780a505ee0b922a1d33706390b9602c87a10c5a030c2f685ef05ca4cdc7788fc51eb63d0c13c843b0d3a19cc30e8883167e3f22172c05901861e84172862d16923b5c7948f251e2e3c4c13c843b103219cc30f85f51e5e29441e8835d1e3d0b9631685ed0bde150c99b80671de23f147ad8f431c8609e421d869d0ce60b922a1c62d1dae3ca47928f171e2609e421d80690d3a19cc71482e58fe21ffca8b410d94de02945a480c30136016431c86170c2a1824320863f03da1e845db84ad021a0b947928f171032013c0348e29005e545c3fa87fd10aa0bdc78980a90f2e04c479785431e6e54c445142e580b217b42f7933705ee18fc7ad84ad021a184c3088f4301520d747c383d105ca3c6440587f511652ede2f685ef1e812e7e162932094df0d2c5a441ed8bda17bc0f648c784fa2e7a052cb490186026c02c8bb700023c0473384ad096612d477b8eed1e0a18bc28d80a50891218604d8a6f1d35207e3898c5c8aaf1eec430400196922edc04d8059000230ac40f8a6f1d063a5c74d84a51d263a3c2c68557097611dc744481f8de22edc25684b3096a3e9c7d78fb50b1a155c2568fa7114618c47d584bb1f42197c46387ff051e00bc23e8e3c8aaf17a42f585ef1b7e1b546d585c31b85000661585571692016463784770c622edc4518faf1e460d947b683591eb21a94098837d065e206c40f88030ff60a7c000828e98df155c5a48bb7013634e45af8c6f1f5d31760dc8c5c9a732d245db809b048e1db42f585ef095e12942598e9b1d260d647478e6b1d123a5c1b284bb1ce60e642c68e7706fa34e22abcb49176e026c61585571d2e12cc7d745578bde17b499b8c2b1692026c2f48239048217ac6378a6f1d123a0c74d8557094a3a4c747836b0976163410b8dbf1b56171462a4c6f8bd617bc25684b31f4e3e8425a8fb51f56163425d8cc70912025462ec551264530ae56c8058976f151479b4b5f9a823a0a5a4c0c30136016473184f31d5618c42598ebf007a113442788831d962cfe3188e44816317ac2f780b109412b66318950281872b6425a80c295b3030c04d8a6e94e706dca844a6f9a8212bc741445d88ba31fa061c09b01860bf47314a5182621a941d340c385e2030c5378a7306ce09043b383f100b21d7c3b6836d06aa0d8438d84b31cde39f47538e7314a239da539c4b31d3529be1b382410ece0fc402c875f0eda3cfc7da8f8506da0d541b08fc10e363d647b68a518e760f4437d8d7681870bf46a0409b80b217ac2f7809b28f6030c25484a50942) (q (ReplayFast.packedGroup 6 0xcae0cd87f083d71e843e9812310d610dc28c82ef028e31742f685df0bd616d42ac844509de4b740f4807f04fe07964539373267a1b3c19781e503d6227c2e3950e816321ac029851900c2185432b810d02fe030c07681a1016103b6177933c80a7195c086817f0186018402980ed065634e4435432b81863c940a386150ebe17a42f6876d0bd63f2419582e5265e06842c58bf10e363dfc33184f125062f6a195c3630f421494331931f02a7187c6d940ed80a6195c086817f0186018430a802d028e054c0768199265e31bc1b183490f4201fc195886e81db3f2421f82ef0bd217b42c586f101da06841728c6f03da1e840f483490d9a01fc1d488d082a721ac21b80610c2a24044278883000217a42f681530c26162a0a9c657021a05fc06182ef2ab9014e086817f0cae030c02987a109e6054c331843d00c218540a3847710d6240442788830eea4c8c1b1932e8eeb0004309c6f1260513ce0a986630a4613ca029c1530cc6195c086817f018614940a980530cc5054e2f685eb29e1014e22081e90cae04340bf80c305de018430a802d18ba177c21e86130de21bcc991819908ee21ac480884d10ae22043e987bb09f613f40a981c500a5184e03086150002197c4628855120213ce23b886a82ff17b42f7817e821b018430a875f0eda195c14486310c26198c27987a11142228c04d8775176e0434172871b05b61bec66b48a38d3600bc1778525051e535c3fd819911921b3437893229143018430a802f0c620a3c28c86130cc613cc3d0869b087a018430a802f0c62317400085df0cae1fd43fe87fb0fee22043e888551192220c480865d0cbe21ac34686f30a9e374c5a4481990ae1ffc45044f38cae20640308b490eea0a243af82390aa2207c17292c505b632d41b5842509e5206630986631032148c28f886b08ee228a40cc2ef0c26198c0308615005e18c4756881900fe4a6c147819b0fea048c44087f09033018430a82ef1d5a0d3417246138c2622cc3d046138bda17ac22292dd00fe018430a802f00022b6461585190a224c7c00e861f1032184a615c0610c2a545c3fd88c9005e0bbc67e87f711061fd4091869d0c62317400085df0d9a1b3c94d86f90de65204351882711721a3432e4ad98cae53545a4486b8bda17bc43547758cae026c5db8b490bda17bc28c8f370cc61dd499b80a50f4214742908fcf09623e823bac6571692146479b86631e4a23b43d085210ee923b632b80a491473e842578fce8fe31a9419784fb292a1b7ca6442ef825a04ac17786630d6e01fa3bac4771e4513ce2f685ef09e518f63188ead001654d2030c47d1f9211f479280610ebe08e4349863d1f0e10c43ba8ef105820d8c68682e48eeb1a4c00086312a2a0a3231ec47d00c20da477880010cae0dac5a485f580721502177c5ed0bd6049409685170cc502c61b182e480c3018431087a103d211f405841e98bda17ac34d869d0cc64b7403f40b185de3bc413c87a10c5a018430f80010cae07a431e809b16922edc2fa80b10cc63f1421e87f30ce60bdc7a1463d85de18f477841e98fea18b4147803d03d10bbe79280670f4218b432b80c305820bbc172834906b601fc34e812b09063e1c7d0803b0a5a0ea4426844e8753048c198832b85e20f447a142ef8cae3c943d0875f0eda0e6c38d832b0eea092c123876d069e0bbc1ca831a86571bec32b80c3028e08e412082f106560bf4108432b9f0e08e41cd875f085e1d9c12083f12675018632b93af1e4a0a0c030807f200e0cac33182e507523bc406182c126420d5c3d086fb066e1fc47d0843f0c551fc634d862f0076148c9b943a9a75e2b640f4c4831f4101869d78f2500ce01dc62e87710496091c2ef876d04fe0cb41d482e5072a0aec15e82c11de24a34318947b1f8a10ec3f887a1114604ac01c828f0fea1ff409187c51166198c352832f06620bdc1bf8bb7013e1e5c06480c5038607a40728060916714dc7bf48a38cae026c17b8bb68fe33c9416086570d760dd41b8814701360bcc5db43a9a75e3c945cf83a90fe23bc41b187a10c5a3c9434e8c2b104221542418fa1007614b422747f1875218f601c80010c273f242a0c6311d462cfa1d4c657013604345db432ba75e1fc203fc5ed0bde0ea2029c07f00fa094c02980512a1a15a20f6c5e90bda1534389858a800318fc32086571166228c24186150002026c2598bb6800318fc32085410f4218e445988a308ee3c940008c5d0c7a18ec30486130bda177c2f5802d11da07b414787f50ffa1fec3fc812311021f4446488171856374c33185350a22007415e83031f921a4c08a832a9ba704b429284fb02ae13f436686cf02fa1be439193e891db18fc32086391166228c23b8f25000236cc47686629b670afc2f485ed0bd614d4288801d1a830aec1d783b10b1523b62a084ef1166228c140843f000218e43b3876d06921ae431545419166228c31f8641000218242a687131efe120c99186630c2a0664096802d0a82055c3e787fb051e0d8c0f645419166228c2a68540916718fc32088b311da146469cc52d0a461e847bf866291db22cc31f864100020e6c31e86090c2617b42f788ed0f421c4c6a0933708fa185469c834d1e2d3506459803b0c12000431f864111da1e84389844f109a048c1cd863d0c2618e47928c2b173e185469c834d1eb5) (ReplayFast.packedGroup 6 0x23943f488b70b321a8427e41ed828e17a411c82410bde0b140f685491dfa3c1410981f1181e137460b4491808a22cc2488e96894f224446e44918cae026c019862f00c2113c42b87ff0fa600cc1478f0106d20d5c7c98f6103de4ad2022c053116612442538061007618bc227884f110601147f744a78c5e17a42f6865701862d24a6a85511e0200f4147952d2a3e1bc472881b70b15124617e862f11da018401d812d089e213442b88810fa61ffc0ac84ad096a0a3c77b8f0505de131c1a98ede86571e149cc42ef9e0a07cc77341e99b5e377426f8b4e83cb195c0f2809b169239aca6a8f2f03d2029479a85210a3a0bbc79141e98cae07940618ed70c6207a4791832b27bd07a632b81e5013612cc73541e583ca01842538f230cae0cac317844f10ae1f4c24885e90bd605640ef81e90bba3cc20f2c06100a6129c7918657065618bc227884d03d23cc40f28f2f0a923cd42548f2910ae1f4c42c84b51cd63cb476c809f09763c7c24b867305ea3c4a0f4c06100a6129c7918657065618bc227884d110221640f28f2f092212ac794858d09fa18640f484928957018425386571e460cac317844f10ae1f4c256849129ba39aa253c45303ca3cbc03080530bd617bc2418f2d094e3ca425d8dab0b1a12bc79844a79e5a38a40a3824b0472090425184a71e62084c735811b03e23fda0f2c061028e014c12385ed0eda17ac2f78657088a13bc96e839903ca3c8c24185351e5a3dfc288807f00420e6c2508f29097636a469a86df03064ddc2b341e58bda12440308053087217a432b862f065607947bf931f1e6a1a649b9933d0de23a420f2c44f10a6232442b87d3109a048c2f685eb088a4b7478b827f09de124470685df0a6614dc7988f350d3a0792248c5ed0bd604b40958f2f1e963c5a195c03b007a030c76b42ef89623cc20f4c4bb1e59054e13c88cf25921eaa030c06100a6528c0a980390c62538c28c81e902a600e43188061048e1db479181ed051e0cac37882ef072a0ea635686d686571fdc44186310002197a177c0670bd217b42c5809505760a2630f86d683db17a42f68713037a162a0f4c15300720a240308519028e014c00085ed0bd617bc0f48f231f8214947d7844525ba144498f8f59024a008430f869909423e9c0f68e3d06ea2e7c1bd8cfc83d3054c01c863100c214640a38053000217a42f685eb0bde14b48728f35088a4b74288931f1ece0494010801d0c3e1a642508feb03d20cbc1bd82bb2a5a1bc42c581ed012a397a0f6c63104f210e402b828f0fea1e643cb87f3092239c20f4d4df1041054e030865703d2054c0f68eed0a5a3c3a0f6c519028e17a42f685eb03da0cac29690e505de3cd2195c5190bd217b42f58f231f5e0bbe15f8511263e007430f8d4083db14640a382470bda1db42f582ef1e4607b47d742ef8a32051c12385ed0eda17ac29690e51e6a07b622292dd263e01fc1ca861f14dd054e0f480610a32051c0298771048e09043b68f7f1f5e3c04797862f00760a041b181530163010c03382c10161054e7bc81471ca24cbc0a941e980c2051c02985230a4a3bb47918fc101da528a0a9d32303421bc498740ed850213bc3b8824704821db4021806705820d8c058c357072a0514314943305690186241805300c212bc07681530162147c7808e511fde00bc02b81e900fa06640d081ed1ef107a63d887991ce212ec2528fdc82a7054c80885251ffd054e295851f201103b628c85ed0bd617bc7bf8511004212840a9852b1e1e397c7f580ed1ff5054e7828e551fea3f84076c4bb2a2e39c442f87fc80c3014c07685191efe0184223814706c60da417785e90bda14640a3932f0b161bc4000865f118a1ee40a9851f03d10bbe2f48239048217ac25881eb842217720f4cf7b021a39520a9c66d1ef20436016952881db14640a3865701da043429284af1ffe3cc498f815300ff1d7c2f485ed0eda01fa086c4af202103b628c81470ebe17a42f6876d0a56147c79a9009263e187c6d9807fa65e403a030c147049608e412085ef0c5a01fc72f84b3095e12941098ea720223fac08d80611ff501fe28c8f7f00fe12bc058c24b047239547ff84b3094a3a6c7f08ff5023612aa03fc5191efe111c0a3824b047209042f785b50a3e19b425984a51fde046c74b82131fba018625d811103e22b52029c10d02fe014c317886b0c5a1e8432b80c300c212cc23b84af176e12947e78fc51efe3a54331406180a618b43d0862f0a9a21aa029c06108a6014a030c05300fe198c29b807f0cc617bc2f680b1266e21ac21b80530a32018430a890110a6232442b884d0cae04340bf80c3005a07ac2998f3080ff04340bf886b086e014c28c80610c2a240442681e900fe2204091865701860bbc07681a1065507a6086817f06ae17bc2f680b1266e1104435843700a6146403086151202213c43b88531192215c3e9884d1102195c086817f01860bbc0168c5d0bbe1e840f581e909f613f41d4819f03364dcc95286f90de607146e985691132224479687e911521a2c085938509d90ea643580530a32195c086817f01da030a058c86b086e014c28c80610c2a240442988c910ae213432b810d02fe030c177802d016207ac7e785330cc60ea403f933d00c2185432b810d02fe030c0d0834905c90ea621b8901109a22040918e69267a))))) (q (q (q (ReplayFast.packedGroup 6 0x4c2e0bd8c9b82fa326a980c25d04b22bd2965d2cb27093a3e3c48e8e8aaf015ca6d855700f51f5e3bd87d70fb62354471873f0e9e1c0297fc34506e94bf697e8160a5bb01a426a485f90be1fb296cc17b0f0651cca3b86930fb6238c06552d1882e1b7ca269494a5931dfc2e19384a57f05ec7a24d5187460e746a852bb8b8e0ff476852b5875a0de2951c4dd2537097480148cb8f06232a94cc3ad05a54a1e0bd93e6a50708ec1cc527582f60e123cdc7b30f3545f63c69397109544363c2900ea1cb1b6c2b4500f84ba403a809c7890bfd403e9fd9480a01b4a3c0cb50098dba0e8438250038f1222bc2ff4ff9904a2374a3a4ff788ca1a227f5c13f04993f9694981aa9fbb1374a394fd9805e545c02b92ac9fa31e147e2c1ab25261c027ddc8010fd93bee0ca83968f933bec3fa41178f92045a3f6c6430fd93ea612a8f9987fa23ba7c8c89d1081087601a947d2a45031e01a947d018d08060e2943b28b907fe0ff821d040106b638388e30fb606a60d6821f0351089611281fa9f1f14b49f14f7da66e4b5418b4f7b8b6617727bbc82529293d963c38f449ebb2bdc5768f5189ba2bd2195cd9d189a0cac6cd4f4d80de0aea7a2c25b27213d0e03285709e83097471a4f3b80e60ae2777c06f1ddd3cde05084289dbb1e1c12d8edc9e67096c798c42901421c12796c17d02f63512794c25d1e4b1b747244f1b8f6201ea379d0f10de6444278bc77b1e271b740bd92f89e13019c03283989e0741cc087902e9de71e1412e85fe901b203414e485f900e217c9594eef87160aea763c2631d8d3b76a4094bf08513b669c185fe9da345e495d884a9d8f1e349fe884a9d8309c496248e191c217fa065c6dd0e09031e0658003018d3ac61a582109d5f00c403d92d911d13ab69a685fe9d53073c1f748cb8d2e1c1446f88ca9d4703d418b48af915e233434b4ea186261a2274ac26702413a4e13382109d1f05f49f34e898c82197445f88c510022154943844c9cfb00dc739cedd08991ea63d4844c81930564006c00d019129460958462916710f4528413d916604f2738d4bd286539be97d94b28fc709743f14e6b8c4a4b42715c62d1c55388601d8e209cd318bc9f04e65806e113272dc0351d8139263bd8ef29c6b16e4a3c4e2d80724a6a70cc4df28ad384e317952c9c23095ca494e0d8efe5142704d4c5257d37f6322862a8d17095c34545178b76145a6f9c039051d37ae317937c9bb71064a834dd984de51a26e9c5bf271d17ee2f085fa8eeb06443ba4db383123bba6bfc03d1afd36ae37394ba9a830feca4e4d398a72534269ac26b2831343612b93f499af17549d54901886e24023d5c27d0f55212e3c6884a98df051c06145458a8a531a62ec1e51e6530ae118823d023d2fc631f864122f92f6e5ed8bf1145e0fdc4d54bf187f20ff44c44bdb942629341fd898c976f18bc4744b9f8c6e14a49f04ad98c66113a537c5b722f125b624e80fb09a925ae32286470eed23b62e39354919f09a4a4c43858dba0e12438c2e71e15132e2fe88710995228e0e885ae90df1cac43748a1847608cc109486f83a2141c2ea85ae8fe301b41264775854e0e5a379c5270a5a4432365c64105391a8612d81a68d1716ec9c2466d92d625b4315466384aa097c12d8aae8c7b098c12d8bfc8c3317842f28df28c2b173424d94410c0e08c411a85b10eca2022309c0e909c219dc26545998f223c0a2c8c273023d158e07b82712741145e0e284ec89e7095c0fd44ed84ae07f2263c25527ed12ae1cf839d17f912463c2947488c71a7419741798f0a09740bc949083db1fbc22740ed825a04ac7b040a58bda17ac3558516808b195c02280a4816300e47544045808a02c40768eed007200042a08faa81db153447680ed005a018424180b1116607b47f78efd025a18c431e84b31eea3a4c760835f1f1d07b60308053049608e4259811b03da12ec25285e91d1e3f740888b4d09ba16420f6c0010bd217bc7388dad16761e6408884e3117e399c318865c81db120c32b80ed013612cc70f40ed9166120c728854d096612bc2528e1f1caa3a5472440b19166092c2f482390bde195c061814700c202c4241854d06c64cbc99180ed03da394472681210d26158c6d784df1bb907b632b80c303423de47ba824b0472048434981150ac503b6125823917222f9ca45812117920c9c55e40b18cae030c0308147008a22cc0f280531f5e04b40768e3d005a0d8c7b681a12a521edc3e78156808b131c0f6839b0922011431788b303ca0a0c3b8824704821db432b84ab0186051c030803b025a13b422788570fa602c471b84631c3d12ae2638491008a23b43178061007604b422788570fa61ffc14784aa898f195c0528369092201143178061007604b422788570fa61ffc14784c689db00c4029862f00c25594a9444c782b217a42f581df1bd6399c0f88f048957399c2318ee683db0114317865703da00f42558e770136018436544ab83da00f43178657103e2d2403093de83db01140f68e6706c639da0f6c4910c5e195c04d803300c204b422788570fa607b477183691ed2118e0f7815883db014c000862f0cae026c0198061089e213c441865f0cba1e0c42b87bb109a22043cc8491025a011435d81e50bbe0d8c70581ed1c4e015c738953708c6558433b819b033e1574a3a80e911ba) (ReplayFast.packedGroup 6 0x3ddc55c878515fa09845ab8cf72b221b6c68585c7270a22b446f86fd1a121b141928d8a95fb1e1458286db15fa2ce4596947f15a53dde0b2931895fb2bf41cf8f7728414bfe20292fe99ef0c9c190825f19ee3464a928c24ab2710440b28378ab2331341928c20ab1f1d943b584052a870cccaa183ee9a1736941928d0aaaab15f4799552587fa547e36e839f1e2134563ed95248c8b3454402876b13b2539468a82930c8a121c23d82d1057a01ac34484ad09a954564ec94e5a992034c06f877496232c4457ecafd162d4c5e98b94e52a170e8c1d08b10a62f2cdc563839d163133d61928cf4a52b1dfc2654f3396222ce4596951515a52c3656683fd161934560708d1496d73ccc5b58b569e671e142f08b050db61c14799955511b9345623d839b0c8a195c402875d07820eb41dd8ab90d123454794c4b5095a181c11a84d49a2b19d468a4d01aa2a340268bc7870f062cd268acab3160e344c5b58b570ae6345419383211e513456ac7951e9a272acc5978ba5166a2b4c588950b167134161908cf695fb0c8c57e447388e601d2050cd07184a34640508d0e9a071dec6d24ba596e60c8c95d8ade96e72c341918b6c965f2c045848acd15fa2c345b986dd07fa3c42585cb57160b2cbc5824b0796162c1a5d0c4e320052d5e5ab8325064236525b5c78504ba4a5436d811511c12c2e58583271a092d5e68183271a252c1e5838b64965f2cbc1918b56961736741908d1495732ae45858da30642345a585cb0b262d2ae6ac88b6a95672e945d08ab906462aca682c3251a0934a61938d28974b2f44562832117492c1e5838323166556465858b36ab1f0c94798558d88d201d29fec41102be08429d7c7650ed64ff294cc3fd1e892dd65bc839f16e92ea65dc839f17513f464fc839f12b9292e525839d1419282e524839d1415201604995648f5f0a4c94c473380be20120f3d5792afa05ec0f38d9d18ee4ebc70141e782f61b7420b85e104ba51dc7e887d50fb2209445b88ad29024e143998da518fe34647b2830903ce1eba9f2c5c727c9562e20283331ad93ac60e78eb107dd3fae3b9877102763faa9cec273273956263c58428ab0f02dc17655858f0e10a2ac1cc4b1ab20fec6d05581827205caabfc64d08e955f66978d5318624aec6a6557b81ee1352abcc7850f0e3672798cda5189a34bca8a8d8a9e231e1c7984b738646096c12a8b72974f35445d38bb5976a0e7c5e84d519aa23c42799c7871e65543619e950ca55b00bc956828aaaef01bc0564d458db61b746a2557184c6095c12e8b788eeb1dd4a4354dd8bca53725d3cba7180155be14982d505b60eb4056556d9b4a31341fd8d5a974f2f4c1918ba6aad71dd47355569979e0944625556785260f0416d556581b20472aaec6450c9e0b52aadd16b060a463aaa6c7650ed6189435c8505005102b63b987650ee21d74aa640ab815a02ac1265557891215ec23a55559672530458e554da63a0af2a7fc18529fe00a2aa3c6450c9e0b62a8fcb011a1633d4a8f8d00aa8708ec1ca5541804205caa9fc173027216caa9ec23d07e554d61d09514aa6353244fb541f8466507aa97c3a329c154b693e94b8a71f17149c75529877610b2a93c5bb038a4a7aa92c07703555486222949f152d4b2e2e392cb1c21547e1308f249e53345468c8d0f1e5233da9a6c3bb269954563bd8251029e544e36294dea7a309449e8550f8e464dd2a26d44d1289404e3ae934687b7095c0e1901325ae0f6aa86c23304621d943b586b906ca0512754c40706763aa2a85c38525b14d660a7935893f325941d089f8a8bf0a14141828728bd541ea198570aa0701dc0d254ff82ba06faa7dc3af269553c628386b8a9df098426f85fe814309541fe88ef014251a2a71c61f0d1108961288225085153860a7825b07fa172447782259086211c3ec87e50449537e0bd86dd272d505e19d941683230e541c981910571507e121811ea69b09749c8934d0f0a507a9fac5c927e9537636d94c0a7034e049c254d78a02126c2d54e4984ba3922410c14f272d0e1612e85e10dba05ec20b87830b8e4e1445688a90fb2209ca6088b7034e0e14a40871f029200b4198805500f61ee441054d3839e101ca68c33307dd532e2ed8218a9930a0c1438392844b08940d354c7a9821c941fd94bf91d61d02a5dc5e51ba61c8ca59c89d1179528e322866aa93b1724a2ccd4107f6070ca2c474f8f121b142e194690e9e1cf21d9c3b31d815266341862aa92740bc0d090b0a8f30cec1f754698ef61b14380543d832a50f470d54678bb24e5213ac2752915515e94986a0a8a3024c3d6544d877610caa1ec6b707313dde7bb88dca877011c0b95433850e111435b862a91b70ecca1e82a111b5509e1dd92c4a83f403ca39941f0195508e19b8394a8430e7c065541b8b9a16aa9a5c33727951d2e12e814f27064d2a383c28505063a8a381c7070e961c0a684cd091a155066081824ca7fb16cc9fdc23b0ae14fde12e817b271d4fd63a093efa78207ea684cd090d8a34029f4c17d1e894f96a0d94b8a7bf05f43bf93e6a7bb01dc9f353af87fa3d929d5c4f124b14e8612e8e490d8a1d3c7065397aa8e1c029c8c7850bfd4e3e9c185f8a6fb0ccc9535377832a0e629b9c2510ef6171c793d41b1e4d4d5e0c18566a6ab4f94a39534180ee0b5299dd3570bf9)) (q (ReplayFast.packedGroup 6 0x5bc6eb47358dba105c3c285e1115a22a445a88df116e530442487011ab61cd4425474f83461044050829306020a14402875d119e2acc55c830704b227643b281cf1d52534c1f78dfd16222e9c196817b201e49d408a945a8be71d7446783271a16096427193911156235445688df11520c9419387850bc21d7446787650cea0a4c5d08657201e2c44a698cfb29821b6c37b8b570e9e15ccaa2430783460284402875d119e2acc55c8307160e17cc13580a108220a4c180876529a62b422f9c75d100a068c4678ab9156602841838b07082209ac1498301050a27642f98ad1ab0e176410b45f38eca3ac47548dfd26a90c1e3ae88cf16e610443b2830729a617cc59a8b2507460fe49d08ed1169e16d4566c16f043117ce3b2875d119e104418394d316e619d42f98acd07460c8c1fc93a116063b1c2b9869316d52b363ae88cf0eca0a4c208830729a617cc1d68301050a1dac566833728464a9c1b792790baa2c2c0b785b516624b345964acd93b237f45fc87ae860f09745b98b112a163c9418381e7169d0c1e12e950b16e62c44792929903cf05bca6541a38eba2c144028ab3159a079c12c880515720eb4ac78ad10eea1dec0d1956d2b22341c6ad81c3060e20e43f28ba5165e362a5d2c5c927452cbe4028ab904b21dec6838307107222c4584857d160d2c263bd92da83470eb4ac7825913b21dac1d18321184a33fca9783fd1a1e23bc41f88331a822e94196814703452b461d6958f04b2201455c8675064e1e0c1928d0b2b2233ec56895450b92053c0e183fb28b207ec19687df254e53745854ad1900a2ae43c18259075a563c193832519f60fec2be8ad083474a9c1ca8b0b02ea17940d14acd900a2acc0f38b73100a191455c8d17075a563c1c28acd166a2b7c5848b25074623bca318306959b20141d6958f070a191455c8d170cea17cc56681c315a22cbc1d18b01060e20e441988350fca23ac6808b2b1bb606746844d01959a3cc42e08d009e631c9420a92f70dea22f42f18d018c2a2cc2566cacd15a52cbe40283ad2b1e17cc1c282930c8a2ae468b876b03862b445978b011a020c1c41c87e51a1307ec2e48d08860f070c39284150cea1dac6a093ed065a0c1c9538395161605d4689c5e50db64be2680c76b100a2ae414983ad2b1e2cbc68b8645070a17cc568814f1a112e963b583ad29920a4c6a0832d07260dd415486d30c552cbe2f98725070a191468b88ef108620fc42087d9106623546a0832d0e7e0e5435d817506ea051c0d34ad1a7ca2c1a2f9d26f16390e165688ad307f62c720f3c75d160a201433a81e707ea2ae45598b11070a10142f98b0704b20e846898f31100a2ae41c281e715662c441fa8675080a17cc5978b068be7096436e85e10f0a344cac88d0b0b8e4e1445494c10be52c36a9693ec870b201433a81e707ea0e145838ab30c8a2ae458883a11a2655521c2cb731566191455c8b1107422e9496c8d13070a2b4a0f3c1e7100a4b9c55c8ab316222c34680825907421dd479983211e6315f47984f339a0e30941fe8d129a034b9c597c3a11a012c36050829306020a1440281e725ce2ae4acb8b0d0d262acc3228d17162205ec1d089d91a2a032c6fe88e311ba1f6c41281a724ea051c19683770da63ccc5975597900a2b7c0f392e7166a2acc3228ab91622344c1fe8b729a271b741d08f110cae344a94cd29916592c3640281e725ce2ae458886dd15660e8433a88cb0cae2c341919554961b20149738b01161a344e0bd83a11eca3b7403b82971a5d079e14981e699eb11942b841e78eba2c1467a93550736201433a8ab9160e2accab88b110f0a403c68a869303ce2e945834cf5900a1d7433a8657160a2ae45838ab32ae21e1458883a102f6032c47188b10fb64e44a3b81151a252c4667a8b10aadf0cf41bb555d928a27941908a429a5f0a4c16a4ad187f20ff45684d018afa340268ac17b11a6032c14b88e31a2a0b52050c0a1100a1d749e98d2f0b0e2c1a050c0e101413ca6aa28d19aaba362a322c25b04a22b4a050c75d100a34bcacb864501423ca23bacd0b06423462050c75d160a27645838ab301a6037c3ba839b075a0282aaec3211a1d028667a86dd0afa340479883210141340619383251a163404ac84f298eba2c143ae88051a5e565c3228f29160d5396aae8b2c9e5327643b582931e525392aaecb4f25330c8c5814f2995660eb4588817b0dba0e6c1498b731a2e1d7479484b50d12181caae824f00ee06ac94c87db11c651a42be8b031e670c8c7994f298eba3ca423e84692add4a6656f92991669566620283f0ab2f2c1455c55958dba30a2abec5b91891549604a9566aa2b0b741874d2f900a34bc32295250eba4f4ca8a5525878234ba5b9cb73167134be3ae8b051a5d5396a7293548eeb3bfc3b582930eea4d52697cd2f100a1914a8ac76b2a2a0a4c9aac2db05a6019c0564d2f81c234ba682c8d50e7933d667a83271a0934be33a88050c8a34bc5599355075a079e1cd85f105265494807811509c6079aa92ccf5064e55f29aac3ad15660e6c5d28d1316220a4c349900e974b2cd45d28b08a01f1e149aa900ea8ff3fac0144d2f8eba2c144028ab8822f045c2fe48e18f0a1b6c4704acd86462b32684c57d165933de0a1851499eb33d469746458eba1914582c40b2a512bf614b95770af6) (q (ReplayFast.packedGroup 6 0x4f8c2968e8d1fbe3f6c723900f1d89217622f885d10f213ae2f385e10d26044c2754f4f8bce178408a8f4f2a2d572600e817289cb117c7cf44938bce178c2f0869309ca21d443e8859118a124c3088b3eab8f3a946d44fe38afa37a2752c5e70bca17842be8db69d3f179c2f18ea48b3f179c2f1859f1fc623a44268859092a027c25a8e9eab8b178c2f285e11b9a15d46ea53898a42113c9c484f78bc6179434d84f6a01f06dc80755c3822a139a22fc5e70bca117a7f4c44d1f7f213c786c8772b893a9604f849490ff21fc7df8f0d1fd2570c43a85e70bc2139c25981131d49571634984e4ab87179c2f18859092a027c2598ea4ab8304e40144db58aea36d2786c87f094a3efa43fc87f2a0a3c327a7c4eb10f21fe243fc87f05fa3a9243fc113006e179c2f084e710fe1f1c17895231e9d5566352832ea8c3190402a884d2ab22004a3054cd8f1217f2409c27d102545f6131917ca4d749ac15e46b38c6a5332357c6b30d5e1ddaadfc6e70eee1acc2b851478a3a451a8adc52122b549f63bd872527da49f43a0485190f22142adec6a90d4e1ddaa6bc72b29ad56ee39185bd0e7956e60af816b26c956de1fe8d70ab6b053c0d392a9a552159a370c6e30dc218aaad9c29306f156c633483c305260b6a98dc791077e4c6aad7c2a128520bc416955ab877a56aaad6c6db0e0956ae1398793258943960be90e49d831e4476054e58f12098427185fe991f14342d94ae595ca323c57b832119793ca679494e495cb56ac193832315c956ae643832515d556a6a5e802926ca019c18e55a7997e2be41938cecab4b0a0c18f55a38822059410c55a18b7a13c49314189831206faacfc6250c4e52dc014559d8cf222da859d0b3246d3a4e11a823d01aa3a4c9fe816b01e5566e1df842cab2f038410c415b828e4d820aac04500b100160ad800502a95646ac8878b064e2bec5748385297156466609545194a1df4a5c5583980e30641918c0c98170fe4605557988164b9aab4c0bb2a36520c0145555988635541fd8d82aa8b303466083fb194954b61fc8c7e987730ecac1550b862651d2a7dc7890efe3692a6ecce319d6170460b4c158b8a3052966c5b72599075e17581d6a01f082c807464584b21912a69c7832af1508e3749422a4eb0e8493a543d8dde50f2a0bc72f282d4f5e34093d69e771ba4a7d4ea98e5a3aa277dc6ef1df536ae3298f3a831f063c6d54f8b8bce3e2a1d3c27f074d05de0bd81769e8701a47a154cba83e0e5aa3fca87152213c453d547580ce0ae2932c7650ed615c411d85aea22302e42d481dca16f149484b50b3a4ca148c88841d783ae5662857d0b3215e42da859c5210a5a42ca89ed13d0a4244d2a31c0f50231516e32782b6902719cc40987aa9e633cc465d48af8f1222bc2fe4ea18c9e3a82112c14f04494e3e12b814f271d51662b58144a863015495653ef8a4e146c82e4c158b6e30529e9c52725d14e8e29393e2a6d70ab41e65355825a18cc290933ca1af18cc8b150aba24214b485550d3a19a435c29090d2a69704b4291933ca5ff0de46a78370a5ef0de41c48376a5b7148497442b98c9e0ae296bc03d28054a663209402a4df00c497451e78a725602813d0270a5a148c8f35027a3ba14948eb5025a4de40948138521205549be937852d0a464172937d0510a4a4132857c52322b940f62b8858aa01f011c29f95809ffb23247fbc69b0d9d3f9643184969fa3451c857852522953cce278814f21fd3cc6673832319193c964e489b1064626e2757c33706ed3ab6143947e9b6700ec29692e89a1f18cc7574cf78d6e33da619c09d26d520660188819176d2dd66878b7497f30e846924bb38742537a525ca4b18652dd6ab8956894970e8c5ba44ab89562fe41d18bb293f327e45254d77a20e14848774d71838a16ec27949f99fa20e8c4fc4d4f826e05ca505ca0b12ed256e1d1839f12b5346624d84d49a2f560435c4b03875a53247fe4195875a53240ca8b031df5343eab8825b04aa2e0261dcd0f07f20ff461d4d0f9ae20fdc63d4d0b84860c5a684c2e7039e10241f84d078e4a070c680d3ef0e8530ce619839d170933fe06c8590987f04e435c4c259a1a4b5c9f64bf98956353a399c6430e65292e5258978974f2e9c1fc83fd187d2e9e64083f71aed2bf697f8378814302842c388050eba02849e98afd0ed636cc15483b7299227649a5862a974319347fb4afd900a1d7405093d3160e20143ae80a127a60a4c1e08ba10cae02542c18afd05a12e8614983c126a92dae3c28ead09212d5e1c28b38965f1dcc3b882ed2b0e02cc12647758eea0c9c6854ad18d8a170ca274a3b8ae228ea3a7d081021e40f239ac28505020c0237ac05f053d17cea1888a88347195c06540a18346404c050430782fa3f94a3a40a18eba068c4678307100a028455c8ab3160e17cc3ba82590eca19d4149841106021d3cac3951b0e6a0e8c6ad86f50b6a16e42d88d9a8deb1c943c285e1270a22a445594c111aa1bd439e4735834602842088293060220143ae88cf160e2ae455983070be61d3ca8d9587050a1dd412c89d90ed61cd458883ad15a249e47fe4b03a8462fe2568c8050eba068c4678ab915660c1c12c8b070be61dd43a787850b6a4e1445588d50bb61754a35873d0d8a346239ac7850eca19d47928735270a16d42dc82190b62) (ReplayFast.packedGroup 6 0x11c4355826d08ca13da136c00308e21b2413685e30bc2126c3698dd488e3219443186c904da000c2f08a8110f6152453a9499093611c243dc4450886110443d4a8190ca1b2413680030bc617842a48dd490cb1b244318a810bc609b42f088649503218c24d84651a71218e431826d0d9217842f28dcf15022a0c2f18de9153a535c3154a9d8bc617842f28de90936178c2f085e51bd2119c69c48638d9217942f0826d1b9e178c2e88de88d9315d4136861500d913fe2f185e51b220e8c5f6426d89fe4d1c27f86c910c613fc30a800304da13fc36486bb0ea2178c11482230e9a17946f78a9d1b22161c5f6953510ce350c1fa83ab25d52a76a97858717d9218e2f185e50c2a319a27fc26d0de21b2400184ff10c5229635486ab1145218e28c85e50bc2178c6f4849b29da2cf227fc6c90bca17846fa85e31bd209b4378851900061aec3aa875104461d342da86d70e7a1a6435588f111d6237c41988a518d2126c25784b510ba35a41fd93c31a0e35046f884ff0a461bf47ed865b10c5229635485e30bc217945d2461983b61cbc1f743cb8796336a136c8a50bca1b242f08aa118d22a745f78619078a37d42e4826d19ae0ff46c98cdb84de10ba66bc6c9114a18642f085e5154231a40018df50b922a0c3688a812932178c6f486bb0ea208a4111874d0e8223d43f2849b03fa202407b811316a909b62f285e1000637d435d87510452088c3a683f50e8223d43f281fd017e17942f0811316aa336c07b826c954322942f086c90bca18645408a830bc637a45508002974b335c6f44a9d8d92229430c80030bca178454e8c6915022a0c2f18de915431b44a4c8a811506126c66b84d308ce216a54ec5e50bc22a0454185e31bd21aec3a8822904461d343688df52932219c1fd8a9d1ad1229636488a4953b1b8495c48a58bc617942c286151bd91b2645286c90aea178c2f085791bf11b262f085e30d9222942ba846501ee2d742bd851900061aec3aa85e3044608b43a685e117e62a746a383a1022a3f1254ece1b19ee4a9c1d68ce2914b229424d941c914b15e43b586c9048613442b880030d56146436b487f873610ba364c6c908ca346243cc6270dad219e2e4943517491b9e10181728d93178c2f085750af21194a3284d90142338a27fc5e30bca3e947d68e81026213fc4338e9e8b3f075401444cf847a133c2d94501a7d610a2275d4130851000e43f85e30bca17843738501000613ac6f444f789a613543b584e5848615c2001c4e5000621fc43c859f09ee134c26a8765047a16ca2cfc87909ca167c36484d28b3f1404001887f08f611dc23e8fb91cb218cc293859f20151b2643c85010dce1394001887f0bca178454e8df50d922a8423d84771f722294293900a954317942f08df109ae3444abd832516a92a7622285070af2526454e86c5154136f60a7949c9a73134c26a8765285d2cf62d585ad0eca50fa43cc5010dce21fc2f385e50bc236dc6e386c510f121760ed93d48a031b9c27285010bce178c2f085731b5a29d46ea8a7708ca11c49d785072931140637384e5000621fc2f385e30bca17845418de91b6e2a046e7885d0eca526428084f70b6608f426a485d8bca17843738dcf1502179c6db85e31bd22a0c272800310fe134c23384f70a0218aa373c5850aea21fc2f185e510ba15f42ba887f0c2a179c2f286e6914b000c43f847b08fa13dc7dc859f1cb1117e2f385e308bd11c626988090ad611c411e885b0b6521ee9d784d290b71cac31545cb8c6a147439d8ff689cb179c2f285e109ca126c42d8db70b9616146dd45cb89ca126c2f2885b0bce21fcae385e50bce172a42dc85b09ca126c2f385e10aea21e62bc8dc490b7139424d887f0aea179c2f085731b5a1b146e344e590b615d42f185e110b61394432c5731ba913962f185e110ca37e4272887e90eb03dc26c48658af2216e2f285e310fe216c42ecded00da178c2f286c51bdd216e2f185e10bca16146f446e79b5236ec2e5c6c51b7913de23b847d08f639647dc9001006218cc9c444eb8af237e4272c6c51bf512561d092a71a8d005e00b802502e5124e009954088eb191c373862a88bf37043628dc280db178c2f285e11fc63732001c87900da000c2568fa505fa124c7754003895a000a036c87900da117c001c87f000613ac43f445f9d023e9474f886510b621dc24a8e3b08fa1392036c87910fe18b42f385e100da117c7df844888bf21fc43c806d0952179c2f185e50bc23a047d9885d1f3e11f471d849510ea21ec44088a509ee172c7d681f10ad63af429c95c5093636a2036c4a91c3a3ecc28e8fad0a563af409c8e810a32179c2f285e10226139c43a879908be3e7c2b58d390a22187c24d847d167a36dc139811b00da11d270ec62d0a4e3a6401b844d109a213c3cc887708be394c23e8fcc90f312cc2528e4110ea1e6442c88791d3e387243cc4830bca21e47234e4189063a34432885b1c3a125423b845f1c81387624185e51c3a536c23b8e869d1b120c7464e539d3212547294e8d9d1a125474f8e469d1b179c2f095c31c3921e6a6d84771f8512562f385e10222139a001c62d0bce17847f485e70bc6178400184951e1a2192431c0371d3e218c22644eb8c5a21e4746803709d62144226487985fa21e49d18ef490f318b405f82fd1dea00f43498f4f2712)))) (q (q (ReplayFast.packedGroup 6 0x2f0c602816d184a170c5c28be903a2038474a826725f9131e5e980bf01aa292c263851717862fdc2028870974b35446004ba3808257025bec41702f61fa25a0c6c30e792cf63748337073116762fe94150b392bfe3c883c91543102c2164a9d881620d45f487912b3520d641a8b9094eb137c686489d8e5a51e241ac3bb106a2af444e8b7d08662f943c28beb0b8e2f9c97088ab11aa29d45dd8a8187f652e253ac835157a10041928ba2906b09c441a948891430eac215489d84d2103c215883587762e42410d02721a5205e67b8e1a8ff304c4aac47bf826233f23b4c76b28ea0e5a359d00d0499183e25084b68c130e8469386c51a65151667b854506e114ee31b863123b5121631790d688f31884335432f8c4619aa194c2852b490b863728394848b1e1c0be94572b5908fea07821081830cbc1fa8237047e108420d80c105e20bf479e82451cfe0b847ab83551d7608440f78c21084a0d247b542e19cfe0fd4004841d046e08fc20f842107a233cc1be8f6b06c23aec10881ef183d0306060824505ee39fc774803505161ff43e2841d08420914a8d8fa3013e395a060cee9065e1074210841b05c23cf4a8d82f71f460bb473f809f006a11e41948f6b084a030467d447987ea107411b842108363aec8c181ef1842307c1fc8c2686530d2c7ab8e7f006a0a2c3fa880102460ca423c83650d3a3ef2194c03501830a2c72587f9102e1ff43e2832907ee030223cce7f00121074124823708423214198800b0d963edc1678e390232043c57f42e180123ba41fa841d083e108416e8301017e183c4078f5707a233cc1be8f6b06ca3ef431a869d051a1fd440581230ed20b82197c0091f060bd479e8245065e38e402a82ff05f639fc71f88211dd10cbe7c182ff1cfe558c17a82fb1dd2002401a832f00be11f47ce432f9e7a00241228608843b11249b78e2a80c319041be865f117e2004091829f00160cba02ec05d1e0a018463780c300b23fd4125823904821a4c17e811f05f63a6c1098f97022607bc56f406189023ed47fa805d1e0a087417e8e9b022600dc030942508950f8613e809d0f2d087602e8f050a3214ec808836d1efe3b3c2918ffe80bb0174a8284b31f6901860629523013e3d24a3d8fe080bb1efc7da805d094a3f8202ec21d1caa1efc7da805d0c620f8202ece9b013e087472a87bf1f6a11e47e78439006a09e414787fd14ea22743d1805f00c22a0402e901080c301841f0c48500b101764508035051e1fec46487fd0fa21fd4440880b013e10e413c8e170bd2177c2f7889d0f46396ca6c81590d9e1acc02f805d00b63e5c12881e10f4e1fac11788a9106a20a4584948119fa3d8c6a0900725ea3ffc7a484fb07c2116c6b04a818ffa11e47e7843914ea22743d1805f090a055253ac48501351efe10e8e551d3600d431b828f0ffa215422785190a7640447bf8fff0a46121c04d453b8a5a148476794d51ffd087674d8035021e08747f0809f018a14ec3df421da8f63d2410e8637094a3ed229dc5ed0bde015402b853a94df3f9405748d98c6a23647fb489d825a04ac44e48a18d3a1a6c44ecf63200e3ffa449c77f1e4d219634d84fc90c7218c86485212189218e2968523237d208604e8608901b07540a246099042182c304880d05c5208614787930fea184440582e28f9318c4a8b94011c9d1e4e3e4828e8eab171c12b944e8e9b16dc5379415120513962de8902858708cc962426d913a224a116c4210d0a1dda001c5e7000609b42f182c30bca36d2111ce93260d000e161826d00061aec3aa85e7044608b43a685e50b9a23e427285750b0a161c6d48d7b1b762f641d18821272e1c04629814711ca09ac0e88215109236e41fa95888ea30d4c95344e58afa0b0e13685e70bc217946db85790bca17842f3826d1b6e139462b80030eaa088c116874d1b8a1e4c6d682c30d761ab42bd8bdd0ea220822cfc1d90b3d1e4e2f285e10bce09b42b98db6858717942f085e71b6e15cc161475187360e849538d3a89cb09b42f385e30bc236fc2ea80e1000609b42f385e30bc236fc2728d610ea2101c10c47518e5e07441b5835907dd13962f285e10bce09b46db8a5f0006178c6df88a514c218ac37581d10ea208a4111874d09ca0dac10b94af04d22d046be8dc707f2044c73d44e58d76084c10c88a104ca09a41fa8bdd1afa371c39f88eb11ee20cc42483dd08520cb41cd839d072a34ea238c36906ae0fba136c47109ca09b4001870d1c625102364c6c90b1511c613684710f26219443185750b0e13fa24ac271085511c6136886310ca178c2f085e51bd20e6c3ae875b08ca15cc2bd847117e633dc24a486590c609b43ae80030d761d542f18223045a1d342f285e110ca37a4232857b09b22fcc07b8fc5022a2d72432c8630de21394001857d0dad218e13688630bc617942f08de90f1e37b2431c57504da000c2f185e10e1a37e2272c26d0eba1d6c00186bb0d5a1aac27288630f1e1e4c364886490f721ec1d1839f176121ee5e683a11a5521963ad87550bc6088c3a685e51bde36446f68865192a17942f18d91073613fc1cf93cb1a8521962f185e507ea0ff41fc8c6724e2359a431c4e500061aac136875d0eb6178c2f285e11bd21b26232847089cb000c355826d0eba1d6424d84cf89a6133c404447189ca1362136c00310c6) (q (ReplayFast.packedGroup 6 0x17f43efc779160918f646d8253080202fc75d8a61144a28142f380e9082a070c551863d17d61f7c3d3817b19e625c2749cd7d153613845304d7d89be138c5324be99d76264c4bf95791342137c46d898713422fa4684caff13512fa651b8a3b99e6254a51bc3a1269926e64c38e1b133125962218445289216ac11e8765251924be2218445289216ac118890b8eb210c2408c3fb1af91eae2dd8a968f47288c0e094488d834f34686463d8886111458287590b5615762ae85c10b8e2a322aec9a10b722672265c4cb0b92171c53b44cb932e170c4d0448fa152043c82f4117887e110c31e84b7125e1b0433a87650c7a15744c781171486094c22284430b5628fc52380bf149e1df42e08e9305fe0bdc9e1823107e2285208bc445088616ac51f8253148e3aec51984e101d21e242dd84cb1cfe02fc08b8057149e291c3c485bb04a63aec51984e101d2045c0e285fd11561f840fc802d115221b49db848f1372242c18184350e462fa45f58a15025a0b9c3d187fd10220a4ca5a87ab223d157622284430d821d9431e85ab147e291c4978ebb1466138433a876b01d203846848a15149e105439481c90efa259452182610ab9259680986c08abb179c2208445293616e494a8e3511520fd444d88b724f2166c2ae8a3a8c7b1b04523892f13721d943b58ebb146603a42f38441088a16d44b28a4304c24b8445488b5113618f44c785d50bb6342451f8a37142a10540e489031dd61fa231eca4f125e16d452389b912ca290c97088ab11aa1e2425a8ee90c7a517451f4965896a2592360c92f13723b143604f0da416483c28d91f29d8b3b145238a4f0efa259405f84b501c20bdc17f898f251a08f411a94490c0e28fc9f985c1278628524b2ca47149e1df4762843f088612dc2da85cd0bb2175c51f898f146e07143918ee91a02053c4b246c1948e24bc4dc8ebb1466138421f8a4304c21e24360898f149e171c68688ab11aa3c34774863d1c6a28fa786c4b51e0b0bf477ad2272a0a4552775c175147518f6221844510ba18f450a4ee987ea0fec50a82931d9f0b9c18046c19d7628cc52380e10f12098433b84e101d2242c21a843f088612dc2da85d50bb6293c2fe84cb115e28fc51b88a9115618fc391886d11aa1cf49db86c10d8a18b4246942c8b9f173c74f4479887e1104244858908f13b1612c89658b0e259275ec5d51d3d3aee34384410886040426d4e9f83a2512274dc9971d33038473f4e9584c60fe471a4e938eba181a746c441088a05ec0be8e7a9d1304049454e87a4e24db2740c33305c139fe21f8443096d39ee4ff8e1b14d90ed61da842c9cb70ed4372839504664b1a72cc6e507264da40c84e578e46374c3bd86c5113652fa415c25d161220ac93a4e55a4fe511a729c3f915a1393e57a83271975305660a94dc9c971ddc2d38e4090a30fec58645a58b4a0772274c85109d1391e36290b29c831abc28a4e3f9b9e339a71dc5c704ae4ee271cc0b9094138c62d385589c3b271c4d78323136d385e5f28cee9beb0d141b74ded8f22102cacd4dcf95ea32361928c8c9b9b05ec1d094769b8b4aec56540ab815650626e1cb89064a2ac26e0c6ab06ed36ee67d84309b7308cc12193ff086136de2ee860e9b6b3b4457a4da9882208626c9cc611b16377495d8de49b230d841ae83009afb1dfc2e38b0c9aeb55b46be8c3d07fa35d26bec3f72a5935ee66584df19cd35a611a875d2519359e5588b8d064e2e626a3d51b080a55a26a1c75b1609125620584949a770c9c65a4d2b884203e405c824c9a3332441928af89a234754089907e967f2cfca00829099e70ef46794cff8c6654e267dc235063933ce20594ac99b70ea41b74cd7881a4c1264ac0430526025a634c69d0661319e3178e8898a71aac99c4c2795d60e7c5734bc985260dc254eca9d1791182e898950523b5113601b809d018a1ef43e3880b10ae0b8c305844c984336ac93f938b254e4cda60fc0f50639301624586df279e159c22b859509b619d445b4c0184c24e42030c69d00c12fce9bc800497df1bbc9bb47ef8fde2eda0c4c26f03112fb60bd955324e90f1e1e394ac97d7070c1fd81fc8403170410043cb8f220f2a5f4c2570b765334a0a859a97cb2bec1938cc097a7038410b4609874618225e1c2511e2d2b1e2f69408898f0eac15d416197ca2f4c0b08ac7064e30020b0c161277e2e120b0cc0517ca2f4c1fe84c717fa171c0b080f5251a0b743bf93c7161a2f0a5f2cbe525ca2b1a5f2cc05098e2ff43bf840117862fa445588d517ca18f45c24be9898e2ff45f48b8517cb103c5f24be9980a171c9708c0097cb4c141dd8b9a92ef50141a244c782da2b1c600832712ed05860b08bfd098e25deabc8bd2898f3004263816102da2ff2263c327158d05b607a8cfe82c33014600875d02c22b1c1938bd3160a2e6a0b0cb9b18021a1c5ef84dd02c22e140b68ea31a1a22d442488ab11aa1f842e382570f120a8431e8bc308022f4c1fe88ef098e0a4c20283008c7b171c540416d85ba0b9c6128bc282c330043438bdf09ba17c43b2875d119e34245e98bc30c7a05841fc8725277105866008327158e03d45cd8bfd0eca2f9475182a3180a16d44bc89770b8e170c0b68b8517d2510c0e880e104ce05825f2c2dd17fa1a1c5ef8c0109ba1dc4210897912ee0c9c56382e705d2) (ReplayFast.packedGroup 6 0x29fc70d8a028d471aec2f88519088a154443f83f506a60d7c75b8275220e431c0988f4f0e46221c3514f4f8eaa513c12e89529d6f1dfc2208443088a51242d5823b0ec61c742b883950eaa26644c38953135205f436d83a104ba4e5a43fc77f0be21104221844510fe437486d8eb721c2438c2e3855d12a651242d5825d038208ec11e87630e3a1d942b884db13323e2c4c9487f8efe1aec2f8887f04ea3d3c4a9899d04ba1c8c7abd3851a0b34144554f4f8efe1aec12b93851156235439e8723087e43bc4e093e3052642d243fc77f0882110c222885d289216ac118823b0ec61d642b8887f07f60fe44a989a9133217cc0be825d0db610bc1cd939690ff1dfc51689611316287c36d817d04ba0ff49cb887f0be53d268ec93e3225d3cf64a785fd14d53c9e3c6878115451bfe46f86fe948f1a9452340f781ee136a78bc7250e46288a78ac4130832041c4f24f05951a21745124eeb8cee19e4774ca611d7627922ccc327064a041c2f989590b3227b2762c0e912713a1e2ed89ac9c7733cc2f94e358b0e05ca708c67914c936e639187810e81342601b94f899f70e6c9a988ff17d71b941c94be990021bd2544c10713b9293e0198f14948f04c41e88331250a4bd2521c1cf07d528de1fa8a36947f09e401a809f27f128ee3bf9526946f1094a5685f293b33aec4ec4a3387ea10942f98a158f2210b24c7c6332ac1236e22184450eb216ac54b46f58c861bd23d1ce1b15111b065088e1b151518a620b841913a117f622084432af517ce2f98107100a3c922f9c10713b1165e21f84430bb2045e07084b6820f041c08b92e5149e17cc50a8725131e165c5238ebb146605b452184dd1c7517ce083811725ca165c5278a47131e3aec51984450886217451f816d1486095c26e8e348b2f041c08b92e5149e263c07a83f507f628549e382e7062e1d941f683330c52103614982f381b20c0213ac55d0d8226b20bcc0930911045e9df8107822e09d408381790be5060e2018e8682f30bcc0c18179134a25fc75d899309c20eec21989a1146e34220bcc2f30b6a103498d817b04b2105c1bd8ebb003e18842208443088a4b9c982936d0f460eec3ad87590eba0aec73a8db9063a15c407189c50bc235f42fe88a910da1e9c4e489bb137e27044e593b70b2e05e20c1ca3b081a060c98283bb12a917ce08381170be6236c1d58cd712fd17ce4c3840d260a0eec4d94183881a0ef49824107822e09d41798183020e100475d8441088a55e42f98a6b1462284455180e9082a070c70d84df15162aa43c487e28be73aec2f989fd11b626ea2f9c5f32af22fa450288db13892fa61fd872509be38ea2f9c40113ea236c4da41078306100417982530b6a3aec00f8621088611141bd841702f6102cabc85f3020e286451285e701d2137c68688a90f4e07040e28a230b661d643b28b0508620aec67d410782f6105c12985b51d76070c1fd8be914c21dfc94f810725952fa61fd81c304a6179c0748b7d11ee52e43be877f153517ce1298a6b14622a8c2f380e903862df445a92e11551060e1798ebb030603a4679896683073aec53a840105e6094c2da818319e625f44ae89610e4a0fec0e1840b2af20eac216897112ea1d6c2f992e083073aec53a84010306070c679896094eb17842f285e714c2259c2bb8a5883073aec0c188b519e6259c4be957914ea25c20c1c41706f610041298625003e1884220844510761fa40ba818317d20aec5f58cf312c219b49f6857105ba350e3b5831897d725f42bd8a8a97d318943108441088a33cc3368d430ae125964b7885d12c124be220844502f605f428bca05076b386c54142f385e655e44a242f392920bcc48d82571d7624d42da86770f1213742fe88b1125e252c3c88ebb126a179c2208445080224ac20a851711761b6420583b50862249c11986df0ae224f2497c7890b6a0bcc48d82571d7624d426e85fd116219dc2f38441088a100449584150a2e228645d86dd0db61eae4938e1b1279145e392894e85e73aec49a85e70b6a110c22282f3124e105c98d894b0f0a1b744a4867709ba131c45488b70e3a39d43d544c78f0a17da179c2690a2d09d608b82f304e90f26413948084eb247c263879112923aec49a948b0792166413a824f046209a42168917128a512448d83f50f1213744a081c50b764cec0a785811271131e4a48ebb126a247c46d944d12961e0c2f38927082e19dc36e88a1116e22a426e85f71de6131c2c189169143110c222871d0b561eae4a08723129d131e49c84c711f22512263c5c50b6e246c74f894085e7045c26382f28f471e8c54f878915491e8e3c18785153518f65548a3114d62a5c556897d142219dc3c184150392179c074872904b23c4a28bc40d1141131e134840f08560eec07088cf0eba09a4207842b003e188493984c689db18946f686d6898f131c18e42f3822e39fc17988f917d213b431e85168d831eac551463d938216ec4e24517822e39fc47c8ebb1d2610fc78242f3925e0bcc4b244edaaf2236c1298401017e3aec749863d09da28644fa80e91462178468688ab116a1f8428b83f5078e24bc4b08a23038a2df228bce110a2e1e8a276cebb1d261b0427685bb0fbf102c4978a9689db070c20080270c4a236c1a284ed07ea1f7c95b814705260eec1b744ed8386094c27687e11156))) (q (ReplayFast.packedGroup 6 0x41c0e28723115a1f6418681a509e605ec1d081a689e718a44e880e703f34a7c0be8f9c834b1dfc2e381c504ae4e1445587e12b6e041c6b887230be60fd418681f9115a1f64220844506f6386c1d9817d021e06921d9ca87064a277a186c30d053a2522186c77f270a22c42f08441088a0a7449184190cf2228214ec2710efe4e1445687d90882111496f875b08560e6c1d581a729ce05d40bd85711401071e0f180510b8e1dfc12b938511561f84454889b1162045c2f0851912f20a744b78723038a071c2cd8917061a56dc6b881070be60fd44ac8271083225d433c842b11760eac36e895c861b25e42e3877f04ae4e1445588d5087e04b418683fd03de17cc06c856312ce25d426e8b41267a4252186c77f04ae0c34965429d887e110c222885d0ba225842ac83fb0386051c0fd41c78b8e1dfc12b938511561f84391829d061a56dc0e3430d8b8e1dfc12b9385115623540f78742853b1dfc9cc83fd038f041c4ac832512e9014608b843f088a01440e3895280a3045c21f844500a2071c4d4405184ba078c3bf81170be2178421f84410886111402887d50fb222444568ef3270a16d42ac816f1372157442e94490b5634e44c5823b0ec6264ca608571097e43944cc405183c6045c21f8441088a014470d829d038e09743bf843f088211144dc899902fa51dc0d38077028e15642da9385115a237ca508704853b0e6c1d181070be6335c14e849512350a764c1832513490146028839b074227e466b898680a309743bf843f088a0a742ac85b5270a22b446f80511b9a176c4c3429d828e05bc0d3817b130d014612e877f0bc210d421f8445104e0144094830d02f61b7493a90092902069c380827f025618b43208055028e00b495285590f9616d440081230fe64e14365829d115219f4a60430d887e11144c381c782de176c2ac41298d3e1af43804051904e225412e949100a2069c0bd8f9c80a309743bf85e10a3210fc2228147005a15642da9385115222d4028812902b21f2c09181c7076607247ce829d8dba49d46348700838f10d4221844510ba174c4c58905130e071c94e948080a3226c2da802d0a32110c2229387076621742e9898b1372261ca60870524ea2df4a40830d0c7604ac028829d02b21f4440343b38ae629fa0f1c1e31d0e110c22283b3038a070c54b845b90ba28c21d9c97d04ba2ab43c281e30b6a4e1445688950fb222a408b83b3029205342b9897d0d162ab412e89130bc210d454590e509e627c475d810714d6104c1d1845b0f4e51dc07480eb1e3513ce20c87a701ce03bc79e43b384ba1e142da938511561f8445687d90d16069c279839b07ea27342a595b283c725f45568785022e10fc2228559028e05bc4d681e311561f841d98e7e8d171104222817d02f61b021d9c9ad076609742f884410886111405f81f90b7609d406c9521289216ac4a78a31047608f43b18765082a15c426d8a8b14d63a4c07487e2876707040e29449152d078e3c2844108861a2c7798a971a7229ac26e8aa8822f10fc22181e30bb6045a0f1c1e3155a25f435d89ad0a921e1412e85e10882111435181070be627c420c8ddb11c626c41d089cd1422386c545817d0fbe22a446d952701c6039c077894f14d649dc1d948db88322a5c46d9449076607044a780e70f4d1f7e3c2868b0fbd376e3c2825d0882110c22288b10d162a5ca2485ab1a72070411d876314d6376c2b8817d151526c63c28441088a26c2351c78504ba110422283a30d4626c6380849111cb1b7436046a391c6239445888490d1610a4a9083f71461078e35d843f08861dfc7b1854903c63aec08386a31362254c4dc899307461c0447188b129de246c6dcc0d9096d26c6221844507fa4aec2e38f4f07461c7439185ab12dd1a8e221844513520ff42e38f4f0e3a1c8c2d58a9283c71a8c7b185490efe1aec2f88443088a3d5c2d5827503c617ccab89179115a22ac45a88df11aa21244d889a915260ff46dc49b19362254c4dc83a30e0126c61fe8f991b720e8c4b741e3888a110c2d585190efe1aec2f08f6b07ea26c43ad81e312f225bc4a9895912ea1c8c34583fb083219e445488b70db61b747cb895c83c70fd422284430b561dfc2f0825d270a22a445588d5160a0fec0f18f8315261c8c39e4f8384ba4e1445688df0eb63e0c24887010dba3e5c7cec57314013e5e22084451c360eacaa18a1e93bf110422289d11c36277a7c1c75b07360e840ce8f8313aa550c4e84f838eb6106494f80e301de49dc50c954313f92c164d48983133a26944dc84190e4656724d8c9b1160a25fa4d8c6bb1ed63e0c1fa877f03c64b7c582932b1f2e247c4d880e708324a7a7cbc43f033a066c820904f06c63dfe9f190309eaf1aec2f8871d0eb23dfca2482751e9e3d5c4a983fd0be63e0e58289549eaf1aec38e877f04ba3d5a4dcc441088a1b6c36e89b89eff1d9438e87630efe17842208443088a070411d823d0ae2136c7bf85c712a626a44c189991326097420c817d0db62d0a7bfc4410ec6111411d857104621d6438e86bb1e9e3dfc2f9917907fa22b44a989a91332237c1d184909eff0fd421783bb25be247c4d8832513912d0e3408b429ed7110c2228f4f0e3a1c8c2d58a93133a4dcc4b74f638d46176c0a38eb68d471524351816f1d6f03846d4488788821114aa494df10ff) (q (ReplayFast.packedGroup 6 0x110422286770eae22ec3ee883d0252253c0f185cd152e240c5458e1b0aee28444be83a10d164f42094c5e70f46027414e84150cee070c12980e925f21a2c2c3897c824f110c22285b50b7e171454b8127154502760ef800f0886111404e85b5099617042e48a71024f51242d5811784621d64303409d8262003c08b8969013a095c12a825314ee17ccad58938813b045c13e8a750262003c52a87e307f61e8c3bd87250386105444489dd020e228433a867b024e20ec04e939f0fd1049e3d1877b11ee2a0204ec3fb03861f9c41d81fd02524fb404e8033024e0b8c9f8815691430fec3bd8725038610543ab94c70fce212441d86c303fa04a47d48a4f1a81222639284150d0222f446a8a8084fb04c40078ebb0bfa277449c832514f5045e09887e307f61e8c3bd87250386105400782511d1a045c4ee827d14aa14c42fe80e7127114c62208443088a4a7c53b861509ee134c072867525f109f62f38b42822f003c74682510f463aec0838a5507463b4408b85e714ee211c117816d1d8904c61fd87a30ef61c940ef8625001e1b5c013843f00321114362874111d623dc41988491a820cb409881732116009c00781df003205cc20585f31f520e6c47f829306e904c600786250dae1e8c098877b07f61c94362874111ee212413e839b077a3ea42f9427d887e0fec362844521161dec392874111d620cc6a0832d05f60dd2098c00f0c4a1b5c0e187250f461dec1fd86c524fa1d0447588331a8223d43f288f1111a051c9fa85310a5e07fc9b08253026217cc1de827d06ce52b213ec1b7006e02740cc827d086a11046199033229e015c3cd807890ff52cc48142258f0e0e8c11247e38f46003c22084450fc5176e84a85db213d208e27893568fc71b6c36e8e7a82f310fc22081788abb1ca42f184150f46003c2208443088a24e496685b7127a157436e87e3116e22a426384dd09ee24d23f1c6770cf224d475d89228fbf19dc34089e88f7b110422286db0dba21fa3d5d099214a148485447a3954a1eac4f687a3064a252a3d5caa5020e0c9c4a587a3900a272a34fc4bb0d3d1b2e21f8445244a14b492c46a3a20a1484875469f887e110487b852121cd19f62208443088a43ec87f84bb21e918ee296909d041643ea314c57702e5176e29090a28ba7097476c40f78882110c07b4517882a10644ea426784ce0354a3144f3864e28221dac25104b2246a14ec441088a1b6c472426f8886111445b94c10e463c120fcc6250c42110422286db0dba19b470d895c838f1014199836e829b110c22288b729821c8c4ea885d13c105263128027020e17cc9b1826f077a102c21783730eb64ef41a2400f8b06003a051c3c10526564a007c00f0afa028c4d085db1d3103ae22084450db61b7428b40e58bca178c53f40a3801e028c2be8aa28147003c2be8971153e028c4a280eb13ca17f453080ef0d020392075c0a30ef609444978911086a110422184451d76041c53083fd0746045c2f38843108e20fc3ec87e5107a1a840a4814d15363bac072822701d61ef40e38a8d10ba17442d58a2528921d8ca60823b0ae21b6c54141e3887e110c6dc41c78b824b8c74281fc8147028c072819d9dd62a6a0bbd4111ec9045e1d18fa881cb1dec128892f1e2a1104221844501ca2a342e894490b56070411d87630e3a15c46898a8281cb1dec128892f1e2a110422285e30e4607141178f131176281436d83b4814703a40738ee880a3110c2228964801f071c0f18051022e003c05181070be6171c3bf8257270a22a441988ad0fb2077c2f0843501ca2a4c48789e1083206740a3814d03f23c5c51183fb1a824fb40e18f4f0d3a0b7c0bb840b0f4e086c073894083f30ffc0d28a0310560cb41b983bb138106961ff83ab06660dca0cec5c70efe095c9c288ab0fc222b43ec8441088a04a4511815b034e539c0bd887e82b70ffc1cd83a11382280c1998bc882530fec9af40e58b8e1dfc12b938511561f8421f84410886111442e85d10ab251242d58147038208c411d87630eb207ec2b883f507f6287c217839b29cd028e2e3877f04ae4e1445587e1087e110c22292bb07462a4c42e85d1145a056c2ac400f8b8e1dfc12b938511562354391800f0be60ff43a1400f801e0fd42e3877f04ae4e1445588d528b9003e2118107034a051c0a681490b8e1c8c3bf8257270a22a444d81c50b364b8c45688950bc2146421a829d025207e4314819d01c608ac05180e701d2039448389d113b6003c4158c051112533a0fcc5c70efe095c9c288a910660eac1b98379065a0ccc1498d411369067612b85c70efe4e1445a85e116fa18a40fc41298846041c2e3877f04ae4e1445687d9116a1784094892304e2086c2158b7d07562742094c1490b8e1dfc12b9385115220cc45688df0fb222d42f08441088a1064279929f16fa05d40be819d025213ec44488230ff235042ae92df0eb61d642b88f971401158e220844513fa386c52c455d888211143d544f381de038c220844304360c3626a8934843708ac071827101b2086c215807727250a76211810713da106414e80ef01ce299c2b1894a853b095c9c288b50bc21104222929f16fa05f43d18a0c834b171c3bf8257270a22ac3f095b71ae2041c2f983f5034a27b414e894b064a2a920d2c5c70efe095c9c288ab0fc235c41fa95b70be6) (ReplayFast.packedGroup 6 0x1b5c01187a3004e10fc00c8443088a052490f92230d8a14742928a31026243a442e8a9709e22a2c0ce86290bb9067622084451c3628442ec8165154625f4094825d0d160e849c141498c4a003c36b8443088a06740a492510a3604c42ea8625001e1b5c22284430292494428d8131033a1764312800f0dae110c0a4819d088a494428d81310a4643f410691ff088248ec7f381c9037228dc8ef41c980061e8c0078441088611142c58e1b09ee07243bd81fb01d62a340fc8a6083f71e8c3bd81fb12ba280c12e95bb269217ea0fdc7a30ef6000c01186dd0316259c02881f9897e543cadd418b8dba062a0e4caa312fa28443c2825d176505260ce8625001e1b5c3d184410886111436286c70a4e14842968131247243ec2ec814902ca2a8c732897d0b1621342ad8e1b02521e6450888ad25660f220cec625001e1b5c0138019088611140ce81f90a4e14842968131039243ea0fcc19d0c4a003c36b80270032110c22292510a36148c09890fd039338d42ee419d8c4a003c36b80230f46009c21f80190882110c222885d1462262c36285c924a649442e68523144a43f412b8173036e15ec2448a1f0cae1b6c9a7414988861114290863a826310fc22184452442493c2909252824f10fc2218445243a1484924409da3e2148490440238046165c01187a3024e1dec04e800f132e26e409885f307f2161c4a983a304b63cdca344131801e009c00c8e350b0e027400789970c4a1b5c3d1843f088a254c0988987074220841dd897e8263027400789970846041c09387a30d8a1dec3928441088a386c1d5899925d617941fa88f90b6a17343a08b0511d5008e098809d0f46049c4d0800f132e07f40838023079e0bb42f986c50c4a1b5c013843f003211140a491ab234a148c8618cf302e5052604e87a3024e2684007899703fa17cc36284cb0e4a189436b83cf004e10fc00c8441088a33cc0b9858b1e9e386c1e8834510c646e2098c127001e04c474f814914ee2a342de819c829304c404e800f1d363a7c3d181270c4a003c36b83cf004e008c21f8443088a1b142e181fd267e0524083834505da47048d683d12422082425b418b87423922098c5b50f46049c3bd8725082a003c2ea81490262062c3f18a7713fe17840fd8189020e17cc52a89dd0d0222ec458938504ba15ec41a418b8b6a175409881490f46049c3bd8725082a110422286c5033a17840fe81070be609f436c86dd0f7a15c44e881c902ea062c0fc825d1c1a4e141fa88ad11521f643d38a0901ce086c2ae427d8b6a09f42f086c50ef61c9420a88b711d61cf213ec1fd020e1104221844509ee087e3ef8e1113b507f639282631ca507ee1fc839f1da1067609387a3026205243928415151a28142f18a9b01d61dec77588b911be15eca3483a112e104c60a481270f4606740988a8301d62a3450281e3904609b42724131829204c40cec0e50f46049c3bd8725082a003c3f18a7714e229b44ff8189039229540ce884711761a044ee810707f207ea0a4c7a3024e1dec3928415001e11042228e1b01ca05243f18a7714e229b40e4818914aa067441c884711761a044ee810707f2212c1ef839b137a0b74a14419d9162225c41e93850bee4ec410f84bb0ad1062675d85fd13ba24e453d94e50cf24cc20a4c441088a386c07287a3024e1dec392841502922a0c0758a8d09ca20f40ce88ba829311042228e1b026304c409387250c4a003c36b87a30b1603840a48ad104c2098c49e85f301224b0a0a4c3cf029104c607281270c4a003c36b83cf0f4604c40c4814987f20594051814883134b3436d86c50ef61c94568874104c2098c4758941020e53042fe89e10d022972098c00f0b15049e04e87a3001e11042228a7d135a049c70d8a8b0b2e2a8c9668ebd152d049e3d18415001e29f404e89ad024e28440c48aa30b9e2a5c09883cf0b0e17640f1863d129d04c62f1829d0882110c2228ebb13e22aa409887831176225c41184f71515062604e89ad024e1e8c14e800f14fa10542f0878503fa2a5c2db92cd151604a445488b704fa29ac75d818884fb19dc55441fd813a3af44d641fb873e212a0c4c13113e104a62fd825d0af625f2093c443088a1c743948e75152d0276312800f0dae0f3c3d180270046110c22281c3013a29f4093812915461e1412b9385115222ac45a87e1109207f438e8729152e16cc11d82e3020e17cc1768189068a0f4c0fd9359028e25f413e8dd887a710fc22283d507a6461c8c685212311062604e82e30be61e8c0948aa304ae1e140078a7d024e4e1445488b5109207f438e8443088a1ca454b85b304620eac0c483f50855062617185f3013a1e8c0078a7d024e04a455182570f0a4e1445587e10756070c31286d7079e07ec9ac814712fa062404a814885c71e8c04e81291546095c3c2800f14fa049c9c288a9116a21240fe871d088611143948a970b6622ac3f083f7217a212c9b0897d0736051c99a827d812a27320fec8330f0a178414e81c3082a22dc09889f1020e0fdc425839f07be0e6c50882dd28522732098c679155104a63d1809d026204a43c18aa88263110c222871d0e52506c54b41298f46105404e800f14fa049c14e8441088611140948a6b1d7618544f88aa909ee039454b867910fe2a2a094c09d1552179c3d18415013a003c53e8127053a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29f442e877b14e2178c3918129026229540c480af14ed04c60078a7d088a110c0118a1d10ba29c42f180af0886002c21f8131243a04c400587a3001e29f422284430046287442e8a7114ee16e426388a90e46178c3bd87e3025222dc33f867b121a10d40a4800f0016189436b8443249904c60078a770f46002c53e84450886008c50e885d14e216e426385e30ef622a439187e3025222dc33f867b0c4a1b5c22084c3026249043d1800f121a10d40a4c6c30d7a1fcc9b84131887e110490a412988261064544400b80461e8c0078443088a000c00587e3143a29f442e877b14e21c8c0948a77029204c452a41499d76062420c89dc8263137453d4129801e002c53e8003015f165c4cb800f088a110c0118a1d10ba29c40e285c10e461e8c3bd87e3087e11042c389691d1a09440578a550252277408383fd074605dc788412988322d0a057c2511d1a11042218ebb09aa277407184190a61002e312800f0dae1e8c0988149001602bc0e481290a4607f42e68209097607e42c3815b0f061dec554415b8c4a003c36b80230f46110422181a514ba288c4ce8a9700a255eca9783b5110e056c2f941a5804e003c00c81730c4a1b5c01187a30c4213c45458a1f133219b4a9795350be6069450042098a46003c0138019088238d487b41fd829204a429181c9015e002c0988625001e1b5c01187a3004e10fc00c8441088611142ee885d131628941048a19097643dc0b981b70af6122450f86570db64d42094c1c9015e002c0988625001e1b5c01184410886111492284bb0252177442e8a25143255ec0fe41298f4604a422081c90c4a003c36b8445248a04c425d800b015e07e42c38445004e003c00c817322161e8c3bd8441248a12ec80285b5004617341078723041a166c44d88eb2b75083e4ce814f00a108363bd80030882110c0e287231326254c4dc899909a6524433a9518825311040e48625001e1b5c2229245026212ec057800b00461e8c2218a31135a21742ee8a97038a04a20e4c00b0f461b144d684450886008c518885d152e071400780af0bba05242968521004e00640948e350cf904a64d680030882110c0fc8a6b15163aecabd84d513e2253c071841904a6161c4be868b1d3902be0a481310c4a003c36b80230f4610fc2208443025212ec05786c5146229ac25b84d509a60bdc11e87652b3102be00581490c4a003c36b81c9041a11140579262841b008c0078443088a09d4265845a815f052400581310c4a003c36b81290976072401187a3004e10fc00c8443088a146c99f8173041a286442e80ae841b110421f8445267e06dc2218ebb09a6028423c41c98c4a003c36b8027087e006422281c9041a146c71a933e841b009c00c844524c614a471a910a8393003c0138019088a149c290852d1c6a441a094c441088a04a42938521248504a62208445248a146c92340d78046515450c40af84fa13c452e400b9d32052401187a30b6a176400586c50a4214b45188aa3039e101c057897d04ca059410880d707a102be14e8441088a097434585fb115a1f6444a81a70ace0e84360400b8bb205240988625001e1b5c3d1844108861114094924509760724005858b0ab613dc2b18a6b14c2062c4b3400b8076051c2208445248a077c21f8199041a41740de8821041e429c04f800b22ba28dc17d920c801700ec25d80af14de213442b86110f321f4c230800b02a1083e222820f146e4832106c441088a491402b820d096a429a106c09f03f704443da41c982921104312800f0dae11140949245200a077c2ea85d90b6a04c4885820b214e027c01b81c9033206dc82e811100ae1ed2094c5d50bb204c4312800f0dae1e8c094821b09e20832094c5d90b6a110425d8fd302522a3426e8a90825312f4001859509e207ec14e8aa315161e14998812883f7000c22084450ef656ec47588b70dba03ac26e8a871c3628220a4c14903f617540fd81490262189400786d70f4610fc220844505c61b1454b85d915460f2490b84bb14d617f41e8c94f09c62aa21e4c6c50b6a110422184450a4a13c454584f7033a1a7c53542e38c4a003c36b843f088a48c40a481fb08861104986821b09e21764106c7a3001e083413eca6b0ac62964530818b0af6259a106c441088611142fe84f7127a0834541421b801e1104221844514ba17642fe84f7151a2504106c4e328fd07ee74c81498262189400786d70f4610fc2208443088a05240fd820d04361b144d695210b7e48b490c84f109762a2c27b8a6a843710fc2229235246216344ce85c92a410836312800f0dae008c3d1843f1462288c36285bd246907ee312800f0dae008c3d1843f0882110c222885d1a7228c450c86c526190526312800f0dae008c3d18027087e00642218445029248c43628a31135a21742ee858702e625f40a790ec8293189400786d7004610fc2208443088a052498681fb0bba217450c8a25041317f40fec92b09c628a20fdc43f0c4a003c36b81490886110498680230f46009c00c85cd03f207f4278899d0b0e05cc0fd805083fb10fc31280270c4200644cc858702e619b40fdc14f21e507e62208443088a156c27b85770ac629ac4c9953512cd05260988625001e1b5c01187a3004e00642208443088a1b142928a3110ba2a5c2ee84f1151613dc2bb8a6b02e61a7a098c625001e) (ReplayFast.packedGroup 6 0x549c4c940e580160e6c2bf81290bfa039452a412980163a04121844108860c32072c00b07361e3c7408175088a110c42e84411c36039420985fd14ba158c53594671326374c0e2929681af002c1cd802301d603bc094858500161114221885d01ae049c4a040d780160ccc5f582a1052e3a0411d817508260f3c098894f124625142dc868101ae45e448d88a9080e2054a8a83ea8263002c7938e81048605d4222844310ba110470d80e504b6104c0988aa30e464c1c4d08275038a0ff43d388eb0e8504c6793825b088a110c42e8131270a16d474c82748263002c1998e8102ea096c45687d9080a0a4c0e383710e1e051ca8182da8253002c1cd83331d0208ec0ba84450826108c221885d079e06244e089cd0f0204a409889c481df002c0758023073603bc740833302ea08ec5f582a1139a05242c289c482931e04222844310ba27042098131aa4e25fc203926881df03bc0758023073a108c1e7839b031204c419089de8263002c1998e8102ea104c222844310ba04a4793813129de22b4446832113c227c4a9385b91306101c14981c706e2051c0b786bb13ba13c42974131820a108caae41298b0a002a077c023073603bc005844108863a0412181310642276a077c00b1d7604a2075c023073a0e6c00580eb1d7603bc07489fd025326ec150833317d503be011839d001603bc4d98927024f19a40bc40f7880a0b9c20640ef80460e7412d80eb1d760e6c005833317d60a844dd89cd0f0211042228e1b00160ccc5f582a1137e110c42e89c1139a272433b87230456089c00585850b0227144de85b909ba167427884c504421592075c39b01d603bc07184410886039c074813113b503be075839b01ee03ac071839b0882110c0938129124603bc098d58f09b504a600585fd01de16144f240ef81de0c8c53240f793e2253c07780f714d5049e075839b24da049c4f480ef14ca03deac780f6824f1e34222844310ba0e6c005832313c216e48bc88ab11aa28cca2e40eb93a2039c07789270bfa27f206bc94f147604c2057c6e5072d01463bf938480470e6c2f983ff001f2854005c023001601440948aa28017008c07589ad00a22a8c06b80af0016189400786d7004e10fc00c857712fa05cc0a786a30cf903ae02880230b2e2a8a011c127015e1e8c362877b00a2035c2f3800b0c4a003c36b80230882110c2228a251e2a03ac42e8a8d2b764904475826f09864932098c443088a250442e892a824f15d40944051801e110422285f10292386c0288177075e162a028c14d020e110422287a3001602bc09885c3098e22b446f81270f0a189400786d7004610fc37e94690cae0e8c0c0872300a248ac92c84890a4606dc88241818f4604c400580af0b86131c3c281271a0905363d18785001602bc09885c3098e22b446f81270c4a003c36b85f1029206041cd81770dfa195c0a683a30826108c45880d70046110c2228189033a217419981a50bba101c5e441a58bce10fc2208443088a48d4923926324a64704317863f098609fc459867111750676a92896083134d8c4da833319f5060622084450292386c3d1800b015e04c42e184c7115a237c09385f128d212440bb83ad137d05360a487a3001602bc09885c3098e22b446f85f10be60534a3483ab02ed05362f88149073605340bbc441088a386c01187a3001e1b6436d8a1f06664f2c2c5414d888211140a48e1b06f617c4007814d1d220e920a6c7a30f0a002c05781310b86131c45688df024e1bf406b84b9043e05241bd88a910da205445885e70c4a003c36b8443088a20b4417880110b205dc42e8181029a22ec077940727ae1c8ca8086f5061d06062228419200a278427889de82ef008c3d184351212145c51488bb0cb61964390871f0c3905263d1800b015e04c42e184c7115a237c011814913ea1b740c5946912c20e7c71d41498f46002c05781310b86131c45688df11621e1406b85e70046052420b86dd031651a41cd839f020e17cc3ef88bb0e4601441ff94ac82931114221885d0f46002c05781310b86131c45588d5024e1e14add8a028263049c3d1800b015e111422180231462217454b85b7098e22b446f89b10c4a003c36b84410262284470d93ab151504c61d0839f12fa17cc4e683ff078d049e3d187850be2035c2f380af0016008c21f84410886111436286c70d7e28c414e885d152e16dc26388ad11622254093848d0262284420b8823151605242908595242a130c45d4149888a110c0118a3110ba035c057800b0c4a003c36b87a324aa1b2c2ee819d0cf904c622284431462217454b84350882386c1998a8b09e248f42b391bb08b206041d340d781ae02bc0058625001e1b5c01187a3087e110c22281312456496428d852324ba1a8c0a4877b02ee2864530885d098e297445588d52b7505de00784410886111426a84d309ee08f412187650b1616cc0db81b902b73ddc2ee41498882110c2228a3114d6217427b8a9709e22a2a098c0af0f461b145358ebb0bfa27c44a783251551035e05787a30882110c222812909ee07e413585d901ad04a62c380af0016008c3d1800f004e0064221844502521b145188a8b12fa21742cb8a9702e63ccc4d64129815e002c312800f0dae009c21f8019088a48ac92c85230a361a8c92e85d902e502be01187a3001e110c22287e3143a)) (q (ReplayFast.packedGroup 6 0xff44c24017841e005a0d1c28705060a141f683eb0ec64a0a00bc1a305020a1c1b8836f002e154443c41a38776068a0fec2692819068e071891d064a271a00bd31b050e0a041df83cb06de0dc436a801682031d743cf40e383fa087c071870704de040426f894681c7087c0fe81a3050e0a0c1428707297a0c5c48e876b0cea1d743b2894701c608f411a945f07e6509c3c4892d04c624a449285e104ea09f44a6829d0822246214ec72504c6105c2f081c31a1a171c454917d10661e9c1bf83dc84fb105c1438283050a46c48cd827d22e509d61fa820d04e9068e14e81fd05060a14a5e83170eba08d40d19485136d068e0fe829d297a1daca2f828505060c5c11a875d0346509c4fb41a383fa087c14e82c3148a1e240d1828305020b4477f809500ee258ca3986691491068e140828307360f041e1896303462922161d4bd050a0a0c18b82350eba509a0d1d4731de601dc45682d511be068a14ec21f03fa0a7419389c705860fe455342c385020a0ca5e876b28be281c763839b073a0b4404a8972853b07f4193828705060a14a5e83170eca54f451341018202298a10fc21f03fa270c54c8283050a1c1ca5e831712861d7411a8327284e290213ec3d707b20e041c192f884df087c0fe810104fa09bc4a1427d843e07f408084e309c2297a13ac92d12520fdc48c426f89ba24ca136c5d924e5099e121831e820304043438328843f07f4a5e875d268e07f4a5e8283050a0c5c11a875d043e181a113c26d1205087e0fe8707297a0a0ca238285062e038c3b5945f0afa0a1c11e876507e619d42da85cd0aea089c10f894d124a24a449f893703c624ea113ca6913f6294c52b8a1703c6296a10fc21f044e26144c4899b132a078c4d54227844e28844f98a1b144e28bc20b86df0efa52ea113c227140e2a3c55381e314f1089e19382232af22932111c1c3082a094c2f387250efa2a0447a88eb10e608bc45b85610c25078e36f81e2843f2a141939579147108061408285060202fc100420d81c21cd20fec1fd13ae279c19389af100a2482104c287050a102452141fd93de08341118981081e279c3be820903fa274c392873f11e233cc4ab820f12420964113821f139e0a0498d818913d5088e2058222844f087c4e78cf312ae0e844f58aff135d088e0fe89d30e4a083410792e71242278c47689e6844349d441b8d40843f0eac143828304370e4c1c8875b0585083610683f503fa274c143828106e20dbc4f783fb13024c6c0b78878841f0a0414282f2841b0eec4d742098d760a1c14089af0776102c1b841fd850e0a141ff81f987d608c448583ec8047076c01141c98e8e1d243a241a584ae2c22028c2511a82171c41c88b100a10676005822283131b740bd87d9104e237c0d392750e02051ca4741818c6600c41be87a90de905e632582c9264105dead684a721c90536384870d0eed052632086310cbd04c63718654820f16fc33740f7a112480c0f890de804f095c12a82531665008e14382850e5e0fca00fccd3182232d495d8cd88033335469d8aee801f13841938cb28017007c01380190be6003c193878b0016162407b8023122e24f4936817d1d76247c49a95b109ba4f72011c027001e00642f9878b001616042c480f7003e17f40118955137a26ec4df84dd02fa4f9c3a58f2500ee099c4bf402780161614013894500462712013c0190be60c9c00740198016161400c8aff13890066005858100322bfc4de40198016162400c8aff12a9006600787890846041c00585810b1203dc00f8027087e00642208445077e4c6c0b988210e1e04c40a7940b0e96433c86690d502f605f401883b30aad04c6005931b15fe25fa077d3c5047a49a2007c00b0b1216144e48a9b12ea04c40778949001e28244e4801f001649b43c68ebb1afa4a1c03b95b08263272404989750016161454d825d01ee003c796858114f6007c21f8441088a12243878719204e069c3ec88ad25922aa2007c00b07622724005800f0047024cad8400f804625d422084451c362a1c0be800f0846002c00f8949029201dc2c28a9b0f1a4f9c4ec8d7c801f002c2f98791020e003c9b182c3015d003e00585f30262003c72d41318cd2002a007c5f30016003c3c886e50e360d5c16d400f801617cc3c886e5090e1c6c72d8353001d039636f8822803f007c0728130803f002c2c4801e829356c4005401f803e245c4ba800b0de21662098c01f12aa008e2c4800a803f002c2c28023001619a432b801f0bfa26ec4e489c5025319dc9514023804610fc22084888047007c011839b00163b042f985850bfa024c4dd89b5138a27243c6825b09ba17fc45588d50f1a002c2c089bd139a0fe42e194b8824f070c43340f78af2002a00fc01f00460e6c07b85f3001616142c085792b6226d44df89bd138a42f43a6897f1d7a270207bc00b01d71e44550401f801616040cc839b2656121c00f86e501d649b42f9879109da1c6a00fc48703320e6c07b8927003e13cc08340f783324cac005839d01df2bfc2f9401fa656007c31082bd192a0b4a075c2a10f5d035e14982d08047008c1ce80d701d62824193892681d7008c1ce80d7136603dc4e8832314110396093800a81af03bc00580eb0046096c1ce8413088a110c42e839b08823a040ba824301ae0394793958f09b624d49838a5d14c2) (q (ReplayFast.packedGroup 6 0x3a9c31785988aff01640618c6f0b6a090411c821316be15fc31684f90a32166608795608b2f31bc27c85b50ab2401c0618e5f1c7a38bc47382fd1c3d165622984f88aff17a42f58e8303e2043c5718adb0b722b722b3c76d048e0d241cc856709f215de2c08583079915a67178bb71eb1159e3af823906b610c22b2c66706fd14c602c815528c22eda27cc53109f21594a5444f98bd217ac08384f90b6e16f463d44f98bd617a408384f88acb14c42f485eb0aca3c8462f45658bd217ac2e385c11ba9158e26f8d788ac300e4a01455d848e08e43879323090e06fa2adc0850051155e34c869b0d3a4c7c7b04531882216d411c824117a514be5a585c316c514962708dac8a2f015402944f7828e026a279c17d0ba513c60f98f9289db015402b805289cb18b43188f0e8997401c7ac44c78b4638c2261c25b0346547c0bd82970cae4d0410444bf9e0e2ddc1fc8b78897b0d7c3a844a78726101a248c6df26ad123626f84e11bb91216368837e833b10440ce447f825a148c27d40838c6e00f40414025802e102c01244798f0e4fa223ac78f268d10fe2e0843e88c31b140a7902a81a31754068849f096d116e03887f088b319941bf444583b61cbc20294d08887099499a8210888303fc014443f838a4e1c7c88fa8886b13847a844238c6221a220ac12d09f9104e311864b0c9201d4014440f87e60fa40ee440d8ed61d7438d4227844e0392204c0952b61002e0058d46880f002ca2543ff80162e8a1f9c00b10b50f7e005847487bb002c2cf423f801608fa1ecc00b2b510f5e005940e87ab002c37043d3801656e21e8c00b27b10f3e0058eac8797002c5814195801606521e4c00b29fd0ed600594988767002c6fe43a7801639c2079c00b01e50e960058e6e873f002ca43439380164bea1c3c00b25810e0e0059288830f002c0c34185801606121c0c00b250100a6005802886ff002c3154329985602f2187c5af0c1d09f612b827c861b0e8496c420f8c4e083a100c62704010c2e31b84848613075464742f38f1a53ea171c0031fe50b26005830301c64d92161c5e3113d0a761d08d14851b0fec683427d8efe4f9213ac6272a99097e01a8c328453108c525421f880e3ac2107c6e92ad508362f292d084130e8c7b2413d8d5604f2100c6e91cd5072e0e593fc83ff03fcac641a3873a3b720c4c787284103569c58f7c811f3bcc1d081891159009601280e306420c8c4a3402581c624b41928a4480473caca8b401783fe09d4140828300460b4401280950046023c141828105a21cd400b829d041a2f6c06a83fd041e269c4a88287050a0fac11e83ed0eca12b403b84b51012268c1048fdd1321023e00b81a304f90096161827503fe008c10f82011dfe0a0439a828305a212cc00b80e30c4e0a1c0128323064208a48b78baf0fea048c047825f06f62fbc3fc91751a424c42047c08f128d097e4ad829d141508a6071828506fa0c148cb8baf0fea200437a847f23310806071828105060a14100421f81c60a0c142955a84034464182911280470e6c1428735002e038c20c8287075a0f041e1820101aa1e041fe8229041a2f6c4a889a7130a008c1f683eb02f61b74256899b0e3a1d940e0823d0bc62d0c404899081ab038c507897b1556096c0bd87870dba087c06a83211299087e00b80e308320a1c1428bdb00460fb41f584ad152a1c743b281c1047a178c5a1880914d108061408201141e25ec555825b0f0e56140c4884284031cd43c08201045223bc421884104be235410f873e84bf0a1c14082850e3a1c941f6895f13e606245154209850e0a141f683eb04121d641188607133d087e39a8201043e08a612f825b122a03544a8421f8402087c1068984843f23bc42187d9050e0a0435d8377028e08344a8817b0d4108063c08281050a1cd405f80e308320a1c12a8fa9108e20fc42087e511aa080439f86bb06ee051c0fb82290382070c1f589f314561b74ace8a2684030a1c142871d0e4a0fb406c8929064e289a0ffc275002e2934146821f1426008c1048a3d131a07fc1e083c312c62924128877b040107fe00b8a4d0e6a087c5098023147a0b8c104898d050e0a141f6871d017e0a1c140836f06e2051c35d81ff27821d1210fc017149a087c3bd82c91491087e00b8a4d0e6a087c51e82e3050202fc143945d11ea1f94106898d040207fc128814712c60f041b742e38b8203844c6421f843e0a1c141801713ee2fbc14083ad2a620e445f5836f06e21d8c11d88792a6615542d7421f843e0b261e1829c8587038c1438283050a46141829166853b19a477f421f802e29343928281050e29243bd821f1dfe0dbc1b886570d7621e439f816911e21bfc4b1421f802e1cd41cd83c112c6087c12c8251125a03544c6421f802e1cd410f817b002e293407180e7053a08340718419131a070c11780031f190a7636e877b0e4a0a040718287105220e447a83870e7e1aec3628377146a05bc4c6830527d90a3600b873504fa005c526827501c610641438285079e008c1f683eb034608242568a3d0e3a07044fb898d0bc6170425a828d06160c14184918b06fa46541e083c312c62f0c524428d850e0a04141828522fe445c8b2867325ea202c3fa828d0516183478c916884fb08345ed4275802e09be07183031c39098e25a8300843f0364496420f93ee) (ReplayFast.packedGroup 6 0x10bc7c283ef06fa1cec61d8d4b0b7630d20c0c02f11b105e627c816900a5033624382ef02f213e40298551019a14640c08f0f1cbe13d40188f350896213440086f506fa1f020c0c2ef02f213e40298539019a1464319818109ea3c042bf8e27006223a49e9884d10ae214c09187bb11920b0c7fb87f90e763b7c1a88ee689eb192c14184f90a7215443b3876d06aa118e35c837e830318cc17784f900a614e428c81811c523cbc76b88e910a623241b38ff70e763c7a0c0c63305de05e406684f90a3206042bf8e27006223a4a5393d3109a0e845f4418182f213e40298539019a118c39d863309f214641aa81811ca238bc7fb837d11a2048c3fc41818c6613e428c88e90302214c7fe8f6088c705e402980cd06aa0d9c7aa81811c6d09fe73b81111ee905e627c80530aa200347c086330a723de428c84871c6623a442988c91fee1cec7b4836727c63b8a029c48702f2091c006876d09f216d40298559200e0e54066824b0ebe08e40df82df04fe3ad47698e231d661a749e986f11d964b140908115262d0b0e1d0953684ff401c277800d09f214642f485eb0bde055c7078f811ea618cc228869d11ce04ac0539539109a215c4298e77024623242568f750d9e0b0c7b884bb0b8e36fa0abd00709f214642f485eb02ae04ac7178f67034218cc5de8bf282af118c13f84f90a321f2c426815708a213c60d08e5e88c713e428c8e2f1ece0a7e0d08fec84ff048c27c8519053e1a7413f8a50853f13e428c8e5f03424aba13fc63308a23fb442983a12a7505e6123800d0eda13e42da80530ab2401c1ca80cd087214642f585ef1eda3afc7e08f5904fe04ac27881791c7a015c0d081570f961e5c04c84a11f4e027c0548e8305ee3cfa0bcc12b001a3db406681791e46190c02f837d08c6206c401829e89e33afc01c80331dda3a0c17c837280a7014c24382df85be00ec0188e2285bf3afc0168e3c80a713e429b80cd001a14642da85e9047209042f782df1eda3afc7d7812d00a63bb41b482151f0a07cc0ac87cd0f66160c2438fab1c7a015c0d080791702137c5bd405385be3afc27c85371f5e04b40068f6d019a14642438e3d0342014a16fc4f90a320b7c9f184f081db185c1a980ec89e313e429b8f011d5604b40068ee309f21464243844b1c4e215c0d08e2489d313e428c8617000a04b4278443d9e0255cc75542df89f214641b4844b0ece09042388357048e00343b683950b6a08e412082150ebe10bc42b87d3109a220438784f90a6e14642f482df087a3b3475c8eb3187620742dc85bb0b0608a4628443d89f214dc28c80ed02ae05640d081f3090e38da16fc00d09f2146475a8f6901da07cc05340cd88f6003427c85191ede3e8416f85510a6e3b0c7e5803b025a03347eb847b1d8600ec27a84f8819b11ec0d080cc85bf11ec16f8ef11f4200347b784f90a3216d47ea8633087a1564761900708a23d6c426885302561a7409188c91fda29441d086cc887b18cc23d84f90a3214e47e5843d089e214c46483671fee1cec7c3443d88f600c406642df88f60bbc7d040cd890e390a029c6170f3a0432006c05309f21604229800d0bda17bc99b8489058e4d12029c00d052e121c0aa84f908a616d40298559058a160c9a1804100ce0a0c1258239023e03342cc4053801a0a5c243805900a6055403382c509f2160c22985391692084c01f8097020a13e422982fd095a139416f8039000213e422985190a824f847d542df9e1e3bb477e8ef708a212ec34984e8842716d412582390bd617bc3078013023e025a058c0010ac1003621e82df00b213e4006856706ca0d345a4853709f2114c28c821301da18c49f080b103e63e1221ec35f00190b7e23d800d09f214dc2a884530ace14642da823904820d341af8215042609e41778ebf1e463ebc7c28f591f423eac01c80ed087a07cc352805f18aa05647d387cb28f6200409187971e7e1fb416f833085df348427c421389f2114c28c85b51d563bb478082ef036b04b4053c03b014d00361258239001a06d42438120836b084c2ca800d0b6a1dc412585eb0bde0c742cf82cf008206d404b801b0c1e1d7c11c8ae505fe10c22cfc2130b2a06e4006871904961dc418e814707361d7c11c859f06ba10c22cfc5e90bda2ae45598b070b3b5294585421389f2160c2b3859509f216d42ac900706ee0fd400684870472092c2f785a3095a046c120821328f61dc418f859d0eda091c1cc84ef0e32195c1cd85e90b3e102c5a28b0716222dd42dc85bb2a3e31422cfc5e90bda17ac2cf45a38b2a16d427c8559200e159c25b82ff06ed167e2d1859f1bd23f1c6f745a38bd217ac2f78dc91bf1167e2f485eb0db6167c44888dd0e061c143c287391bf5167e2489491176116762b3859509f214647fd8fab1dfa18d49f0459982c600a22bfc69b0d3a15fc780459789f216d4a4b400d8ace016427284f90b6a165c2ca8599001a3bb4733809b028e239c2ac857fa00e3b7a006c57f001a3a0a2cccc5d00b2159c2ca84e5000213e428c82f7095a1664349865d117e2314405885508923cfc4638fa68b333eaca828efc801b016427c8519013600d40f882910ffa02c43e2800c8b2f016427284f91e1e15fc2298fc08aff347427c456789f2146412582390ace0b34165805918ba0d8c2ca859700aa0bf408c857f1f82)))) (q (q (ReplayFast.packedGroup 6 0x68406680c31d7e11ec3198ec300ae558408a8eca824300b472f8293008a146408c800500ba092c3af85e9047217bc2a385330a960b7c71e8e511c4618cc096869b258a4cf40ab81211c9a0e8c5758cbb09be32ca0a8c0450232001402e854b265d011608c82470bd217b411c804502a206fc2c54151808a001402e85e90bd63e6c9914045808a0d543af8119000a017424c876d005a1d9c35c871b05021162052ce5f1ca2148471e4045814a001402e85e9047209042f58044814b17a4002805d0bd601f620885dc805b00b402c811906da0032022d4530bb900b605281190cae030c63780ed000a017401684af1ed900b632b80c3008a0794276802d000a017429e81a100fa1ec44008e6106fa05441ab8f6082a3195c061812d034213b4016800500ba17a42f5807d0f6e1f3ca7e815083cb046432b80c318de03b40c0c00500ba12bc71e40ed8472091c0df8001000a017429e85e90bda00ec31780a50302394429180ed0b15060601d8239048e06fc00085e90bda13b42c586f1260623143dc885500fa24040d085231ef10466149811882f3001402e84a91f4e027c0fd8faa82df0014257805c82330bf41ad823904961d7c21881190ee2092c178928d15c9055e71e92e91cbd01869558060821b001402e84b510c103b637881ec814b00142a4805c80c300bc02a807c80a718bc7104031813612c473b400d800a01742a4855c800b0034002855109f10036002805318de016427c851909ca153c29c800d00623bb47808f0f0d360872018c00d000a13e429c854f00a631bc02c84e5000214649f08fc11f5e1bec34d80310cbd003600284f90a9e014c637805909ca003428c8ee327c23db2018c053000a31bc02c84e509f2146446288c310aa23242248e2b1f810016030800500a602940768597200e2d2401881a100b213e428c862f1bd600ec0ab81e508fa084a030c00500a602942cb84f90a6a03b48038b490062068402c8fc11c7a3d6431686fb00c20602076c0a50b2e401c0068374814b00140298b490062068402c800109f2153407683a1014a043423e816f0ac23bb20b7c05300b213e428c862f1bd64f84427952b1de10436029805909f2146471e8e691c4d03b627c854d0062014c02c8155000a2d240d080a501da3bb471e86311be611f43fa8be91f4103b6052803100a601640aa80051692068427c85190c5e37ac9f0884d1c4e200423e86f51de102963af8239001a13e41b4842f0eda091c0298155052e0e5c0028031033216047a34031806213e428c80531692016400685951eda18bc05293e11dc5029600684f90a6e3de40968369001a014c27c851900b216547b68deb10ae1f4c01d95511ed100c60298b49001a16547b685971f02401c7a988e71cee0bf41ba400580a600145a484f90bd217ac0b48830800b014c0188059000a18c427c85191be653643fe81250fa2029407684e88063014c02c80050c6213e428c85b50b2a00c40a38e2d0ab24f84265403180a62d240298059000a00c42ca876d001a1d7c38d863109f214642f485eb27c23f0437d816902de2e145fb85bb17f900c62ca805300b20014318800d09f214647b68e5d1f01001601884f9021a00142298e3c800b13e4229800d00a600140aa829702f2030c637810d0b6a1dc4125875f047209047b68369085e08547c2831d03e6560c212809516f100160298179018631bc0868059001a13e428c85b50b2a3db42ac8fc1200e3d6434e83731c56235c3e8800503e20be47414179821a1654776410d82f200ec02980c300b218bc27c8519021a11220bcc05300b218bc27c851902f2030c5f981df09f217a42f5858316fd084e4278883109a2004000865f0df63d9c7ea837d0de907960298059001a38cc72f8e2f0df601820abc053018631bc223800d09f216d40aa94970b0606040ab8e32830313e4029858300b20794999806705820364109417980a6016431784f90a32113c0868147001a3b8c02980590c5e13e428c844f109e220c42b87d30002197c37d8f0f0a6e10f2086c00d1dc6213c441805300b218bc00084f91692197c37d85511e1d00c602984f9021a030c22981811dda00c40bc418180a613e4229810d169200bc0bc818100aa52ac2a88fc0830321ac0aa805729563f020bcc05300b205e400084f90a3214c448087ef294e215c37d818082f313e4229805300b2003428c8f6d120200c4a53885702f20b920c0c7a102f31eeca9b410d828e05e40c0900700a6016400684f90a32114c0868f6d1ea618bc85f410d89f2114c0a381790302401c016807700a6016428c810d0f6e1eec3e788570f8615a2086c02d00fa043428b4181801a014c27c85971ef214c42298fae82f3014c0a3800d09de165c0aa84f90a32114c0bc94a71ed905e60298059028e01dc277859702aa0154016807d0f6220042c784f908a605e42c6818128f614c41828f3e8303014c00684f91ee214c42298fa682f30034123805302aa0a5c11c8147037e17ac16c8b9480a713e42298052819b3e042788ed280a7121c27c80530aa203347e085391f5e1a6c0068f6d0a3217a42f58e3d02f205bc1618eed005e18d40c0828f0e761fec5bf8f8511920d443668f5907421efa161c4f900a605bc2a880cd1f8200347b68767048e1d7c2f4823904821db42f584f506aa0d9c1cb8f231eb2) (q (ReplayFast.packedGroup 6 0x384c9818efd118a030c42a8052806300b4006848700b218bc23e8fc91c2a01dc002805d0bd217b42ef8a731d9600ec09081990b1614642a48533089e3fec7f7884d10ae214c34d812d0f3222043e988c909f621940ac8e2b1fee157c0e2825103561f5444d87a72766016c26288c0805b05bc002805d096a3a0c7d5802300b200040168031167e3bb203ccf1d052101162718cc88063001402e84b50ee2092c3af823905e2047c17d928d08622b92016c02d000a017425a8e83004601640008b3f1f5500b61498eec8047121c006c00d004638f4a82802c804700c400680230736001402e854709624c8c70f848109ee4cba018c02d0de200c4387805902aa18c4330814880631bc4018800d00460e6c002805d0ebe1db472f871b090238f40228499200e388c030c5571b6501160068e5f1ca2029434d80cc80630034002805d0a3215242a38533019a397c34d8e50801b00b4a82816f1f5600b4a82816f001a3f0431a8031000a017408884b51d0500c6948859300ae21aa017c69b01050036006800500ba15540a380230736001402e82470bd217b42f5810d0e1e17747bb858a801b001402e802f0aa608e41238023073606fc016800d264601645a486f1016100be0169505005a008c1cd8ebf001a0684030402d805a389c011839b000a01741258247047217bc018802f028e06840df804508ee12c42518ef11cce046c77b92cf1df901163788eed02a201643878f0f0afe36ca017c0310de200b47138eab00fe00bc02c870f09023c3c776857f0a4249ba018c02d00460e6c002805d048e17a42f580311d56152c0ad9508806300c402c802d1c4e008c1cd800500ba091c2f485ed0472051c0d081bf001a162c78785470a663bb49aa8f00806300b471380230736001402e82470bd217b411c802f037e3aac2c581a10a8e0542017c02d1c4e008c0008657000a01740a3809b1cce12c477687ef0a621bec7874023805a008c017816f1dd900be076802d0046399c7138031005e1bc438c871301363c3c2bf852d24dd00be076802d0046399c7138031000a01742f48239048217ac097802f00b211ec7788057008a039c3198f0f06be07aa022c02d0046389c01880ed1cce00bc02c847b1de2015c0978eab086e00ac705800500ba092c11c85ef0a3215242998f0f1e0218cc2bf8ad9025a4d2c6d9884d10ae214c1f0819f11021f4c4648edb08fe13f49528ff728f60714391877b1dee3bf408d809f1f1604444988796805f04bc7558447086e00ac705800500ba17a42f684ed0c5e05440cc819f0b1614642a48533089e3c3c780884d10ae214c2bf812d10b222043e988c91b6611fc27e86cf02b20f8437c81c50e463b6ca3d8ef7013e1e5c30d827b092e3e2c0bf4023806206040118045023200bc097863708f601e402b8d2101cf4c8c0cc80e702423b2a073c111254101e6002805d27c63b0c29685231faa14f47e5404581da00c40c0802300f2398c7c493e2805f00bc0224079800a017424c881f0372542474b8ea70de2148434d926e804706040178031000a0174011807900b22d2400081b902ae542203cc719090204bc75f4023830200bc13c80ed000a0174254816f1d063e9c21d809f00f215242998fc11f5e18d409680e700b213b401140e7800a01742548fa7087611ec7d08057147d01e60768031030205bc74185ef000a01742548fa7013e10ec0178279049608e47d5811b0222039c02c847b0e323e8499180570976066459d817900f2052c3cd40e78c62039a022c6f10e3201120c0c18103ca066c9f141e581da387c018800500ba388c04d81b90e3254220cdc00500ba14b42918e5f0a7a39420abc6f128050546002805d1dda18bc9a58f010a7a401c7878cff1dbd04be002812f00b90486002805d26963fbc29e90071ff633fc7af411990320162076c005096a0172073c02d1c7a3bb42769290819b00b47138e3d007a055a03fc00500ba3c0424c8eaa806300c4719802d1dc603347b6807f019a3db40a3800d1f1e3e0203fc14700b203b49f1851900fd0336002805d090211dc25880591ede3dd473b81111fb100c60168ee31c6600bc002805d0bd217b475a854b019a162c0cc80311eda039c7c0806108f63dbca9b87b30fee2eba085c02f1d91018602c815500c2545a018c00500ba120401840e7800a017424c8f790a9600bc2f485eb0a422b64a53885705ca1eec2ee8057041609fc03c40cd800a017475a84991ef200bc37880cd0e1e12047c08f6d0d364b6a066c02f008b01640009402805b00b402280050a660172016c119019a3de40168119019a3e0434d80451c661464002805d0bbe151c2a58f6d1d6a0b7c31992e915b204b4426885710a64cf440088810fa623240cf841508fe056436781c50ef6042c22b82e502ee439402a858f1cc22264ab080e716f9042e002805d005a04640668f81008a146434d85471eda18cc719854b05be2b6442988c90d9e3ad409688570fa605644268881082a4ba43bd81c508fe1b6c99e819b033e213c43b8f6f0912383c00285df0cae1c147ba88e3116208bc9c2810b0982139a066c2fd005a011428c800500ba151c299854b019a05440f281210526092c11c811b03da044455841ed9cc63a0c7538f39053d07967658ffb1fde3fc47d540cd808a001402e854b0a8e048428c802d0232) (ReplayFast.packedGroup 6 0x2e72394c67d0df91c9eaa283fd07ee32c2390cc1d1816303238fc33907d51c265b892bf18111c1612a85008dff2ffc5e78bbf0e4a140237ecceb172e334c65d94e1182d14063c085008df30b0c1bb46f59bc2358c1fc8d88881f00b420742f985f20fba2f6c5ed06ed1b8e37190468dd7546c44e93668bf33b1c2fc88ad11561f6446a86eb035605ec6988d331a361e14a5c46eb97aa2ee43bf94b88abb4cfc2ae935d02a91b8e907913f0f9247e2370cb8d25762dc236fc3050e6515562aa80228db30fec13e46cfa246454c8a8911d148e44ea02cc2830ec6139402c46cd8b1617742848e1a8427084c1bf46cb866a0e62363c25d11c11b066d584888d7f170c964877f1a091af68169505208519b633680c08d67530c23e865480bb002402e41198046046405284c70e611abe235846d09951a961ee85ac8d475234608469b8d3632ea350c23b017a061a1f3c3e7027e0d1234fc3cd1be91a761bb888f06891a6e33f8cc08d174ecc671467f8efe4d6a33ecb9719760e7464e467b996a0e7464c46738b8a170c60e46718ca61222161c09b0dad0b0616182c1007a41ba29fc6eb0a7d19be2d885b30a664c42336d5051dc111e65c78cb3199a11e4662465d8b6e31d232dc39706920e6232cc187030a0f3205cc0b907ba1282054c673015212ec44287268c9701d41ee405580ae01548b840b7816e00a2321c333073118fe25f8b868c7b026c03083768c771ad41b84637890212da319c3a115cd18ae2e18aee8c5313941ca462789ca4f2a312c17b29ee5202311d37b096d188691593b521d5187612187a50639186e24382d08c2f2b245578ac315762adc56284dd184918463c187048c1b1e143bd8e028107192c04145fd868e0d740a245fb88ba171c2dc8c708beb475437d922a8be7171cabe45ef8df60e846a68d531862052c68f45eda9d215622f5c0a5262117a624e88088bcf4cdc2f2c48908a6162a2f1c05d0105178676a84888bbf1394011437d80360df22e7c5cf0911176e1cb83470731173e2bc957e81c70c0c071842100460c7427286510575168ea4b858a8b3f2ac41ce8ae68b2f41cc9f190948b2b0e74651458f80ba0aea2bfd423057515a629b830e87ff0ffc0b1903c8acf09dc1e6838b001915868969129097644aa1adc35b2a0a476c86685f523a90d6e898912706b642b22afc52902a915760aa852d267d155e1e081be86fb00441be4555958e1bac1bf455386d6345a212c4251b4d151e9f48b548a832b5c5968b4d25762d4a29fc46b0ca914f629986b88a6b16f46cc4531a04a045408785da88a334b42288d9e8a171414285858a8a5f14bc2db85b916a5145e2e193b889fb443469944fb81aa122227ccb3b09ba2d3227bc113086d13d61f994f089e3148c29690a689db4194836852120d1081e103860304ed13ae6ef8de70b8e318a274cc810b8631e2272c6ed0dd20dfa265c3f3098b0f742d844c1958e4d9a11cc3ff047112c6893912f0a5242b2251c145059112662a584b6892f2c5c562910d16c911fe11e82430592516496a445b8e161c5c011445187422f3a0dfc235048606040df444b8166040a224c3d50e35111e0d781b3001910f6215842d046a4ffa21cc56f091110de56f8b2516ca09f45b6442fa112044c0879044884b34cc1d08bd4882b08f411a83d30421100ea7494ed06e50f862bc80d487670a5c004806106fd0e0e2a4858a86fb00741ec43698ec61d6438d43678af60f321adc03b05850d0e369837886631a4c63342f986860dfa177d27f09110b9616293ba85bf44e425d9136858718bc73942c18c5e39f214fc3891da90a461d68ed4851f538c1d9427f80ba0af213dcd811a4a0e845e3427980c64b72126c3f30941092e1ee85ae848f08dc124811e84830fcc2d541d583aa203495e82430749032601987d10f8a03220cbc13b032d08e6a748374845f53cc145422d9aa22ed45d2421d9b020e7469e4215822600d4a3e80351d09084e95e84a084170fcc2d841fba2aa07c483941eda0de44bc0f890ac83d7127c2d641e5823e30ac0a280f283c3074c01441cf831a05120cfc23527b5066e7858cf6830305740b382c882ff1b142e481c882f30b2418f406f80de01ac006416f89ba2b0a0adc53f1ee5016e31980370d3a10e4095852d08a233fc0ac884d10a6094497481e10246232452883310d9e05ec392877b0e862c3446a83e100b61faa0acc52d114e4bc456c41578c822cfa0aac15502ae442c29390ec82af146c28e90f282ab35dc88741518da60dfa0a6c78520124a4c6e6414b8e4a0fec3aa414984d2073c2018210825f0c4c176412d998e16e466740018002116a090c0010299046e0008d2a8157000405541198002392a086c0011c8103b600086b281cf000473c40cd800225da061c001045902c600095be814b0004357409b800256f2041c00124d501fe000896a80c30004a02405d80024c7202cc0011c1100c60008382805b0004947402380021dda006c0010499001612a83f709d64d82000c0310002008c04d4001806200b4006800500ba03b47318a7300461bc402c80c300024b5c7334031805a00ec0188023286e0162018c023109e220c018802d00b200043178e44806300b4002805d00621bc42c0807f1fde14f424c90071ff60184765407f80621bc4006848700b2000423e8fc9005a))) (q (ReplayFast.packedGroup 6 0x507c1cc412d99aa2e64a978cec8257120c202841106ba0d1c1af83f5079a0dec1cd813d00ee121c044812d0afa15d4139816d05ca0824303877902ea08acac1825b02561a4c919950522bd096e66085c9196908ae1919583192632445c4952f191105d63cb817517a231346d28d5b04a2053c2e4828c82eb05d4214825b04aa2e0a0bac84111aa560c677817f19d904b61e6838b071a019c141840508220bd41ae834706be0fd41bd839b00ee2dd40ba93bb06fe4e6c9c586750eca1ae4277850b0e8a00a424584a9093e17f4115812d0992312c6d08d591b3e36649d9877b0b824eb454044c9a00613746c18c430db23552096c78b2b12211c422883d119a1a5c0968c170d1633aa096c4dd025a3b42115cb750d221a4c0958b7f0a2256247a28ec7108e08ac2648cc88bfb17f43218d9d1b4a1b646ad46438c86380c21f8df68c8717ec76845fd98fe31dc626946b0bf614022d4c0171856507c59e85a92abe0e4c60f45a986660fbc3b186428b47507c0ce84e50c861c822a3c547096e02ec13e45478a961b340b945459856005c20f92f70a8a0b0ca7687950c0a07922a2c5370a92073c25b8509817600a213ec3ff005108262e6860125de01720bacc2b0c3e0a0c3ca805d0e6205d4014849f0e8905d62fe85030a12162a03cc03300f104f6572813d00860bc40acd33326fd04f6572815908fa121c00a82f9004a04f418086ff05ce05d4020809707b21e7c032876b0eba0e4c47d85470ea21c840f3858b0ae2141c2a2417586f20dbc356837f0d3e0e4c3768654827b2b9417a813d00824d0c9bf413d82b204f447d8d670822191420282f507ea569c572847d002a01dc0ba861f26424dfc18c831700221dac3b2823d0486082435d86ab0b4615c4985420980ee00546b3864511f605d430f847d15ca5194ad3848305f2009411c88210ae20c3c3b6801908f216d42be856129a65414688827c82eb569c57e86bb0dae168c2b9930a827b359c208840505ea0fd423e8ae528ca1084ad3848305f2009403b84e50f0a16a4157837f0f32508c953837502ea08ec1198243027a1aa4104928d061e19d42da8cb3181a330465b8cbd15d6088c65245a38de606aa08cc41f0f2a046470d85a28dff1d5c3ce41598dfe0f341cd847d090e0be4012807702b22b946b395a709ca1e142d483010f220b9c35d834d073205d411d8233042219140d587210de708243eb8be51b4916a617a8d0b0bb5151e2be9347264d144666085f319750cae5f7858a82b30f341bd847d0906121c00a82f9004a01dc9a18067071a0e2404b8ae51ace569ca3282af06fe0cac2be85750032056418092f705ce53b42a3860101ba4c4ca8285110e4247b2288c51117ca003c34983851e1914466ba85a882b300641cd802507ea0d7c20884050c8a144425b824d0d7213bc379812b02b22f943c186c50b921cce1838c1282b3337460c86db02b11bce2d48be50d261b143799163246e2e7c93345a98c8a16a408987a30f0e1cca3d1cda5189a356c3bd85c92785144600c85cd0a221e8c31087a5aa0a42ba3d1c7a317ca1a4c72347a38b52044c276814f183116a65b68adf2a5e2cd2195c3cd15ca0abc1c4838d2686107c23e848305f201dc3ca832b0602542c31e432b95ca51941e6839b07ea0d7c20884050656162c70d85071b6d0cae0128573065612dca4b860f0b52084a195cb752b4e534c6b385b50a66174413e86b90e3a0cac3d183270d351e8ea6987331b4a4ee46ce432ba9a6003c089832b0e671ccc66e479797ce378c3cb8d8a8ddf0abc377431ba98a019ca6180f506351e86157837e8f3f13941e8479d802a4d0ca61932106de187c76783448eaf0be401293430eae0dbc199837f055e557a3cdcc0d0db232923ccc33706fd1e5e3998dd0802b00549924547802e107ca85854705851b86ac1940b0dc22e723c8c01709ca4bdc1bb8333066e557c1bf86850ca91e3e6d5865301a91e169a182f90082025c1e8834b1e111dde11982108bf717c42fd473387464fa2194c0f106511cb63bd87848ddf1c1c1bf423f802e08fa0acc2510eed01663ad8058807700ec0ac4407a97a101a122c3a3048906563778194874b1c1c1d243878e0e0e1a306c72d0e6507ae3c1860c83b307640f543e78d6a0f9a184c72b06111c1e38380248f1b02340438093004a00a202ec29700b9088e07482228f0b0e84a8947538f061d4a3c0c41717d91dde0be95b48ee316fc72b443b8876204a1cfd4c9073d1db6254824d061d1d9e8bb91811b6642ea37fc025079a139437f475fa3e247e48d99211211a3e5402d90e28dff0f3417c802500864ccc32c865a8a8f4bdc157815084fb2dd413e86ff0a8e2cca13eced1163a2ce413e8ad28eaf0cdc1b747518e864734320916a8e9b4a9c157943285f3004c97941d383a60be23a5cf0b1e951d2690391ed0a5a437a3a3ccc3171e329c6078dbd199d18a61ca94c9030d0e46314828307211d1601480f3065104ae8de910124ba4554095803919f9157e28f855f246101465c48c0700a232123a1d1c9224a473459f907c8e8332ec67483a3172d1cfe89693e323a91ce619f951a87a353241e844aba322474436f916c88a312ac22842f9802e0be239ac13f00190e7664b839d171d1cce19d83ec8cf719ec5c847278602557c1f2836e8e431c9c39045958b2a) (q (ReplayFast.packedGroup 6 0x1dc0a581a52abe05240ba837704aa0cb419d8239058215cc17282871c7d0b9668c8cec850f07ac172828706b60c946498c891906062c5c4435b9562502c57742e599aa3064a058b98858309f468c81eb1b9e0a1c16085c715f60c946494175a5ce05d411c86d30d561a9c44e93fb0b1508e611c837e82eb05d430f86d70a9214dc171d49f0c1d0956973802506ee0cec1bf804504730ed426c8655046a1d6c21840459eba01146bd41a5a5ce0094200946504aa0dfc0ba8377034a53a435a86b104720ddc19681e70bda15cc2da822102c2337c67493df19e108860f582c11956327460b8b97044233aa160c5f7115a1f6441382c1171651145c942c1a8ee51cc64d4287981e30247ee8b7084fb33746778ce727be2e6212ac6850caa1d6c6dd41a5a8ca2d140128377068a53a430f86b50d62069411cc58b0ae208ec119824304220c3c3b6831d275e17720d2c377065a079c0228ce7034a137c66541a596da2b7c30b882b162d052e241847d002a01dc14b94c326421004a32861f068a0ddc35d86d703ce15cc2a484b7091606940a5823902c2337c7478ce8847307ac11c80f704aa32ac12dc3fb19d5095612b85ff16d61d4c3468af11c32331211ccc1703d608e4130873316e108e630b9473159d052e11c8c7d1ae638040a58e06847307ac24b8d450e02238c46e88b11066300412d8238834b2d1402281eb1a8a1c0447188dd116220cc11c8255034a096e70193ed1add069626f81a51b9509565b681a516c908e662c8adf29de31da115c75d080e557a022cf5d086a0112112c3b509b108261c9831c83db018c02081ed06fa1364aaf8ea9282e05cc2a5860e83db1dac3ae87650d72233c8f3417586fe1b4c35486ab0d4e162c2b8823b04660844187876d1ef5017e02f8792827b00c4058c40b060100c609e8175273a02c401882fb00860bc4140810508fa121c0408c2b283e06742c8812b01e203cc0f6812d11f60c6c0b6871f0e4107b624384830eb61d643ae8601073e0c3c359860f0a1a0dfa0bac0b100620bec02182f1050205d409e41cf8cee55520bac47d0f2a041424380811856067409688fb063605b4390860d2b320dfc3b187650ca905b68e291cd239245ac8c786930dbd04b6a0f812b048e1da4a11839109ca0ccc19a839f00461d1424f873082573a8c9cd831b28460e4a058c03105f60bc4140813d079a0d8c1b08349016205b42728c2b283e067432d83eb090611f4172857d041204ac17187210ebd04aeac1812b0456096a095ccef025a32f2058c03106920d841b183cd07360bec02182f1050204f4241847d090e0204615941f033a0fac27287950cb602c45ba8c2b07d60414181939b0eca0e4c35c84ef0a1600a43a2849f0e4217f408c869323e6423c226919c823347b4844844d233502c6172861f00ba1cc402c8e1b039e162c263874480b3169c2d084b6806304f4095803100b216440b68c2b00c603c4aaf889d002e02242be80290dae0ce41b84059827a00c4082812b273a016447d82f506363a8c2c880f100c630ac70e840507ea11f403b8483090e15f42ba8479023202c425493950eb20c3ca76823881631584a82853b23a6085483f4059806204ac09e8591283e018c0788391050e0cd40448028806304f4095805900620c0400b88fb090e02040448c2b033a02c4a6187510e420bac44e802906720dbc1b881630dad02c618088fb05ce02c43908750816323ec99086390e421d0a018c2f5027a016418d8ea3020a04ac47d8f311c3a11f43ca841107ea01dc241866d1856560c01887630ed6155443a858b08f202c41bf8639023213742558c9f173233b4160814c823342048c9825f225902c628c876b0ec61a9c35880a506ea152c2d78118806304f4095805911f60bd418d8ea30822121cac1941f1856120c336808901023cc470e847d0f2a2dd420283f500ee00c43b280b10c3e18e4341817504fa0ca424984a9093e146408c417591f60d6c0ba86d70a9215cc0f684792a0a13748ea417591f60dd457e8143004215c418784790b6a13742fc40b186fe1a249d4802907fe567a018c48709061acc43a802306fe00c41f986b501620dd42c585190a9604667a485c70b76339202cc13d02560164180801709ca532c033848308fa0224a0f819d073e151c1c880bb06f212dc2a483a880b304ac09e82f500b2532c7518e1d09c9016620282f50506019c02c847d09060224a0f839f28460e44010832906fe0d4c1a884a90c9e0462095c13d079a04ac11281750b2203c42d44175844a0f341cd8301002e139416e847d0906121c0ba941f033a562c17480bb12da2cf41cc8b751e6212dc1bf832d05e616d432a93850cea22d4424825508321324ac185a30d260f6c65244198e42212a12ac2f31aea10a46268da51022356a112c01708fa0f341cd807707120e2c2418511273a05b42c88c2b033a0b94078861f2abe11141f7860f0e3a16d42eb86d725ee15d40a382250456560c65f8cb3198232e46438cb5196e1e0c34084190db652ea112c22504aa2f446d18c4d1b3636948118d8b04a21b144454255ab060ff46774225844a368c6268d9b1b4a36543b88d8a844b560c12a85011bca381c1128c028a230c04a858067002e1394044819d0a8e15120bac0810112507c365802882570f3409e834705ea04ac7518e1d09ca) (ReplayFast.packedGroup 6 0xa061a0839884fb4454a82917684e348aca82915884df44b48ea91e51f1e4342123c1a904ba4e020b7cac502de2aea110d0b122b236cc8a2421b89aa134ca32823504862cba096c4e3167503d61d5812c807b00f407a41e5883e177a0e3d203214207bc88040eb808a0b04075419d9caa51920b6c7210e9100ee90190a1244e440492e803b237904c6912851d245504b61e8821b0eb60d3c216412b8b2a330208cc3e305d90416229801881eb00d401c906481d7327c67394731731030e3ac800a815f07bc064403b83de00ea044c40b15c9020630f866a80870fe46554031803e32d47638cd2803f32a465a83f919b10056018807701ea03ac2c285810af2121c241847d04de00540828081011230aca0f819d16ea007c05780430d761b441bf81310eca1a141da8f3102320bec17884710185046613781190602002c25b85dd0b6619bc09c851306dd0466ac18f3116ea0fd420282e302ea19ec2e2889319260c8c6604043a83e02bc075826f033a2dd4615810506d2103443a8c1f02623cc41bf83d500860bec178889d018705d4390816d025604648cd830522e5010e798826f033a4bfc17a82e32b0619ec2e2804300a3353c2a94043a83e30aca5b83750e8a144c254855c803f00c407a80eb0b0a09bc00a819d16ea507c61582470112020423e84830b02010c02886bb0da21c341bf812d00ba193c178887501860b84a618729003e4f1c0ba8721023e04ae34984dd0d1e0e7426440c38e3a0b745ba832d07ca1d1c0ba872101860abc39484dd023f44eca8291ec81871c84798958309ba1d541ed8cb080a3010c01880f501d616141378015033a2dd4a0f8c2b0112020423e84870b020da4206887525fe0bc4095959906363cc4372839f05c2047c249832d0952560c0ba87470e42137407b4043806203d4075858504de00540ce8b75283e0224040847d090e160417a840506361b94170811f065a0d4c245840d0e3621d49cd87791e6205d43a384dd0bfe22a4436940700a2324a00ac03101ea03ac137847d0906121c2bc85810b0a2b9402194650186071c17a80150da212141c98130802b10341bc80410029071e1c383190da21032061c0eb04de0f5400c804315ca0be403b934304421c3424280c303ca0abc38e83f5082210145ba8045038e19f40ba851717c908861b4840d06ea0de428982f508224a3411e830f09523dea096c283025a0c6a0f2c2f926861e7402e82af0e4d047e18d8329073d03d60188713090603d200ac2f9002a0f6457240f580620efc1d8839b0b0a16042bc84870e161c5c0f280810112091c615827104420d741a58017060206740b995810926007c07a82ed113a0fbc1bf87650d6503d600b80f5183e047c342950d06fd007e03b94c30b1e49a438e8b75003e1bf439082f304fa30342e2869a84fb3b442e2870884e30e6c03b828105f60d24178819d07d60c6c7518f31003e0bccac1872104f9088601883bf07620e6c03b822104e23cc470e82f3033a1b8400f42e3803e3cc417983f52b0609f62e2940b1da22e32138c70726fe307c17a82e90d0a0ddc12dc029067a0dfa110c47d0506530c18d819d28ca0bd41738b7506ee0cb4390801f0dfa05d43a384dd0e91079623e8031077e0ec41cd807715ca51940e3404385e2010a0e3cd67008a09f45f2877d1c9e4f9c9438c9a82b3170c5f2413d8226113489040438086056457240f3986e31941fc8c4481e3138c2924031806204f424a8487006203c417d813d25be1d743ad83492af20d84021828125ca0eaca618271283e047c0f280f308fa1954285837e81e300c409e827125ca071c19780891856047c20592df01e603c43ac94832abd071e01883ab08fa00c409e92e52986102c96f875b0eba195400b82711856047c078825b2abd04f6243847d006204f4205842b046608c421687590eb6335c21982f9038e4c9c1be804326660bc41e883f1080640f20e3c47d006204f4205842b046a08c4216875d0eb21d6c66b8433002a0be40e3804326660bc420383d10caa0fc4172847d05f2009403b84d908a60dfc2b983ff0da612dc24c83730b6a0cb411081751b860e8414386328443011411041c788fa00c409e840b085a1d743ad801505f20094171836f06860dfc1ad86552abe071ca61441989c613846b043ff8952084a1beccdb06f10d6e200843d0dde0d12171c031081604f42158231085a1d743ad801505f200940209343012e101c034955f0caa096e44e837e838315243699339096d04f601883ab027a010c99982fb192a0d841a482f126fe07e412d957900ee162c17281c10583370c6e7830d15ce0a1e1928c82838355e40f58cef02ea018c0349579119e09a475b82110baa1d6c3ae85b5038251ac7a184d909de0a1c2cd889b115223ac39e86c51bba36bc5a7848d18010a1e6eb8d491bee062c5fa425b806204f417d834900860bc40fc933326fe55e41d5839b00ee079c2b982e502ea370c6e7830d04b6138c573425b861a326ca364255982e138c565423998b22b7c26f8c7683db1d7420341a59956096c60b4175983233bc67386d91959052e60d8ce919e23094657413d890e00c423e82f9081600540128483027a01049a183650696025c03181ed041208e4aaf818302e6152c29c82e2827b120c018813d08fa0be420592e705ba0eac1cd8015004a))))) (q (q (q (ReplayFast.packedGroup 6 0x84611e823504210a066a182808f232b245ea832718051e26384878b0f1236246ee832716991e267a087888f172d2c6c383271bad1e265dd8a9d1d2a2f8a29ac319070e0c5c3b58765059204dc61f43f1820e0fc429a8add064e31da3c3d56500491e16164928c85030e1c18b824305020b223bfc1f50e7616623bbd14127c647ca290c1ff0a411dc681793e32095136e902904522761f248fb42b59b560ad4a2d806b09b51dbe2e385c11bee36641938b5c8ed33c2c6b6860e834b138c0d24767a1d64f8c858475f82de2f742708bfa8eaf138c2fd469d83961a7239ac1eb0efe1e2470344418e6a008a07dc0fb08811b0691393e322a903369a286c080c7018c0664755a0e24f8c84347519f620dda3a7d09920ca147c84b474ba44a3bd428f90ea8cdb19b435e85470e8f541438044dd89ba2b523a2c6070b15148e90490e30a4647c23a1d31307b6541461d83f10de91cf6102820300191cd602e86888e67080c0b5871f00191c9e20e80f30e4d1cbe37986cf27c61a02393c0c127c63b9238fc0bd070114869d48028861748a492b852124bd042e1ce902509120c2c969810b21711c6e2c5856d0bb91c2e03f866a8a833184622832715ad0fb60c3839887d7162c2a08d9308ca03c208bc3ed022e0faa2e5d0872136172c84b46df8aea119403383f10dbe14d2185c30b0c6a18c491b47099b1e37941938b528de744ec9f191ec8adb15b423584f506fd1a468a1950523e9146e379851b0d211c0683881112275029605293148dff44fc9f191f08deb46dc8d1922d148e4882348d14722950ca678686912a2e1fd43fe812310aa2edc19446f3a2c2456c8a446efa4ce48cc2909260813b027490846eda27e54148f846e7a7de413428e90508d471a8c669404399d6010c65d46e597562ee45e6822717951b865918b1516ba089c5aa46df8b7a2d741938df68d9b07442d645358a6a3682195c32b07991b2e052837e8d6b1d4ca7246b3802257222dbc5b70b8617146728cf103fa0ffa098cef5069e04c2350c5c30cb91a7e3b1876b0aa91a6e1a5819b02a9016602c932c8d23146c89a41418282444228dc5270a364572346cc3d18fe31c463581e318611a2e66c83fb19511a068cf91b5243a291c91240a9a12641e4848907b0152425233dc3770ab21d2c2f6466f878a0052336c04523d9027e04f911a8cbb08e456e84e118ad192e3b1876b0ede15520cdc19b29d1190ea82852722b1145667b8dc10a29110e6748af5172e327467582590e5908861108767007a541494c922885db02ec1f282ec80d34a9c2b98068819f033c221463fa16648bc884852121e118ee1fc855c8b370fcc2d944f18b360dca276c4ed09e242dc84d46338b92305a30bcaf915f62b2c5788aef0ee22bca2fecb390b8e2b4a2d3d039021e41f206dc5a701b517e6a74872f19ed177e821810f210d175e0879058885f10bc0898115203516a63628afa81b7104406d45a782ca033a18fd5870b65061620e85eb10b9036e0b28442819f036c0678185263106fe0df831e8b470304a8280068b4331146c385c11b1d167e56b8b4b0b822d4a2cdc5131041166683b9505213516562a482c287f32bec57583f915d111ce2cf8aea8327064c23945918c7612aa2c7cae715f62be45588af50ef6158e12e808e8abf2bd45658afb0db22ba22aecaeb1d8e2bd22a9caeb15ea371457d45479b6a2baa2a2c6dd2a2111ce07f84728a7708ec11e864a845308a46148b790742313a295c2430d41149660d83a1181114462c5823328dd13063b1865487d31baca8d83e92a3a130212bc26104ae2aba287c5c11bf113ce2a5854906f1093605d824d0aa9137e8ea9505225913268ec9505225d131e014823b047a01d225fc0a50a1d12ae1b8954b06f112661208434892f470ca829124892b040c016448d897e18fc5ea83f717890c8e5d383228917309c57c4479a0321d3a238c4e5072d11165588af907462baa21ac01b03ba01ba0adc15b0baa5602219c49d085305c42cc40e98cee03a494a44038a961b9a1dac3b509a50ffe60e8c1716e2062c60443fd99d2138c57c43f1820e170c32e4323864635741fd8da683c3562c0f083ea87b3519430741778c7e0c8c0bb8c3918da0fe462340f387b203cc6c783fb1aad01e604f807887b74c4ca8291f121b2147c8f743d981e60ff41fb8d6487a34694911917b0152486a1dfcc3b1aea138c1c2439d8f4a3f420a9d50502a50df659685631b11019e033835b16d213846e3435b89ba138c5a3412d8dea04b40f4434faa0a0d0e8a9852122b10d0667b8376865f49548d3924b148e46f2096c4dd02590ca68d787f923dd07be0f7909903e64192191cba7189d07be0fa81ef21dd09e6343957e82a748ac90e919f02a643aa075c4672671025e11d8776807f135c99b4015802a00fc6f68322802b036400a4069902e162a033cb6d1c06137c6e5403f802a036401f40658052018e09d8734807f0c8c00a803f012e018c033806500d201dcabc840b04f210f421682e50eb61d741cb84d901d509e61918015007e025c03380632af20eac03b82f7095a0c5c13c80eb05c90c8e00a803f012e019c0318ae505ee0c5a0aac55d02aa14ac2af431b8ede1d8438d42f9aabe0f8c180420d8efa19dc10642f389e63382171cdc317310b06a71809a8507334c66a84e315dd) (q (ReplayFast.packedGroup 6 0x122204ec2172612561a021c04306c6010c05280310e260f341b282af02ee027415682af0f0e00c417b82e70f4201940d881510d5611fa021c0310b0a00c402180a505e20f34157809c836309cca31409d8aea13ea021c0310b0a00c40218301095a15d401f4043814a0f3497b82ad07120dec0d8878700620b9c1748065008615d43d68489266e185400c8f730e42027419486bc8363029401886010c0616141e6838d07164bdc131829700120b9c17483130622008c39e800d005a16920bbc297001218042a482c30626098a032c2f706260192085c2e705d210a42f640a587860a8c15f8297001200c41cd94510afa15d405294ed0dae0d341b286a90d4e122401f88fd08ae4cdc13c84ad0952126c01182190ef2042c07983b702d310bc2cf410b84324c4c1ed95051aea07bc3a5869302ed0296018857507860a9415f839b014a13ea073c32718c102962ba857d28a20a8c17b82e706260294244803f266e12a424d806501e6148c2cf86fe814b0bdc2ba857d28a20a8c0528377009a144c023860302a9029618982e705ee15d42be85f1028e122401f93370952126c25c80651ee604c428d95051afe0a2c3fe87fb10fa2324273842f064635d43c180a50dce172c0fa810f070a2b8a052c55d00e100fe01f848880e32d5c1c28ae3000a2ca2031cd231a660fdc61a4031aaca00c2021c37702d24dac214403b885218f2018c03b05e200c402180a50911010e031803100760bdc17882f5050a12243268ba10d1211a426884cd008612dc1bf80710aee15242a58eae80e31dcc2c581b1037206ec073804d165e08fc0ed85dc8087122403180310076193434484cd0eca1dac17b82f1050a0b5413f829f096e0dfc2a4853c8063018c01d82f705e20bd4142839b06260b9c343868505aa011402184a906fe09f403886f10b021c4c0188ef50c8645149148d7f253101c616a840f0771010e01d82f100c60c4c16a8687008a1a1418a877305ee0a1424480430de216042e787130b1201c425b837f06ce1a6411040438912115c01d82f100c60c4c16a8687008a1a1417382f705ea0a141cd840f096e0dfc2da810b0cda1aec1a695a707f20cac2bd8043180209845b588a9198a33744368612881f146437983f907c31e743b843b985aa0e6c0b6803107c21adc1a5815482db53b41b28eb708fd018e0b680630b021e542b9848900760bdc17882f5050a108417382e90772119c23484290c7a0dfa1dcc519266e0b5418e8045047a08d4a3787210de5018e031816d82da1222052cae5014a0b520b6cae500760bc4071c29105a902961dc8ed480c7122401d82f705e20bd4173845b095215b403187130e2e15e4210839b076202940ce8045026200c2031c4210f2a0b0c173839b00c6511c18e83e1008a49cc1a5816d0061018e210879505860ba4173828500e6194c188927f00ca038c03192f704ee103c2b3456d8842122416a82a507860a143ca83c10b161194126445b8842116c38987950585116e01d856f05ee12dc2da84d705ce108424482f105ea0e6c2b6831d0bce15e422d92d525de1754390842f0aa5179e1cd83e10cda0d2c10887208adb0ba4210848905ee0bc417a828524fe4b4c3298311266e3bbc2b68db70e7a4bda2b7c2f7096e135c210848905e20bd414282d505460a9418893372aae0dfc2bc856f0f2a0b0c03083770e7a1c6a2aed05b021e1eaa032c0650431149e6938b13064e34fa291c6bd0e8e177a1f5d50520e1029628980a506ed018e1d783c5037206ec3ca80630df109fe3b987650eba0b5403983131daa2e8413f855c82170b541f0834b28660cdc1e680190332042a1f0c37703720caa1b3c73d0d6501960af816b074d011e14b8009050a0c4415182e900c900ee01d80d900760bf402380d585aa037c572848927160c5c18c82810a5203f42e78366808f00ec17f801705fa0e6c02384890ca601cc14883e127161e5c25685272aae03541a6837f096a038430682410e860faa23fc0190e420f6a06ac65300e60bfc00b82fd06ee034c06f825a808f00ec17f801705fa0e6c02381b906ca0d2c07091e7096a12b42448653052203541f082410f2e0fac28d81312a0a1b7c37a91f087d70fac3974291852236aa1dbc5230dfd09fe16a83b704fd00ee08e87a30bce00941cd803b07ea0bec208834706ba1014026874907820b541e183ad04ee0a5c2c58009091210e42b5846d08d63b5438d815508fe0fac00683dd0f110ae626a84d301fe0ae23c7cb0715662ae48868b108e93154c0ba832717ca1e6c65d43e187c21222105d3151ee6187c105455d8772162a0acc56b0a2500ee2f3839b06020a4c1a4836115ca4e2c0ac803a8a531e3c3d341598526011201dc30105262b949c58019004a1d2401d815904220c5c946876b0eca0e4c35c84890a4f15ac99b41598bba3c2c390403b852636a401d87690a4e35d40ac8c3a8a4f149c2ef855c8a4f14a429390ca8f5f3b1c2e285c318a11ea630f83868f4f0e1c30f80d48f470d7c1b183008bcf179c1498ae50bce0a4c2c08583079a0a5414082af0f2d1e7608785968bcf16042c185730bce2b9416a83ad1daa17922f3c3010b0616042b9835d009a4e2c2f382d505020f321f6cd6d07d91e5e2b984fa8f271dd459c446f88de00a22cecb0715662ae42b9859c89470c5c11e82430945) (ReplayFast.packedGroup 6 0x1140ba814b04f31d4c2fb40598c8e106c03f843100b209261198570829b0eec059411d869e031e8259145212a48ac31a810f018d02ce08e824900621c642c180b3268a19aca518ae5079a191c1c640b3849215cc2c180310e32195c16382cd01660bd41fa839b075a10441ae8347009a03f414f8b0715722acc58886dd029a130ca8881150bf903f613c84a2816700c43338025059a0dfc16382490b061c643ca865707360eb40e080b3160e2ae4559859d162202840a386dd0c7a544420e85b50bd902ce2c1830103ce09dc5ba802503820dfc23d85190f2a195c210944705d20b9c07e804d0c7a0ddc2f68675062a16d425485d1079e013c176842f0de61af4956816f05be019c0598d5f0e0a2caa176cd75187622bc1df835a81fb152c29c8429096e1db407e823b00e9092601280310e3209240dc82ed268a0204572838704120bd4173821106531c84182c42f0abd0bb61e08249806211ec38c858b05da0b1c166824905ea0fd41cd83ad06ba01341398b0715722acc5888f292742130c3c942ed804a4d14a518ae5079a0f7c1c6424980621c642c5847b004a0e6c16382cd0cce0c041ef837f287a063c1248ea910de0ca40a3816b07b612a4182821b08420bb21edd279096e49cc03a8508860b051c01284a904360934176c2ed160e2ae45598b1100ce09743968f28849b0ba420a8304849300941bf943d0f2a195c1268421049254741768b0715722acc58884d500ce1b7439385c32a2109361bf83df07b612dc12680a1288e4dec2839264849b0fa4a23824c87b712a42ee872b0a0e4ebc01143b9862e2b921dbc2f10cb60a54295438d86321874178839906960cd402684068717009405086670d950e2605082c2825b1b14096436783e607d4833432b875a0bb2194c0970a2a15c2182c16b07021cf2176cb0715722acc58894d30ac50a7e5838ab916161b1c5594213a55a45144c7915881672b8456e8545159d00c601895790062102cab28031077a02cc24480e1095a037c06984b505ee0bf400b80311bda0eec1d58213008a119423384690b160dfc21486d304fd084e244927f002e163c77a828703d6023c29482130d5e02dc08386a2816700c41de80b2852319cc35141ed83da1d5213cc3870a0a0952139c387031e095616483168457440c87590c1217643e4320862f060a10ea109c7a90f2d07be1398b4c83db177c0879505205905262878e0482830a8c01440b3806237b41dd83ab01660bc41b1834906c20a540fc81410292565c6788ce9195e1b6460d41499bda12240f78489002e1c6c2b9852905c9050617881f9052a37b40f684b70912565c00b855f085e08ac2ac8573028214a40a4849b093e140c23782128457162c05b856b02aa1a2a0f6c1f91bda12240f681ef83ce09a42c5846d047d07b624480170e3617442b98529029307ac0ba855f085e06940ed82e31c7e0c9420b94732616301c64581092a4d038e6048b71221a305a05bc3ff182102ce01883ab077637b41cd829101662be46508ce919da2e6c0bd873509c6052405b959718360a1c80a938f01c502de0268ded19d21cd405b88cf04d251c40f682e482930e6c0a385d281670a4401883ab077602cc02681ef119e09a40a4918328e208aa0f7c1ef03d637b400b829f091209542c782790a320f8214fc0b71bda005c2448ef504ab011423284670382162a0f7c1eb016e0134180801706ee122425b8183017601140ce846905da0be400540b7809a0c046f68017095212240f785490dae53b42ee858b0d520c242d9846d016d07be00b8377030601140ce846706fe0cec0ba82550376138c64641bb95d22bec36c8af483070ddc6f6858f011e0f8420094e90a6102ce148830100620eac1dd8ded08360e6c1b2834b0376233c0c1826902be05ac3ae84072abe561c00d80b3001a10e407641bb828e07ac00b829f037608842b9832903de011424484b708d210ca0f7c58f03de1dfc29143298652305a0f7c1ef17390ca660994a516e106ee0a380170376011424484b705e711a4232849d0852162a14fc4890a961c6a148c03107560eec177428799e233a42e38c1a84ff17b49d3875084f3163c11086a30a4607cc1ff427396d216f45ae426384c6336466885b919a5098e2db844284c313ac27485c50b923812110c6a30ce6110a0ddc58f0376123c22186c5173a4fdc65141ef85e633aa0ddc0e30375023e17281db05c64c040478e3e83b70a1c64f40e3821e038a0ddcf7f209d038e83a93e32131010e850810f20a900c6018858700860bfc08e81bb00862b9424482fb01c506ee02182f505f600c49c5857509124cdc16a8528836340a4087906a8347068c6a98327163505b65f38abd064e2a720a8ce071b4e0c9c5b740d596a236341938de280875594021815105fa0bdc06a415182a2010c3c3803106c60b542c285750afa0f341b286d7069a13940268b3d07da025c0b687210b9a148c30b415182a20364021815105fa0b54572804302a20bf416a82f70f0e00c418b831904861a142c283cd167a0dfa0a8c11d02a22b940a880430f0e00c40d882f1052a0a042c283cc83630c0417382e9037609ac2ec81cb0362565a0ddc7210afa1a442918585003216a4ad341b1869605ac203876b0b0a0f3432c839882ef1b1470b4151808634ba052c26b0bb20272021c0430522))) (q (ReplayFast.packedGroup 6 0x4d4099957504e615d42e68603001a112c173807101e61bcc3bb87550d26044c5a740718606017c0f681a90fb6238c038869100f6044c1f5908680e319146ba83230d2a1a4cad68071053a138469b405f84fa09c4185834f0c5a2fc48a29215212a00d402f42738f2a162c34f857084db0c6418e82f7042109a61e1866e84b303ec26c4255813e31041a2424995662c4455c804d0dba49d441488250fb623746e69469160e15f479441ed82c212343c886c50d21073e55c804d1e521b143bd80f8834f11f400b417da142455412f91a681f32ae45598b110c8a1b740bd8fc481cb2c1c33f804c81970f742cd40c5811a1e341748254816700a407d85e8816345649f1922a813f0bac19c878c806f00dc22788570f8e1ffc0629523175e027a049c08d04e6063c174878c8123024c0488014809f3054351404d8eea2dca018c6c500c5005eab28017009a1764018836105f6565a018c031002e013402780e108220c02027c5d901c20bd40528d3505d211ec1ec404d80621c6400b804d059a0bc417d94a3268a4b9c059404d809e0bfc00b858706ba013401882f50e3255e4058804f06be0d1c20280172af215f42c3835d006211ec2ba82f505fe0fd401287190cae0e6c1638667075a0dfc0728ab91e522acc5858b110dba130c0be80cb11c6225c3ed849127a213bc2988ad281cb0134181938b06320c5c12a84a30cea1d7411a80f90a1a181c25085b501ca0406384816d0f16191439185011af231146ab8d85165a088c6c540e581ca166413883d1011e541422690aa81cb117c03d808f02a64534839914522463be402d90b080f7015458c8b2716b2089c5b040558d8a1e4458d84c31671013e0188017009e4b9c38c857d0b0e15d418084ad01be12d40128657073602c41638667075a015435d834d06ca53b4251824100f502c61e6934505022b9202ac30101be12d4012865707360b1c33383ad06fe01545888ab91e522acc0bd86dd0d361914065837711c6051ca7a405584aa14d4ab7404f85ee005c973802500621c6432b839b0afa161c2ba847b009e1aec36b82890e220d94a7686a9058e0eb4810804d0162015403d40c7913a075c0e984c680f72ae47948ab316222c2c0d38703029e238c44b80e518462b6c1908c4880ab4b9c32b83030842519417482e70c1e16d430085950cea015407987090f1605b40f687230c8a040202ac0550a46023c6ba8323091a073c4658327029e565202ac0c70d7a015403d92ad0f6244dc7dd9112818f12341c281cf029e2b8a058c5cd0a7616ba027c01725ce013c572803108f6005c2be82f725ce00941638667048a0dfc063837706761adc07987a5073a409485c8621016250c2063c03105ee0eb402780170aea161c2be92e70e32195c1cd814709260d2caaf8619034d013e018847b002e161c17b92e7004a1c64a3282e905ce013c1e69345294613941c6404f806211ec00b85750b0e15f497380250e32195c1cd82c70cce0eb41bf804f028e091406380f2848b1a4421786bd00aa4ab46879134818f0c8c24681cf043e023c321909503ea031a10fcb57070a09145ad404fa5ce00940268377067a1adc014821f009e03cc3d2839d204a188405892ac843f10bc10f8b5116262cb42618abc839f35d419181cf0f061b7436d8d2900e1087e348842f0d7a0154956913c839f35d4191878300e2023c19381cf1195069e55c8f2915662c4458586dd02f6032c12288e3112e1f6c07281a704b22cc20d2c5d901c209ac180826d074a0272065c0cb0c2206246814193a26a47d4821916f0c6a04542c941838ef24fcc079842f0e122b5c4288b1e829b2274079878b085e1c240a5c7230203140459640d9846a181a058c1150226407200bc0b101b202c40708017077a005c05882f700620f041e280c081ff0c5c0808318802f02c417f82f705fa00c400b8ded07760eac9a2866b294612b4324831909a6030e17281eb00fd005e018871901620bdc018801701834d14a5180b386322b9200bc03108f61e5405880df01a612d417f801705ee0bf41cd82c70cce0eb41bf80b30b160f7c1c08273031e15c4003838a8167183436985ed028e14d42ce4007817e030440780071a4250ea058d56500b1023e08a8113202e541480e405980b202cc01886570736102c6f683bb268a528c0f3808f05e20d2418c81f90abe05d421781a51a321ad46e7408f806202cc6f683bb0cd6192402c840b01024d141d58cf30a3200940588045011d02c6058840b288e0ed44b6822501fe08f411a842908620134061408f87c2163a02cc05905f60bc40188361029a1c6433580b3073633cc1d58349052a023c13481cb0422460c04b8412811f07e49a28081070e195c2af8175011e0a0c27183fd193a2e5c60b953519d5023e6e78d190e6a0a4413c405980621c640a6866b05120204a51934508f602cc0128cf308160eac0588059119e09a40e5869d02d61de43ac840707b6087c254821b00ff0114047858e80b302cc05882dd00621c64679858b0756102c0a6866b051202049a2847b004a0164026837700fe1de43ac8183008a511c1da81932562002a03fc647083601fc21885f90491016638c858b075619ac323808129460e6c0a3834b044201643bc829f0296110c669429f9dea0114a20932d0d91052e04080250cae12a42ee83b50c32) (q (ReplayFast.packedGroup 6 0xc9c593409395c2313c1938c7c80cb05443c8864503463144699814f0c4900c600584530061014e04e8300806306e4005848106ba002c257803106c212cc252805300ca11d43788015004a11dc2bc80931ee607441054093a4e61354366830115ca024c00c82e7008a032c1fc80430a3a175c8514065801612bc01883610966129402980251b220f3417a834b09ca49cc93c839900e613547508ae505ea4ca4032407385ea36ac039806480a70054025817306ba56040998135060216b407e86f108ee16145728053012503f600a8025079a139423b857101f30c0457282e70e42039e217861681cb456492090590f92497a065d05322a648f43e49256815f2ca45ad8b1b044e2d8a054c04302f9024e21786e300f714bc0f74079874e0af2018c0310902002a02acb3715c253845b7403186ba0f041d683c306c2002c02584af028e0e6c24184770a9e0b5425284b3052e0c040188ab316222ae4794804d0316189458380a50c8900c616a829700120c040a3802505d20c4417382a5054600a41d2802d0996019409a8139031e093c01880f302d20532018c0790062054419186e3085e1724570403185aa0a5c03d8031209210bc02a4031891a01b4312803080f7045403d8093242647ec7ec9142812712346ba8693043d01ee02a86c5091a1894031407985aa0a5c03d807920b2415428e905280f70c8c26d407980f2123431280630d8a0e1408790a280f310bc02a920680e32acc5888ab91e52073c026818b014a2c1a00bcab316222ae432286248017005c00582cf037a0052029c2e70e4100863c587090b3e16842e080e68017002c00b8021007733cc00a40218776002e00b8269002e06f400a80210142002a010c017037a002c00b8091004a0e4c34387650eba069c00a82c50126031401d807900a61aac35686d1002a0b140628021011a0244012858b0aa2075407e82f70c1d014e00b800b0eba1d943438091004a0e4c00a82c5018a00ec03c807100a501e60108607046208d418b82f70c1e1434187407184d2005a029c03b002e005416280c5034e002c04880250726024c285858b02c6156201dc017002a0b1406281a700160244012839301260b2c34283030eca01dc1cd84a9096a01c42be85850bb200ec35d835f29da0d941d681d300a601e40b6852701e619140bd87550e1206ac08987d716a101e60369063022601ec86c91eb226a01e48f9407baa0a4504198911280db12346ba832300be191434a8693035a0a740a78c2c80a709f402d87ed10be201c42a805f240a47b4900805321bd017e2468d75064619143c1830680b74534a8292148077069c03886030bb216142be8017002a0b14062800b012200941c984a9061212d42da8093011a0b2c34c8687060619d41cd803b07ea0bd41ae93c905020d1c02d805f020201ec08980a90a5a5414830405f87a21664a82813c80b708ac138805f0a4e054c0368597082e45348a2805b224501c60d38017001602440128393002a0b1404980710e260e0a038c017002a0b140628021011a021c0058091004a0e4c038833d04e901c60d38017002a0b140058091004a0e4c04982690b15017e1388153271a42c201dc77306020c547f5802d06ed002e00b81bd002a0eec0388017037a005404680870596024401281a704d2002c07084111d6e08fc04b81e70baa176411b879505860d04139400b802e06f400a83ad04d201c416282cb012201dc1cd805f0afa15cc00582f705fe12d418c867b0d762c1c39a80f88017005c134805f0afa1e542b981bd002a0eb4038808d010e0b141658091004a069c03b839b015e002c17a835f063215642778b11160e2c2c5598ab902f61b749548dcc801712dc0ab83010176547401d837f0caa1d8c00594470ad2042a057cb750a32024403b85b50a9212a42e884d3015e0fd417a840506322acc55c8b11009a2c1c072830d28d502be048807706020ddc196809f0f2a00941248303084218f41bf8639015e019c1df87770eaa1a4c27b40af84fa1bcc3b385971aea0c8c61d848d015e0c34403829a80bf005c0de8015075a09a4162809100ee0e6c12380cb0aea0e6c00b81bd002a0b2c162807104d20eb4048807700be144ca76814b06ed017e1cd8017034e06f400a82cb058a01c413483ad00be02340438091004a01dc0a584b702ae0c0405d81a882af08f426c80b881970e6c00b81a7037a00541628269075a01dc04880250b1614fc1bf8093039d017e03b809104f2023404380250b6a12d406585750c02173425f805f02970bd40f6405f80ee024413c82c306020ddc02f809f02ae03cc0b687550e121e2c3228113029509e621081ce82af13b41ce90b902ae18fa02fc301039e0c0c21082e70586017c07986f2819712a42c585dd0a7e0dfc28380ca80e3005c0de80150776005c0de8015011a021c16282cb012200940d3839b069609a41ae83ad00e20a0c13c80e102be12dc18080bb0f190a0e0b18429074e034c6b684b72a360c0213cd1e70122009403b8173092604d40d4824785ee07b618c81ce835312dc18081a928ca1bac260800a835312dc18784c10ed901c600b81bd002a0eb41b2835d04d2051c0468087058a0b2c04881a700ee0e6c2da84a9096a134c03885d902be0e9c1958b4503d62acc1238b0680e30c042a585b5028e00948f381730926) (ReplayFast.packedGroup 6 0x1be2af87210a45001e149800708f611f40d64007852601c40f38119095a12cc25a8573000e14e495a827e800f15cc08c84b500e2525c0b184ad096609dc012803101a6001c3ca837108521e342f280d70cce01bc15182a706fe0f9c03586b1088107b611c865d09c608e426e865c82ef05dc90791f91fb2411a08cc11900e2079e01280310f2a06aa08cc29308a6002c229807104ee00941bc837109e612dc0b181710602547405d84290f1a0b440a0811900dd066e2cb86f309be1b040a6c1f5045100d62cb86f309be1b040fa8035025b45148ab91590df607b201ac035045d042e333847b2a0d025e228931709c608b2038c1e70b16038403880970216002c1d584af0906129475b927303fa4e940a38361008a163c13180428217335c04bc07101c2079c2c5802500621e5432580971d6e0374939927902be066c1788355002a4a9c52188fb04220534014846d00ea042c57281e5056213d423c807b23c6472c8f48b45025a019a108c4a515ca14d40e782ee8337079c2c58071004a1e5432580971d6e057c070927924e603740188371002a0c0457282e9005211b403a8571056250ca04bc03101c2009425485d503360bc414a8097040a2b9421083d30e65025e0708211012e0dcc0a68cf70ae211b4235825a833700c4070802506f20c045728421049901c60f3802500e20eec01840718b16065414980e106e2335c3ca80710c9649cc93c82170ae2066c35b94eb0bf250cc1d282552a8e155210bc47d045501c60388293040608140af816b0b1603843ca8217043339b41684217832a0a4c14b800900de00a4180814105d616442f1407181c2086403895b283cf03840f341c787ae085a0a4c1490b8e16ec6ff413d827a071a11bc1150226407a115c47b05b5089e1c892a70476144210fc5e105b1083614b82a9054a1e3a0d1c52b072900fe0d1803f05ad082e12e825683df41fc9f1906e83db41cc8a983431a11064630f86e90321079616483932519078612a830083ab48a48ab830b27c50746899950523b9033e13280cf230651c4045855a839f4d140408386839b14a424441bfa68a528c0df417987260ecc0bc4187830e50ac3b1876b03c906f6240848305b5011e0238406805f41bc842907f005e420a0dcc4e507950506174814083633c343bb41ad80620b6a0d5c29306e20de409b92ff092650ec02095750602035c16d866706fe0cec0978060830f50a415082e905e20b441cb808d030d06a633382a905ad069ea1495af05420bc430d41a389123b5416b418b95c21b14571417d96ae0e1459483f715c50016322859f000a1cb42e48ace82f7480c90391fd240214742c6878a81b3134c26a875d01b105de8468111208d00165718b5316722ca45b185bf000905a63c88abf156a2af456081e3156d055e32286630dc90416628873702090546233868309a505360e680bc820b31346218c47041a30a2054c5410ede1c22038c4af001500c6007800b095e00c475b84b304d20ec41e283c307362b940ce807107ea10142298585003201142af86fd0f5e010a038c3c315ca09a4012814d0e4210bc2c2855e801f003c0de800f0b0e003c1d7800b00e22b940ce95a702a20bd417d84b3020a011405441518062002c25784b300e2003cacb802515ca052c0a6c2e70c1a0c041c9834901dd052e390842f0b0e157a085d27f1d120ad2038c3c1001f009400584a5096600841e684e500e20bd400785db08aa14aa007c021002a00c4005807105f60bd41fa83cd095e3adc22a8453094a03f401284af09662b94ad38d6700320ab415784cb01520064ad380f7001e04546778461183102a60bb810a80e3002c0128021079a13942578031002a12cc252845308aa01c4178834901520eda080c2b306fd03f626b8dab057102a675b802515ca0ab426b82af09960784390842f015203de02285750c2d02a607b8aca80e30f3401292f706ee0cdc19a84a715c901ae26984d500d602b2010c293004100e603d875700ce1dbc32e402180160084240848305a9008600582c5058e00e415f829708aa114c25784b3094a00c41cd807107ea0bd407e8575075a3adc202834700aa0a940104055809a3ca455c8b0b16221dec3628ff92929008614b80250546132c0548675251a0e9c11e8243028a13bc01080550d1e1c242a0878b087e362a054c0210006015406a87090a821e2c293877b0e461704a2e84170dba4dd202ac06500aa04042e485bd0d1a2b6c1938c488043042c02a80210151015603286c502c2024c02a85c9029e06c2085d059214646a48ac810f04bd03f62c58795004a192c1fa82bf058e0b141cd83ad1d6e10141a38b7501fa0dfc152805d009a3ca45838ab90e3a2b4207ec277052e0024012861f031e13d421a82bd00f251943b286b909de03f45a28067021615043c5843f06f9042e03386c50202041c35040fd8f120fc40544071857e00941cd959706020eb41bb810b0aea144c0a5837f054a0aac0268f2900e22acc55c8b0b16224ac436295352b4216b407e811515b5052e14b80090c3e0cf419d824104363a8431e80790c0a10d2085c27702162c440268f29160e2acc0c58ab8807311dc0054033829600cc01c9072829742c401a9066827b0d9c07b410b86ee011c1804101a0be491c8b0842324cd03f688292590a3e497204ecd5d1ae6)))) (q (q (ReplayFast.packedGroup 6 0x3ee142837e814719dc111402f800e161c1e38795006202542c18025095e028c2ee80fb034e21c4017837f052603fe210830105a20ba4097806106e103ee00385830b0e028c2ee84af09520f1c3ca8031012a15ec012829306020b6c10b82d10042159414b83f30612002407d828f0bd6061418f40fb843601ac19f86188147028c00340f7865e480a015c04f23c6415492e925b247e42848aa802b0df618d498740f1876a135419e80fa806b0cdc080803481bb07a407884f881671a1c02c80b2819b052463c8c810b7231ca023c16f0742042201ac52b08e100be33382d9054a087a010c6670912194c16a40078042005400392e70afa0094018802f006a0bc417e8295008e0334ad3801901ba1c8421784450b52473a06ec60d022e036619c81e4819b09ac9a381cb0eba1e12023d2e715c900d6017800725ce00c401080150aea15f4012837906e204dc2898041060200d423b8455094a05e406c826b268e515436681c7014a1d7499488fb08f203341fc8aed238e12ec8e24035800e15f4973803106f20dc409b80410aea144c0108015005e0094071803515c90106070943a806b511c97384b706024dec1738d3500321c8428d81312a0a064a017c021002a001c9738575095e00bc1788ae5039e0732017c4b5095e001c2e685d909524b9c01080150afa0c0457284d705ce1c8408f842f01ed008600392e70aea15f40128293004206f41bc8371026e144c01a80ff008e06ac97f943b0c024fcc02080dd005e023c98b40dd8262066a023c29304d617649a380e101ba1d74023830081ff15f401a829306f20dc409b8217037a014c0d592ff092650ec3ae87610c0a010417c80990106035a029c26b0bb20384029403585260dc419b8035034a023497f40eb866e13941cb839304cd038e9a284890ca61e6493f40cd82f647948f191e10a3a007a038c0cd00e100fe1bc92ff008200fa017c49703a21324079817d0e761b9c088802e819b4c5c116887b09c202045d48bad17b22f5c0f18be081030e8c5fc4071a62e08b4270821d17bd01662348258806b06a43cc4007806a001c02c829305e2009403880eb008901c625484af001603a40224059806a042c17e801501020bc400380710252033407f829701ea0eac1b08059027a114c2af804301c6098207ac42d1ad210aa066c007006a0bc4094829502160bf400a808100e202d41d5836100b204f42298c1107fe0b9205ac015085a10ac3ad8759046208cc066845308ee12942c585b10ae201a48f3813d0169033600a80cd072e03d2094c1f9069210b4215875904625662085c2930069020601a800700e212a425a8293002a12bc1788025001610b4215875b0eb21d741188233046a566405e8081251a03d605a82e5037611e40ed83a105c502d62af80b508f103ae17e829501d6114c23b84a50b160ed426a818f01f503ae00a938b019a12dc005849d085a10ac3ae8231046608d429081ff09b21194075858b067a10a41b940e9885a10ac3ae94b0816f12dc23b84d281030a5407a839f2846040203cc20b0bfd00d60038081075601e401a801500e2002c22984af096601142c7842f0086088414381f3016d02060388179000e10ac11a8233049e10b43ad877900f200d400a804506e20de401284df04e203a49a2808104120e5c03f40e9808a122422b815903aa1bec6668af919da33a4678828701d101e601a8007004a01e401283ab033a00540058453096611dc22a84a5056a162c18083b525da086c30f80c680f310b421583790eba08d440482f309b100d600383bb06f20dc4a9487790eb61d74215824f046208cc11a821709b200d403881ed00ce2d1410b8137065a051c0de80250796026432b8667090e042c1bf82d10b16227414b817100f2006c151955f017e04a40e183fb1a8250e40fb41298212234c0b741099a3e1064587409989120b4c043808d0f1a01e41d380d30c3e078201ac007077610ac11a95290eba085c26c82330462093c3ac875b00e200940de821700b6047c138837906e204dc19683cb006a195c3338487021650cc1bf82d10b16227428c84f31d4a05c43b886c10b5e01e402b8b7f0e760a641518213025211740e18325021205243c08cf8806b0de41b88137091202343c692ff23ce0264069851909e600d20f3d0952a0a41ca0bcc45308aa4bfa094c45d18b604a463d41598a7205620b7c16f08322f0205ac52516e1001e05a847d000e01c4018879503ce0bf4178829502f211e42a94179804a23ec57282811842194c19a833702f1079e01880b5000e01c41bc8371026e079c17b943b0ae607d62948ae483cf02d423e800700e20c040a1cae5021b0b9c19440b5800e02d417e8071004a00c417882950f2a043422984a50b16192c0f3857123ce0dcc0a18ae483cf08ec121871e821b001c05a801505e204320d6c4e50345050e0a186b703c902d600380b509660bdc00a810d8182122205ac00700e20094018879506f20dc409b80b50b1605cc24993270c9611540d684890102528caa784ab257204343648db6835b4df477d8e1b0e9a557a05ac03106f20dc409b8795000e01c413b80250ae6114c2798171035a12dc08c866b0102528c323954f0956096495c860f1c72006c05a80ec835b1e54012841f06660cdc1bf84b702324d14385879f093e4bba08cc0150911) (q (ReplayFast.packedGroup 6 0xdbc10b801f017e203c1bf959701be034c2568565004203c41698077010e1e3432882a505521a940cb8103024a0ce409f8731001a11041278779009201545a281ed00ce011c1fd86d903621d7c34985ee80ab1b043798767019a2dfc0f980a707424874912858d185d01267a4860b09be03345bf8693060e17ec6f8401f85260c0407d8565004212dc169809f0176007a009c57d0b0600042a8854d0da61b540028025002a004c17e82f706de0dfc06f80d3095a038c0a8879f070e030a009c583002a15f400085490aa214dc2a686d5000a009456684b703820124a51864700261e5402a82f12a3a0dbc01183e50221015636a80c08027000436a854d0a6e15242c1857d159a00940e08049268a12dc3698005085a10ac21e8759046208d42d7817300261282024c4b7002a001400084890ca6119c021804906024deca4f81108093005417883570ed20ca2021c005085a10ac21e875904620c3c009c01303ae011405a400580020d341b28363001612941cd86bb0a9a1c4c240848308ee12cc36b94ed060212bc22a86a91d6e16ac02183ad07820eec16a806b052e3a8400482c30ef21e542ba804900aa23f4002842f1aea03cc030811500d9018609e8327020900162cf817d025205a40328005029e16f456d404986020b740038055030623f40578385227e05dc90140438e261b5c35494ed0b560d9475b836300864b9c2ba80f880871c4c36b86a929da16ac1b183010512009402180c7009e001c2af40438e261b5c35394ed05120a5c77780fd001215c4750858b058633cc3ca403f9b4e13f45ea402f851253b42cd402ba9d20aa4a194007846e010a000c001000e160c0008007007e12bc2c38455094a12cc0178199004a15ec240848308ee01241788cf30062036c1b8851301e20ca442e80450055012601f84830002001c22a84b3005e0094679803101b601241b9814b15ca183406c4049804a036c679858702ba2b940f2860d065100fe005803f05e20de401f82f70002001c2c3800b295a00bc01281b701b6050a01fc001000e161c2bd800b295a00bc012803f0092121c1bc837305fa144c067806102aa0062030c3730a26177478580192b4e1c8431f84f10df6422a024c03f0002001c00594ad005e00940cf837301c60ee201fc001000e06dc2bd800b295a00bc02581bf15c900be1498001000e0f1c01881bd0002001c1e380312b66000400383c70062025416d80250aca199c2bd8587007e0bdc01784b70f2a0b4414b8009036606bc02480612a36020c1f1837080c30b9c07f4049830e139439c8394807f0f1c01882d1060212d406f80e101a612b4ad98297001200940d983710c1a0f240ae8513093100062c080011bda00c200fc2a52abd000600f95b306e6000450a85790a2600640aa8481003e0de400083730af2144c50a80252b660bf42c485850032055425282f1081a02dc2248ae501d64fcc039401f804a000400f8a150af216242c2803f0cca11ec1bf806100920bc417e83550c1a006457294650a6a032c24986b304020aea065ca1524f20b84039c04500e611cc31d4073802a010c23c812b0b8619f2030c47b09020dc409b85130676010418086370032546c0989465008900fe0128001003e16242c28579142a0da4206803f00920bc41aa8061094a11dc2698ae50f0a00740af8139049603da030c015142a012e0fa8488807f0094000801f0b1200542c285790de20dc4289803f094a11dc02580f1008a04bc26d80e501961cec28e8cd8807f0dc409b8001003e162400a840d0b0a28542448ae5007e50ec0868300807f05ac3c28073080d007e012866905261024ad88369081a15e410b81bd06e2023409b85131a9e038412c88a30c460c02000c025096a12bc000866508b2007c1b99433066e19a450a85790b12121c00c84f10a6211ca00fc025000211641ea84af095212d400f804905e20d5401286650cd2161450a85790b12042c0ad86b902f21d940af878515c9007e0128459060219a42c28a150af21c54243847b06e2144c19d821b007e01847508245008a1c8400f81df023900fe2108ae4800312bc50a85790b12000401f8015091203b41bc403fab6600062c48579081a0da42c284af095212d401f80150912000424985dd023e0124085953e823f0dc40ac85b3099e08f42a182f881db0bc40fa400184060c6c2578589007e005424482050002103450a816b02be0e9c572403f8b1215e4206831b095e12a4076849305260dc4ad8878d066a00fa076c4a9096a0a4c102820305b60b4c10b8301010e134c08f873d01da0e3c1b8411f8622112a08dd037206a40fc523903a81ef011402780f682231c8424b86bd023e044422240b38bb2057c0b5927904d6229425b80b3023612820c2c2af17d505eea4994032206068482b40eb81d60cdc3d041798952166c2ee40a987e202a20b9c467044905be31886610cbd05366d88b5109c2378a094cb6116de2d6459381e31631018e249849502e5017e07983231aea12343c18645176604a4031805f0b9230b20a4c4c904524c5c11682530dda04a6191848d0f062ecc1d181291a6504d626f81e7029a047a097d23f20aa45543e4925a825308a41d18e8a82231c040889505210d045e367811f2a0a1a02035ce8900d5042e09a840282131c1c10441018be21cd2048c0912ac9) (ReplayFast.packedGroup 6 0x361ba85130f4a18fcad386930be9001e0008411080a008c00682ff05ea160c2c3857b0abe006402584af000e0a443198cea8047102c000400d80021044006401b88f22bec57a862b0a8d0036000802306a61014205801305fe0fd4012800d0036160436885850abe00640ba801f17d60dfc1578ae480470004202840b00260bfc17a83f5004a006c1b485810af2161400c81750abe00341ea801f009612bc2528455000e068c01a84c5009d007e5ba87290256138c28b83270e4a329200dc001080a102c00982ff05ea009400d801f0aea139402584a508aa068c0758ae4803f05d42af84790e820404271807911560c9c5f288d5181a171cac8401b80021014205801305fe23ec006c4790abe2ac4006857d15dd004e000835f0002102c018400d95962beca708aea800b01344498b068003001400080250026007c00d802f06fe1ab41b7800d02ce057404a80d70546050401480d3060100360028013003e06f4020800500260004012801f003600bc1bf86ad06de051c35488fd0d4e1aac2428187001a1aec01184b505ee0384256943b271601241208117026600ec016848700e2125c08a811a805b0b6c03b80710292017c24b4023804601040008025000a004c00f801b005e0dfc356836f090a061c18080b305d200b435486ad11fa0124180836f028e108435d8217090e519406b8ea1013618040a48135085e11e46ba8323091a13840404049a62e05f424b402d88420b6c169878d06260c4404d86050059008e020800500260004012801f003600bc1bf86ad06de1aa435386ab090a061c210800d0f2a008c3438049060212d407084ad0482045c04b81ed01ba041c264404988420c4c18a82d1018a00b40af8276808300140098001004a007c00d802f06fe1a9c3558485001a4bac21582330b1600ee10b8570805f199c15282d28037007c0068005000200ec00d80950812035c14b80090b0e1e541c4401b803e004c00281bd000a004c000802500820dfc356836f0d521a9c00f800d0092006c02984930d6600bcaaf80df041e0af430d402f83a6550c3c682bd01ad006e0248001004a01041bf84850076007c009800d000a1e5400d80bf0b460e2200dc025090a1e54356836f0d521a9c18080551d52557cac3951b003600bc2438025090a035c15e821700d2162a02ac4930d6655d4aaf82c303a6550c3c680ad01ad0126002801300020094020837f0d5a0dbc242801f001a0b6c1698087011a0af410780d309260c0405282268083007c0098005037a007c00980050cce0b4c14b80090002003414495b1011a021c2c2803b00820dbc02480e1095a09dc0a8806280930014009801f0076000400682892b62199c2c2804106de0b4c14b80090c9e187c180804902be1e3417580d10e620482024c01f0002003414495b1010e023400983012562001401d858500820dbc35d8b750926557c1f780478e3a3ca402686bf160d010633382d3052e0024154864f0ca6021c30f825506020384256809904ee054409d813f015500ee00f8013001a00140008aff19ae52b421586d705120ea4119942306de1acc15e8218803f004c00680050002009400f84210082129425784b306020b9c174803b2b46011c1bf86ab0d5a09041b7815d0302077422340478b120a2201dc001000a0034009801f008e0104259830105d20b9c25284d708aa12bc012803b002a01241bf84850d4e1ab431488fb08f20fe457b91cd0d264722024c015008e0c04173863905121bc42c280450032359c0248359030a01ca024d0211b5204f40bd87210b4e2b2a023cded0dae0a241d4804706dd01060208589004a000400f80410da20e4c2c28ded0026005402a835901de01241c3810905ee0f4c03740558092009400080150082007c36883930b0a37b41c3826d05ee0432024c015004a0004006803b008219c42424041803e0094000800d0076004c00286d705120ea4354836f11fa011c0208f3b02ce05740b2818100920c5c39082f705d2125c014848b010a148a024d32105dd0106002800d003e000436b828900260ea41b780470d5223f401280150092508c953818d0082162c0598110809300140008013002a003400f86d705120ea41b780470d5223f447d84970e420fe40708478808f335ca56842b087a1acc119857e807700ec368845880770a24335401f803e004c006800500021b5c1d4819106de2b9466b842d25d652b421584930ef208c444e955f095a03a403f4013800200941ab82fd05260db400986d11bda161401d84af1b522b941c980ef0e42120c182403b800a000400986d1004a1164149835705e200ec1c38c210b12046201dc2930026007e6f68ae4802700041b6829505260bf41ab82f1001a001401286d7051253b4353860d0026129425781ad1b52090400f8ae50e42128c61093211e9a15c4073401f804a10ac07a803b046208cc11a82b7028a02f4014847700e9004e1788001001a1b5c149828929da0db414a83570026007c00a80851e76010e15d84a315c9007e00982f10002003414982890cd653b41b6829506ae001457284a318421222009c001001a1b5c3538293051253b417e835705e200140128cd725d652b421580f50b1608c41198191056e33d40bc8042801b000436986d50a32001435d80250a9a14dc2a885490ae6160c2be80130526))) (q (ReplayFast.packedGroup 6 0x12a417d800b05a60094205841116ea002435d870d090a011c02e40098822101420582fb00160b4c01283d50de20da400480512b020dfc31c8f29009a2c1c28d85c302de1bba004c37500560554794400580020bfc25b800705f6000c334800b05b6023404a80870b0a160410b85b505f6002c169829700120fd4012840b080a1044014820716ea177403183dd001a1aec002400d86d20dd401585b28007003c003800105f606f4007800700020bec006809505a20a5c00482db0cce000c35d82ff05ea0fd4012840b080a10441b58583266a161c36b94ed0af605e43ca8f3b0d5216bc16180a12716004404780dd00ce07b403d802711261b82008c0a91de9003600082fb000e003c0de800300020d4c1b5840b002a003c00382ff05ea0bec10c8297002e53b400c800d00224c4ca82803d0e9e0a2c08987f5262e097c091837b23421fe48c34011800e000c00082fb001e085c205801b0aea1b5c10c82970012101401284a90c02173401482c1030e01c2006c0150002102c17d8007001e086414b80170032000ca76836b001a13242589505219a147c8eb400d80020bec17a8007001e000c00a840b0822085c10c8017002215d436b829700120dac20286bb05fe0fd401285b5095218042e680290582061c00c815700ca072447b884911de1b9400685612a0a4334688814f15a5006600780d5005a1c22008d4ed05120a5c00480250f2a162c0088273058612f4264957724ca4e2c01c401780020bec003800f04321044205801500061aec17f80250afa15cc0e08b75005e0aa40108ab915662c2c04b807703d60c1a00ac00105f60bfc0f3800306d600cc00a84a91dea005c2be94ed003242c4989914522a607ec0da4019aa0a0a2c87592250ffa07c428f80c8802f000417d8007000600542548ef5001e086414b8009042e104420582ff004a1e541068277267207046298745013612f493283f10031005600082fb000e003c10c82970012085c26f8411080a102c00186bb05fe0fd401284b7005216d42a482890dae53b400885750c02173416182c10cea061c114822d262e0c9c212877d039223ac47988cd0d2e007c27f887b0dee1c8ca6388b7082e346a008c179047609ca001c00105f6001c0078219037a0bd401280032716005404a802106fe3cec15e8011003a028402c401580020bd4001938b0046005417d8007001e085c0de8016805301ac26a82430371006e2c58195012d005e0128f29157202840148ab309b207441d0824303722c42001c01b0b0e005c0188575000210442028023001e0bec00381bd05fe009401a8003030e08b498b832709c209ea001c00315722c2c0268ab300521b6c3bd83a30b32044c5808b3515a62c7433c85c9298d00d600d8587002e00c40008411080a008c17d8007001e086414b81bd07ea00940e88029030e01943628093013a05842e481c30e4a19140a794e11a021a546d140318046005400082fb000e003c10c82970e120534016c77b000e000417d83f5004a3ca40b681870a4e234c26186931b15005e00d85750b0e000420884050046005400782fb000e06f401284df04e2005c0148187045a08a498b8327084a1b142e4801f813a36040518d96802f003c0038025002d006e0008411080a008c00a800705f6003c10b81bd05fe0bd41fa802500360254ab380210cae007c06e8b4500ce07b41bf86c502fe17240138f3b11e2224c04788df162a0624599401f89be079c02d8271003e00a42ab928d0cea00c421b818b004e00b480185c916d100b60c58027086e00b436288af16cd00c60878f032a0a412a016c43716722da421388ae805301343628ab8803f1dc41f080570425006e0008411080a008c00a82fb000e003c10c8297037a0fd42c58b750036007c5a2806703da1b142e4819503a2224c228401f89be09c40ca822d0452114498b8327007e1b64362809c8037008c00a8001001e0bec00381bd004a037439f80b1002f0354794816d030e182200ac00105f6001c00782190b0615f4000800705f6003c10b81bd004a00542a5853902e20d440b1801704b21dac3b2868308c5005e0008351028e102c2088b75080a1464007800705f60fd40128017030e0a9c15484e508520dfc35c81d90e3a006c0f68b4500ce07ac3b78d01051a07146b584191641006e39f86c1160e01345598ab9074617ca00bc147052e14640128019012e07b403384c90ede005c0ec82a30851006639f86c108a208a498b822d0b8e0c9c01f40158002101400782fb000e06f41ba8015095200ac2ac401580020bec0078007037a0bfc25b800105f6003c1ba8007042e0094299801502a21e64035401580020bec00783750816001c0de82ff05ea009400a838f037100562c1857d0a32005404b8b4500ce07bc0e886c3022600dc893821523a500562c1851904de4c5c11683e1064a121c0a9812c801f0004205835f001d00366c18c431b0235545e387250ef609440934007800e004c0008025090e00342c484590b02161438a870f0cae0bfc17a83f508161014208801b0abe05d400c801f066e508c72c824327164a3402286751ace0c9c94d8cba801b001c00082f5039e0222003c00d000e162400a400d80021044202840b000e0054045808500260bd417d80250b06161c2bd8483036e05d400c800d06a60a24a7686270085) (q (ReplayFast.packedGroup 2 0x19a400082ff05ea0bec012800b05b6021c0468005271600bc1bf8009095202e4368938b08920da4206927b061e1e1428684a080130004012800b000e0bec002802f06fe000c33482db011a16142c086d105fe12dc17a800b081a1e14184807c800b0014003800105f6000c334800b05b6023404a85850b02) (ReplayFast.packedGroup 0 0x91000e000417d8003002606f2001c0070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41017 : (runProg 6 (evenMask 217) (s41017,get4 s41017 0) p41017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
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
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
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
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h24 h86 h88 h90 h100 h102 h104 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u117 := (R u118 (R u102 (R u86 Z2789 86) 102) 118)
  have u120 := (R u118 (R u102 (R u86 Z2795 86) 102) 118)
  have u114 := (R u118 (R u102 (R u86 Z2798 86) 102) 118)
  have u126 := (R u118 (R u102 (R u86 Z2799 86) 102) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s41017 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,Z6663,(R u1 Z3 1)⟩,⟨Z697,Z4448,(R Z7712 u104 104),Z697⟩,⟨(R u86 Z1528 86),(R Z5054 u120 120),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u108 Z2492 108),(R Z5869 u120 120),(R u108 Z2492 108),(R u108 Z2492 108)⟩⟩,⟨⟨(R u100 Z174 100),Z3697,(R Z6975 u104 104),(R u100 Z174 100)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4678,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5192 u126 126),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u63 Z2826 63),Z6063,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3885,(R Z7154 u104 104),(R u79 Z346 79)⟩,⟨(R (R u86 Z1123 86) u88 88),Z4802,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2115,Z5457,Z2115,Z2115⟩,⟨(R Z3094 u44 44),Z6212,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z525 15),Z4130,(R Z7382 u104 104),(R u15 Z525 15)⟩,⟨Z1355,Z4917,Z1355,Z1355⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5730,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u63 Z3268 63),Z6492,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3560,Z6731,(R u65 Z28 65)⟩,⟨(R u15 Z728 15),Z4494,Z7744,(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5091,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2532 113),Z5958,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3739,(R Z7018 u104 104),(R u1 Z206 1)⟩,⟨Z948,(R Z4718 u126 126),Z948,Z948⟩,⟨(R Z1923 u117 117),(R Z5245 u20 20),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u49 Z2929 49),Z6092,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3990,Z7201,(R (R Z404 u88 88) u104 104)⟩,⟨(R u24 Z1190 24),Z4844,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2144,Z5596,Z2144,Z2144⟩,⟨(R u63 Z3126 63),Z6254,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z579,Z4176,Z7447,Z579⟩,⟨Z1404,Z4955,Z1404,Z1404⟩,⟨Z2327,(R Z5749 u126 126),Z2327,Z2327⟩,⟨Z3324,Z6536,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,Z6825,(R u65 Z63 65)⟩,⟨(R u79 Z750 79),Z4538,(R Z7781 u104 104),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5137 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),Z5995,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3794,(R Z7075 u104 104),(R Z268 u22 22)⟩,⟨Z999,Z4746,Z999,Z999⟩,⟨Z1984,(R (R Z5267 u20 20) u126 126),Z1984,Z1984⟩,⟨Z2971,Z6134,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z450 65),Z4032,Z7245,(R u65 Z450 65)⟩,⟨Z1277,Z4879,Z1277,Z1277⟩,⟨Z2170,(R Z5637 u126 126),Z2170,Z2170⟩,⟨Z3200,Z6314,Z3200,Z3200⟩⟩,⟨⟨Z618,(R Z4236 u20 20),Z7629,Z618⟩,⟨(R u90 Z1434 90),(R Z4999 u120 120),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2358,Z5830,Z2358,Z2358⟩,⟨Z3375,Z6568,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z113,Z3651,Z6884,Z113⟩,⟨(R u15 Z767 15),Z4636,Z7837,(R u15 Z767 15)⟩,⟨(R Z1788 u36 36),(R Z5175 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6030,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3861,Z7122,(R u102 (R u86 Z293 86) 102)⟩,⟨(R Z1044 u22 22),Z4766,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2040,(R (R Z5302 u20 20) u126 126),Z2040,Z2040⟩,⟨(R u127 Z3045 127),Z6186,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z492,Z4076,Z7289,Z492⟩,⟨(R u90 Z1328 90),Z4896,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2209,Z5683,Z2209,Z2209⟩,⟨(R u127 Z3252 127),Z6428,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z676,Z4352,(R Z7667 u104 104),Z676⟩,⟨Z1478,(R Z5035 u126 126),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5849 u126 126),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3452,Z6616,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3506,Z6672,(R u1 Z7 1)⟩,⟨Z714,(R Z4460 u120 120),Z7719,Z714⟩,⟨(R u86 Z1534 86),(R Z5060 u20 20),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2509 49),Z5882,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3706,(R Z6985 u104 104),(R u100 Z180 100)⟩,⟨Z864,Z4688,Z864,Z864⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5215 u20 20),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R (R Z2855 u117 117) u120 120),Z6068,(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨(R u24 Z359 24),Z3926,Z7160,(R u24 Z359 24)⟩,⟨(R u24 Z1135 24),(R Z4810 u120 120),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2122,Z5462,Z2122,Z2122⟩,⟨(R u108 Z3100 108),Z6224,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z544 79),Z4142,Z7417,(R u79 Z544 79)⟩,⟨Z1369,(R Z4922 u20 20),Z1369,Z1369⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5734,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u63 Z3272 63),Z6502,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,Z6744,(R u65 Z34 65)⟩,⟨(R u15 Z734 15),(R Z4504 u120 120),(R Z7751 u104 104),(R u15 Z734 15)⟩,⟨Z1629,Z5116,Z1629,Z1629⟩,⟨(R u113 Z2539 113),Z5968,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3758,Z7033,(R u1 Z213 1)⟩,⟨Z952,(R (R Z4728 u120 120) u126 126),Z952,Z952⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z5251 u20 20),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u113 Z2943 113),Z6102,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z411 1),Z4002,Z7229,(R u1 Z411 1)⟩,⟨(R u24 (R (R Z1203 u20 20) u22 22) 24),(R Z4848 u126 126),(R u24 (R (R Z1203 u20 20) u22 22) 24),(R u24 (R (R Z1203 u20 20) u22 22) 24)⟩,⟨Z2154,Z5602,Z2154,Z2154⟩,⟨(R u63 Z3140 63),Z6264,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4184,(R Z7473 u104 104),(R Z589 u44 44)⟩,⟨(R (R Z1420 u20 20) u26 26),Z4979,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2339,Z5817,Z2339,Z2339⟩,⟨Z3328,(R Z6542 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,Z6838,(R u65 Z69 65)⟩,⟨(R u79 Z754 79),Z4546,(R Z7797 u104 104),(R u79 Z754 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5143,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2623 113),Z6000,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3823,Z7106,(R (R Z272 u22 22) u38 38)⟩,⟨Z1006,(R Z4750 u126 126),Z1006,Z1006⟩,⟨Z2001,(R Z5288 u20 20),Z2001,Z2001⟩,⟨Z2982,(R Z6142 u104 104),Z2982,Z2982⟩⟩,⟨⟨Z460,(R Z4040 u120 120),Z7253,Z460⟩,⟨(R u90 Z1316 90),Z4883,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2174 108),(R Z5644 u120 120),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3232 63),Z6336,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4244 u20 20) u120 120),(R Z7636 u104 104),(R u15 Z634 15)⟩,⟨Z1438,Z5005,Z1438,Z1438⟩,⟨Z2367,(R Z5835 u120 120),Z2367,Z2367⟩,⟨Z3395,(R Z6576 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3668,Z6895,(R u65 Z118 65)⟩,⟨(R u79 Z787 79),(R Z4646 u126 126),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1798 100),Z5179,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2693 100),Z6038,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u15 Z309 15),Z3868,Z7129,(R u15 Z309 15)⟩,⟨(R u86 Z1052 86),(R Z4772 u20 20),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5308 u20 20),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3057 127),Z6194,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z501 90),Z4096,Z7328,(R u90 Z501 90)⟩,⟨(R u90 Z1332 90),(R Z4900 u126 126),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R Z2214 u44 44),Z5694,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3256 127),Z6452,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z682,(R Z4360 u120 120),Z7684,Z682⟩,⟨Z1493,Z5040,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5853,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3460,Z6627,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,Z6700,(R u65 Z19 65)⟩,⟨Z718,(R Z4468 u126 126),Z7729,Z718⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5066 u20 20),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2514 49),Z5918,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3716,Z6992,(R u100 Z185 100)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4700 u120 120),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1887,(R Z5220 u20 20),Z1887,Z1887⟩,⟨(R u24 Z2877 24),(R Z6074 u104 104),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z366,Z3958,Z7171,Z366⟩,⟨Z1167,Z4827,Z1167,Z1167⟩,⟨Z2131,Z5495,Z2131,Z2131⟩,⟨Z3112,Z6234,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z555 79),Z4158,Z7424,(R u79 Z555 79)⟩,⟨Z1388,(R Z4930 u20 20),Z1388,Z1388⟩,⟨Z2302,Z5738,Z2302,Z2302⟩,⟨(R u127 Z3297 127),Z6510,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,Z6760,(R u1 Z39 1)⟩,⟨(R u79 Z742 79),(R Z4512 u126 126),Z7758,(R u79 Z742 79)⟩,⟨(R Z1656 u88 88),(R Z5124 u120 120),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2545 49),Z5982,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,(R Z7046 u104 104),(R u65 Z227 65)⟩,⟨Z962,(R Z4734 u20 20),Z962,Z962⟩,⟨(R u102 Z1968 102),(R (R Z5257 u20 20) u126 126),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2953 113),Z6112,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4017,Z7235,(R u1 Z426 1)⟩,⟨(R Z1260 u26 26),Z4854,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2162 u44 44),Z5606,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z3175 u117 117) u126 126),Z6280,(R (R Z3175 u117 117) u126 126),(R (R Z3175 u117 117) u126 126)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4196 u20 20),(R Z7581 u104 104),(R u108 Z601 108)⟩,⟨(R u90 Z1424 90),Z4986,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2345,Z5821,Z2345,Z2345⟩,⟨Z3351,Z6554,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,Z6847,(R u1 Z89 1)⟩,⟨(R u15 Z759 15),Z4621,Z7807,(R u15 Z759 15)⟩,⟨(R Z1737 u38 38),(R Z5147 u126 126),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2635 113),Z6008,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3842,(R Z7111 u104 104),(R u102 Z282 102)⟩,⟨(R Z1017 u88 88),Z4756,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2022,(R Z5293 u20 20),Z2022,Z2022⟩,⟨(R u90 Z2995 90),Z6160,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z480 u26 26),Z4050,(R Z7265 u104 104),(R Z480 u26 26)⟩,⟨(R u90 Z1320 90),Z4887,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 Z2178 108),(R Z5650 u120 120),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3239 63),Z6402,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4320,Z7643,(R u79 Z648 79)⟩,⟨Z1452,(R Z5009 u120 120),Z1452,Z1452⟩,⟨(R u102 Z2379 102),(R Z5840 u120 120),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3418,Z6592,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3684,Z6906,(R u65 Z129 65)⟩,⟨(R u79 Z792 79),Z4656,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1808,(R Z5184 u120 120),Z1808,Z1808⟩,⟨(R u49 Z2717 49),Z6050,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3876,Z7134,(R u79 Z328 79)⟩,⟨(R u118 (R u86 Z1109 86) 118),(R Z4778 u20 20),(R u118 (R u86 Z1109 86) 118),(R u118 (R u86 Z1109 86) 118)⟩,⟨Z2084,(R (R Z5312 u20 20) u126 126),Z2084,Z2084⟩,⟨Z3071,Z6200,Z3071,Z3071⟩⟩,⟨⟨(R u90 Z505 90),Z4108,Z7344,(R u90 Z505 90)⟩,⟨(R u90 Z1336 90),(R Z4904 u20 20),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2241,(R Z5704 u126 126),Z2241,Z2241⟩,⟨(R u127 Z3260 127),Z6464,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z689,(R Z4368 u126 126),Z7693,Z689⟩,⟨Z1497,(R Z5044 u120 120),Z1497,Z1497⟩,⟨Z2454,(R Z5857 u120 120),Z2454,Z2454⟩,⟨Z3465,(R Z6638 u104 104),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3553,Z6719,(R u65 Z23 65)⟩,⟨Z722,Z4484,Z7737,Z722⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5070 u20 20) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2518 49),Z5942,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z194,Z3724,Z6997,Z194⟩,⟨(R Z938 u20 20),(R Z4710 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1896 u38 38),(R Z5240 u20 20),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2912,Z6087,Z2912,Z2912⟩⟩,⟨⟨(R Z400 u88 88),Z3978,Z7191,(R Z400 u88 88)⟩,⟨(R Z1177 u88 88),Z4836,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2136,(R (R Z5507 u120 120) u126 126),Z2136,Z2136⟩,⟨(R u108 Z3117 108),Z6246,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z565,Z4168,Z7435,Z565⟩,⟨Z1393,(R (R Z4934 u20 20) u120 120),Z1393,Z1393⟩,⟨Z2314,Z5743,Z2314,Z2314⟩,⟨Z3318,Z6524,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,Z6818,(R u1 Z43 1)⟩,⟨(R u79 Z746 79),Z4530,Z7770,(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5132,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,Z5990,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z238 65),Z3767,Z7058,(R u65 Z238 65)⟩,⟨Z966,Z4740,Z966,Z966⟩,⟨Z1977,(R Z5263 u20 20),Z1977,Z1977⟩,⟨Z2961,Z6128,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z441 65),Z4024,Z7240,(R u65 Z441 65)⟩,⟨(R u90 Z1267 90),(R Z4858 u126 126),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 Z2166 108),Z5627,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3189,Z6306,Z3189,Z3189⟩⟩,⟨⟨(R u108 Z607 108),(R Z4212 u20 20),Z7596,(R u108 Z607 108)⟩,⟨Z1429,Z4991,Z1429,Z1429⟩,⟨Z2351,(R Z5825 u120 120),Z2351,Z2351⟩,⟨Z3357,Z6559,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3642,(R Z6868 u104 104),(R u1 Z100 1)⟩,⟨(R u15 Z763 15),Z4628,(R Z7822 u104 104),(R u15 Z763 15)⟩,⟨Z1782,(R Z5169 u120 120),Z1782,Z1782⟩,⟨Z2652,Z6019,Z2652,Z2652⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3849,Z7118,(R u102 (R u86 Z289 86) 102)⟩,⟨(R Z1021 u88 88),Z4762,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2028 u104 104),(R (R Z5297 u20 20) u126 126),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3018,Z6174,Z3018,Z3018⟩⟩,⟨⟨(R Z484 u26 26),Z4064,(R Z7277 u104 104),(R Z484 u26 26)⟩,⟨(R u90 Z1324 90),Z4892,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2187,Z5659,Z2187,Z2187⟩,⟨(R u127 Z3248 127),Z6412,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4328,Z7648,(R u79 Z659 79)⟩,⟨Z1465,Z5030,Z1465,Z1465⟩,⟨(R u102 Z2389 102),Z5845,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3434,(R Z6604 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3691,Z6922,(R Z163 u36 36)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4662 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1848 100),Z5188,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2815 63),Z6058,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3880,(R Z7145 u104 104),(R u79 Z340 79)⟩,⟨(R u86 Z1119 86),(R Z4782 u20 20),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2105,(R Z5442 u126 126),Z2105,Z2105⟩,⟨Z3082,(R Z6205 u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z517 15),Z4116,Z7356,(R u15 Z517 15)⟩,⟨(R u90 Z1340 90),Z4910,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5725,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3264,Z6472,Z3264,Z3264⟩⟩,⟨⟨Z693,Z4428,Z7701,Z693⟩,⟨Z1504,(R Z5050 u126 126),Z1504,Z1504⟩,⟨(R Z2476 u44 44),Z5864,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3491,(R Z6644 u104 104),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,Z6664,(R u1 Z4 1)⟩,⟨Z704,Z4452,(R Z7714 u104 104),Z704⟩,⟨Z1529,(R (R Z5055 u120 120) u126 126),Z1529,Z1529⟩,⟨(R u108 Z2493 108),(R (R Z5870 u120 120) u126 126),(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨Z175,Z3701,Z6976,Z175⟩,⟨(R u113 (R u65 Z853 65) 113),Z4680,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5209 u20 20),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u127 Z2849 127),Z6064,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z349,Z3886,(R Z7155 u104 104),Z349⟩,⟨Z1129,Z4806,Z1129,Z1129⟩,⟨Z2116,Z5458,Z2116,Z2116⟩,⟨(R Z3095 u44 44),Z6218,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4132,Z7387,(R u15 Z531 15)⟩,⟨Z1356,(R Z4918 u120 120),Z1356,Z1356⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z5731 u126 126),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u63 Z3269 63),Z6494,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3561,Z6737,(R u65 Z30 65)⟩,⟨(R u15 Z730 15),Z4496,Z7747,(R u15 Z730 15)⟩,⟨Z1606,Z5097,Z1606,Z1606⟩,⟨(R u113 Z2533 113),Z5960,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3741,(R Z7021 u104 104),(R u1 Z207 1)⟩,⟨Z949,(R Z4720 u126 126),Z949,Z949⟩,⟨(R u102 Z1955 102),(R (R Z5246 u20 20) u126 126),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2930 49),Z6098,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3992,(R Z7220 u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u24 Z1191 24),Z4845,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2145,(R Z5597 u126 126),Z2145,Z2145⟩,⟨(R u63 Z3127 63),Z6256,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z586,(R Z4178 u120 120),Z7449,Z586⟩,⟨Z1413,Z4959,Z1413,Z1413⟩,⟨Z2329,(R Z5750 u120 120),Z2329,Z2329⟩,⟨Z3325,Z6538,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,Z6829,(R u65 Z64 65)⟩,⟨(R u79 Z751 79),Z4540,Z7783,(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5140,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),Z5996,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3797,Z7081,(R Z269 u38 38)⟩,⟨Z1000,Z4747,Z1000,Z1000⟩,⟨Z1989,(R Z5285 u20 20),Z1989,Z1989⟩,⟨Z2976,Z6136,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z452 65),Z4034,Z7247,(R u65 Z452 65)⟩,⟨Z1280,(R Z4880 u120 120),Z1280,Z1280⟩,⟨Z2171,Z5638,Z2171,Z2171⟩,⟨(R Z3201 u54 54),Z6316,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4238 u20 20),Z7633,(R u15 Z621 15)⟩,⟨(R u90 Z1435 90),Z5000,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2360,(R Z5831 u126 126),Z2360,Z2360⟩,⟨Z3376,Z6571,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,Z6890,(R u65 Z115 65)⟩,⟨(R u15 Z768 15),(R Z4638 u120 120),Z7839,(R u15 Z768 15)⟩,⟨(R Z1789 u36 36),Z5176,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6032,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨Z300,Z3863,Z7124,Z300⟩,⟨(R Z1046 u22 22),(R Z4767 u126 126),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2050,(R Z5303 u20 20),Z2050,Z2050⟩,⟨(R u127 Z3049 127),Z6188,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4078,Z7291,(R u90 Z495 90)⟩,⟨(R u90 Z1329 90),(R Z4897 u126 126),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R Z2210 u44 44),Z5689,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3253 127),Z6436,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z677,Z4354,(R Z7669 u104 104),Z677⟩,⟨Z1490,Z5037,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5850 u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3454,Z6619,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3517,Z6691,(R u1 Z9 1)⟩,⟨Z715,Z4462,Z7720,Z715⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5061 u20 20),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2510 49),Z5886,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3707,Z6986,(R u100 Z182 100)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4692 u126 126),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1871,(R Z5217 u20 20),Z1871,Z1871⟩,⟨Z2865,Z6070,Z2865,Z2865⟩⟩,⟨⟨Z360,Z3930,Z7162,Z360⟩,⟨(R u24 Z1136 24),Z4811,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2125,(R Z5463 u126 126),Z2125,Z2125⟩,⟨(R u108 Z3107 108),Z6230,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z545 79),Z4144,Z7419,(R u79 Z545 79)⟩,⟨Z1375,(R Z4924 u20 20),Z1375,Z1375⟩,⟨(R u108 Z2291 108),(R Z5735 u120 120),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u63 Z3273 63),(R Z6506 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,Z6747,(R u1 Z36 1)⟩,⟨(R u15 Z735 15),Z4506,(R Z7753 u104 104),(R u15 Z735 15)⟩,⟨(R Z1653 u88 88),Z5120,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R (R u113 Z2540 113) u114 114) u117 117),Z5970,(R (R (R u113 Z2540 113) u114 114) u117 117),(R (R (R u113 Z2540 113) u114 114) u117 117)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,Z7038,(R u65 Z221 65)⟩,⟨Z953,(R Z4730 u126 126),Z953,Z953⟩,⟨(R u102 Z1959 102),(R Z5254 u20 20),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2946 113),Z6104,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4004,Z7230,(R u1 Z414 1)⟩,⟨(R u24 (R (R Z1205 u20 20) u22 22) 24),Z4851,(R u24 (R (R Z1205 u20 20) u22 22) 24),(R u24 (R (R Z1205 u20 20) u22 22) 24)⟩,⟨Z2155,Z5603,Z2155,Z2155⟩,⟨(R u127 Z3162 127),(R Z6266 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4186 u126 126),Z7478,(R Z590 u44 44)⟩,⟨(R u90 Z1421 90),Z4980,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2342,Z5818,Z2342,Z2342⟩,⟨Z3333,(R Z6544 u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R Z6841 u104 104),(R u65 Z70 65)⟩,⟨(R u79 Z755 79),Z4548,(R Z7799 u104 104),(R u79 Z755 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5144,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2624 113),(R Z6002 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3828,Z7107,(R (R Z273 u22 22) u38 38)⟩,⟨Z1010,(R Z4751 u20 20),Z1010,Z1010⟩,⟨Z2002,(R (R Z5289 u20 20) u120 120),Z2002,Z2002⟩,⟨Z2986,(R Z6144 u104 104),Z2986,Z2986⟩⟩,⟨⟨Z466,Z4044,Z7256,Z466⟩,⟨(R u90 Z1317 90),Z4884,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2175 108),(R Z5646 u126 126),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3233 63),Z6338,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4248 u20 20),Z7639,(R u79 Z645 79)⟩,⟨Z1439,Z5006,Z1439,Z1439⟩,⟨(R Z2370 u38 38),(R (R Z5836 u120 120) u126 126),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3412,Z6580,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3670,Z6897,(R u65 Z126 65)⟩,⟨(R u79 Z788 79),(R Z4648 u126 126),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1799 100),(R Z5180 u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2695 u114 114) u120 120),Z6040,(R (R Z2695 u114 114) u120 120),(R (R Z2695 u114 114) u120 120)⟩⟩,⟨⟨(R u15 Z315 15),Z3873,(R Z7130 u104 104),(R u15 Z315 15)⟩,⟨(R u86 Z1057 86),(R Z4773 u20 20),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2055 u36 36),(R (R Z5309 u20 20) u126 126),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z3061 127),Z6195,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4098,Z7332,(R u90 Z502 90)⟩,⟨(R u90 Z1333 90),(R Z4901 u120 120),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u108 Z2217 108),(R Z5699 u120 120),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3257 127),Z6454,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z684,Z4362,Z7689,Z684⟩,⟨Z1494,(R Z5041 u126 126),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5854 u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3462,Z6628,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,Z6708,(R u65 Z20 65)⟩,⟨Z719,Z4470,Z7731,Z719⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5067 u20 20),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2515 49),Z5922,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3718,Z6993,(R u100 Z186 100)⟩,⟨(R u90 (R u86 Z901 86) 90),Z4704,(R u90 (R u86 Z901 86) 90),(R u90 (R u86 Z901 86) 90)⟩,⟨(R Z1892 u38 38),(R (R Z5221 u20 20) u126 126),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u24 Z2878 24),(R Z6076 u104 104),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u24 Z369 24),(R Z3970 u126 126),Z7177,(R u24 Z369 24)⟩,⟨Z1168,Z4831,Z1168,Z1168⟩,⟨Z2133,(R Z5496 u120 120),Z2133,Z2133⟩,⟨(R u108 Z3113 108),Z6236,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z556 79),Z4160,(R Z7427 u104 104),(R u79 Z556 79)⟩,⟨Z1389,(R Z4931 u20 20),Z1389,Z1389⟩,⟨Z2303,Z5739,Z2303,Z2303⟩,⟨(R u127 Z3300 127),Z6512,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,Z6763,(R u1 Z40 1)⟩,⟨(R u79 Z743 79),Z4524,Z7763,(R u79 Z743 79)⟩,⟨(R Z1657 u88 88),Z5125,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2549 49),Z5984,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,Z7047,(R u65 Z232 65)⟩,⟨Z963,Z4736,Z963,Z963⟩,⟨(R u118 (R u102 Z1969 102) 118),(R Z5260 u20 20),(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R u113 Z2955 113),Z6120,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4018,Z7237,(R u65 Z434 65)⟩,⟨(R u90 Z1262 90),Z4855,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2163 108),(R Z5607 u126 126),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3183,Z6284,Z3183,Z3183⟩⟩,⟨⟨(R u108 Z604 108),(R Z4204 u20 20),Z7584,(R u108 Z604 108)⟩,⟨Z1425,Z4987,Z1425,Z1425⟩,⟨Z2347,(R Z5822 u126 126),Z2347,Z2347⟩,⟨Z3352,Z6555,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3637,(R Z6863 u104 104),(R u1 Z90 1)⟩,⟨(R u15 Z760 15),Z4622,Z7814,(R u15 Z760 15)⟩,⟨(R u102 (R u100 Z1749 100) 102),Z5166,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u113 Z2636 113),Z6015,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3843,Z7112,(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1018 u88 88),Z4757,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z2024 u104 104),(R Z5294 u20 20),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u90 Z3001 90),Z6168,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z481,Z4052,(R Z7272 u104 104),Z481⟩,⟨(R u90 Z1321 90),(R Z4888 u126 126),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2179,(R (R Z5651 u120 120) u126 126),Z2179,Z2179⟩,⟨(R u63 Z3241 63),Z6404,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4322,Z7644,(R u79 Z656 79)⟩,⟨Z1454,Z5010,Z1454,Z1454⟩,⟨Z2381,(R Z5842 u126 126),Z2381,Z2381⟩,⟨Z3420,Z6597,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3686,(R Z6910 u104 104),(R u65 Z130 65)⟩,⟨(R u79 Z793 79),Z4657,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1809,Z5185,Z1809,Z1809⟩,⟨(R u49 Z2719 49),Z6052,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3877,Z7136,(R u79 Z331 79)⟩,⟨(R u86 Z1110 86),(R Z4779 u20 20),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2095,Z5431,Z2095,Z2095⟩,⟨Z3073,Z6202,Z3073,Z3073⟩⟩,⟨⟨Z507,(R Z4110 u120 120),(R Z7346 u104 104),Z507⟩,⟨(R u90 Z1337 90),Z4906,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5705 u120 120),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u127 Z3261 127),(R Z6466 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z690,Z4422,Z7694,Z690⟩,⟨Z1499,Z5047,Z1499,Z1499⟩,⟨Z2468,Z5858,Z2468,Z2468⟩,⟨Z3467,(R Z6639 u104 104),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3555,Z6720,(R u65 Z24 65)⟩,⟨Z723,Z4486,Z7740,Z723⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5071 u20 20),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2520 49),Z5954,(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3733,Z7000,(R u1 Z199 1)⟩,⟨(R Z939 u20 20),(R Z4712 u120 120),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u102 Z1899 102),(R Z5241 u20 20),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2920 49),Z6088,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z401 u104 104),Z3980,Z7194,(R Z401 u104 104)⟩,⟨(R Z1179 u88 88),(R Z4837 u126 126),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2141,Z5587,Z2141,Z2141⟩,⟨Z3119,Z6248,Z3119,Z3119⟩⟩,⟨⟨Z567,Z4170,(R Z7437 u104 104),Z567⟩,⟨Z1394,(R Z4935 u20 20),Z1394,Z1394⟩,⟨Z2318,(R Z5744 u120 120),Z2318,Z2318⟩,⟨Z3319,Z6530,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,Z6821,(R u1 Z44 1)⟩,⟨(R u79 Z747 79),Z4532,Z7775,(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5134,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2595 49),Z5991,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3773,(R Z7061 u104 104),(R u65 Z239 65)⟩,⟨Z967,Z4743,Z967,Z967⟩,⟨Z1978,(R Z5264 u20 20),Z1978,Z1978⟩,⟨Z2965,Z6130,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),Z4026,(R Z7241 u104 104),(R u65 Z446 65)⟩,⟨(R u90 Z1268 90),Z4876,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2167,Z5628,Z2167,Z2167⟩,⟨Z3196,Z6308,Z3196,Z3196⟩⟩,⟨⟨(R u108 Z610 108),(R Z4224 u20 20),(R Z7612 u104 104),(R u108 Z610 108)⟩,⟨(R u90 Z1431 90),Z4995,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2352,Z5826,Z2352,Z2352⟩,⟨Z3359,Z6560,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3644,Z6870,(R u1 Z101 1)⟩,⟨(R u15 Z764 15),Z4630,(R Z7827 u104 104),(R u15 Z764 15)⟩,⟨Z1783,(R Z5171 u126 126),Z1783,Z1783⟩,⟨Z2658,Z6020,Z2658,Z2658⟩⟩,⟨⟨(R u86 Z290 86),Z3854,Z7119,(R u86 Z290 86)⟩,⟨(R Z1022 u88 88),Z4763,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2029,(R Z5299 u20 20),Z2029,Z2029⟩,⟨(R u63 Z3024 63),Z6176,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z485 u26 26),Z4070,Z7279,(R Z485 u26 26)⟩,⟨(R u90 Z1325 90),(R Z4893 u126 126),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2189,(R Z5660 u120 120),Z2189,Z2189⟩,⟨(R u127 Z3249 127),Z6416,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4340,Z7649,(R u79 Z660 79)⟩,⟨Z1468,Z5031,Z1468,Z1468⟩,⟨(R u102 Z2392 102),(R Z5846 u126 126),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3437,Z6607,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3692,Z6936,(R (R Z164 u20 20) u36 36)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4664 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5189 u126 126),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u63 Z2820 63),Z6059,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3881,Z7146,(R u79 Z341 79)⟩,⟨(R u118 (R u86 Z1120 86) 118),(R (R Z4783 u20 20) u126 126),(R u118 (R u86 Z1120 86) 118),(R u118 (R u86 Z1120 86) 118)⟩,⟨Z2107,Z5443,Z2107,Z2107⟩,⟨Z3086,(R Z6206 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z518 15),(R Z4118 u126 126),Z7361,(R u15 Z518 15)⟩,⟨Z1341,Z4913,Z1341,Z1341⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5726,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3265 63),Z6480,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z694,Z4438,Z7704,Z694⟩,⟨Z1510,(R Z5051 u120 120),Z1510,Z1510⟩,⟨(R Z2477 u44 44),(R Z5865 u126 126),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3493,(R Z6652 u104 104),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3501,Z6669,(R u1 Z5 1)⟩,⟨Z710,Z4456,(R Z7715 u104 104),Z710⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5056 u126 126),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u108 Z2499 108),(R Z5871 u126 126),(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R u100 Z176 100),Z3703,Z6981,(R u100 Z176 100)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4682 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1860 100),(R Z5210 u20 20),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u127 Z2850 127),Z6066,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z353,Z3902,(R Z7157 u104 104),Z353⟩,⟨(R u24 Z1130 24),Z4807,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2119,Z5460,Z2119,Z2119⟩,⟨(R Z3096 u44 44),Z6220,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z539 79),Z4138,Z7412,(R u79 Z539 79)⟩,⟨Z1364,Z4919,Z1364,Z1364⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5732,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u63 Z3270 63),Z6496,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,Z6738,(R u65 Z31 65)⟩,⟨(R u15 Z731 15),Z4500,(R Z7748 u104 104),(R u15 Z731 15)⟩,⟨(R u24 Z1617 24),(R Z5099 u120 120),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2537 113),Z5962,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3746,Z7023,(R u1 Z211 1)⟩,⟨Z950,(R Z4724 u120 120),Z950,Z950⟩,⟨(R u118 (R u102 Z1956 102) 118),(R Z5247 u20 20),(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u49 Z2932 49),Z6099,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z406,Z3998,Z7227,Z406⟩,⟨(R u24 Z1192 24),(R Z4846 u120 120),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2146,Z5600,Z2146,Z2146⟩,⟨(R u63 Z3128 63),Z6260,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4180 u120 120),Z7452,(R Z587 u44 44)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z4963 u120 120),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2331,(R (R Z5751 u120 120) u126 126),Z2331,Z2331⟩,⟨Z3326,Z6539,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3617,(R Z6832 u104 104),(R u65 Z65 65)⟩,⟨(R u79 Z752 79),(R Z4542 u120 120),Z7786,(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5141,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),Z5998,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3799,Z7101,(R (R Z270 u22 22) u38 38)⟩,⟨Z1004,(R Z4748 u120 120),Z1004,Z1004⟩,⟨Z1990,(R Z5286 u20 20),Z1990,Z1990⟩,⟨Z2977,Z6139,Z2977,Z2977⟩⟩,⟨⟨Z455,Z4036,(R Z7250 u104 104),Z455⟩,⟨Z1287,Z4881,Z1287,Z1287⟩,⟨Z2172,(R Z5640 u120 120),Z2172,Z2172⟩,⟨(R Z3202 u54 54),Z6320,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4240 u20 20),Z7634,(R u15 Z622 15)⟩,⟨(R u90 Z1436 90),(R Z5001 u126 126),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2361,Z5833,Z2361,Z2361⟩,⟨Z3378,Z6572,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3663,Z6891,(R u65 Z116 65)⟩,⟨(R u79 Z785 79),(R Z4640 u120 120),Z7841,(R u79 Z785 79)⟩,⟨(R u100 Z1796 100),(R Z5177 u126 126),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2681 100),Z6034,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u15 Z305 15),Z3864,Z7127,(R u15 Z305 15)⟩,⟨(R Z1048 u22 22),(R Z4769 u20 20),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5306 u20 20) u126 126),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z3051 127),Z6190,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 Z497 90),Z4080,Z7303,(R u90 Z497 90)⟩,⟨(R u90 Z1330 90),(R Z4898 u120 120),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2211 u44 44),(R Z5692 u126 126),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3254 127),Z6440,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z678,Z4356,(R Z7672 u104 104),Z678⟩,⟨Z1491,Z5038,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5851 u120 120) u126 126),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3456,Z6620,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3519,Z6692,(R u1 Z12 1)⟩,⟨Z716,Z4464,Z7722,Z716⟩,⟨(R u90 Z1538 90),(R Z5062 u20 20),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2511 49),Z5890,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3710,Z6988,(R u100 Z183 100)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4696,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1885,(R Z5218 u20 20),Z1885,Z1885⟩,⟨(R u24 Z2866 24),Z6071,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z364,Z3946,Z7167,Z364⟩,⟨Z1148,(R Z4812 u126 126),Z1148,Z1148⟩,⟨Z2128,(R Z5485 u120 120),Z2128,Z2128⟩,⟨(R u108 Z3109 108),Z6231,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z550 79),Z4146,Z7422,(R u79 Z550 79)⟩,⟨Z1376,(R Z4926 u20 20),Z1376,Z1376⟩,⟨Z2300,Z5736,Z2300,Z2300⟩,⟨(R u63 Z3274 63),(R Z6507 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3581,Z6753,(R u1 Z37 1)⟩,⟨(R u15 Z737 15),Z4508,Z7755,(R u15 Z737 15)⟩,⟨(R Z1654 u88 88),Z5121,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2543 49),Z5978,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3760,Z7041,(R u65 Z225 65)⟩,⟨Z960,(R Z4732 u126 126),Z960,Z960⟩,⟨(R u118 (R u102 Z1960 102) 118),(R (R Z5255 u20 20) u120 120),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R u113 Z2947 113),Z6106,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4006,(R Z7231 u104 104),(R u1 Z415 1)⟩,⟨Z1235,Z4852,Z1235,Z1235⟩,⟨Z2156,Z5604,Z2156,Z2156⟩,⟨(R u127 Z3163 127),(R Z6268 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4188 u126 126),Z7485,(R Z591 u44 44)⟩,⟨(R u90 Z1422 90),Z4983,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2343,Z5819,Z2343,Z2343⟩,⟨Z3341,Z6547,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z87,Z3632,Z6842,Z87⟩,⟨(R u79 Z757 79),(R Z4550 u126 126),(R Z7802 u104 104),(R u79 Z757 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5145 u120 120),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2632 113),(R Z6004 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3829,Z7108,(R u102 Z277 102)⟩,⟨Z1011,Z4753,Z1011,Z1011⟩,⟨Z2015,(R Z5290 u20 20),Z2015,Z2015⟩,⟨(R Z2989 u26 26),Z6148,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z470,(R Z4046 u126 126),(R Z7258 u104 104),Z470⟩,⟨(R u90 Z1318 90),Z4885,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u108 Z2176 108),(R Z5647 u120 120),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3235 63),Z6340,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4252 u20 20) u126 126),Z7640,(R u79 Z646 79)⟩,⟨Z1445,Z5007,Z1445,Z1445⟩,⟨(R u102 Z2376 102),Z5838,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3413,Z6587,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,Z6900,(R u65 Z127 65)⟩,⟨(R u79 Z789 79),Z4652,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u100 Z1800 100),(R Z5182 u126 126),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2712 49),Z6042,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3874,Z7131,(R u15 Z318 15)⟩,⟨(R Z1075 u117 117),(R Z4776 u20 20),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5310 u20 20) u120 120),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z3062 127),Z6196,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z503,Z4100,Z7333,Z503⟩,⟨(R u90 Z1334 90),(R (R Z4902 u120 120) u126 126),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u108 Z2223 108),(R Z5701 u126 126),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3258 127),Z6456,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z686,Z4364,(R Z7690 u104 104),Z686⟩,⟨Z1495,Z5042,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5855,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3463,(R Z6630 u104 104),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,Z6713,(R u65 Z21 65)⟩,⟨Z720,Z4472,(R Z7734 u104 104),Z720⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5068 u20 20),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2516 49),(R Z5926 u104 104),(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3719,(R Z6994 u104 104),(R u100 Z187 100)⟩,⟨(R u90 (R u86 Z907 86) 90),(R Z4706 u126 126),(R u90 (R u86 Z907 86) 90),(R u90 (R u86 Z907 86) 90)⟩,⟨(R Z1893 u38 38),(R Z5236 u20 20),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u24 Z2879 24),Z6078,(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨(R u24 Z372 24),Z3974,(R Z7181 u104 104),(R u24 Z372 24)⟩,⟨Z1171,Z4834,Z1171,Z1171⟩,⟨Z2134,(R Z5503 u120 120),Z2134,Z2134⟩,⟨(R u108 Z3114 108),Z6242,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4162,Z7430,(R u79 Z557 79)⟩,⟨Z1390,(R Z4932 u20 20),Z1390,Z1390⟩,⟨Z2312,(R Z5740 u120 120),Z2312,Z2312⟩,⟨(R (R Z3316 u120 120) u126 126),Z6517,(R (R Z3316 u120 120) u126 126),(R (R Z3316 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,Z6781,(R u1 Z41 1)⟩,⟨(R u79 Z744 79),Z4526,Z7765,(R u79 Z744 79)⟩,⟨Z1659,(R Z5126 u126 126),Z1659,Z1659⟩,⟨(R u49 Z2550 49),Z5986,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,Z7049,(R u65 Z233 65)⟩,⟨Z964,Z4738,Z964,Z964⟩,⟨(R u118 (R u102 Z1970 102) 118),(R Z5261 u20 20),(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u113 Z2956 113),Z6124,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4020,Z7238,(R u65 Z437 65)⟩,⟨(R u90 Z1264 90),(R Z4856 u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2164 108),Z5625,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3184,Z6292,Z3184,Z3184⟩⟩,⟨⟨Z605,(R Z4208 u20 20),(R Z7590 u104 104),Z605⟩,⟨Z1427,(R Z4988 u120 120),Z1427,Z1427⟩,⟨Z2348,Z5823,Z2348,Z2348⟩,⟨Z3353,Z6556,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R Z6865 u104 104),(R u1 Z91 1)⟩,⟨(R u15 Z761 15),Z4624,(R Z7819 u104 104),(R u15 Z761 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5167,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2645,Z6016,Z2645,Z2645⟩⟩,⟨⟨(R u86 Z287 86),Z3847,Z7115,(R u86 Z287 86)⟩,⟨(R Z1019 u88 88),Z4760,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z2025 u104 104),(R (R Z5295 u20 20) u120 120),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u90 Z3007 90),Z6170,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4056 u20 20),(R Z7274 u104 104),(R Z482 u26 26)⟩,⟨(R u90 Z1322 90),Z4890,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2181,Z5655,Z2181,Z2181⟩,⟨(R u63 Z3242 63),Z6408,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4324,(R Z7645 u104 104),(R u79 Z657 79)⟩,⟨Z1456,(R Z5011 u126 126),Z1456,Z1456⟩,⟨(R u102 Z2383 102),Z5843,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3432,Z6600,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z139,Z3689,Z6913,Z139⟩,⟨(R u79 Z794 79),Z4658,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1817,(R Z5186 u126 126),Z1817,Z1817⟩,⟨Z2806,Z6054,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z334 79),Z3878,Z7139,(R u79 Z334 79)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R Z4780 u20 20),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2096,Z5432,Z2096,Z2096⟩,⟨Z3075,Z6203,Z3075,Z3075⟩⟩,⟨⟨Z512,(R Z4112 u120 120),Z7347,Z512⟩,⟨(R u90 Z1338 90),Z4908,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z5706 u120 120) u126 126),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3262 127),(R Z6468 u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z691,Z4424,Z7696,Z691⟩,⟨Z1500,(R Z5048 u120 120),Z1500,Z1500⟩,⟨Z2469,(R Z5859 u126 126),Z2469,Z2469⟩,⟨Z3488,(R Z6640 u104 104),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3557,Z6721,(R u65 Z25 65)⟩,⟨(R u15 Z726 15),Z4488,(R Z7741 u104 104),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5072 u20 20) u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2524 49),Z5955,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3735,Z7010,(R u1 Z200 1)⟩,⟨(R Z940 u20 20),Z4714,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1901 102),(R Z5243 u20 20),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2921 49),Z6090,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z3982 u20 20),(R Z7195 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1180 u88 88),Z4838,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2142,Z5591,Z2142,Z2142⟩,⟨Z3124,Z6250,Z3124,Z3124⟩⟩,⟨⟨Z568,Z4172,Z7441,Z568⟩,⟨Z1400,(R (R Z4936 u20 20) u126 126),Z1400,Z1400⟩,⟨Z2319,(R Z5747 u120 120),Z2319,Z2319⟩,⟨Z3320,Z6534,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R Z6822 u104 104),(R u1 Z45 1)⟩,⟨(R u79 Z748 79),Z4534,(R Z7776 u104 104),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5135 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2596 49),Z5992,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z244,Z3774,Z7062,Z244⟩,⟨Z969,Z4744,Z969,Z969⟩,⟨Z1980,(R (R Z5265 u20 20) u120 120),Z1980,Z1980⟩,⟨Z2966,Z6131,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z447 65),Z4028,Z7242,(R u65 Z447 65)⟩,⟨(R u90 Z1271 90),Z4877,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2168,Z5630,Z2168,Z2168⟩,⟨(R Z3198 u54 54),Z6310,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4228 u20 20),(R Z7614 u104 104),(R u108 Z611 108)⟩,⟨(R u90 Z1432 90),Z4997,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2354,(R Z5827 u126 126),Z2354,Z2354⟩,⟨Z3372,Z6566,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3645,Z6873,(R u1 Z103 1)⟩,⟨(R u15 Z765 15),Z4632,(R Z7829 u104 104),(R u15 Z765 15)⟩,⟨Z1785,Z5173,Z1785,Z1785⟩,⟨(R (R Z2670 u20 20) u36 36),Z6026,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u102 Z291 102),Z3858,Z7120,(R u102 Z291 102)⟩,⟨Z1023,Z4764,Z1023,Z1023⟩,⟨Z2038,(R (R Z5300 u20 20) u120 120),Z2038,Z2038⟩,⟨(R u63 Z3025 63),Z6182,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z488 90),Z4072,Z7282,(R u90 Z488 90)⟩,⟨(R u90 Z1326 90),Z4894,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2203,Z5661,Z2203,Z2203⟩,⟨(R u127 Z3250 127),Z6420,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z669,Z4344,Z7651,Z669⟩,⟨Z1470,Z5032,Z1470,Z1470⟩,⟨(R Z2397 u126 126),(R Z5847 u120 120),(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨Z3439,Z6608,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3694,Z6971,(R (R Z165 u20 20) u36 36)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4672 u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5190 u120 120),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u63 Z2821 63),Z6060,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3882,Z7151,(R u79 Z343 79)⟩,⟨(R u118 (R u86 Z1121 86) 118),Z4800,(R u118 (R u86 Z1121 86) 118),(R u118 (R u86 Z1121 86) 118)⟩,⟨Z2108,Z5447,Z2108,Z2108⟩,⟨(R Z3092 u44 44),(R Z6208 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4120 u126 126),(R Z7363 u104 104),(R u15 Z519 15)⟩,⟨Z1343,Z4914,Z1343,Z1343⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5728,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u63 Z3266 63),Z6484,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z695,Z4440,(R Z7705 u104 104),Z695⟩,⟨Z1516,Z5052,Z1516,Z1516⟩,⟨Z2478,(R (R Z5867 u120 120) u126 126),Z2478,Z2478⟩,⟨Z3495,Z6658,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,Z6670,(R u1 Z6 1)⟩,⟨Z713,(R Z4458 u120 120),(R Z7717 u104 104),Z713⟩,⟨(R u90 Z1532 90),(R Z5058 u20 20),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2504 u104 104),(R (R Z5872 u120 120) u126 126),(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u100 Z177 100),Z3704,Z6982,(R u100 Z177 100)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4684 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5211 u20 20),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u127 Z2852 127),Z6067,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u24 Z356 24),Z3914,Z7159,(R u24 Z356 24)⟩,⟨(R u24 Z1132 24),Z4809,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2121,(R Z5461 u120 120),Z2121,Z2121⟩,⟨(R Z3097 u44 44),Z6222,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z543 79),Z4140,Z7413,(R u79 Z543 79)⟩,⟨Z1366,(R Z4920 u126 126),Z1366,Z1366⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5733,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u63 Z3271 63),Z6500,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,Z6742,(R u65 Z32 65)⟩,⟨(R u15 Z732 15),(R Z4502 u120 120),(R Z7750 u104 104),(R u15 Z732 15)⟩,⟨(R u24 Z1623 24),(R Z5101 u126 126),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2538 113),Z5964,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3756,Z7026,(R u1 Z212 1)⟩,⟨Z951,(R (R Z4726 u120 120) u126 126),Z951,Z951⟩,⟨(R u102 Z1957 102),(R Z5250 u20 20),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2940 113),Z6100,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4000,Z7228,(R u1 Z408 1)⟩,⟨(R u24 Z1202 24),Z4847,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2153,Z5601,Z2153,Z2153⟩,⟨(R u63 Z3138 63),Z6262,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4182,(R Z7470 u104 104),(R Z588 u44 44)⟩,⟨(R (R Z1416 u20 20) u26 26),Z4964,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2338,(R Z5752 u126 126),Z2338,Z2338⟩,⟨Z3327,Z6540,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,Z6835,(R u65 Z66 65)⟩,⟨(R u79 Z753 79),(R Z4544 u120 120),Z7793,(R u79 Z753 79)⟩,⟨Z1712,Z5142,Z1712,Z1712⟩,⟨(R u113 Z2622 113),Z5999,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3800,Z7103,(R (R Z271 u22 22) u38 38)⟩,⟨Z1005,Z4749,Z1005,Z1005⟩,⟨Z1993,(R Z5287 u20 20),Z1993,Z1993⟩,⟨Z2979,Z6140,Z2979,Z2979⟩⟩,⟨⟨Z459,(R Z4038 u120 120),Z7251,Z459⟩,⟨(R u90 Z1315 90),(R Z4882 u126 126),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u108 Z2173 108),Z5643,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3203 u54 54),(R Z6322 u104 104),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4242 u20 20) u120 120),Z7635,(R u15 Z632 15)⟩,⟨Z1437,Z5004,Z1437,Z1437⟩,⟨Z2364,(R Z5834 u126 126),Z2364,Z2364⟩,⟨Z3380,(R Z6574 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,(R Z6894 u104 104),(R u65 Z117 65)⟩,⟨(R u79 Z786 79),Z4644,Z7850,(R u79 Z786 79)⟩,⟨(R u100 Z1797 100),Z5178,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2683 100),Z6036,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u15 Z308 15),Z3866,Z7128,(R u15 Z308 15)⟩,⟨(R u86 Z1051 86),(R Z4771 u20 20),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5307 u20 20) u120 120),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z3056 127),Z6192,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4092,Z7321,(R u90 Z499 90)⟩,⟨(R u90 Z1331 90),Z4899,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2212 u44 44),Z5693,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3255 127),Z6448,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z681,(R Z4358 u120 120),Z7677,Z681⟩,⟨Z1492,(R Z5039 u120 120),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5852 u126 126),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3458,Z6625,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3521,Z6698,(R u1 Z18 1)⟩,⟨Z717,(R Z4466 u126 126),Z7727,Z717⟩,⟨(R u86 Z1540 86),(R Z5065 u20 20),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2512 49),Z5906,(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨Z184,Z3715,Z6989,Z184⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4698 u120 120),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1886,(R (R Z5219 u20 20) u120 120),Z1886,Z1886⟩,⟨(R u24 Z2869 24),Z6072,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R u24 Z365 24),Z3954,Z7169,(R u24 Z365 24)⟩,⟨Z1155,Z4826,Z1155,Z1155⟩,⟨Z2130,(R Z5491 u120 120),Z2130,Z2130⟩,⟨(R u108 Z3111 108),Z6232,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4148,Z7423,(R u79 Z551 79)⟩,⟨Z1381,(R Z4929 u20 20),Z1381,Z1381⟩,⟨Z2301,(R Z5737 u126 126),Z2301,Z2301⟩,⟨(R u127 Z3296 127),(R Z6508 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3582,(R Z6757 u104 104),(R u1 Z38 1)⟩,⟨(R u15 Z741 15),(R Z4510 u126 126),Z7756,(R u15 Z741 15)⟩,⟨Z1655,Z5122,Z1655,Z1655⟩,⟨(R u49 Z2544 49),Z5980,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,Z7043,(R u65 Z226 65)⟩,⟨Z961,Z4733,Z961,Z961⟩,⟨(R u118 (R u102 Z1967 102) 118),(R Z5256 u20 20),(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u113 Z2952 113),Z6108,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4008,Z7234,(R u1 Z424 1)⟩,⟨(R Z1259 u26 26),Z4853,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2159 u44 44),(R Z5605 u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3166 127),Z6272,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4194 u20 20),Z7578,(R u108 Z595 108)⟩,⟨(R u90 Z1423 90),Z4984,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2344,(R Z5820 u120 120),Z2344,Z2344⟩,⟨Z3345,Z6548,Z3345,Z3345⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z6844,Z88⟩,⟨Z758,(R Z4552 u126 126),Z7804,Z758⟩,⟨(R Z1736 u36 36),Z5146,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2633 113),Z6006,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3830,Z7109,(R u86 Z281 86)⟩,⟨Z1016,Z4755,Z1016,Z1016⟩,⟨Z2016,(R (R Z5291 u20 20) u126 126),Z2016,Z2016⟩,⟨(R Z2990 u26 26),Z6156,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z472,(R Z4048 u126 126),Z7264,Z472⟩,⟨(R u90 Z1319 90),(R Z4886 u120 120),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u108 Z2177 108),Z5648,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3237 63),Z6347,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4318,Z7642,(R u79 Z647 79)⟩,⟨Z1447,Z5008,Z1447,Z1447⟩,⟨Z2378,Z5839,Z2378,Z2378⟩,⟨Z3417,Z6588,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3683,Z6905,(R u65 Z128 65)⟩,⟨(R u79 Z790 79),Z4653,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u100 Z1801 100),Z5183,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2713 49),Z6044,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3875,Z7133,(R u15 Z320 15)⟩,⟨(R u86 Z1107 86),(R Z4777 u20 20),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2083,(R (R (R Z5311 u20 20) u120 120) u126 126),Z2083,Z2083⟩,⟨(R u127 Z3063 127),Z6198,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4104,Z7343,(R u90 Z504 90)⟩,⟨(R u90 Z1335 90),(R Z4903 u126 126),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u108 Z2224 108),(R Z5702 u120 120),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3259 127),Z6460,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z688,(R Z4366 u126 126),Z7691,Z688⟩,⟨Z1496,Z5043,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5856 u126 126),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3464,(R Z6632 u104 104),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,Z6714,(R u65 Z22 65)⟩,⟨Z721,Z4482,Z7735,Z721⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5069 u20 20),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2517 49),Z5938,(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨Z188,Z3722,Z6995,Z188⟩,⟨Z917,(R Z4708 u126 126),Z917,Z917⟩,⟨(R Z1894 u38 38),(R Z5239 u20 20),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2880 u54 54),Z6080,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z375,Z3976,Z7184,Z375⟩,⟨(R Z1176 u88 88),(R Z4835 u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2135,(R Z5506 u120 120),Z2135,Z2135⟩,⟨(R u108 Z3116 108),Z6244,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z562,Z4164,Z7434,Z562⟩,⟨Z1392,(R Z4933 u20 20),Z1392,Z1392⟩,⟨Z2313,Z5741,Z2313,Z2313⟩,⟨Z3317,Z6520,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,Z6806,(R u1 Z42 1)⟩,⟨(R u79 Z745 79),Z4528,Z7767,(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5131,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2551 49),Z5988,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3765,Z7052,(R u65 Z237 65)⟩,⟨Z965,Z4739,Z965,Z965⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5262 u20 20),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2958 113),Z6125,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4022,Z7239,(R u65 Z440 65)⟩,⟨(R u90 Z1265 90),Z4857,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2165 108),Z5626,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3187,Z6302,Z3187,Z3187⟩⟩,⟨⟨(R u108 Z606 108),(R Z4210 u20 20),Z7593,(R u108 Z606 108)⟩,⟨Z1428,(R Z4990 u126 126),Z1428,Z1428⟩,⟨Z2349,Z5824,Z2349,Z2349⟩,⟨Z3355,Z6558,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R Z6866 u104 104),(R u1 Z92 1)⟩,⟨(R u15 Z762 15),Z4626,(R Z7820 u104 104),(R u15 Z762 15)⟩,⟨Z1765,Z5168,Z1765,Z1765⟩,⟨Z2647,Z6018,Z2647,Z2647⟩⟩,⟨⟨(R u102 Z288 102),Z3848,Z7117,(R u102 Z288 102)⟩,⟨Z1020,Z4761,Z1020,Z1020⟩,⟨(R Z2027 u104 104),(R Z5296 u20 20),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z3012 u114 114) u126 126),Z6172,(R (R Z3012 u114 114) u126 126),(R (R Z3012 u114 114) u126 126)⟩⟩,⟨⟨(R Z483 u26 26),Z4062,(R Z7275 u104 104),(R Z483 u26 26)⟩,⟨(R u90 Z1323 90),(R Z4891 u120 120),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2182,Z5656,Z2182,Z2182⟩,⟨(R u63 Z3247 63),Z6410,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4326,Z7646,(R u79 Z658 79)⟩,⟨Z1464,Z5029,Z1464,Z1464⟩,⟨(R u102 Z2385 102),(R Z5844 u120 120),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3433,(R Z6602 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z141,Z3690,Z6916,Z141⟩,⟨Z810,Z4660,Z810,Z810⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5187 u120 120),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u63 Z2814 63),Z6056,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3879,Z7144,(R u79 Z335 79)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R (R Z4781 u20 20) u120 120),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2104,(R Z5440 u120 120),Z2104,Z2104⟩,⟨Z3080,Z6204,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z513 15),Z4114,(R Z7355 u104 104),(R u15 Z513 15)⟩,⟨(R u90 Z1339 90),Z4909,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u108 Z2275 108),(R Z5707 u126 126),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3263 127),Z6470,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z692,Z4426,(R Z7698 u104 104),Z692⟩,⟨Z1503,Z5049,Z1503,Z1503⟩,⟨(R Z2475 u44 44),(R Z5863 u120 120),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3489,(R Z6642 u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3559,Z6727,(R u65 Z27 65)⟩,⟨(R u15 Z727 15),Z4492,Z7742,(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5090,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),Z5956,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3737,(R Z7016 u104 104),(R u1 Z201 1)⟩,⟨(R Z941 u20 20),Z4716,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1906 102),(R (R Z5244 u20 20) u120 120),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2926 49),Z6091,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z3984 u20 20),Z7198,(R (R Z403 u88 88) u104 104)⟩,⟨Z1181,Z4842,Z1181,Z1181⟩,⟨Z2143,(R Z5595 u120 120),Z2143,Z2143⟩,⟨(R u63 Z3125 63),Z6252,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z576,Z4174,(R Z7446 u104 104),Z576⟩,⟨Z1401,Z4954,Z1401,Z1401⟩,⟨Z2326,Z5748,Z2326,Z2326⟩,⟨Z3323,Z6535,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,Z6823,(R u65 Z62 65)⟩,⟨(R u79 Z749 79),Z4536,(R Z7778 u104 104),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5136,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),Z5994,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z247,Z3793,Z7067,Z247⟩,⟨Z998,Z4745,Z998,Z998⟩,⟨Z1983,(R Z5266 u20 20),Z1983,Z1983⟩,⟨Z2968,Z6132,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z449 65),Z4030,Z7244,(R u65 Z449 65)⟩,⟨Z1274,Z4878,Z1274,Z1274⟩,⟨Z2169,(R Z5635 u120 120),Z2169,Z2169⟩,⟨(R Z3199 u54 54),Z6312,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z612,(R Z4232 u20 20),Z7622,Z612⟩,⟨(R u90 Z1433 90),Z4998,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2355,Z5828,Z2355,Z2355⟩,⟨Z3373,Z6567,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,Z6880,(R u1 Z104 1)⟩,⟨(R u15 Z766 15),Z4634,(R Z7831 u104 104),(R u15 Z766 15)⟩,⟨(R Z1786 u36 36),Z5174,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6028,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3860,(R Z7121 u104 104),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1037,(R Z4765 u120 120),Z1037,Z1037⟩,⟨Z2039,(R Z5301 u20 20),Z2039,Z2039⟩,⟨(R u63 Z3037 63),Z6184,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4074,Z7287,(R u90 Z491 90)⟩,⟨(R u90 Z1327 90),(R Z4895 u120 120),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2204,Z5682,Z2204,Z2204⟩,⟨(R u127 Z3251 127),(R Z6424 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z671,Z4348,Z7666,Z671⟩,⟨Z1471,Z5034,Z1471,Z1471⟩,⟨Z2401,Z5848,Z2401,Z2401⟩,⟨Z3451,Z6615,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3696,Z6972,(R (R Z167 u20 20) u36 36)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4676,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1854 100),(R (R Z5191 u120 120) u126 126),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u63 Z2823 63),Z6062,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3883,(R Z7152 u104 104),(R u79 Z344 79)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z4801,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2109,(R Z5451 u120 120),Z2109,Z2109⟩,⟨Z3093,Z6210,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z524 15),(R Z4124 u20 20),Z7373,(R u15 Z524 15)⟩,⟨Z1344,Z4916,Z1344,Z1344⟩,⟨(R u108 Z2280 108),(R Z5729 u120 120),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3267 63),Z6490,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z696,Z4444,Z7711,Z696⟩,⟨(R u90 Z1527 90),(R Z5053 u126 126),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2479 u44 44),(R Z5868 u126 126),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3496,Z6660,Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41017 ok41017)
