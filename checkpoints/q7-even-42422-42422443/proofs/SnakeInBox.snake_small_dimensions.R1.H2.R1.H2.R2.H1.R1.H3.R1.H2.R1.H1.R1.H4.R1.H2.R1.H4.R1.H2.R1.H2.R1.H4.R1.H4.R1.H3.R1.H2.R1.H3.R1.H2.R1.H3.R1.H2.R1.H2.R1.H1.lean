import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s38667 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980549853) (lf 9002677715489687502856) (lf 57349)) (node (lf 10477894764999764770828) (lf 1008895936393117712) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1581121) (lf 7084252369413516525592) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 1008908577555513402) (lf 1990891) (lf 1990891))) (node (node (lf 9740061023700435124228) (lf 3326217) (lf 111060607123476) (lf 9740061023700435124228)) (node (lf 15101075617) (lf 1597480) (lf 15101075617) (lf 15101075617)) (node (lf 1613965) (lf 981870486713860124) (lf 1613965) (lf 1613965)) (node (lf 16846266603) (lf 9298167932724164952142) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892968591) (lf 3375425) (lf 120958225186866) (lf 13892968591)) (node (lf 11745452199) (lf 1080966176089964602) (lf 11745452199) (lf 11745452199)) (node (lf 64327672045589) (lf 927841584031383592) (lf 64327672045589) (lf 64327672045589)) (node (lf 1974505) (lf 1044912086343999500) (lf 1974505) (lf 1974505))) (node (node (lf 10268893331) (lf 3211625) (lf 9002893914660080746552) (lf 10268893331)) (node (lf 31339772715033) (lf 1008926174237950042) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029609626) (lf 123156845821996) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 113643749955258445950943288) (lf 16376127604) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1335431) (lf 2105535) (lf 9002758780282980319240) (lf 1335431)) (node (lf 14832345237) (lf 13087473688) (lf 14832345237) (lf 14832345237)) (node (lf 1663171) (lf 1134990677302902808) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 9298086860234290741312) (lf 15638241477) (lf 15638241477))) (node (node (lf 2885804043) (lf 3326229) (lf 8117396136133673811988) (lf 2885804043)) (node (lf 100617059360903) (lf 11543273516) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040714383) (lf 864776895999770652) (lf 16040714383) (lf 16040714383)) (node (lf 13429788193594314407980) (lf 8855446081551400173658) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10805715085) (lf 3260743) (lf 120959433146436) (lf 10805715085)) (node (lf 16174817425) (lf 1135012667535654947) (lf 16174817425) (lf 16174817425)) (node (lf 135804116164807) (lf 1135012667535654952) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315699) (lf 1004413777510744084) (lf 16846315699) (lf 16846315699))) (node (node (lf 48930482233353) (lf 3178869) (lf 9002956971651933814852) (lf 48930482233353)) (node (lf 12953526425) (lf 7084252365015470014480) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441811996) (lf 819750795330633774) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141303956185273) (lf 1004423675531460664) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 10000343173) (lf 8658067521) (lf 9002983960264349253640) (lf 10000343173)) (node (lf 1564833) (lf 878301993364799516) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768159698950) (lf 8264961083723387158552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 13825114190) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740957921293) (lf 3522847) (lf 9003001981259928535060) (lf 24740957921293)) (node (lf 1400875) (lf 11678277678) (lf 1400875) (lf 1400875)) (node (lf 50033483997203) (lf 981870486714220572) (lf 50033483997203) (lf 50033483997203)) (node (lf 7584210991) (lf 12818907144) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 3342675) (lf 129756465823826) (lf 14161207443)) (node (lf 8929061901273685835922) (lf 16107724912) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287332377) (lf 136347495596072) (lf 53332287332377) (lf 53332287332377)) (node (lf 139104933028069) (lf 11409285162) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 101715094446217) (lf 3359103) (lf 8707908148962381332554) (lf 101715094446217)) (node (lf 102816351084699) (lf 94567664025616) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843423) (lf 8265105211006091182126) (lf 1843423) (lf 1843423)) (node (lf 8255135803) (lf 1004418179181199434) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 13355786375) (lf 9482761497348356702400) (lf 134149814779916) (lf 13355786375)) (node (lf 6509830173) (lf 1008913529384468508) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 963853888913047576) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803301) (lf 136353804124246) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1171471) (lf 3457327) (lf 101166478721066) (lf 1171471)) (node (lf 1417261) (lf 107214598209590) (lf 1417261) (lf 1417261)) (node (lf 64327403610195) (lf 837764092583575592) (lf 64327403610195) (lf 64327403610195)) (node (lf 13577380161132323242088) (lf 9396019212) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86321931657363) (lf 3277149) (lf 9002893904764476096550) (lf 86321931657363)) (node (lf 93696104730989123407757334) (lf 117658683621460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 8264961094718503436332) (lf 1794139) (lf 1794139)) (node (lf 16577880247) (lf 14966931530) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107127827) (lf 878296495001272336) (lf 6107127827) (lf 6107127827)) (node (lf 16980123821) (lf 123154966773776) (lf 16980123821) (lf 16980123821)) (node (lf 9445746397716005191840) (lf 1008906378532257846) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 14020102025499227619436) (lf 1044956066809110620) (lf 14020102025499227619436) (lf 14020102025499227619436))))) (node (node (node (node (lf 155655) (lf 1056879) (lf 101164197019656) (lf 155655)) (node (lf 10478164980977407000588) (lf 1116999919636250640) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1441222253865320480) (lf 8264843990133075312664) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1990819) (lf 9298167921729048674362) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432583) (lf 3260685) (lf 127553281785876) (lf 84122371432583)) (node (lf 352291) (lf 123156241842216) (lf 352291) (lf 352291)) (node (lf 15906611397) (lf 94568469331996) (lf 15906611397) (lf 15906611397)) (node (lf 16846250187) (lf 1135024762163740756) (lf 16846250187) (lf 16846250187))) (node (node (lf 18143082815497) (lf 3506497) (lf 107764488110136) (lf 18143082815497)) (node (lf 16040452263) (lf 12886237248) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400518164) (lf 1116992771199516712) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852679219) (lf 9932890132) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159251) (lf 3260781) (lf 8707809059874974351416) (lf 12282159251)) (node (lf 66524816023593) (lf 1080987068958376032) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057755) (lf 927836086876094508) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775554777) (lf 1004410480183771174) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 1597579) (lf 2056383) (lf 8707691939896383438856) (lf 1597579)) (node (lf 270359) (lf 963859940656201752) (lf 270359) (lf 270359)) (node (lf 1459212463387459588) (lf 7600833261072361553944) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1099008067021611204) (lf 1080969471202066496) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 11476770955) (lf 3473689) (lf 8117450179329202356244) (lf 11476770955)) (node (lf 1035927981531652258) (lf 94563637493795) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1695889) (lf 113260167282716) (lf 1695889) (lf 1695889)) (node (lf 16980484331) (lf 9298276025712291807322) (lf 16980484331) (lf 16980484331))) (node (node (lf 1204243) (lf 3195211) (lf 118760544075846) (lf 1204243)) (node (lf 1080969475363537040) (lf 13826023502) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 8191327264458147414166) (lf 14630469672) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727597867123) (lf 1004421474092253204) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 84628054252200188107210772) (lf 3424633) (lf 9002983993249698086980) (lf 84628054252200188107210772)) (node (lf 1116998273120780440) (lf 8855139796094808195088) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16980353243) (lf 7896071250339426730030) (lf 16980353243) (lf 16980353243)) (node (lf 9445854497302812360888) (lf 945863680263340100) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 13221666949) (lf 8657969249) (lf 91268860657676) (lf 13221666949)) (node (lf 1564827) (lf 10940022812) (lf 1564827) (lf 1564827)) (node (lf 1035945575865442498) (lf 8043645190834743672856) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15503777959) (lf 131955220676686) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887652997285959254020) (lf 3424553) (lf 93469628776486) (lf 9887652997285959254020)) (node (lf 90068884478223274941366282) (lf 963877534318641198) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438002440724053245970) (lf 1134992876326518812) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194347) (lf 1004393985495842824) (lf 16175194347) (lf 16175194347))) (node (node (lf 7748434236364146507923) (lf 3408215) (lf 129756868477016) (lf 7748434236364146507923)) (node (lf 2007219) (lf 16912769148) (lf 2007219) (lf 2007219)) (node (lf 12691792317210438565912) (lf 1080983764853276712) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2023543) (lf 14966734898) (lf 2023543) (lf 2023543))) (node (node (lf 119307817394313) (lf 3539327) (lf 8560280157574954451026) (lf 119307817394313)) (node (lf 1581243) (lf 100065222246416) (lf 1581243) (lf 1581243)) (node (lf 1843297) (lf 864791189650931766) (lf 1843297) (lf 1843297)) (node (lf 16980598971) (lf 1044946171204460618) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 8560117989505461846028) (lf 13355901063)) (node (lf 4362346513) (lf 1135014318951071772) (lf 4362346513) (lf 4362346513)) (node (lf 15772377291) (lf 1134990677303263256) (lf 15772377291) (lf 15772377291)) (node (lf 136355080093924) (lf 136354072559706) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5301739535) (lf 3277107) (lf 115460130095146) (lf 5301739535)) (node (lf 15906218155) (lf 1008906383028650038) (lf 15906218155) (lf 15906218155)) (node (lf 51132995624981) (lf 94563637493800) (lf 51132995624981) (lf 51132995624981)) (node (lf 1657395039200723048) (lf 801717705861644300) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10537345173) (lf 3440993) (lf 8707836071577133973542) (lf 10537345173)) (node (lf 100617327796375) (lf 123151745450019) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961242) (lf 105564659515436) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9150697582724241866934) (lf 14497079384) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361547) (lf 864780748316999696) (lf 10537361547) (lf 10537361547)) (node (lf 2072733) (lf 8265069165716397735952) (lf 2072733) (lf 2072733)) (node (lf 942183) (lf 105565599039546) (lf 942183) (lf 942183)) (node (lf 14020102025498824900700) (lf 1099008066416705644) (lf 14020102025498824900700) (lf 14020102025498824900700))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1007711) (lf 115457848393736) (lf 77978150488493595035746308)) (node (lf 10537361549) (lf 107212584583192) (lf 10537361549) (lf 10537361549)) (node (lf 2105537) (lf 864774695634141208) (lf 2105537) (lf 2105537)) (node (lf 7315726437) (lf 119859653066816) (lf 7315726437) (lf 7315726437))) (node (node (lf 83572078723204) (lf 3408145) (lf 7748380189865518874644) (lf 83572078723204)) (node (lf 1466531) (lf 136352529055784) (lf 1466531) (lf 1466531)) (node (lf 1062970471896088716) (lf 7084333436405832597532) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1941613) (lf 1080987063388209236) (lf 1941613) (lf 1941613))) (node (node (lf 1224996691971784716) (lf 3195205) (lf 118759604551736) (lf 1224996691971784716)) (node (lf 11745468561) (lf 105564055699520) (lf 11745468561) (lf 11745468561)) (node (lf 103366625961301253300994070) (lf 1008908577555300392) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7718199347) (lf 1004400583371014164) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429905047) (lf 3285391) (lf 9003002001051137835064) (lf 14429905047)) (node (lf 11511308769138242404392) (lf 1117024659922944112) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 68725718605853) (lf 1116987273641623596) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905775325369) (lf 1099000916571226162) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1089541) (lf 1958111) (lf 8560172030501967134728) (lf 1089541)) (node (lf 221199) (lf 1116982327987077144) (lf 221199) (lf 221199)) (node (lf 15369543813) (lf 8855211858086892765208) (lf 15369543813) (lf 15369543813)) (node (lf 7047274567) (lf 9298122889031309770816) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476885643) (lf 3440925) (lf 7969939277134040809492) (lf 11476885643)) (node (lf 31338833174537) (lf 981891932693938220) (lf 31338833174537) (lf 31338833174537)) (node (lf 1974497) (lf 123155772080156) (lf 1974497) (lf 1974497)) (node (lf 16980484325) (lf 9298276037806919712880) (lf 16980484325) (lf 16980484325))) (node (node (lf 3422740499) (lf 3342667) (lf 118760812511306) (lf 3422740499)) (node (lf 32439284424723) (lf 14631329882) (lf 32439284424723) (lf 32439284424723)) (node (lf 1777753) (lf 16912449576) (lf 1777753) (lf 1777753)) (node (lf 68727329300565) (lf 1062954525352886292) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 101715094462613) (lf 3219847) (lf 9003074065242245660740) (lf 101715094462613)) (node (lf 11585104751532957909018) (lf 9664004112) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101304989) (lf 113261375242286) (lf 15101304989) (lf 15101304989)) (node (lf 9445854496202495295672) (lf 990899676537126980) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1543577607) (lf 17249050865) (lf 107761535320076) (lf 1543577607)) (node (lf 1826967) (lf 85767544397852) (lf 1826967) (lf 1826967)) (node (lf 8486466157489704943750) (lf 113259898847256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243881) (lf 14630469716) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10537246859) (lf 3195179) (lf 108862791794726) (lf 10537246859)) (node (lf 129204361732267) (lf 837769597188259894) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410953375891) (lf 9298140883638609985564) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040943823) (lf 909801897895477256) (lf 16040943823) (lf 16040943823))) (node (node (lf 46731190509587) (lf 3277145) (lf 134155183489116) (lf 46731190509587)) (node (lf 16443187349) (lf 963883583041880142) (lf 16443187349) (lf 16443187349)) (node (lf 136903762043033) (lf 1135030259721961512) (lf 136903762043033) (lf 136903762043033)) (node (lf 7986896983) (lf 13154902084) (lf 7986896983) (lf 7986896983))) (node (node (lf 7969714099905612644488) (lf 119859854393379) (lf 9003002018643323879512) (lf 7969714099905612644488)) (node (lf 1532077) (lf 864770298930003984) (lf 1532077) (lf 1532077)) (node (lf 12987084341976450695200) (lf 12214501430) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16846250171) (lf 990907373118521426) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13745036271623) (lf 3293443) (lf 9002983962463372509196) (lf 13745036271623)) (node (lf 10805813393) (lf 107214061027368) (lf 10805813393) (lf 10805813393)) (node (lf 1663173) (lf 9150593950447406153752) (lf 1663173) (lf 1663173)) (node (lf 7449976939) (lf 138553498501216) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301985295) (lf 3309881) (lf 129753781469226) (lf 5301985295)) (node (lf 1941677) (lf 1116992774085738550) (lf 1941677) (lf 1941677)) (node (lf 51133264076869) (lf 1080958476085461032) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175194345) (lf 891817738975625228) (lf 16175194345) (lf 16175194345))) (node (node (lf 1237015) (lf 3539297) (lf 7748515314347014651954) (lf 1237015)) (node (lf 9076653869361651925158) (lf 136350381572180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139035) (lf 8265006130714777223212) (lf 138003542139035) (lf 138003542139035)) (node (lf 66528440295513) (lf 14764728412) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14698111123) (lf 13087408144) (lf 14698111123) (lf 14698111123)) (node (lf 532543) (lf 1116971880478834704) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 113262180548666) (lf 1925349) (lf 1925349)) (node (lf 16980599021) (lf 7231754255613330292744) (lf 16980599021) (lf 16980599021))))) (node (node (node (node (lf 1335429) (lf 2105595) (lf 129751499767816) (lf 1335429)) (node (lf 10805813389) (lf 837759151089598488) (lf 10805813389) (lf 10805813389)) (node (lf 614467) (lf 963853888912687128) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 138551351017536) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 3178773) (lf 7748434233061047418900) (lf 1006739467)) (node (lf 56628540153895) (lf 878304193461829676) (lf 56628540153895) (lf 56628540153895)) (node (lf 12322920488879339913230) (lf 819740899725983772) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68726792429613) (lf 1135039055815114836) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1187983) (lf 3342661) (lf 134152767569976) (lf 1187983)) (node (lf 16174669969) (lf 1008911880586788928) (lf 16174669969) (lf 16174669969)) (node (lf 135804250415315) (lf 963875879145439272) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443662515) (lf 1004410478975811604) (lf 16443662515) (lf 16443662515))) (node (node (lf 48929945346069) (lf 3457393) (lf 7969939303522319876164) (lf 48929945346069)) (node (lf 16711622839) (lf 7084234350616960499728) (lf 16711622839) (lf 16711622839)) (node (lf 68725718556701) (lf 9298140892434703007788) (lf 68725718556701) (lf 68725718556701)) (node (lf 136905641238745) (lf 1004413779926663224) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1409392645) (lf 2105473) (lf 8117513223126915891208) (lf 1409392645)) (node (lf 86441664369572614215221262) (lf 774708756574732316) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504854511682) (lf 7084369463003828371480) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040927463) (lf 8855446067257749012544) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 3359007) (lf 8117540251321749930004) (lf 1155085)) (node (lf 1333096278779019272) (lf 1080971124496269356) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 131956429406352) (lf 927827290783072284) (lf 131956429406352) (lf 131956429406352)) (node (lf 1957999) (lf 630578720997998600) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 3490127) (lf 134153975529546) (lf 10403094675)) (node (lf 12550856883) (lf 15033983072) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769431) (lf 117653516222504) (lf 66526963769431) (lf 66526963769431)) (node (lf 13724936101522781798484) (lf 12819152934) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 119309428007063) (lf 3441021) (lf 9003002008747719229510) (lf 119309428007063)) (node (lf 16845856947) (lf 1116971880478474256) (lf 16845856947) (lf 16845856947)) (node (lf 794719) (lf 136351119769646) (lf 794719) (lf 794719)) (node (lf 8389615675) (lf 909835982755938374) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4765048839) (lf 17249018081) (lf 118756651761676) (lf 4765048839)) (node (lf 1318945) (lf 963877533110681628) (lf 1318945) (lf 1318945)) (node (lf 12175328519692063694914) (lf 131951596797976) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13282196226605860044900) (lf 16912449620) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11611021453) (lf 3326251) (lf 127554489745446) (lf 11611021453)) (node (lf 8633913991695816810658) (lf 13087719478) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1089990970752647314) (lf 9298239962830412316700) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16040714415) (lf 1044909887320743944) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182981046451145187346) (lf 3490139) (lf 7305739406784581795878) (lf 10182981046451145187346)) (node (lf 31339772796967) (lf 1080977173353726030) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117015867454570648) (lf 95669054717996) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130791) (lf 13288333382) (lf 16712130791) (lf 16712130791))) (node (node (lf 7969822190145161560200) (lf 878287698908119056) (lf 8707908158857985982556) (lf 7969822190145161560200)) (node (lf 1581229) (lf 9298023783451228373008) (lf 1581229) (lf 1581229)) (node (lf 17248821469) (lf 136351656640566) (lf 17248821469) (lf 17248821469)) (node (lf 68727732084845) (lf 1004423677678944344) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 22541666164741) (lf 3178761) (lf 93468420816916) (lf 22541666164741)) (node (lf 12953329817) (lf 107215269134376) (lf 12953329817) (lf 12953329817)) (node (lf 14832722117) (lf 774704900767809564) (lf 14832722117) (lf 14832722117)) (node (lf 7449960523) (lf 1008919572671791182) (lf 7449960523) (lf 7449960523))) (node (node (lf 11745222795) (lf 3440955) (lf 108863597101106) (lf 11745222795)) (node (lf 61026049810471) (lf 927848738104918074) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933972254741) (lf 11677319208) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248952557) (lf 1004418175020449804) (lf 17248952557) (lf 17248952557))) (node (node (lf 5838675991) (lf 3260771) (lf 7748515317645549535288) (lf 5838675991)) (node (lf 1515577) (lf 1008923977362178134) (lf 1515577) (lf 1515577)) (node (lf 138003407790235) (lf 113261241024556) (lf 138003407790235) (lf 138003407790235)) (node (lf 66528306077753) (lf 15571083368) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8043618171440365453450) (lf 963859940119330832) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581247) (lf 8265123208911926280208) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 131953878499386) (lf 1925351) (lf 1925351)) (node (lf 17249050869) (lf 7748299118475156291592) (lf 17249050869) (lf 17249050869)))))) (node (node (node (node (node (lf 90117) (lf 16980484317) (lf 91268592222216) (lf 90117)) (node (lf 85837127537679366701088780) (lf 1008913528579162128) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1441187619047669792) (lf 85772107743256) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1925315) (lf 8265105217603160948794) (lf 1925315) (lf 1925315))) (node (node (lf 9740061028098481635332) (lf 3178765) (lf 115458653700116) (lf 9740061028098481635332)) (node (lf 8265006124671490523280) (lf 10939433000) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1941725) (lf 1008892084880736284) (lf 1941725) (lf 1941725)) (node (lf 15906726059) (lf 981902372551442516) (lf 15906726059) (lf 15906726059))) (node (node (lf 7600842263877932630150) (lf 3408193) (lf 127555295051826) (lf 7600842263877932630150)) (node (lf 11745452175) (lf 1080971125435793466) (lf 11745452175) (lf 11745452175)) (node (lf 64327135043605) (lf 100061195714600) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105585) (lf 1062926485121916940) (lf 2105585) (lf 2105585))) (node (node (lf 10268893319) (lf 3309929) (lf 8707773031077955321912) (lf 10268893319)) (node (lf 66524279136297) (lf 1008926176385433690) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956382669815962) (lf 131952938975276) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 113643749955258445950812216) (lf 16375513183) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 1597575) (lf 2056439) (lf 7231952413996934955016) (lf 1597575)) (node (lf 14832345229) (lf 927831143637172248) (lf 14832345229) (lf 14832345229)) (node (lf 1728707) (lf 6715389545532692463640) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 963875879145603136) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033517067) (lf 3375385) (lf 9002839851673342902292) (lf 5033517067)) (node (lf 127005875364007) (lf 13087637548) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092016033906830) (lf 8043645193033766928412) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788191944845590572) (lf 9150593986731289870426) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1187981) (lf 3293511) (lf 127556503011396) (lf 1187981)) (node (lf 105564794618000) (lf 1135012670153392192) (lf 105564794618000) (lf 105564794618000)) (node (lf 135804116164759) (lf 13825065000) (lf 135804116164759) (lf 135804116164759)) (node (lf 16309182643) (lf 945837291984273428) (lf 16309182643) (lf 16309182643))) (node (node (lf 48932092846089) (lf 3277173) (lf 8117540277710028996676) (lf 48932092846089)) (node (lf 16711688377) (lf 85771570872336) (lf 16711688377) (lf 16711688377)) (node (lf 15101305051) (lf 7084387489496965791790) (lf 15101305051) (lf 15101305051)) (node (lf 141303956054201) (lf 1099000916973879352) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 13221568645) (lf 8658034801) (lf 8560280116893024223240) (lf 13221568645)) (node (lf 1826977) (lf 837759151358033948) (lf 1826977) (lf 1826977)) (node (lf 127008023109831) (lf 9150404799263056248856) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 117661569302606) (lf 16040911015) (lf 16040911015))) (node (node (lf 80999653353768227677749252) (lf 3162407) (lf 8707908119275567382548) (lf 80999653353768227677749252)) (node (lf 32438747504683) (lf 13087653934) (lf 32438747504683) (lf 32438747504683)) (node (lf 63227623530515) (lf 1008892084881096732) (lf 63227623530515) (lf 63227623530515)) (node (lf 7449927727) (lf 9127583752) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013756563) (lf 3391829) (lf 134154512400466) (lf 12013756563)) (node (lf 1515699) (lf 16644333688) (lf 1515699) (lf 1515699)) (node (lf 66526426865689) (lf 138546787287080) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980582645) (lf 14966669354) (lf 16980582645) (lf 16980582645))) (node (node (lf 119307280490633) (lf 3383707) (lf 8117540285406610391122) (lf 119307280490633)) (node (lf 138001260109995) (lf 774698306382430224) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 9298167915131978907694) (lf 1827035) (lf 1827035)) (node (lf 16980599027) (lf 972888576562495562) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11208351879) (lf 3162371) (lf 6789149493632830849036) (lf 11208351879)) (node (lf 2214797329) (lf 1080953531236483100) (lf 2214797329) (lf 2214797329)) (node (lf 14698537163) (lf 981868287690965016) (lf 14698537163) (lf 14698537163)) (node (lf 1117024664621465828) (lf 138552827412566) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1140973579) (lf 3506479) (lf 107763548586026) (lf 1140973579)) (node (lf 59926403964941) (lf 963877534855512118) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933972369429) (lf 864785690750451752) (lf 48933972369429) (lf 48933972369429)) (node (lf 13577380161132323242088) (lf 14966423564) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10268876947) (lf 3318163) (lf 7969885243834116915238) (lf 10268876947)) (node (lf 101717107957927) (lf 117660831105108) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 102266124582956) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781975) (lf 14094426194) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107127819) (lf 819744752043212816) (lf 6107127819) (lf 6107127819)) (node (lf 16980123805) (lf 131951059927056) (lf 16980123805) (lf 16980123805)) (node (lf 843877) (lf 1135007169977679926) (lf 843877) (lf 843877)) (node (lf 14020102025499227619420) (lf 1062970465587028060) (lf 14020102025499227619420) (lf 14020102025499227619420))))) (node (node (node (node (lf 155659) (lf 1056863) (lf 107761266884616) (lf 155659)) (node (lf 10478164982626875768844) (lf 1134996725959720976) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1581241) (lf 9297861658262689251352) (lf 1581241) (lf 1581241)) (node (lf 1597603) (lf 113262583201856) (lf 1597603) (lf 1597603))) (node (node (lf 684626317392527492) (lf 3293453) (lf 129752305074196) (lf 684626317392527492)) (node (lf 417827) (lf 123158389325864) (lf 417827) (lf 417827)) (node (lf 14832672909) (lf 8043555121041219354652) (lf 14832672909) (lf 14832672909)) (node (lf 16846250155) (lf 1008926169741606996) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035172900632860393480) (lf 3522881) (lf 108863999754296) (lf 10035172900632860393480)) (node (lf 96218744414351) (lf 12885450816) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 1135007169977434152) (lf 1761367) (lf 1761367)) (node (lf 7986896979) (lf 14966489108) (lf 7986896979) (lf 7986896979))) (node (node (lf 14429642899) (lf 3309933) (lf 9002956965054864048184) (lf 14429642899)) (node (lf 66524816023577) (lf 1117015863829921888) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555816989) (lf 8265069181109560524844) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905775554745) (lf 909818390569893926) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1335443) (lf 2023663) (lf 7748515291257270468616) (lf 1335443)) (node (lf 270351) (lf 963877532842246168) (lf 270351) (lf 270351)) (node (lf 1459221259480481796) (lf 774702704428941336) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1892455) (lf 1116998268757901376) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3490073) (lf 8560172037099036901396) (lf 13624254603)) (node (lf 1035923583015338118) (lf 94563637682220) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16175079631) (lf 10469670940) (lf 16175079631) (lf 16175079631)) (node (lf 15906726061) (lf 9150666047623862812768) (lf 15906726061) (lf 15906726061))) (node (node (lf 1812111379) (lf 3244363) (lf 127556637229126) (lf 1812111379)) (node (lf 131954281660560) (lf 1335380) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798002144061571222) (lf 15033172008) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329415253) (lf 990873288258060308) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 84628054252200188107210760) (lf 3449251) (lf 8560280149878373056580) (lf 84628054252200188107210760)) (node (lf 1531963) (lf 774698303698042896) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 8265006131814288850990) (lf 14832853149) (lf 14832853149)) (node (lf 9445854497302812229816) (lf 1004418178778546244) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 882786900221427845) (lf 8657969217) (lf 93467883945996) (lf 882786900221427845)) (node (lf 1826971) (lf 13087506460) (lf 1826971) (lf 1826971)) (node (lf 963883583311200390) (lf 8265006119719660945432) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870068535266164902) (lf 136353267253326) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321394720907) (lf 3457321) (lf 97867675353126) (lf 86321394720907)) (node (lf 90068884532266470469812234) (lf 981891932828155950) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020455122562727954) (lf 8265105201110486532124) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194343) (lf 1004403881100640264) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 3424599) (lf 134154915053656) (lf 1220629)) (node (lf 16443138197) (lf 16913031292) (lf 16443138197) (lf 16443138197)) (node (lf 12691900407449987481624) (lf 1135026961187029032) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 8121147495) (lf 12819300408) (lf 8121147495) (lf 8121147495))) (node (node (lf 119309428072601) (lf 107213926793251) (lf 9003002015344788996178) (lf 119309428072601)) (node (lf 12953542829) (lf 819734302656217104) (lf 12953542829) (lf 12953542829)) (node (lf 12987084341976450695256) (lf 8265006136212335362102) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 16846315739) (lf 1062960569982378058) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 13356032135) (lf 3227907) (lf 7969876222341210996748) (lf 13356032135)) (node (lf 6509830161) (lf 94560953106467) (lf 6509830161) (lf 6509830161)) (node (lf 14698504331) (lf 8855401009271242670104) (lf 14698504331) (lf 14698504331)) (node (lf 136355549880550) (lf 138553095848026) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 5301723147) (lf 3309875) (lf 118758665027626) (lf 5301723147)) (node (lf 11611234445) (lf 1008913531129298998) (lf 11611234445) (lf 11611234445)) (node (lf 64327135158341) (lf 963864884028997672) (lf 64327135158341) (lf 64327135158341)) (node (lf 1657395039200706664) (lf 860288693293219852) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10268876933) (lf 3473761) (lf 9002983976757023670310) (lf 10268876933)) (node (lf 135801968418983) (lf 123156241842260) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357895706) (lf 7600923344060025405484) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2039929) (lf 14496292952) (lf 2039929) (lf 2039929))) (node (node (lf 12550643867) (lf 9663963152) (lf 12550643867) (lf 12550643867)) (node (lf 16979959965) (lf 963849490866536464) (lf 16979959965) (lf 16979959965)) (node (lf 942187) (lf 7896071256936496496698) (lf 942187) (lf 942187)) (node (lf 139105067245805) (lf 76974940848136) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 1106053) (lf 974959) (lf 118756383326216) (lf 1106053)) (node (lf 14832345243) (lf 774708756306296856) (lf 14832345243) (lf 14832345243)) (node (lf 1597507) (lf 10200875032) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 123158187999296) (lf 7852597349) (lf 7852597349))) (node (node (lf 83572548509830) (lf 3457297) (lf 9002758786880050085908) (lf 83572548509830)) (node (lf 1368103) (lf 138549404860456) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 95667980976156) (lf 1695823) (lf 1695823)) (node (lf 68727060930667) (lf 1117015860944044116) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1224996691971784712) (lf 3227973) (lf 120958627840056) (lf 1224996691971784712)) (node (lf 16174669997) (lf 963875879145439267) (lf 16174669997) (lf 16174669997)) (node (lf 103367511432038939215151126) (lf 12885426216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896691) (lf 828743701672427540) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026202252887867526) (lf 3375473) (lf 8707908139066776682552) (lf 7896026202252887867526)) (node (lf 11511308769138242289688) (lf 1117024662070427760) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 68725987057749) (lf 1135001672419541036) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303956283625) (lf 1004410481391730744) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 872488965) (lf 1958079) (lf 8707745983091911983112) (lf 872488965)) (node (lf 778267) (lf 1116999920173121560) (lf 778267) (lf 778267)) (node (lf 125357547602052) (lf 9150359763266782461976) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047274535) (lf 8265123235300205346880) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624369291) (lf 3473693) (lf 8117513229723985657876) (lf 13624369291)) (node (lf 57728185999399) (lf 1008900885470511148) (lf 57728185999399) (lf 57728185999399)) (node (lf 1843345) (lf 131951865233436) (lf 1843345) (lf 1843345)) (node (lf 15906676909) (lf 122605479125012) (lf 15906676909) (lf 15906676909))) (node (node (lf 3422773267) (lf 3359055) (lf 120959835799626) (lf 3422773267)) (node (lf 63225878437907) (lf 15033172003) (lf 63225878437907) (lf 63225878437907)) (node (lf 53332287348821) (lf 981897974504865832) (lf 53332287348821) (lf 53332287348821)) (node (lf 112434676557187077582389332) (lf 1062930883168428052) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 119307280507029) (lf 3375485) (lf 7969939304621831503942) (lf 119307280507029)) (node (lf 11585104751532957843482) (lf 79170474672144) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16980353181) (lf 11677630510) (lf 16980353181) (lf 16980353181)) (node (lf 2056315) (lf 1044942872669577284) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2617319431) (lf 17249050849) (lf 108861046964236) (lf 2617319431)) (node (lf 1564815) (lf 89620667334684) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 10201235480) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 15033172052) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 86321394720901) (lf 3244331) (lf 111061815083046) (lf 86321394720901)) (node (lf 102816082649227) (lf 878304194132918326) (lf 102816082649227) (lf 102816082649227)) (node (lf 1089990970954113218) (lf 8855446047466539712540) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16040943791) (lf 1004418174752014344) (lf 16040943791) (lf 16040943791))) (node (node (lf 15944596496389) (lf 3293529) (lf 129757942218856) (lf 15944596496389)) (node (lf 2007189) (lf 981897981551394894) (lf 2007189) (lf 2007189)) (node (lf 136904298930329) (lf 1117024657037197352) (lf 136904298930329) (lf 136904298930329)) (node (lf 7986798647) (lf 13154115652) (lf 7986798647) (lf 7986798647))) (node (node (lf 7969822190145161576596) (lf 734170311808974864) (lf 8707908156658962727000) (lf 7969822190145161576596)) (node (lf 1532061) (lf 7896071233846752313360) (lf 1532061) (lf 1532061)) (node (lf 12987084341976450662432) (lf 117659958689846) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 16846119099) (lf 1004423677276291154) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 22541129293831) (lf 3318163) (lf 8560280119092047478796) (lf 22541129293831)) (node (lf 12953329821) (lf 107214597963816) (lf 12953329821) (lf 12953329821)) (node (lf 1810635) (lf 9298167903037351002136) (lf 1810635) (lf 1810635)) (node (lf 8255283307) (lf 136355548954736) (lf 8255283307) (lf 8255283307))) (node (node (lf 9731956875) (lf 3326265) (lf 134151828045866) (lf 9731956875)) (node (lf 15906218125) (lf 1135007172595253302) (lf 15906218125) (lf 15906218125)) (node (lf 64327672078421) (lf 1116987273641295912) (lf 64327672078421) (lf 64327672078421)) (node (lf 1974511) (lf 909804096918732812) (lf 1974511) (lf 1974511))) (node (node (lf 1677910035) (lf 3162467) (lf 9002893911361545863218) (lf 1677910035)) (node (lf 9076653869361651925142) (lf 138549404860500) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855819) (lf 8855301941074556616748) (lf 138003407855819) (lf 138003407855819)) (node (lf 66528440295481) (lf 14967079004) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12550627467) (lf 927848735286345744) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 1134986279256752144) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 12482936890) (lf 1990885) (lf 1990885)) (node (lf 16980599005) (lf 8559919828922833928200) (lf 16980599005) (lf 16980599005))))) (node (node (node (node (lf 1597573) (lf 2105591) (lf 134149546344456) (lf 1597573)) (node (lf 14832378013) (lf 864780748853870616) (lf 14832378013) (lf 14832378013)) (node (lf 680003) (lf 1008889885857480728) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 7896134310629814681664) (lf 7852564549) (lf 7852564549))) (node (node (lf 1812045835) (lf 3195157) (lf 7231952420594004721684) (lf 1812045835)) (node (lf 88858040197222780681601030) (lf 864785697394393132) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893198023) (lf 8264961085922410414108) (lf 13893198023) (lf 13893198023)) (node (lf 13429788193594314408036) (lf 1135043453861691476) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 88520417976457) (lf 3162439) (lf 111063828348996) (lf 88520417976457)) (node (lf 12953428113) (lf 1080969474624847936) (lf 12953428113) (lf 12953428113)) (node (lf 119311441748119) (lf 1008911876090232872) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880275) (lf 891794096455729172) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759285257) (lf 3482023) (lf 8117513256112264724548) (lf 31337759285257)) (node (lf 106115288719513) (lf 83572547584016) (lf 106115288719513) (lf 106115288719513)) (node (lf 12839492374438441861204) (lf 8855446056262632734764) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 136905641238713) (lf 1004418177973239864) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4630618117) (lf 8658067577) (lf 9002956938666584981512) (lf 4630618117)) (node (lf 1319067) (lf 878296495806578716) (lf 1319067) (lf 1319067)) (node (lf 12027664488512300269574) (lf 100065759117336) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577798375) (lf 9150593972437638709312) (lf 16577798375) (lf 16577798375))) (node (node (lf 15944059559947) (lf 3408159) (lf 8560262109091584475156) (lf 15944059559947)) (node (lf 1333122668064743462) (lf 1116987276527599660) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1728595) (lf 7896134290838605381660) (lf 1728595) (lf 1728595)) (node (lf 7584211051) (lf 860268901815189512) (lf 7584211051) (lf 7584211051))) (node (node (lf 12013707411) (lf 3162451) (lf 118761349382226) (lf 12013707411)) (node (lf 12282388627) (lf 16107044899) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348761) (lf 119852807913512) (lf 53332287348761) (lf 53332287348761)) (node (lf 13724936103172250566740) (lf 11140849702) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 88520954912905) (lf 3473789) (lf 9002956974950468698186) (lf 88520954912905)) (node (lf 12550758555) (lf 1134986279256391696) (lf 12550758555) (lf 12550758555)) (node (lf 778331) (lf 138550143057966) (lf 778331) (lf 778331)) (node (lf 8255332443) (lf 990900776048754758) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 9597689991) (lf 17249018049) (lf 120955675049996) (lf 9597689991)) (node (lf 2214830105) (lf 981874339434151964) (lf 2214830105) (lf 2214830105)) (node (lf 12175256455500754599946) (lf 136349643374616) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13282160193960349040680) (lf 119861129461846) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10537246853) (lf 3359023) (lf 129753513033766) (lf 10537246853)) (node (lf 8633859947400709554314) (lf 927841589735833654) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929206034056095482002) (lf 9298275991627431346204) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8855513644349823500462) (lf 860268902083624972) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981044251920580612) (lf 3539291) (lf 7969822193439333613606) (lf 10182981044251920580612)) (node (lf 65424633258023) (lf 1117005968225271886) (lf 65424633258023) (lf 65424633258023)) (node (lf 136354006220952) (lf 7084369473998944649260) (lf 136354006220952) (lf 136354006220952)) (node (lf 16712130775) (lf 14966898758) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 89619861667856) (lf 9003056064037875679324) (lf 1269787)) (node (lf 1581213) (lf 113259361976336) (lf 1581213) (lf 1581213)) (node (lf 15101304993) (lf 138550679928886) (lf 15101304993) (lf 15101304993)) (node (lf 70926889558125) (lf 1062972122102333528) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 22541666230281) (lf 3211529) (lf 97866467393556) (lf 22541666230281)) (node (lf 15100813465) (lf 327715) (lf 15100813465) (lf 15100813465)) (node (lf 15906463885) (lf 864776894657396764) (lf 15906463885) (lf 15906463885)) (node (lf 8255266891) (lf 1117005965339295822) (lf 8255266891) (lf 8255266891))) (node (node (lf 13892706443) (lf 3506491) (lf 111062620389426) (lf 13892706443)) (node (lf 61026049777679) (lf 102265520816186) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327403610133) (lf 927837185984806952) (lf 64327403610133) (lf 64327403610133)) (node (lf 1974509) (lf 1004421473555382284) (lf 1974509) (lf 1974509))) (node (node (lf 3691175955) (lf 3309923) (lf 7969876246530466807864) (lf 3691175955)) (node (lf 35737953558569) (lf 1080981571400237142) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675210) (lf 11543412780) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528305946681) (lf 15839256684) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1286173) (lf 963877532305375248) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 9298140877041540218896) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 136351925076026) (lf 1990887) (lf 1990887)) (node (lf 17249050861) (lf 7969660047360073564168) (lf 17249050861) (lf 17249050861)))))) (node (node (node (node (node (lf 155653) (lf 9445872513900345131228) (lf 93467615510536) (lf 155653)) (node (lf 10478164982626875818004) (lf 1080971122617221136) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1441222253865320504) (lf 702645110390882328) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1925283) (lf 8265123232001670463546) (lf 1925283) (lf 1925283))) (node (node (lf 9740061028098951421958) (lf 3195149) (lf 118757188632596) (lf 9740061028098951421958)) (node (lf 1335331) (lf 117660831105064) (lf 1335331) (lf 1335331)) (node (lf 1810573) (lf 1116978477548240924) (lf 1810573) (lf 1810573)) (node (lf 16040943819) (lf 1008923970718318676) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187857) (lf 3440961) (lf 129754318340146) (lf 1187857)) (node (lf 16040452267) (lf 1135014320964337722) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632900) (lf 1008906378532012072) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1990771) (lf 1099000914021089292) (lf 1990771) (lf 1990771))) (node (node (lf 12282175639) (lf 3178861) (lf 7969939296925250109496) (lf 12282175639)) (node (lf 66524279136281) (lf 1080983770423492698) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 136350985551916) (lf 1810525) (lf 1810525)) (node (lf 113643749955258445145505848) (lf 16376389748) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 1204363) (lf 2056431) (lf 7969822176946659196936) (lf 1204363)) (node (lf 8117288054694580748428) (lf 89620398899224) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613893) (lf 7084324427007554584600) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 981890277923520576) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 3408153) (lf 7748515297854340235284) (lf 9597722763)) (node (lf 127005875298439) (lf 927836092177694764) (lf 127005875298439) (lf 127005875298439)) (node (lf 1843407) (lf 8265006121918684200988) (lf 1843407) (lf 1843407)) (node (lf 13429788193594314358828) (lf 9298167939321234718810) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1187977) (lf 3342663) (lf 129755526299716) (lf 1187977)) (node (lf 131954281660588) (lf 1135012667535679552) (lf 131954281660588) (lf 131954281660588)) (node (lf 135804116066455) (lf 688168) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056519836713138) (lf 1004418175557320724) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84626873552489231146975240) (lf 3309941) (lf 8560262135479863541828) (lf 84626873552489231146975240)) (node (lf 16711622809) (lf 702640712344371216) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218715) (lf 102266258800686) (lf 139103322218715) (lf 139103322218715)) (node (lf 136904835801273) (lf 891820484734795844) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 10000375941) (lf 8658034785) (lf 9003001974662858768392) (lf 10000375941)) (node (lf 1269911) (lf 878304192388087836) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 102264782405656) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781959) (lf 119860592590926) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887580933094851559428) (lf 3211559) (lf 9003056024455457079316) (lf 9887580933094851559428)) (node (lf 32438747488267) (lf 927848737299611694) (lf 32438747488267) (lf 32438747488267)) (node (lf 102158438020456222141603906) (lf 1080949679992766492) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7449731119) (lf 14966390792) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161240211) (lf 3424597) (lf 120960775323736) (lf 14161240211)) (node (lf 16443187379) (lf 16643981379) (lf 16443187379) (lf 16443187379)) (node (lf 66526963769369) (lf 1008923970718318632) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712114405) (lf 11945893938) (lf 16712114405) (lf 16712114405))) (node (node (lf 119309428007061) (lf 3408255) (lf 8707836095766389784658) (lf 119309428007061)) (node (lf 138001260044443) (lf 8264916043329066860560) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 102266795671606) (lf 1827031) (lf 1827031)) (node (lf 16980599019) (lf 1004421477716131914) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 8560036924712169029644) (lf 13355835527)) (node (lf 4362346521) (lf 1080971123422527516) (lf 4362346521) (lf 4362346521)) (node (lf 15772278987) (lf 1008889885857841176) (lf 15772278987) (lf 15772278987)) (node (lf 1117024664621465828) (lf 123159932829786) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1140973575) (lf 3522863) (lf 108863060230186) (lf 1140973575)) (node (lf 1417387) (lf 981884785264377910) (lf 1417387) (lf 1417387)) (node (lf 51132995625029) (lf 11543085096) (lf 51132995625029) (lf 51132995625029)) (node (lf 1657386792662171752) (lf 765688908842614796) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10537312403) (lf 3375457) (lf 9002956955159259398182) (lf 10537312403)) (node (lf 101717107859607) (lf 119857706909780) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626206978123) (lf 837764094328520748) (lf 67626206978123) (lf 67626206978123)) (node (lf 16577781943) (lf 14093639762) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107389979) (lf 837759150552727568) (lf 6107389979) (lf 6107389979)) (node (lf 1417373) (lf 136349106503696) (lf 1417373) (lf 1417373)) (node (lf 876645) (lf 8265105215404137693238) (lf 876645) (lf 876645)) (node (lf 14020102025499227553884) (lf 1098999263142838335) (lf 14020102025499227553884) (lf 14020102025499227553884))))) (node (node (node (node (lf 286739) (lf 1007735) (lf 108860778528776) (lf 286739)) (node (lf 86322065875085) (lf 1135014318145765392) (lf 86322065875085) (lf 86322065875085)) (node (lf 17248559289) (lf 774702701744554008) (lf 17248559289) (lf 17248559289)) (node (lf 8929278100447367282850) (lf 12885590080) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 684626317392527492) (lf 3326221) (lf 134150351650836) (lf 684626317392527492)) (node (lf 1368227) (lf 131954482479144) (lf 1368227) (lf 1368227)) (node (lf 15906414733) (lf 8264916049926136627228) (lf 15906414733) (lf 15906414733)) (node (lf 15772246187) (lf 1117012562409111636) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035172900632860393480) (lf 3547567) (lf 111063023042616) (lf 10035172900632860393480)) (node (lf 8781505959233624260750) (lf 13087801408) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106587207) (lf 864793387331960872) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986896947) (lf 1004393986301149204) (lf 7986896947) (lf 7986896947))) (node (node (lf 12282159239) (lf 3342701) (lf 8560262128882793775160) (lf 12282159239)) (node (lf 66524279021593) (lf 1117015865977405536) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718605909) (lf 963864884029325356) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905775456473) (lf 1099000915765919782) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1597587) (lf 2023647) (lf 7969876220142187741192) (lf 1597587)) (node (lf 778273) (lf 1008895936929988632) (lf 778273) (lf 778273)) (node (lf 11953940565910645915652) (lf 7895981166252251250712) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449944167) (lf 1135012667535818816) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476787339) (lf 3522841) (lf 8707745989688981749780) (lf 11476787339)) (node (lf 1035927981061849222) (lf 963864889196724268) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15101190289) (lf 117658213859356) (lf 15101190289) (lf 15101190289)) (node (lf 139104396091621) (lf 9298240000213807661152) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3422724115) (lf 3260747) (lf 129755660517446) (lf 3422724115)) (node (lf 131954281644176) (lf 1597524) (lf 131954281644176) (lf 131954281644176)) (node (lf 9076798002144061472918) (lf 16107044904) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727597867109) (lf 1004423673115541524) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 84628054252200188107194376) (lf 3539321) (lf 9003002007648207601732) (lf 84628054252200188107194376)) (node (lf 32439015923739) (lf 819734300642836496) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053766813) (lf 8855301942174068244526) (lf 139103053766813) (lf 139103053766813)) (node (lf 9187586568371679461560) (lf 972885278027612228) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1105927) (lf 8657838145) (lf 97865930522636) (lf 1105927)) (node (lf 1237135) (lf 927831143905607708) (lf 1237135) (lf 1237135)) (node (lf 1035941177349128326) (lf 9150449835259330035736) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908841) (lf 138552290541646) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743115) (lf 3522857) (lf 101166210285606) (lf 95117487743115)) (node (lf 102816082665643) (lf 1008913530592428078) (lf 102816082665643) (lf 102816082665643)) (node (lf 102158438020456222074355730) (lf 8265123215508996046876) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194319) (lf 882780298319224840) (lf 16175194319) (lf 16175194319))) (node (node (lf 15944596496403) (lf 3490135) (lf 127558113624156) (lf 15944596496403)) (node (lf 1515669) (lf 113260637093966) (lf 1515669) (lf 1515669)) (node (lf 136904298930391) (lf 1080987063388209192) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147479) (lf 12348809272) (lf 8121147479) (lf 8121147479))) (node (node (lf 119309428007049) (lf 10939433027) (lf 9003056058540317540434) (lf 119309428007049)) (node (lf 12953542813) (lf 102264245534736) (lf 12953542813) (lf 12953542813)) (node (lf 12986944728738600517664) (lf 9150449851752004452406) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 16846315707) (lf 1099000918181838922) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 7305658333200028598407) (lf 3260675) (lf 7969939272735994298380) (lf 7305658333200028598407)) (node (lf 6510092321) (lf 94562496643112) (lf 6510092321) (lf 6510092321)) (node (lf 129207314800843) (lf 9298122867041077215256) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355549880548) (lf 131956428636256) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 3154239495) (lf 3326259) (lf 120957688315946) (lf 3154239495)) (node (lf 15906218155) (lf 1080963977066709046) (lf 15906218155) (lf 15906218155)) (node (lf 46734814781461) (lf 981879282806915112) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192107241) (lf 1004403881369075724) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537312389) (lf 3490145) (lf 7453313361573549899818) (lf 10537312389)) (node (lf 135801968320663) (lf 123158389325908) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003542139091) (lf 864785692092792876) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528440393833) (lf 14967046232) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698127515) (lf 10939924496) (lf 14698127515) (lf 14698127515)) (node (lf 1135012671697289372) (lf 981863889644453904) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 106994141370981130044981282) (lf 8043645209526441345082) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067245789) (lf 6124949611188743929864) (lf 139105067245789) (lf 139105067245789))))) (node (node (node (node (lf 1138821) (lf 909407) (lf 120955406614536) (lf 1138821)) (node (lf 88521223348365) (lf 878296495538143256) (lf 88521223348365) (lf 88521223348365)) (node (lf 565315) (lf 927825091356852248) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 131954281152576) (lf 7047258181) (lf 7047258181))) (node (node (lf 83572548509828) (lf 3490065) (lf 7969759133148945661972) (lf 83572548509828)) (node (lf 30239724216359) (lf 819749701120606252) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028197556295) (lf 7084369465202851627036) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930661) (lf 1135030259721961556) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1224996691971768328) (lf 3260741) (lf 127555697705016) (lf 1224996691971768328)) (node (lf 12953444497) (lf 963875884313002048) (lf 12953444497) (lf 12953444497)) (node (lf 103367511432038939215052822) (lf 927847081589604392) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846332147) (lf 1004403881905946644) (lf 16846332147) (lf 16846332147))) (node (node (lf 1253401) (lf 3408241) (lf 9003074058645175894072) (lf 1253401)) (node (lf 12953526455) (lf 1135039058432458864) (lf 12953526455) (lf 12953526455)) (node (lf 53332555767837) (lf 8265105209906579554348) (lf 53332555767837) (lf 53332555767837)) (node (lf 141303956283609) (lf 1004411580903374904) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 1409359877) (lf 1827007) (lf 9002893888271801679880) (lf 1409359877)) (node (lf 188431) (lf 1134996726496591896) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 7084333434206809341976) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 8855419045659984740416) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624500363) (lf 3490077) (lf 8560235087493820203028) (lf 13624500363)) (node (lf 57727112241161) (lf 1008913530458210348) (lf 57727112241161) (lf 57727112241161)) (node (lf 1974417) (lf 136349911810076) (lf 1974417) (lf 1974417)) (node (lf 16980484269) (lf 1564767) (lf 16980484269) (lf 16980484269))) (node (node (lf 5570453523) (lf 3408207) (lf 127556905664586) (lf 5570453523)) (node (lf 11289920813158002606098) (lf 15033720928) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526426882133) (lf 1008919572671741992) (lf 66526426882133) (lf 66526426882133)) (node (lf 13724936103172250681428) (lf 1062972117538930708) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 101715094462601) (lf 3391869) (lf 9002956972751445442630) (lf 101715094462601)) (node (lf 12550824107) (lf 981863889644093456) (lf 12550824107) (lf 12550824107)) (node (lf 1135030266232520860) (lf 123156980039726) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8389615731) (lf 1062957271447494724) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 4764803079) (lf 17249050817) (lf 111060070252556) (lf 4764803079)) (node (lf 1826959) (lf 85767544659996) (lf 1826959) (lf 1826959)) (node (lf 58829979639883) (lf 117657945423896) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129454227497) (lf 16107044948) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 95117487743109) (lf 3260715) (lf 118758396592166) (lf 95117487743109)) (node (lf 129204361715851) (lf 864791194952532022) (lf 129204361715851) (lf 129204361715851)) (node (lf 981902380672499858) (lf 9150593952646429409308) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16040911055) (lf 1004421473286946824) (lf 16040911055) (lf 16040911055))) (node (node (lf 46731190542357) (lf 3359067) (lf 134155988795496) (lf 46731190542357)) (node (lf 134152768077972) (lf 1008919577168183374) (lf 134152768077972) (lf 134152768077972)) (node (lf 136354476007638) (lf 1135043453861691432) (lf 136354476007638) (lf 136354476007638)) (node (lf 7986667575) (lf 14966882372) (lf 7986667575) (lf 7986667575))) (node (node (lf 7969822186296669536392) (lf 878285499884830736) (lf 9003056061838852423768) (lf 7969822186296669536392)) (node (lf 2072763) (lf 8043645186436697161744) (lf 2072763) (lf 2072763)) (node (lf 15101305049) (lf 123157516910646) (lf 15101305049) (lf 15101305049)) (node (lf 9298289549712696230074) (lf 1099000918718709842) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 13745036271621) (lf 3326211) (lf 8707908114877520871436) (lf 13745036271621)) (node (lf 15100813469) (lf 107214866432040) (lf 15100813469) (lf 15100813469)) (node (lf 1941707) (lf 9150666008041444212760) (lf 1941707) (lf 1941707)) (node (lf 7315742795) (lf 138554572243056) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956871) (lf 3359035) (lf 101167015591986) (lf 9731956871)) (node (lf 1433647) (lf 864793393975787578) (lf 1433647) (lf 1433647)) (node (lf 51133264076821) (lf 1135001672419213352) (lf 51133264076821) (lf 51133264076821)) (node (lf 16175177961) (lf 1004413776973873164) (lf 16175177961) (lf 16175177961))) (node (node (lf 1677910023) (lf 3195235) (lf 9002956961756329164850) (lf 1677910023)) (node (lf 9076653869361651826838) (lf 981902379597906006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 9150449846254446313516) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926621122665) (lf 15570821224) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698111115) (lf 89619862028304) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 8265105194513416765456) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 119859250413626) (lf 1876163) (lf 1876163)) (node (lf 141304224719085) (lf 81372987424776) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1138823) (lf 2105583) (lf 6789149491433807593480) (lf 1138823)) (node (lf 10537312397) (lf 878307490654584856) (lf 10537312397) (lf 10537312397)) (node (lf 1614019) (lf 1080947480969150488) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 8265069192104676802624) (lf 15906709733) (lf 15906709733))) (node (node (lf 2885787659) (lf 3277077) (lf 7748461254658811691028) (lf 2885787659)) (node (lf 88859811084653856798556166) (lf 11543085091) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893197967) (lf 837755298235498524) (lf 13893197967) (lf 13893197967)) (node (lf 110016824881924623630630956) (lf 8855446079352376918102) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9731940489) (lf 3211591) (lf 115461874925636) (lf 9731940489)) (node (lf 16174817453) (lf 1116998271643877440) (lf 16174817453) (lf 16174817453)) (node (lf 135804250415303) (lf 1080969471201902632) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880243) (lf 1004411578487455764) (lf 16577880243) (lf 16577880243))) (node (node (lf 48929945329673) (lf 3506545) (lf 8560235113882099269700) (lf 48929945329673)) (node (lf 136902151184567) (lf 7895891089861657165840) (lf 136902151184567) (lf 136902151184567)) (node (lf 12839366271999406669852) (lf 9150593961442522431532) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 136905641107641) (lf 972882535221231672) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 4630683653) (lf 8658067569) (lf 8560262102494514708488) (lf 4630683653)) (node (lf 1319063) (lf 878297595318222876) (lf 1319063) (lf 1319063)) (node (lf 12027736546106338197510) (lf 819738700702728216) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257863) (lf 9298167925027583557696) (lf 15638257863) (lf 15638257863))) (node (node (lf 15944059559941) (lf 3473695) (lf 8707836061681529323540) (lf 15944059559941)) (node (lf 1333122667058085896) (lf 1135001675037114412) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 50033618231379) (lf 8265069172313467502620) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211047) (lf 666607518017028104) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161191059) (lf 3227987) (lf 120960372670546) (lf 14161191059)) (node (lf 16308953267) (lf 16107462768) (lf 16308953267) (lf 16308953267)) (node (lf 66526426882073) (lf 123151745450024) (lf 66526426882073) (lf 66526426882073)) (node (lf 139104933028083) (lf 14966636582) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 101715631349909) (lf 3506557) (lf 9002983996548232970314) (lf 101715631349909)) (node (lf 16845856939) (lf 6715389541134645952528) (lf 16845856939) (lf 16845856939)) (node (lf 778327) (lf 8265069182209072152622) (lf 778327) (lf 778327)) (node (lf 8255332411) (lf 1099000917913403462) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 10134560903) (lf 17248952513) (lf 127552744914956) (lf 10134560903)) (node (lf 2214830097) (lf 981891931620196380) (lf 2214830097) (lf 2214830097)) (node (lf 12175328513094792527882) (lf 138548666662936) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13282196222757368004648) (lf 123159664394326) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 11611119757) (lf 3408175) (lf 134151559610406) (lf 11611119757)) (node (lf 8633913990596238000266) (lf 927848737836482614) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51133264076883) (lf 783720896249823272) (lf 51133264076883) (lf 51133264076883)) (node (lf 1974385) (lf 1004384090159480844) (lf 1974385) (lf 1974385))) (node (node (lf 10182981046450943836164) (lf 3178845) (lf 8560118003799113007142) (lf 10182981046450943836164)) (node (lf 93694038668630720082395158) (lf 1135020366734786638) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1117015867454570648) (lf 100067101294636) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130743) (lf 13557555274) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959660571) (lf 107212047712272) (lf 9003074085033454960744) (lf 3959660571)) (node (lf 2072769) (lf 9664364560) (lf 2072769) (lf 2072769)) (node (lf 17248821465) (lf 8265069186607118663734) (lf 17248821465) (lf 17248821465)) (node (lf 68727329366109) (lf 1098997064119550015) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 79790579942186610048679940) (lf 3260681) (lf 101165002326036) (lf 79790579942186610048679940)) (node (lf 12953329809) (lf 1335336) (lf 12953329809) (lf 12953329809)) (node (lf 1810629) (lf 10469310492) (lf 1810629) (lf 1810629)) (node (lf 7181262891) (lf 8265105228598277226574) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745222791) (lf 3522875) (lf 115460666966066) (lf 11745222791)) (node (lf 11142328850567594852366) (lf 963877535123947578) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672045637) (lf 864791188308672552) (lf 64327672045637) (lf 64327672045637)) (node (lf 17248952553) (lf 990896930777956364) (lf 17248952553) (lf 17248952553))) (node (node (lf 3691175943) (lf 3342691) (lf 8117450199120411656248) (lf 3691175943)) (node (lf 35737953558553) (lf 1117010366271782998) (lf 35737953558553) (lf 35737953558553)) (node (lf 8191345281055680184474) (lf 117659287601196) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66527500640313) (lf 15838576735) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15944730714125) (lf 981874338628845584) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564855) (lf 8855446040869469945872) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 138550948364346) (lf 1892547) (lf 1892547)) (node (lf 17249050845) (lf 8117233999950018412552) (lf 17249050845) (lf 17249050845)))))) (node (node (node (node (node (lf 90119) (lf 1056891) (lf 97865662087176) (lf 90119)) (node (lf 10478164982626875817996) (lf 1116982327450206224) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11806492703664705568800) (lf 7895909108658213191704) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990851) (lf 8855446063959214129210) (lf 1990851) (lf 1990851))) (node (node (lf 9740061028098951421956) (lf 3244301) (lf 120956211920916) (lf 9740061028098951421956)) (node (lf 319523) (lf 119859854393384) (lf 319523) (lf 319523)) (node (lf 1941645) (lf 7084324429206577840156) (lf 1941645) (lf 1941645)) (node (lf 16040943787) (lf 1080981565829988436) (lf 16040943787) (lf 16040943787))) (node (node (lf 9346855575561) (lf 3473729) (lf 134152364916786) (lf 9346855575561)) (node (lf 11745419407) (lf 12885426211) (lf 11745419407) (lf 11745419407)) (node (lf 102762974726248130400632852) (lf 1080963973643681832) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679251) (lf 12819005460) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429659287) (lf 3244397) (lf 8117513249515194957880) (lf 14429659287)) (node (lf 35737953443865) (lf 1080987066810892384) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555817045) (lf 138550008840236) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905775554793) (lf 882796792805621798) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1335435) (lf 2056415) (lf 8560117987306438590472) (lf 1335435)) (node (lf 270363) (lf 107212584943640) (lf 270363) (lf 270363)) (node (lf 1459221260487139394) (lf 94568200896536) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16443547845) (lf 1008911876090396736) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403029131) (lf 3424537) (lf 7969876226739257507860) (lf 10403029131)) (node (lf 819750800901554310) (lf 927848737165393964) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1974479) (lf 9298023790048298139676) (lf 1974479) (lf 1974479)) (node (lf 139104396091627) (lf 9298239996915272777818) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1319057) (lf 3162443) (lf 134153572876356) (lf 1319057)) (node (lf 131953073684624) (lf 13825761358) (lf 131953073684624) (lf 131953073684624)) (node (lf 9076798002144061571270) (lf 14362001448) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 972858889748545556) (lf 2007157) (lf 2007157))) (node (node (lf 84628054144109948558278664) (lf 3252619) (lf 8707836088069808390212) (lf 84628054144109948558278664)) (node (lf 136902151184537) (lf 8264843985735028801552) (lf 136902151184537) (lf 136902151184537)) (node (lf 123709890977949) (lf 105564793733166) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445854497302812360920) (lf 909834883244310596) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 13221601413) (lf 8658034753) (lf 81373255860236) (lf 13221601413)) (node (lf 1269903) (lf 864780749122306076) (lf 1269903) (lf 1269903)) (node (lf 127008023044231) (lf 105563317338136) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781927) (lf 123159127523406) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887652990688889487364) (lf 3326247) (lf 9003074038853966594068) (lf 9887652990688889487364)) (node (lf 58827831894059) (lf 107214061338670) (lf 58827831894059) (lf 58827831894059)) (node (lf 102157552558725185994768402) (lf 1116978477548601372) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 110620845065368920025317422) (lf 747672311309844488) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161436819) (lf 3359063) (lf 127557845188696) (lf 14161436819)) (node (lf 1466517) (lf 16644595832) (lf 1466517) (lf 1466517)) (node (lf 12691900407449987498068) (lf 1008926169741606952) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1135043461982863588) (lf 12819251250) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 101715631349897) (lf 3506559) (lf 9002984000946279481426) (lf 101715631349897)) (node (lf 9224227823600260169882) (lf 9150359758868735950864) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 105565330604086) (lf 1827023) (lf 1827023)) (node (lf 16980599003) (lf 990902975072010314) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11208417415) (lf 3195139) (lf 7231952416195958210572) (lf 11208417415)) (node (lf 6509830169) (lf 1134996726765027356) (lf 6509830169) (lf 6509830169)) (node (lf 13893197963) (lf 1080947480969510936) (lf 13893197963) (lf 13893197963)) (node (lf 131957033582820) (lf 131956025983066) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 3154255887) (lf 3162419) (lf 111062083518506) (lf 3154255887)) (node (lf 11611234445) (lf 981891933365026870) (lf 11611234445) (lf 11611234445)) (node (lf 64327672045651) (lf 927836086473162792) (lf 64327672045651) (lf 64327672045651)) (node (lf 1657395039200723052) (lf 860285394758287372) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 86321931657349) (lf 3408225) (lf 8560262118987189125158) (lf 86321931657349)) (node (lf 135802102669479) (lf 119859854393428) (lf 135802102669479) (lf 135802102669479)) (node (lf 104575551798932480008470554) (lf 8264979109117012951084) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16577650871) (lf 14966997074) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361555) (lf 878304191582781456) (lf 10537361555) (lf 10537361555)) (node (lf 2072749) (lf 138548129792016) (lf 2072749) (lf 2072749)) (node (lf 942181) (lf 9298167919530025418806) (lf 942181) (lf 942181)) (node (lf 14020088513050675347548) (lf 1099000919389798492) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 548883) (lf 1007727) (lf 111059801817096) (lf 548883)) (node (lf 10537361557) (lf 734172511369134104) (lf 10537361557) (lf 10537361557)) (node (lf 1581217) (lf 819738698689347608) (lf 1581217) (lf 1581217)) (node (lf 1876069) (lf 117660629778496) (lf 1876069) (lf 1876069))) (node (node (lf 79174032212100) (lf 3375377) (lf 7231871355800711905300) (lf 79174032212100)) (node (lf 1400995) (lf 136350381572136) (lf 1400995) (lf 1400995)) (node (lf 15906611341) (lf 9297933718055750565916) (lf 15906611341) (lf 15906611341)) (node (lf 9224444023324234301610) (lf 1135026961187029076) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1224988445433233416) (lf 3178821) (lf 115461069619256) (lf 1224988445433233416)) (node (lf 12953444525) (lf 105558753935395) (lf 12953444525) (lf 12953444525)) (node (lf 103367511432038939215151174) (lf 12482723880) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8255332403) (lf 801722103908155412) (lf 8255332403) (lf 8255332403))) (node (node (lf 14429642887) (lf 3211631) (lf 8707854095871248138296) (lf 14429642887)) (node (lf 11511056563710617518104) (lf 1135030262339436640) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 51133398294557) (lf 1008900880974118956) (lf 51133398294557) (lf 51133398294557)) (node (lf 136905775456441) (lf 1004418177570586674) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 7158066364012550996100) (lf 2023615) (lf 8117450172732132589576) (lf 7158066364012550996100)) (node (lf 221207) (lf 1008913529116033048) (lf 221207) (lf 221207)) (node (lf 11953940565910645915652) (lf 8264916047727113371672) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986815079) (lf 8855401031261475225664) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624270987) (lf 3391773) (lf 9002893894868871446548) (lf 13624270987)) (node (lf 8486322024707295297670) (lf 963877534184423468) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16174932113) (lf 119857237147676) (lf 16174932113) (lf 16174932113)) (node (lf 16175177901) (lf 9298276029010826690656) (lf 16175177901) (lf 16175177901))) (node (node (lf 5570207763) (lf 3293515) (lf 134153707094086) (lf 5570207763)) (node (lf 1466419) (lf 14362894422) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 16643981352) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727597867093) (lf 1044916484390510612) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84122774184073) (lf 3187075) (lf 9003056050843736145988) (lf 84122774184073)) (node (lf 67623924949035) (lf 864770297587630096) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980386013) (lf 9298023799943902789678) (lf 16980386013) (lf 16980386013)) (node (lf 9445854497302006923448) (lf 1004421477313478724) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1006706695) (lf 17249050873) (lf 101164465455116) (lf 1006706695)) (node (lf 1564823) (lf 927848736091652124) (lf 1564823) (lf 1564823)) (node (lf 1035945575395639430) (lf 9298023787849274884120) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642343) (lf 14362001492) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731940491) (lf 3162411) (lf 107763280150566) (lf 9731940491)) (node (lf 96218878664843) (lf 1080971124630487086) (lf 96218878664843) (lf 96218878664843)) (node (lf 133605361377491) (lf 8855419025868775440412) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194287) (lf 882780300131205128) (lf 16175194287) (lf 16175194287))) (node (node (lf 46730922074131) (lf 3178841) (lf 129757136912476) (lf 46730922074131)) (node (lf 2007225) (lf 113262784577614) (lf 2007225) (lf 2007225)) (node (lf 123709622509721) (lf 1117015860944044072) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121147447) (lf 14966784056) (lf 8121147447) (lf 8121147447))) (node (node (lf 6789122479188201341064) (lf 117660831105059) (lf 9003074072938827055186) (lf 6789122479188201341064)) (node (lf 16980123835) (lf 105562780467216) (lf 16980123835) (lf 16980123835)) (node (lf 106390194929471084095537184) (lf 9298023804341949300790) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16846250203) (lf 1004421478253002834) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1122313) (lf 3285391) (lf 9002956940865608237068) (lf 1122313)) (node (lf 10805813401) (lf 107213926793256) (lf 10805813401) (lf 10805813401)) (node (lf 8634058124478159274122) (lf 8855446045267516456984) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925227) (lf 136354475212896) (lf 1925227) (lf 1925227))) (node (node (lf 5301723143) (lf 3424567) (lf 127554758180906) (lf 5301723143)) (node (lf 1417357) (lf 1080971125167358006) (lf 1417357) (lf 1417357)) (node (lf 64327135158293) (lf 1008900880973791272) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175194345) (lf 882782499154460684) (lf 16175194345) (lf 16175194345))) (node (node (lf 702645114753925252) (lf 3514795) (lf 9002983978956046925866) (lf 702645114753925252)) (node (lf 7010591510958326464662) (lf 131954482479188) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439131) (lf 7896071249239915102252) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528440393785) (lf 14765514844) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12550627475) (lf 9664225296) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 1008885487811330064) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 9298023806540972556346) (lf 1892581) (lf 1892581)) (node (lf 16980599029) (lf 6789032397843495747592) (lf 16980599029) (lf 16980599029))))) (node (node (node (node (lf 1204357) (lf 115457138689183988937637950) (lf 127552476479496) (lf 1204357)) (node (lf 10805813397) (lf 819744752580083736) (lf 10805813397) (lf 10805813397)) (node (lf 581699) (lf 83568521183256) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 136352327729216) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 3522833) (lf 7231925398996240449556) (lf 1138699)) (node (lf 30239321546759) (lf 837764099630121004) (lf 30239321546759) (lf 30239321546759)) (node (lf 12322920488879339945998) (lf 100066027552796) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727060930605) (lf 1117024657037197396) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731956877) (lf 3293509) (lf 129754720993336) (lf 9731956877)) (node (lf 16174817455) (lf 981890282822516800) (lf 16174817455) (lf 16174817455)) (node (lf 119311441748167) (lf 105558753935400) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662547) (lf 882786897200971796) (lf 16443662547) (lf 16443662547))) (node (node (lf 13745439023113) (lf 3441009) (lf 7969885260326791331908) (lf 13745439023113)) (node (lf 12416639129) (lf 5756068777307456864272) (lf 12416639129) (lf 12416639129)) (node (lf 68725987057693) (lf 8265123224305089069100) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956283577) (lf 909828286174543928) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 4630585349) (lf 9445859000902036996286) (lf 7969939270536971042824) (lf 4630585349)) (node (lf 516119) (lf 107212853018652) (lf 516119) (lf 516119)) (node (lf 56630687883271) (lf 95667712540696) (lf 56630687883271) (lf 56630687883271)) (node (lf 6912794663) (lf 9298140903429819285568) (lf 6912794663) (lf 6912794663))) (node (node (lf 7453250302387237781643) (lf 3522845) (lf 9002956945263654748180) (lf 7453250302387237781643)) (node (lf 57728185999369) (lf 1080958479508570156) (lf 57728185999369) (lf 57728185999369)) (node (lf 16175079569) (lf 138548935098396) (lf 16175079569) (lf 16175079569)) (node (lf 9298240007368016167084) (lf 860264503768612872) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10134659219) (lf 3457359) (lf 129755928952906) (lf 10134659219)) (node (lf 11289920815357025861650) (lf 15033172035) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 48934106603545) (lf 1117005965339246632) (lf 48934106603545) (lf 48934106603545)) (node (lf 13724918087124272316500) (lf 1099000914557960212) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 119307280507017) (lf 3416479) (lf 9002983994349209714758) (lf 119307280507017)) (node (lf 12550824091) (lf 1008885487810969616) (lf 12550824091) (lf 12550824091)) (node (lf 1826911) (lf 131953073193006) (lf 1826911) (lf 1826911)) (node (lf 8389615707) (lf 1099000917779185732) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4764917767) (lf 17249018097) (lf 115458116829196) (lf 4764917767)) (node (lf 8191210140627507527822) (lf 107212853379100) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033081278475) (lf 123155503644696) (lf 50033081278475) (lf 50033081278475)) (node (lf 66528037642281) (lf 16643981396) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10537279629) (lf 3309867) (lf 120957419880486) (lf 10537279629)) (node (lf 6862972516324592599178) (lf 12215148598) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1089988771729391762) (lf 9298167905236374257692) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16040911023) (lf 990866691188293640) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980732527781374738436) (lf 3391835) (lf 134156257230956) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 1008919579315667022) (lf 1499191) (lf 1499191)) (node (lf 123159866687640) (lf 7084333445201925619756) (lf 123159866687640) (lf 123159866687640)) (node (lf 16712130803) (lf 13289119814) (lf 16712130803) (lf 16712130803))) (node (node (lf 7969822190145161576584) (lf 734172510832263184) (lf 9003074076237361938520) (lf 7969822190145161576584)) (node (lf 12550774941) (lf 8265006115321614434320) (lf 12550774941) (lf 12550774941)) (node (lf 123709890961569) (lf 131953610063926) (lf 123709890961569) (lf 123709890961569)) (node (lf 2072701) (lf 990910671653404760) (lf 2072701) (lf 2072701)))) (node (node (node (lf 22541129293829) (lf 3350935) (lf 91269397528596) (lf 22541129293829)) (node (lf 10805780625) (lf 105557613084712) (lf 10805780625) (lf 10805780625)) (node (lf 1663117) (lf 9298275989428408090648) (lf 1663117) (lf 1663117)) (node (lf 7315742763) (lf 138555109113976) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745239183) (lf 3391803) (lf 107764085456946) (lf 11745239183)) (node (lf 25841409253391) (lf 13087752250) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327403610181) (lf 864786790262095912) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175177961) (lf 945860934504169484) (lf 16175177961) (lf 16175177961))) (node (node (lf 3691192343) (lf 3228003) (lf 8707836078174203740210) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 1008923975214694486) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855771) (lf 9298023798844391161900) (lf 138003407855771) (lf 138003407855771)) (node (lf 66528306077785) (lf 15570108511) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698373275) (lf 107212048072720) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 9150548910053085855760) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 123157785346106) (lf 1876131) (lf 1876131)) (node (lf 141304224719069) (lf 7231790284410349322248) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1204359) (lf 2105567) (lf 7969741112153366380552) (lf 1204359)) (node (lf 121506572181645) (lf 10939990040) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630403) (lf 1116976278524985368) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 8855365002464456196160) (lf 16443580645) (lf 16443580645))) (node (node (lf 5033271307) (lf 3293461) (lf 7969822183543728963604) (lf 5033271307)) (node (lf 88859811120682653817520134) (lf 11544059948) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040714439) (lf 105563585773596) (lf 16040714439) (lf 16040714439)) (node (lf 13429734148749317144620) (lf 9298167937122211463254) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731940489) (lf 3227975) (lf 118760409858116) (lf 9731940489)) (node (lf 16174653585) (lf 1116999922857476160) (lf 16174653585) (lf 16174653585)) (node (lf 119311441649815) (lf 1116998268757737512) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315731) (lf 909808494965243924) (lf 16846315731) (lf 16846315731))) (node (node (lf 48932092846101) (lf 3539313) (lf 8707809066472044118084) (lf 48932092846101)) (node (lf 136901614297241) (lf 8264825971336519286800) (lf 136901614297241) (lf 136901614297241)) (node (lf 12839492372788973043740) (lf 9298167914032467279916) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141303956185305) (lf 1004421476508172344) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 9463472261) (lf 8658067553) (lf 8707836055084459556872) (lf 9463472261)) (node (lf 1319055) (lf 819744752848519196) (lf 1319055) (lf 1319055)) (node (lf 12027736550504384708614) (lf 7896026202248525037592) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 9298239982621621616704) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740152582149) (lf 3490079) (lf 8560280123490093989908) (lf 24740152582149)) (node (lf 1333122668064743432) (lf 878301994572759086) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 63228026200147) (lf 963856087936303132) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584211023) (lf 1004384089891045384) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013723795) (lf 3277139) (lf 127557442535506) (lf 12013723795)) (node (lf 16308986035) (lf 16107044931) (lf 16308986035) (lf 16308986035)) (node (lf 66526963769429) (lf 131948912214056) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712114419) (lf 12819185706) (lf 16712114419) (lf 16712114419))) (node (node (lf 119307817394325) (lf 3539325) (lf 9003002010946742485066) (lf 119307817394325)) (node (lf 16845856923) (lf 7084324422609508073488) (lf 16845856923) (lf 16845856923)) (node (lf 778319) (lf 9150512897748741242926) (lf 778319) (lf 778319)) (node (lf 8255266875) (lf 945866978798223434) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 11208302727) (lf 17248821441) (lf 129751768203276) (lf 11208302727)) (node (lf 4362346525) (lf 1008895937198424092) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519691862294538) (lf 8265069170114444247064) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136905372803303) (lf 131955757547606) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 6346382602072256233604) (lf 3440943) (lf 97867943788586) (lf 6346382602072256233604)) (node (lf 8633913991695749628042) (lf 100066497560630) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933972369477) (lf 819749693805658152) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129856946281) (lf 12818939916) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182981046451145187332) (lf 3244381) (lf 7748515307749944885286) (lf 10182981046451145187332)) (node (lf 93696104730989123407855638) (lf 1135020368882270286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354476007576) (lf 819749695819005996) (lf 136354476007576) (lf 136354476007576)) (node (lf 16577880279) (lf 13556768842) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107144219) (lf 774708755769425936) (lf 6107144219) (lf 6107144219)) (node (lf 12953428125) (lf 119856431841296) (lf 12953428125) (lf 12953428125)) (node (lf 15101272225) (lf 981884780365381686) (lf 15101272225) (lf 15101272225)) (node (lf 114852675792889672658419804) (lf 1099000919121363032) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 9739988966106397196292) (lf 3293449) (lf 107762072190996) (lf 9739988966106397196292)) (node (lf 15100813457) (lf 548904) (lf 15100813457) (lf 15100813457)) (node (lf 1941701) (lf 85767544438812) (lf 1941701) (lf 1941701)) (node (lf 16040960235) (lf 8265123242996786741326) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892706439) (lf 3350935) (lf 118759201898546) (lf 13892706439)) (node (lf 11142328850567594819598) (lf 1008913531397734458) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995510293) (lf 12214255656) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248952553) (lf 990868890211549196) (lf 17248952553) (lf 17248952553))) (node (node (lf 5838921751) (lf 3178857) (lf 8707746009480191049784) (lf 5838921751)) (node (lf 66524816023607) (lf 1117010368419266646) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675162) (lf 119858310889516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643749955258445950943320) (lf 15839518828) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 51129237020685) (lf 981891930814890000) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564847) (lf 9150593946049359642640) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 963872580610719802) (lf 1892515) (lf 1892515)) (node (lf 16980549869) (lf 8707529810309797806088) (lf 16980549869) (lf 16980549869)))))))
set_option maxRecDepth 524288 in
private def p38667 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13ac853515fa162140c8cc5091a122457c609837d19fd457e1c392d0a123311c6e383811a25135e21184d6a11f423c848850322bd423e27784eb211d4c762ca92f2a637097c98cc1dd04094c5e277919aa62b140c277919ca55307d40798256845321142de930d097a25544ab89c3136e25944a492a90452144a989c61d0cd14c46422853f0b2a29e4987c26112e2081445bc90d116d4bce13692f2a61b07943e084bd0ad14c2e13b81cea4df03049378202a5ab4b5488e907f09d244822e9c5b90ba54c2629f85351a8910ce0218432a60f17142e08554a60b18fc33453038d961b243064e3587fa06141b74c3992d226a64d589a894f316e413085950b9d287650e8a7918220dfc6074a7987160e1467e4a1d871a0e0c1c48c3894232874508838b14f128761c68389143938be7148e2f097a38d2980c63f0cc94bfe02f92fd8082022a97dc30105b14be618486f106494bde85791a909c6468297ad0c1235a13b48e551659036208c4024c4d882a00f40ad90450859135e39184d6983f313460f51618b8a47c497087630a59424e849916509da458258fcf371faa13b47db44d7828e135a548cc5b00f62f92519ca91163e0e1c51952f38b7221342e792650811159e0ef84bd0acd4bc6210868d0c194bbe1738094a5db17f401182ac9b9b08ec12281ce9a1319dc04e85ed059225f446cc8ff11b13136626838706fa3422626cd1f07023732621c24304a2073a60fcc43183e0dec62652eb827a1362974c01b0046022a973d2dd25c14b9600f808aa5c717142e08558a5c3017c15652df8b86171426952dd8c8e190c41b433585160cd296dc4e309da40b296cc26f039d4b5e211813d09ad4b5696a908309ca421a96ac4ff09da44f2969c42309ad4b4661d837b188d4b3e31880550cba260e041887f9306258c43f52cd84ee075a911c41f0c7a113246dc28d0c7e0aa243bd22311b518d607382fe86b718d4386835b0bda0a7c43b897ca5971a3405a82dca593185432e52c78dae1b4c3064429882a10a2962c53d0a7639ba961c61508594b0690e8882a57f208c40c87aea57b20f43f15213830e14aa165c4190cfa484c16552bb807610ba95cc23b048a0742165c28901460b2a217c619085d245e4b18916a56f08ec12281d6a56b258c44f46ff8dfe1bc441b52b3871a1cda958c41503fe48d492c90459232228647f88a0a07340e482284eb205d4abe957850109d240ea957d03909de4112956c5f90bf61f52955c5f10be61f528f8c64923e14aa629f85cea54f1b041fb80e705f94a9637392a3936a26dc4ca52a18d821a5c373529f9082101a94ec5b91092174294dc61d22494a664738898a52f49c44278836a52b1e3c3d08836a527067427d815aa523028c16448e7935e239a947d1090562433a0ecd1250c2e449a0eac1d5047a0762946c14709b50d7e1fa835ea51700dc215807f251321ec48851df87e2477a943c037085531a6299853b18d14a162e291f9005e079c12b528387e2212493192692503240493fc9c311b549f62dc85d1040649ee4b388af936e22ba93cc27924ef061c0eb52618e9e498293ac8490b721afc24c86e924e7488c49952718f8a1f0c30642ab851a0aaa8f8c28d23e149be1188110a4db077c2b5526b8d821ba2934c6c1052a0bfa933c5b904da477c2e89265921225b64b7896ca4c70fd41bd91dea4c30fd414a86c105fe08d41b0525f808a04e4017525d830a09e41cd81d6a4b70fec3e886c9106d493e2f6924f0d454966281812d02b9495e31b8059087d21ee4d8887a8f63047c04747ad8f62206c3d6525590a22012929c7dd0d454946432890ea49f26144d78972a49b1f742808738a49719d434f52498cee0b8c34f524784de074a922c0df041a085412b524388561a8c91ec913130f269c4c3411b8432046c06f48cfa47a233a437c86f13461ce2920c76703220dca91fc125011d249e493923d935e243a91dc01d002a023a91cc029002a10ca91bc1bb035e095a91ac61b007a140c217523389de04bc0ae52318ece0644295522f88361c1c09784ca913b264444e522d924e26bc441522b8f0e1e4c41b40958152037a049c0950026024a352c78d0f3e20da350c6a50bca1a82914c6750d4504e609c813704ad488647389af1341230e91088c2a44f171c36c84a2918f06141cb81ce90ef21dc463492392c6248a906d20d119d489640b86e91382488e4e18992923726bc493486590ca246a910c9af12fd487e33b867521cd48764d788cea43724744945219830e095a479c87711e524fe437893ea42f18c421e49818cba21a64348980a42b1bd433348e990de23a248ec869123924f649589a71279484e22e920990e6235a902c037006600c49029208a4231a8c907c927241b26bc4c2520b907a1ba2462c9b1118924be380866690e721cc4975209a0a2481e20e8432a40b4144310905ca40726bc4615201a08e0d3482748d3934e234a8ffc11523fb25ac449c99b112547ee13880d3044947e60c5818f005d47de0c68189005d47d60c18181005d47ce0738112a3e301ac15651ef91ea270c4d9440987e21022185c28d06160b5a5f5cbf117de14e45f551ed84de06140eb51eb89fa13948c551e980c6019c12b51e789be13c485951e5882a13e421451e3a3c2478c0199046a3c73fd48f0c03500723faa8efc26d080d) (ReplayFast.packedGroup 6 0x4eae231857ca6934d242e853a9839a024a9d3d38b08114e960bc81aaa747210420453a183da16029cfc6bf092d4e76324844ea737077c2c887b70ad54e6647f89bca72f118c2c0538584c24e129c3d387092d119e23380b6a71f20f49c79340a6df1ee48f286c10586264c93f88f526de0bf29cac463115b07dc3e985809013055410246eb834e22b44ad46e58dd62024372539384be4e429c7c96712d626444cc938ea723212c204538f8fca203c373538d85860bf29c5c89512114e264268408a70f114c2485385a6824e0e93d8206a70325b4471530d909a4c329bfc0e9092d4df64498112a6f7212435f93710dd14de630f8668a6ef2664374537583ba081a9b9c409133f242c4cf48a5915e22929b8d3630ba522ae4558908a6df08c41d9536da552023a9b5c1df0f6e4da625e8568a6cf1afc37453658ba24d8e4b6899ca6c324cc447535f824a024a9aec6c505fd4d6e31f92e0a6b3044c44b86e8a6af224c4595355927e24529a9c98f10d94d463db8568a5474a8c3f2534f9296144a9a6c24d03ad4d2e2e793498fca4d1e4c88966a68b4d049a1d1fd02254cc606b8224a61b1024484896d0ba14bee48b88bea5ef236446052e782f206a2961c97912c94ac603d80c102294aa602d805d04ad4a8643888bea53f187433251ffa3fe4d02949c23912f54a4608886e7112f225c4cf528b803a022a943c61b266149f60748112a4df20fc936c5970b9d23f647e8970a4cf1f8c30b87e4a4c709749375245808a4912684c2891a11490e20a9242a2c30a348b042298e9a08a21adc28706b5498614692e6a4b3098493e5253882a4a2a926c38324c1485e8af92f68acf16ec2b351f3806a4a4a8f2c83d2541307e30b924c9467185c9294a1187e2499a4e4c5c32551271e2dd930c938b00dc96142cb81460b2a4e1ca111465270614692fa8c6b0fdc31a49b7943a307a4dac3f1253d10be20a842e9363105494349af807a4ac24d5c67d2521269e2dd926c9347105c90b499b909a498a08dc03f023525be01e925892c700fc3d842fd87ee0bf2164c2890591118620c846092b309a48f945d18b72174221cc417087110fe20b843e86c30fd41b0429f850e0a7a14ec28705390a6e143829a85ff0fdc17f445d883211721aec3f506b90cde1458336880f0fc4203440587e21012201c3f1080510ae20a842a921b00f48f24427882a109a264c41b099110ee20b843a887b105c21e4441882e1102262c41b0989133620d84cc898f106c263456b8b7615aa24bc5bf092d22e648688b89217243448548fd921a23f2472c90d11c9233648688cc915b24344564897921a225a11cc96f047122d64b788b4927325bc49c48ff92de256244ac96f112922ae4b788aa802323fc008488d91fe2232440c8ff110123b647f88ec90e3258c438495392c6254a445c963111526664cd8998926f266c49b48e193362382465c99b119525164d58944929726ac4a54991936e26d24abc9b712ad250e4db894291ef26dc47b4979938625e243ac9c310e925564e18954928f270c4a34933938624ca47ac9c311e9263e4c889a292c326444b04951932225424afc9a712bd24ae4d3892a910f269c44346c793621b1a4b9c9af12e5218e4d78862927726bc49d48179392205a4bec9c5102d25ee4e3881692f3270440b46c7931e1b1a2f6c9790bd925de4bb85ec92eb25d42f6497392e617b2460c97d0bd922fe4bd85ec847322fc11c48bd917a08e245cc8c1047121d645c8238802321d4008487190e20042436c86d002121ae435801090cf219c008486390c600421d8c3f307610ece1f983b28ad316ec2b4450f8b7a143a289c5bd0a2514462de85108a2b16f428a44998b7e126222dc41908b5117e20c845e88b3106422c44cb8836132a2e7c5b90b9d172e2dc85ca8b9b16e42e651e789f2479a995c28f26554b4613692d08867107421952e1851a4b82909c5c524254bc614792f0a5d7108c975529b8c424a6a9a0c26b2539477e42691dea51b1c8c9465235882a48d292bc41724ad4c963109206861b0ffc18644a38b8e128a16bc28f05ad0b6e14782da85b30a3c16c457b8b8615ea237c42108dd0dc61fe837086eb0ff41ba437787fa0dda269c42309a50f1e1fd83c6855b0a3415642a9851a0aa2157c28d055d0b7614782dc861702b418544db8846136a26ac42309a90a9e14682a6889f107c227452f8b8a14ba296c5c50a5914ae2e2852a86df0ff41b7437387fa0dca1a0c29106810b7e14782de88a3107c228444d883e1132224c41f0891112e20f844a89b3108c26c45278b8a149a294c5c50a5117862e085e08b07170c2c1457f8b8615fa2bec5c30af916062e18580a63f107c99252ed873e4c7a96fc42325bd4b2e14792ca8c17182c97652318b8a48c2920c3fd24814a6619a929902b94cfe0d4933d92d2229e4d588a6a67744242819118917722ec11c53398b264bca99bc03d08594cd6822842c913f258c44f815a919326ac4645161830e45840e8494d92de2532477c9ab11dd4cce0318256a6631cdc997c42d265b245c4d25093825a3132847d08f21254cae18180ad05b54ca695a89a4a64f191c31f87a8a64b01ac3248450a64703f407c802e885b105421653218bfa008c155531f87fa1d740c28372a5a316e442685cea2bf457c27084fb09ee42928afd15f09de)) (q (ReplayFast.packedGroup 6 0x10fc2858cfd1e9654bc36e86590ed654b4783951325a613b47b1552f87fe0fe4192832b05c2041406c95071dbd54b61fe83f90ed60ea40e283511ed21ddc7c04cfd922221a448c888107fa0fe415b952301064b241c58cfcaa571c5c9695529806e3b02a93c12d025e3d1ca6a8f62aa4b248c45f5523856e00dc48c8911110221a40418385259153d616c94f505ad54867ba86151ea1547e1ff83f905e2547637d8324aa3752a479c5519826a218aa8bc3fb07fa04ec1a055158082070c046551387fa0ffc15495110bf606541fd83fd189a04a409683411e8d54461fe83f9136e0ea47a5550f8a06424aa86c3fb07fa0ffc153801f068217ec154550b81520b7aa84c3ff07f2048c1778322aa0f0274063497592ea1972a82c67712e553dea7b8f38aa070ff41fc89b6aa0319f422e54ff825a536c99491f2a9b7184ca6d54fd927e2482a7dc91d10cd536e38494daa9f30ff41ff864900d60abaa7bc3fd07fe236aa7ac5f9003a0abaa79c123065153c6a098204a9df068c04154ed8c3e24baa75c125011953a63188438a9cf018422754e5814619f422f54e3813e0322a70c5d50aad537e37b866aa9bb088c1fd83f910025342a6dc77709f61cdaa6cc9170855321e1f383e9190d535e30f87990e8e17ec33454d587f60ff4a69c1470e460d02a68c2ef07d9533e0249324a99b0ba495954cb87fe0fe4a5648e591ca205aa64c3fb07fe5302959c3fb07fe4fba475c709025a532419a88eb11ce4ad44d092b302b553261c08383298f056c9948736a98b263406454c3813a0322a60c0a905ad52fe3188055087d52f628b92d6a9771c4409a84c8a973189c21954b78e121cdaa5ac125064552ce3808324a963188421954af87fe0fe409294ad8e020caaa55c71725d552a61fe83ff294f017c15354858a7a52129e3c3f30f7225e2390c269278d1c76390871c8fcb1ee43f254a584f6061c2f0881b0a59528e431889902b552860c381d0a93f014c01b8083293b4a24214549b83ee1f4c2bf5447907e511aa4cc8590f55524e42c9492a7174e2c203549783ba1ee41d854958eca0ddaa49c2750bc15246426948ca91f09aca08548d84d6174aa45c75502fe0d82a44c2c327e1521e2cb8206a90b05e43a68512a90747dc017833b06e5520635f86e6a4bf02a4147925ea8ff09840ef858b27074e0c2e7547d870a05dca3dc74f06c151e6a3c91930ef64772a3cc7770efa4652a3bcc57258a3972a34d46918b5322e6458d990b16323a645c5890b2e322aa3ad2cb051e160c05881f105ba180c01753678cae4d9aa39c1910a5d4f6e13393daa8e351c4730854518a951c629c853b18b551be0a2814104ad51b60218090a8d7150472b54698a7e314aa33c84504ce15149ed54658742073aa31c3fb03d6095aa30c1ed08d21602a2fc5930a824bcaa2ec8490d2e1edc2c487e4a65b4cb4399446781f6119aa2dc3b3285f23dc4815407a85e10aa9c4c26d271119b64bc94068cd719ac2f7866ca80720f4135859328055166074825d27e74fcc8fe8110a817502c088419984d616e4089888f112621d44b581990ba5515e01f80dea8ab014c14f54538d160b72a28c26127e5513e3db87e4a87350e410253478b264d1a49bc93712d551360c8852ca68f4af49a39340a897061c29654498b264e3aa23c5cf288b4d1c3f15349907e4d22a21d3470ba14a9e21184210af9237616192a711ba0ecaa20c46b03ea1602452c8a5040150fe41e825d0d2e50f60609290a6c34d84089543ba776081aa1cc8b511f5237647b88dca77b07743dc93bd040d4e3e34b938ea86f014c31992a0a86b4eec3f15433808a037a4bac86912e950c643888d6a85f1974a16c869122150ae02092a9005d50a6954808aa84f4d1c2e75425914e241420354238c8a113aa10c8af040d507e0c281d2a83b252c4b4420382aa080aa0dc95712cd50669c591dea82f01ec08954158812081ca09c8b5121150460748110a4d323a443648778d8249a443b86e6a81f079c0f4802ea81b095c1b4830ca817224c45e493592ae24d2a04c933280f264c37341ad8ba64cf40d653fd8d82039c4b2896b24fe224c4cc92a727fa0442a02c6a3131b22344c65403a4d64d02a00c841278d4ffe3af88368e3b1c7441b42fd8d8a0bf29fec2e30dcd4fee484896d0ba54fe601d80c8a7ef09743a993f2a7eb039c08853f38b2e20fc2e8526b92d62664449896524fe039c360926b0c6a0ad408953f183ba1ee41d953ef8d060b629f6c627240d48662e29218a7d721049f4c40927cf1f949f2c99112054f8e0b38161005d4f8616183b2a7bf153c93b539783da4e5a9eec26d26194dc69b886e6a7b7174c99e81aaa787212c9e153d9a3fa174a9ebc24d039d4f5613d85e0a7a7101c45581aaa7a303c424c53cf912e04429e6c59701a94f2e12f859726194e163e9858281ab09840609341270a25ac11888930221033606a80cd005d1d4e3dc81dd07e6165c41f82610b7225944b388f5115e26441d983b1040a081c3f287e324ce027433b8709025a1a7c4c2921d11ce25cc16483350ea61b0c4bc53c9830a0dca9bfc6bf26fd4f1e204938b02214f1636093c3a7264f064cf86e6a77f22bc45d53bd8fca4eee45b89bea77307943e083b2a76f081c9dad35702214ece11f824d03a14ec60c28374a75f18fc9d6c05f0555) (q (ReplayFast.packedGroup 6 0x3cd478e863100193cd62e285c7089218ac006c00d08fe19d479a4e8f802e481a439d5bf1ee621cc7e08e8f2b3e558c40f882d0b861e9cae195c50ac6137474655c5904e207c2e085c31faa13cc7468e930b123a6c23f8804ab87170c7ef8fcf09ce570a747cf732b7e21cc7e095632b3e17042e285c31d1e3f7c7ea84dd2b893a3e7bc8827103e170c3bb8fcf09ce158c23f88051d1e3f6a7e0cf791f9a573c7e087790eee3e647e295d1838a4b8aae7c81f105a567c3d34fc19f9a558c7e084e71cad57360e1935e90e721ccae455cb914606aaae4d5631ecd21ce4398f60ab3703a413593d9a7b2044a439cf732b363d52006c56308323ce44968873127e22fc00684caab8f558c7d552ff824a4bfaae2c5631d1614e474155c38ac63a32ae0c1250971567e40f882d2b3e03baadfc3531e1556f648d95bb921e10aaadcc1cd25c556de01d80c9111a246421555b58d061adaad9c5c11ca556c618082aeab53189c21995a901dd562e43486589a07345c1be8d02a4671c1cac59232ab5f249c21755ad8c5625ca747c7dd1d1d56ae2e285c309aa4b7c00b85f3240d56a6621879d260d569e31395a58092481aad1c5c50b8e5572437c86f1229566e2b184e52b35330605c82430496170c0a581ff044a158c2748cc0ab4305a42da559f838a1ea4983559d89fa566e2e18e5094670b8c51955998c02136aa39d4731231565e2e085c319923a3c2c58e94ab2b170c2e39593816a1a342375591803a037a077c5c10b8a155a075c0eb01de218a9f2d3e50fc1561e2e085c32b0d563e2e285c32ac156360ad958ba6521ce2ac4c34f1009561e6318c650b16301217ec0f105f956162e085c30442560e40085b4ab030984abfd5730ba15366a6c898aaafb41140ab557b825e1c1c950557990961afc1349577a6ee101aabac849268255ce9b186e8910f221c435557188160cb2ab7c84b08094dde9bb8906aadb4f943f1556baac63be2ab4c05f00820704a755567869e1ebaab1c5c50b86558aab2c71725bd558e09e84d4aac3108c946555f900608842da555d80c2112aaadc83f0fd155662c48cc0a7d321043db93e8aa3719d430c951aa73b01ac9ce555790ae1ebaaaac61509721b742139553a85a196aaa8d46f25a5553e1cb83990ab93ce604f8f38aa9b17ac265553b808654ec80d4889913a2222aa5c2e505b954ee23f80432032553423e954b09de1c1c0978043202a11c4807809f2a755536021867508e2403aaa5c04300923fd2aa4c7c70af5551e2fd82acaa8b0b6c2fc82aaaa8706542ac5541813e031aa9fc2e505b554f60e581b904ad54e62af875b0aad54de04f9532aa6b18c402a843caa6719d422e55178c665152a86c6310cb925064a094739142056a908c76728e50a6604f86752422117214bc287052e0a6495054f9a74653ce43a8900a82b097ca0a54dd8cee1a8aa68c3ff07f20bbc38094f2a81704d438884caa533242c4d64da1931e26225e5c8470f0626b4485840688f7211c203413388f63d440998f4b1e8e2f2c1fd83f9069a0d3c7838f81025a00f438492992816269495a815d03f636841f6540b8c3600f41fd83f90e721f5c1f681fb28034cd40ae529985de3b7a6d0cf810e12186c01e87d7265e1ce25e5c34d069e3c1c2818f8085e70d3478341339dbe04cc17983531f0213f42428f6e87df18043a342f39e0e140c27f8f8129ba3dba099cf4704a60d6476f81330bce186430d8f7b1f020fec1fc87ff05e60fb41a981fb1e0e04b401e929882673d1ca68825306b23b7c75a9401026604c409183ef07fa0ffc1fc8da11b922f2c0738269281550067838edf0246094c1ac83fd07fe0fe41a98f810e120cd447389a10e7236845e58dc901ce09a4a0054d19e8e3b7c096803d0246534499a815aa9a306540cd80931d8111eea9a8f512a6e3b7c23d95171e0e00f41fd83fd068204a4a6a8f6309d61c1ca688737246a2464450815b068654347a554d1aa66269223dd4d51ec613ac383860129f23cfca688f7b2a7211ea247c863113111ee247847b1ede3d74051867d2a77158c265893d08bd54e6a939538a9a35344a9cc3471e0d5346a6a8f6309d61c1ca9989a50e721f5c1fd83f90fba3dbc11194d0aa6f54d430d8f50aa6b0d247c05533922e48d2a97c6770d3d54a62fd85f30cd1546e216923d0d3d544e9aa84c8aa1b0ff41fc83850716372203ec053033601f2a85c31f0ccd53e61fd83ff2a1553de1ff83f9065528ce33b8a329e73158c22f4dc5802617bc9034da5833e056a67ec09f08b9094e79c94a919fa094c76080331dbd33f6a8d82532a5212047a843338c62196a16fc98b1116541a129ccfd1ea211fc1fd83ff1e720ff415485f9054e007416f8cfd1e7e0134a7b8f7529f23d5c7a884811dbe0274a868f470516105c315883304a63dec308867705c611c425183330dba12d4258869f1b8a3692199c28b07fe0fe4195952f0966220c1999512a437486c22e5531855217bc153952d8026481a6e2c333130936961fd83fd07fe0fe45e68d0f1bd237146d28df71be21b1431a928113350cce431833312e5544e1fd83fd07fe0fe46878de91b8a36946fb8df91be24a0e078928299fb53dc7ba83fb07fe3ce41fe82a90bf20a9c00e82df0c5617ec00f804d0c2a53e4a54842b122221a448c888d121e21947ab8ec11e7e) (ReplayFast.packedGroup 6 0xa244d555fd8c2a26c2afdc09d2bf319dc16455f78c3610b2a26c767289957d630f8799260957ce31c863b106d57c60f6857eabdf01a422555ed848a08f411255eb8b561362af4c6410899579e0328256abcb39c4af1ce590a823172940c403250218d285fc4fd0a0642fa999d2dd055a060c99955e184ca06a2515c58b0b9d28a65148a2b0c19577e12f826904ca2e5a5becb7d0a762e2aaeec5410b2a42e2aedc6d10c1928464268a10abab1a5c41e86e6ab9303a435f8498ab770a0442f85e08e331c643a3559f81520b72ab4c81d104a2012aa6c84f0f4d550e674807b1785544e35f9574a8db0e940e94fd989c613ec27c95431f6d3f3e0ef8ef89f8b14cc4e3941b0b993e6613082049df309841034ef581d203ac44180c69da7030472dc0e9276a4dd2660c7090669087e10f8e5b2aca3e647698efb1f9e11f4326800d1fb233042388fc49da7396c23e8f730eea3e6472d864d1da6137428685850b8a090c1258ef9197e08940a5800d2a26158c2388ef49df3137428685c10b8a544c2c58e849da716147cc8e5b2aca087c79e82430496193477c800d02962c7c1128ed300be55340ca946caa9b3e64121858504961934ab28ef9001a052c1128b1f043e0944ac39547869e074a769c14b04a2090c0e88ed3033a561aa89c5c50b86143426e8e829f33120472dc21f1eda3e64aa38f0b2ac6087c7aa864d001a3c2c3ba8f3d082e396cab48f491ece55342868711026a137ca8955558a6e3972aa6cec51ece137c4e24fa18b82171c09184b89f33551cacf4e5b905a193440f87af1eda17142e1954d0efa3e6c776850d08ee121472d8f990ac63e82aa6c5c10b8a398473785331cad551eaa68f3d2a8e017c7aa8b1f043e18540a5825104860494049808f03a6005caaa8345189a56a6097812d1f1d560e1779456aabf0e6c0e955558b8a170c38b84daaa9b553458f85c10b8a553aaa3cb1f0b821714aa3954d2a9f393c29d8e52aa9b087c7b655478296087c121825103a22c7c6295543aaca3eaa10fc21f1eaa51fea3f86272b4a3c2aa3fc14b2b5121f643e889d02b5087e7f3821f0c2a1934771800d00722c7c097842d123222840ae85c10b8607ecac18ee303fe3dcaa16c2e506020ed49d685f905b14cb631186832b89087e10f8fe6a5c75724785528d8386156210fc21f090e3dfa7c4c84528fd087e10f942d1e161e742e085c52a86185458f812f1899087e79e821f1e9e0adc76287b1807e017c3d8421f90e617042e3821f0246555210fc775163e13947858f890b82170c01b8ec51ee64b8c10f8fd38e8616d27c4c615082e21cc7c495bb251a25cc1458fd2a51b1c447e9c34b1e913e263378675265a3d82747c5632a9a3ce202bc5c10b8a1e7402b4b1f9d1e19347e995d5029617042e285c3251a3e2428184f9163e3e347ef84d52a8e4b7a7c4c5c10b8a170c7c48fb71f5613ec26a92df1f5e551e00f85fb2a9d4a3612885c5105a170caaf8f891f56108c94684d525be0dcc00f9546aabf052c12885c5105a170c28184f9163e3e347ef8423251a4b7caaf83730bf64b82aeacfd31fcf55947b34fd39d1e13b47aa4e8f9d1e17cc96f862708fa3f4a747c47d0296575474795a91fa7576c7f384ef1fa5576e28084e91fa93a3e2e285c31d1e1352aead5d52aca57647f384fb1fb1576628084f51fbd5756aea95d789ea13a47e755d59fa6138c7ec555f903e17042e2882d1886557aae9d565029613d427495a91f9d5746012846e8eeb17142e38774ab9f54b42254c19983630642998c16ab8b1ffc17886b6ab870874a194da5825e138c6d255bf89de1cdaaa7d54f055951f601e842d121e239c096833528fa3132acfc34b1e1556762e085c50296310c2ac558b8b8a171c224555f8f52156243cd20310f121ce2e285c710e5541637d8326a85b1e74ae8540b91022492996c5c30b8e02ac2374f119e4a558478851ff84d647fa971c1c325c53a9e14486112a0933667538cd8801b003423a8f0b1efe0034aca8f791e8611cc7b9932d08e23d52996c67705c60274308841500763cb47c295631ece139495d890f1232244c49d888d130e0d2c06486a31e921644a05531f8b22165c74552c9a85a4b22968c7dd0e653f06a16842a9e5b105427e8a33247a4aea753cea70b163ab2790c40b06553c76ac589109d6707ec2da429d8c66014c15a829c9d1b010491f4cbb808253aa006ccbb1efe003423e8f0b001a3de475986111d193c3666380c117e13a36ab18f790b82170c7aa8f67044216d43eb88011f0a10ac74684eb0e0e4cb2759c47d00763d5265dcf0b19760032746c76b0eee1de47b695d11e9d32ee2e085c32abd253634182dc90e718cc31887759e7a4c7c7ad467984da2134203926525a1015e0e6855c801b02e47bc8243049656fc4398f2d1e4208940068e8d1e6e3cb478c80b90486092c112853100ae3cdc796959d1e31015e78684fd0c2600ec2168915131e243c43284191d6617142db85c30ac615947928423251a3c441458709296e1db43ba89730cf211544bd894d1976143c2898057087932ee2e085c50b8e39f42c58cba9e1b17142e386330c623c3498f8f1c9d1b3cdc7968f1909fa3de440f85c1105a170c79487a70eee3f04746400d9e6e00347bc4fc19d26162c6634f35996a162c737400d8c2656ac792870709ce)))) (q (q (ReplayFast.packedGroup 6 0x174cba6d26527111b8e42586e2ae97207441597498e861ea2ba3c7430f555d1642586e32e87267c9c8574183f2095ab9fd71104ca097c604573d8f6e077c2c8856891fb514447e93f0a887510c3f1486790d2219ab9dc245049a02dc8fa5739845e0ec2b9bc72f0a7e164ca23429f80b20a7a404c599101149b641d854524d94a4e3a69292add35ba49f857358a9e074ab99c26504b62e82b98c4852b755cbe3db8dec99471624651572d84da174a3efc9910fbd051e0a384d8ae571694402572982d24b62b93c14b06a95c961e89680acd70164b355723807e0232b90c675249d51ae0ca946928d6150c72954278b2e509ab8fc84b080d5c7609e816e86bb05dc1ae571ba9163982b8cc64108a15c5e42288471c715c56423964281eb03d4036516380aa014c8b157139c2a39cc1c58c58ae2309b4130826718015c3e2a1853d1c9d5c366298c550a6a316ab85c58b0b2a3942b84d44d28e15c1e3208448ae0b09fc2f056fb8bde5beaa3bcca70b1638daa38d47128ed374e0bc81771ba55c0e625825b19495c06423884b1ce55bfe7078e170a6a3832b7ec5391c1d5bee2f886daadf31864b0c56f7814e029412b4047808e037ab7ac013002a040ab79c68705b558ceb079632ade302c412b56ef8a72397ab6bd1f52dae00ba9a7c58312d212ec9a756ed8976526aa35d46b1cdd5bae012816e962f0a3c1488b172c962bd2b65c1550b3220fc2a096caacaf0e2cb2b56e787165b9ab74d1ef0fc95b9e2a196b0ad2715042ca9692ac47077c11c4a2b8b72588c51556e58f6e3812b71c68705b1595e0aa858f2cad4cfe7068155193d4c4699f822f02aa4c42b70c541184d5b7e5518a9f0c195b7631c8666adb7008422656d984be101ab6bc163039d5ab61cb96ac8e4b133c39256d58b2619e2b69c25f136a4a64b5f56d18bf6180436d565784b6595c20356b182aa09942cc89b52caf241448488a7116a595ab54c37306e2063415553bb8b324eea6c8d6a9186636446ce56a9ad525ac46c756cf8cfe1adab66c28d05220dc2b65c25b0b9e25a44b388a7115e595eb2b81a8ad9316f49b587b72d8f255c4be56c5a92e0774a1c56c3921222d498d56c18c72198aaedc6d52bb55afe41d872f0f054cf62ca81550b9a4cf40d356bd9afa361429a8d7aad77361461385431af55ae62da8490ad6f01140b756b58a56149c0c7844cad67108c20f8526ad635aa46c88c2a942b284c50a860c956b2acc55a860cad5f0dfcb0e56ad867a4f2299fc54104ce055499f8a78ad571f040f28568ad53150c29f8c2ead4f07b411256a58e5e1f8ab51c5a90b013be677c85cc831714b40c58526ad4302b416d569f848a14bab4ec7b703be4eee3f193bb0409509ea1387e4ac570e2cb15569b82aa0822b4cc1ed0b5616022d6c5ad2741221e44380c8ad2f0ed416c5695908a174ab49d33f0b995a4619c9240ad1f06441bb568d8b2a1732b45c25b1076165c2a2955ba84e556ab44c17f0a254c3e98785d0ad0f0e743d44bb784ce098c5db4ef9a4f63be2b42c6572c29502e02a94bf28160202b41c3c92d030d041aa567f9ce6150c72a567d8b2e19e2b0ac2672c29062e0c584d8acf721ec433567984c24dd2b3bc5810af607c496956759092174ab39c8490b95229612d88a503513a1e29d8e86ace304e40c943858e9e0e143c25615909258542e94d918a8215146c8566f8286095ab36c7d912f159ae31b8440acd307dc0f784d8accf06441ba56658a9a1eba9c3c96d1272172c2e9858504564e1ab31c25f136959864ab8902acbf51bc26c565d88e211f42c0565b83be50eca2756598f4a19aa105c3b506a9082610482270415595e1178204acab1dac3355653876a0fb2683cd1d06fe341ab1fc8472c7d594603382acac9f307468e837d1a0d59361d38092ac7f09949e95635814e58d2755cc1d1a7e15046a64e978b52201263ad63f18ea3a5c2a08eaaac9707dc1e356498e4e18a2b23c06b05554a269448086ac8b014cb0c429d8c660a74461865aac87101c94c8784ac8338a4b188e90ac7f58fc637853f18cd58fe2a285431d2158f6034851f089d51a6a359468a7f735349fd8d1cac7742ac85f90c4ac731d3c0bb9292ac6f211413385450ba556460099590ac6b084406f5633839a06d4296563184da4fea945c015251558be1a39240ac5b0eec16e562b84ca15149fdc84d27f6477ab14c87f0101589e3bc91d6ac4b175425c56238f824b0ab10c02501bd587e3ce855eac3b1d3c3c25619806e5862b0dc061244558660409617a51226c2b0ac96b0dc326643705613891e057243cc03700a60a7443c8080ac231c24943560f80c2113219bc709025a0cdab06d5530855582e00580c8ac1304b46605607803a0b6ab02c1e7029148ce2779232ac071854a035551aaca55420d6c26703594ac612e92b09a130b8c68452438c32490a940c26925013f162c38fc4a5a3185c968407d856201f2a54c03b0855521e1309486a78b212c9e242298a7208a2930d4a924c128ae1308a2a9f9f162c7e75583823a560aae2c6232b89580630a9336abff00ec2164c8787ba321aa32c27928c951ae2a2946aa61b09ac986536b8b1e4daa2b3c58f0acd57ee17195faaa2f0ad4a8b54a58a9e5292a30c5ab28c14e8e12f93a2a7bf09ec9ef53978b564e5a95dc4152575271620a89c49357) (q (ReplayFast.packedGroup 6 0x445a638c38918e109fe1f3827ea6e35f0c80a4e87aebe4fea321c64305511b8e371971e98cf3a1c63393658a6631aa743c5411d0d4bde33e92f71355341e42493650dcd20ce6898d2f06fe33fa401cd131a5e0e2c60947238a6e351213fc4b307ba200c412881d0e4620cc3a188050b0a09fc683516d8cea19dc8b64d079b024f746b4427f84fe1c8c419974b0c72199c310860f07ba200c09187d7020a5ddcbf097dd2652501443cd0e105c6413a419c27f0cd6341a391c27f07ba0c9436c881d104a200c43c8743100a5d2c36b86670c42183c1ea83e901ee5f84bbb81230fae04149b881270b5220ccb9f8722ab134bcc695537184fe0f7443c97710a62207441288030e8620142c297852e9619341f486b92eaa5f3c641487999ca09fc1ee97e1024621e4b77976d02d2344c6978d2b1a4a31f4900c53f263921e61ee86b91a5e34ac9b8853f1a4909fe40181230fae20acac488792fa21d0c1d18343069a5e64bf2827f0b4a5ddc19297e10dae03dc90085d52efa199c2f986212cbe457c6bd57e58246200cbe883a32f321d0c1a6834310f256242c283790fae5ddcbf097e724031dac1bc97b924021e94bcb579989665f4440183a32f315f461ee88792fca5f841f497d0af735ee499457d18cd61ae4be88d851ad2360c64497e98cae4ddabf3cd6914223602bf2c80309665e66ac4858506f25e066898a111a555bbe2af946b2f2d21e61ee88030fae21e43b5874306860d34bcc96ef0f4a5e048a4579987d25e6243cc8032b1204143359777064a0bd423e8879203120ceaf4801d10653fb67f982b31fd95016158928f2192412401b9404afc7338c606838b19e55f861828324afbb445c80c82b121b55f4609193292eee5ee2b49c26102aa5a4abdcd77305c65f12b77c8032eee4dca43cd15321b621e48925201a4024ca6b778feaa403480417190df20f24ca48795201a4024184994904caf2f43ac1719058af034064845910522ae4ca6096870926515bbe1719004a6e75ee480c480387d2200c1ee97950d221ae4bcb8d07aeee5eba401cd07103a4dcc4019704a6e720acbca8d072efa0fa41ee97d11a0e1a441a686b926e65e04a34827729425bfc13697572dde39cabe8c6912f331ae4bcb46e3933e1b8a683c4b31a0d5d5ebab9390a7f75d5c2014d0787d25e54bcc974b07ba5ddc298869127f65ebc35c882b1a0e5f44b8193b12fba5f7e68d8d0506fe353abeec26d2fb9341e6a98d1d1a0e0e2c9d88c1ca7f71a44bca85312eee5e641ee83e90d725ebc9fd97df1a36097c64157dfac625f761308c7aafaf09b4beb57db8e86157abeccce32c6233babeac4fd08594feebe893faaf330f7429883e909660de4348978326e70de4bcc83a52e064dcabccd7990d725e04bea96312faf098464f53738d724dccbcc57d58d725d44bc05757933e5d5aa80c0a32a014ca627d91f326521cd2be9c4e309ea472a859c4fb09e61384859503b89fa139481d57d1afa25d4464157d1aea25f3e9e18d1aaf9b0ac486e57cb802605ba950c05925415f268aa97c78a024222be2d05d056a4122be1d14d056a435abe0d13d210e13bc8a857bfa3ea4c2a8afd15f2296485e90b915f2f7b137c8a157bb8c364552869d135056a434abdcd0db056a454abdbd09b214613ac84e57b5825e13b462657b3806e5842bd8c98f11a95ebe86c901720060acc80450d9af5e0adc15890d8af5f433415a9114af5b186430a9152af57190c15557a98c860c241555741806e4a1a419c8331062007c034974090f30ad443c57a7af4e140c276918aaf4f46042779178a0035e9c7fb8ff909d64002bd3d7a70a0613b481d57a7a06a13bc81557a589da450a39cc7090e715e8e487891b08bd5e8689190cf056a402abcfc98f0e0e1ce2bced11d20fe13bc893579b9422311a9b9d75126e6384abccce6d2ebb58c470a4ef984c23be29b9c84b2eba4dccbab57979a2634b49e18c7caf2b18e4bc9c61d0ccd5e4629a8e5caf1f157c2aa81870a5d5e36623978b8a823832bc4ce5d0a6e315abc3cd131a4a34ac98e8c7c9a0f341c6a9557f909255fa984cd2f26123492bc2cd4d25e634728add15b231a0ad481257839a2658c469557819c2639bc736978119614dc66978d131a5a34ac423826d26e15e0612f86572e895dfe6978d2b0a8a304abbec7432a995dee6928d2b0b2a31f2bbccd2f1a4a14fc695577786125dd61ee8324aee743bc15a90c8aee320744159746aedf42140cd9110a51347d40eb51cf89be13dc81d51c5936200dc944519fa38a469c8d884e1233d47168e284df09ee473a8e2d1d709d64712bb5c03d0a064a1ab9fd73f007600cc805573fa80a5dac8024723a0be4144b9f8fea828f1c8c0a3576d84ee5d92bb5d73f20a2438ca02c67705c60274a0280c683b318640ec573fadf2434602a805321a15c0eb9f9702ab13209440e9588aed32124ab9537790964ddc9c9576783ba5052bb2c1cf03aa061c2aa4df583be07746fa57639092099c9b8571184ca0e2cb8f5703ae225c0abb0d46f09a95c3e16182fcae1b5c34b878e570a6e3982bafc26d04ca315ab2fc8331062597abaec26504be300abadd0b309d642a2bacc1df0b163e62a35d46928d6315ababc84b0dcd5d56b399363a6c61b92ba9c265034d5d464249370abbb0554aee420384b6080aba7c26d109a) (ReplayFast.packedGroup 6 0x55ccc1553fd90924ff4c155671af4e5edab37c147242150961329424a36720acbaf8374a32f05dc1329752a30b59c412b517b8c2a5eea837c4df09ee41ba84fd17b230a13b484f4c95a366465a34ec5ff0bee19921d7c5f90be2198a1c8c28f30250e3ea2694612c8d0d6e1fe81892cde04c63ae83728187188431e8668801f5e5c89240098cee0eb41d7870906b20cd4007800902620d6c1c880c304be096c1c740c3818609a464a4391847224244bd83911b9e4e4434e4391908220ec1c854a3850e014c0cd94a2a6f31e649bc58b384ca09a45cf58b1872e4ec2c42c743310962be4c694c2b15b0a2404e8862b1571e642aa52a1850e4a82c54c5c50b8e626ac53c125064d537e3cc94deaab7187437b86b6a36f20fcaad51b3a36e13ac8d958a58e0e132aa23c59704c2511ac51d82b24ca5c7ac50c58d138d255e3ad85269293255c4a4589f8e021ebaaa3c3532a8d4e0e1309382b13b0d24920589b8c7a11220f8c1f503e162660c3989784de0742a1dd43b0fc56256313874688db1f2c306846d0b0157c61bf96d28e2b1c5438b95f0b12726fc4858408b12318f4a73588fa5321e02c46c9852a5d50d62cc94351011622e30f8746b1130e9c19541f183e200ba6decdbd0622362ac43c3a503a9621642783a50f554f9e9f38406a70b07dc9c247cb8f961f3c3065883803200ac0b756eb802a5baac37c5bf0b7661bac40c4fd1fad61fe0ff892d2b7b25842ce4461807656f4c3140a38b7e16ec051867d08c161f6c33895d30d161ee42b98798eb61e9ac3bc01f02dd61d602197ecb0e716ec2dc85ab0b623992c38c2172e3961be48f88651256243c22d80030855618e2df85bb30c561a62dd85b930d161b62dd85bd0e0e1312c35c01f25a54d562dd85bd09d61c1c9aa842eb0d31f742cd5355a6aa1312c33c5bf0b7619d422c54e98b7e16f4a74586592a21522c31c09f08b5617e9aa985eb0c307fc2ce585f8b7616f409784c6b0bb116c4aec91b12b9616e09e802eb0b3015421d58578ade136426a95238ebe512a044c0892599117e33a845e810300cc04054558c66014c487952324065152c2ac6bf0b2a5602c29c551010d5076b3a941d0a294bde14492f6919b0a54b0e82bb119a26b2c28c3fd0eba20dac26c06b3099613e330865f0c1947a63ad87a8855f47a4157410d846a0432919c1ff24656136324844cb0971d8c2965453877a514ac24c5f90be219a2c23cc7d00f6300aa1cc1dd28724fc2c22c71f0e3620dac21c75f106e1c7c297584189ce4472c1fc4eb227960f631f82aca3df47bc1d9583b90761ee49f891ef0fc51c4e38a8713106d081e12e80c1040d50f612e943ca88b212cc16535da88a172a7cfc0f126b93e767cf8f9d04ad18d636282950c69169613d88532482153c91885e10b4a051ac1cc205115e240c20158378eb21d5c306538b84d24e2ac1ac18504f61d74976839f03a60d2ca4c583384d203a442586bf26b114f63a6853d0f0960c61d2866ab05f0e7c9d8582d84d201ec9c5d38b022552160bc874d108e101c48288a7129626a4af0948509de1e0a455c8ab2e3d60ae424948cb053213c40258278eb60a041d3818728964f7c0e980412fd96096421948d12d225ac4d489990efe608e40986e8810f1d6c2964085810e000404256b58bde17ccb5a818b09b2007c22658219ad20e246c2581f88925c1cc0ec645106d606eaf98662b0334ae4112581790b2154c2f051cd89ca13f48e6581582ce05841ff932304ae07a49f1580989666022c09c28d061960261ed9808b0230064010808eb01f5ebc53e580da5960c32c05c2692ead6026258980787ca0cb2c02c0650895600e134840891cb16fc1fb86c511ca0bfac00caa315862bdc9b78b4aafff4e2c08857fd830a073a9d3d39d0619042e13493a702150fbe31183ef0d6d5fee38b84d2a18b43148d756db8bfe5b6abfcc6bf2ead5fde35f815e953f2a7c551802eafeb390472b8bdd1caa383469297f38cae55e2bf8c5ef0bf21adabf7c2dd06195fb6030808eacb70974060965aafd71a0435b5739920a240447788f52e720d7a9e0c6610cbe49c210fc21f1ef1057e42593c1080905660af800502b15f9631e8666af4b0bbcab8558190925602620c38706f63102bc8c849107e38fab99cea11d5a1644669407d806a01f2a54c619295108a62c3822883b31a440ec571784c65ccab56c8432e2d4f4636293d0accf1d84b5645ad8f8e16b2b23c7672ccd518632496469deb1f3ca30409981323bd243bc3f710ed50361ff940c9cc35e94bc88e6f0a663982bf0c6d90d9a0c92be8c1910aad5da6bb49674906720ccbe883830712371abe8cdd906f6385abcac49f2bd11bb63769794af9f39b4733858b19655f0e8a382b321a92df691e842696ef0acc86b4a3196ee2df45184b77af8628b429e8b76af87151429c8a28af235e9429f9790af5718e43108666af4b394c72b85391c9d5e666158d8f0a763632616c5330a8230b2bcbd05105c6438a1e0c0b10782050c0fc577d8c721b6a633cc671d215dde7138ca10b163892ba9d71f11565d4abb6c62508655d7e02f97aaae97166c4afc95f12255cfe059857503f109fe092827ea18b473427690c4addf5bbcbd2908caddf13ac2819082acbf186c213532f8c3600f4281932f0e7509fe379827ea80b5e5c8a4487990f2))) (q (ReplayFast.packedGroup 6 0x2b1abcfc1df320d53c6a789802ae9b150c5a357478eba1eaaa17c841080945d63db88410fc545ce178955aa2e3107c2119922a13350bca4b509781825052506cb2d0846425c26f84f9141a0d4c1a49098941b425c27b84df083a108c506834722e9425e20e8423212e28341a3841d084645c42709172a12f107421183530692425c2719170ae430c640475617849620daaa4c11f28ad51761bc8e3527b6270aa0dc6fb065948869108736a7b71d741b853bdaf3e2622974c12525d14d6690e988c899b16f42dd84cca6af0c6499052178c160494c8d860a9da70c745864e5b824a182a5afc70b1585182e2fa85fd16be182c809892f228e2a045c9c2b521a92d7e809841f084648445978b5f17260e541cb8399161a28845a38265290a2cb25c9d11116bf2a042fa85fd056e24bc8a34b59a41e2882582c85927a92c0e30c89b095f3585c0414aeb904620643d54ab9909e5d1a55ad74d2e592a9e13283872e3d2a66196832708021c2a537c56329c90a7e31b829e94d310041964a458b525522506c531242d2826135811093ab061c4ea4a058b2e098441f853326d6506c2e7470b8e160c5458649e7883a108406b85b309211c2e5868b930e160c5c1ee858507b6279a501c69726e5279ec8c8a4f13ce29a24f9c84301d21afc32b935893cf299435f89e7061e28ea4f3c83d2baa26544c883c9324e29124f0c3db161922461b382ac8e172c345c9870b061e22424eac41f0846153c294489191222a8a4e5c1790a764f6a448c317112124d6210842315ee4e14598489193aa030412e858532321084211893516b203a40888891115e081c9ba81df16064e145c2493593aa030412e858532320f2449a8b5f1cb62c1249ac0c104ba20f434b93bd324a2be2385cb0d1726278418b85af13aa64643eb8585079e279c2d4870b15722e145ac80c1291e4d5c7e7470b8b720974209884901aa4d044e58aa715622a64537896501d21afca8981df0f820fcc4bc8d070caa194449a98cd0e165c824f3c25d0c0e17d430185fd156a2d5c7698afe93c30c3c58649dd95d648445bc49d5b23227cc4ea8a03062e0c3c2d789e1140a1afc2c28a0d107a1a5c2d189ff3172513a4eac9d5062e28124eac3db13b209842c288490ba225944b38955115e26444ee8a09061e27844ea945d13cd64be34886e6a8bb108c210938513fe51741e78a0c93ab21241308585084607741029927141a16a44ff89f702aa271c4ea98e313f5649e34b87e493bb16141ed89d9323227cc35f89dd0cae5602ab9d5730b952e4e58683db324d2e36c978b8d10922e4ac97c843108a2e22b42c6bf2d0964b61319638b24f2c34014801b324e0c3c06f592b9482484452c5927862e0f74c9385f50c060c3c35b55498842108caa459298d7e5d42c93c41d08421242c92c0e90d7e50fa4d3c9a70b32165c5b649a794ae164c5304935a73e24d44d35923830e14a2b59c75b2d6564864b58893291d169e2d392a6b23f09ecc0b591d8eb61534b59591b8046006c04759198db2107c21081010945645e20f84210d9a128ac8ad1c3234613ac8e85491a9224994c0152a783da4a9a913c101244d5ea6570921116c506361ce875d07fa0dcc1b88251031a5ea441b59138eba0dc499396a8a8c709bca3156a784de5a9aaf5d5eb044951b60c3855128d9644600b8015042607e2c87c8370ae66192c86c7450f59642e322876729cd64261cd8e34b20f09842c5930ea693165c1309348b20b213c2ab87aeb20702cc23759018c8a1d6ca7351b78cfe1a0441b4e998d661aac3064e918b2646da714c72f236d33166628e291d2259f474c58ffb1824212c7ec7450c5163ee88f913b09da4212c7cc5411d3963de38b84d8af5b20ac40e87aea24b5eb48928611224563d639e87410c1963ce8a387792295589eb1391d2af6f216cbdb58f184de60540e951d787fe03e40598256a18f45e42709180a0e342bc27990a8a0df41bc85e84f7218d41be27c850323ad41b6837906d09d641c2aa9c4270c66554ac77c75b0a5563b601e842ab1d71854319960cb1d344543bb9118b1cf540490489aab1cb41740ff9088b1c7061c3ad85510a556386166830cad2b09acb4a58df830a594299ad33502b163766728bc100f6309ab47c7672d1d4b2696495fcb1b709e4bfe54ef80a60ac4a7758d9893657bac6bc49b309963563309836b1a702d4346953eb0cb611426c4921b0ca2482c17c5fb0be6198ab76c7010cd5588eb768512892f03a412f83f10b7e5c7cabc89092c46125a907c75d305d1a8e29a8784892f241c4cc890912722254425826929021afc0748611092e044433a80c101761a8c907845eb1a3165450858cf86724bb2c66c2610b164a74a0d8568b1971eac4db58c989fa57fac63c60109b14ffe2e293feb18b1c741a054c78e0e04bca63585b860e0aaa115c3b706810456020985a821f043c1158114b047210c482890713522664c118784b1870fd40bb88b8b183630428084f5229563068a884fb228962fe120824f03a1250e2e785091286259ac5ec84103be1644a0a536181d24d84ae4456b8ba2506c2b5545ba7260774a2d58bb85620ad43c258b993762664aea560785520a9c2fc9606b16f4d8c9a056f185ae02b4b7858b58712477ac09c3952c8d5eee3a187acaf6f0e74bd3c75d0f5d5e5e36097539092) (q (ReplayFast.packedGroup 6 0xe2454542298baa46f2113c2273012104c52542278452104c5a387bf14c2295c39789a710761ee425f97370fc6089c8f744bf88262d1c3df8a6114ae27443858a3d161a0b0c51d831d0636299451b940313b108a659c84bf254e1efc5a386030c9e2d9c2c4822915c2273c4f0464f968e1efc41d87b90c061cbc2c9935c897f16145a387bf10761ee41f986030b5608a44f3864f16da2b842dc84be93cf2d1c3df8b390b0a1ee4397883b0c064d724e8c7b904da5cda4e1c8b91292628225fc4bf169e2744484897b0d8a270c5634229968e1efc41d87b907e6180c20f8423242245c4114864f16da12fc5a789d112f61b1456392f30e1527464b685ca897f180cc8c84a9094e2b1c4fb8b6f30561b049614229883e108c9089171168e1efc41d87b90c0e17d425f874707e61084397822916f227745c198a1097a23fc8dd91b512f61254c668b57094e2e22114c7bf168e1cbc20f842324220d5c41d87b904522dd40f289d12e6e1f8c13689b30e1623d49f08a8493a31efc3dc8b47155e5cdc135826d157e27ea114d1710f7e2d1c114874d0e5e20ec3dc97370fc609ac13689b313fe1c2c9e384a915961b145a949c38e160dfc8ef4413897e2d2c20985991659104e2098b2c8a1317542484413968e20ec3dc81fb0c0e17d425f8747075600b400d872f0fc626cc4df88f51216525c197841302de14241f6840b06a914261ec8b0d1386598a209c6070bea12fc3a38b47082620ec3dc872f0fc626fc485850906f20e84b318b0c8a131cbc41d87b90fc626cc47a9497065e0d52209c6070bea12fc3a381dd0f722d1c41d872f30761f8c4d988f5292e26f445a89b9128a180c0a593bb0a12141c104825d026a180c20981c3242d104e01d809d032a0a24209841f203644bc02a967b00fd1efe5a584bf948a12fa3a5d67b010512fe59684bf16621d2c5a383f30f8212cc4e884b103ca163c3df87c10b760fcc5a08b2f10861afc3a696c7138d274625f980914951efe2dd8b47083e108c90889d514422d044f88ad910861afc074992c8f7b1294594474b9652129425f465384ca5c7a327cb47083e108c51544bf968e180c25f864f170621143298ab1063e27fc13585d312e2242c76998b5150d194e42284a716a6194c25a89fe8ca7180ca46896512e249fc48598030e165c3c565464f897e2ce459683e90b0e2d1c1148845094e1f042dd83f30c06107c211864f16fe293c52c92111482273c3858a3d0d8a1d2a327c60307ba64ea25fcb470c06107c2118b8d097e2dbc5c48b850452161c5bd921115de172c4b4896511de49fc327870b159e62e4546464f8c06273a25fcb8d0fae0fcc5a38603082612fc5b389d1170628342dc89e716a664642548acb13fe1b04135982b27fa5e5c4b297510c9e194c4bc87bd0f7e493a4f3c9e724fe2972539c6032639297635f8a5d0c062ad252ec70b161a2b2c1f080f1271a2ac24f3c6bf0c0625944c98a79305629744ff992f13cd12fe25f8b38917312f4b4444bf971a2d1c30184bf13e212a445c86bf0d822d3c56282290b0e1c2c56e89cf86fe19e245ccb8d168e107c21188b9139e28ae3a6874f2f51273e3e085bb07e6180c4bc8a2b12ca295cb96993891732e343e085bb07e62d1c30182290b0e172c4b289790e9e22e432b8a729173180cab9474b92f225942e544bf83ca1f042dd83f3168e180c135982b12ca12fc3a68fc50e9512fe301982b12ca16ec5a3841f084612fc5b1921115c21d3c3a5c9790d7e1b04c468b4e897f180cc15896512aa09ac2dd87d70b0e15ac2b484bf1172273c3a5874f12f21afc3608b5132322b223a5c603305625ac4cc896504d6104cca089790dce55d43a586750ca61dcc92798a327fa1c2c54248b98c0660ac4b8896504d6107c211993d328225e43a4852f02e222e407380e9327d650635f86c1327f2b74c8c8a84b27b180cc15896504d61d3c4bc86c115861c2c1bf98a2941b107c211874d0e9e2832c9dd31d161964e61f18b0ca7fb09ac9fe591b8842108c4bc93c70f6e646ac9bc26b2685524641f9490b2570b0c47e4ae38e9e2b8ac5ccb41249a2b62ba6c3892cf9277620f84230e9a1d3c4ee51e785263e7a8b8c5bd0b762dd25afc3f107ee2d7a56ec41f08462b749088b50957f0c6c5864a85883e108c55f9211159129ce20f8423150a48445394b7f883e108c3a6874f3255289e3019216941b2dd49088ae68fbf1f7c4b34603a2e22dfc2988a0d0c06289c5828b38a15321642f04b7fb1722cba514c2452a8d289ec9b8b2e8c07283429886070bea180c2fe8a272e9a28a45bc90a929262dfa854d74d14b2180c2fe85f50c0e28a4506802d083a006c2118b6302de05548f390a909ba4292c9bcb470a6a2cb25bfcb7f0a862d8a8c5c58527b9431e86384f709be462ac9ac24503a5289e2e486070bea180c2fe8a2716c6150451459338cae4892b59c8412715283650696b3167164c61f883f70e162b32c8dcb83270a2bfac83c84b0dd1633635f86c116ae646456656b3ad6662e62998b2c941b5accba68a0d065e16f42d785b10b462d2c5968a4b16624dac29a81df12b62d1c9768ad9096612941fa817f13e22ca412e80e911715d36510853716595ace5979171965a14c4b59974d0a6245c45104a2f87b20c9a513ca2f16da14ec5134a2f8a6614dc517588db232) (ReplayFast.packedGroup 6 0x273e7388cb10b2239924dcd39d1367642c9d8499b8d9e46ca4a3c82b103a1e9a49ac7590c95237e01e812f2afa10b2455c043011d1f46420956d08091c2e2cb8a108c6f006c3e687d1309d180e31b92a08b4f13dc270919a884313cc27884dd2341107e2c785990b2a3a92114c26104be09745eb422785220a3c3e983c6805b34f463f8d172cfa350a014c55f2899008e425957680371c2c2d386030452485c20f8421044e00b4011802900362a7c59c991d0aa62cbc5108b2d02f20994b8f8905114e06a40aa83e514951c2e3858229154522a6a7597ae8b4f08a42d3470b87b22c32211c52f0aad08a63858228883b099445595e084532ce459682291152237a114c8df032a006c01180910842402446f81950036008c0488229083e10841138603083a108c3ce83a3073240045868ad90296465a454c4b31151237e3858a210452089c2a98b388e1727543858b0d05c2107c1ee89ce84530b8420f86dd04522a6245cc1250659182e2a989b28c0f102cbd745a7883e212430185a713aa27c4385982b04d62b0c9358a808b4f2a8c4ea8abe883f2d042d38a81083e181c210822715b227c4257831916522b0c07886c5052a0bfc46f927f11de2404a45899b165e647459c4607961a0c844f845fd824a5eba2d3c41f15b2180c00d8023020a023c3058a81126a107c2fe82ad0842089c303901d052a2b0c38589b90b4d181e301801b00460414047860b044e1e742d383a31619169e301801b00460414047860b0842089c016841d0846181c1348b39323a154c4e88b2f165a374c0d587552002228c0b789470b4e22e45984935950224d4011841f0bfa0ab44fb89e1168127de1d2822693c301bc4bd4935926a12d45a049359152288220fc2270732107a454c9f100f62a022fac893120e100a20fcb410bea278449a822713ee172c9909919083e108c9088a8114422cbc0bc88a893ef05c4126991715022884454c265115201ec4f848a98842180c0d588a911262ca493e89f093cf0baca294935844e1d7442b89e1144e24d438087a8926b006c0118091044e1e6418c9321126917d61138b0d10b61c2c3ae85fd13ce5aa42fa870106921ea22fad3210bea17f454686672f5d279e97489e1844e180c011801b241e2d044f0860b26ae023a4f0c2270aa62ce459689e7044e0e7c907818513c25ca45398a4a93cf089c90793210046006cb9049e18e164c824eec553306927663aa88b893ab180cba749b38b5e2c123dfc4a30971181e4f882690c0621342e987bf12d62ca4449991912b22b0a210c607136610844e8c2270c06008c00d8a21011e154c30544219366181c11380230036108c51089f1011e2d7c5408b3931c609ac2dc8b2f165a27443858b0d26422b0c9078ad902fe0f741ed83d907922d2c5258aa315ee164c0ee842093a3181c5108603165a0de41bd8ad9030a5ca498e8a4a936726cc5408ad906f61c2c586832106360f745a089cf879260024d9c60706f2089c2fa85fd0eba26cc42c8a21096e154c33387ae936726cc301974f167126ce30382270e164c845ac460786f2181c540838707022c3456c85f50bfa10041908667136526e63cc97ae9367089c3ae85fd0e162c3442d87a906925aa24d3c84f2e911efe07493d88c0f2a043df8607064e4c84011801b032a02341bc897b8e025eba303c7bf2642008c00d8195011a0de42fa85fd0c0e2c3418e8667126b5ebc54047bf8c0e1c2a3ded32920311e0e1f881df29f1181e1c38a808b971d741ba44bf907e173a210c0e7277e081a209c03715f108a63018e5a844f1efc5a58227165a163425f4227844e1edc25f4227844e180c30385f50e8e2cb45a3872f0826172c11487bd0842125441d85bf083e108c3f189b312f21d3c3c1921115b11e0e30180230036156c30584b30119089e30186070bea1d1c5968b470e5e104c2e582290f7a108424a883b0b7e275425f87b70fc6089c4d989790e9a2b8a113c4130c06181c2fa8747165a2d1c39785cb04521ef42108495107616fc3f189b3137e242c4bc822706f20e6cc048b0d2db22dfa2e5cfdd0baa3f92113c9d5044e2d1c3a4874d27920ce457e44218c06107420f8423192a17548dc4413965a2d1c397883b0b961ef42df82270c0610842118aff326227749c28b830f6e1f8c4dc89b31352646cb5f86c5159a104c38545cb9696172c385860326722cb22e5cb47126a1e0c2e583890802089c9908a75067251723c1c5cb0c062cb4b6a8b4a8b97180c5a38b2d1696164c2e58967132225a44d48783108a269c4bd96be934f2c3420f8423126a48443018b47165a2d2c2c985cb12ce26444b489a90f0621142e486070bea1d1c113841d12f61dfc99089a7056e0acc810916b251a423a4d3c3c914e925ee40687e2926b180c5a38b2d1696164c2e589691352089c49a8ad30e9e5afc1c18a74926b180c5a38b2d1696164c2e58969135225b442287bd0b7e10842119385126a0fd43a796bf06fe0e0c38589a712f61edc54349a78d8a29c249ac42308424e143018b47165a2d2c2c985cb12ce26443c18845134e2b9a3c1cb470f062cb23decb2d168e1e0c3de8b391696089c49a8603168e2cb42c985cb12ce264442289a78f6e1f8a2e5c8450b951efe11383d515ed1e0e3978b4a8453180c2108229237d193e3a7837f0f0512fe11389348827))))) (q (q (q (ReplayFast.packedGroup 6 0x2b544238405120249fc17e84af15b50e4652089c2844f0c641618ad107220f4c11383c9147e2b945748ad493870c84170831905ea009c147801906460f241ed89c701be270c14a89e315a228fc16180c12095270e170802700320c6417a832307b6037c1e4828d051e432482482c313852906571812514812b9e8248ae721b52b8e170831905ea2b8c205951c95c70b8418c82f52a0a04942fb828d0bfe4854bd74a4182460a34bee828f14822b8c1588aeda0922b9e17190c8915317fc333432191520b8418c82f5064252ca25bc4b714610e4656883d515e50c86010801929d60f6c20583dd07920b844548af706320a442fb828d0bfe5f741c883210cca4f6c573829515da1a5c5794ae786320a3414790cd21920b0c573439185c20c64013828d051e006406f839114822b8c16182b121912be625a832495ef0c6417a86050dee5dd48b94af5851a0a3c577d773200922a6170831905ea22a42058323024622a418c82e105ea102c192828d051e2bbcbdc86fb26e52bbe18c82e105ea102ca5a4ae984be1644c5e82e327d12b9e5688381143122a61468021003222a2571c28f10f12b861a7987a95bb5a3c1d44ad9807610a2569c2531eea0acc7a54acf8492585a551c26115452a7e2a08a9e8fd30e243f445a789e6169a566c6c1320d063642d818c95970ac4a2a4ac984da628a563c84d2e5908ae0a1822a958b1f1cb514ac38c3663221cdc39b31b502260c18088958309b4c594abf909a5e424f3c0a913cd2ad600d82f506324c8a558c3f52c712abe130930e954720fca134a9f84b64cf254cc5912d39202612d8808952721149884a8d8d7e5852545c38b2c7d2a2638b9550950f13ecbe94a8584b649b2541c8472d5d2a0630c869a94eb0dec5084a7395ea07745234a69930e21aa532c2612539290e3d987b70f722c5a500c5f70bfe542a4f2c4b309620caa4edc03b2985271e148828d3211270e52180c113c91c3e49c93d08723279454b8a1900f6290218cc9c307220c6458c83dd0722270c18c8b191582271c5aa8315140203a41878ab3062e2e1c35f8b8f287e0f6c52f431993862b044e3839116aa0084146801913b60c643808a01151203a4134870f01720444449808f120e5ebc1bc84028e1f29944e18391051a2b044ed831915121c043878021051e006404797b894cb270c1c8828d1582276c18c8a890e021bec0108019011e4dca4edc70f13862b044e3839116aa0a441468b870d7e276c0928123151229941328a2d14d2057c1bc837b1c6a2ba2534c39113862a242fb828d0bfe0a3c33397b894cb212c4e18ac1138e0e445aa86bf0e1e0a3414793912eae241cbdc899914c9276e38782e114d11c3e1f889c31582271c1c88b550b7e2acc1888a0101d209a41898b8710964e444848901120e225449c89990e1e2a221c8cac113b60c4430485f70c0a17fcb6f89db15820c545848ac113b64e244838999109a09b453e80f707221ae40918125063229cc3748b3c94e71ae4146828f0c9a5ee4bab8b3c94e30ac486a4607851a181a518c609052217dc302828d0bfe5a3c5388397073228c2538c291051a5a3c30485f70c0a17fc71a93db1461292e0c3985293b7276c5848ac1062e292a532c64d0dd1276e4ed8a649497271c4e184b88e1f044c148828d051e1afcae49481273e1ba420b864d0c22194415a977321964bdc386870f12f1276e9c48909112a09b4560828d051e1b3c18986fb0e020c340708a7113b6044c5258a7c93b7008400c89db13be292c0478a4094e30a341478ac10d9e0c34070884d01721c844f64a4b80de292a532c9c31582271c25c4a6385e2124252ec8413005296e074938a94b3296c5c08a5914bd296e52e8a5b0b0e294a52ec58b0b2a2d9252cc58f16d5270e25989c2949f09941c380229387602456089c3061e604425885f70bfe199c00c802701be18242fb86050bfe27b45248a7d2dbe030452c4a41851e1ef2505c6090bee18142ff96de93872b0425889c714ba216456089c70962293c52e832d05c217dc2ff86670032008404792072db61824148828d051e298c53285850b5e168c538882310560c340708247078e2904c07875d0c1200ac9698379074a1e2c1a689c31416457c41e8a83162260b45124a71aace1e9a532c5e1047e0e44bd6834f128d298e3ad8087031608f42d185e0949f271c2ea85df149e297653e85f70bfe199c00c8021011e0a34bd7837914b928860748a2094c309a4b8f4a5d964e27b459e8b092fe62d0a527c9c7302e27e459389ed167a2c2450f8a7d2122293a4fcc291051a0e649ed49d38712195c01149c393ea274c4fc8537138529062588b1b14c62e545208b0094b30a3452bd7c51fd5282e5058b5d16462a4c51a8a4f81d25112525c6090bee181414685ff051e4dccbdc96de93fb0e1cc1649c782021b641c849499292271a4e1ca0b13c627944fe89f513f21d544e14a458d7e09b4bab4a418f720774420825f27465d9c9f58901120623d44c883b324ce4d64afd4a3d937e242c9d14a3b907a1a5c3f04a3784c601ec0d24a2b907a649a113c1f7044d289e369830c9443211c9c54a0d84ce15042e947e98cae27da3f3c7e9100e1f9a4ffc25b292e165c47d96c512da067c25f49fb8a2e4e724fbc26d13e31afc01149e186020c924eac7890f2a20da4e8d2510855) (q (ReplayFast.packedGroup 6 0x2adc11289a50a0213fc2408fb6934b3cdc27384fd1e4a56ac78c448d956e1234aec8f3709e63ca2246cab306862af45568ad5091a2b5c7ef448d83f606540ac92b5134a227448a85850496090c55b8225157648d460f8ad71f5e12347ed4ad78b8217147304ad5956e3c2a55ecab71e16207c41687a70ed63db47c28abd09ea16141258243156e08940fd8abb15a205748f9803d1d8a52c47aa4ad1913a4ad448a89a5246a4b447bf848d1ea92af62e285c302521354ad44abb8e0a1c1c38492df1f1d2ab62e085c515592ace1218ab704a2207c2e085c5105a074c5594ab7903e17042e2882d069a05a41a980ef15671eac556d4711ed92a963d5947095371e649834a978b26161c6cc4a9597da164c5fd4a8b8e9a210cc994a798a7e29e253ec5b1292529ce415881d0daa1b44533ca430f55297e1a7989c94a71d54b444a4d8b8609fc3a1884f0f8e201441b8a498d521ac438f432587ca0f6c1924a47807e50a2521c7450e7e0a12520c6390c4254b422642eb85d6086404a4a3f8336531a51cc0c127e528d63e38e9694631d6c3d54a2d85c6455a21ec4170879289600c8a7c944721243744a1f81ce2762103c8af040d28062d581ed1401286e30e86b694335e646168c2f0a6e365250bc0692bcd28562c8965a942703043904a0f90e20892503c0b50d1a0b6a500c271266127e69798d1893eb0a4c96e863f043d27b607f802e93d30e5ca0f49e38b8616a49159165106d277e135973693b309ac9a2443daa4a10f24ebc5ff0c7e18f4036802e939b20ac40e87a8938f14ccba749c38c7e199a320c641303925264a489d88037006cc7848e1803663d245fc01b1d3122f600d98d4822b006c08a446d803611b23e5c01b0f9507c600d81f090e3006ca07472d80364f0238fc01b306d1b0e00d98148d43006c944469d80365efa31ac01b2e75183600d96d68c0b006caed45fd8036520a257c01b27c512b600d925e8957006c96343f7803650aa066c01b01990eb600d93028723006c94b435d80364a12190c01b24e10c7e00d91f685ef006c8fa42c7803647e2017c01b005d0a1600d860c81db1c7c2b684da80431f74350401980320d3c01040918b0a647a010c091051a43740108019081603b417b83d107ca0f9c1bc82ef01220c64142828d07220c7c5888b7116e62bec4e68a53108e10143a7872d0e521ee448289012e7223bc93f88f5025a0d849f8823502fa0b1416382ff0d8622fc438803920910c7e1c88019081603b417b83e706f2024427d8501063e1cbc5a4431f86322c7418f867912022e2c93f8f9f094a2d6a113d6c3080903b6010801905ee024411383210722102c1bc831907ce0f441d283f701da283c5338a5302ee0994a2f840314be241448088ef24fe0d847cf8813149a12b494089d681db0c6412f8403120249fc7cf80ed144a286451a8a230f7216643e884fb0cf2129451640ed8632097c201890124fe3e7c48288ef11ea242445a828502ee05540a6815306ba0d845b98b4d15f6273440993f1075a4a0417f82c513ea03b4256886316d6220ca83948687ef286c523815516210e4600c8091051a0d3483b432187ca0bda010c02100320c841cf8ad68643008400c82f701221dac1788291051a27e41f2834d069e285c51f8391219641dc19090dc804300845a1431faade100c5c88269063e281a190c12d0e12185c0aa92211981008600c82f701220a3401083e7069e2bcc86e872f15bd00860488291051a5a3c19080211462157486a4391851a436a010c01908160c6417a89e480330bdc1468021095e0062010c291051a4f6c56b8091051a433401082f706f60e4417b828d140217f21c8c3d913d10086082801980420064047828d11525eba17bc091044e0c6417a8021051a006417b83910646277c20584ab15760fdc509808b07021812255c2270722277c18c82f506460f2454b83dd157a1ee4073832705ee02443a7883b11ca129c55243f7844e0e444ef831905ea0c8c1ed8a3904ba0f2454b81dd07ba2af4073840f0816104419382f707ee181c55685bd02fe21d445e896511c218d455284ab28a22aca303c75b28da15441a987aa87230e4411383dd157a024418c83db147212cc559860711c63e7c2548aa48c0f25b4a28439186320bd457c42f7844e0a3454a809106320bd4010801905ee0c844fc8abb071a0e4425a832313be022c205860580f640721c8c2271576024418c82f5051a2adc192869d0cae102c8ae42f78c1217dc30285ff152a0c8450a409186320bd414688a901220bdc1c885fd064d0bde04888a906320bd41f283d9065604945848319051a5ebc14a8ad707320c6457a82f9167a2d0cbf48a48812322a418c8295044e0a3404897af0c0e2bd41c882f905ee0f9c1f283d1063e270c1908ad693870c641fb8291051a270cb478399138e2c5450d8b23163a29cc52185bd02f25c5c41d9292938f287c5a4884113fa27b24e1ca1715aa2bcc4f1884113f9024601080190122023c190831f152922a638084b78bee22a2257c31f0d3a17f21c8c227051a0a4418c8295152a5a3c5568321142605e417a837908160e64192832315362aec25b826515161d3415a971486430a4414683971c69089e4e1812306320bd4170839108160c944e18321051a0a3c5718227052a2b9a113c397074a0de418c822715e2) (ReplayFast.packedGroup 6 0x1ebc10f88730c2a070c785803d2f6a3e6c159940691371e6444d4ab7a6be03ba552cedd091700ec943414f81de4d7c2458531156e2a94286814f15a2226c3ba84252aca2bdc2e085c50b864b1433595290dea136c0948c4d0c32186c7f44ad18eea10940a7956515ee558c57185c10b8a3b7479b8afb00761c24943876b0ef651c478a8abd8e0260c20a7c775084a17042e28ad11e4a2af457b85330a6e39840a78c5695a31dd42128fd9157b14c42e085c51cc2394c44d8ae489172bfc55b8aa50a1a122c785800d2ad5122e3ba8ab7154a14347f38f791f0a1ddc2454ab79eb6568c0774aa58b8a393c3ba842500ae3dcc57b84df1fb25594ac28f249137015c7b982510b82090c41685c3310a0e942da882782d2074a3bacad11ea913761e482d8891317ec2f98666829f015c7b985c10b861d0cad040ef80ae3dcc2448f0b2b0a03bc7b6814f06f2094412181d7103e17042e2882d15491226762803501de3db40a781a306f2094412181d70b8a2b7c7b384e31b4a226c43d94ef0eea3182077c14f06f2094412184890296073c077448b89ba5daa244c48b0ed63b1478592e309123de43cc94cf1f0a3d5426e84eb2e81122e2e0882d09163de4c5488271e16558cbc74827829e0de4ace448b829e0de412885c10b8a090c24481cf0ab11226762814f056e21cc32680571ee6052c0068ee309163d549648ab70ef23e120a7cae9260e3d3c5748b011eaa2b5c7bc8ad51eb62bfc7718ec5001a12247bf8611104e015c7b984791ec2027c20b80330a621dac3ce8f8509ba102c5828b1f157a180c0a792ce960b105c43985c10e6e26844b98b692c622c3a580caff1dc63b145748f4f16021dac3d2879d001a3e1426e85032e812c069838ae88913015c2448f7295ff015c2428f7295d32ba47b64afd88160ea257dc5c50b863c4257bcfd915ee3edc79b84df2ac63f5257bcfd909ee1384ae38f1895d33d3c57485c10b8a39841d28af5af1214cc2a08c5495e71afcac04af19c1e14ec6234ae98b8217147308e531c9e0e94572c53b18a52b8e3808fa095bf207c2e085c5105a55945524adb8c36543a56bc5c10b8a1e942aa4ad58b8a171cac585ef2b9d2b4602b847d1ee52b2e01282dc8eeb3d9c28687749577246c49d8e8e955b067c01e94731219269628689a529fa52ea54dd59908dd2a5679a8e6894b300f40ae904508512696286925691bf0704049483587ba0ca2418c45f0016629226ec7070e1213747b348278cea19dc7b095951e851376ac78f48891b1c2460f4255a46a00f4a39424b82460c9a02bc255134a123402b824b104d12364d2824b043e3de441882550b8217142ab8aad1f262694125821f1ef213740ca848d1d960ad4a4f448d832a092c7bc8aad1f26185420a89a52aca3e6c12a821f050e137424695a303863e54785960100b200f409788df121e218c0ff80972b063bb2418c2b31575095612a8ad71ed909564d2824b103e20b43d7883509ba1dac10f82931ef221cc5568f550c2a109c48888690cb21b744188255081604944fac32d06560b94186483584962694413c21f1ef22af455d424b906a209c14989a5152a09444168acb06ea1d0c1a983dd0496310c4db8eca904f209c41ac7010b82171cae04827904e3b244d2861f260a26943a18a94904f269454a8743159626942e085c3091a296441a882704a2207c121882d04960d2c1b98f3d13ea0ab4009801d003e4c1c350816e8497269412a82510b821714121824b18862a6c56a94711e52066c7ce4acb869e2692556c9a504aa0944121824b155a2b2c56881d115aa2aec56f8adb1daa3ca40cd834f1f392b7e7bc8abd043d2b6e2e085c528e21e6c56d8f1503463afa56dc19d033e3b2a56ac4dd091a561a55dc4dd091a17042e18aba95a352e44d24acbab4e269255ec2b51d892aee63f8d3d0b1634ea556d47f134913764d285c10b8a2ab427484dd15762af4c5586272b4a3ca255ec9a515762ab426e84e9001a51fc2408efa95772ab427284e9134a0d4c78c4aad934a55945568fab09fe0d4c7924ab79ef2087c559cacb2bf92ab64d295650c4e2ab4ad28f24955b574c4d2c81f104e161454a89a510092a562468a95155a565a54ac5c10b86107c54a85870b1a335a54ac5c30b82107c66885931999269654a8abb1566558c55b850113492ade79b84ff156d2aee27384e5156f11fc7db4ab39faa13f423f8faa955b12342e085c3155a55646614aad8b82170c98f4a95ab66170cb85848d1955227635f884928124dfa2dbc0e90d7e1a5c948448d956e1234ab2889d0b6e575c79484dd1e4916de246825104862274aa383db07d216141258ab7044a035c2e085c50b862ab42db8e8b1d0638946318a950a765242556c48d04a2090c44e954707b60fa42e085c51d2a38b47448c692e9d16de246825104862274aa3834f105a0d241b983d307b616141258ab7044a035c2e085c50b6e171c2c48bef1c4e380473c8e851bc2319413183f11082600c0f280e902fe53ca44ecab7091a0d24ab2834f07d22a6c785821f04a220b41b985c10b863d247b38f4f09d20d646f18ddf0b123782246cab71e163e142468aad0b0a092c1218ab7044a07ec128881f0b82171441685c30aae15540ca876b074a05640e787a9113a52c448a835515a248d4ab087071f552ab62c2824b0486))) (q (ReplayFast.packedGroup 6 0x2bda66cc33907d9333e66c85970b12333a7eec82b103a1eaa7edc7c707d93f6631e984a8f9b1c8c3e64fd5905e093c2964fa190463e827e6cc131a5631f4aee8d249b4b36945824fbd978e4a2a7dbc3bf0ae26442651c59719453ebe1a38f7907d93eae3ff86231f472c6435b4f938d163e4a7d0c68f0ec13e763e9964a948f00fcb1a8a469f3718cc31891589f2b1ac435487609f270ef416c4f9195ca4b4a7c7c3c707d93e3642d8ad6951b1a5c5464b2990b62ca27c4c85b264d3e16006844e9eff2d0c1534f7984e208927b9c74f2be13b2e3f98eca9edb59dc2694f67847e2d644634f6190460ee41b94f5b84fe0fb27aac85b0b8d3d3e3ae8399134d3d264278ad69e870e5c9e44d0b86fa342a79ec5312e113cde41b82ac9e6b0d9c2e34f2989fe2cba792cb2f0a064bd23e6c7cd05093c669ff876305092e1e5e78b871e2b58c45f04f1190762852785c55f23d2155a6f6c7e5289e37b2782c58d1c653bee6558e611cae394c7c48e509ddb161c2c98e369dc7099c5cc4e5b91c22732626c5f91cb5067e6268fff033e40fa76ed4792c4d1c963e587249dab2b94769caa525a53b2e3fe85c68baf086c2eb82829d933b2427f850123013b268be850323213b1627e90a099b73a4c74d8597198d335666d859319a93afe281850123453ace27c84fb09ea46b274cc64108991d863b2876105090b4e17a831907fe0b4c1dd82f704ad3a5e16e8e8f8c020d02344c6890b8d3a2e52183549d0b1a349658a4304153a0e83791a69cb718043b4479790862114736478b8f161e5c2e34e25a212444c27f907c9bbf0eec058894c9b4b0eec12b4af195e2384a6ccc7f10ff6171a69cc7910f46171a28ec51d0b8d34661ff82f716ad1496034852497db00ec5f64cd79ca65c2c6554cd18e3e1ea264ac0c1193d318e0d981bf04ad0c86325832098c3029c06f48918c8e2242626c1a3033642f2621c29304a61c741b58b19050930b64408084983f0ab4438831f04ad306641188190f512fee137921887231c7c1c8451f8a3e112a5f6c6152c192f1e0db81c904ad2ef64388256827704ec0174b958242045c12b450f92d225944a589550a1e1444406822f0ad12e4613881eb04492e3e123824d02912e36190880497171afc9bb4b8985ee491a5c3cbc917ca0dfc5e74b85977e2ef41bf8bc69707594c1aa4b8187f60f541de8861156d2dfe163852e96f70924120822489b7007c26d4b798f9615ea5bac5cb06ea18ec3314b73905216025b8c9510a8d02be05980af15a92dbe37896dc96db1a242374abb8aee2b3a1e2c3c505b9222604f81ff00720324444815892ef1f2c2c048318962647c33540218c2e1f740108da10e7518de1fd86370b8d057609781ff00722aec44c815c8bdb185c33a84190ac61c1c4bb85ed125624fc418446b83e211ac05b4b6b874e216c3d54b69a09e444c0ff907c96cf11ac2be4b65a0a644b417190e496c743b482d82e3229d2d7e6c28d7d0a7236020f9c5970b1232ba0f7c1f303de00ba292c52528452d7611f93d696b70ff40c2825681e703ec07984b896b3058c0b58ab496af09dc07b825696ab513c9cc935096a71874bf24b518a4215b42b785c7001a5e525a7c8530b5e17825a6c5990b891f9e39785990fcd2d2e13d81872e692d2655a830c968f0c045034b4380ce018c12b4b4180aa0adc0cd803501052cf6b2384d692df140c4b790452bed2ce6106825696631d6c2a887aa965f2cbc59890b709fa4292598c4e509ce42ba597d75b21812cb6058825696531d74b434b278f72511a591c6230ffe0bc437b91732fd65b3c3ba83ae942f285c58fcb1f0346067483e4b1fa012067c7fa4a17aede404a006c00d142d2c760069428948f00345234641801a19024eac00d13a92c6e00691d6963300348db4b17801a643a58ac00d30c92c4600694628037003400d4b0d801a4612352c00d0d492c26006953c960b0034b784b01801a63121adc00d06b52bfe006976095f70034c214af7801a606a361c00d0d852ba600696f695cb0034c224713801a1c4a571c00d303d0abe00682ae95bf00349b64ad7801a614256ac00d246d2b460069332956f0034af946ff801a1bfa38ec00d0e3912b600684ac954b0034a3743f7801a0fda46fc00d2819226e00692a890e700349224837801a4b72416c00d24c1207e0069294872300341c84775801a48aa391c00d24b504e600681388b8f003441b4257801a095a2e2c83b2d49170e0ee87b92875170613795ed03a5094660c82511a7a14ec69c42518a821c8a121c71f0f5507f687f835921a9053e42c854d30f103be01c907c80af04ac0fe815c801b053c02b80ef0b8217142aa824304a200340a581d3156d003657f8efb2dda003210fc12511bd03be02b814f01de56e47b64129832a4d7a02bcab7074a2adc0ca876b0eea03bc02b8f73103e20b410f87ab038604a42e197b50c32186c2418fe88b871dd479b84eb0e0e2bfc552412981de2adc416881f043e1eac0e187a9032a1dac2e385c504a2170c439958f09aa134c1b98129004a1c14300935b08de3c2c2e385c501de55743ba8415007a5dac7de8fa31f223e347e68aff05160d6402c8f05066a027c93448738eea015c7b985c10b863f54792861b265e00f428187d71d664cd210fcab7032a1dac3ba80ef103e20b4ab2889b1ef2) (q (ReplayFast.packedGroup 6 0x31bc633544595764e32a01c84f156d4d2e93e8897290142fe42787a890ab58ec85f94028d1321549a546858d0a1a22237d8c708dd50feaa78c52a8771fbca06543595ae3cdaa15c4d522bd50a634583c4a17f58ec85f84ff23b5509e40793eaa6cb1c7c55c4dcf847e128a685cd0b1b9d4cc647e8d0c8bfb1d742fe4c2398464cc23b2c765275930fe61f8c16a3ab34c46878d2b164e31f28d2c5f90be2199a6adcc530a663152620ca431fb930fe578825118820e1c1bd8533187d308e6118d5b0702309266cccd906a931be8d2936518dd469629b98f8a177469485d850323a9508e2ca8593196d4a5601d9294a83f22b41f6540f9b1e58c46b6540d904620643d346038cee180a916c4e5238d340660a8d0106fa34526e4d507245a539261ecd172c6234f260bcc17187a37241c08c52980b330c65f853b180950263609762a80f17cc35b4803a4be200aa01d1af0a0246aa9ffc25d13e54b9600b92e49f2b3e5413f8d9896fb19d45be53679082296a937d0850072416278ec6151e3948264d5920929c93c7678e842c999f1724667463790ae18da51fc4ef147d181e1d286068f07097c3c146c384de1b0a7f3c26526cd3afe27d8ebe92df00f44b740578072015a327c8470c9d377e4218fe696cf098493741f583ea2d9a5abc3ff16ad29e64228a788d5b0bb46ef46a78d5a1a9c5128284906f0a4c41b53fd8c8e171a004c3f300114fce1c39838a7e30974a7853e7806a528a466c25b28690e0e1c188cc8f0716ec3c153e389de531a9b3c5352909468e4219366a2df0514c2b50a784de6062838c551304d0a7615a829c8bfb5b342fe487190e25f8a7efc4f11fbd3ace8538eb320e1425684a850322dd429e8d191a90a02429a84ed09d2136138c8bc5045944a41127efc4f71fbd427626f84f921394686115835498e331c49f14f2989d23ca48d053e58bf200741554c7198e20e1c1c68e3aa7c7346c6a7838b18354f866ea8c5706fa384a0a1c14304ad340e97b9780982f340c60b4a67aa82263492548bd8cbe215c45e8a66987b0e1c1bd8c3ca7af215c3d45297830e512c41792969b9f373c6274d0b9a1630829e0d2c727813816a278e04a783354460d8d3d1a365ac464153bf90824f9a4dac84127ca26d29ddce170a7e38329cfcae516f14e66163852aa08b0eb482253179a26369c14a8dc6a5eb36e414a8dd88d471d343514f25a5ea3c9498b8b2e80db0b1c28b806ca71b2a9458a47df907e1f7c2e8538b8a62314472095dd19514e266c28d6906fe357278ccf190b8d4e16c6f827716862d5c15553778d9e190a9b6c35507aa0d02069c0cb01a600ba611c38706f6308a9aecd7b2dc236029acc43527a14d5e6bd8d810a7e36129a5c7c70b8d4d16b188d9c9727404c5c9914685bf0b7c924533d908e101299cc16b02c600ba99ac53124ee2d7a999c3492fa204c2811c2531e960ac47604b7d8c322df434f4c33a51e408a438c8711aea0e1c619487187120e3461241ef90e207ba998cce3181a0df466f532f9ad25d3c6c053299ad236046be89c71af54c9e36486cb14862732991c7670aa94c8614982a9106f094c41b5311abde4c42391c5f90c021da4391530fa61e360298fc6411f094c46a30949508914c3eb188d68a60f16346cb53059a1e33fc6948d271292349292fd25f188e0e2462d53038b02273a97bcd311a56165c63e52e983e215f25b9c24916e50576274815c863f091405b831ea5c7188c3a352df8c464a82472c0f111c94b7672c8e5325a3165c6554dcf9a420e046e752c9907e4d2a7e0c6151f821962963cc1b1a360df468252c5827205ba961c3bf07da07b495552a9852a3e7a7a1c3391e854a9e298927726114a863898746a52f2becc25828497db2fb48275295807a411a949cd2524be314a3b1c7630c95433e15990ce939f273c0f9970b196d0f1e1f68339078d4a469849404a51b52e43d4528982725ada942c211076e0fb2940c31f05ee0ea2869d0d3201d07be0f783eca4e317bc2fd8746a4db02cc0f8846e9fff3ffc3504a3f806a28fa934c4f72f65499e27b9610a4c3495c2da525f871a0e1c70b525b9a460e24725525787da0d0c7ce524780da07c2922c5710b692bb643c87bd05622bb4bee4603882e180a91bc68b0b8d31c66388c4aa45759c48eb51b990ae1e9c41791b8a4430adc90bd15320ba0b8c87751f99a4e34942998d2aa3ef3544ba78d208a3f003428f825695c730648f48ae2a373215c3d3987b23710fee1fd83b50eea207c1aa51f59ce247beba78e18a3af38348dfd74f1ca546f60c283fd0ece484457d85c7028a45ca8ddd44d1cc146e64118ae2a36f5a3cc26944ca36b51c479e984d2d1d466e8a382b72025465e29891859a265d3c6955173848a14bc2bb84d8a2e320cc43c516b96020d528aece0d2c62394a8acc1870ed14396bd78ad3106e0aa21bbc1910ece0ce41bb48c38c761da2199c2770c1a4c2a14fc33311860a7a860c263174d42f657495c2a16f5bacae150af83ba2aba852c23f049a03f40eb81d30082023a850c0b12c590abe6e697fd055d09562818254a11f4b2c2c150458d1e0a12810c241049e073a80ec61d1f453ffe02281d4983f18fc5a18c1e9fd3210c3c24fe7908a20ec7564fe5a2be314a7efceb321810abe31f82ae8c1b05ac3064af78c3a4a7cbf887fb0fe2) (ReplayFast.packedGroup 6 0x1fa371cc07173a31ac9e68c6c8ccb185430c919287f719ac8d2936514350db662c865718b506360c6836d044e52cc1fd8665090e445c62c869718ba1d0ca354665aa1e5ebc1858879222a1ffcbf88c590cae316c6e58d5a87f706341d7c7ad28d50c9694495e2831b1b8c9df818d064a0ebcacf83c904162e0430f8664864b02a4aa8950f13ce0fec3ba959f29820d5430083031bfe3a7a0c6d3bf031a60bc6198c750c3e5b0419283dd311531d657b8c33031a4fcc9df836d044e31dc196832504fe31d263bc3dd18e930ce0c693010c3e4fcc57b93bf06da089c6198c7598ea314c29f8ccb0d2e31da619c3dd1d3d06369f994b30dc60db40c68e2518653d26255824a9c4b314c60fc4f920f90c96191832d022e0c320c6d3f3296600649df86e306da543c31f8f490c3e1d0c1a480cb1c4a3e743e583ed0eea0634184864281970f6c192822304320844196830723f6032c60f4e2598a616d47124f498c7e52cc00c93bf0dc60db4113950f06aa2bac7ee822b1e9252dc0358067010e356aa5bd4352aaa60f27a4c3db064a0864108832d060e04fc5a180d284570f7455c8f49065a1d5cb28822b17294fce24093bf95ee52cca87887906165f7437191e306da19ac9df87431ea94efe3b5907d06aa082c88c861727c6443c59ecb3d29a54d4e8348fef056a418a371c6e306a64d4c1b6911522321ddc62d53538dc61cea715c21d1c03543c09046e38cd638ac371821d008a0254a878e008dc71b8ca8793f2a5131a5c62c4e2b8dc638ac1b694b32a1e21e418597dd1eab316434b8c5c9c570d4c57583470ed61f5c1ea982915721d5c3ad92d7090a543c43c830b2596413c804911921ea4efc886910f219a00cc39a828b0832027c09a805326a51b8ea8783530dc52bdea878af716472c8c371cfdd29450db658f94b30dc638acbd7950f27e60c2e4f08301079210442078f9329ea5b8c18585c706da3692715c353044e15042a2834708fe52da371c6e3163d37fe42d840f15ae04fc1a046e38dc6089c2a085452966543c6ff83af18ea38ac7aa8e9a9c5719342a085452a1e54b434b8e2b2fba0f244e093f29eab0fa41ea93f32dd60b726ffc3531bfe193411385410a76543c5758fdd2bc6393c72a952d0eb63d5470641d990f207644f083c9138107660ec9288a7e721e485bc21d0243011485b816f022e048409c52899866109c48a92892231388e18088789bff052c37182270a8214ec13394b315721d0c3ad91650b0a08841ee83d5180a388c6ff81dd27e51b8e3718de4aaab216c66c4f8d87ba2d861968f8d06451b8e5b086e2a96f4464ab191090c362454944c98f296e43d25b0c61d15721d643ad9771044e150429d950f16c21aa41c8519587920b5a8bfc6971ce140a63ff83ee9f1b04641864b71922a1ddc5b84227844e51aa74fc12306593806090811725113796a878af6844f089c62b4dcb8f5a5ebc52f953c844f089c3d68353142d1cee1a987ac8bfb5bac0b7801f0bfa0ab2113c22718ad1b8e8d28a1a844f089ca5991a52bca286c73686970dc60e1c1c0873b29e2372a371c2272bca39b434b91a514361934a598de50eb653c473686970f56216c8149195034239b47298e1309e61b8a6f2d5551ca5372e3ad8aeb1fba1eac7c6885b1c72372c34b9241068e067a39dc381070e37940cf835315d63f74578885b15ae1cea6f2cc670d2e3a5429b8e9e9997465427b917e844f315c55c875d0eb61d64411874318ce199c30e982907d20f541ee8585187e2bc442582270296285a39dcde10a6e3792113c73b180a089c700473b8a6e332c1138e028e6b1cec2f38734aac74424b2f91189f1b38f47c68de6942b1a5c41e8a14aac355846084a85862e5182370c69704ce21142cb8a852d164b244b58779101e1b82ab0c5411a2d55660549551860a5bcaaa7cce918f2615467355418eb62862910d2210f7954f68f89651010d54b68ef94c7920e2664a6353bf89c213ec88792d720f9269688589a5221d1b8e371880f277d549691891f10a4e14a43239650aa3b1d6caab550f87f20ffc191550590ae5ebc95f97b7062e4c82a7ec75d2aad53aebd792bf29d553e60918aeca9e7187c4e154f1a046187c3c987872dba199c2e3863f0fd65f72a75c85b2f6e0c5499054c78d2e1b920c7c38f054e5184154818f309552ee3609750a92b216ca4a54b58c425f92a59cc131a5615046924a7194e2404aa51d1a50c3a1adc333863b1b31527e07b96a0982b308460e8c1b182a304434b826d0d7e5d12a4ac85706593826380832c95f33824729432395f20c8a7efcfdf1d65521e9049130a80f1804a0354859c2e195c70a54839c32384c2c48e109cd7394c5088e0c9c1319e47064e078b0e164c7354e05adde5e726b3d829064355a41904a2b9206264448088f51ace38245158e0727723a82515c69714563812704ce0927723a926b3cd972772359a665cccb0a6e3022a3fc5f925c2289aa39d4db2f6257eaa38d127223e138488e4c699d2a31a4744546f909220f474a5463861a1b64b8c545f8436084c12b4c1786f2172c60b4fa18fde2ada794c82f10421e9a792c2190422095a0a1c82b1f4104fe09f81428c971b2c3254b2f9e4a2cbc2808f28a8bb2164bd354558eba1e9aa27c82f10421ea2637cce51b0a195c6c147eb8c462c643f586b698cf)))) (q (q (ReplayFast.packedGroup 6 0xc2460a84b5270a191c60e4c1586b2506c5fdd6ed187e4d5c1ac808317f60614966832d0646303415191ed2dda30fc18081890dc646ea5fdd6ed187e4d5c04192b72a1e5bb41ac8323181a0c1c61f8bfb0602308460a4bfb97f63982610c123031130561ac8323181a0c04b76818923e230fc0419591055a191ca258e6086b30064b76950f01064adc13c925d03ae060c1ac8c0d172a47c47bf9651062a0c243238c15183b3664bf84c15987e4cd40c48fff0156303e91384b8981b5bb4bd74bb78c7e4e147044b67a1d2415c1719140964712b45b049a5b07a032a16ac2d506190d6618b82a72f5d092e5768347049507f686689a521e9020e0418ce506b207f461f4a8d8db2489c080980c87f731bc8c640d386b2020c06983fb10ae5eb495f8ad7151a2c8c6114a8d896a2a32591c35907f6555c3ac88572f5a4afc56b87ad0e86034c36e8083062e0f6c1548ccb07921d4e5358cef14da31e467a8ce10ea62d9a1fdc0d3096a020c1fd8871151b637481243fb81a612d4041831731ba40941fd89b1984e0e346c243fbb1ba33bc6068bab176e33cc66e963701ce4d0a069c3590106034caa09556875f213ca1a8b6086b30d6437b861d0106282c1fd435983fa020c38083590c42199c31f80cb19c90d660fe8a8d095207f454681230e0219ac041864d075e26c406591110c7e0d62546c08331ba404a1acc38701960d646b449b199de33c4673826726f51b86677954f19e10ebe6178c311852212435f86e9270e26721acc85b062a236c3ae96a906921eaa14dd44504ad07f6041935c81a73644041c08308fe1b841d780d303fa1eb461f874305364444a02822b06920d4c9ed8a17181e3074610869722d20d648bb429b9d3e07f604180d303fa08ac240940483fb020c310864d0dc20ebc0698f69019607f48889405051e0a6c57591a50cce42849b28ab710b60cb423e84a9182a26c49ed83391f5d26c6b2792c71a162a34680429b851e31d20fec4810105032e53891108107034c04180cb0dc21eb43a187270d2230fc6098d2b1a6234941338e908197034c1d786e101063da4591408381a6020c11594051d3e020c11580d3280a034c041863f0dc20ebc7b480cb0e8a199a065c28d216e032a041c0d3075e4444809911f229243540298619006e29c44d896f9121e2464082920311020c9c04182f5142e0a6c1a381fc86eb1d841ba4d5bac8e1124af7864506e92ace8e9903f234e2acc8b44ccba2b6356c665901e8dc3034c888880301a644446ff8c3f075e0f741ed86e09d3f048c74f46e19a5a304c6958d2f1a621b8463e4e9f875e034c61f832d07b60f74712cd2d176234ac97b938f1a6137fe1d7866a98db1864b224c678db2319a1d7c3af0e02555c3ae875901a631b4154831721224442636c3af0e0237fc06995570eba444463683db212137fe38080d3075e30fcaab875d22223da484883db090a04847e64dcb8eb6113a6adc2b3056240f2665c2b70562459a371c4b52b22129c22643af81a61b8c11583af0df6501261fd19b22210ebe1d780d3100644421d7c0d3062e0f241ed80b9096a44441ee84a7075e30fc63bcd2b19f2343c698992b18f930fe1c68a9120251b8e06986e3187e31ae1ed8c6b18db2e4c25a8bb118fa030482c4c6b862e1bdcc2484dd2809319e080830c8dc71b8c0698c3f8e022e4c40197828dc70f6c069911114e212141ee86e2980f31f45d88d2b1a62516469146e3a5ee4512069c0d328d517f65f080c119610f1e9a98fed056e0ac483243af9736300c62b8c5128b23172115c30106460f2416c93e505ad089e180838f172906361ee86e28313488443c4141ab220a9a069c18901a60504aab875b0eba0944a828c3e8313034c51281890e7e1d141d681412aae4afc3ad875d0e3e0944bd78b950df621e423b868e83131eb40a0c70101a5045e79b80130bfa083c10b8b4281a751ac1d78117257e301ca59818d2f5e0504bdb832d13c20c8c150874300320d24098824503120f1c069922109063de20a0d4b3022e06346038a172f5e0ebc3a192bf0032089c5ca91f104561d6ca9e9525010e1ebcbf8824500ce050442d9221065a034c1a48f8e845730fc1ed94eb04551b8e1e483db0dc5301e1a983ae972b0c04b0346e38822103c3718af7803a07e45a143af822e0eba371c2ad255a3cda185c01330ed092e603877b2f9a406a08bc66b06162bdc11394b3022e187c3a194f32fba1b8c41289e72bc6199c34b863d18ce021c126830d04951b8ea8780190e7e187c7a487748457314c29986e2822f543c5758fdd1c560d5474f885b07b60f2456b83251602045c052801701bd032e1aa8fdd15d618fc11580cb296e018c0339591172a0edc94283259bfe216c38e430b98d62bdc11394b32a1e0c2cbee8c6d06a61d0c50b832498db52cc113818d18d6543c57b8c6d0ed62bac7ee8489234a4cac6038347076a37fc50b92cb188e462c2484c6d851e543c6368c758f2631d43ba8ab70d0e290a63ac6212472514a636c62118da0ed48d2923905b931b631095a506a931ae6358af7031a52cc576863f18da187c3334c6d801e1ef40d18a2d09ee314a635caf7296618844e18aec98675aa446d4c07aa1e0c2c6038feb2016406c803803b24cd301e158928f219649a486e4a2da0c228b48794b9da02a0ac486b4b81806e) (q (ReplayFast.packedGroup 6 0x2bb40d18c12826f444443c90c7265642846298257163e04dcbe58b0c982b187c3ba866707924ab2559ca171fc9089e00c8a8f0032033c11393df182a5014b7681891565305600c822704f61bc461492b716b620cc60a4c29803256ec23e80190966033c11380190de25bb495b827b16b62e540ea97af183a56ec110885f2a1e04e49ef8327060a3e4463e8d2f1762349c69280c106a641b429a906a983b12c400c4c15adda089c00c86f1256e09ec5ad8b9522225ebc607d3df156734bc69385351a49089e00c8227151f144c37d887389660cb2291cbb1018231f2289c4832b75089eb7680cf044e06241ac9404844f5bb41138019222230fc25984b1065a0c9c20795bb06022d3c23e8ab309bb34b434b8d30844f089c1accd251826150c6974227adda5ebc113970c82cf148c76940cf803202d6b98812309620cb2055d84d1ab5020ebd783010311006604181d5016a1cec04180cf259a00640c3930901564612067c0ab019e0cb2055c08303aa05a404180b503aa1cec1ee808304f202ac3488019254e34bc69592f718fa34c469282611c51033e37d80ab8106092c04181d5016a1cec055808302ce0cb49668187030a075405a8019261221ca055c01919ca1374041927900324a440418279015649e400c8359151e033c7ff43598106075405a835906a612b2055c4dd010649e400c929102ce0c9c26e808324f21bc40ea94330156144c503c6d9274e489a289c16709711376041827903ae05c493c925d003207540a592b709ba33bc6798c7919be33ac42282610e9e14e42898315140e3e4cbcf85d3269e33b2289c5390e9e211463c814b17565a54bcf896919da252c28984bb181e0f3c3e3908e981f31e413082c1029633d42cb94390792338226ec08324f249740b380b5176e00640ea84dd062a303c1e796e305b231345684c0f8106075400c80b502ce49e426e84a90106075400c816724f20d4c6078d4f190a354c69b8d5504c21afc34b85971a0d303e05a8359095913761ee8353261212b46a78c851aa62ee49e68d54895b63cc888416782ce02d400c84ad181e555c3ad84dc981f12b400c8ce502ce0064bbc9404895b02d404181d50e7612b25c5c52509452bce1a981d4895b12b41918301016a020c00c81d5068e38d4bbc8873a2225f7c1a9974f31e6347a256c08304f2006418b92a724ba33945db92b71efe31ac0b3c4a70106075437884b510e602d40b3821d2aae1d6425a94330156643459141678106075410e808303aa1bc425a887301720064ac886f302ce0c8c186984d095a26969849184895b061ca26984b0559059e13c92a71a5634bc5d88d2332425a5205ac0b501062edc60e40b5816a020c00c8167259a061c25684dd99ca47e4a0244ad8246059e05a87012dda020c378832d064e09e492e81d7030660f4606830c816b0a3c0418bb70de20754607808904ee12b426e8167095e02d44d244dd81064adc5db8c0f04ee305461787012dda3034378808903aa0a3c63a8c290c4213740418bb7181e09dc60a870109121bc404481d5095a4b340c0864d00322e2c61884910b0a2bca614c083256e2edc6078277182a30bc38096ed181a02240ea86f1051e30a463ac4a3016a1832614c7010912303c04181d5259a060460a8c312b4a30a2618d2cb08e6564c969949a98530064326870109ba30a45c5cd4d1906346c5c58d3498531c0404181d5181e1bc413b8089176e12b424885850c9a006457944dd981e1c048d2831509b92bce6918d2d15e631f2607cc150e025bb404181d5176e1bc400c92b7065a21cc1938279060a30bc614862118620f341108c0e9863339425c84a325960f3c7124c29a34a0a3c38f835316d530563808083030e49e4966832c976f090412781d69647208c3ab904490e70a3c02280a929920bdc4394ad188223e4c2e346f1847e4d321acc0192611092e0b481d48033006404181d50e760d6200cc3592a1e0064348861d0dee53c48d2866715d6500caad401981060064a8792b7176e020c0ea801906b21bc40b4824a934b088499284908de31bc425a8c0d16c1092e125808306b20064191830315a212d404492cd04ee12240c3818103aa052c0b5835305a64b4c575947518511bc6191832d214a1bc2125c08303aa533c041950f03aa0d6400c89a515a24b340c38181096a12248d280cb0ed60766bee834706a6092c96990c703b12b4600c8e08934b0c8c02289a5096a022413b80f7181a2c8a4d2c323065a429404a86f18de20c3200cc3592a1e020c95b827924ba216c00c92bf15a25eba00cc08303aa533c041950f04f249e460e81d524ba075c0c189a5307a00641e6821d044230546c08d7b0a6635f260acaed181f4b2c2484019aa1e307460a8c0f003130be31e8f84981f12d432684a91b0632246c08d7b30aa35e200cd50f06b2020c92e827903ae060cc1e824d00321c041938c0d181e0c32614cd83191236046bf8c2190925e7a60ec6f70dda528a60ac08304f2075c0c1925d307a305425a831529f2469426e4c15810609e40eb818324ba60f40ea824d06b2006460a8aed286602ac1a98aeb1fba1a3c18688bd064d305604183590032543c3808327181f09e40eb818310b649e40ea92b70c1a0d4c05a8aeb263e303a606cfdd0c3e5b725fdd74f1cdd0d6604192b72a1e0d641918c0d17f6) (ReplayFast.packedGroup 6 0x3dce8a8983f22413d268ed91ab09d64722782d03b2056139c81a4cdd9a020caa210c4211e0a13f466e4f05884248b48d44ec9861a0caa4cfc99f2e3d3b162c48e509d53314c692807b17b9169ec8a85a7235a137c8e54e9f8cae1b9268acd151a0b099cc94441d9a0a306c6a68d1b02ee1072748cf051c791efe23a87be9cb75fdc73c4e29a8c20aa47bf86430c8e091412394450a5d3896935982a9c1309ac9354dff828a5cfa6e5d01b22aa0ad486e4d7789fa13948a1499f933e1b926b0c77720b9356e1d2935e8193530c0648d55813e439a6a7c823105620bc78c4d37872e4d7a680cc6723e2489a66ec4e7233131869c08f9e981f3fac15b905c980f536434f4beb856e4532565c20f1b9925ee2538448831b431408bd315216a13ac85540d3831a0f9c069831d12f6301c08b85310aa62faa0c6c6fb03191d4e66180c117dd06360c68c0701a600642a985311a6d0f0e05883c4864b1a2c1e18acb160106360698195180e1dac0c6897b08020e4c47889170e02006429884b5144a0f6c36e855307ba0f243a98279062e0fe42a8932710ae449460787a918321d5c19281b3217a4b5c582800f0f7a00dc5168b6709d610b2192c3c907f22d741928354981f034c60380190a620f6c4bd855307ba0f2439391d497d70f9466e418d8df61c04bd78c0701a6045c2a985312f06301c069831d003209e418b83f90e022facbd786f3031a0f3460781b3160a31820c6c7012f5e034c18e870117d6065425a86dd0a460632607c0190aa209e41fc81cf0302303c5688c6190f23392607c7570f12303a5f5c2ef17d6087451280d317d631d496c4beb81a6301c38080190aa6543cbd78d0118c22faa680d19700312fae25a8c850e022faa607cc0f1a492fae0698c070032154c298950f10ae483c512932707ba0f245f5916a98d72ad41914c07980e034c0b48d00980f301c6a784b118d5354e59791d698d7045c6358832831b41a48338fef20c6185401b80530c6606326a7c97b180e045c29884b12f05301e1ee84b10e02301c18e81170a625ebc66e4c07896225ec25384b5180d28e61358a388bfb0fec9ee85fc980f301c291c52319c9340606981d50a6234042588d3792f6461268fc3230de60c32685cd131a6234aca488bb09a03034c13c84b12ec9318602284b5063a3184a198117014a318a679c5930b0e3aa257dc18715f533c67d0937899cf20fc557437f9ae236741bf8d608ec31d849d84cdf9a2634bc67f8d3118fa3dcc6924cdd9a264bdcac44ccb87da0d1c7ce4c9585ee4b62596c0ad1659321600b962098eb036c06882f698d7591c2aa4c4d836630fe574943298631d6cb324c29889e3e1400e81f881a712c40694b178a322c5a60ed20d249130563ac8dca981f4b4cb384bff8fde2752364ca250d921b2c72d4bf787920f741ed91d487f732545e740d381a61c041fd89b7af5e4612069c31d01a60f241ee89b707b61c0442b83fb1e162fae39397af23a92e7e6bb96311b3d2c8e3ac8b228cb73fec2819040885f196c2174b97848a091c9234b1f9d92426c76290a2961b532491b959e936f2c3418e8b1f136e591c2ae8116963f0fec2af9110961b157c069431f849a0c7a57acd512c623482547c12f27cd2a06671974f19dd29c612e8b9e930709ac1308b968cb748f454043fb8a62045e08b870100320c4c18e83fb1306196c4198803030a47b40eb827b23365e1a4c1d1110cb71c0408b801906260fec0c7829304a6196c95b86f11cc209ec5ad8f7e8cb71c0408b801906260fec0c7970c87f7215cbd692bf15ae4c821acc31328c106364c1865a822f1c0400c831d022e5ebc258870110ae1ebc3ad91f92309045e00c831d0e02045c0c68a71256e1bc413d8b5b1065063688897af181e0d6208bc019063a0fec547811704960632559c31d1065045e00c831d0626045a547c3fb14e300644d8c31d10050fee38091112f5e5de2113cd2b1a2631f4694858b142107f657284d2816b2fac05a8bf50a6a2ffa0ecce13071239ba0c6ca712f0d045e419838f1cc1033e57a943e816b14fc2998bf68107007c57b4019983a045c06780b503aa0064add827b0de2543c09c92b716b6020c2d18ce52a1e0634bd740cf983a033c08bc32d09660062067cc1d016a006442f8083096635ecc6e80cf0f5e1d6c08b90252336339208bcc270a6e35f2067c0832d760fec4d88ce4816b2accb7680190e023034add840f0106543c3268b4f094a168c60a94990e921d746c38d7f1b0635e46ae85bb0f6e20f435f83f52449020e0418a8f0031020e041822703aa02d439d4083844e02d43d680cf022e0c8c0418353026d045e60e80cf044e02d43d68353022e04de50b8c12822f02d4113808329d60c9a05ac2270032045cc8f847d044e045c00c860b0032045c38081d5176e0d4c9ef848925ae1bc495b827b16b6075c0c1983d185e0d1c09b811703aa0064380835327be122496b80b51a4a13748cf40b58032089c08b80b50e0212248d286f1256e09ec5ad81d7030660f45db81d502724f7c3b581d914e104de88890c703f9045e00c822710b2045c23e95bb2e0a382208bc019022e04da559c019026f1c04439411780321c0424491a5044e3034b9895bb081e543c42c8a7d0b5e168c60a949915d61d643ad875d09a604dc55996eb0792045c16e87bd280a))) (q (ReplayFast.packedGroup 6 0xccca878119010a00b42548277309a0ebc14685310c5233442aa962f190d334642789cd1832334440284730d1d321e1ee91711cb50ebe63181db029614c423e956922ca0f741a393c9134e1554bc7829b107245c46438d808667543c08c808518c606cc01684b5075e37cc6b6866b234a22a42a8955b095209dcc4d80f5153627241994a9b8b6a2a6a6b6c0852a1e046463183af005a076c0a58d6c9be700b41d7950f0232021463181db0296533c6b6d7af19cf34c46958c7d25ee339a5c0d647241e15521d7c4b507ba09fc5b04085805a09dc0e781832ffa12d404283af234a60f43768f8d2ab50ebe0168277039e061c042976503060604bfe8119096a273460c83af09065fc4a03965108fe4b4c1868b61165e0f2418fcdf31af502160168277039e061c0c084b50a62021424492d32a1e373461797652ffa0654082835526da0d041dc83c9198a1a942da97ab165e2e046b6408584ee5d943b581cf030e060c0c08dcd2ffa065425a8105139a30641d78f3531be47c42fd8f8925a60fb466285b5010a2a046b6831f22262fac9578ffc810b21e490b87bd056e021279ac4b504ee073cbb289cd03025ff4a878b6110b60f248b54df39b6637cc72a936f1cb10ebea8783dd075d2e063de800f16ca01545c04d8fa42e1ef49678b64998b1f4c6624d6d9b1e5d3c6b64d539aa632c2042d2170f7a2d9461680852a19396e9c4930e9aa75d3c64f4c87ae9e321c6b68595155d249690b87bd16ca2494a5f4cc5a93611cc2c14b57809618d2016c4b300591ff666b8af8805b06e41d0832316ae09dc08c8397074a543c0e28531069e00b46628305077642841f685f90c021ff4765847d0ed20a6c70291d6998b09dc1d084b5005a0e5ca87926107aa09fc3f987fd16c23cdc00f85a915ed00b61a783a118620e5c1d281c506f214c40168b95096a21fc8eb978323365f2243fd3712f0500b61a781b907420c8c5ab8c3102320e94a8781c506f214c479a802d06121a4429884b510fe0fb4a0384a908fe59a45978cc51cb6383243fc7fb04ee14c42aa847f0536354a016c691069e0de425a830d18ce11fc13f8f5b280e495cb348b2f005a21fc9b84f35838a0d3c1d08c31074a0de42988f35281e12d463791552f8e453279ac531096a051490b4e3b86123cd24a4cd631af635746be89491afd14be6a7852e90ff590472d97768bff060cc6c844f0bfe18d2042c87f01092e0601b949d170136ae8cc8d2a8e1f384c7238db5196239948d48e708c9338ec71c8e1d1b561c3c8d1406b80d61924254844c953712d42548491234a640a437d39d061a319cb8347eb8c3621ba0a2d19b2f0502ce0a280b28aeb208c40c87ea816702cc2ba8a9a9d1f0ed47479696a35303c43c147c1996239b47328e131bee1f04a2d51a788160c8a8cfcc2d22a6185c8aa4c2d8c2618448ab4925985a24928ced49b25960b743e7857aa3374664b189484a33339bc8c6c6571cd946065088e18a2ef1b7cb364ee395823b8a5ebcac122ee098c5eb4149849a05244f64a7184b629c28bbcac11dc6312a7d1c83f0ba5328e65194769cb758c472d4d619ac24182771c26b1dc53c46a878fa29a7734ec5d94d41814a040a69dcc7f1a82350c7888d3aa2e70bc48b4c6fb2ae1459eaef8c009cfb16e42de85bf1cf93bb6b188eeca2b7137c841513b8f725b92321c2a90c864ab49fe4f49b182421a2d3c5a71e91435e11f824d16b2074a800c48308ea15f27f3cbeb20292e3e1868b8f16910abe9d782ae8b6f20f42db441f908e107a7efc5311fbd3b761c58fe69bbf17246ef4c318e025962344c85918610b561fc868881f303e416a413b852204ea742c3992665322e1478e8480db004c0364a8b8b7a2a2a4f1c84f13c5310e12e93b695c7208c8b94aada89e2b8a157d021055d17b627385ec949b0a4462146b389f22ab22a1c5a91499107e2a19656867b0de476e431f9916107c64642a58d661aac19e82a5063d0dd64c78734863f0c7c1ba48bf8b2e363a152c2a5117d3f36122824d1f99063680082b70319435604e94c325820b22863d5510b8d43168f59180a17b0c7c1b950b789ee5ef2192c3250b8d260e13389829a9f206c6a75039ad2a195c9b14f059e0a40e285acab5065542ae2808888816f07a405b4cad8bf62dcc9cf453b996232b429d8c02a14b017c45548e5a3e2489c47250a3a172474427791c2a137085c847c20f113541b62ee8860a0d73dbc0ff8f068537146c28c829aa0d35bacb8e9398a0cf395432b8e56a0cb005c020942a881b1034430506381060aaa5cbd68f262115fe2d18b970afd410682084eb206d370e4078d068707379c7568dc30cae0e0a751c755283933ce6798eaf0b1a3a8a66dc2610ba5335666d8cd50b2a1664757503f90861b9a7f2cfe51c313b167628e58a07b07dc2da4fe59c263f9464f503bac6216542c98ca68e1f1c3c4ce48e5a8c20a9c321806309450a5614a88e49bbf377c41f88491d611b6e36d85c693db03ec4f65025827e2c0280fcb932f0533ee36086bf19f53ffe89d84eb22953fb688190cb056a401a36dc8370db53f965518de89f9b02dc1634faf956e4a7a7cec51703f93dceb4f857c9aef3dcc6bb8f9c9f43396465585911ca13e3e57292d68b4f47347c744218842169a7ced841224d3e3e8ce84e7235d2f2661d807b1791) (q (ReplayFast.packedGroup 6 0x19042274a9b869a0de401682772942621c4d289c9896a39848cd91468c1b183473080b1233642ea306d77b2f011386270902a875f00540fc42a598723fa209dd4b1251903d60bf8ea280d70fc442596c8805b09dc016812500d60ebc09d402d854a06cc09d855115ee00b4188831b13ca049409184a9023201ac2988277139222a4c4d88db01ea05ac30682e505e20f9c8c2846b20462a6c63149c9854a052c09d8af7005a0c4418d89e5024a04640358531032a12d408289c92f5e408c15382a918c6013432381db134e2db45cb8c21157e508c5578d529843384c1bd8dd4972f37441bd8e0c96db442488a861524a640224e4c02d0636465a152c13b005a0c4418d89e5024a01ac13b930b1b9a40840c08f7f0a6212d415284890f325c92152d7af0636461209dcaf7005a0c4418d89e5024a048c254811900d609dc51285552eca061c5b683fd248202ac4928b5b242227240fb816b1bfe15bc09d849105d20a925b6c02d063620cc25a866b005a0c4418d89e500d614c45b6919b22292db6016831106362794298978295ef0494035827715ee2db41d7c3af2ff92db657b802d024a01ac25a8b6d0912533c3cc930b03025c925b6c125005a0c4418d89e504ee01ac8cb97af20463dfc1548dcd0bde569257bc02d06220c6c4f2812500d609dc2aa97652c5e01ac13b97652b4a17bc25a866b0a620aa4bd788332f0501ae1d2806a8c93112c6e284488707027c22f406b869e01aa0e2cb6d2d7101ae259806a81b331f465a8657196501ae035802d063612d433583790a6204640a28f75161101ae1a1802d05e2073401680d906220c6c4f28a25038a12a425a83790a6201ac1cb82a707ce0f441c1804b03e216d42488dff165e01b21c1c4b50cd611f443f8cd515ee5ab481d978326e6372c3ee838280d7073413b802d06220c6c4f28555049206e425a806b01ea0e5c71483e720d901ae25a806b005a0c4418d89e50aaa12a40e285171c0a01b60588d2480d7004c0e68277005a0c4418d81b9038a481c2f7806b01ea231c154406b88fa00b40e6831113ca12a425a866b06f214c421a806b172e0f9c43f8cd52d5a2bdc81d978300da19248c6961d16af4a6499e4af7896a19ac692854326e62b3e3ee8dca94cb394c72a8cab18423942505c4d706a928168338d24936f21e490b82b315cd00b6092802c9283338c6748cef19d63384676826d1f892496b379240810b02142ca8593191d00b6091802c8fd31fdc3f68ace878b250491740b19c1a394c72b8e550fd23902042cd9f0b323232036cde71bc2166464d402d896a01b401685530cd500b60368085023212d401681b3064a1e343cf80b107f22492058d50f06464694631830501620f142e34325896a19aa016c06d010a00b413b97650f321e343cf84b5204212a4192831515a2250eb7d96dc864b09dc81097fd06460c14192835480db12cc03645ff877607e22a1ce2d2e9e3a52036c06d2a1e021408c85430bfe318c0589551285227522ffc06d04ee150c01697fd039e12a40428b950f121544a8795ef0bfe0c5456883c92dc517fea87828f06460c144ea89350d16290a2a1c06d2a1e021408c85ff0366318c2a1892584ee0c546d2454384ee543c09c80b1051e0eec0fc854307d917fe01680850a6209dcbfe81cf030217fc18a8e8f06a917fe13b97fd172a26da036d50f010a046401682772eca155409c8c630bfe0c5418080b1051e0eec1f681f90c1a16a4036919c8bff543c2ff46db9c2a5d3c73645ff83663692042c4b3010911565ab81ce866740941aa428d8526094c58c86da810b12d4042828d0f3219aa146c085096a0a34814950f0f2a1e247d5428d810a543c08c802d051a318c25481950a62569c19981db02961c9c67284551af636046448d870b322c9c34e903d1ac511560ca85310666339425a87d71af636046c18c891af2615413085951092299463799290d3a250c92c89650aa216a401d924312aa35f46bf84550acd0cce892810503121ef48e2800e851b02140168277039e5d9408c950f066617fc3b5819523c644945028a0b05191a767f39112851b0ccc025869d032a09dcbb2876b23c6449450281cf030e060c6e697fd08d60a344924a058312363a2ffc187009617fa199c277039e061c0c0952b1b9a5ff40ca810508fa11c4254857d2bde0a341998925924a5ebc7bf83152651249667a8ce919de31e46758a0519d90cce0c489251a6234946958c7d140a34a2146c2770e865d92042d50f0232021463184b506660a3433589c315ee18fc3c6950f005a09dc6438ccb062a0f248314ccba5f24b0c3524c8783ee0fb41a383152792236a57bc4b50cd618fca87811904ee04e41ee92f90d4a1f1c3e48af7055a0ebe1a392ec851b02140a5802d096a0ebc23f828d0906501c23a8c870aa2306496b96771aee39447298cab1caa51bcbcf4c878aaa0ccc25a83af051a01acbf88483010a11fc08c802d04ee321c18a962f0551321ea878c630aaa14c4191906d06120a6c8de8ccb1aee20cc4e78af8851b02141d7847f2a1e00b4298828d0aa2213c4e68f8f09060f746bb91d6851b0ebc19984b509521554146950f0d621aa46a786db8ff61fc46cc83090db524960c48924875f12d41d7950f0232021463181db029600b467381891b0e35ec6c08d83191220f42c98aae875f) (ReplayFast.packedGroup 6 0xa2ca8c50c5a2f243148c85179a2f2461c275917ca2f347ac2739178a36f215c3d551af85c2543a68fcd1f0659407627f803d2801198e30e97f1203a198a8d6ce771ce61a5c6c24f55805a12d47aa8c26a3570c34172832ca35300b4c4444e389c663ea89dd13b0fa1467627197c2a3330c0c8d35171a496027ca62516b944a0fdc350501d8f3e1e3480e50cfa19e44226b0c3052ef9345612282491b49304601684b51a2a3042660cd6120b123060f884d8852f1c241458297118223b46604d1d90b60fe44e68b290665345668e8d151a35456e01684d909a64bac04794a0a23b1dacb7643679046206c41b8366a18f216c1ce9746a17f1c1cadf50bb908e0e24b2146eb82f2096c2c78d1902aa1baa85bd2bf2f5a50d2090cc4d0241427e173822aa13b0c345a4823f049a36fa84cc3dd0751423e11f824d03a52d3e2fd85f9169e17842d187d4a0db48d41bac3751229419e02f9063808648fa81fc79b0cd51ace09686b2a07b14c400c503b824a5fb2814c04103865c72040c0550101408609197a4989b06fc62648cf919e57ea7ffc75d217d05860168161190931360168c4c9fd31bdcbc94fe7ab9a1eb27eac12522e53e3601f96352476046c56f4f19807e58d4ae180a515aa4a2a557cf19155d3cd63dc93489ddb4d7c0694ec981a60caa757c1612c093a8e36097689d232b042034e8f85ce3b224ebc24703ce275a07cc3eb01f137fe31089c2823f00fc08f8ade93b74a54216432989560ca228ed22718ce1b6428e939c89b7136c12b47c3a9564bac3e1880492bf257c216498d931a276a6f9cc191009379e05592109ba7530c4c694dc971709345c54d3b9a7633a2681c60d22e6340a6c7c52d0a52206c41185811629340e30686fb0bde006404984751b1e12e46818279064e489ca7397ed030e36fe02081d29b1f1834289941a9a071834a0d4b7782ce095a3b2d11316ee4532361c3c903f11ab635f86c11b7d1896c74877d0ef64552306c1250032363c092802d0d861894311861d0be617bc24186b108ea12cc306832301ee0c8c1cc8947281a0de468186ad055a54f400f87651b434b4c21046ad861a4dc435693028c1b12cc2548d8f0d861bec31286230c3a0de401683a9069a0d0c8db860c9b3f4b7473546c38d86371436183e9096636842418d9f04e2189431185f306f237840f681e709b2374a6f0c34d0449374e2108d6c9b8b049400c4da182461b0a6cfc6c31b1f04946bfc40b003135d6415990b09451b0e37d86c3065935b67358ec51ca51b0e20586fb064e506c2438483003217dc36185c119351b0e13983f9211e022e02086c30115353e36091e5207e3aba361c1af0d85138e27184f922b5138e88e84e320fd34660ef93688a4f149c7ea85c70ada4e32400c4b5012508dec8f855310021eb20d6c96b046a4df20ccd467035a08d41178237033114e629c969499e700b49ae4ceb8c6617b2673d453218d338e84c93a28133053404c4acdae862b3266ac2ed2b692dfe3ad8b7e99a30b8400c441da58e1072665d1fd021d326e04980188dfb1e8437e866a991f2f940608cb4991b07349af408f802e007c047410380b6040a3b1c5170ec505261238148990f0fd41f88dc68b6f09742db436786ce0aa263ccd291a4a163c63e4c3984b616da5cfc22b17252db663d93311a412d5e72380f11b691cd63ee87351b4248a257ec37906862bf41ca84a9005a12cc8da84b509660514016855f228d2bf60168afc959705148a344c79276131a562c68b05b52a6e3ee8e58952f360433c8d6894cb2034b5f4a03805a157a4e4d3451ae925de5b2921728161ef2454c75b2a99215656297f112ed1e1659785d522bd136e28d8ed2864320148b2832088a3136c22847819ba631540bf8c3a8ecb033c8ae45438a42191438d87688a3f58a432e406d87ca0c8a016c06d005a11561f2950e84ef12bc0e9406d824a00b413b806d07ca0062036c4b5306201b213bc4b500da19ac244802d04ee1e943cc8acb0232318c12b818116b60f4cb4040f987c60c8a036c125024600b40b4806d01f2621a0c6d15f1cd503e62a1806d0aa61544298802d04ee1d945ae8dcd1ef212a4500847d08e6147c0c683db009609dcbfe8dcd06460bd418c84551a322e5418280f8831b09dc5ae8aff005a0f6c9159185031a475a3b2c3a500d9150e1f2802c80db00b413b806d03aa528485383790b0a102cc0489c92f0101b6016827700da3734bb285d51ef101b61d0802d06f214c425a834f095260240a287650a8611fc0364543805a0f941d0827730121d94112832303d212d42988379028a28041f4906d229a1e0490b822b060a514c2e387490f0a150c61e8a032c811e166798eed2d5a1e145ab8e908f032e7ca078a97260d1d9601681b90232517a036c85500d918d65b68fff28e112de406878081f30bd418c893501f2290a066d09d213d02261b78765279100b609282770112093c01681d7069a62fa044c125153600b400c8277153600b40eb818124ee1bc404484b51872122476984b7019a12cc01681d5299e22a425a802d011209dc0eb81d502d61a841a981d502d6052c37882e50c6a11ac239842114c930e62598a9b005a022413b81d7030a0c44153831b24ee5ebc8fc97869537049425a983108162a6a5b6d0b728e12bdea52916f32452a6e2598a9a955f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc6c092801907ba0f6c42d8123062a09f401683f90f120d242ab831f24820624bd7808526423dfc32185710d390c7eb71846a85fb0f241ee83db062a0c6c63b8ce481e300a41d183c90636049400c83dd07b6216c2548123062a12d41fc8faf0f320bf41a3991311b612d48d282d90c9a12cc18f8aed01e2322425a8d791b0661546c0431f98ee1b8217ec4b305f90bfeaea8697107a4a8a17ec4b500520e8c18d812500321e641e483f904fa216c08c84a9062a250c01685570536379c19940f1896a0c7a014c4b309520c5401682ff05fa0db40148db91c9639bc62d86ad01e2212413386e710ee52ec4ce92291bb10db66918c132efe34146954029896a1e5c17e82ff062a12a40168e9f132e26744c988ef135224e493f836d0cae391c62b8db5071a14f492693d11cba375421a802886db0bfc17e8e9f133a25b425a8797062a2d5c254802d06da58dc66d83e318050bf618d8315078e2d5c254802d096a31647248e6d1b6e39ccb1b896524fe0bf416183cf1bf10bfe18d8315078e5bb42548123024a00b425a82ff1a5a31647248e6d1b6e39ccb1b896524fe48921e3c02d1b223a8a17fcb5709525bb40918125062a00b46a788490a8a36e47258d2f18b61ab407883c705fe238c4b68a0d1cad0f1e62d82671b720a4c97a83c705fa238c4b689391e7a59d22a2c5451a4633e4609963712ca49fc17e82c3079e343a2a2c657235a36c462886c104ce1514bb451ada34626744c9896d24fe58dc61b8f9f05fa0a4c16097b89a9f12a418a802d096a391c6d58d2b1cde315c6da91a3071a1e5c4cb899311de26a493f924d0a7a3e7c6ea8e5d0526604a5abc31b096a2d5c6a78d8122fe39b26a7c31b096a2d5c8d68f552dda12a40918125062a58dc2a2896512d63a8c93f899909ba353c7248db7244b3e7c17e8293078f0b8c20583c69a9f1a5c8d18e4c96af12a418a831b005a12d45ab8e731b7239bc62d8e771b0a1ab49b782671bf6341c2cb83cd19692d5e2548315063600b425a8797244a5dfc6c8836d1c8e39b46da8b571a9e21dc4ce8dd5245324e479ed3591e790db625a8797005a151461b8c5118b20db4078927510ee10d479e8c3aa44b12a401684b5244a34c47268e751ce25a1462e522586360c5491284a9005a12d4914922d18b239246db963712ca49fc17e82c3245548b68f2899d12da59ccb1b859318a548a618d8315244a12d473692291b69479674f91e519f13a8e01684b51b02309c6c18d5918de099c751522b879237e2914d36f079237da912c02d096a36046138d832812356225bc807096d473e2fd9667055946668b2954ca2f3007c00b923ea17b0b845a3921695a304b4384958c88d70b945684027804e11aa838c4ff2c0141a620d9178a0830b948cc4d15848e34526bfc31b1afd35863438d60989b54246264f95806e53ba68cc58f1a31281e0808a0695ef153c57b47258c121c920b3c23d02cd214e01690708f93214c3e444bf8b2612fa757c1811d5d3b8e031985a971720ac5c54bd797ae17247714a7184c229c26a6c6832449035e25a80d69673011406f8215842a542459c40098c2e00226a3d6cd21793516c419068962f2c5c7c84cf18ff233c2603c619180d2b461fc8ad0982f305c949446b803a11aa4f1c7c713c530fe8e7904097d7542461f47258bf61c920b3c24d02cd2e665f5911291c32384c144a23850a11a482249f9815651323e4c7c72e5512fe1338541097d06b60d694668c1b210c41e8e7688a3096c12e825f17310dde2738ff885db5f04176908d09d2450a176c4e70a02420a06bc12501ae0ba46bf832301ae0ba43418d7f256600b4147830500320bb4ada8d991f2a1c7c1d442ed85d2183406bc02d0966157c228837705da0c5418283ff01ae14c4160828f0d22213c2598a490b8e1ecc3e484a918225d3c6418d4d28b63442228c37705da0c0418283ff024a27e43f8845093f30bb4092830113f219acbd749f985da0c5401683ff06ee0a3c7ca83a888a31a9469c97ae86ef049424180d7005a0bb418a84b305d21a0caad83010a620b04348845126e25e1451189f91a8e4bcc4258d5119065ba46888377278127e64fc8d44944700b4b818a231a8f12a46084a23a5e6212c9c88d511906306c48293e92dd24fac0bc894b1a8e3444406962288a312cc06b89cf0906035c176831505d211d4a0f441d8a2e1142176c2ed05d2469a176c68305d20b6c9f780d7265a00b4b75820a81af0fa4341869114460bb48508a1b09060ffc13880f704ae035c298802d024a0c5425484b313c25f447bc814b04e200b46f097af18225d3c20e4a2385da0f4c9f748bf896a216c7d587a88d8714c49e9452987b61b0a226c52b0a5219142264897b21a481a042cc89010a22fc6c9448f84de283a095c113112e288a02bc12b091e015a912c2e9265548869108845108e384a910ce6f109a385a906d33925f9480e54390a2a3f74afcbd6868ea3db00e42158919114256dc00581569f5f198c1ee87fb0fe20fa41ea832d1eb61a947d751eb85e2006216fc61905bd476e01f97eca3ab0bbc8d351cd80be48fa8e5c6a5103e00628e2c473244d021e2a68086a3870154a7d94bea37b0c7467251bbb1ca4532392c75f0e49461e3db8589259145f6123823f044921be9ce8c67300a21ba297c2c70a5d333e6679732a2f3) (ReplayFast.packedGroup 6 0x51444b289671322137468783f30f721f943f1876d22ed13761e58ce4863736ac0168c1304ce5dfc2868d2f1a5a34c46ef831b18de13742e9896b13320c548f2450d9a2636ac9ee8d310b263492256c59704c2514493d9374849f13fc127448ba5a60024b688ae488ab360c0608cb28677061490792ed073e00b44ee833b08aa216c13c860706920d1c5948f8928ca0abc771942d24760c2446f831715ae14a42bc8a070971115697683490eba0e7c016832d0e024f5a228c6d31881108ea428d12882700248e543ff90461f320b7c00900820fdc0dd816e87fb00241378bbc8037061400d43f984f6231a1bec37d13690f1e40287c70f850e16021903a85fb002401681c915bd0be623184a285e7154c3a342df89ee13e4846427d83fe47b2129c7011bfd093e27e908c84830c8c0148326821b097410488b11166229c449810d034d01f663780d90182148c17e8c8e806b1894256400984fa543c179800905de2dea004c2f3006a01f45698009049e2084120882f1ede0b7c94687af289e073c12997db25ed0b7e17c88211052002416f8f6e85f30bcc03e8009049e0904a5c81cf2a210bce7b784550012569c410882905bf11fc402803500fa2b4c97b825387fe0fe44f2407d869e01f2124d5a50be652f20acd4252bc104ce05d886280fb04cca84807c826700d47ba8f8104a60ff41ff935f039a3da4794877725ea34ba03ecedf1f0200d47ba861304a618cc00482871d8200cca8f8f7b04fa3dbc2388f5d083219d404f85ed1ec653547a38709286e549c17940358012093c4108241049220bca6894cb096a00b413e803500fa04ccb2c8f690bc214ac6f0853b02b201248354159a64a0022099c13300fa52bca65802d049e20bc81184b302b23da4295825082b31e640ac4133a99612cc09980090c42532ca85950e826704cc03e94cb005a093c417863d0845056650194ca826701f4a65802d049e20844178f690a561eacb86407d84fa532c25a80090c4201f201ac27d29a2532c25a80090c4200d477b807da40e11c400b8b730912136201ad4d1006a04cc76d4035a9a209f477e94af1d6e532c0828253006a056427482df1ed230c4775807d033621f216fc4bb295e534475b94cb005a093c4178531033a14ac16f8ef10952626a16fc50d18a909f623e800882b304b40978ee729aa3bda099d4cf001104260ff815881031144b8b916680231864171898d2a5d00267a883ff07f204cc01d80090646049417082e505e253dc36e8f7b01023cfa004cec10266543c13e802d020a3d4400495211eea0044084427d9ea20024a908f7505be01bc1ff827d00220c9a16fc253006e1b745ab401184a60ad40298037082a0a1c17082e505e23dec79f96f9013a57f420995b7123200440a682f28213094c5698f5107fa0fe40848a1d1e9509f6129829307fe0fe4764410980a600dc30a86330a3d03262b092ea810319dc603400985be0d1c7a395091dbe3d441a9834d1f023d2c384808120460022040d5cd1ed21dec13e400985be0d341a98f811ea2542476f91af0296094c1498ec10102034c0828109020e543c17282f107ca3cfc7bd80091e5a3dba004cf811e96186401d882107fa20bc1fc8009176e632a004c5851e7e027475a825307fa0fe42ea847309723d74249950105320b2c498891b0fae236447988ed111a26144d580c905f20024b62408184a63b040298081299a5be47bd408184a63b0402980810c365862040c03b04a63b0479f8f8100a60274a83834f0696220c4428f4b1e8e21ec8348f9501023d8c7b48f570e2e52f216fc385295e543c1788f512a124a5409982e505c20ff41ff83f9078e408c31682df0dba0cac0168c3107523da41a1876b1f0213dc94387091e8d0b7e79f82df1ef50f1e1e3848b0c5b0414a65448b8c9a093c12083fd07f20de4245802d03a22ebc5d685310f4a2ee499e92991505122ea8782f11ea20ff41fc83a906861e947b48f8109ee3dec7838eb51d82013c7a343c7aa1e0e141fc83ff0e020cac016864d10420ff44178f4b2a06593c3d583e5095227942988cfb258e5c0cbb4438587f20ffc380832b005a0414a57950f05e23d441298293049e0d3c8118f4b2a061e6460b848b1d7631b479842fb8fda1fdc41b428b8c7e30ca0b2cab70f5d055e28b952a805700ac00f8165141d03aeb058156809f185c3848035078e48d4bb587db0fb2243c48c89111142013a050c4b50cd62bf2027c96f15b6096c473833703ba5824384812d0516140c01e841523e603ac1d9867712e6013c373862d1561013e02780a110c503ae3a783f502ee04b4145803d082a23e447d88f711de26a411c897d28fa0e14075862d0dbe19c417d86c696af0ad4c754a878cae34c2008c0bb00e200424d6d3171b4e318470548bf80f6315a1e2c12f07891fae01c87ea8e6b185c39a48778922129cac947eb806a00f47f8479784d21d3c85d46e7b18626b41c246e1a4062a1c28084e9238d1ab601697ed22de2b7a2a2c25f08f514f67598ebf1fbe13fc8e8448b9ea213e47b443c78fd657da1b6d84717450cce30a955285fb195c5f1427d89ee122a117c08f09b1080e1178967115e080a014c4b301e200a41d1831b024a006401683f904fa54e445f427d81e200a41d1812510b60c5417e827d16523064872427d85fa03c401483a30792)) (q (ReplayFast.packedGroup 6 0x11cc25484a730e617542dc82051962360434b80c117f908162ea83d905c23d4c2818f5f0b7e08cc11685b9013e54dc498888d27f2081445789032746384a304c8fb26bd166e220851988fa3dc2220cf8309fa139c280851908823d9228cc4f31ed511060598f830b0a02e422085191e1256942f994bd1eb1146604b8fa5001a1242220c7dd0b0a185c2208f5289ab0b94115444188e23c242df85bd299e56942f885f325d622b47af8f772a6e0a64318892905c20b8c48e8f410882270402c8f3a8757027c2df85bb30ba028a059c0971ef9003628b849b089639f405985df00190e466738c6c866f1f6457e92eb0a3215b42e3409788fe26042cd8f8305e211d41d584871dde025c78b84831f62618c4968929127e247419b8fa909ce61b219bc3371f4a0e4430e94e91f650e4619b8fa50b7e16f4a7484391f6618ac90a4337827a52f428b83370bf618042f986090892135424f8cad072217742aa498187563e0c30d846113012dc6ae68ed69303121c770497b824a3ae22cdc3ab08fe0bc42438f830906166c30d88e712223b82473c4f73101166e2de85b91dde3eb47d884f330c624b44a8859b0a8d1bd68d286b68b371dac3bb8fb3076b1bd46f243ab812e11fc23a82f1090e3e0c7798fa71e3e0eac2418fc6875716ec2dc8ac309fa243c48a886512762584c36859d1f7e07ec1d58fb918ca3b4410f902919e10eae4c084fd1586243c49d986d1f7e1f5c01d83371a063f0c1d58fc90dea5f9219bd4bd0a2e17ec4bd9406812f11fc23a82f1090e3e0c2dd85b9012e0cdc7d385031a0d0eae2de85b916e10cde7c1848705e211d423f80970b36184c6828d3d012e0cdc4969862866f025c2cd86131a0a258469c80a38b7616e4c3040978b7e16ec7778ef3246a243c473891b0146116c22c8ee5012e19bc16e83ab076a0cdc774459b9a9e345c7778ef31e02187437a8483246a3bfc487891512362584051859b1dca1f5cada4d179a9e16ec2dc8d171f4e341e24192351f8e341c48a4d4f8a0634f62808d3989063ec268bcd170c36244268bc5bb0b72120cc31987f1f61341e0ff95bc9a0b140c48849818b7616e456184fd2e952446c3189272bfd17a630d95f7250e24442f4898099e316f42dc861b007610b4487891512362544c318f971f861dec2a34ce7a4a253a25b8cb712bed28c62a688591461166e2dd85b90b3531de27e85031e5531b630c842a98cb16fc2de985898c71ee4b974c61876a38d218fc2d9063e1fdc2fc8601030a4562267c125099e30ce01680292121133e1f28c3302320de400c84a909666134138802d0aae249490884cf03da136a619c3e506f25ebc1bc96472dda172c9ed812306f20064016834729c257b25aacc5d070e38620f2c1e516a909de13497fe81f709bc512824d00b603ec13b4a5da98e29725ffc18704de0ff46df92768f3736cc18880b19a4a12d472a802d17fe12cc3cd8c3301613106298974e8f3709b41328c64816312d45ff971f120e26642598d7b080200b418c8db31ca612a40588e412c621afc4fb8531019e5754326875b1cb255349af879a98670e1c6294c2f84ca314a3cdc73d0e8212ac00c879b28761e2a614c68b105d22ce45988f6982f1a5c6834bff805238325e3c31100312ef663f8d3d1a2e1c2c6a14bb98e0240fa5bdc7ef0b8d1b865bd86e1216642325dbd04705c641e25d7d10d221e158c889487389620f9c1ee887286ef4abc84683771ff92eb66448d631b06516c6b44b7b8dc2428c84684e721612d4658c945295ff1ffc57f487d90fa413a053d0cf2245029605280a716a12dde8a982b321b521f682e82b320911ab612281b710f9002600486ac82cb00240b24b7380124b125abc00922d52d460048fbc8cc7002433140af801202ba5a1c0091e312cb6004909a824300240904b1d80122dda58cc00916592abe0048aae823f002408f4b178012363a58ac009216d2c260048f8c8a3b002428e4b058012339a580c0091c752bfe00492de8c870024321429b80120a6a57ec0091f1d2bee0048e2895d300247ce4ae58012409256fc009162d2b560048afa95a700245ff41fd801207f255bc00919e12ac60048c2882cf00240b34aa580123e42544c009185d020e0048082827f002409f4a838012517a2bac0090ae9291e0048ed2943b0024792468580121a12507c0092869280e0048faa93cb00249c649e3801236624eac0091b4926d600492a093570024765498d80123e124bec009148d25be0048c6291f700245e348f980123a6247bc0091e6d1e2e004878a91e7002469c48ed80123dfa46cc00916a10e460048390916700245a1489b8012278a006c009001921f60048b1c8c830024320482f80122752414c009163120860048b148d4b0024352481f80122c223fbc00916091fb60048b008fcb002457f47db80122ba23ecc00915c91c4e00487128f9b002456f47c3801248623bac00915a91db60048ab68dff002437f471d80122a22373c0090e391b4e0048aa487ef00241fb46c78012226a316c009103d0d76004835c8bdb00243ba4139801204e22e3c0090b8d095e00482568bc30c0cb7a457986125d7a29dc0091da914ae5ee8d7b0a3f030465544db8012136a286c463244d1376030896286370c6c1ed850c86370c6c5d8850d1a5e34b46988dab1bbe16e406c92f7279a) (q (ReplayFast.packedGroup 6 0x24ac2df85bb30de179422c40079f963f1c30c84f1084d000600684770b7e16ec2de8c6516e210ec21c80070002178c215890f1236116c76887b11f150856091800c82af00342438477042a3ed2026c04d123e24ac0518f7d30ce3d7c23b800c809b00342df85bd087601344b1815687df120400643ab8f623b3a1c8c4811e2d08162f3842c82af2dc46328ec7099a57d404b40a3890e00360518473040a110c00684ff1ee100360ab80b308863cac79384e51e46003478d83ab07223cba006c00d01450eae22186151dc200ec673842a8723025c05981571e4e08ce55b94d682af02cc1398442814702cc2218157014608cc139c4f909e23caa119cee10466618c48d890f15b2110a119c0a30a62055c05984431dc216ec2dc8fc71e3e0e440ff859d12c2245448640a382ae02cc7708443012e16ec2dc80a31f8e3c7c7e181ff09fe16744b089152c024aec7e494df1f95028e0ab80b31dc2110c01d809730c624b44b083ef046613dc1d594df08863b84488861501663f840518f2e84673b84c31891b121e02cc221823304e63cbc30a846084e7025ca6b87ff04e508ce0ab8443084a025c27f82331fc2535c3ff849087df02cc2218ee11fae3c9c27f80a28467110c30a98ec82af055c2d18232872302cc221897b1e3d08ce490815792be055c41a82330b52161404b8727102a20442df880b0b72391c73884a71cda1f8c17f89bf1b02242c9d183d91c2509ce05984431dc23c7c799861908c108ce2218425046616fc25385b902ae32f477084b517d203046c586af13021242119c1570886109404b827305c21f649ca84630952124451286230aea2154a20857b048e253438b860509460e44119852107de3c4442d83ec8467204411985bd0b72380c5fa8e9d140e23746e043918c461fd43548641050909ce13985bf0b720df62548e4684e7110c21280970b7a16e413984b908c61244311837d1b2a15d42bd87170ffe4b8c35b875b10b620a21bec4b9088610942318a6284e7110c21288150b7e16e41398d8b1b3635c45e2846309221a44c05427384e6118c25c427382ae110c21280970e4e204440585b909221a4435a827306fa3ab471c8a3d0fc10df640a93c3012e1c9c40a8811101616e471e92a50fc109ce40a85b9174e334cc058ca482af025c0ab84a704e60df477a95c486fb025c13987ff0d22055c25384a90e4e205440885bb101616e47508bf91d4a602c3f08e3313760f7c4cc95d51b2d09cec398157088610942dd85b9127e1242116c7030b8d055e2dc85bf0b7639fc059822d08e611d473e8443012e39e4139837d1e5613942788f231e4e13440ab8f1b07d20e44a6b8f2e86fb16e42df8e790b7639fc73e8443012e13fc27c84ed1fa23f5c268815707d23eeca6b83911fc109ce05984431e6613fc7f1422d8b7616e42df8e7f03da39f40598443084a025c3938811045a16b474085ab09225a9c112869118be09cc52f8e1d06fa37724bdc4f91f85257e2dd85b91cc9085e10b825687233b84221803b07210eae7998fe307563f2a473d1a52b891c56b67882f07dd14663f7878a88db39742528e4288873d4c27580970b7e16ec2de85b90c4e239c28c858508e2257c7328e471cba2cd438a81ed08da181411284431b9d257e4738275044a07b4490c5bf0b76129472248e79dc211f4784883503fe3dc219bc4f5066d20d62df85b91952129465847118b7e16f4632843b1d9e013474644eb9ea6569c04b44cda9d2319476c44418c7a53b404b41358e2204d426640b386a6025e0598ee10902025a19bc5bd0b7206744908c64812f025c7a94215b0ce3e9a04bc09708823e0c27e8f70812f08542208337006e025c7c18f71106a3df219bcf83012e3ed42208fb130fa3e9c05984771ddd085622080b3012e3e0c19b8eef1f6a3ec410a987d08ee3e9a10ac3371d9e11047d880b31dde257c7c184f30a02139c7d68f17042a3ea219bc95f08823e0c19b897b09fa13ac63b88e71dae3f4410ad5152052017402d821492f711047b880971efa3e0c30d986912c22454213495f92be048c059897a92bf110405989d101663e0c596895f09fa048c77f495f806e3e0c4af84f7106a11dc7e348358c3620d2596c0b3012e048c78149d182463bba4afcf830c3602cc04b8f031dfe20d64af98688b3700dc01e8ebc89ef56bcc3344418166121477043379dc202ce05982058b7e16e472984a51c8102ce2208f71040a02cc7c1833708fa3d4a19bc61709ee11cc2308fc2840b166c7a9820513a23e0c059861700764d54281883508e60cdc2308f1e906b175441a8b2d0b6616fc2dd85b908e612a42d48fbf17f233340608298965b17545964b718b7e16f4b354337840a274409e85d5106a16ec2dc8337144a05ac4f6896f0ade399219bc5d5106a538428b8336906b16fc2dd85b91d0216a473f43378baa11cc913833709461b3459683e704fe20d2596c5b91ce10cde2ea855f0b72128419b884f1ce127462cd84411f0602cc30b8fb118ee00ec9aa8fd116e200ec230842b1f8e243c006886518ca3eea102c59b08823e0c05986170172025c1028fb118ee00ec9aa8fd11f6212440068fbb130212cc5968ed713a23192596ca252052070c9458b2d022926062dd85b90fb224fe2318e648fb316fc2dc8e46840b16fc2dc85d51c8e3e0c05984410b36) (ReplayFast.packedGroup 6 0x17c13c81b303a64d6c97081810bf60f74b41927110b62c52190c05f1d1906ce13c81852abd0676178876b0dba3794082819d22e6326a0cec6910a6240e40ce81b3094a315a0d9c1050cae06cc36e832d090e024c7f986910dca26544c889971192264c0ce83dd0cae210c6138c5118ba030435f8c03079a31143dc83ef14761dbc15f41b38cae1a443728995132204140ce85312072210cc6e8c57094a314407486bf287a300c1f48c5d14ba311c1e68c450f7228ec3978c52833b041404986570dba041403d838d2ae2409a0c9d1c5097104560168a25030e49dc90981d300c248ec08a418b8fd2491206fc4b3031612a406f418b8326062c091802903660de48d397e1060a0d340ce8cf3261d0676092864d0f7a5014190819d06cb2edc8454321805a12d46288c5718b227dc62341b39b8a064e2548029024630c425980df25f212d46b085310c720494bc9819315da46120c9c82b005a2a049878c23099e0dc419c8f5a831718e425a979282af146c2ab40df896a0c444a1406599965a52026c90b072101164ab87170315001e003834f05de01342408044809b0bbc25a8b08800f0bbc25a8b0909020bbc0038045809a034a003c40b0e020194240848508ee12c417786f3000e24d437d8857096a28941d286290642055c06f88f330f6033c02241578df6215c25a8a250c520c8459187a70a62342c8fa9373159e4dc206fca2510460ffc5864007890211dc25882ef0e021bcc42b86fb096a18a48d38317060e0c0459185c7000e0cec1b280de800f215c38086fb09020bbc3148477090a12c425a86f3234e0c0459187a70b8e0c1c18b83a50a620de4512834d01be019c0038c850326146c2d640df943a321414182570fb60efc7ed81f8809b1ec438086f30e0612c4032848508ee289400c804d01b6034410e8c9502ad013606f8789009a12d464295910242258c0d985570b3a6274153459d8aae14c425a8317060e0a0c14d8f73139e1a748c241b38a62154419d8dcd2a560a9c2be8317139e167206fc4b5144a1ea43d68c1904e6111c785875d105a004c00e83130366325406f459d896a4ca46a98205023d111e3d48c1906b31d74990415781a2036c25384810aae3bb451282c7143a12d403183071a8101a61ac801880cb055c1d28157090212142538477096216e42dd806500d216742238a1d0b7916762ce84b10aad16762ce834f02ad16f617786e28b771374c2692230b760de41d1901e8b771bec42b92232bd223e422584dd06f2613436e85170f3a0e8c17783230686279c1a6830d165e2e3c1238c3d0062036c2be937326e22bbc4e786770fae10bcbd045ad965e45720abc4a7309a120425a80d32c36055caae85510b5916e6253984d090214c42dc80d32c3616b22dcc531069e1676253859c8b5b555cc8080d28b3b1c048dc459ba9721eb22aec6cd1481152635388048a8f102c1a18adc8a7b063cbd7452180b6128a257d0850a06452a046c015003a02bc04641b3836606fc3ed8a25189a2ce403184ae8a3336046448d6327ee361a27bc27b16b513ae30d97d4899b004c99244c7951a0c9a262d8a7003112ae2ef828288db25bc47d804a88c3187c3b68666855720dc155445986060b5a221cb8113d10dae1b58647055a007c3f64441a3fa60aa175cb6105d60c8a21dc2f5063212aa045c3052dc5013e0458322800300040274439800245da213c0010cd90fbe00093c6875b000445d4239800208e21d5c00110e90e46000881686bb00044bc43378ff22dea02ec05d25f90bae58083a8849f3f7c759853d049e42e2139cc19141d08562ae8c9a840b08a42fe93dd1c322f3ca288a3912ce08c4a1041a3894e32a208fce7117c232c47098d81108202ce5098231212d02a604b8e71196216647294097a8464b4472c404d944a1cf43a083ad0a321fbc37d88570e8212d4512873d075a20bc2e38ad70eb21c7c04b84770d1e0b9c05484812b22515c026409790ae28941d685c70eb21bec04b84772089025e25a82e701b658d4175811f00310136ad880d2808b2e4c685400d943a0fb2003c0db01a208641ae85568003068c22080011eb2013400380b3040a00342df85bb0b7a3ddc7b28f71042a139478480451c822cac7278e51088a126c9744007812e081400385bd1ed63ddc7a68517056e349a04bc34f012d0856276985f1389001e0598007007a13e410285bd0b7206742a48951122a10b430c800d090e3df2102cec30346137400641a380023d62059c3ef1ea5001e0068007072213ac003c0b3000d0136242800c800f0034091800d0b72001c729848504e5001e0268ebd0346000478d80070b7e16ec1028e451c8209cc2ed85d911b108160008f1b001a126c78f84871e662c0c4939866834716fc2de85b908d904d62528c50809b000478d91db0019001e000800d0b7616f42dc80b31e463c6c26f8215000e055c0ca804d0a920014263894e800f02cc79184df0b7a16e42cd81351e5e001c88e8546826b02cc75e859b1e46137c026813503463c4a0abc0612e4504d604b89c5121e24ec09a83451e1d028e512920c809b16f42dc84df0a92001e2dd85bd129e254449d8915040a1312000c04d07de003424280011f5a3ec40ab8929123a2dc43888f871e2e0cdc1d54001801a11dc24280a3009a0004432890f084e001c7e14427923e)))) (q (q (ReplayFast.packedGroup 6 0x1daca4a832b05ca0b8417a800b03ca3a0c83790ad09f646c2005c2490016177c16f94868017002c4ed4249a1c6482488d400ba43e243c48c921d11420924005815b208e57ec83c424992364874164845d21cd079684590f122ae4a6c89b920920da07941654247824a024c1d282490e02091c3a296dd1386116c84789f5074a04941ec83b888b70d4c123c12501260e941248701234a48ec0478a2515d63f7456b935b08b606ec1fb8247093a0f241ec97ef064d127612389f488b7049404983a504923f745758ad726b61c04244808f211e5a0c8d594ac84931c0424481250126070c3cc85530f4a06dc25c82490db246cc25091a10c110926092808f01261c0424487a50f1a1e640e182491e860f241e3d7250659092638086a5024a024c3d287990386023c12482af8fda0d52124c55131221e943c681c90aa6070c09298b106760abc4e183e7042e4aaa046c21f008248fcae695c1181a1482002c7590cbe192a001c48f011a00dcad383c720c20f1c249808d006e000c82b870708e211f482a905b09ce0012001c45b240a0f1c2478493011a127401b80030492503482c847f20be11f482d982909e62a6a124c47f08e2092482f905520a619d42f3445b878e02347f543c78066023480d848f0926127480b8613006e00c423f847d203240543ee95a5095211c42f885f3201e0a6417087bd017e4cac85083c709e6139c809901112de61c426d43c78066406c80a90190fba116c5f99011109e0f1a24ed4cf006d116e3838005800a000c2b184cb127a116a01bc037201600cc828408d891e57340928a25091e1394046849d00be4832272c4e5144a29cc01886e2893b139427587ad024a2894247849d09360234906801f0fc21a3445e98d326be05a43ba8473323e085c2ff47e189ca13ac0928a25093a29cc18687ad295a1c04331c3d9048113ae1a9848e815f02bc99c41af909e29242e3405d835e0172272c21f091f4a54272847d091d03be077904e891f1fa48f1929509ca1f8493784330bee52e433194b1183217c427585ef11c217cc01884710fc6154c2a89677139e123c02f87e124de1f8c2a991e3252a139423884330be652e433194b118321544b3b85f70be213ac2f788e10fd2273c0e48225170246823f4d05b0072421a3f1d35f23c51f8694a84e523c652c43318531252a13942cd91e28cc7478c09287e30cc64a5427291e3097211f43f047e38fc64a5427291e3296200c43f48a25011e27b41c287f908e2128a3fcd4b9128d1fa609291e28fc732348f147e1b23e4d7a3ecc0392115198e8f1929509ca52c427584b500624d7c0e3923f00b661d4525964d27520de4238847d0962481c2f98627148e503437092550af635b2275d29508fe1396828803920fd10b673886791c310a3637b866282370074009811b023a58d4363413da09e438404e887908ea443433e87d922261bec3f0847f221210b4887835322322b0c487891b08ba124c48a898f09fa186c144841505c204f42fd8705280e1c6c3eb87fb12e61ccc3b5828d262643343199114885b00ec2728a6f1236243c21684eb0c2a1f8c88c413d827a0d4c88c84d915861584bd147e18fc211fc43c47e190f21bec3ec87e106922da4889910920fa43d4096901d0c2a1f8e47391148fc3442482787d922264384077907d10f2446427589af121e43d448d8475221a53942b08147175d1f6624188788edf02ac49247419ae612d45df473d9082624c8ba41438286351a396d7ad12691c5e99287ac8e2335d49e446e3a47e148603085208d9b39dc7378cb5279a39ca08ac187022a14b235bc63d2c790bee17d92708d4f02a45ee8e53261a3832286c55f28d64442268d7d7045232921dcca250e024d7cb768b6f234a023c91d8327292a1c7c582909c867f4d7c00c42178a1a12e2107c20f042d0ca62688eae85231e643d28701299e18841aa82910d4e0f241dc833f0d4a037c19446a78f4a1e64a6783550f3e1c04238847d0c42270c59e86a70d5f199c356d2ad0ed91a9e1aa829116f215f42fd824516ea4682341c12f113d19b6af692d88c832e745b44603908e210475841518e1204b4301413380720544099463f97ca2f9c5f08bcf2e9a2e8a206c7a3081918661728b048c0b373c25c4095990a02545a445fd87ba0c8a075c88b256a07fc075459f81060ab2095c26b0255117e2a892d2845f62bca97415d82ba1204827415d88fa5db488b847102ba52e488c80b9024a41f48898b69221a14043ee809f086617cc11792e509b2158422f895d0b3d08be21985f302ba02e40928cab2d4e08ba0aed4b902ba049485294b1223211f4238910f22264454866910d050e33aa0aed07d2eda462423e8471231e05748c145e7a43654d22f2c2f50481178e1d595ca806f00ec01b8fea8bbf0b7c84a45d98c7e187452645bf863a0cea2dec72d0d4916ee166832c8b73211c13bc0e904ed16b611d99348b3b0acc86e43bf9af603045ee42e981ae0ba4a0d83c90df60ba4341847f01ae506c1df848307ba286ca0390a11a9a103c12b932d064e0c04348894d002a1ab4bd784db20020f6c27c8b2f1a3a34ea27cc96f16e50ffe5da8ced1a6635246a5992519010efe37d80d705d2506c3418d0300321adc1e7923b12990e461c892db205613e481b43919fee3fec26f8ff886e30b9463341818642) (q (ReplayFast.packedGroup 6 0x25a44b2896b070232e445388f51126326436c81a70226043c1e48ad70462038c07280bf193a1eccb09812d07610bfe1048e5501aa08241ed80f5012a314c72a83dd279a4bdc63484412561082610483d9178508261ed8ba501ea2fbc1ee8bf3093639520facea9022503d61ed80f482371afc17f40f587ba0f6404a8c53094a202a04ac09501ea046c1ed8e55012a03d413c885b174a0c9c1ee8cc310920cec64c83f51912332434b938f0b0a273c1048c9d0c0e1ee465f8755084e1ae435f8cb90202118c29d8d0103ea514c2bd4209915a4e54229889d197103d61ef8caa812b082404a83e11cb1025619383dd03f6046c1048d9317e6395474a80d5139e0304130833b1bc6350c1d380f50032060404a800b10f903d674a8e550a62154410b8e89086a03d20d7cfdd0f562bac0d7916484130f64104811b8236647a104ce5307b2395424d8d7a8217505410482310296042c03794a0923f081c9fb491d871a34b2488c5e50f352436134927c91e700b4629879b1c1a1c043268e550d82293c692480f870e34b2403c807101e1ba2473d5431855112628b8448881b311c6718c4485d718ccb0140b185e202c48b4415f9ab236046138bc11b0e039c13393431f45035e56f85732ba102c617884b50906057c0148323024e046417a834f069a11fc25980b10dda035c206829a81af057c01480d7005a12d43fd87f105d51bb6127879a82bf12d4241847f00520c8c18482f5103a20ac50186b906f21a443768d2d02be344a376c6ed005a4d7c9b897a11b9613f43cd42eb86460bd418c81af05d523865388983218123761bc930e8b7716ec63348d982d2429a460c27b0a9e528245ec0a9023e5f9c1028a11193d22eea7392b713191c7e42d871e8487216c121460586f200a42548e1313e2391a301c63d0c0608947bc8604913f18641868a2f065521d623b84a290c300b4a9c48558b320304b4d45c182d21702103c597040d046e2a984850235214e0ee849c90730f74378483785c20cb241ad293005a2f742528e0d00de1b746928a05071260cc73d482980822d2a345c53f1cb1170e1c48d3087ff16642e143c382d2625a11bc68b07850866a958a0a8237217cadd9809005a0cec1d388530032144c25886cb011e20a412092bf2f5a1ebc11b847d0e2620b40b2990121ae63f41a983c9061a54ac97885ad151a160c271811b19d20ffc69f8bb318fe28546a1411b8a5621f204ac835074e0c9c42d8a25007e046cb1a82fd162a5eb410c8094906b1764005482980161eb42a9935e9037002c7f340898112529a40bc85b23d1205612b86d31181204617085d88d971c04304444b9fea140c80d44498892112c2fd986a86c30adc15a83608a931b2c412885106921522405ccab17ba35ec72a852b1c8230e472c471f8e3e1eba3fccb6306ca13fc007467f8f6e19fa3fac3890cae274c2038813311d1bc61f3832c89ef4adc37884f68fc74e8cb30939a8fc32a7c11a89d88f4b08d454f41bd805a08ec1228beb1b9906c601681bd03622faa3ccc02d300d1d6625d98e289b313649184249987e0922304c00b0cd50cf6a3c833d2221177e3ee9232843308640b085df0031108623f842086d7206c1b540fb81f61bc217ec2fd26bd00ae00b802a82cb1d640b24603848a1822013c015004d11664258602815b02b422c47858dde5eaa392c23b1a291c6e2f987248e2300a4b2641678e36059a37cd1651acd026e5128a2280af026c02b46eb9d1e0cb2371c41723851b361718dd283ef07dc66246a796ee445a340c819169d19fe29b86ea8c1307a44eb45ff909e37ca044c18501110a6e14d853a8bcf010c83245df823a25f22eec71b1639176608e8b0886df0ce41b7459d89d6139c28180a6878b1bec1e282f1117102c659780b0878b3f541e2935e8ac7273c3b244eba23216748aa44e7a0fa42241599076878b1bec01682f1011e070c26d806f078a154c2a798092eda139c9698785094a349472b8cab1caa39049ff8bdc89cf0f74a0344e58d9a2f921e2c2f1005a0c9c20881b70386065426d976d090612e423a82e918ce340408086d909461c4428e85d906765fb44fd86e70d023d843f887d500622cbc2b08a0522aa44fc1e2908889c320bc3a344db89b617743ca86f90fea218427083d9280d138626d87950fea4b8a26dc6fb09b61e2441495c489b71bec57f867f2b89132e20588788943509cbab420794725144118820712cd080e2ca96930406173224ed3a32826202224dc2610b2e1a5c60b880f269110e6393883d0c9a10e43a487a688bb157c13c976488b701245b943b98f7a21e40cd836486e70754a5887ac8597102c92b420d983e44420b0c0dd01a22e24137820d02c22d5a124d02d09c240d2123c59927e107962cc943882df208c1a38372811b2894047923b02dd002e3808125048e216425c87a10f261e7c42d884f103620e424480932476023ca588a250016052c0dd83f702d2023408a81db08e6118c6d089cf03ca5f5c2e88967115e4f747cc8ca083cb2fbc66193f11c4d002e0928701048e216425c87a10f261e7c42d884f103a024ca58908f0016638c8af9891094611cc2e086a68017049404982470e02216425c84930912023ca5884bb25a6292c81d97e516a6126c01884910b0a13642b0860f0f261e7c42d8839024a024c0ca94b10e02) (ReplayFast.packedGroup 6 0x4dc4a59435b89ea13cc846434ba28a2e4c97b42b788e211f406293ed240e067ca0685f31eda0d34370419fa40e17cc2f780c527da00a41bc847d08e212a4259879b05ea067cc2682a906ce51340f3940d2a9a59dc6b641e7818a00a41bc84b3005a12d4a358aca833f0314092802906f212cc016819f28d62e4c61e419f818a4fb4014837908fa11c423f84b3281a60a40a293a11ad90516062802906f211f42598125177a02a49b8413198ba300c623870b18ad03c634b91f6818b00a401684b3018a444425480f113f2033a078c0c5095212cc09280f1178e384c0168c5704ca100c480927f1b6a391c6ea92a91a5503c60629111095203c40988541096a1e6c72a8dd11c824a0c692413181e2031488884a90966049401684b5178e31646288c3b186e4a0ca5940f1818a00b4623978b22210316619847d08e212a409284b513f203146bf80f10c4237fc5ba8245047a093417f8aeb0b0204c4024834b11e504c699280f1824a006406287ad2b4e00b43ae84b3095227e4c8292bf08fa12042388119024e0d6ca95857b01e257b44e78125095227e423e84b3005a1a74128914481e30d6c0988257076e225c1f283ae818b00a4016880280ff01fc23f84b3005a157ca35914880ff03c403f837908fa1204259802d056e1eb4ad380c5028a3de4af68a0103ce63dcc7780ce828b0514092807f06f20adc6bf802d09665c0c07887ad2b4e12a423f847d018a2f1c0cf84b5186e4e2c3628c592eae311a0a2c2b7024a01fc1bc8bc708fe03c43d695a7033e35fc259802d1812051462542b78a62031606284a900520686259802d096a34b4608974f183634d413297f8828b12cc25a8e6d278a36d2078c64d00fe0de401684b501e237fc0a296472121051606284b51a5a1b944ce896d095212cc016825118222b1c69540c580fe0de423f8125096a03146ff97dc818b11fc8a9812508fe01fc15b901880ff11fc25484b3024a00b425a807f0ed6051433581a100520ea49b98363236a466c06241a1896a01fc3b581450cd611fc25991930052463432b851e828b00a403f876b096600b425a977f028a031625a807f0ed619ac23f84b3005a157c8e9407f818a01fc01484b51a5a12a4259802d182606846898327a7f61afc69141a184ca068460840c588fe049480c407f88fe049480c886d024a11fc19384a926e66134014886b08fa1204238810520be00cc8a99137229e44b48cf809f00fe03140ff834d211501fe3188055096600b40828883110a2194434887b297e54d432c807f0a161afc7438af12ec6384a193c86d064a11f423f8327229d0c9631084b50cce0c943c78dff0dfa037c014847d090211c425981252b4a180c5c88a01002a1ab430c83eb16c10c9e06f886d064a18b43d9864d005211fc25484b3005a5c0c44e88ad11860c9c3028e0b2f1664a2193cc0118960c9c2c5889b1891230e25a8e14915b00b4259970301be193423f84b5133e39b4be78cb32692226c73a489d87ce12cc054486d88fe445a435c47f069e445a41cd4ff22ad202e35f86c11b7901163ad80448fcb51743ae82ff29311eae17f87ae8f270d3c0a7478793c25eba38ac2e1027a0eec96546ff918a545a327c64f13820f4cb754681843a0bbc09046698c4219a2327c3012a7d133626680c28c8304b42f544e1a55a138231dd33d120a26a432746398c7618e44f197f08c3f27348f48afc8c0f12d469645eb813a50c4afd4575a6fe24dc9a044cda96a133460a91b68a4f0b7c83f84fb224d147e01684b51ce63854b158c58898b29945a6440d8e0246921f0c5750c461c521efcc0f209d0ece1aa83c929a50e8e0168838835f213c0d74381811e1f3491d81f886971f943704337881a317217fd6ed0e020bfa145d5a706960a2a193cc4f184a126c60042ff864e0e8c1ec83270656187c5b786670c7a12a411984b30f2611843d98787066e0e8c17781250702236c17f8bb90e4e19341a983e506560ecc09381190152032caf2970307be2afca2143df819632c406785270c810eceb818d2d19f64bdcabf93e10046346a1d1cbb9046613121c0cbb90c3e270c1a493da864f1e4c17f8bb90466187c9af8b6f1386199c2308019178e18f418787ef235608fc19386ad0d02085a193c3d100310bfe19382ff066b0bbc2ec428b977208cc069801906260a2a193c6cb05ff08cc5dc8af28593230c37f420984c650420fac26904be2ea20a9ce6f1c2e4c7465a412baa76481a05fc8212f1d025607a8e53074608241ed80f5012a314c42d8e55017e04ac6d9830f02a614c419f4153812a3aa472a8209305625ac449885b012a314c07a83db074602fc0958db3061e35ec28f810e82571d6c47086c101ce054c2988ab90f5e1934aba812b00f64bda0a9c0e7305625ac44981f4817f082407a809518a60f6c4708e55017e36cc16482ff02a50b264248c7f180a38920a9c15307b233a20a9c84924d65144c158a1907ce31a205fc2091caa212407a809518a60f6c470885b05ea0c3c05f8c8919d2363450c88e715562aa40bc982b1396566c4b4896512d60e046c488a711ea224c6af86d9034e044c1e48ad702a6053411880e301ca35943d9886d10d60ec41d988e911a60cd42f582c8817f082472a884901ea025462983db11c2216c17f8a5114aa31fc65f8c0500f605e4c1589cb2b36))) (q (ReplayFast.packedGroup 6 0x3dc011811b028a12a464f85970d8221242e8957f12ca0acc93f8f9f1c1505160168b5482370464015802d096600a4b8180f70046037c03f8125192236bc61a811b07a2368a08dd45112ce264445785971e6a12b43dc81dd13fe4c6495e8695017220243f588ea823300ac25980a9004600ac01684b30052284464f81311c325b2c73540f7804600ac014802d096a39d46598c591c2a0e1c3854023805204642598d2b0952051407b8aa7120249fc1c384b31c8e03dc08d802b005a12ccb8181250d7e008c326816d1b6a4aa47cf8dd505260e64bd7416d8622037a0a2c4b3005a315a08dc119005603dc01684b318e25c0c25a811b1b56008a08dc6bf09660df207bc4b50235037e25a80f701be046e2598e6c81ef037c0158029096603dc25484b3005a5c0c08c97570d7e391a08cc4b31c25037e01484b5028a046401580df0936165c9ee8e1481bf327c01684b32e0612d425480df0d2e046a08cc02b005a00a40b6811902ea302c65383872c6215046644119896a046471f4175805600a401684b32e0605d425a8abf0ba625c448593931c3105d601695e282db12cc6908157a5ee4f720a2cd8700563224a28897112164e8c0148d68824f3cd4a288967115e165cb3c82e311f9046e093811b148a32a2093ca451c99046e2cb84a0823312d406f8e7481ef45fc6c040dfa7ba165c659402b87d20f9401480f701be0de401584b3005a12d4696811915ea1a5cbec4119abca1a5c9ae40f78952037c1bc802b096612d469681a101ee346cbfb8d3481ef00b4ab084b51a5a09b419340df81be03dc01483e900560f9425984b5028903de09283e52079037e01583e5096a09040148125178e14c425481a0816f164c72a402b87ca00ac01480f7024a12d43c3812507ca00ac00c84b3005a157c07b828f099e09c403f84b50466469406f879f293e1a9414d82370482095c17a80b72ce21e6a07bc3e5099e00ac0918029024a006429884b301e100ae1f284b5122202c41a6834f140212a41f2812307b60f4c1f484cf04e201fc25984b500565f9c03f84b3005a12d408c811b01ee31ca08dc02d2f35046625984b50232284455f8541141a259c4c891f51bda1a5c70a411980fe12cc01684b501ee57948fa40f781ee318c70e811b1c7103de420942f227628ac16083650a06003a015c5852bda00ac597849104822c6c23740f1827a4c3a062c27f01e201fc0628791109e1d0c08c8127053626ac6bb40f187ce213c13f874300fe12d408c812704820a6c17a879b01e21a943f98d7681e3213c3a184b3005a3c2a062c4b50f360bd41f38240816f12a41a684b3005a055c014807f016e0bfc47982211aed02de1a9802d096605b42ab82c70322055c12280c5024e0464091807f11da0bd4180879b016e11cc6bb40c5896600b42af9539134e14c409297af096a34b401484b307ca06840788a8080ff12cc092802d096a11c4240847d00fe031429880f7299e0124ad285f10bee155c0148119024e116c1f4820f048a3f346f083e50c9e5ebc0a2c2b7150103de062848108fe12a42598125005a12d408291e3028a0b8407b817527da08cc00985570a16067c0c4897700526134af48b60833f05140ba80c5096600b42af93ed002a0b840cf9453105d067e170955082eb03dc0a2847d090211fc092802d02ea0ee41b28b63145a1404629417581ee051417080c50a6201fc23e84810966049425a819f062a079c7bc823721420c040ba91a52f5e0ade0788d2c83cf067c18a82f501ee0514170847d08fe2e0cab4817510321f1ca29802510420bb43cd417588fa11fc06284b3005a05d20cfc0f7028a0b84062847d090211fc25980290e4a3de47c9802d170605d6c14855e81ef051417084b50482049423f848108fa01fc0628145186200b4259961f01421e8c09380f705ea478c25481050aae1e6c28582ed08920a6c18283092f7225da0a2c0c50a6212cc0a2817500522a020bac145018a14c4259802911ba00a40a280c50a6212cc98784b3028a00b401480c510e2308c267875d02ea269c7428cd882eb00a425a82410232049406f8dff08260c343d983bd05822eb20a2c2e5090204948f180290622067c1f283e707a2051425a80c50ac2079c014853108fa04940ba974f1946453434e937108461e8c1cc864283cf1884335879f0d5d05d601484b31c2600a401684b32e06158403f84b5020a05d46678ead19a61cf43f198bd0c2e299a0bac029005a12ccb818561018a14c403f84a9096a202c9c8884b1212241c45a88ff13321ba43088651139e354c8fa870f1b6a37dc62b87c116662cdc39e931b0d265cf40ba82c52af5067e1f283e7096611c4240847d024a478c0548105226643b46e4905a828b12cc8cb80c588fa12cc01684b5018a00a40a2864d299e2ee41929703033e079c3cd8e55159a38320f3c35b1e91067e0a280c5177200a4a67847d31fe23ca0a2c145069e03120a2c47d018a067c02480a108fe5034c148125002612cc016839903ce0f9418882a7069605120f3c0c508fa067c02480a108fe5034c1484b504820bd43cd98ff096a090417a879b00fe11f4240847f0966049401695e526ba0d6c34b8b631d5613549b8419f83ce067c90385ef018a04949f6847d08e211fc25484b3005a5034c148399056e1d6cb5a953d2d3235141a5c34b06b6) (q (ReplayFast.packedGroup 6 0x599c03482f5063203f40ec80a301f6108c70b8bcf1c2a4eec7068837304a0a3c39783e71c3103ee40181d906f2045c07d82b102a65de49ee83890b2a395a08bc8030a6223ec0f681528147076441983791006599c03582a3005a429407e810124760a8405182f5063201a4492824501f614c428b974f0cd6108c70b8bcf1c2a383408b9824848b20cc1bc9691100600b4047923b2cce07e447d84d883b3076469540fd8db20404401802d00d219ac17a831910660de44dc922704fe1efc23284231c2e2f3c70996fd1c2a0a14b24982480d701ac0348803005a0cb41b884b880d701a4401802d10660de49d8882b10461d2471a9647011e599c33582f50632602496991ab06920d1c86b80fd02022ad41e288ab006218a43b0866f0de2336417082d10d1e11a40358b771c0a029c41a8c0680d734b46898d251a4e31f46918d311a521afc035422d848a343a055cbcf2c8e0a4c70589f91f3e14c4471896d2d2901a64198803015601a4c04816904de27a429882b7100605a4419826f13d214c4c048bfa80d302ac419837904e25a441599241065e200c1588ce300d2211c91085a51ced01a6055883306f209c41588803045a01a49ef853102a501a6b2380692899054e0a982b787124612116c0ab10660de413896910566490419781dd096a08dcc01890111ea0ec43d98767100606144cd822c84e312c40558e6117f612c413880aa8567343c1c48dfa856331f41c48cb4815712c441988031c2e344c9108e13094e0de40558e0b056214c4a2696fc856312d45e780e904d606141bc85d32b3625944b5806f056249fc44997291f3e04446d383fb062635a2147d82119c909fe25384a50f3239840a98271871226920a9c1531cad09166988ce318f908de5d8838917c9083e9e58cb483cf05a433641cf82d25a9a0d0c25d04d2327a0a4c0e701d236c207dc0fb17fd032606491030c3a0bc437b86f50192440c17f910702921f5c51280c9220611fc87b861b0d6a120c88084fd0d52121c8268ac3122a263cb2a861d0e661c1431c82848293032437b91028193068424380b10192120c88087d721ea41343ff91070ef213f41ba8ac281930bc40a4910708fe120c06490f709fa4402064c1cf0df6501c0a491070c2611fc2418475090e067c87b910121f6413486f95ff0cfa243c48d8f3929ca032487e41cf829202c41aa41a188fe43da0cfc0b105d105260a480230df612e4249847f21ee11d487d84832202188c37d8cd521be540448d890f20e20d4c83d414988fe43dc243904d0076185423a90fb0906440401186230df63d1405890f50d2217242528cd505e2437ca0397f10856243c48c8915123622044b0950129ca29bc2b0856521fa52ac83d81ff09fe16840a490f916821254803819f2196024c179827b31be074a0cfc2b306660bac41e8773084d0526b07841d003104e6bd5894681ff03cc1d381e725da11f4c8f802d065a0b9410784b881e711f4c8f802d144a12e423f848108e205240cf813901e603fc99c413988fa533c0e1991f0aa2569c60c95a50be659dc0b485ff139e1a744e685ef0a6204e44b784a315620f441dd83c916c62a020cfd5a700921c5a0a4c1a108fa647c01684710972079c0a4819f297208da0cfc551033e4e74016847d323e12e424f81e708e205240e78b8b2c7a0d543ca85ef240e0054016889e833f079c016847d323e12e42388149144a128c36886d51d1505262a8847d144a2d740218433297252c40a485f3033d079e1a381e6841f11c466e41e7841e079c1d2837283cf0d140f3420f869211c4016847d323e12e42a884d70902083c11b8271048a57b41d2972884e315f41d28dcc848b11c4016847d323e12e41078245074e0e7c40f83c119b90916107802d08fa647c25c823708e2154409f81cf1b9a5ff41228a890f0a128a122c02d323e12e45c58183139a1ea4251885b089e17ec1e3423788e215440e68433296227342f784a30a42113a107c02d08fa647c25c80ff020209348d49063039d07f6012801516920b3c19641e78c4e10cc0ea41a183aa52c42cd419f98323db20c6cf15179d05d67308555222105b636e831d15422a7428c8bc0828b008c195412593562a0c2da4123824640d47fb84fb2059048e16f865a8233048c08d8c8d02320ad40928c312245049608d8c8d052604946188dca824b046c6468119056a140c618908882474cec83e411b8a4e12bc88f41198896402a06fc093011e117a062cdc30fbd0286a35963080ff2d1c09e402b85e2501a011c023069e037a011c02b00460f9c13f84b3024a02c44f18861003100ae01183e704fe01fc25a80df069a0284062802b0f1e26ac2f286ec805700ac06f834d0142008c42780c506f20f7413f807f096622a451a81fd0319037e259802d004604941f38019018a157a015c023005a04941f3802b00320314259855e8057008c2c29165005600b425983dd2e0601fc25a834d01420314c1480df0dda093c3e3864d1caa2b34bbb40df80460314aa640298ef234ba011c11901be0f441ec80230236212401482e1005601fc092810502460c4401b8cf71a4234345b68c7b14ee1b04162859728a23cd4256958112ca031c47a83ef1106525c386862f1d4d046e303802981be0c440148119805612cc01180f781524f72014c119005600b425980292e06) (ReplayFast.packedGroup 6 0x5a400d96470aaa27a2035c4b1002220041f2805d26ae09ac00d83db00de2724b188e5b108a5a544d983d32b3625ac6b58893151a044c0738d56809f09aca0c927c80631994c764011800e12d4047880107a60f9419d816910ae289438093270fda0044a5c8354802320041e98857096a023c1f2833b144a1c0499387ed07b605a4137946d00ba006c0fd84b10022074caab85c102ce16ac6bd80cd233a2502008c701051e12d45129327126a1bec42b923b00ba12c436e8531091e0d5474591250f122a0434286190d4e21f4053801122e2439a00dc3e507b6289437d805f0af20c8c1838801239e006c0db88fb07fa2c440f680430062215c19d870107d263f413984e1055900c61ed83e50036017429884b1261e0f6c1f2806b0645006e400826f07b60f9419184b5144a017c02781d300361c04c6f86472aae09fc018938884ff200413784b507ca289402f83db009e074c38098df0c8e555c191822b060e2ffc3d8911109621bec43c8b5e84e301a4bc1420f9c2e083c737420b87920f741ed80df896a05b202ec0df0e0209c440084b5038601740dd95470f59037e105870121122044138848f0df6485c42b876b05c220040ca84b52476514caa886190eae09fc06f882f227e45548cf93e284ff082c380908904e201343d6914729720d2489186b3220509c610588110e02200437d8271036e072490b8b19056509c613f88010e02082c25a808f247620441708a250df609c418b8279242e1c941fb908f05b109c6034804c8417200417082b704e20a7c25a808f247609fc105429f896a023c91d86fb02d201040dd87cd0e4a0eec0fc8317053d082e1aa820b1d2d0b6642e831704f20c7c16d87c30e4509c63808271056e2044018804d0df626dc167c029145909c615b881100621c0440086fb051e292c9eb87ad18321d5c0e18271008611f421984711eda17c416782ed1a490b1658c82c526560b4c16e42cf85c226dc85082fc84e3200415b87010f5a070c167881100621c0437d848f04e10b3e40082b70e021eb40e181c9036e4f5c3ab84a705c20cec25a82c50606468447d42c59632040c4ea42b786a60adc40882e1091e1c041478801149600c400284b5011e48ec13f804d0962289437d93270e8a1d0c10c8433058a514c645882f092216b427185831a4a16d41ed8b96858b204401887010df609c64db8270856f0b84393881100621c0402684b10df60adc4db8d2f0efa03bc5fb8322856f12d491d82b3809a03bc17082b284e32044018870104e10ace8ca8322853f0fb4142c851146909fe40081850062172c02682e106de09fc034831704f20c7a13fc031100238d41a489b306ae204438086fb0dba485c4db8ae716ca30b414f424785ba347a044d23b28ad00c602f8963096a429402f87010df61b74044876b051e091c90b800f16ca18c491f80311f81091e17084b5048d022617084b50112091e02f830124765512044c04d0e021bec02f88010dba485c007923f006201041b28247275a02243158349145a1de42818f1c848f0134077c31700d1013617085d9027a03bc884804d02ba569c40d40ef84fe1c0488a84d51f361b745f6887d009a00ec3b58fc0809b0b8440084b52476129c381804d062e09e418f81030e4a0b6c3e18b5b0e45013637d82e1096a48eca2995510e06171c3a4808f09aa0a14191830305661f5c02690a107761c542f881f9086616a4248404d894e1bec3808285100212c425a86dd00de23ec3ba815d01de44249108247041a21f435383fb085e0fc420286730ce20132159c28505c20ac625884b511790a3e4009901094e555c2a8955c84ff0b8413f4285827a0b8414785f108660a12147c80104de428436383d305b20b7400a9720850b1bec09e880104de12d4300868d1dea124425382130b661f34400826f02d212c425a80170bc257ac47d80cd07b635b213fc4b524761bec43c9453094e018438188f884e31bec90b86fb0dba003cc758ae6848f34bc6918d1314422ec2000c503000109166b88bc514b6362a10eca2525020b1c17b8214836308740d88e0084730b948d3423790ae4a320f8cc1d2bf5076618094f4816f39b40ec8cb307d239d405b93dc83b339b49ee85951ca9054e0ee87b90b3220fc29985cf2706511c4b4896512ce03044a588f5115e525c98c832f09de4bb452983d91ab9045e3068117107612c47394117896239d2083c0b9020e08940ed823881fb1ee45a640fb80d25c4a051c069100600b41968803106601ac7b38379014613dc1fc896f03b6052c0c29729005a03ec6978bb11a26349442383e718fa344c1238d3081f701ac051880310660fe40b58f6706f213dc4b781852e5201a433582f506325ebc15085d503e21a744398fa101f60ac41c485991ced03ee64f85991c31028e401883300d60de401680690cd60bd40ec80a3065a03ecbd782a106020f440c2972907ce00b4335831905de0f7c07e8531256e0754233933881fb5d3c8fa8fe50c7e1b6c6a984231616385c6f48b270e521a54ba988fd0d7a342207dc80300d620cc0c283792e52344cbbc81528147200c0168069097101ae401802d00d201bc0359807100600b403480a31c2e344c5e78e151c1606844f940a3900600b403482372e0209a42048909112a49f492d406b894a0404401802d106601ac15090a50546))))) (q (q (q (ReplayFast.packedGroup 6 0x8c5f2853f17b90416082840107ce0c8a082c105092612e42988401009e06440c381a100d2296c508870b00de164c1e18caa8343061c1348a4b086a06841bc840714b61c2c484806f12720f0c9e88c9283431d6c003885716621ebc005828b03a9064608284930972013c298840102fa0de44fc909082fb041452d8a110b263aa20bdc3e90e021d6caa695570de60de43c58a110f8e5c2c66b8587195d05c61898db4822b12c408a41539c96391c29c8e42822b09a42008069080e24144d488ef1cc205d4b1882711cde391c72e8e530d46296c15a839729163752086c5310ff9013e69884a71c9a03a44fe8c5d096239c4086804f1cc6271c72c404f9c9a292c0c385511cb261349078ddb06f6013c508806f0786508a086c269080201a473b8407121225b42588e710d165232085c6fb2c6228442988585100a0d3c1a9935728d601740ea41078f8e03f629f8cd681f709ac0d098091c2502de08e8e651ca6163473840b3805a12d45ee402d816e316401680b319660f6c0a940b382160b8408a8e75016e316407e8e5503f6055412d8599016638541e48df903ca0b0c6db831517c634b464d845500f614c4086402d822a39d405b8c59005a03ec07e8e55020e32cc0aa825b0b3241f40598e15079237e498c88b1114e05c41a98a311cbd05c629b92e68167045473a8e55196616640858841004602cc5f14107805a16c40b8814b016e316407d83db1c2a099408a8e751082101c4848905114e0fc40168275292614c42a680231cbe2f8c0bc93a5020e09fa0b8c0b718b203ec1ed8e1504ca045473a8841080e2414453802d01fa41f411094930a6215340d481791cbd045e17f86888217360c05b8c5907b2042c70a4115822a0f9c6c1411585c200b41f484b317c611542d783dd1c2a02dc62c8cb31caa055407d80fd144a1d0c1ea8a31035e37e472f853103ba05e440788a4816f00b407d9809323e395405b8e75094a168c0b840b7805a182c07d402d816e39b408b802d17c609ac07d80fd1caa04441ed8e5f022a32ca08bc17b0322045c7368c5902f60f6c65996cb1ca905ee08b8e551cda31642a0975c822f045c62c81531cda045c0c88c591caa05ec65981550b2a099c25f8967115e4c64915417b87b631640a9c80f1c29045e08b83db016d045e736802d17c609ac07d80fd1caa32cc05b81111cbe04561ee83c91cea054c6fc411184f215443ad8114816f02dc70a40fb9caa39cc0bd8cb3022e385407d8111240239b207dce73022e3854423817b196603f472a8c5901f659fc0aa8edd02b241f472f81772c5e375a088c117005a0444051832a822305ec65981171c2a097c73988471caa05f40a581110b5e168c73a8e670e5e2a62088c17d02f632cc73980fd1caa044473a872f0b320d4c8c841119ce605ec65981171c2a15144848895005a2f8c12f84a51c9203a408883e708a905f60bd8cb3022e385473980fd1caa2d2c72f874d0a6a5b4c4398e74822f05ec659829f07b205f462c802d17c6115412e8e731caa0f741e48e75022e37e439783fe82fb0a7c0bd817d03210a7e72a8e7302f632cc736853f07ba39d43978b27245506461ee8e7482f7395473998091cda14fc0bd8e7507c61b6a0bdce551ce605ecc048e6d0a7e00b45f1859313be4bcc3dc8e15079a37e20bdce7318b2247462c967f01fa44442af855b07d239d4739817b07b638520bdc2751caa1cbc62c80fd267a09945e5863b1202240c4068dd724fe26442e281912c8e16341498e6703da129412b8e491f3e0c1c6db40fd9caa03f4736840b02f639cc29f86da82f705ec659837901fa39b42058e1523be24244b68e55074a0fa462c84bf1ce905ee1bc80fd1cda102c70a98d11ca9042e1f28cb31caa0f9c1e88e7510a637e207ed80901fa102c70a83791caa32cc12f8403120a229c1d283991a5a31646eb815502ee28dc14f40fd9ce602c472a834f02f63854b8080fd07d20f543e483e71966399c6fa8d830b1e107c84b8c59005a2f8a07ece7306f205ec70a933d1206264472a8e7502160f941e88cb301fa37e2085d809069e0d347398e551cea1cbc846837902f6385499e89031322242445a890513525c0465981550b321f9c2628b4d18b23d542988535096e09ec5f1807d0216397a0bdce5507420f741ec83db18b205ec73a429f80462f8a0bec3d91caa05ee6598d8304b612cc2528be31c9203a422a93b510a905c66598e6703be05ec62c817112b622dc404417b996616443db81df1c922cec59f802d13ba2f8c6eb825d01d2310c05d8455018202f41ec8e150fc61cf43c193eb0e6205f40bd8a69249505c66598e672e7a12ec3db8e491caa346472f825b0f6e077c40488af116a26f45a68e730a9a12cc91898ef17c6375c0b880e907ea0eb213fc8410e4203a42528e4884e7052c0cb8106848b1bec25287be836f273c2da937082cf1afc5454157866e300a08ece071d89029608e80a528ad033628484b8811f04745a1406b9a56055c689401ba2da301a008c05d0022006c1f283db096201ac400816904de023c221837e811f12c400883db07ca01740358d9d1ae2211c25a806f094e0912035c80107ca12d402e801100d61b741ed8741003612c40b4826f011e110c5c2408f80ba00441f284b126ae58c2035c05d00220f941ed806b27120044258880104de) (q (ReplayFast.packedGroup 6 0x36c10e8a1c8127022400c80d3096a5644642809310461f1cc7b978e812721442e3932311ed022625a801101110196258802300ca0de404980a1016a0cec03480ab07ba0f240b640ab814201941bc8093067601a413c86f310ba061402e81d7073605bc99185c68143024c03283790142008c64d85310156344c5e78e1301fa311c1f4807b1c3220fcacd810481570f6c04986dd004602ac08a8bc1191236045508a9d123e0f246b141158156024c011806506f2326c298811519622e8c1b6883f2b36068a08ac0ab004604545f0812707922f3208ac093015602cc1038c572562223c1e4831711ea37dca448db48167008c5d88c7d1a56081c67240ab81560f7469840ab81560f7462e40ab879201941c680ab1bfa02cc6fd40ab80ca0e3404980ab1b0e02cc6c240ab804601940498379193614c41ee8cb71ce22f9c0ee80c101523be2049c31d00ca0de404989b10eba02840118d13179e384c07e8c4717ae1c041f5807b0626555c70c8da70a6220fc07393d8812701941bc80a10dba008c05a831d160e2c2c5e78e13193e1344034875d25da054c08a89650aa225547068e0f09ae024c70c891f26d637a40fb8e1081271c047ff86c915a5019603280a10046024c6898bcf1c2602ac623807b07d2386441f84a71c165e2cacd40ab80ca0e5c05a409387b6019605580650b7e02ac18e80650156008c0b88bc1012632220b8c39d000e04f43ae8170812702ac032839d0eba001c011809331ba04f40b8c3170de611aa049c0ab00ca0e740118c9b0a62024c3ae80071fde0c5c37987010182057c253990505aa1dba032c065004602ac0b88c571a562f8403d8093032105c6205831d04f20c5c0bd8d8080cb02ac0118065196a05c4205831d04f20c5c644817b82f605f20b8c023174609ac1b6817118050196055831d00c905c60d6963680cb008c0b88093015601945cd8be503222a4c7544191872a4022032c17128d605c40c880c104c202ac032819918b65a544b5889327ea0c5c61b419980f634bcb1b896b11264fd418b8cf880cb0304130806518b6080c72b419180462f046c88c271b0a6374422819882e30984055802308160c7413c83170e0205c44b2896b24fe224c0bd817d237a2f046ac80e7022601bc2538d7923ce5eba0bec279063a0614205805d027a2fac1cd417b830a135463087f682e3102c18e831702e209842e68cdb0b2a211472b41718a6200641c7805d16bd02ae05080231c26327c26880fd0156224c4b58153244205c20a9c0a10eba0e7c08a85312d1a3832055c0fd004602842688c9f1c262f3c2538e0b291e03046b4817b01561d749078115052614c470685950b9a259493f81908157129c0bd80a1193e008c5e78e131c16523c0608d6909a2054c9108e17035602ac0be41ab8142327c0b8896524fe25a44d48e171ad2344cb7e8e0f0e9a62ec0c8cf9f02fb0c4c6d3417b872e03f20b8d3bb19b5054e0118153179d03f601180a109a22f3c6898c4700f603f40a9d27d020b129c70540fd8142311c64f8e13112625aca2896371c32385c059c7011e9d02860118401014202cc1bc80fd020a02042588d2b17c2315c03d85f502f504161cb80b281fb02cc1cb80b306f2028401184b11a562f8462b807b094e391c07496b307d239c2059c0a1080204143b5884700d202cc05a84b1004634ac5f08ac118ae3a4403d89fd120a08d407388a7035636d42988313193502ce20081050ed601a442380b30142008c0b893b101fa0a4c134847b120249fc2588cb1094e391c0748f9f1426054a0bdd27d094e391a0b8c401020a1dac03480a10046020423d8909112a12c46958be118ae32c403d92b112b2054e0b88d80820b028401180fd016602841348105016a12c46958e6f18ae0fa41c3807b0e0239c4b599557108208d43614105816602840a981050166028420081150a621c042588d2b18ae32c41c389a71ca602a4b58842c82a74f241978105096232c4258833b319e37dc67183e71ce1045642b989e820b12c473740fd89622f8205ac185020902ce200875d00d21d9c2588174814302cc0508185020a02d2059c0b32c6214c4050815301f9028605996310a6202842e48115073e05ec0674115872e03f605994692c6102d642680b32c6214c450880a10b92008c0a980fd0ece02d4253811481fb14c40a9858510a217249e496670a92171c3e380fd1529054e38094fc816710041bc80690e021d740be40a1832202840c280b306f204160089728816702840c281910046213413685c9080e58c408e89090a6225b41e1806f016602d452d84a702a502ce0c880a1030a58c429883c3004621340278a110b12161408e81690b92513408284dd2d4e129c72240a18b9210040598069014102ce3ae80b306f21c040becc412aad02ce011884d009e28442c986dd094e02cc0be8e408323008c426804f27961724200806b174606bc0c8836d18060e1c52d81a2835f17242008069015228420c8c023109a013c0c881f327b9064608e8379000e008c426804f2796172451281e5035e1d74620819083cb462c0e741af880201ac1bd8c968323215c3d791b70cc2197c37787cb0bd9047600385c9142216140c8811d1421013e0278be68323073c0544105830e008c24984b9109a14c420080690322041452d806f0786068618982b08323) (ReplayFast.packedGroup 6 0x1b415a830715cd0416c04802b02d262647309305173e5012075c34f072e09bc0068213056e45e40e683a50b0a102c1bc98090b5603ac137800d04261b1c0da81cd044605a40cf95eb020a548a0cfc4a7089904160068213074a088c13781692bd6150c2fd84a72c6503ae73085e715f1008e34f80eb13150036380980907ca0fa4011800d0bb202de19283c2804705a4205837904de00ac11281cf03d60e5c1a780b72fce5e045b1870103b2003401193710086093c6b640b782d20de4205826f044a07ac1d29221039e520c202890111ea242444a804f069e00ac05b8e6f1b0237dc73293b90e020b040068105280902de0e796310b1209b429881a311b2129c037927d1c89008e0b48379081609bc1e9800d22fa073c46c822503de017c0f4802b2fce2d8c01185f1086621da006c40b07a60e5c1bc8531191a00340e780b700562a5c5b181d910fd00362058c8d037214c41a183d3074a003406d8c6b033e02dc191830726e20c7a0cfc3290aa9031661482d8805700ac0e9846708a9018665880c1032100ae0158467078e02a2015c1d3018a0b8423383e10df602c4015846503a6031417080610162067c22e8358833f1bec13f80c505c200ac0cf84450489067e0e9855f037e1bec13f816302d60d14102802b030e0314170846707c2501c1fd819f140a121c24180c503a614c41e386912eaa0ebc839419f890e02c4062819f027a11fc24185a704c21de48a84261878e119c37d8414840b1bec01640c585e2074c233802b016203142a883e1075a3c2a062c3c7191203140f9c26104ba07ca062c467078e021437d8d830d2235ec6c08d851b0e1cbc062411f840a047a1e3c2f10df60f6c05542458df6091412040f388822822015c4670df600ac079404b82d6012a079c3c709a6112423380b100c203cc17f86230e8e136c20986ab003103ce2248467078e1bec05884210aaa155c1ed809504f216d40798d76884310847308467078e02dc24191448843112423383c70df60f6c04a85b5084111ae890914d1aee17a48a844678d6a119a0a0c2290281119e37d83dd01550f1e37d82f101560f7417886fb2fe2501c24180b100c25e4c00c83e10aaa306423a967682835f5c0a083c688cb205c055445f89ae3812093c4bd024d1156178828c86eb02c4289837488a34d7c414903a86eb01848f541d385e202c400c806185e21bec03083c5016209fc23a8d0308925b3c20784110a423c445c584511d1a074a030c6fb04fe11543f887fb0d521ac412286d900c20dd222ac2f10df60902228c2f1078a02c419f444f8e5a0b62225d93730551126178835887470e8c9af43e18df60f82221c0b31a610dce1b98d84883b1b5c20e42458db20404122442f90b61eaa216c5530c120752213cc5d083f34c403d81d6828309a40a0424780ca0ea2011c023048d10765128450809f008c027424580460912066c02301990b1601182c4831b008c0c641fd804607f20fac02303e90e060118380882b008c27240f5804603d20afc02302bd104e512871e812b008c04a4243944a090a1ffc0230b750ff60118f2087f7289440a43f9804642d21fbc0230a55050e512814282c328940b040af944a02ba046c02301190fae01192ee878f008c26843c180463c320c9c0230325085e0118216877f008c1df43bd8046131a1dbca250b790ec601184aa840b008c102411f8046047a10ac02304290ebe0118752875b008ca4a439d80463aa203ec02300f90206011808086db008c1b64395804646aa1c7c0231a3d011e011804687132894297437f80461baa1beca2526710dd65128aae8207008c08143738046323a1b7ca2516fd0d8e51286f886b3008ca0d434b944a15fa1a2ca2513d90cde0118bc88667008c66e432d80463212195c0230a450c9e01183fa864b289463a431f8046342a18cca2524d90c560118a908623008cac842f7804648ea0f7ca2503dd0bae01185d685d3008c5c342df944a2e2216dca250c6d0b665128a428453008c11442d580466372163ca250f950b0e01197f4856f008c3e642b3944a1a82155c0232c690a7e01196248517289417b4283944a0b1a13fc0230971099e011828284b7008c4f7421d804627aa017ca25005d080e0118baa83e7008c5e241e580462f3a0ebc02317cd06be0118bb0835b008c5cd41ab80462f020d1c02317bd06660118bda8323008c5f0417d80462eca0bdc02317e105c60118bd082df008c5f2416d80462eea0a9c023174105060118ba6824f008c5e9411780462f6208ac02317a904364e785b516c5041690b8777145903f6acf8687161903e66988c7d0b32349205fc11714610036044800c816b569c0ae40ab80460cb2050c41525f652a2049c8570032555c95f831306b1022624284b50112001c258848105de176404980d300320194050831700d214c405583e9024102ae58f915c814303e40a040938df6022492a870108160d348ea837910a212d4512848105de18a45c685d90962001c25389e70f8a55a48b28a350172019484c83e9190a024cc2680bf049e4a5c77d4093896a192c68f886f27661d8c0504089896a022491d80932b0502263f784b50156024c04488510902034c15582ef2b2102ae04491d481434b54086409381f202261a783130d9e12042588317000e129c25a808901a66134183809301a2))) (q (ReplayFast.packedGroup 6 0x106433a8633052d024e09d80930962088c06d8531042a1c0442b80650112354c0a48313265e02a408f4149888e4c8439387b3288e02a47098c210fa104ee04986f3074a0ec41cc879106f212c411184a701b661342988141042a215c64382b102620c4c1e882a711da190c0c68013003a076c55d807b02920dbc3c085e281b7024c10a87010962001c37d86dd027606ec6e597af26e60de4111808905621f74170831326e208e41a6847d15de123c06d41bb8276024c10a87010de6215c258935f22f232340e18551241e2a949eb8757037606840fb82ae8377070c9b641a18b6a158a09dc093042a1bcc38084a710ae12c400386fb0e861e7441787892f5e0a3c09d82f7000a071441787cf05b1024e0d08701012606ec1a7821283431c0442b87a70eae024c3d6837930f606842588e6b02364b5c31a41bb8342024c38084b126be095c3d68379038206ea12bc7010de6095c239917926be215c2588d5b2a3a4afc7e98aa50b0608ec51442578342085438086f310ae095c13e8d5b257d09f656b878b105a1d9212bc701048f356c3d641a18df61c042c281a10e8646620d0c4b10151024e10a870110ae12c437d847108fa024c1238257281a1e9cc3d88050eae0684b3b89ce83430de49b881a106cd095e1a78092848f356c049c701042a024c0f7c1ef26bd024e04997ae809b004402641ef8e02419c02181ef241e225c17e93ed0eae070c8d04215896208541bc82472f05085638084b1042a094411197ba84a312c418f42478e0212c42988215074a2b8412842158a6212c4a8e91f8841b005c992404f9cee3864423804e83d7001c034813c83cf083401a41bb823639aa068c0e50225001e19a800680234d7c006801081133864738884d009d001e003840b01a1001e0038089048e034206dc677180e5e82044c0d1001a102c1bc808905de0ac2068c007096206ec1ed82ef0902034c19183070376121406880db009a08541418a1c83770bbc04481e703760ac20f3c069037712c418b82ef06220064090848101a60a9c1cd855e836b0eec40f41058e266252026c00d009a0c940f3404d801a5ca201fc22112de0bac27c403da6be402201dc37505c20d62018c2e107c1006e804847308ee11c49af82f700360b84026813d2596090405584d5060a0c0ca298715079a0f3c20882790b8e0adc23682570a4a4f5410b89cf0eca110a00dd00926be065401a847108ea44942398477003600c425284632226413c082907d02d20e8c4e7403188e6444c239900926be006c13f991f032a00d42388475224a11dc827810520fa573488895bb09e20b0a00dd00926be065401a847108ea449423984772226413c082907d008206ec01a8477094e402417b935f007611c423a912505164d7c36e842b1226261c88b8c072a5e19bc87082e50589002637d801b006a1094248900926be00d400d803b036a00c483e80412b9a06ec004403b8076413a004d111006a109437d9125201200f421584df122600244c3803f231100c637d81b5006a00c44898987222e00fe21286fb224a1b74925910c807b1bec36e91172a36443200dc1b5006a402401f81eb0dba1bec2588011000e02249af8477090a0bdc3d888112a920c7413e8531038641f401e86fb0dba09c435383eb003509f6888806b0d4e1d9488684f116f907ae804935f053a402401f903b04fa03740b082fd0f6209fc0f583bc84fb09f4804429da012602413ec2f72b0506d6804935f036a12c413e8608836b4024365900922f24d7c01a84250f62258c26e805b0e0209fc335848908ee121443a920f1496207441292d308c2431404a81b50665076636582ef03b109f6242883083b317643654035806a4422057c05f015e4bfa0aec3c506e902d61aa8339234100d6804815d2b9a402413e94b1016a1eb488880350c4a34ba01ad4b1090211f48889067016a1eb49af847100860bdc0ec84eb10fa1d94279910d006a0f0439a427da0120574ae690092eda0574ad394b120ce1eb419e826d8d4e34ba0d9c1b3067d099e9af826105aa3c12029c3d9067d0146028805328f509865168b6309fa003a0cbc8bb0c7a19143d7405782aa065c02b83aa849f10d49b04245aea659d440982a4846f004c00e830b04f60aca117c27f044b11c49134223844614c41f383dd265d088e111822e80db01b4007422387ce0f741f4802b0e86213c11b826726be155ca9c82230dba022411282f50d9e0edc2e389ab27ae1f1c1a6824505da146c4f28b510f7a0c1c90b874306c6183c14e8ae6848b2ba4176423787ce0f7405583a507ba14c401587430112089402e86cf076e17fc23e80d309aa06248c2422f87ba14c48eb422587ce17f2111c3dd07ce02aa109c09301a5049e0938114840b505c696418b904a062a04dc6fb013507bea58823682c3036c0b041e981625eba0ecc16905bd03ee13480fa82230e9c08841d38d22467a0dfc82b06d506e637d92548193032488241b585ce55620d1c6fb2fe10026004935e833f0b8c117418b9046062a082c4ff04f9026e163809a80af00e402b40eb8962198a056c3e5015501b61b285031459003600685ab0b6603ac1d28169072e0f4c03698492a521f546189899059101b6205980907ca0de400685852fce0f4c1cb85ab0b6603ac1d28223042600ac0828531103e0c7c05687bd242e) (q (ReplayFast.packedGroup 6 0x6e006801b00c2003400284b10a1a013403f8c8900d20064804817500ca001cbd78b9907be4ddc8f8808503fe21441ee907d15aa0c8c1a9816316b225bc57181b880ff01a40308065001a001c37d807f0096388cbd7407f801a001c37d849100fe034a034c00d000a12c4286804d00c20064298911325ee0f741384061801a12c4002817500ca0c4c00d804f009600961f38024809f1bcc38184a7001a001c37d849101a6635c15482a7031e4c842f785f90026007406b8388809754c4bd74025863a0014258977904a1008e002831d00d1008636e8c8919ea33846778a6d040629ac9fb400d800a019420583a9001a012c01082e10646008c17b917920ce071c831804300b60e3c15b834f01360b4c03081f880470084170800500ca102c1d4800d069e008c03083ed0596013c01240618df60a12012c06500460d34002840b07524ae402587d32cb9008e205802105c2001403283a9001a012c258802307aa1c0423e8061172a013c0124061800a019420583a9001a12c400386fb139e2d8a027d041036900964e781b72ef24512011c40b000a01941d4800d06f212c41138701009611c423e840b000a01941d4800d00420b841f687d7000e0d348f18343069e065437d919f004644e48999081004a43ea011c701009611f43eb8007069a478c1a1834f000a019420583a9032a1bec8cf80232116453c0649157004b14045684023869e1bec380919f009611f40dc88510fae0d341a1840b00420b8419186cf000a01941d48195000e1b7433a869b1316262495a898f009e008c1768821002e009400f920728a617bc15697b880471ce4011404f85c2001c37d8a2d172a372a011d10120f604248264021800a019420584b102160d341a1834f000a019420583a9032a012c00386dd05ca013c0e694b10106024c238913100461fa4083835b226a44e43bb802080471bec0308c2d226e1b7408e921f22664204c608022812711f40254083800a019420583a9009e071c00683d10096010c1c0856129620d341a1834f000e1bec23e81030126417c025847d000a019420583a9001a065425886fb0106453a083c6fb0fb2001c37d905e82071b740e9924b130a246c1c18106809f0b941f3834d06860d3c002806508160ea400681950096001c37d86dd23c611f4238870100c230b4081811d023e492c4c2891b07061584027411f8df630b400391e30dba439c899908103fe067a08ec00720aa041e00386dd249626244c7904d20c2416c246904682070014032840b07520654003804b08e2003425886fb0206041c89b808320bd041e025847d0df6453a081c34d01271bec8454083911207fc27a8d5280c3001c37d806123ba47048ec90752156430a030c0070dba074c87791bb033e4172025c40b000a01941d4800d01260de425880070df60c8c367810300c214c464681cb0096129c1588c310e06396c1a783d505d2354c51a80c114ae0c1c2cf80831122207c2fc89ab06321242030c4b1000a488403283a9001a024c1bc84a705621c0c083806102174d5c72d41079c9605bc70b837304ed01860028065075200341bc84b102160184083832682170de4258810b1c2606442dc8e468217001403283a9001a0de4003810727764162083c00509622844b1881070215040e2588005244201941d4800d02820de46978d1318fa34ac203890912da29e4692409b85a60fb2049c065000a0c741d4800d01360f9c027c4b106f2089c0029221094e0504032804f139e083c1898093142226b42e840939baa391c73280931b69026e00286fb069e1c0c51a84b10e0218a4379831300ca0ea41bc8343069a0b946cf8065000a12c408d85550396381438d8afb0ec6026a06dc2e520f1024e3db874f0529022645f8190803701bc01a8425000e1bec00d8490800b0224205870101120c740448317000a215c06d8447012609e419d88ed06a63732049c09301120f742588443000a001c044831701b60f7425886fb020606240328b948207006429882d502bd036e04483db09620014bd7808907ba110a002c0db01120f74258935f05ee0044380805d062e0c7419d84a702063394a5386f303de00140e188fb010a35ec3b2859d031620ba002c0050f5a0c741ee86fb07920b640d082d708d247ea06dc0db0e020a3a06dc11d012602241ee88570962001c37d80d301b6129c18b8aad2f5e11f418e86f3003220bc9f680150c924bdc562855116c60b5480a40db823a034c2ae80da823b2a1404440db81a60bfc3308857099a1adc3c695a50b960b6c1aa86e7041a0d02049c3db0113024c00882150e02022426a80db001a5eba044c76b094e1c0410a80930022047408f84b107d2022400397b9309a052206dc11d0962024c1f480890ed6129c38088570de60854008811f0d320f9419183d3000e135496583032f5e295c1a1834f069a372c24790d30fba027c9b880db08fa16ac10d97a1073a2794b7741498ed6001c37d86dd242e06245b2834f069a18c4516848f1f821f74007813b88fa2d8a08fc6fb26e6613426a813a823b12c404983e9011201941f28215094e35a46ae8d8106f6047408f413b800e1bec82f86dd0f7a485c5b281890066105c02a8631069e0d0c1a690f12116467c0648289013a19640968866823f06ac6b48d7905aa4d9a06dcfed1fea403c8019017025a) (ReplayFast.packedGroup 6 0x3a435f884b04d20fc44848901120e225449c899924fa1264a4080710c621a5434989750cba1ed44bf835d10ca1d4421f41018e1a342207cc0dd039d03d695f82ff15d503ae34986952682259c4c888af12ca255449997591f9e1edcb9e939b0072053405d92bd217e1c1c4d0891b127625cc4319533099210dcae440d180e60342046c6730f6e1eec9274053897a143a00ac09508160334075801500a6102c140885f2e62423c09285ad0f5e1774271401581d6005420582210b460f6400c808d05ee45e429440eb802a102c05f855329c1033623e801480930fd43aa96c8802b0a0407a95bb323e102c42f80bf0ed605e49af83d907b603ac1e48015019a0c2c71596eb02021ea460c89cd0c3e305450797af19ca03e423f845b00920c0c1a58c7916c503e601b80f908d5040614694cf009e103496b82dd04cd033600a83d901ea56ec20580bf02f203341488a0b165d033600a840b01ea2ca41d982ec802b102c07583db07b256ecc8f935f050203d442f80bf02f20f843c4835305fe1cfc3a2843b105e033424093ed002a186408082d5191233941ef869d03fe3fd2080c3b90312304a066c35307c24b5438e82192ff615cc080832d019905ee1c88123008a5fea041c17b010505fe03f800882f70dc400d417987ce0f74006417587ce00320b0c0350cca41f40f3933682bf3a4c0bd8cc7040e0f7474d4155881600320a4c40b028b0b8400641298e261da207bc0ad0d2e00b206ad49726320cbcb9340c185a2289a056c0971ce202b462e80911c32030406a89dd01ee376a06ac0911c3203042e18e768183024470c81d7005a025c73880c12af2129472640c18c9a03040488e19012e39c40568c5d301232dc0eb802d025239dc4ee8689094a376c7318e4d02fe125a028c05101a103060568c5d01aa39dc0608dbb028a00b41bc81d7012e39c40488e19072e376c0068a61304614c4abc8e4d120a23bc13d834d06e24584149948b1cc5051606a8e7702532a1c01640d5815a0e9462e40c1812202de17a801a812334c404b8e71015a3174c048cb703ae0f641e48d871bfa03040ee84a51c9a02dc0748e770122310a05bc1d7012e39c4c048cb704ba00b472680e9279e468a056c0ad07920352056c0ad032a02dc0568379032a0f64698833f071a39dc04b8e71015a0de405f8e6302f20f646c38129196e14c40a281551cb105166fe8129196e07740eb8263032a030410088b1114e109c0d3412987b603560568195016d02b60eb802d015a38645308909112a098c0ca842724fa393404b84a51ce102b6205841f0252402204bc097084e02b404b8c5d005a075c13580d52cea112c4b48235114e069c72c81550315035604b95e2815b025c05680b796aa34c2056c0971c32578cb1840978b92025c29891f50b9202b40548cb703ae00b406a83d91b0d02b61ed80970a6247ba04bc15f03ae00b42e4809700de02dc8ff8a1f017236ec056814527ba38620a2c26f0222216c1d3819701a61702056c1d7012e01bc01680b7143e36ec8ff80ad1bb632dc06081491b0d02de2e480a9016e16140b085c0816f025c6ad815e812f05140ba80b7012d05d60a285850b922364054414582be05141bc83a7230105160eb826b005a4a744b5889312ce22bc0568ddb1092092c0ea8cb70296498c6c38145079642bc6fe40f786f634c2056c15f0b9206141cf80ad02ea03dc70c4175873e1d742178b6a82bf39dc34581d7005a39dcb4a8971121621241358d3124d662d46dd8e19061e361c0ba815f03170f6c65b417587b6025a0afc1d701aa00b20a4c30f028b34c453a8e18815b09bc4134005800a02b209cc00504090496002842c823f0014117402d800a00b2066c00501990476002813881ff001407f410b800a07f2084c00503e9041e002848a81eb001407a4095800a0252081c0051ca903c600283fe81df001469640df800a0fe206cc0051b05035e002845881a700140c940ab800a085a04dc0052969024e002831a80fb001403e4083800a22e203fc005072901a6002837e80cf00146d54065800a0362031c00514090186002842280bb0014637404f800a1222026c0052041012e0028abe807f001414f4025800a38ba011c00504fd00860028dac803f001470f401d800a38fa00dc005028900460028240801b00140554009800a0ff2003c0e701c657e2002c70100ca003400284b10036001c037801100ba0074004938907ba0f2406f401d80ca0c7400e800510650076006800700ba01bc00d8009801a11cc004400780360194006801d062e0c4c0038ce5003e2e5423e80d2803f0c5c006800503d5001e00680190a62019400284b1000e1becbd78b9503124e24078401d8036019400680050962008418e80232f5e4ddc8f882a9054e17bc2fc85fb0c8e0bec009801d003e019c0319725024a20cc0ba853d071215bc01f4023804a008600680050962001c37d80190646157c2aa827908ba0f240c387f706a6008443c8189059e485a010c4b104160c8a00dc065001a001425880070df6018401180190abe15540268187009e006c191804b07ba09e41e492f70fee2d8c010401b800a03bc00d404f800a12c40068061004600642aa801b00ca03bc02740238046006a030c01b00ca0014559800d00ba004400d8065000a12c4672938907ba0c5c04294a70ec9)))) (q (q (ReplayFast.packedGroup 6 0x5bb48914035805a344c01f935f038632340e485530a9e00d4b76806122465bb4c04917905ee10cca5c906320ce20d42f9805b0d8e139c2758a47016a07e427785010b46472201fc03f02f202b4706859900db602464f403f807e01842a9854d1c1a311c7079015008f05e405685a30b62384433f8c9e807f344c2ea902f208630c41298b9d201100ee35f920a80631afcae49273241500be2a7827b030e14b4a5299230ebe168c8ad40298e4e0e943d64027869e467a000c34f069a0d0c8aa90890002440a007c00f02f203da007c02f0ed60514b768027001e00c41bc8b7707ba05141ed8029015a00bc3b596ed004e003c17086a7016500c60a28031005e1dacb76802d004e0b8420583db232601f40328657031a129404940379826348c10481ae805f00bc0a48145002a05e407b8027001e5bb4136402f818a00bc170800d07ba0b840068027001e03dc221803705ee1c44aa486cb0d4d00de170844301ee0034013800f08165f72017c02f1cad00c61ee8144805f00c40178e6f028a5bb4205816f005a003c17083e306e634bc86c91fe806339bc0b7802d289202b2017ce6f0b0e16547348cb50f8e4e5c0114027801e0b8405881790346009c3b59313028a0574bd78145005605e41ed8029894a00c2013c02b05c206140a282e102f2068c989800f02ba07a4697400f85c20034007802702f200a4c04801505c200bc1da804702ba129401880ad07be0fdc397837280630b84195818e8053022c02380a50062009c017800f05c2003400a96ed005100c60138727001e011c170800d09aa005483391cd0d96010490b806d00c5009e023802f004e00c40bc80f720bd00c601b82e100620dd4006403182f200c201bc02f004e011c830402f808e0b841bc80b100220c040524027808e009c017808b06a628b2017c2e1001e05e40d18027001a3fa400a83db06a601f48aa40278116011c013802f007628b2013c349004d00be013802f02f2011c01b82e1211a022c5169127051a45ec01f89db121e246c879913929ca15840a39143025e0efc52c403f801e449c84684ff0baa4542017c047005e11fc0458a2c805f003c0bc82e10c4e1c64066800c804f0d54007817905c20034008801510be0c2408282e10456011c09e82e1001a0f6c007801504560bfc023802702ba01f490b402785c2003c00c85d5001e0b84006885f00220c24389801502f2011c01b84910c4600b4195837305e60e340ce81ac801f0514045802b008e00dc17080a5001e009c008803f280a1df43bd802e807f0c1c208935f20ce0bdc8bc88fb092214a42b8851d007d009e013814508163342013c1450816009c007876b08b9003e0a2840f0822102c170800f00220c24183808f05360062047c00f006e011c01581450822103c170801106120c1c14d86d30816009c9af90670366458424880ed105900be51682ff242d003e1708121015e011c045802b004e0d940528145080200bc0078129072623c495a808f05ee4782047c15b025e2d9a007c047011600ac0138365028a102c5b3812f05ee062417f8253077228b412a800e805f02bc023808b0056009c0a283db01fa2d9c017848f02bd00be023808b0056009c1b28145081604bc0178919114204340ad402f85c200441848047011600ac0138365028a0f2420784110816023c15082a302760d54516813f037e237c91a802f0b8e14a40078431058d04ee023808b0056009c1b28145081600dc17f8349242e0624b00800f0c4e010c0a1408f85c200441848047011600ac0138365028a0f24207841108162b941aa82ff242e0624b00808e81fb02bc023808b0056009c1b280a5028a100407e8129072623c43418b668253011c045802b004e0514205810d832a4d7c1dc40fd804e011c2478d2e815f011c045802b004e0d94057800f09da2d9a057c047011600ac013836516ce13a409d408fa972003a02fc47d05d9009e170800d068e0d34045802b008e0b841ee83db011e0044183805f05420434920802706fa155a047c03711ca008a02fc01900be060465d4029831200a490b408b85c208aa023c2e100220514205808f008e0b841ed8311015e005407e85ef01160ab452f855a81fb0514023841107ba02bc00a8309136902be0a28481008e1044207808f07ba0c24183829b0e26121434080af0e8e4b5404a40af85c205141ed83110816023c02385ef0e8a022c1568a5f0ab1023e3d882e10315011e170800d0022427c04783c906120c1c0268411081e0d540df85c7027e1fb41b488df04220a8c3ed80af008e14a41638577165e0254b7684870c5102be7db82aa806f11d423b803705c22d1c0528365015e1ef48f1847308e2003c3fc800d31ae2d94214891911022d0407e90bc815f0b840068b47006e11cc23886cb0ff2485c04a8062806f11d41708b4708ee04a490b80a506f211c42398353145a09843bc80af242e003c0c480370bd104a61708b4708ea11dc238847305fe098400680fd812a5bb2062c2e10299029617084cb0019022e0478279079202945ae88c7037a1f0c2088193011603f40628128832709e404780a5118e0c44156801104665ebc1ee80b918ce063c6724121860e0042047c1b107b604840478018831f31f40c6c0ef1a4634c42db81ae8317013400c4185802a00320a6c3db001903a60bc80ac80e3) (q (ReplayFast.packedGroup 6 0xfc144809d008a11f48894045825e13bc20d8a3f03361dac0ad80c311324344431403fa1c2432487693e708f2355201ac6170fba07fc2ef86cd21d100c6b768179052100be20596ed081a090a014c0232f5e118c472401d805a003c6c2805d035635ec00e8d80804b195c18a402186e2008a00fc54f24f21144017401d8e5e6092009c37907420e5c009867900ce06447378d2b0f2e3752005d05d0c2e0b8489a82990fba4532001ce0d00620794009800302ea002c01685870a664d044b28955003e00740568c9f1c1e1d64b9e401f806207940098003001600b42c3934112ca2554299978d07a6007cb558de8803f12ecc718e0e801700b4005801d1c2200fc006400b806205d404b803103ca000c0a2800b12ce22bc706859304d635a464f83d11bd21ee498c84fb268d0076001978d0061002e9a094510b263282001c00307ce05146b44003806a00c4025800b0006050400f8ca30b9e25ac449896512aa24cc0098d13028a009400e8b251642329c0108e371c5a011462780291c62638c52584bb028e10d4b5592ed2b9237bc8f880f11c4100a64b5889301a226644b289551a32159c02988070f7619ec32a8651005210f2012c01f1c22000c64f80350062012c00580030282007c65185cf12d6224c4b388af12ca255449980131a2605149cd973d08a612ec02d98e3004a49ac706936b098235bc5898da9008e386c0248deb164e13bc98c4049b19e012202dc0310096002c0018141003e328c2e7896512aa4e6c20c803500261dac02d810318a62c3c075918680b700c4025800b0006050400f8ca30b9e00d44b588931a2601146234049859a3402023d48f2b36544cae48457017a1b8a022c07b0fc21e9409c40358062012c00580030282007c65185cf12ce22bc4b289550026045c08a81532e7a077c25d8171024e638c40481ac8007002c0fd801f0062012c0098d13028a07940168b07161603ec6b48097290638443db80dd004600d4349800303ca00b4c15896512aa03ec07991ff046201ec9a88c4709760f4cc718de91c1a3f147074003892660ac4b5889301a201142b58cfd1262223400194e2808b08c40f181e1089601dc443403583ca00c407d9186803f00c46898145003e079403d8d69188e00d401fc5ab01f100d6135804b005a174c9358967115e259447a809716162c1c0398077193e00d41e88de8806b165c551931911fa525c32084ac8043012c00e81171b5e3824c15401f803e327c005802303ca00c4025826b0ba625ac449810f017216ac0e7935f003607b4089823501c225a44a586d927560be425d84350a22383c28b9012803f0794056800b045200c402585d312d6224c08980e7021e344c0a2801f005a35a432a86511c1a2c2c0fd83d11bd23f9447e8035164d007e01885970026012c00582290ba625ac449811301ce344c068959b028a007c01185970452174c4b588930226038c073823501c2043c4b4894512960be421a802d1ad25da4c5b88130d761af428a8e0f0042383401686951616165c3f08c4731c60f4425d8de90a0a23f401ac72b1a110086016869516162c1c05e94a90142243c706813310c61cac2618506803f1ae4aba801f0db20082018c00b1c2500a625e8587268225ac44980d1133225944aa884924fa523c2ba948100ee027c0468d190ad2078444340139c2e002c002814103ca018470993bb005a0914bcb80a31b4d002e009800b00de00b4706802913ba371cc8f8179015a20f4c048c9f094a168c7058e110d7e012470783a527bd00a60bc80ad1c1a385c3978061005a20f40f280131a2612947058031234610d44cb802f1352383cb7f874d0efd004e0058d1303ca01ec623400b80da05e4056800b0b323832005c02d002605e4056883d03ca03ec706800b323e277425285a31b8e382c70886bf26c2012421a8a4b1c1d002e01680131c1a05e4056883d00164d7c62390150b46011c7088e0f0f6e077c0148727119900a62a684250246053c61f804f25d5004e0168d13094a079407d8e1713e6382a005c03f00b611c42ed823f047621640bc807d00161e141298621264a24bc00b8aa50afa0112005c035001600a401f805b00fa11c42ed885900261e9ca0687571eda0ddc70640139a2600d4005803f10b24fb4009834f162a5eba03ec03f1a26002c02d84a5047a021cc26809b0f265eba02dc03f006a11f4854403f8052002c01a802d03ca03ec01f90a91c1a12942d18e0b049e05ea01fcff704f609d499f8c46805300d4014804f007e42a402d85a325d5016e014800b006a00fc854847d05fe0924706403f8052533c01f40458d5a0034c70801a807f00b400580290bb6096481782ff206a05e425281e5015a382c41e87dd269500a6014827b006a00fc0059091069a402201fc859007d00a642c8035005200fea2a83510fc900a6016800b006a42a423e903103ca03ec0bc80ad1d9a052c42c8dc70052311c84881772012069405888a320660d4421c9034805305e4056883d03ca03ec23e9809193e12942d18e0d1c16384401486bf26c240d40248435008a383a005c0351a264d7c13d803f10b203fc4ee800b00b60d3495f882d014d002e9af991f090a002a02dd35f13ba216413d8d131ab603fc95f80a70b5a22ca01fd35f04f600d4b768061007e418c1c286c715ee5bfc8a3403f80c2) (ReplayFast.packedGroup 6 0x42023d0d7002100e66338010806351fc008402796b2004200dc30d0021004e18480108017117c1aa400180023234205800b0002014c006400b80360bd4006800300020de41a1834d069e0f9c1f2804d05ca009c01b8905119223bc00580130ed60e64018829326e6295c5778fed1b9657ec38488d5243a263c4c287371466046423e93708063000c298837905720cdc1b68427291659f404480030a620de42a680490739004e1bc800d07ca000c01b890511920d3402691e305ca0d3c1a1801b05ea0ea41ab801305264dcc52b8aef0a8e57ec43788d100da1bfc02b4013805a0ae401282ba80170de400683e5000600dc48282e5009a0f9c1a7834d0686006c0008531072e0e94005854f0152004a005c8c923c60bd4437806d00160a4c15a805714ad002e01688ef11920aec32b971b1bb1000600080310016356c69780ef108600c49af81c70006087c69b83792ade2414477804719fe0a4c8b0948b1a4d00c61d0800480170d3400683e500020014177801b05ea00041d28d2f00060e5c0ca837923c60d0c1a783e705ca0f4401b8cc100e629ec0d78cff1a1e08b453f8c7d120a242405d8269066223bc44a80510e9500060aa80011ab601bc1bc8343069a0d3c00883e507b20134172935f233e0bd40018195006e241448488c9112a0ae415f8293010600c408d8039032a0d341a1800b223e421456d90fe8073441c8469093224d002e1bc83e5006e242444a8d5b001500c61c2803120be455c8a480c9211643c489694db025a00e420b8059315a2682018c03120b2002c8304031870a0a1c018800b21d6421489490ff24de0182018c28721e6441c846912f025a00e420b80590bd5002e037877702de2434725400185c20d0c1a6834f00220f6402682e5233e0bd400191e300e6016c005811b000201c402f809d03e219dcafd90d50cae235c90e888b122e254c4c280c72952537403d93cb0a96447a005c343069a0d3c02682e500220bd4039837907ca0f640018037120a23bc1f3800b006101ce7f5901b2026406480b90071fea51cc802403180060de401880ad06da04c49e5807b032100c6016836d0062195c18a839910b2053c3d383370f021d241b0403188fa46ea005c37907ca0f640018037120a2324480801107a20b9402683e7069e0d341a18397074a00c423e84710015017e87590f320f253fc86f403181ae4ecc8f182f506f2230413d81d10306017c036805b00ae01c4056802d00ca195c32886df168a37ec01883ee8003454c000912280e3452406488392115015e8cf915321de027402b406da3c63fac15c9019200e3fd4802900d050e018602c812d082e17aa02fd1f128c5016e8239061209a4174a7f905880af0aec8aa9103211243bc0a8912a80a700141d083970a620e941f383e519bd012e45a88f5132200ba005c003005a212c0568037120e2664107806b0282195c8d18e9f00161fd2024d6b118a9011e0d7837900de102c041800314b6348a020c1c10082006a021c043112e072407f40418082070c5ac83212076091c060844e806f100cab78108806b028c00d4005800a0f640224005982603bc0018265000a00dc3b581af01d24e444838999094a29ec53f80351a4500de0d78047001a001413a8d2f1826000c0779711120e26644848939112a241445389010716099442583f102f229ec69885b107ae343c25280371a461afc9bf95c924fa00ec1f7809f00ea09cc3b8874d0dc605cc0d4404798fa34bc609800301d25b9c692400582f2304c00280471aa2000c641814519de0f4468881dd093a394a023c00304ca03bc024804724ca4e42024c00325ee4c32023c16d097e05f2022c00f19c900fe9af8c57032234ac03d8387201100be3dc802e806b01c401d40318d2a1ee4671810128b500be06a87272579004600883d90035005e9ee8e52801300240aa94b1001200c400c400985fe5bb40178031299e1884a588009006a1e840bc9887125e026c08e876d07a21ab401f8621125e1e840188253002e033c7ec824d02fd005e3109207002e026c01882532152129411d823d047e11c458b807f020e15f201fd4b1299e00c4c43856d12ae168c0674035a99e0d5419780312962075401783e707ca0f4450b8156801300c4a589013005a00bc0188253299e52c4326803506f2026c001803f035e55e46918225001100fea5894cf04a600c401796ed006a0de401f802d0006194c480819504ca212c1f8809b22c60b8403d8079001212041cc833702ee056482c811f032a096c10e8a7d094a0db40cc809900ad00fea5894cf04a600c4017803500060de4016864d157a06b45649579026a315a01ac1d5019604da017c0310c420bfc01740318466120401a906104a608cc01894cf18620b941aa83d1167a00d484694b12036446486e90f32286027420d812f00be4f9a01ac031299e094c618823306aa0f4459e80311862533c17882e50902094ca588035222e406482f90db211643c48a0809d083613bc5474035846652c42408621006a3fac0959010806b185ca5894cf0902478c0188c3105ca00d482790472096415c51f819b051219dc20d84ef0e0e04bc3b5815b0cd256b444c40358c2e52c4a67848123c630c4119803105ca094c01a80db210611f484382ed0fba4ef451940358c2e00d401f847d227900fe20d84ef025e))) (q (ReplayFast.packedGroup 5 0x2124298807b202e4064225959b200a039400398e711ae403c49198d71346403202cc00d00aa19341ed804100b25da200ec00d10b62ca43d487572d050006000801c808b00040224059800207ca02bc0010885015600080d880a700045a8404b80020cea024c001010901060008c88807f000419f403d8002252201dc0012d7900de000805c8033000400c403580024d5a019c001214100c600082d4801b0004006402f80023612016c0011ac500960008d78802f00040d540138002309a008c0011b01000e6be800180220014000800300260f6492f4013805a5bb4002803d004a4452001c3d9016e000c1f38011000a000417782e505e20f441f28081005a02b49c8890512122404481890711de22d447a89911332004c07a8059002e00fc42c80bf0fca171c02690910f021d24885803d222e413c870841700aa00cc19b82890bd60d841af803b066212946f840178006005c01e93cb06d9005e0018005070e4f2c60140138102000c002853100260e1c01e839d2d620db2009c02d180631146298599005d0046000801102c605ac00b83d90026070c8e6804105fe1b2c7ee80df00d1004e01882ff0c9a005c1ec801102d6000401a801102d2005c1f380a907b205040138003005a02b441e800107a20d1c204801325da241429888c91fba01ac9ee804918420a4c15d403585fe05a413d85530fca0acc7ee8237307a015a018c01707b200440b581690002000c01883e700020f440108531002500c60b4827b0aa6216415997ad046e2c5402b4017802205a4b76814b00020bc41ec83d107ce0d4c0018035015a00dc88a91172232242403280630e5e1f7445a825f263237ea008c03100020f64001801100125bb417f80170a62154400591be802f004400081d903a900461ec800307ce0f9417280310002018400b85310aa2013402d801122f20864029974f25aa394a009c141005a02b40548d5327224bcc48489011206012c6fb401180022d7405497870022008c34e801305f216d200bc003008e07543d697ad22f2010c1a4801b25da47c452582190152138c00b4061800600d4056911500ce1c2c032403180020bbc01881252dd900c617782e505e20f6405b9809000200c42a98035222a01942ea8b68806309ec1ec804703aa27a4018806f00c220cc3d692bf10b2059416c406182c2445c87088cf209d00061a680b100020184205800305fe30c4004864d06f2046c03688cb120e30bc201406d823600141ce82be80c302c455e800080430d3439d40118042004202fc2f50021016e08f801080b31074008405782160042029c0d3002101460558010809b21bc008404980fe) (q (ReplayFast.packedGroup 3 0x13c00483db0aa2103404a800b004e25bc96b8033002e35da002c0012dda003400080050a62013c326805507b6088c2068031081e0f2402080111092016466d86b912d21a9446487d5057a0a4c011805100721adc0294001800200fc0238013006e00d48a34013801a09e4bd6885b022203fc29d80950042138a000c00d07ba0002003c005006200bc009838d201100060038531001a00040484007801a00741ed80070a62015c009804b0aa20f2401480490079007600683db10b64d7c0e1804305ee45e42a8801d2a5602543c492d50c32005e2da804d00a1001e008805f032a00149af97af09aa00ac00b97af00aa) (ReplayFast.packedGroup 2 0x34205800f001a00041e4800d002a05e402296ed006e024401683f30f72000c01f9147003e00ea001c00d002a000c9af80068007003400a802f00aa153c252800302ce0092000c00f0002001401f96ed001a011c00c82ff01ea216c8638fdd0792103417b882d2a96006a002c001000a5bb400682ff02f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38667 : (runProg 6 (evenMask 217) (s38667,get4 s38667 0) p38667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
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
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6181 := (m.poolC false [17, 24] [30] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h82 h84 h88 h90 h94 h100 h102 h104 h106
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38667 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u94 Z3222 94),Z6747,(R u1 Z3 1)⟩,⟨(R Z692 u30 30),Z4034,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1606,Z4910,Z1606,Z1606⟩,⟨(R u113 Z2534 113),(R Z5689 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3359,(R (R Z7045 u18 18) u82 82),(R Z164 u36 36)⟩,⟨(R u79 Z794 79),(R (R (R Z4216 u36 36) u84 84) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5068 u84 84),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2731 113),Z5834,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3614,(R (R Z7223 u18 18) u82 82),(R u79 Z346 79)⟩,⟨(R u88 Z1156 88),Z4502,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2155,(R Z5239 u84 84),Z2155,Z2155⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6091,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z539 79),Z3794,Z7651,(R u79 Z539 79)⟩,⟨Z1402,Z4694,Z1402,Z1402⟩,⟨Z2345,(R (R Z5378 u36 36) u100 100),Z2345,Z2345⟩,⟨Z3093,(R (R Z6230 u18 18) u82 82),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u127 Z3252 127),Z6778,(R u65 Z26 65)⟩,⟨(R u94 Z716 94),(R (R Z4084 u36 36) u100 100),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4936 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2570 113),Z5731,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3420,Z7114,(R u1 Z206 1)⟩,⟨Z960,(R (R Z4275 u36 36) u100 100),Z960,Z960⟩,⟨(R u104 Z2013 104),(R Z5141 u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2777 u38 38),Z5863,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u88 Z393 88),Z3647,(R (R Z7253 u18 18) u82 82),(R u88 Z393 88)⟩,⟨(R u88 Z1228 88),Z4549,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2229,(R Z5267 u84 84),Z2229,Z2229⟩,⟨(R u113 Z2956 113),Z6140,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z583,Z3842,Z7758,Z583⟩,⟨(R u90 Z1432 90),Z4757,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R Z2374 u38 38),(R Z5436 u106 106),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3115,Z6480,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u63 Z3268 63),Z6877,(R u65 Z63 65)⟩,⟨(R u79 Z745 79),Z4140,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1791,Z4987,Z1791,Z1791⟩,⟨(R u113 Z2632 113),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z261,Z3467,Z7169,Z261⟩,⟨Z1023,(R (R Z4330 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2090,(R Z5173 u106 106),Z2090,Z2090⟩,⟨(R u63 Z2815 63),(R (R Z5962 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3706,(R (R Z7281 u18 18) u82 82),(R u65 Z447 65)⟩,⟨Z1287,(R (R Z4580 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2255,(R (R Z5296 u84 84) u106 106),Z2255,Z2255⟩,⟨Z3002,(R (R Z6175 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨Z605,Z3880,Z7815,Z605⟩,⟨Z1490,(R (R Z4789 u36 36) u100 100),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5495,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3140 63),Z6608,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3316,(R (R Z6916 u18 18) u82 82),(R u65 Z118 65)⟩,⟨(R u15 Z762 15),Z4176,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1897,(R Z5036 u106 106),Z1897,Z1897⟩,⟨Z2684,(R (R Z5777 u36 36) u100 100),Z2684,Z2684⟩⟩,⟨⟨Z300,Z3540,(R (R Z7190 u18 18) u82 82),Z300⟩,⟨Z1076,(R Z4444 u106 106),Z1076,Z1076⟩,⟨Z2139,(R Z5196 u84 84),Z2139,Z2139⟩,⟨(R Z2880 u40 40),(R (R Z6035 u18 18) u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z486,Z3746,Z7361,Z486⟩,⟨Z1366,(R Z4650 u106 106),Z1366,Z1366⟩,⟨Z2295,Z5348,Z2295,Z2295⟩,⟨(R u127 Z3057 127),(R (R Z6204 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z631 15),Z3988,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u94 Z1541 94),(R (R Z4864 u36 36) u100 100),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2503,(R Z5634 u106 106),Z2503,Z2503⟩,⟨(R Z3199 u30 30),Z6691,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3234 63),(R (R Z6752 u18 18) u82 82),(R u1 Z9 1)⟩,⟨(R Z696 u30 30),Z4044,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1630 u24 24) u30 30),Z4917,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2538 113),Z5704,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z172,Z3376,(R (R Z7050 u18 18) u82 82),Z172⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4238 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1967 102),(R (R Z5078 u36 36) u100 100),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2743 113),(R Z5842 u106 106),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z364,Z3618,(R (R Z7228 u18 18) u82 82),Z364⟩,⟨(R u88 Z1162 88),(R (R Z4514 u36 36) u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2162,(R Z5245 u84 84),Z2162,Z2162⟩,⟨(R u49 Z2921 49),(R (R Z6103 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3814,Z7676,(R u79 Z550 79)⟩,⟨Z1412,Z4712,Z1412,Z1412⟩,⟨Z2351,(R Z5390 u106 106),Z2351,Z2351⟩,⟨Z3100,Z6256,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3256 127),Z6827,(R u65 Z30 65)⟩,⟨(R u15 Z727 15),Z4098,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z4944,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2593 u82 82),(R Z5735 u106 106),(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u65 Z226 65),Z3436,Z7133,(R u65 Z226 65)⟩,⟨(R Z965 u84 84),(R Z4285 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z5149 u36 36) u100 100),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u102 Z2787 102),Z5868,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z406,Z3663,(R (R Z7260 u18 18) u82 82),Z406⟩,⟨(R u88 Z1232 88),(R (R Z4560 u36 36) u100 100),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2237,(R (R (R Z5272 u36 36) u84 84) u100 100),Z2237,Z2237⟩,⟨Z2966,Z6152,Z2966,Z2966⟩⟩,⟨⟨Z588,Z3860,Z7762,Z588⟩,⟨(R Z1445 u84 84),Z4765,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u102 Z2382 102),Z5458,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3119,Z6547,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z3272 63),(R (R Z6901 u18 18) u82 82),(R u65 Z70 65)⟩,⟨(R u79 Z749 79),(R (R Z4150 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1812 u100 100),Z5007,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2636 113),(R (R Z5765 u36 36) u100 100),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3510,(R (R Z7173 u18 18) u82 82),(R Z272 u38 38)⟩,⟨Z1046,Z4348,Z1046,Z1046⟩,⟨Z2107,(R Z5177 u106 106),Z2107,Z2107⟩,⟨(R u127 Z2834 127),Z5968,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z455,Z3718,(R (R Z7285 u18 18) u82 82),Z455⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R Z4586 u36 36) u100 100),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R Z2264 u36 36),(R Z5304 u84 84),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3018,(R (R Z6184 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨Z609,Z3886,Z7837,Z609⟩,⟨(R u94 (R u90 Z1527 90) 94),(R (R Z4828 u36 36) u100 100),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨Z2454,(R Z5601 u106 106),Z2454,Z2454⟩,⟨(R u127 Z3154 127),Z6619,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3320,Z6979,(R u65 Z129 65)⟩,⟨(R u15 Z766 15),Z4188,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1905 102),(R Z5041 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z5781 u36 36) u100 100),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u15 Z309 15),Z3559,(R (R Z7196 u18 18) u82 82),(R u15 Z309 15)⟩,⟨(R u88 Z1106 88),Z4454,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2143,(R (R Z5201 u84 84) u106 106),Z2143,Z2143⟩,⟨(R (R Z2884 u24 24) u40 40),Z6051,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u90 Z497 90),Z3760,Z7390,(R u90 Z497 90)⟩,⟨Z1381,(R Z4657 u106 106),Z1381,Z1381⟩,⟨Z2318,(R (R Z5363 u36 36) u100 100),Z2318,Z2318⟩,⟨Z3068,(R (R Z6214 u18 18) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z646 79),Z4006,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z4879,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2515 49),(R (R Z5653 u36 36) u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3203 u30 30),Z6712,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3239 63),(R (R Z6758 u18 18) u82 82),(R u1 Z18 1)⟩,⟨(R u94 Z705 94),(R Z4056 u84 84),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z4926 u84 84),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2542 49),(R (R Z5712 u36 36) u100 100),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3393,Z7062,(R (R Z191 u84 84) u100 100)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4248 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1975 102),Z5091,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2753,(R Z5847 u106 106),Z2753,Z2753⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3633,(R (R Z7233 u18 18) u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 Z1211 88),(R Z4526 u106 106),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2211,(R Z5254 u84 84),Z2211,Z2211⟩,⟨(R u49 Z2932 49),Z6120,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3823,Z7684,(R u79 Z557 79)⟩,⟨(R Z1416 u26 26),Z4722,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2358,(R Z5401 u106 106),Z2358,Z2358⟩,⟨Z3107,Z6448,Z3107,Z3107⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3260 127),Z6845,Z35⟩,⟨(R u15 Z732 15),Z4114,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1757 102),Z4949,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2597 49),Z5742,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3454,Z7158,(R u65 Z237 65)⟩,⟨Z978,Z4296,Z978,Z978⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z5153 u36 36) u100 100),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u102 Z2796 102),Z5872,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z420 1),Z3670,(R (R Z7267 u18 18) u82 82),(R u1 Z420 1)⟩,⟨Z1247,(R (R Z4572 u36 36) u100 100),Z1247,Z1247⟩,⟨Z2242,(R (R (R Z5276 u36 36) u84 84) u100 100),Z2242,Z2242⟩,⟨Z2982,Z6162,Z2982,Z2982⟩⟩,⟨⟨Z594,Z3868,Z7768,Z594⟩,⟨(R Z1470 u30 30),(R (R (R Z4774 u36 36) u84 84) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u102 Z2389 102),(R (R Z5465 u36 36) u100 100),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3123,Z6555,Z3123,Z3123⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u127 Z3292 127),(R (R Z6907 u18 18) u82 82),(R u1 Z90 1)⟩,⟨(R u79 Z753 79),(R Z4161 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1817,(R (R Z5013 u36 36) u100 100),Z1817,Z1817⟩,⟨Z2654,(R (R (R Z5769 u36 36) u100 100) u106 106),Z2654,Z2654⟩⟩,⟨⟨(R u102 Z282 102),Z3519,(R (R Z7179 u18 18) u82 82),(R u102 Z282 102)⟩,⟨Z1053,Z4422,Z1053,Z1053⟩,⟨Z2122,Z5186,Z2122,Z2122⟩,⟨(R u127 Z2846 127),Z5999,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z466,Z3729,(R (R Z7289 u18 18) u82 82),Z466⟩,⟨(R u90 Z1330 90),Z4628,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2278,(R Z5309 u84 84),Z2278,Z2278⟩,⟨(R u63 Z3030 63),(R (R Z6194 u18 18) u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z613,Z3954,Z7845,Z613⟩,⟨(R u94 (R u90 Z1531 90) 94),(R Z4852 u106 106),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R Z2478 u40 40),(R (R (R Z5610 u36 36) u100 100) u106 106),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3165 127),Z6659,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨Z146,Z3325,Z7030,Z146⟩,⟨(R u79 Z786 79),(R Z4196 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5052,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u49 Z2701 49),(R (R Z5785 u36 36) u100 100),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3586,(R (R Z7200 u18 18) u82 82),(R u15 Z320 15)⟩,⟨(R u94 (R u88 Z1117 88) 94),Z4462,(R u94 (R u88 Z1117 88) 94),(R u94 (R u88 Z1117 88) 94)⟩,⟨Z2147,(R Z5205 u84 84),Z2147,Z2147⟩,⟨(R u88 Z2892 88),Z6066,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z512,Z3764,Z7591,Z512⟩,⟨Z1389,(R Z4666 u106 106),Z1389,Z1389⟩,⟨Z2331,Z5369,Z2331,Z2331⟩,⟨Z3079,(R (R Z6219 u18 18) u82 82),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4012 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4887 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),(R (R Z5664 u36 36) u100 100),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u94 Z3212 94),Z6721,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3248 127),(R (R Z6762 u18 18) u82 82),(R u65 Z22 65)⟩,⟨(R u94 Z711 94),Z4074,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4931 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),(R (R Z5716 u36 36) u100 100),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3412,Z7101,(R u1 Z195 1)⟩,⟨Z926,Z4268,Z926,Z926⟩,⟨(R Z2002 u40 40),(R Z5120 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2771,(R Z5851 u106 106),Z2771,Z2771⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3641,(R (R Z7237 u18 18) u82 82),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u88 Z1218 88),Z4538,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2218,(R Z5262 u84 84),Z2218,Z2218⟩,⟨(R u113 Z2947 113),Z6132,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z569,Z3829,Z7754,Z569⟩,⟨(R u90 Z1424 90),Z4740,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2367,Z5411,Z2367,Z2367⟩,⟨Z3111,Z6464,Z3111,Z3111⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3264,Z6870,(R u1 Z40 1)⟩,⟨(R u15 Z741 15),Z4126,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1786 u36 36),Z4980,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2621 113),Z5747,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z247,Z3460,Z7163,Z247⟩,⟨(R (R Z991 u18 18) u24 24),Z4304,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5165 u106 106),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2806,Z5955,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z437 65),Z3686,(R (R Z7271 u18 18) u82 82),(R u65 Z437 65)⟩,⟨(R u90 Z1262 90),(R (R Z4576 u36 36) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2248,(R (R Z5292 u84 84) u106 106),Z2248,Z2248⟩,⟨(R Z2990 u26 26),(R (R Z6170 u18 18) u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z601,Z3876,Z7793,Z601⟩,⟨(R u94 Z1480 94),(R Z4782 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5471 u36 36) u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3128 63),Z6571,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3296 127),(R (R Z6912 u18 18) u82 82),(R u1 Z104 1)⟩,⟨Z758,Z4168,Z758,Z758⟩,⟨(R Z1892 u38 38),(R (R Z5018 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2668 u36 36),(R (R (R Z5773 u36 36) u100 100) u106 106),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u102 Z289 102),Z3525,(R (R Z7185 u18 18) u82 82),(R u102 Z289 102)⟩,⟨Z1071,(R (R Z4432 u36 36) u100 100),Z1071,Z1071⟩,⟨(R Z2134 u106 106),Z5191,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z2852 127),Z6019,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z482 u26 26),Z3739,Z7334,(R Z482 u26 26)⟩,⟨Z1343,Z4640,Z1343,Z1343⟩,⟨(R Z2291 u106 106),(R (R Z5317 u36 36) u100 100),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u127 Z3049 127),(R (R Z6199 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z617,Z3980,Z7849,Z617⟩,⟨(R u94 (R u90 Z1537 90) 94),Z4858,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u104 Z2494 104),(R (R Z5615 u36 36) u100 100),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3182,Z6676,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z155,Z3351,(R (R Z7038 u18 18) u82 82),Z155⟩,⟨(R u79 Z790 79),(R Z4212 u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1955 102),(R Z5057 u84 84),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2712 49),(R Z5819 u106 106),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3593,(R (R Z7218 u18 18) u82 82),(R u79 Z340 79)⟩,⟨Z1142,Z4484,Z1142,Z1142⟩,⟨Z2151,(R (R (R Z5212 u36 36) u84 84) u100 100),Z2151,Z2151⟩,⟨(R u104 Z2899 104),Z6080,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u15 Z519 15),Z3771,Z7646,(R u15 Z519 15)⟩,⟨Z1394,Z4680,Z1394,Z1394⟩,⟨Z2341,(R (R Z5374 u36 36) u100 100),Z2341,Z2341⟩,⟨Z3086,(R (R Z6224 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨Z669,Z4026,Z669,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4894,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2530 113),(R (R Z5669 u36 36) u100 100),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u94 Z3216 94),Z6742,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u94 Z3223 94),(R (R Z6748 u18 18) u82 82),(R u1 Z4 1)⟩,⟨Z693,Z4036,Z693,Z693⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z4911 u36 36) u100 100),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2535 113),Z5694,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3372,(R (R Z7047 u18 18) u82 82),(R Z165 u36 36)⟩,⟨Z810,(R (R Z4226 u84 84) u106 106),Z810,Z810⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5069 u84 84),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2733 113),(R Z5838 u106 106),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z349,Z3615,(R (R Z7224 u18 18) u82 82),Z349⟩,⟨(R u88 Z1158 88),Z4504,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2156,(R (R Z5240 u84 84) u106 106),Z2156,Z2156⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6095,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z543 79),Z3799,Z7665,(R u79 Z543 79)⟩,⟨Z1403,Z4696,Z1403,Z1403⟩,⟨Z2347,(R (R Z5379 u36 36) u100 100),Z2347,Z2347⟩,⟨Z3094,(R (R Z6231 u18 18) u82 82),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3253 127),Z6819,(R u65 Z27 65)⟩,⟨(R u94 Z717 94),Z4090,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4939,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),(R Z5732 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3432,Z7117,(R u1 Z213 1)⟩,⟨Z961,(R (R Z4276 u36 36) u100 100),Z961,Z961⟩,⟨Z2029,Z5143,Z2029,Z2029⟩,⟨(R Z2778 u38 38),Z5864,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3649,(R (R Z7254 u18 18) u82 82),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z4550,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2231,(R (R (R Z5269 u36 36) u84 84) u100 100),Z2231,Z2231⟩,⟨(R u113 Z2958 113),Z6147,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z585,Z3847,Z7759,Z585⟩,⟨(R u90 Z1433 90),(R (R Z4758 u36 36) u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u102 Z2376 102),Z5443,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3116,Z6492,Z3116,Z3116⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u63 Z3269 63),Z6878,(R u65 Z65 65)⟩,⟨(R u79 Z746 79),Z4142,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1808,Z4989,Z1808,Z1808⟩,⟨(R u113 Z2633 113),(R (R Z5762 u36 36) u100 100),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z268,Z3498,Z7170,Z268⟩,⟨Z1025,(R (R Z4332 u36 36) u100 100),Z1025,Z1025⟩,⟨Z2093,(R Z5174 u106 106),Z2093,Z2093⟩,⟨(R u63 Z2824 63),(R (R Z5963 u18 18) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3708,(R (R Z7282 u18 18) u82 82),(R u65 Z449 65)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z4582 u36 36) u100 100),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2258,(R (R Z5297 u84 84) u106 106),Z2258,Z2258⟩,⟨(R u90 Z3004 90),(R (R Z6176 u18 18) u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z606,Z3881,Z7833,Z606⟩,⟨Z1491,(R Z4792 u106 106),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5505,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3151 127),Z6611,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3317,Z6920,(R u65 Z126 65)⟩,⟨(R u15 Z763 15),Z4178,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1899 102),(R Z5037 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2694 u100 100),(R (R Z5778 u36 36) u100 100),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u15 Z302 15),Z3542,(R (R Z7192 u18 18) u82 82),(R u15 Z302 15)⟩,⟨Z1086,Z4448,Z1086,Z1086⟩,⟨Z2140,(R Z5197 u84 84),Z2140,Z2140⟩,⟨(R Z2881 u24 24),(R (R Z6036 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u90 Z488 90),Z3756,Z7365,(R u90 Z488 90)⟩,⟨Z1369,(R Z4652 u106 106),Z1369,Z1369⟩,⟨Z2300,(R (R Z5353 u36 36) u100 100),Z2300,Z2300⟩,⟨(R u127 Z3061 127),(R (R Z6210 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z633 15),Z3998,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u94 Z1542 94),(R (R Z4865 u36 36) u100 100),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2509 49),(R Z5637 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3200 u30 30),Z6695,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3235 63),(R (R Z6754 u18 18) u82 82),(R u1 Z12 1)⟩,⟨(R Z697 u30 30),Z4046,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z4920,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2539 113),(R (R Z5709 u36 36) u100 100),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3378,(R (R Z7051 u18 18) u82 82),(R Z188 u84 84)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4240 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1968 102),Z5083,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2744 113),(R Z5843 u106 106),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3619,(R (R Z7229 u18 18) u82 82),(R Z374 u24 24)⟩,⟨Z1167,(R (R Z4515 u36 36) u100 100),Z1167,Z1167⟩,⟨Z2189,(R Z5246 u84 84),Z2189,Z2189⟩,⟨(R u49 Z2926 49),(R (R Z6104 u18 18) u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3816,Z7677,(R u79 Z551 79)⟩,⟨Z1413,Z4714,Z1413,Z1413⟩,⟨Z2352,Z5393,Z2352,Z2352⟩,⟨Z3101,Z6263,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3257 127),Z6842,(R u65 Z31 65)⟩,⟨(R u15 Z728 15),Z4100,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z4945 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2594,(R Z5736 u106 106),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z227 65),Z3437,Z7134,(R u65 Z227 65)⟩,⟨(R Z966 u84 84),(R Z4287 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2064 104),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u102 Z2789 102),Z5869,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u1 Z411 1),Z3665,(R (R Z7262 u18 18) u82 82),(R u1 Z411 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z4562 u36 36) u100 100) u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2238,(R (R (R Z5273 u36 36) u84 84) u100 100),Z2238,Z2238⟩,⟨Z2971,Z6155,Z2971,Z2971⟩⟩,⟨⟨Z590,Z3861,Z7763,Z590⟩,⟨Z1447,(R Z4768 u84 84),Z1447,Z1447⟩,⟨(R u102 Z2383 102),Z5460,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3120,Z6548,Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R u63 Z3273 63),(R (R Z6902 u18 18) u82 82),(R Z87 u82 82)⟩,⟨(R u79 Z750 79),(R (R Z4152 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1813 u100 100),Z5008,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2645,(R (R Z5766 u36 36) u100 100),Z2645,Z2645⟩⟩,⟨⟨Z275,Z3512,(R (R Z7175 u18 18) u82 82),Z275⟩,⟨Z1048,Z4352,Z1048,Z1048⟩,⟨Z2108,Z5179,Z2108,Z2108⟩,⟨(R u127 Z2837 127),Z5984,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z459,Z3719,(R (R Z7286 u18 18) u82 82),Z459⟩,⟨(R u90 Z1324 90),(R (R Z4588 u36 36) u100 100),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2268 u36 36),(R Z5306 u84 84),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u63 Z3023 63),(R (R Z6186 u18 18) u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z610,Z3910,Z7839,Z610⟩,⟨(R u94 Z1528 94),(R Z4831 u106 106),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R Z2475 u40 40),Z5604,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3162 127),Z6623,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3321,Z6996,(R u65 Z130 65)⟩,⟨(R u15 Z767 15),(R Z4189 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1906 102),Z5044,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z5782 u36 36) u100 100),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u15 Z315 15),Z3560,(R (R Z7197 u18 18) u82 82),(R u15 Z315 15)⟩,⟨(R u94 Z1110 94),Z4456,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2144,(R Z5202 u84 84),Z2144,Z2144⟩,⟨(R (R Z2885 u24 24) u40 40),Z6054,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u90 Z499 90),Z3761,Z7391,(R u90 Z499 90)⟩,⟨Z1382,(R Z4658 u106 106),Z1382,Z1382⟩,⟨Z2319,Z5365,Z2319,Z2319⟩,⟨Z3071,(R (R Z6215 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4009 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 Z1546 94),(R Z4883 u106 106),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u49 Z2518 49),Z5657,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3208,(R (R Z6714 u18 18) u82 82),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3241 63),(R (R Z6759 u18 18) u82 82),(R u65 Z19 65)⟩,⟨(R u94 Z707 94),Z4058,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1659,(R (R (R Z4927 u36 36) u84 84) u100 100),Z1659,Z1659⟩,⟨(R u49 Z2543 49),(R (R Z5713 u36 36) u100 100),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3395,Z7067,(R (R Z192 u84 84) u100 100)⟩,⟨Z917,(R Z4250 u84 84),Z917,Z917⟩,⟨Z1977,(R (R Z5092 u36 36) u100 100),Z1977,Z1977⟩,⟨Z2755,(R Z5848 u106 106),Z2755,Z2755⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3635,(R (R Z7234 u18 18) u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 Z1212 88),Z4529,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2212,(R (R (R Z5258 u36 36) u84 84) u100 100),Z2212,Z2212⟩,⟨(R u113 Z2940 113),Z6123,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z562,Z3826,Z7685,Z562⟩,⟨(R Z1420 u26 26),Z4724,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2360,(R Z5402 u106 106),Z2360,Z2360⟩,⟨Z3108,Z6456,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3261 127),Z6846,(R u1 Z36 1)⟩,⟨(R u15 Z734 15),Z4116,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1762 u100 100) u106 106),Z4950,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2598 49),Z5743,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3455,Z7159,(R u65 Z238 65)⟩,⟨Z979,Z4298,Z979,Z979⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R Z5154 u36 36) u100 100),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u102 Z2798 102),Z5882,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u1 Z423 1),Z3680,(R (R Z7268 u18 18) u82 82),(R u1 Z423 1)⟩,⟨Z1254,(R (R Z4573 u36 36) u100 100),Z1254,Z1254⟩,⟨Z2243,(R Z5287 u84 84),Z2243,Z2243⟩,⟨Z2986,Z6163,Z2986,Z2986⟩⟩,⟨⟨Z595,Z3873,Z7782,Z595⟩,⟨(R Z1471 u30 30),(R (R Z4777 u84 84) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u102 Z2394 102),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3124,Z6559,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 Z3293 127),(R (R Z6908 u18 18) u82 82),(R u1 Z91 1)⟩,⟨(R u79 Z754 79),(R Z4162 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,(R (R (R Z5014 u36 36) u100 100) u106 106),Z1871,Z1871⟩,⟨Z2658,(R (R (R Z5770 u36 36) u100 100) u106 106),Z2658,Z2658⟩⟩,⟨⟨Z284,Z3521,(R (R Z7180 u18 18) u82 82),Z284⟩,⟨Z1063,Z4424,Z1063,Z1063⟩,⟨(R Z2130 u106 106),Z5187,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z2847 127),Z6008,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z470,Z3730,(R (R Z7290 u18 18) u82 82),Z470⟩,⟨(R u94 (R u90 Z1333 90) 94),Z4632,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2287,(R Z5310 u84 84),Z2287,Z2287⟩,⟨(R u63 Z3036 63),(R (R Z6195 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z614,Z3974,Z7846,Z614⟩,⟨(R u94 (R u90 Z1532 90) 94),Z4853,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R Z2479 u40 40),(R (R Z5611 u36 36) u100 100),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3166 127),Z6660,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨Z147,Z3326,Z7031,Z147⟩,⟨(R u79 Z787 79),(R Z4204 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5053,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u49 Z2705 49),(R (R Z5786 u36 36) u100 100),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3587,(R (R Z7201 u18 18) u82 82),(R u79 Z328 79)⟩,⟨(R u94 Z1122 94),Z4466,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2148,(R Z5206 u84 84),Z2148,Z2148⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6071,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z513 15),Z3765,Z7596,(R u15 Z513 15)⟩,⟨Z1390,(R Z4670 u106 106),Z1390,Z1390⟩,⟨Z2338,Z5370,Z2338,Z2338⟩,⟨Z3080,(R (R Z6220 u18 18) u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z658 79),Z4020,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4888 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),(R (R (R Z5665 u36 36) u100 100) u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u94 Z3213 94),Z6728,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3249 127),(R (R Z6763 u18 18) u82 82),(R u65 Z23 65)⟩,⟨(R u94 Z713 94),Z4078,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4933 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),Z5726,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3413,Z7108,(R u1 Z199 1)⟩,⟨Z938,Z4270,Z938,Z938⟩,⟨(R u104 Z2004 104),Z5123,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2774 u38 38),(R Z5852 u106 106),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z390,Z3642,(R (R Z7249 u18 18) u82 82),Z390⟩,⟨(R u88 Z1222 88),Z4542,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2219,(R Z5264 u84 84),Z2219,Z2219⟩,⟨(R u113 Z2952 113),Z6135,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z579,Z3830,Z7755,Z579⟩,⟨Z1426,(R (R Z4741 u36 36) u100 100),Z1426,Z1426⟩,⟨(R Z2369 u38 38),Z5412,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3112,Z6472,Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u63 Z3265 63),Z6873,(R u1 Z42 1)⟩,⟨(R u79 Z742 79),Z4128,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1787 u36 36),(R (R Z4981 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2622 113),Z5748,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z249,Z3462,Z7164,Z249⟩,⟨(R (R Z992 u18 18) u24 24),Z4306,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2083,Z5166,Z2083,Z2083⟩,⟨(R u63 Z2808 63),Z5958,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3697,(R (R Z7278 u18 18) u82 82),(R u65 Z440 65)⟩,⟨(R u90 Z1264 90),(R (R Z4577 u36 36) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2249,(R (R Z5293 u84 84) u106 106),Z2249,Z2249⟩,⟨(R Z2991 u26 26),(R (R Z6171 u18 18) u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z602,Z3877,Z7807,Z602⟩,⟨(R u94 Z1481 94),(R Z4783 u84 84),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5472 u36 36) u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3136 63),Z6587,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 Z3297 127),(R (R Z6913 u18 18) u82 82),(R u65 Z115 65)⟩,⟨(R u15 Z759 15),Z4170,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1893 u38 38),(R (R Z5019 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2670 u36 36),(R (R Z5774 u36 36) u100 100),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u102 Z291 102),Z3536,(R (R Z7186 u18 18) u82 82),(R u102 Z291 102)⟩,⟨Z1072,Z4438,Z1072,Z1072⟩,⟨Z2135,Z5192,Z2135,Z2135⟩,⟨Z2855,Z6030,Z2855,Z2855⟩⟩,⟨⟨(R Z483 u26 26),Z3741,Z7338,(R Z483 u26 26)⟩,⟨Z1356,Z4642,Z1356,Z1356⟩,⟨(R (R Z2292 u100 100) u106 106),Z5341,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R u127 Z3050 127),(R (R Z6200 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z618,(R Z3982 u84 84),Z7850,Z618⟩,⟨(R u94 (R u90 Z1538 90) 94),(R (R Z4860 u36 36) u100 100),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u104 Z2495 104),(R (R Z5616 u36 36) u100 100),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3188,Z6684,Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z158,Z3352,(R (R Z7040 u18 18) u82 82),Z158⟩,⟨(R u79 Z791 79),(R (R (R Z4213 u36 36) u84 84) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1960 102),(R Z5062 u84 84),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2717 49),(R Z5821 u106 106),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3595,(R (R Z7219 u18 18) u82 82),(R u79 Z341 79)⟩,⟨Z1148,(R Z4486 u106 106),Z1148,Z1148⟩,⟨Z2152,(R Z5214 u84 84),Z2152,Z2152⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6084,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z524 15),Z3773,Z7647,(R u15 Z524 15)⟩,⟨Z1399,Z4684,Z1399,Z1399⟩,⟨Z2342,(R (R (R Z5375 u36 36) u100 100) u106 106),Z2342,Z2342⟩,⟨Z3087,(R (R Z6226 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨Z671,Z4028,Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4897,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2531 113),(R (R Z5670 u36 36) u100 100),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u94 Z3218 94),Z6743,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3224,(R (R Z6749 u18 18) u82 82),(R u1 Z5 1)⟩,⟨(R Z694 u30 30),Z4040,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z4914 u106 106),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2536 113),Z5698,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3373,(R (R Z7048 u18 18) u82 82),(R Z166 u36 36)⟩,⟨Z811,(R Z4232 u84 84),Z811,Z811⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5071 u84 84),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2738 113),(R Z5839 u106 106),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z353,Z3616,(R (R Z7225 u18 18) u82 82),Z353⟩,⟨(R u88 Z1159 88),Z4512,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2157,(R Z5243 u84 84),Z2157,Z2157⟩,⟨Z2912,Z6100,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z544 79),Z3810,Z7673,(R u79 Z544 79)⟩,⟨Z1404,Z4700,Z1404,Z1404⟩,⟨Z2348,(R (R Z5380 u36 36) u100 100),Z2348,Z2348⟩,⟨Z3096,(R (R Z6232 u18 18) u82 82),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3254 127),Z6824,(R u65 Z28 65)⟩,⟨Z719,(R Z4094 u106 106),Z719,Z719⟩,⟨Z1712,Z4941,Z1712,Z1712⟩,⟨(R u113 Z2573 113),(R Z5733 u106 106),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3433,Z7131,(R u65 Z221 65)⟩,⟨Z963,Z4282,Z963,Z963⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5144,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R Z2779 u38 38),Z5865,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3651,(R (R Z7255 u18 18) u82 82),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u88 (R Z1230 u84 84) 88),Z4551,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2235,(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),Z2235,Z2235⟩,⟨Z2961,Z6148,Z2961,Z2961⟩⟩,⟨⟨Z586,Z3848,Z7760,Z586⟩,⟨(R u90 Z1436 90),(R Z4761 u106 106),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2377,(R (R Z5444 u36 36) u100 100),Z2377,Z2377⟩,⟨Z3117,Z6535,Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u63 Z3270 63),Z6880,(R u65 Z66 65)⟩,⟨(R u79 Z747 79),Z4144,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,(R (R Z4992 u36 36) u100 100),Z1809,Z1809⟩,⟨(R u113 Z2634 113),(R (R Z5763 u36 36) u100 100),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3500,Z7171,(R Z269 u38 38)⟩,⟨Z1037,Z4340,Z1037,Z1037⟩,⟨Z2104,(R Z5175 u106 106),Z2104,Z2104⟩,⟨(R u63 Z2826 63),(R (R Z5964 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3710,(R (R Z7283 u18 18) u82 82),(R u65 Z450 65)⟩,⟨(R u90 Z1318 90),(R (R Z4583 u36 36) u100 100),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2261,(R Z5299 u84 84),Z2261,Z2261⟩,⟨(R u90 Z3006 90),(R (R Z6181 u18 18) u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z607,Z3882,Z7835,Z607⟩,⟨Z1493,Z4795,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5588 u36 36) u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3152 127),Z6612,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3318,Z6929,(R u65 Z127 65)⟩,⟨(R u15 Z764 15),Z4180,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1900 102),(R Z5038 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2695 u84 84),(R (R Z5779 u36 36) u100 100),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u15 Z305 15),Z3543,(R (R Z7193 u18 18) u82 82),(R u15 Z305 15)⟩,⟨(R u94 (R u88 Z1104 88) 94),Z4450,(R u94 (R u88 Z1104 88) 94),(R u94 (R u88 Z1104 88) 94)⟩,⟨Z2141,(R (R (R Z5198 u36 36) u84 84) u100 100),Z2141,Z2141⟩,⟨(R (R Z2882 u24 24) u40 40),Z6043,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u90 Z491 90),Z3758,Z7387,(R u90 Z491 90)⟩,⟨Z1375,(R Z4654 u106 106),Z1375,Z1375⟩,⟨Z2303,(R Z5356 u106 106),Z2303,Z2303⟩,⟨(R u127 Z3062 127),(R (R Z6211 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4002,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R u90 Z1543 90) 94),(R (R Z4866 u36 36) u100 100),(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u49 Z2510 49),Z5639,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3201 u30 30),Z6697,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u63 Z3237 63),(R (R Z6755 u18 18) u82 82),(R u1 Z15 1)⟩,⟨Z702,Z4048,Z702,Z702⟩,⟨(R u94 Z1645 94),(R Z4921 u84 84),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2540 113),(R (R (R Z5710 u36 36) u100 100) u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3380,(R (R Z7052 u18 18) u82 82),(R Z189 u100 100)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4244 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1969 102),Z5084,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2745 113),(R Z5845 u106 106),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3620,(R (R Z7230 u18 18) u82 82),(R Z375 u40 40)⟩,⟨Z1181,(R (R Z4516 u36 36) u100 100),Z1181,Z1181⟩,⟨Z2191,(R Z5247 u84 84),Z2191,Z2191⟩,⟨(R u49 Z2927 49),Z6108,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3817,Z7679,(R u79 Z555 79)⟩,⟨Z1414,Z4716,Z1414,Z1414⟩,⟨Z2354,(R Z5397 u106 106),Z2354,Z2354⟩,⟨Z3105,Z6292,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3258 127),Z6843,(R u65 Z32 65)⟩,⟨(R u15 Z730 15),Z4106,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1736 u36 36),Z4946,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2595 49),(R Z5737 u106 106),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3439,Z7135,(R u65 Z232 65)⟩,⟨(R Z967 u84 84),Z4290,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2065 104),(R (R Z5151 u36 36) u100 100),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2790,Z5870,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z414 1),Z3666,(R (R Z7263 u18 18) u82 82),(R u1 Z414 1)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2240,(R (R (R Z5274 u36 36) u84 84) u100 100),Z2240,Z2240⟩,⟨Z2976,Z6156,Z2976,Z2976⟩⟩,⟨⟨Z591,Z3864,Z7765,Z591⟩,⟨Z1464,(R Z4771 u84 84),Z1464,Z1464⟩,⟨Z2384,Z5461,Z2384,Z2384⟩,⟨Z3121,Z6551,Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z3274 63),(R (R Z6904 u18 18) u82 82),Z88⟩,⟨(R u79 Z751 79),Z4158,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1814 u100 100),Z5010,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2647,(R (R Z5767 u36 36) u100 100),Z2647,Z2647⟩⟩,⟨⟨Z276,Z3515,(R (R Z7176 u18 18) u82 82),Z276⟩,⟨Z1051,Z4356,Z1051,Z1051⟩,⟨Z2109,Z5183,Z2109,Z2109⟩,⟨(R u127 Z2840 127),Z5989,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z460,Z3722,(R (R Z7287 u18 18) u82 82),Z460⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z4622 u106 106),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2274,(R Z5307 u84 84),Z2274,Z2274⟩,⟨(R u63 Z3024 63),(R (R Z6187 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z611,(R Z3947 u106 106),Z7841,Z611⟩,⟨(R u94 Z1529 94),(R (R Z4839 u36 36) u100 100),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2476 u40 40),Z5606,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3163 127),Z6628,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z139,Z3323,Z7022,Z139⟩,⟨(R u15 Z768 15),(R Z4191 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1911,Z5046,Z1911,Z1911⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z5783 u36 36) u100 100),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u15 Z317 15),Z3561,(R (R Z7198 u18 18) u82 82),(R u15 Z317 15)⟩,⟨(R u94 Z1111 94),Z4458,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2145,(R Z5203 u84 84),Z2145,Z2145⟩,⟨Z2886,Z6056,Z2886,Z2886⟩⟩,⟨⟨(R u90 Z502 90),Z3762,Z7426,(R u90 Z502 90)⟩,⟨Z1387,(R Z4660 u106 106),Z1387,Z1387⟩,⟨Z2327,(R Z5366 u106 106),Z2327,Z2327⟩,⟨Z3073,(R (R Z6216 u18 18) u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4010 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 Z1550 94),(R Z4884 u106 106),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u49 Z2524 49),Z5658,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3209,Z6715,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3244 63),(R (R Z6760 u18 18) u82 82),(R u65 Z20 65)⟩,⟨Z708,Z4060,Z708,Z708⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4929 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2544 49),(R (R Z5714 u36 36) u100 100),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3397,Z7077,(R (R Z193 u84 84) u100 100)⟩,⟨Z922,Z4262,Z922,Z922⟩,⟨Z1989,Z5116,Z1989,Z1989⟩,⟨Z2764,(R Z5849 u106 106),Z2764,Z2764⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3637,(R (R Z7235 u18 18) u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 Z1216 88),Z4530,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2214,(R Z5260 u84 84),Z2214,Z2214⟩,⟨(R u113 Z2943 113),Z6124,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z565,Z3827,Z7687,Z565⟩,⟨(R u90 Z1421 90),Z4726,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2361,Z5404,Z2361,Z2361⟩,⟨Z3109,Z6460,Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3262 127),Z6847,(R u1 Z37 1)⟩,⟨(R u15 Z735 15),Z4118,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,Z4955,Z1765,Z1765⟩,⟨(R u49 Z2609 49),Z5744,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3456,Z7160,(R u65 Z239 65)⟩,⟨Z980,Z4300,Z980,Z980⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z5155 u36 36) u100 100),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u102 Z2799 102),(R (R Z5887 u18 18) u82 82),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u1 Z426 1),Z3682,(R (R Z7269 u18 18) u82 82),(R u1 Z426 1)⟩,⟨(R Z1259 u26 26),(R (R Z4574 u36 36) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2245,(R Z5288 u84 84),Z2245,Z2245⟩,⟨(R Z2988 u26 26),Z6164,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z599,Z3874,Z7786,Z599⟩,⟨(R u94 Z1478 94),(R Z4779 u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2397 u106 106),(R (R Z5469 u36 36) u100 100),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3125 63),Z6563,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 Z3294 127),(R (R Z6909 u18 18) u82 82),(R u1 Z92 1)⟩,⟨(R u79 Z755 79),(R Z4163 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1885,(R (R Z5015 u36 36) u100 100),Z1885,Z1885⟩,⟨Z2660,(R (R (R Z5771 u36 36) u100 100) u106 106),Z2660,Z2660⟩⟩,⟨⟨Z285,Z3522,(R (R Z7183 u18 18) u82 82),Z285⟩,⟨Z1065,Z4426,Z1065,Z1065⟩,⟨(R Z2131 u106 106),Z5188,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z2849 127),Z6012,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z472,Z3733,(R (R Z7291 u18 18) u82 82),Z472⟩,⟨(R u90 (R Z1338 u82 82) 90),Z4634,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5312 u84 84),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u63 Z3037 63),(R (R Z6196 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z615,Z3976,Z7847,Z615⟩,⟨(R u94 (R u90 Z1533 90) 94),Z4854,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u104 Z2491 104),(R (R Z5613 u36 36) u100 100),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3175,Z6672,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z152,Z3327,Z7034,Z152⟩,⟨(R u79 Z788 79),(R Z4208 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5054,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u49 Z2706 49),(R (R Z5787 u36 36) u100 100),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3589,(R (R Z7215 u18 18) u82 82),(R u79 Z331 79)⟩,⟨Z1129,Z4470,Z1129,Z1129⟩,⟨Z2149,(R Z5207 u84 84),Z2149,Z2149⟩,⟨(R u104 Z2897 104),Z6072,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z517 15),Z3767,Z7622,(R u15 Z517 15)⟩,⟨Z1392,Z4676,Z1392,Z1392⟩,⟨Z2339,Z5371,Z2339,Z2339⟩,⟨Z3082,(R (R Z6222 u18 18) u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z659 79),(R Z4022 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4890,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),(R (R Z5667 u36 36) u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3214,(R (R Z6731 u18 18) u82 82),Z3214,Z3214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3250 127),Z6767,(R u65 Z24 65)⟩,⟨(R u94 Z714 94),Z4080,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4934 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2568 113),Z5728,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3417,Z7112,(R u1 Z200 1)⟩,⟨Z940,(R (R Z4273 u36 36) u100 100),Z940,Z940⟩,⟨(R u104 Z2007 104),(R Z5131 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2775,Z5857,Z2775,Z2775⟩⟩,⟨⟨(R u88 Z391 88),Z3644,(R (R Z7251 u18 18) u82 82),(R u88 Z391 88)⟩,⟨(R u88 Z1223 88),Z4546,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2223,(R Z5265 u84 84),Z2223,Z2223⟩,⟨(R u113 Z2953 113),Z6136,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z580,Z3831,Z7756,Z580⟩,⟨Z1427,Z4745,Z1427,Z1427⟩,⟨(R Z2370 u38 38),Z5413,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3113,Z6474,Z3113,Z3113⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u63 Z3266 63),Z6875,(R u1 Z44 1)⟩,⟨(R u79 Z743 79),Z4132,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1788 u36 36),(R Z4984 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2623 113),Z5749,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z258,Z3464,Z7165,Z258⟩,⟨(R (R Z993 u18 18) u24 24),Z4310,(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨Z2084,Z5168,Z2084,Z2084⟩,⟨(R u63 Z2811 63),Z5959,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3701,(R (R Z7279 u18 18) u82 82),(R u65 Z441 65)⟩,⟨(R u90 Z1265 90),(R (R Z4578 u36 36) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2252,(R (R Z5294 u84 84) u106 106),Z2252,Z2252⟩,⟨Z2992,(R (R Z6172 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨Z603,Z3878,Z7811,Z603⟩,⟨(R u94 Z1482 94),Z4786,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5484,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3137 63),Z6600,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3299 127),(R (R Z6914 u18 18) u82 82),(R u65 Z116 65)⟩,⟨(R u15 Z760 15),Z4172,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1894 u38 38),(R (R Z5020 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2671 u36 36),(R (R Z5775 u36 36) u100 100),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u102 Z293 102),Z3538,(R (R Z7187 u18 18) u82 82),(R u102 Z293 102)⟩,⟨Z1074,Z4440,Z1074,Z1074⟩,⟨Z2137,(R Z5193 u84 84),Z2137,Z2137⟩,⟨Z2859,Z6032,Z2859,Z2859⟩⟩,⟨⟨(R Z484 u26 26),Z3742,Z7340,(R Z484 u26 26)⟩,⟨Z1362,Z4646,Z1362,Z1362⟩,⟨(R Z2293 u100 100),(R (R Z5342 u36 36) u100 100),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u127 Z3051 127),(R (R Z6202 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z3984 u84 84),Z7852,(R u15 Z621 15)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u104 Z2497 104),Z5628,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3194,Z6685,Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z162,Z3355,(R (R Z7041 u18 18) u82 82),Z162⟩,⟨(R u79 Z792 79),(R (R (R Z4214 u36 36) u84 84) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u49 Z2719 49),Z5824,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3596,(R (R Z7221 u18 18) u82 82),(R u79 Z343 79)⟩,⟨(R Z1153 u24 24),Z4492,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2153,(R Z5236 u84 84),Z2153,Z2153⟩,⟨(R u104 Z2902 104),Z6086,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u15 Z529 15),Z3774,Z7648,(R u15 Z529 15)⟩,⟨Z1400,Z4686,Z1400,Z1400⟩,⟨Z2343,(R (R Z5376 u36 36) u100 100),Z2343,Z2343⟩,⟨Z3091,(R (R Z6227 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨Z676,Z4030,Z676,Z676⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4898,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2532 113),(R (R Z5671 u36 36) u100 100),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u94 Z3219 94),Z6744,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3232 63),(R (R Z6751 u18 18) u82 82),(R u1 Z8 1)⟩,⟨(R Z695 u30 30),Z4042,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1629 u30 30),Z4915,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2537 113),Z5702,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3375,(R (R Z7049 u18 18) u82 82),(R Z167 u36 36)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4236 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5077,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2739 113),(R Z5840 u106 106),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z354,Z3617,(R (R Z7226 u18 18) u82 82),Z354⟩,⟨(R u88 Z1161 88),(R (R Z4513 u36 36) u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2159,(R Z5244 u84 84),Z2159,Z2159⟩,⟨(R u49 Z2920 49),(R (R Z6102 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z545 79),Z3813,Z7674,(R u79 Z545 79)⟩,⟨Z1411,Z4710,Z1411,Z1411⟩,⟨Z2349,(R (R Z5381 u36 36) u100 100),Z2349,Z2349⟩,⟨Z3099,Z6255,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3255 127),Z6826,(R u65 Z29 65)⟩,⟨(R u15 Z726 15),(R Z4096 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z4942 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2575 113),(R Z5734 u106 106),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3434,Z7132,(R u65 Z225 65)⟩,⟨(R Z964 u84 84),Z4284,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5147,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2781,Z5867,Z2781,Z2781⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3661,(R (R Z7256 u18 18) u82 82),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z4558 u36 36) u100 100),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2236,(R (R (R Z5271 u36 36) u84 84) u100 100),Z2236,Z2236⟩,⟨Z2965,Z6151,Z2965,Z2965⟩⟩,⟨⟨Z587,Z3854,Z7761,Z587⟩,⟨Z1439,Z4764,Z1439,Z1439⟩,⟨Z2378,(R (R Z5454 u36 36) u100 100),Z2378,Z2378⟩,⟨Z3118,Z6539,Z3118,Z3118⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u63 Z3271 63),(R (R Z6884 u18 18) u82 82),(R u65 Z68 65)⟩,⟨(R u79 Z748 79),Z4146,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1811,(R (R Z5002 u36 36) u100 100),Z1811,Z1811⟩,⟨(R u113 Z2635 113),(R (R Z5764 u36 36) u100 100),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3506,Z7172,(R Z270 u38 38)⟩,⟨Z1038,(R Z4344 u106 106),Z1038,Z1038⟩,⟨Z2105,(R Z5176 u106 106),Z2105,Z2105⟩,⟨Z2829,Z5967,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z452 65),Z3716,(R (R Z7284 u18 18) u82 82),(R u65 Z452 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z4584 u36 36) u100 100),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R Z2263 u36 36),(R Z5303 u84 84),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R Z3012 u106 106),(R (R Z6182 u18 18) u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z608,Z3885,Z7836,Z608⟩,⟨Z1499,Z4797,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5598 u36 36) u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3153 127),Z6615,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3319,Z6972,(R u65 Z128 65)⟩,⟨(R u15 Z765 15),Z4186,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1901 102),(R Z5039 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z5780 u36 36) u100 100),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u15 Z308 15),Z3553,(R (R Z7194 u18 18) u82 82),(R u15 Z308 15)⟩,⟨(R u88 Z1105 88),Z4452,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2142,(R Z5200 u84 84),Z2142,Z2142⟩,⟨(R (R Z2883 u24 24) u40 40),Z6050,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z496,Z3759,Z7389,Z496⟩,⟨Z1376,(R Z4656 u106 106),Z1376,Z1376⟩,⟨Z2317,Z5359,Z2317,Z2317⟩,⟨(R u127 Z3063 127),(R (R Z6212 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4004,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 (R u90 Z1544 90) 94),(R (R Z4867 u36 36) u100 100),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u49 Z2511 49),Z5649,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3202 u30 30),Z6700,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u63 Z3238 63),(R (R Z6756 u18 18) u82 82),(R u1 Z16 1)⟩,⟨(R u94 Z703 94),Z4050,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z4924 u84 84),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2541,(R (R Z5711 u36 36) u100 100),Z2541,Z2541⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3392,Z7058,(R (R Z190 u84 84) u100 100)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4246 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1970 102),Z5087,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2750,(R Z5846 u106 106),Z2750,Z2750⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3632,(R (R Z7232 u18 18) u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨(R u88 Z1210 88),(R Z4525 u106 106),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2210,(R (R (R Z5248 u36 36) u84 84) u100 100),Z2210,Z2210⟩,⟨(R u49 Z2930 49),Z6119,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3820,Z7683,(R u79 Z556 79)⟩,⟨(R Z1415 u26 26),Z4718,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2355,(R Z5399 u106 106),Z2355,Z2355⟩,⟨Z3106,Z6428,Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3259 127),Z6844,(R u65 Z34 65)⟩,⟨(R u15 Z731 15),Z4108,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1737 u38 38),Z4948,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2596 49),Z5740,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3452,Z7136,(R u65 Z233 65)⟩,⟨Z969,Z4292,Z969,Z969⟩,⟨(R u104 Z2066 104),(R (R Z5152 u36 36) u100 100),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u102 Z2795 102),Z5871,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3668,(R (R Z7264 u18 18) u82 82),(R u1 Z415 1)⟩,⟨Z1235,(R (R Z4568 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2241,(R (R (R Z5275 u36 36) u84 84) u100 100),Z2241,Z2241⟩,⟨Z2977,Z6159,Z2977,Z2977⟩⟩,⟨⟨Z593,Z3866,Z7767,Z593⟩,⟨Z1465,(R Z4773 u84 84),Z1465,Z1465⟩,⟨(R u102 Z2388 102),Z5463,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3122,Z6552,Z3122,Z3122⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 Z3291 127),(R (R Z6905 u18 18) u82 82),(R u1 Z89 1)⟩,⟨(R u79 Z752 79),Z4160,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1815 u100 100),Z5011,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2652,(R (R (R Z5768 u36 36) u100 100) u106 106),Z2652,Z2652⟩⟩,⟨⟨(R u102 Z277 102),Z3517,(R (R Z7178 u18 18) u82 82),(R u102 Z277 102)⟩,⟨Z1052,Z4360,Z1052,Z1052⟩,⟨Z2121,Z5184,Z2121,Z2121⟩,⟨(R u127 Z2841 127),Z5991,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z463,Z3725,(R (R Z7288 u18 18) u82 82),Z463⟩,⟨(R u94 (R u90 Z1327 90) 94),(R Z4624 u106 106),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2275,(R Z5308 u84 84),Z2275,Z2275⟩,⟨(R u63 Z3025 63),(R (R Z6188 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z612,Z3950,Z7842,Z612⟩,⟨(R u94 Z1530 94),(R (R Z4849 u36 36) u100 100),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2477,Z5607,Z2477,Z2477⟩,⟨(R u127 Z3164 127),Z6656,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨Z141,Z3324,Z7026,Z141⟩,⟨(R u79 Z785 79),(R Z4192 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1923,Z5051,Z1923,Z1923⟩,⟨Z2700,(R (R Z5784 u36 36) u100 100),Z2700,Z2700⟩⟩,⟨⟨(R u15 Z318 15),Z3575,(R (R Z7199 u18 18) u82 82),(R u15 Z318 15)⟩,⟨(R u94 (R u88 Z1116 88) 94),Z4460,(R u94 (R u88 Z1116 88) 94),(R u94 (R u88 Z1116 88) 94)⟩,⟨Z2146,(R Z5204 u84 84),Z2146,Z2146⟩,⟨(R u104 Z2891 104),Z6063,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z507 u106 106),Z3763,Z7482,(R Z507 u106 106)⟩,⟨Z1388,(R Z4664 u106 106),Z1388,Z1388⟩,⟨Z2328,Z5367,Z2328,Z2328⟩,⟨Z3075,(R (R Z6218 u18 18) u82 82),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4011 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1553,(R Z4885 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2525 113),Z5662,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u94 Z3210 94),Z6719,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3247 63),(R (R Z6761 u18 18) u82 82),(R u65 Z21 65)⟩,⟨(R u94 Z709 94),Z4070,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4930 u84 84) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),(R (R Z5715 u36 36) u100 100),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z194,Z3399,Z7097,Z194⟩,⟨Z925,Z4266,Z925,Z925⟩,⟨(R Z2001 u40 40),(R (R Z5117 u36 36) u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2768,(R Z5850 u106 106),Z2768,Z2768⟩⟩,⟨⟨(R u88 Z382 88),Z3639,(R (R Z7236 u18 18) u82 82),(R u88 Z382 88)⟩,⟨(R u88 Z1217 88),Z4534,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2217,(R (R Z5261 u84 84) u106 106),Z2217,Z2217⟩,⟨(R u113 Z2946 113),Z6131,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z567,Z3828,Z7736,Z567⟩,⟨(R u90 Z1423 90),Z4733,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2364,Z5408,Z2364,Z2364⟩,⟨Z3110,Z6463,Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3263 127),Z6869,(R u1 Z39 1)⟩,⟨(R u15 Z736 15),(R Z4124 u84 84),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1785,(R (R Z4956 u36 36) u100 100),Z1785,Z1785⟩,⟨(R u49 Z2610 49),Z5746,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z244,Z3458,Z7162,Z244⟩,⟨Z990,Z4302,Z990,Z990⟩,⟨(R u104 Z2076 104),(R (R Z5156 u36 36) u100 100),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2801,Z5954,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z434 65),Z3684,(R (R Z7270 u18 18) u82 82),(R u65 Z434 65)⟩,⟨(R Z1260 u26 26),(R (R Z4575 u36 36) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2246,(R Z5290 u84 84),Z2246,Z2246⟩,⟨(R Z2989 u26 26),Z6168,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z600,Z3875,Z7790,Z600⟩,⟨(R u94 Z1479 94),(R Z4780 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2401,(R (R Z5470 u36 36) u100 100),Z2401,Z2401⟩,⟨(R u63 Z3127 63),Z6568,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u127 Z3295 127),(R (R Z6911 u18 18) u82 82),(R u1 Z103 1)⟩,⟨(R u79 Z757 79),(R Z4164 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1886,(R (R Z5017 u36 36) u100 100),Z1886,Z1886⟩,⟨Z2665,(R (R (R Z5772 u36 36) u100 100) u106 106),Z2665,Z2665⟩⟩,⟨⟨(R u102 Z288 102),Z3524,(R (R Z7184 u18 18) u82 82),(R u102 Z288 102)⟩,⟨Z1070,(R (R Z4430 u36 36) u100 100),Z1070,Z1070⟩,⟨(R Z2133 u106 106),Z5189,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z2850 127),Z6015,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z481,Z3735,(R (R Z7292 u18 18) u82 82),Z481⟩,⟨Z1341,Z4636,Z1341,Z1341⟩,⟨(R (R Z2290 u100 100) u106 106),Z5316,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨(R u127 Z3045 127),(R (R Z6198 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z616,Z3978,Z7848,Z616⟩,⟨(R u94 Z1534 94),Z4855,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2493,(R (R Z5614 u36 36) u100 100),Z2493,Z2493⟩,⟨Z3177,Z6675,Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z153,Z3328,(R (R Z7037 u18 18) u82 82),Z153⟩,⟨(R u79 Z789 79),(R Z4211 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5056,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u49 Z2707 49),(R (R Z5788 u36 36) u100 100),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3591,(R (R Z7217 u18 18) u82 82),(R u79 Z334 79)⟩,⟨Z1141,(R (R Z4476 u36 36) u100 100),Z1141,Z1141⟩,⟨Z2150,(R Z5211 u84 84),Z2150,Z2150⟩,⟨(R u88 Z2898 88),Z6078,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z518 15),Z3769,Z7625,(R u15 Z518 15)⟩,⟨Z1393,Z4678,Z1393,Z1393⟩,⟨Z2340,Z5372,Z2340,Z2340⟩,⟨Z3085,(R (R Z6223 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z660 79),(R Z4024 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4892,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),(R (R Z5668 u36 36) u100 100),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3215,Z6738,Z3215,Z3215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3251 127),Z6774,(R u65 Z25 65)⟩,⟨Z715,(R (R Z4082 u36 36) u100 100),Z715,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4935 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2569 113),Z5729,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3418,Z7113,(R u1 Z201 1)⟩,⟨Z941,(R (R Z4274 u36 36) u100 100),Z941,Z941⟩,⟨(R u104 Z2009 104),(R (R Z5138 u36 36) u100 100),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2776 u38 38),Z5859,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u104 Z392 104),Z3645,(R (R Z7252 u18 18) u82 82),(R u104 Z392 104)⟩,⟨(R u88 Z1224 88),Z4548,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2224,(R Z5266 u84 84),Z2224,Z2224⟩,⟨(R u113 Z2955 113),Z6139,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z581,Z3832,Z7757,Z581⟩,⟨Z1430,Z4747,Z1430,Z1430⟩,⟨(R Z2373 u38 38),Z5414,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3114,Z6476,Z3114,Z3114⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u63 Z3267 63),Z6876,(R u65 Z62 65)⟩,⟨(R u79 Z744 79),Z4138,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1789 u36 36),Z4985,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2624 113),Z5751,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z259,Z3465,Z7167,Z259⟩,⟨(R (R Z996 u18 18) u24 24),Z4320,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2089,(R Z5172 u106 106),Z2089,Z2089⟩,⟨(R u63 Z2814 63),Z5960,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3703,(R (R Z7280 u18 18) u82 82),(R u65 Z446 65)⟩,⟨(R u90 Z1268 90),(R (R Z4579 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2254,(R (R Z5295 u84 84) u106 106),Z2254,Z2254⟩,⟨(R u90 Z2995 90),(R (R Z6174 u18 18) u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z604,Z3879,Z7814,Z604⟩,⟨(R u94 Z1483 94),Z4788,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5486,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3139 63),Z6607,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 Z3300 127),(R (R Z6915 u18 18) u82 82),(R u65 Z117 65)⟩,⟨(R u15 Z761 15),Z4174,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1896 u38 38),Z5032,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2678,(R (R Z5776 u36 36) u100 100),Z2678,Z2678⟩⟩,⟨⟨Z294,Z3539,(R (R Z7189 u18 18) u82 82),Z294⟩,⟨Z1075,(R Z4442 u106 106),Z1075,Z1075⟩,⟨Z2138,(R Z5195 u84 84),Z2138,Z2138⟩,⟨Z2860,(R (R Z6034 u18 18) u82 82),Z2860,Z2860⟩⟩,⟨⟨(R Z485 u26 26),Z3745,Z7356,(R Z485 u26 26)⟩,⟨Z1364,Z4648,Z1364,Z1364⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z5345 u106 106),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R u127 Z3056 127),(R (R Z6203 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z622 15),Z3986,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1540 94),(R (R Z4863 u36 36) u100 100),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u104 Z2498 104),(R Z5633 u106 106),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3198,Z6688,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3357,(R (R Z7043 u18 18) u82 82),(R Z163 u36 36)⟩,⟨(R u79 Z793 79),(R (R (R Z4215 u36 36) u84 84) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5066 u84 84) u106 106),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2727 113),Z5828,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3613,(R (R Z7222 u18 18) u82 82),(R u79 Z344 79)⟩,⟨(R Z1154 u24 24),Z4500,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2154,(R (R (R Z5237 u36 36) u84 84) u100 100),Z2154,Z2154⟩,⟨(R u88 Z2903 88),Z6087,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z531 15),Z3793,Z7650,(R u15 Z531 15)⟩,⟨Z1401,Z4688,Z1401,Z1401⟩,⟨Z2344,(R (R Z5377 u36 36) u100 100),Z2344,Z2344⟩,⟨Z3092,(R (R Z6228 u18 18) u82 82),Z3092,Z3092⟩⟩,⟨⟨Z689,Z4032,Z689,Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4899,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2533 113),(R Z5687 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u94 Z3221 94),Z6746,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38667 ok38667)
